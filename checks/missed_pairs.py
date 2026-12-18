"""Which pairs are missed (Theorem 1.5 and Section 6).

For every poset P with n elements (every step-th one with --step), every
element x, every 1 < k < n, and every pair (U, V) in E_k x E_k.  Here C is
the final set of marks of the switch on (U blank, blank V), and the end
letters are the first letter of U and the last letter of V.

  Section 6.1     neither L_uv nor R_uv contains u or v;
  Section 6.2     |L_uv| - |R_uv| = U(v) - 1 - V(u) for every relation;
  Lemma 6.2       at every reachable set of marks M, with F the set of
                  unmarked letters of P, a relation with exactly one
                  marked letter is violated in the trial exchange if and
                  only if |F & L_uv| <= |R_uv|            (n <= 5 only);
  Remark 6.4      the admissible sets are the same whether all relations
                  or only the covers are examined          (n <= 5 only);
  Theorem 6.3     the complement of C is admissible and is the union of
                  all admissible sets; the admissible sets are found by
                  brute force over ALL subsets of P without x;
  Theorem 1.5     (U, V) is missed if and only if no admissible set
                  contains both end letters;
  Remark 6.6      the greedy search ends with the vertex set C;
  Theorem 6.5     the graph of the greedy search contains an end letter
                  if and only if (U, V) is missed, and in that case it
                  has the two properties of the theorem and no directed
                  cycle (the properties are verified for n <= 5 only);
  Theorem 1.3     the number of missed pairs is a_k^2 - a_{k-1} a_{k+1};
  Theorem 6.9     every pair in the family of a letter w covered by x is
                  missed, and the families of different w are disjoint;
  Remark 6.10     the same for the mirror families of the letters that
                  cover x.

Theorem 6.5 says that a pair with a certificate graph is missed.  The check
does not search through all graphs; it examines the graph of the greedy
search only.
"""
from __future__ import annotations

import argparse
from itertools import combinations
from typing import Dict

from stanley_switch import (BLANK, all_posets, certificate_graph, extensions_by_position,
                            is_certificate_graph, lower_bound_families, mirror_families,
                            switch, trial_exchange)

from ._cli import timed


def subsets(items):
    for size in range(len(items) + 1):
        for chosen in combinations(items, size):
            yield frozenset(chosen)


def run(n: int, step: int = 1) -> Dict[str, int]:
    stats = dict(posets=0, pairs=0, missed_pairs=0, reachable_mark_sets=0,
                 split_relations=0, subsets=0, family_pairs=0, mirror_family_pairs=0)
    letters = range(n)
    all_letters = frozenset(letters)
    for index, poset in enumerate(all_posets(n)):
        if index % step:
            continue
        stats["posets"] += 1
        relations = poset.relations
        covers = poset.covers
        for x in letters:
            all_F = list(subsets([z for z in letters if z != x]))
            E = extensions_by_position(poset, x)
            for k in range(2, n):
                if not E[k]:
                    continue
                missed = set()
                for U in E[k]:
                    pu = {z: i + 1 for i, z in enumerate(U)}
                    for V in E[k]:
                        pv = {z: i + 1 for i, z in enumerate(V)}
                        stats["pairs"] += 1
                        L = {}
                        R = {}
                        for (u, v) in relations:
                            L[u, v] = frozenset(z for z in letters
                                                if pu[z] < pu[v] and pv[z] > pv[u])
                            R[u, v] = frozenset(z for z in letters
                                                if pu[z] > pu[v] and pv[z] < pv[u])
                            assert u not in L[u, v] | R[u, v] and v not in L[u, v] | R[u, v]
                            assert len(L[u, v]) - len(R[u, v]) == pu[v] - 1 - pv[u]
                        top = U + (BLANK,)
                        bottom = (BLANK,) + V
                        out = switch(top, bottom, {x}, poset)
                        C = out.marks

                        # Lemma 6.2, at every reachable set of marks
                        if n <= 5:
                            seen = set()
                            stack = [frozenset([x])]
                            finals = set()
                            while stack:
                                M = stack.pop()
                                if M in seen:
                                    continue
                                seen.add(M)
                                stats["reachable_mark_sets"] += 1
                                top_M, bottom_M = trial_exchange(top, bottom, M)
                                in_top = {z: i for i, z in enumerate(top_M)}
                                in_bottom = {z: i for i, z in enumerate(bottom_M)}
                                F = all_letters - M
                                any_violation = False
                                for (u, v) in relations:
                                    if (u in M) == (v in M):
                                        continue
                                    stats["split_relations"] += 1
                                    violated = in_top[u] > in_top[v] or in_bottom[u] > in_bottom[v]
                                    assert violated == (len(F & L[u, v]) <= len(R[u, v])), \
                                        ("Lemma 6.2", poset, x, U, V, M, u, v)
                                    if violated:
                                        any_violation = True
                                        stack.append(M | {u if v in M else v})
                                if not any_violation:
                                    finals.add(M)
                            assert len(finals) == 1
                            assert finals == {out.marks}
                        is_missed = not (out.top[0] is BLANK and out.bottom[-1] is BLANK)
                        assert is_missed == (U[0] in C or V[-1] in C)

                        # admissible sets, by brute force over all subsets
                        def admissible(F, examined):
                            return all(len(F & L[u, v]) > len(R[u, v])
                                       for (u, v) in examined if (u in F) != (v in F))
                        admissible_sets = [F for F in all_F if admissible(F, covers)]
                        stats["subsets"] += len(all_F)
                        if n <= 5:
                            assert admissible_sets == [F for F in all_F if admissible(F, relations)], \
                                ("Remark 6.4", poset, x, U, V)
                        largest = all_letters - C
                        assert largest in admissible_sets, ("Theorem 6.3", poset, x, U, V)
                        assert frozenset().union(*admissible_sets) == largest, \
                            ("Theorem 6.3", poset, x, U, V)

                        ends = {U[0], V[-1]}
                        assert is_missed == (not any(ends <= F for F in admissible_sets)), \
                            ("Theorem 1.5", poset, x, U, V)

                        # the greedy search of Remark 6.6
                        vertices, arrows = certificate_graph(U, V, x, poset)
                        assert set(vertices) == C, ("Remark 6.6", poset, x, U, V)
                        assert is_missed == bool(ends & C)
                        if n <= 5:
                            assert is_certificate_graph(vertices, arrows, U, V, x, poset) \
                                == is_missed, ("Theorem 6.5", poset, x, U, V)

                        if is_missed:
                            missed.add((U, V))
                            stats["missed_pairs"] += 1

                assert len(missed) == len(E[k]) ** 2 - len(E[k - 1]) * len(E[k + 1])

                # the lower bound of Theorem 6.9 and its mirror image
                family = set()
                total = 0
                for (_, Us, Vs) in lower_bound_families(poset, x, k, E[k]):
                    total += len(Us) * len(Vs)
                    for U in Us:
                        for V in Vs:
                            assert (U, V) in missed, ("Theorem 6.9: not missed", poset, x, k)
                            assert (U, V) not in family, ("Theorem 6.9: overlap", poset, x, k)
                            family.add((U, V))
                            stats["family_pairs"] += 1
                assert total == len(family) <= len(missed)
                mirror = set()
                total = 0
                for (_, Us, Vs) in mirror_families(poset, x, k, E[k]):
                    total += len(Us) * len(Vs)
                    for U in Us:
                        for V in Vs:
                            assert (U, V) in missed, ("Remark 6.10: not missed", poset, x, k)
                            assert (U, V) not in mirror, ("Remark 6.10: overlap", poset, x, k)
                            mirror.add((U, V))
                            stats["mirror_family_pairs"] += 1
                assert total == len(mirror) <= len(missed)
                assert len(family | mirror) <= len(missed)
    return stats


if __name__ == "__main__":
    parser = argparse.ArgumentParser(prog="python -m checks.missed_pairs", description=__doc__,
                                     formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("n", type=int, nargs="+", help="check all posets with n elements")
    parser.add_argument("--step", type=int, default=1,
                        help="examine only every STEP-th poset (for a quick partial run)")
    args = parser.parse_args()
    for n in args.n:
        if args.step == 1:
            timed("missed_pairs", run, n)
        else:
            timed("missed_pairs", run, n, step=args.step)

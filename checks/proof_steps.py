"""The intermediate statements in the proof of the Switch Lemma (Section 3).

Part 1 walks through every reachable set of marks M, for every poset Q with
n elements, every set S with at most two letters, and every pair (A, B) of
legal rows with A(s) <= B(s) for all s in S.  At every M it verifies:

  Proposition 3.5(i)   the invariant (3.3): p_M(e) <= q_M(e) for e in M;
  Lemma 3.2(ii)        the trial exchange keeps the coordinates of the
                       marked letters and swaps those of the unmarked ones;
  Lemma 2.2            a relation with both or neither letter marked is
                       not violated;
  Lemma 3.3            the crossing criterion: a relation u < v with
                       exactly one marked letter is violated if and only
                       if p_M(v) <= q_M(u), in the top row if v is the
                       marked letter and in the bottom row if u is;
  Proposition 3.5(ii)  a forced letter f satisfies p_M(f) < q_M(f);
  proof of Prop. 3.8   the m-th free column of the top row is
                       m + |{e in M : p_M(e) < m}|, and likewise for the
                       bottom row with q_M.

Part 2 takes samples, with a fixed seed.  For every poset it draws

  Lemma 3.4            40 triples (A, B, M) with M arbitrary, and verifies
                       persistence for every unmarked f with
                       p_M(f) <= q_M(f) and all letters u, v;
  mirror symmetry      30 triples (A, B, S), and verifies that reversing
                       both rows, exchanging them, and reversing the order
                       of the poset commutes with the switch.  (For padded
                       rows this is the symmetry of Remark 6.10.)

With --sampled-only, part 1 is skipped.
"""
from __future__ import annotations

import random
from itertools import combinations
from typing import Dict

from stanley_switch import all_posets, coordinates, switch, trial_exchange

from ._cli import main


def run(n: int, sampled_only: bool = False) -> Dict[str, int]:
    stats = dict(mark_sets=0, crossing_instances=0, persistence_instances=0,
                 mirror_instances=0)
    rng = random.Random(1)
    letters = range(n)
    for poset in all_posets(n):
        rows = poset.linear_extensions()
        column = {row: {v: i for i, v in enumerate(row)} for row in rows}

        # ---------- part 1: all reachable sets of marks ----------
        for size in (() if sampled_only else (0, 1, 2)):
            for S in combinations(letters, size):
                for A in rows:
                    for B in rows:
                        if any(column[A][s] > column[B][s] for s in S):
                            continue                       # hypothesis (2.2)
                        seen = set()
                        stack = [frozenset(S)]
                        while stack:
                            M = stack.pop()
                            if M in seen:
                                continue
                            seen.add(M)
                            stats["mark_sets"] += 1
                            p = coordinates(A, M)
                            q = coordinates(B, M)
                            assert all(p[e] <= q[e] for e in M), "invariant (3.3)"
                            A_M, B_M = trial_exchange(A, B, M)
                            p_new = coordinates(A_M, M)
                            q_new = coordinates(B_M, M)
                            for v in letters:
                                if v in M:
                                    assert p_new[v] == p[v] and q_new[v] == q[v], "Lemma 3.2(ii)"
                                else:
                                    assert p_new[v] == q[v] and q_new[v] == p[v], "Lemma 3.2(ii)"
                            in_top = {v: i for i, v in enumerate(A_M)}
                            in_bottom = {v: i for i, v in enumerate(B_M)}
                            for (u, v) in poset.relations:
                                if (u in M) == (v in M):
                                    assert in_top[u] < in_top[v] and in_bottom[u] < in_bottom[v], \
                                        "Lemma 2.2"
                                    continue
                                stats["crossing_instances"] += 1
                                top_bad = in_top[u] > in_top[v]
                                bottom_bad = in_bottom[u] > in_bottom[v]
                                assert (top_bad or bottom_bad) == (p[v] <= q[u]), "Lemma 3.3"
                                if v in M:
                                    assert not bottom_bad, "Lemma 3.3, row"
                                else:
                                    assert not top_bad, "Lemma 3.3, row"
                                if top_bad or bottom_bad:
                                    f = u if v in M else v
                                    assert p[f] < q[f], "Proposition 3.5(ii)"
                                    stack.append(M | {f})
                            free_top = [i for i, v in enumerate(A) if v not in M]
                            free_bottom = [i for i, v in enumerate(B) if v not in M]
                            for m in range(1, n - len(M) + 1):
                                assert free_top[m - 1] + 1 == m + sum(1 for e in M if p[e] < m), \
                                    "free columns, top row"
                                assert free_bottom[m - 1] + 1 == m + sum(1 for e in M if q[e] < m), \
                                    "free columns, bottom row"

        # ---------- part 2a: persistence for arbitrary M ----------
        for _ in range(40):
            A = rng.choice(rows)
            B = rng.choice(rows)
            M = set(rng.sample(range(n), rng.randint(0, n - 1)))
            p = coordinates(A, M)
            q = coordinates(B, M)
            for f in letters:
                if f in M or p[f] > q[f]:
                    continue
                larger = M | {f}
                p_larger = coordinates(A, larger)
                q_larger = coordinates(B, larger)
                for u in letters:
                    for v in letters:
                        if p[u] <= q[v]:
                            stats["persistence_instances"] += 1
                            assert p_larger[u] <= q_larger[v], "Lemma 3.4"

        # ---------- part 2b: the mirror symmetry of the switch ----------
        dual = poset.dual()
        for _ in range(30):
            A = rng.choice(rows)
            B = rng.choice(rows)
            S = [s for s in letters if column[A][s] <= column[B][s] and rng.random() < 0.5]
            A1, B1, C = switch(A, B, S, poset)
            A2, B2, C2 = switch(B[::-1], A[::-1], S, dual)
            assert (A2, B2) == (B1[::-1], A1[::-1]) and C2 == C, "mirror symmetry"
            stats["mirror_instances"] += 1
    return stats


if __name__ == "__main__":
    main("proof_steps", run, __doc__, flag="sampled_only",
         flag_help="skip part 1 (the walk through all reachable sets of marks)")

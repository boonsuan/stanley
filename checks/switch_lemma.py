"""The Switch Lemma (Theorem 2.5), in full generality.

For every poset Q with n elements, every set S of letters, and every pair
(A, B) of legal rows with A(s) <= B(s) for all s in S, the check explores
EVERY sequence of choices in step 3 of the switch and verifies:

  Lemma 2.2        every violated relation has exactly one marked letter
                   (otherwise the switch raises an error);
  Theorem 2.5(a)   all runs end with the same marks and the same output;
  Theorem 2.5(b)   marked letters keep their columns;
  Theorem 2.5(c)   the switch, applied to its output, returns the input
                   and the same final marks, again over all runs;
  Theorem 2.5(d)   the column bounds for the unmarked letters.

No blank is involved here: Q is an arbitrary poset.
"""
from __future__ import annotations

from itertools import combinations
from typing import Dict

from stanley_switch import all_outcomes, all_posets, is_legal

from ._cli import main


def run(n: int) -> Dict[str, int]:
    stats = dict(posets=0, triples=0)
    letters = range(n)
    for poset in all_posets(n):
        stats["posets"] += 1
        rows = poset.linear_extensions()
        column = {row: {v: i for i, v in enumerate(row)} for row in rows}
        for size in range(n + 1):
            for S in combinations(letters, size):
                for A in rows:
                    in_A = column[A]
                    for B in rows:
                        in_B = column[B]
                        if any(in_A[s] > in_B[s] for s in S):
                            continue                       # hypothesis (2.2)
                        stats["triples"] += 1
                        outcomes = all_outcomes(A, B, S, poset)
                        assert len(outcomes) == 1, ("(a)", poset, S, A, B, outcomes)
                        (A1, B1, C), = outcomes
                        assert is_legal(A1, poset) and is_legal(B1, poset)
                        in_A1 = {v: i for i, v in enumerate(A1)}
                        in_B1 = {v: i for i, v in enumerate(B1)}
                        assert all(in_A1[e] == in_A[e] and in_B1[e] == in_B[e]
                                   for e in C), ("(b)", poset, S, A, B)
                        assert all(in_A1[z] >= in_B[z] and in_B1[z] <= in_A[z]
                                   for z in letters if z not in C), ("(d)", poset, S, A, B)
                        back = all_outcomes(A1, B1, S, poset)
                        assert len(back) == 1, ("(a) for the output", poset, S, A, B)
                        (A2, B2, C2), = back
                        assert (A2, B2) == (A, B) and C2 == C, ("(c)", poset, S, A, B)
    return stats


if __name__ == "__main__":
    main("switch_lemma", run, __doc__)

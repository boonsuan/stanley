"""The role of the hypothesis (Remark 2.6): one initial mark x with A(x) > B(x).

For every poset Q with n elements and every pair (A, B) of legal rows:

  row symmetry   for every set M of letters, the trial exchange of (B, A)
                 with marks M is the trial exchange of (A, B) with the two
                 rows exchanged.

For every letter x with A(x) > B(x), so that the hypothesis (2.2) fails,
the check explores EVERY sequence of choices in step 3 of the switch with
the initial mark x and verifies:

  part (a)       all runs end with the same marks and the same output;
  the two rows   the switch on (B, A) has the same final marks, and its
                 output is the output for (A, B) with the rows exchanged;
  part (b)       marked letters keep their columns;
  part (c)       the switch, applied to its output, returns the input and
                 the same final marks, again over all runs;
  part (d)       holds with both inequalities reversed: A'(z) <= B(z) and
                 B'(z) >= A(z) for every unmarked letter z.

The check also counts the unmarked letters for which part (d) fails as it
is stated in Theorem 2.5, that is, for which one of the two reversed
inequalities is strict.

No blank is involved here: Q is an arbitrary poset.
"""
from __future__ import annotations

from itertools import combinations
from typing import Dict

from stanley_switch import all_outcomes, all_posets, is_legal, trial_exchange

from ._cli import main


def run(n: int) -> Dict[str, int]:
    stats = dict(posets=0, trial_exchanges=0, cases=0, letters_where_d_fails=0)
    letters = range(n)
    mark_sets = [M for size in range(n + 1) for M in combinations(letters, size)]
    for poset in all_posets(n):
        stats["posets"] += 1
        rows = poset.linear_extensions()
        column = {row: {v: i for i, v in enumerate(row)} for row in rows}
        for A in rows:
            in_A = column[A]
            for B in rows:
                in_B = column[B]
                for M in mark_sets:
                    stats["trial_exchanges"] += 1
                    top, bottom = trial_exchange(A, B, M)
                    assert trial_exchange(B, A, M) == (bottom, top), \
                        ("row symmetry", poset, A, B, M)
                for x in letters:
                    if in_A[x] <= in_B[x]:
                        continue                           # hypothesis (2.2) holds
                    stats["cases"] += 1
                    outcomes = all_outcomes(A, B, {x}, poset)
                    assert len(outcomes) == 1, ("(a)", poset, A, B, x, outcomes)
                    (A1, B1, C), = outcomes
                    assert is_legal(A1, poset) and is_legal(B1, poset)
                    assert all_outcomes(B, A, {x}, poset) == {(B1, A1, C)}, \
                        ("the two rows", poset, A, B, x)
                    in_A1 = {v: i for i, v in enumerate(A1)}
                    in_B1 = {v: i for i, v in enumerate(B1)}
                    assert all(in_A1[e] == in_A[e] and in_B1[e] == in_B[e]
                               for e in C), ("(b)", poset, A, B, x)
                    assert all_outcomes(A1, B1, {x}, poset) == {(A, B, C)}, \
                        ("(c)", poset, A, B, x)
                    for z in letters:
                        if z in C:
                            continue
                        assert in_A1[z] <= in_B[z] and in_B1[z] >= in_A[z], \
                            ("(d) reversed", poset, A, B, x, z)
                        if in_A1[z] < in_B[z] or in_B1[z] > in_A[z]:
                            stats["letters_where_d_fails"] += 1
    return stats


if __name__ == "__main__":
    main("reversed_hypothesis", run, __doc__)

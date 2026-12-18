"""The rank inequality and its injection (Theorems 7.1 and 7.2).

For every poset P with n elements, every element x, and all
1 <= i < j <= n:

  the count     (j - 1) a_i a_{j-1} >= ((i - 1) a_{i-1} + (j - i) a_i) a_j;
  the map       the switch sends every pair of the domain to a pair of
                the target, no two pairs of the domain have the same
                image, and the domain has as many pairs as the right
                side of the inequality;
  the image     a pair of the target is in the image if and only if the
                switch sends it to a pair of the domain.

With --count-only, only the counting inequality is checked.
"""
from __future__ import annotations

from typing import Dict

from stanley_switch import BLANK, all_posets, extensions_by_position, switch

from ._cli import main


def run(n: int, count_only: bool = False) -> Dict[str, int]:
    stats = dict(rank_cases=0, rank_runs=0, rank_image_tests=0)
    letters = range(n)
    for poset in all_posets(n):
        for x in letters:
            E = extensions_by_position(poset, x)
            E[0] = []
            a = {k: len(E[k]) for k in E}
            for i in range(1, n + 1):
                for j in range(i + 1, n + 1):
                    stats["rank_cases"] += 1
                    domain_size = ((i - 1) * a[i - 1] + (j - i) * a[i]) * a[j]
                    target_size = (j - 1) * a[i] * a[j - 1]
                    assert target_size >= domain_size, ("Theorem 7.1", poset, x, i, j)
                    if count_only:
                        continue
                    image = set()
                    for H in E[j]:
                        bottom = H + (BLANK,)
                        for column in range(1, j + 1):       # the column of the top blank
                            if column == i:
                                continue
                            for W in (E[i - 1] if column < i else E[i]):
                                R = W[:column - 1] + (BLANK,) + W[column - 1:]
                                assert R[i - 1] == x and bottom[j - 1] == x
                                top1, bottom1, _ = switch(R, bottom, {x}, poset)
                                stats["rank_runs"] += 1
                                assert top1[-1] is BLANK
                                c = bottom1.index(BLANK) + 1
                                assert c <= j - 1
                                U = top1[:-1]
                                V = bottom1[:c - 1] + bottom1[c:]
                                assert U[i - 1] == x and V[j - 2] == x
                                assert (U, c, V) not in image, ("not injective", poset, x, i, j)
                                image.add((U, c, V))
                    assert len(image) == domain_size
                    for U in E[i]:
                        for V in E[j - 1]:
                            for c in range(1, j):            # the column of the bottom blank
                                T = V[:c - 1] + (BLANK,) + V[c - 1:]
                                top1, bottom1, _ = switch(U + (BLANK,), T, {x}, poset)
                                stats["rank_image_tests"] += 1
                                accepted = bottom1[-1] is BLANK and top1.index(BLANK) + 1 <= j
                                assert accepted == ((U, c, V) in image), \
                                    ("image test", poset, x, i, j, U, c, V)
    return stats


if __name__ == "__main__":
    main("further_injections", run, __doc__, flag="count_only",
         flag_help="check only the counting inequality")

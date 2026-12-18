"""The injection and the test for its image (Theorem 1.3 and Section 4).

For every poset P with n elements, every element x, and every 1 < k < n:

  Proposition 4.2   for every (G, H) in E_{k-1} x E_{k+1}, the switch on
                    (blank G, H blank) with the mark x has the form
                    (U blank, blank V) with U, V in E_k, and no two pairs
                    (G, H) give the same (U, V);
  Proposition 4.4   for every (U, V) in E_k x E_k, the switch on
                    (U blank, blank V) returns the blanks to the first
                    column of the top row and the last column of the
                    bottom row if and only if (U, V) is in the image;
  Proposition 4.5   (U, V) is missed if and only if the final marks
                    contain the first letter of U or the last letter of V;
  Theorem 1.3       the number of missed pairs is a_k^2 - a_{k-1} a_{k+1};
                    in particular this number is not negative
                    (Theorem 1.2);
  Theorem 5.1       for a_k > 0, no pair is missed if and only if both
                    neighbors of x are incomparable with x in every word
                    of E_k.

The running-time claims of Theorem 1.3 and the membership in #P
(Corollary 1.4) are not tested; they are read off from the procedure.
"""
from __future__ import annotations

from typing import Dict

from stanley_switch import BLANK, all_posets, extensions_by_position, switch

from ._cli import main


def run(n: int) -> Dict[str, int]:
    stats = dict(posets=0, forward_runs=0, image_tests=0,
                 cases_with_positive_defect=0, cases_with_equality=0)
    for poset in all_posets(n):
        stats["posets"] += 1
        for x in poset.elements:
            E = extensions_by_position(poset, x)
            a = {k: len(E[k]) for k in E}
            for k in range(2, n):
                image = set()
                for G in E[k - 1]:
                    for H in E[k + 1]:
                        top, bottom, _ = switch((BLANK,) + G, H + (BLANK,), {x}, poset)
                        stats["forward_runs"] += 1
                        assert top[-1] is BLANK and bottom[0] is BLANK, \
                            ("Proposition 4.2, blanks", poset, x, k, G, H)
                        U, V = top[:-1], bottom[1:]
                        assert U[k - 1] == x and V[k - 1] == x
                        assert (U, V) not in image, ("not injective", poset, x, k)
                        image.add((U, V))
                missed = 0
                for U in E[k]:
                    for V in E[k]:
                        top, bottom, C = switch(U + (BLANK,), (BLANK,) + V, {x}, poset)
                        stats["image_tests"] += 1
                        accepted = top[0] is BLANK and bottom[-1] is BLANK
                        assert accepted == ((U, V) in image), \
                            ("Proposition 4.4", poset, x, k, U, V)
                        assert (not accepted) == (U[0] in C or V[-1] in C), \
                            ("Proposition 4.5", poset, x, k, U, V)
                        missed += not accepted
                assert missed == a[k] ** 2 - a[k - 1] * a[k + 1], ("defect", poset, x, k)
                if a[k] > 0:
                    neighbors_incomparable = all(
                        not poset.comparable(W[k - 2], x) and not poset.comparable(W[k], x)
                        for W in E[k])
                    assert neighbors_incomparable == (missed == 0), \
                        ("Theorem 5.1", poset, x, k)
                    if missed:
                        stats["cases_with_positive_defect"] += 1
                    else:
                        stats["cases_with_equality"] += 1
    return stats


if __name__ == "__main__":
    main("injection", run, __doc__)

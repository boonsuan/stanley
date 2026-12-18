"""Lower bounds for the defect (Theorem 6.9, Remarks 6.10 and 6.11).

For every poset P with n elements, every element x, and every 1 < k < n,
with lambda (rho) the number of words of E_k in which the left (right)
neighbor of x is smaller (larger) than x:

  Theorem 6.9     the lower bound is at most the defect;
  Remark 6.10     the mirror lower bound is at most the defect; and for
                  a_k > 0 the bound of Theorem 6.9 is positive if and only
                  if lambda > 0, and the mirror bound is positive if and
                  only if rho > 0 (the remark states the "if" parts);
  Theorem 5.1     for a_k > 0: the defect is zero if and only if
                  lambda = rho = 0.

After the last n, the program also checks the example of Remark 6.11 for
d = 1, 2, 3 (see ``remark_6_11_example``).
"""
from __future__ import annotations

from math import comb, factorial
from typing import Dict

from stanley_switch import (Poset, all_posets, extensions_by_position, lower_bound,
                            mirror_lower_bound, neighbor_counts)

from ._cli import main


def run(n: int) -> Dict[str, int]:
    stats = dict(cases=0, cases_with_positive_defect=0)
    for poset in all_posets(n):
        for x in poset.elements:
            E = extensions_by_position(poset, x)
            for k in range(2, n):
                stats["cases"] += 1
                a_k, a_before, a_after = len(E[k]), len(E[k - 1]), len(E[k + 1])
                defect = a_k * a_k - a_before * a_after
                lam, rho = neighbor_counts(poset, x, k, E[k])
                lower = lower_bound(poset, x, k, E[k])
                mirror = mirror_lower_bound(poset, x, k, E[k])
                assert lower <= defect and mirror <= defect, ("lower bounds", poset, x, k)
                if a_k > 0:
                    assert (lam == 0 and rho == 0) == (defect == 0), (poset, x, k)
                    assert (lower > 0) == (lam > 0) and (mirror > 0) == (rho > 0), (poset, x, k)
                    stats["cases_with_positive_defect"] += defect > 0
    return stats


def remark_6_11_example(d: int) -> Dict[str, int]:
    """The example of Remark 6.11: a chain w_1 < ... < w_d < x,
    d further elements, and an element t that is larger than every element
    other than x; k = 2d + 1.  Every number that the remark quotes is
    verified.  Returns the numbers."""
    chain = ["w%d" % i for i in range(1, d + 1)]
    further = ["z%d" % i for i in range(1, d + 1)]
    relations = list(zip(chain, chain[1:])) + [(chain[-1], "x")]
    relations += [(z, "t") for z in chain + further]
    poset = Poset(chain + further + ["x", "t"], relations)
    k = 2 * d + 1
    E = extensions_by_position(poset, "x")
    a_k, a_before, a_after = len(E[k]), len(E[k - 1]), len(E[k + 1])
    defect = a_k * a_k - a_before * a_after
    lower = lower_bound(poset, "x", k, E[k])
    mirror = mirror_lower_bound(poset, "x", k, E[k])
    assert a_k == factorial(2 * d) // factorial(d)
    assert (2 * a_before, a_after) == (a_k, a_k)
    assert 2 * defect == a_k * a_k
    assert mirror == 0 and 2 * lower == factorial(d) * a_k
    assert defect == comb(2 * d, d) * lower
    return {"n": poset.n, "k": k, "a_k": a_k, "defect": defect, "lower bound": lower,
            "mirror lower bound": mirror, "ratio": defect // lower}


if __name__ == "__main__":
    main("bounds", run, __doc__)
    for d in (1, 2, 3):
        numbers = remark_6_11_example(d)
        print("Remark 6.11, d = %d: %s; confirmed"
              % (d, ", ".join("%s = %d" % item for item in numbers.items())))

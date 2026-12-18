"""The cases of equality (Theorem 5.1) and the missed pairs of its proof.

For every poset P with n elements, every element x, and every 1 < k < n
with a_k > 0:

  Theorem 5.1    the conditions (a) a_k^2 = a_{k-1} a_{k+1},
                 (b) a_{k-1} = a_k = a_{k+1}, and (c) both neighbors of x
                 are incomparable with x in every word of E_k, are
                 equivalent.  A fourth condition is compared as well:
                 every y > x has more than k elements below it, and every
                 y < x has more than n - k + 1 elements above it.  (This
                 is how we read the fourth condition of the theorem of
                 Shenfeld and van Handel; the paper mentions that
                 condition and does not use it.)

  proof of 5.1   First case: for every word V of E_k whose left neighbor
                 f of x satisfies f < x, the word U of the proof is a
                 linear extension with x in position k and f in position
                 |I|, the switch marks f, and the pair (U, V) is missed.
                 Second case: the mirror image, for every word U of E_k
                 whose right neighbor f of x satisfies f > x.
"""
from __future__ import annotations

from typing import Dict

from stanley_switch import BLANK, all_posets, extensions_by_position, switch

from ._cli import main


def run(n: int) -> Dict[str, int]:
    stats = dict(cases=0, explicit_missed_pairs=0)
    for poset in all_posets(n):
        for x in poset.elements:
            E = extensions_by_position(poset, x)
            for k in range(2, n):
                if not E[k]:
                    continue
                words = set(E[k])
                stats["cases"] += 1
                a_k, a_before, a_after = len(E[k]), len(E[k - 1]), len(E[k + 1])
                cond_a = a_k * a_k == a_before * a_after
                cond_b = a_before == a_k == a_after
                cond_c = all(not poset.comparable(W[k - 2], x)
                             and not poset.comparable(W[k], x) for W in E[k])
                cond_d = (all(len(poset.below(y)) > k for y in poset.above(x))
                          and all(len(poset.above(y)) > n - k + 1 for y in poset.below(x)))
                assert cond_a == cond_b == cond_c == cond_d, \
                    ("Theorem 5.1", poset, x, k, cond_a, cond_b, cond_c, cond_d)
                for W in E[k]:
                    f = W[k - 2]
                    if poset.less(f, x):          # first case: W is the bottom word V
                        I = poset.below(f) | {f}
                        U = (tuple(v for v in W if v in I)
                             + tuple(v for v in W if v not in I))
                        assert U in words and U.index(f) + 1 == len(I)
                        top, _, C = switch(U + (BLANK,), (BLANK,) + W, {x}, poset)
                        assert f in C and top[0] is not BLANK, ("first case", poset, x, k, W)
                        stats["explicit_missed_pairs"] += 1
                    f = W[k]
                    if poset.less(x, f):          # second case: W is the top word U
                        J = poset.above(f) | {f}
                        V = (tuple(v for v in W if v not in J)
                             + tuple(v for v in W if v in J))
                        assert V in words and V.index(f) + 1 == n + 1 - len(J)
                        _, bottom, C = switch(W + (BLANK,), (BLANK,) + V, {x}, poset)
                        assert f in C and bottom[-1] is not BLANK, ("second case", poset, x, k, W)
                        stats["explicit_missed_pairs"] += 1
    return stats


if __name__ == "__main__":
    main("equality", run, __doc__)

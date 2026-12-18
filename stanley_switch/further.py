"""The injection for the rank inequality (Section 7).

It uses the switch on rows with a blank, as the injection of Theorem 1.3
does, with the single initial mark ``x``.  The difference is that the
blank of the top row may start in many columns.
"""
from __future__ import annotations

from typing import Iterable, Optional, Tuple

from .injection import _require_extensions, pad_right
from .posets import Letter, Poset, Word
from .switch import BLANK, Row, switch


def rank_injection(R: Row, H: Iterable[Letter], x: Letter, poset: Poset) -> Tuple[Word, Row]:
    """The injection of Theorem 7.2.

    ``H`` is a linear extension with ``x`` in position ``j``.  ``R`` is a
    legal row with a blank in which ``x`` is in column ``i < j`` and the
    blank is in one of the columns ``1, ..., j``.  The result is a pair
    ``(U, T)``: ``U`` is a linear extension with ``x`` in position ``i``,
    and ``T`` is a legal row with a blank in which ``x`` is in column ``j``
    and the blank is in one of the columns ``1, ..., j - 1``.
    """
    R, H = tuple(R), tuple(H)
    _require_extensions(poset, H, tuple(v for v in R if v is not BLANK))
    if R.count(BLANK) != 1:
        raise ValueError("the row R must contain exactly one blank")
    i, j = R.index(x) + 1, H.index(x) + 1
    if not i < j or R.index(BLANK) + 1 > j:
        raise ValueError("x must be in a column i < j of R, and the blank of R "
                         "in one of the columns 1, ..., j")
    out = switch(R, pad_right(H), {x}, poset)
    if out.top[-1] is not BLANK or out.bottom.index(BLANK) + 1 >= j:
        raise AssertionError("the output is not in the target; this contradicts Theorem 7.2")
    return out.top[:-1], out.bottom


def rank_preimage(U: Iterable[Letter], T: Row, x: Letter,
                  poset: Poset) -> Optional[Tuple[Row, Word]]:
    """The test for the image of ``rank_injection``.

    ``U`` is a linear extension with ``x`` in position ``i``, and ``T`` is
    a legal row with a blank in which ``x`` is in column ``j > i`` and the
    blank is in one of the columns ``1, ..., j - 1``.  Returns the pair
    ``(R, H)`` that is sent to ``(U, T)``, or ``None`` if there is none.
    """
    U, T = tuple(U), tuple(T)
    _require_extensions(poset, U, tuple(v for v in T if v is not BLANK))
    if T.count(BLANK) != 1:
        raise ValueError("the row T must contain exactly one blank")
    i, j = U.index(x) + 1, T.index(x) + 1
    if not i < j or T.index(BLANK) + 1 >= j:
        raise ValueError("x must be in a column j > i of T, and the blank of T "
                         "in one of the columns 1, ..., j - 1")
    out = switch(pad_right(U), T, {x}, poset)
    if out.bottom[-1] is BLANK and out.top.index(BLANK) + 1 <= j:
        return out.top, out.bottom[:-1]
    return None

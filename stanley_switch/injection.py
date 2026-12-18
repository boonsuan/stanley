"""The injection of Theorem 1.3 and the test for its image (Section 4).

Throughout, ``x`` is a fixed element of the poset ``P`` with ``n``
elements, ``E_k`` is the set of linear extensions of ``P`` with ``x`` in
position ``k``, and ``a_k`` is the number of elements of ``E_k``.
"""
from __future__ import annotations

from typing import Dict, Iterable, List, NamedTuple, Optional, Tuple

from .posets import Letter, Poset, Word
from .switch import BLANK, Row, switch


def pad_left(word: Iterable[Letter]) -> Row:
    """The row with the blank in the first column, followed by ``word``."""
    return (BLANK,) + tuple(word)


def pad_right(word: Iterable[Letter]) -> Row:
    """The row ``word`` followed by the blank in the last column."""
    return tuple(word) + (BLANK,)


def extensions_by_position(poset: Poset, x: Letter) -> Dict[int, List[Word]]:
    """The sets ``E_1, ..., E_n`` as a dictionary ``k -> E_k``."""
    out: Dict[int, List[Word]] = {k: [] for k in range(1, poset.n + 1)}
    for word in poset.linear_extensions():
        out[word.index(x) + 1].append(word)
    return out


def position_counts(poset: Poset, x: Letter) -> List[int]:
    """The list ``[a_1, ..., a_n]``."""
    by_position = extensions_by_position(poset, x)
    return [len(by_position[k]) for k in range(1, poset.n + 1)]


def defect(poset: Poset, x: Letter, k: int) -> int:
    """The defect ``a_k^2 - a_{k-1} a_{k+1}`` of Stanley's inequality, for
    ``1 < k < n``."""
    if not 1 < k < poset.n:
        raise ValueError("the defect is defined for 1 < k < n")
    a = position_counts(poset, x)
    return a[k - 1] ** 2 - a[k - 2] * a[k]


def _require_extensions(poset: Poset, *words: Word) -> None:
    for word in words:
        if not poset.is_linear_extension(word):
            raise ValueError("%r is not a linear extension of the poset" % (word,))


def phi(G: Iterable[Letter], H: Iterable[Letter], x: Letter, poset: Poset) -> Tuple[Word, Word]:
    """The injection of Theorem 1.3 (Definition 4.1).

    ``G`` and ``H`` are linear extensions with ``x`` in positions ``k - 1``
    and ``k + 1``.  The result is a pair ``(U, V)`` of linear extensions
    with ``x`` in position ``k`` both times.

    >>> from stanley_switch import Poset
    >>> P = Poset.from_chains("axybc", "a<x<y")
    >>> U, V = phi("axybc", "bcaxy", "x", P)
    >>> "".join(U), "".join(V)
    ('baxyc', 'baxyc')
    """
    G, H = tuple(G), tuple(H)
    _require_extensions(poset, G, H)
    if H.index(x) - G.index(x) != 2:
        raise ValueError("x must be in positions k - 1 and k + 1 of the two words")
    out = switch(pad_left(G), pad_right(H), {x}, poset)
    if out.top[-1] is not BLANK or out.bottom[0] is not BLANK:
        raise AssertionError("the blanks did not reach the ends; this contradicts Proposition 4.2")
    return out.top[:-1], out.bottom[1:]


class ImageTest(NamedTuple):
    """The result of the test for the image (Propositions 4.4 and 4.5)."""
    in_image: bool
    preimage: Optional[Tuple[Word, Word]]
    marks: frozenset


def image_test(U: Iterable[Letter], V: Iterable[Letter], x: Letter, poset: Poset) -> ImageTest:
    """Decide whether ``(U, V)`` lies in the image of the injection
    (Proposition 4.4).

    ``U`` and ``V`` are linear extensions with ``x`` in the same position
    ``k``, where ``1 < k < n``.  The pair lies in the image if and only if
    the switch on (``U`` blank, blank ``V``) returns the blanks to the
    first column of the top row and the last column of the bottom row; the
    two rows without their blanks are then the preimage.  The final set of
    marks is returned as well: By Proposition 4.5, the pair is missed if
    and only if this set contains the first letter of ``U`` or the last
    letter of ``V``.
    """
    U, V = tuple(U), tuple(V)
    _require_extensions(poset, U, V)
    if U.index(x) != V.index(x) or not 0 < U.index(x) < poset.n - 1:
        raise ValueError("x must be in the same position k of both words, with 1 < k < n")
    out = switch(pad_right(U), pad_left(V), {x}, poset)
    if out.top[0] is BLANK and out.bottom[-1] is BLANK:
        return ImageTest(True, (out.top[1:], out.bottom[:-1]), out.marks)
    return ImageTest(False, None, out.marks)


def preimage(U: Iterable[Letter], V: Iterable[Letter], x: Letter,
             poset: Poset) -> Optional[Tuple[Word, Word]]:
    """The pair ``(G, H)`` with ``phi(G, H) == (U, V)``, or ``None`` if
    ``(U, V)`` is missed."""
    return image_test(U, V, x, poset).preimage


def is_missed(U: Iterable[Letter], V: Iterable[Letter], x: Letter, poset: Poset) -> bool:
    """Whether ``(U, V)`` lies outside the image of the injection."""
    return not image_test(U, V, x, poset).in_image


def final_marks(U: Iterable[Letter], V: Iterable[Letter], x: Letter, poset: Poset) -> frozenset:
    """The final set of marks ``C`` of the switch on (``U`` blank, blank
    ``V``) with the initial mark ``x``; this is the set ``C`` of Section 6."""
    return image_test(U, V, x, poset).marks


def missed_pairs(poset: Poset, x: Letter, k: int) -> List[Tuple[Word, Word]]:
    """All pairs in ``E_k x E_k`` that are missed.  Their number is the
    defect."""
    words = extensions_by_position(poset, x)[k]
    return [(U, V) for U in words for V in words if is_missed(U, V, x, poset)]

"""The trial exchange and the switch (Section 2 of the paper).

This is a reference implementation, written directly from Definitions 2.1
and 2.3.  It makes no use of the coordinates of Section 3 and does not try
to be fast.

A *row* is a tuple in which every letter occurs exactly once.  A row is
*legal* if no relation ``u < v`` of the poset is violated in it, that is,
if ``u`` stands to the left of ``v`` for every relation.  Rows may contain
letters that occur in no relation of the poset, such as the blank
``BLANK`` of Section 4.  Columns are counted from 1 in the paper and in
the docstrings, and from 0 in the tuples themselves.
"""
from __future__ import annotations

from fractions import Fraction
from typing import Callable, Dict, Iterable, List, NamedTuple, Optional, Set, Tuple

from .posets import Letter, Poset, Relation

Row = Tuple[Letter, ...]


class _Blank:
    """The type of the blank letter; ``BLANK`` is its only instance."""
    __slots__ = ()

    def __repr__(self) -> str:
        return "BLANK"

    def __str__(self) -> str:
        return "_"


#: The blank: a letter that is incomparable with every element of the poset.
BLANK = _Blank()


class SwitchResult(NamedTuple):
    """The output ``(A', B')`` of the switch and the final set of marks ``C``."""
    top: Row
    bottom: Row
    marks: frozenset


def trial_exchange(top: Row, bottom: Row, marks: Iterable[Letter]) -> Tuple[Row, Row]:
    """The trial exchange with marks ``M`` (Definition 2.1).

    Every marked letter keeps its column.  The free columns of the top row
    are filled, from left to right, with the unmarked subword of the bottom
    row, and the free columns of the bottom row with the unmarked subword
    of the top row.
    """
    if not isinstance(marks, (set, frozenset)):
        marks = set(marks)
    from_bottom = iter([v for v in bottom if v not in marks])
    from_top = iter([v for v in top if v not in marks])
    new_top = tuple(v if v in marks else next(from_bottom) for v in top)
    new_bottom = tuple(v if v in marks else next(from_top) for v in bottom)
    return new_top, new_bottom


def violations_in_row(row: Row, poset: Poset) -> List[Relation]:
    """The relations ``u < v`` of the poset that are violated in ``row``."""
    column = {v: i for i, v in enumerate(row)}
    return [(u, v) for (u, v) in poset.relations if column[u] > column[v]]


def is_legal(row: Row, poset: Poset) -> bool:
    """Whether no relation of the poset is violated in ``row``."""
    return not violations_in_row(row, poset)


def violated_relations(top: Row, bottom: Row, poset: Poset) -> List[Relation]:
    """The relations that are violated in the top row or in the bottom row."""
    in_top = {v: i for i, v in enumerate(top)}
    in_bottom = {v: i for i, v in enumerate(bottom)}
    return [(u, v) for (u, v) in poset.relations
            if in_top[u] > in_top[v] or in_bottom[u] > in_bottom[v]]


def _unmarked_letter(relation: Relation, marks: Set[Letter]) -> Letter:
    """The unmarked letter of a violated relation (Lemma 2.2)."""
    u, v = relation
    if (u in marks) == (v in marks):
        raise ValueError(
            "the violated relation %r < %r does not have exactly one marked "
            "letter; by Lemma 2.2 the two input rows are not both legal" % (u, v))
    return v if u in marks else u


def forced_letters(top: Row, bottom: Row, marks: Iterable[Letter], poset: Poset) -> Set[Letter]:
    """The letters that are forced at the set of marks ``M`` (Definition 2.3)."""
    marks = set(marks)
    new_top, new_bottom = trial_exchange(top, bottom, marks)
    return {_unmarked_letter(relation, marks)
            for relation in violated_relations(new_top, new_bottom, poset)}


def switch(top: Row, bottom: Row, initial_marks: Iterable[Letter], poset: Poset,
           choose: Optional[Callable[[List[Relation]], Relation]] = None) -> SwitchResult:
    """One run of the switch (Definition 2.3).

    ``top`` and ``bottom`` must be legal rows.  ``choose`` picks, in step 3,
    one relation from the list of violated relations; by default it is the
    first one in the order of ``poset.relations``.  If every initial mark is
    at least as far to the left in the top row as in the bottom row
    (hypothesis (2.2)), the result does not depend on this choice, by the
    Switch Lemma (Theorem 2.5).
    """
    marks = set(initial_marks)
    while True:
        new_top, new_bottom = trial_exchange(top, bottom, marks)
        violated = violated_relations(new_top, new_bottom, poset)
        if not violated:
            return SwitchResult(new_top, new_bottom, frozenset(marks))
        relation = violated[0] if choose is None else choose(violated)
        marks.add(_unmarked_letter(relation, marks))


def all_outcomes(top: Row, bottom: Row, initial_marks: Iterable[Letter],
                 poset: Poset) -> Set[SwitchResult]:
    """The results of all runs of the switch, over every sequence of choices
    in step 3.  Under hypothesis (2.2) this set has exactly one element."""
    seen = set()
    results = set()
    stack = [frozenset(initial_marks)]
    while stack:
        marks = stack.pop()
        if marks in seen:
            continue
        seen.add(marks)
        new_top, new_bottom = trial_exchange(top, bottom, marks)
        violated = violated_relations(new_top, new_bottom, poset)
        if not violated:
            results.add(SwitchResult(new_top, new_bottom, marks))
            continue
        for relation in violated:
            stack.append(marks | {_unmarked_letter(relation, marks)})
    return results


def satisfies_hypothesis(top: Row, bottom: Row, initial_marks: Iterable[Letter]) -> bool:
    """Hypothesis (2.2) of the Switch Lemma: ``A(s) <= B(s)`` for every
    initial mark ``s``."""
    return all(top.index(s) <= bottom.index(s) for s in initial_marks)


def coordinates(row: Row, marks: Iterable[Letter]) -> Dict[Letter, Fraction]:
    """The coordinates of the letters of ``row`` with respect to the marks
    (Definition 3.1): the number of unmarked letters to the left of the
    letter, plus 1/2 if the letter is itself unmarked."""
    if not isinstance(marks, (set, frozenset)):
        marks = set(marks)
    half = Fraction(1, 2)
    out = {}
    count = 0
    for v in row:
        if v in marks:
            out[v] = Fraction(count)
        else:
            out[v] = count + half
            count += 1
    return out

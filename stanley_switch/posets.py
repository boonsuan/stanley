"""Finite posets and their linear extensions (Section 1.3 of the paper).

A poset is a finite set with a relation ``<`` that is irreflexive and
transitive.  A linear extension is a word in which every element occurs
exactly once and in which ``u`` stands to the left of ``v`` whenever
``u < v``.  Words are tuples of elements; positions are counted from 1 in
the paper and in the docstrings, and from 0 in the tuples themselves.
"""
from __future__ import annotations

from typing import Hashable, Iterable, Iterator, List, Tuple

Letter = Hashable
Word = Tuple[Letter, ...]
Relation = Tuple[Letter, Letter]


class Poset:
    """A finite poset on a fixed tuple of elements.

    ``relations`` may be any set of pairs ``(u, v)`` meaning ``u < v``; the
    transitive closure is taken.  A cycle raises ``ValueError``.

    Attributes
    ----------
    elements:
        The elements, in the order in which they were given.
    relations:
        All pairs ``(u, v)`` with ``u < v``, sorted by the positions of
        ``u`` and ``v`` in ``elements``.
    covers:
        The pairs ``(u, v)`` such that ``u < v`` and no element lies
        strictly between them, in the same order.
    """

    def __init__(self, elements: Iterable[Letter], relations: Iterable[Relation] = ()):
        self.elements: Word = tuple(elements)
        index = {v: i for i, v in enumerate(self.elements)}
        if len(index) != len(self.elements):
            raise ValueError("the elements of a poset must be distinct")
        above = {v: set() for v in self.elements}
        for u, v in relations:
            if u not in index or v not in index:
                raise ValueError("relation %r < %r uses an unknown element" % (u, v))
            above[u].add(v)
        changed = True
        while changed:                      # transitive closure
            changed = False
            for u in self.elements:
                new = set()
                for v in above[u]:
                    new |= above[v]
                if not new <= above[u]:
                    above[u] |= new
                    changed = True
        if any(u in above[u] for u in self.elements):
            raise ValueError("the relations contain a cycle")
        self._above = {u: frozenset(above[u]) for u in self.elements}
        self._below = {v: frozenset(u for u in self.elements if v in above[u])
                       for v in self.elements}
        self.relations: Tuple[Relation, ...] = tuple(
            (u, v) for u in self.elements
            for v in sorted(above[u], key=index.__getitem__))
        self._relation_set = frozenset(self.relations)
        self.covers: Tuple[Relation, ...] = tuple(
            (u, v) for (u, v) in self.relations
            if not (self._above[u] & self._below[v]))

    @classmethod
    def from_chains(cls, elements: Iterable[Letter], *chains: str) -> "Poset":
        """Build a poset from chains written as strings such as ``"a<x<y"``.

        >>> P = Poset.from_chains("axybc", "a<x<y")
        >>> P.relations
        (('a', 'x'), ('a', 'y'), ('x', 'y'))
        """
        relations = []
        for chain in chains:
            names = [name.strip() for name in chain.split("<")]
            relations += list(zip(names, names[1:]))
        return cls(elements, relations)

    @property
    def n(self) -> int:
        """The number of elements."""
        return len(self.elements)

    def less(self, u: Letter, v: Letter) -> bool:
        """Whether ``u < v``."""
        return (u, v) in self._relation_set

    def comparable(self, u: Letter, v: Letter) -> bool:
        """Whether ``u < v`` or ``v < u``."""
        return (u, v) in self._relation_set or (v, u) in self._relation_set

    def below(self, v: Letter) -> frozenset:
        """The elements that are strictly smaller than ``v``."""
        return self._below[v]

    def above(self, v: Letter) -> frozenset:
        """The elements that are strictly larger than ``v``."""
        return self._above[v]

    def lower_covers(self, x: Letter) -> List[Letter]:
        """The elements ``w`` such that ``x`` covers ``w``."""
        return [u for (u, v) in self.covers if v == x]

    def upper_covers(self, x: Letter) -> List[Letter]:
        """The elements ``w`` that cover ``x``."""
        return [v for (u, v) in self.covers if u == x]

    def dual(self) -> "Poset":
        """The poset with the reversed order."""
        return Poset(self.elements, [(v, u) for (u, v) in self.relations])

    def is_linear_extension(self, word: Iterable[Letter]) -> bool:
        """Whether ``word`` is a linear extension of this poset."""
        word = tuple(word)
        if len(word) != self.n or set(word) != set(self.elements):
            return False
        position = {v: i for i, v in enumerate(word)}
        return all(position[u] < position[v] for (u, v) in self.relations)

    def linear_extensions(self) -> List[Word]:
        """All linear extensions, in lexicographic order with respect to
        the order of ``elements``."""
        out: List[Word] = []
        word: list = []
        used: set = set()

        def extend() -> None:
            if len(word) == self.n:
                out.append(tuple(word))
                return
            for v in self.elements:
                if v not in used and self._below[v] <= used:
                    word.append(v)
                    used.add(v)
                    extend()
                    word.pop()
                    used.discard(v)

        extend()
        return out

    def __repr__(self) -> str:
        return "Poset(%r, %r)" % (self.elements, self.covers)


def all_posets(n: int) -> Iterator[Poset]:
    """All naturally labeled posets on ``0, ..., n-1``.

    A poset on ``0, ..., n-1`` is naturally labeled if ``i < j`` in the
    poset implies ``i < j`` as integers.  Every poset with ``n`` elements is
    isomorphic to at least one of these, usually to several.  For
    ``n = 1, ..., 6`` there are 1, 2, 7, 40, 357, and 4824 of them.
    """
    pairs = [(i, j) for i in range(n) for j in range(i + 1, n)]
    for mask in range(1 << len(pairs)):
        relations = {pairs[b] for b in range(len(pairs)) if mask >> b & 1}
        if all((u, w) in relations
               for (u, v) in relations
               for w in range(v + 1, n) if (v, w) in relations):
            yield Poset(range(n), relations)

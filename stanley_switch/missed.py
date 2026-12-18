"""Which pairs are missed, in terms of the two words alone (Section 6).

Throughout, ``(U, V)`` is a pair of linear extensions of the poset ``P``
with ``x`` in the same position ``k``, where ``1 < k < n``.  The *end
letters* are the first letter of ``U`` and the last letter of ``V``.
Nothing in this module runs the switch.
"""
from __future__ import annotations

from typing import Dict, Iterable, List, Optional, Sequence, Tuple

from .injection import extensions_by_position
from .posets import Letter, Poset, Relation, Word


def positions(word: Sequence[Letter]) -> Dict[Letter, int]:
    """The position of every letter of ``word``, counted from 1."""
    return {z: i + 1 for i, z in enumerate(word)}


def rectangles(U: Word, V: Word, u: Letter, v: Letter) -> Tuple[frozenset, frozenset]:
    """The sets ``L_uv`` and ``R_uv`` of a relation ``u < v`` (Section 6.1).

    ``L_uv`` consists of the letters to the left of ``v`` in ``U`` and to
    the right of ``u`` in ``V``; ``R_uv`` consists of the letters to the
    right of ``v`` in ``U`` and to the left of ``u`` in ``V``.
    """
    pu, pv = positions(U), positions(V)
    left = frozenset(z for z in U if pu[z] < pu[v] and pv[z] > pv[u])
    right = frozenset(z for z in U if pu[z] > pu[v] and pv[z] < pv[u])
    return left, right


def theta(U: Word, V: Word, u: Letter, v: Letter) -> int:
    """The number ``max(0, U(v) - V(u) - 1)`` of Section 6.2."""
    return max(0, U.index(v) - V.index(u) - 1)


def is_admissible(F: Iterable[Letter], U: Word, V: Word, x: Letter, poset: Poset,
                  covers_only: bool = False) -> bool:
    """Whether the set ``F`` of letters is admissible (Definition 6.1).

    A set that does not contain ``x`` is admissible if every relation
    ``u < v`` with exactly one letter in the set satisfies
    ``|F & L_uv| > |R_uv|``.  With ``covers_only=True`` only the covers
    are examined; by Remark 6.4 this gives the same answer.
    """
    F = frozenset(F)
    if x in F:
        return False
    for (u, v) in (poset.covers if covers_only else poset.relations):
        if (u in F) != (v in F):
            left, right = rectangles(U, V, u, v)
            if len(F & left) <= len(right):
                return False
    return True


def certificate_graph(U: Word, V: Word, x: Letter,
                      poset: Poset) -> Tuple[List[Letter], List[Relation]]:
    """The greedy search of Remark 6.6.

    Start with the single vertex ``x``.  As long as possible, add a letter
    ``z`` that forms a cover ``u < v`` with a vertex ``w``, provided that
    at least ``theta_uv`` vertices lie in ``L_uv``; draw arrows to ``z``
    from ``w`` and from ``theta_uv`` of these vertices.

    Returns the vertices in the order in which they were added, and the
    arrows as pairs ``(parent, child)``.  By Remark 6.6 the set of
    vertices is the final set of marks of the switch.  The graph is a
    certificate graph in the sense of Theorem 6.5 if and only if it
    contains an end letter, that is, if and only if ``(U, V)`` is missed.
    """
    pu, pv = positions(U), positions(V)
    vertices = [x]
    inside = {x}
    arrows: List[Relation] = []
    grew = True
    while grew:
        grew = False
        for (u, v) in poset.covers:
            if (u in inside) == (v in inside):
                continue
            need = max(0, pu[v] - pv[u] - 1)
            in_left = [z for z in vertices if pu[z] < pu[v] and pv[z] > pv[u]]
            if len(in_left) >= need:
                new, old = (u, v) if v in inside else (v, u)
                arrows.append((old, new))
                arrows += [(z, new) for z in in_left[:need]]
                vertices.append(new)
                inside.add(new)
                grew = True
    return vertices, arrows


def marks_without_switch(U: Word, V: Word, x: Letter, poset: Poset) -> frozenset:
    """The final set of marks of the switch, computed from the two words
    by the greedy search of Remark 6.6.  Its complement is the largest
    admissible set (Theorem 6.3)."""
    return frozenset(certificate_graph(U, V, x, poset)[0])


def is_missed_by_words(U: Word, V: Word, x: Letter, poset: Poset) -> bool:
    """Whether ``(U, V)`` is missed, decided without the switch: The pair
    is missed if and only if the greedy search reaches an end letter
    (Theorem 6.5 and Remark 6.6)."""
    marks = marks_without_switch(U, V, x, poset)
    return U[0] in marks or V[-1] in marks


def is_certificate_graph(vertices: Iterable[Letter], arrows: Iterable[Relation],
                         U: Word, V: Word, x: Letter, poset: Poset) -> bool:
    """Whether a directed graph has the properties of Theorem 6.5.

    The graph must have no directed cycles, its vertices must be letters
    of the poset, and

    (i) ``x`` is a vertex, and so is at least one of the two end letters;
    (ii) every vertex ``z`` other than ``x`` has a parent ``w`` such that
    ``z`` and ``w`` are the two letters of a cover ``u < v``, in either
    order, and ``z`` has at least ``theta_uv`` parents in ``L_uv``.
    """
    vertices = set(vertices)
    arrows = set(arrows)
    if not vertices <= set(poset.elements):
        return False
    if any(p not in vertices or c not in vertices for (p, c) in arrows):
        return False
    parents = {z: {p for (p, c) in arrows if c == z} for z in vertices}
    remaining = set(vertices)                 # no directed cycles?
    while remaining:
        sources = {z for z in remaining if not (parents[z] & remaining)}
        if not sources:
            return False
        remaining -= sources
    if x not in vertices or not ({U[0], V[-1]} & vertices):
        return False
    covers = set(poset.covers)
    for z in vertices - {x}:
        for w in parents[z]:
            u, v = (z, w) if (z, w) in covers else (w, z)
            if (u, v) in covers:
                left, _ = rectangles(U, V, u, v)
                if len(parents[z] & left) >= theta(U, V, u, v):
                    break
        else:
            return False
    return True


# ----------------------------------------------------------------------
# Lower bounds for the defect (Theorem 6.9 and Remark 6.10)

Family = Tuple[Letter, List[Word], List[Word]]


def lower_bound_families(poset: Poset, x: Letter, k: int,
                         words: Optional[List[Word]] = None) -> List[Family]:
    """The families of missed pairs of Theorem 6.9.

    For every ``w`` that is covered by ``x`` the result contains a triple
    ``(w, Us, Vs)``: ``Us`` are the words of ``E_k`` whose first
    ``|I_w|`` letters are the letters of ``I_w = {z : z <= w}``, and
    ``Vs`` are the words of ``E_k`` in which all the letters in the
    positions ``V(w), ..., k - 1`` are smaller than ``x``.  Every pair
    ``(U, V)`` with ``U`` in ``Us`` and ``V`` in ``Vs`` is missed.
    ``words`` is the list ``E_k``; it is computed if it is not given.
    """
    if words is None:
        words = extensions_by_position(poset, x)[k]
    below_x = poset.below(x)
    out = []
    for w in poset.lower_covers(x):
        ideal = poset.below(w) | {w}
        Us = [U for U in words if set(U[:len(ideal)]) == ideal]
        Vs = [V for V in words if all(z in below_x for z in V[V.index(w):k - 1])]
        out.append((w, Us, Vs))
    return out


def mirror_families(poset: Poset, x: Letter, k: int,
                    words: Optional[List[Word]] = None) -> List[Family]:
    """The mirror image of ``lower_bound_families`` (Remark 6.10).

    For every ``w`` that covers ``x`` the result contains ``(w, Us, Vs)``:
    ``Vs`` are the words of ``E_k`` whose last ``|J_w|`` letters are the
    letters of ``J_w = {z : z >= w}``, and ``Us`` are the words of ``E_k``
    in which all the letters in the positions ``k + 1, ..., U(w)`` are
    larger than ``x``.
    """
    if words is None:
        words = extensions_by_position(poset, x)[k]
    above_x = poset.above(x)
    out = []
    for w in poset.upper_covers(x):
        filter_ = poset.above(w) | {w}
        Vs = [V for V in words if set(V[poset.n - len(filter_):]) == filter_]
        Us = [U for U in words if all(z in above_x for z in U[k:U.index(w) + 1])]
        out.append((w, Us, Vs))
    return out


def lower_bound(poset: Poset, x: Letter, k: int, words: Optional[List[Word]] = None) -> int:
    """The lower bound of Theorem 6.9 for the defect: the sum of
    ``alpha_w * beta_w`` over the letters ``w`` that are covered by ``x``."""
    return sum(len(Us) * len(Vs) for (_, Us, Vs) in lower_bound_families(poset, x, k, words))


def mirror_lower_bound(poset: Poset, x: Letter, k: int,
                       words: Optional[List[Word]] = None) -> int:
    """The second lower bound for the defect (Remark 6.10)."""
    return sum(len(Us) * len(Vs) for (_, Us, Vs) in mirror_families(poset, x, k, words))


def neighbor_counts(poset: Poset, x: Letter, k: int,
                    words: Optional[List[Word]] = None) -> Tuple[int, int]:
    """The number of words of ``E_k`` in which the left neighbor of ``x``
    is smaller than ``x``, and the number in which the right neighbor is
    larger.  Condition (c) of Theorem 5.1 says that both are zero."""
    if words is None:
        words = extensions_by_position(poset, x)[k]
    lam = sum(1 for W in words if poset.less(W[k - 2], x))
    rho = sum(1 for W in words if poset.less(x, W[k]))
    return lam, rho

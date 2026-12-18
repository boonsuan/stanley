"""The functions of the package, compared with each other and with the
definitions on all posets with at most four elements."""
import unittest
from itertools import combinations

from stanley_switch import (BLANK, Poset, all_posets, defect, extensions_by_position,
                            final_marks, image_test, is_admissible, is_missed,
                            is_missed_by_words, lower_bound, marks_without_switch,
                            mirror_lower_bound, missed_pairs, phi, positions, preimage,
                            rank_injection, rank_preimage, rectangles,
                            satisfies_hypothesis, switch, theta)

SMALL = [poset for n in range(1, 5) for poset in all_posets(n)]


def cases():
    """All (poset, x, k, E) with 1 < k < n."""
    for poset in SMALL:
        for x in poset.elements:
            E = extensions_by_position(poset, x)
            for k in range(2, poset.n):
                yield poset, x, k, E


class Posets(unittest.TestCase):

    def test_number_of_posets(self):
        self.assertEqual([sum(1 for _ in all_posets(n)) for n in range(1, 6)],
                         [1, 2, 7, 40, 357])

    def test_transitive_closure_and_covers(self):
        P = Poset("abcd", [("a", "b"), ("b", "c")])
        self.assertEqual(P.relations, (("a", "b"), ("a", "c"), ("b", "c")))
        self.assertEqual(P.covers, (("a", "b"), ("b", "c")))
        self.assertTrue(P.less("a", "c") and not P.less("c", "a"))
        self.assertTrue(P.comparable("c", "a") and not P.comparable("a", "d"))
        self.assertEqual(P.below("c"), {"a", "b"})
        self.assertEqual(P.above("a"), {"b", "c"})
        self.assertEqual(P.lower_covers("c"), ["b"])
        self.assertEqual(P.upper_covers("a"), ["b"])
        self.assertEqual(P.dual().relations, (("b", "a"), ("c", "a"), ("c", "b")))
        self.assertEqual(Poset.from_chains("abcd", "a<b<c").relations, P.relations)

    def test_linear_extensions(self):
        P = Poset("abcd", [("a", "b"), ("b", "c")])
        words = P.linear_extensions()
        self.assertEqual(["".join(w) for w in words], ["abcd", "abdc", "adbc", "dabc"])
        self.assertTrue(all(P.is_linear_extension(w) for w in words))
        self.assertFalse(P.is_linear_extension("bacd"))
        self.assertFalse(P.is_linear_extension("abc"))

    def test_invalid_posets(self):
        with self.assertRaises(ValueError):
            Poset("ab", [("a", "b"), ("b", "a")])
        with self.assertRaises(ValueError):
            Poset("ab", [("a", "c")])
        with self.assertRaises(ValueError):
            Poset("aa")


class Injection(unittest.TestCase):

    def test_phi_is_an_injection_with_the_stated_inverse(self):
        for poset, x, k, E in cases():
            image = {}
            for G in E[k - 1]:
                for H in E[k + 1]:
                    U, V = phi(G, H, x, poset)
                    self.assertTrue(U in E[k] and V in E[k])
                    self.assertNotIn((U, V), image)
                    image[U, V] = (G, H)
            for U in E[k]:
                for V in E[k]:
                    self.assertEqual(preimage(U, V, x, poset), image.get((U, V)))
                    self.assertEqual(is_missed(U, V, x, poset), (U, V) not in image)
            self.assertEqual(len(missed_pairs(poset, x, k)), defect(poset, x, k))
            self.assertEqual(defect(poset, x, k), len(E[k]) ** 2 - len(image))

    def test_invalid_arguments(self):
        P = Poset.from_chains("axybc", "a<x<y")
        with self.assertRaises(ValueError):
            phi("axybc", "baxyc", "x", P)           # positions 2 and 3
        with self.assertRaises(ValueError):
            phi("xaybc", "bcaxy", "x", P)           # not a linear extension
        with self.assertRaises(ValueError):
            image_test("abxyc", "axbyc", "x", P)    # positions 3 and 2
        with self.assertRaises(ValueError):
            defect(P, "x", 1)
        with self.assertRaises(ValueError):         # illegal rows, see Lemma 2.2
            switch(tuple("yxa"), tuple("axy"), {"x"}, Poset.from_chains("axy", "a<x<y"))

    def test_hypothesis(self):
        self.assertTrue(satisfies_hypothesis(tuple("ab"), tuple("ba"), {"a"}))
        self.assertFalse(satisfies_hypothesis(tuple("ab"), tuple("ba"), {"b"}))


class MissedPairs(unittest.TestCase):

    def test_section_6_against_the_switch(self):
        for poset, x, k, E in cases():
            others = [z for z in poset.elements if z != x]
            for U in E[k]:
                for V in E[k]:
                    C = final_marks(U, V, x, poset)
                    self.assertEqual(marks_without_switch(U, V, x, poset), C)
                    self.assertEqual(is_missed_by_words(U, V, x, poset),
                                     is_missed(U, V, x, poset))
                    admissible = [frozenset(F) for size in range(len(others) + 1)
                                  for F in combinations(others, size)
                                  if is_admissible(F, U, V, x, poset)]
                    self.assertEqual(admissible,
                                     [frozenset(F) for size in range(len(others) + 1)
                                      for F in combinations(others, size)
                                      if is_admissible(F, U, V, x, poset, covers_only=True)])
                    largest = frozenset(poset.elements) - C
                    self.assertIn(largest, admissible)
                    self.assertTrue(all(F <= largest for F in admissible))
                    self.assertFalse(is_admissible(largest | {x}, U, V, x, poset))
                    ends = {U[0], V[-1]}
                    self.assertEqual(is_missed(U, V, x, poset),
                                     not any(ends <= F for F in admissible))

    def test_rectangles(self):
        for poset, x, k, E in cases():
            for U in E[k]:
                for V in E[k]:
                    pu, pv = positions(U), positions(V)
                    for (u, v) in poset.relations:
                        left, right = rectangles(U, V, u, v)
                        self.assertEqual(len(left) - len(right), pu[v] - 1 - pv[u])
                        self.assertEqual(theta(U, V, u, v), max(0, pu[v] - pv[u] - 1))

    def test_bounds(self):
        for poset, x, k, E in cases():
            d = defect(poset, x, k)
            self.assertLessEqual(lower_bound(poset, x, k), d)
            self.assertLessEqual(mirror_lower_bound(poset, x, k), d)


class RankInequality(unittest.TestCase):

    def test_rank_injection(self):
        for poset in SMALL:
            n = poset.n
            for x in poset.elements:
                E = extensions_by_position(poset, x)
                E[0] = []
                for i in range(1, n + 1):
                    for j in range(i + 1, n + 1):
                        image = {}
                        for H in E[j]:
                            for column in range(1, j + 1):
                                if column == i:
                                    continue
                                for W in (E[i - 1] if column < i else E[i]):
                                    R = W[:column - 1] + (BLANK,) + W[column - 1:]
                                    U, T = rank_injection(R, H, x, poset)
                                    self.assertIn(U, E[i])
                                    self.assertEqual(T.index(x) + 1, j)
                                    self.assertLess(T.index(BLANK) + 1, j)
                                    self.assertNotIn((U, T), image)
                                    image[U, T] = (R, H)
                        for U in E[i]:
                            for V in E[j - 1]:
                                for column in range(1, j):
                                    T = V[:column - 1] + (BLANK,) + V[column - 1:]
                                    self.assertEqual(rank_preimage(U, T, x, poset),
                                                     image.get((U, T)))


if __name__ == "__main__":
    unittest.main()

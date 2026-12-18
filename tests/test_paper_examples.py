"""The facts that the paper quotes about its examples.

Each test names the place in the paper where the fact is stated.
"""
import unittest

from checks.bounds import remark_6_11_example
from stanley_switch import (BLANK, Poset, all_outcomes, certificate_graph, defect,
                            extensions_by_position, forced_letters, image_test,
                            is_admissible, is_certificate_graph, is_missed, lower_bound,
                            mirror_lower_bound, missed_pairs, neighbor_counts, phi,
                            position_counts, preimage, rectangles, switch, theta,
                            trial_exchange)


def word(text):
    """'_axybc' -> a row, with '_' for the blank"""
    return tuple(BLANK if ch == "_" else ch for ch in text)


def text(row):
    return "".join(str(v) for v in row)


RUNNING = Poset.from_chains("axybc", "a<x<y")


class RunningExample(unittest.TestCase):

    def test_example_1_1_counts(self):
        self.assertEqual(len(RUNNING.linear_extensions()), 20)
        self.assertEqual(position_counts(RUNNING, "x"), [0, 6, 8, 6, 0])
        self.assertEqual(position_counts(RUNNING, "x"),
                         [2 * (k - 1) * (5 - k) for k in range(1, 6)])
        self.assertEqual(defect(RUNNING, "x", 3), 64 - 36)

    def test_example_2_4_the_switch(self):
        top, bottom = word("_axybc"), word("bcaxy_")
        first = trial_exchange(top, bottom, {"x"})
        self.assertEqual((text(first[0]), text(first[1])), ("bcxay_", "_ayxbc"))
        self.assertEqual(forced_letters(top, bottom, {"x"}, RUNNING), {"a", "y"})
        second = trial_exchange(top, bottom, {"a", "x"})
        self.assertEqual((text(second[0]), text(second[1])), ("baxcy_", "_yaxbc"))
        self.assertEqual(forced_letters(top, bottom, {"a", "x"}, RUNNING), {"y"})
        self.assertEqual(forced_letters(top, bottom, {"x", "y"}, RUNNING), {"a"})
        outcomes = all_outcomes(top, bottom, {"x"}, RUNNING)
        self.assertEqual(len(outcomes), 1)
        (new_top, new_bottom, marks), = outcomes
        self.assertEqual((text(new_top), text(new_bottom)), ("baxyc_", "_baxyc"))
        self.assertEqual(marks, {"a", "x", "y"})

    def test_column_bounds_after_theorem_2_5(self):
        # "c passes from column 2 of the original bottom row to column 5 of
        # the final top row"
        top, bottom = word("_axybc"), word("bcaxy_")
        out = switch(top, bottom, {"x"}, RUNNING)
        self.assertEqual(bottom.index("c") + 1, 2)
        self.assertEqual(out.top.index("c") + 1, 5)

    def test_definition_4_1_phi(self):
        U, V = phi("axybc", "bcaxy", "x", RUNNING)
        self.assertEqual((text(U), text(V)), ("baxyc", "baxyc"))
        self.assertEqual(preimage(U, V, "x", RUNNING), (tuple("axybc"), tuple("bcaxy")))

    def test_figure_5_the_test_for_the_image(self):
        accepted = image_test("baxyc", "baxyc", "x", RUNNING)
        self.assertTrue(accepted.in_image)
        rejected = image_test("abxyc", "baxyc", "x", RUNNING)
        self.assertFalse(rejected.in_image)
        self.assertIn("a", rejected.marks)            # "the first letter a becomes marked"

    def test_section_4_3_missed_pairs(self):
        self.assertEqual(len(missed_pairs(RUNNING, "x", 3)), 28)

    def test_example_6_7_the_rule(self):
        words = extensions_by_position(RUNNING, "x")[3]
        self.assertEqual(len(words), 8)
        first = [(U, V) for U in words for V in words if U[0] == "a" and V[1] == "a"]
        second = [(U, V) for U in words for V in words if V[-1] == "y" and U[3] == "y"]
        self.assertEqual((len(first), len(second), len(set(first) & set(second))), (16, 16, 4))
        for U in words:
            for V in words:
                rule = (U[0] == "a" and V[1] == "a") or (V[-1] == "y" and U[3] == "y")
                self.assertEqual(is_missed(U, V, "x", RUNNING), rule)

    def test_figure_7a(self):
        U, V = tuple("abxyc"), tuple("baxyc")
        self.assertEqual(rectangles(U, V, "a", "x"), (frozenset(), frozenset()))
        vertices, arrows = certificate_graph(U, V, "x", RUNNING)
        self.assertEqual(set(vertices), {"a", "x", "y"})
        self.assertEqual(set(arrows), {("x", "a"), ("x", "y")})
        self.assertTrue(is_certificate_graph(vertices, arrows, U, V, "x", RUNNING))

    def test_remark_6_10_bounds(self):
        self.assertEqual(lower_bound(RUNNING, "x", 3), 16)
        self.assertEqual(mirror_lower_bound(RUNNING, "x", 3), 16)

    def test_theorem_7_1_rank_inequality(self):
        # "with i = 3 and j = 4, it reads 3*8*8 >= (2*6 + 1*8)*6"
        a = [0] + position_counts(RUNNING, "x")
        i, j = 3, 4
        left = (j - 1) * a[i] * a[j - 1]
        right = ((i - 1) * a[i - 1] + (j - i) * a[i]) * a[j]
        self.assertEqual((left, right), (192, 120))


class OtherExamples(unittest.TestCase):

    def test_remark_2_6_the_two_rows(self):
        # "The trial exchange of the pair (B, A) with marks M is the pair
        # (B_M, A_M)", in the running example with a blank
        top, bottom = word("_axybc"), word("bcaxy_")
        for marks in ({"x"}, {"a", "x"}, {"a", "x", "y"}):
            new_top, new_bottom = trial_exchange(top, bottom, marks)
            self.assertEqual(trial_exchange(bottom, top, marks), (new_bottom, new_top))
        # the switch on (B, A): the same final marks, the rows exchanged
        out = switch(top, bottom, {"x"}, RUNNING)
        (back,) = all_outcomes(bottom, top, {"x"}, RUNNING)
        self.assertEqual(back, (out.bottom, out.top, out.marks))

    def test_remark_2_6_example(self):
        Q = Poset("ux")
        (top, bottom, marks), = all_outcomes(tuple("ux"), tuple("xu"), {"x"}, Q)
        # "The first trial returns (A, B) itself, which is legal."
        self.assertEqual((text(top), text(bottom)), ("ux", "xu"))
        self.assertEqual(marks, {"x"})
        # u stays in column 1 of the top row, although it is in column 2 of B
        self.assertLess(top.index("u"), tuple("xu").index("u"))

    def test_section_8_1_a_fixed_letter_moves(self):
        P = Poset.from_chains("xybcz", "x<y")
        G, H = tuple("xybzc"), tuple("bcxzy")
        # "The letter z is in position 4 of both words."
        self.assertEqual((G.index("z") + 1, H.index("z") + 1), (4, 4))
        # "The switch marks y"
        (_, _, marks), = all_outcomes(word("_xybzc"), word("bcxzy_"), {"x"}, P)
        self.assertEqual(marks, {"x", "y"})
        # "Phi(G, H) = (bxycz, bxzyc)": z is now in positions 5 and 3
        U, V = phi(G, H, "x", P)
        self.assertEqual((text(U), text(V)), ("bxycz", "bxzyc"))
        self.assertEqual((U.index("z") + 1, V.index("z") + 1), (5, 3))

    def test_two_initial_marks_of_opposite_kinds(self):
        # not in the paper, whose switch has one initial mark: with two
        # initial marks of opposite kinds the final marks depend on the run
        Q = Poset(["u1", "u2", "v1", "v2"], [("u1", "v1"), ("u2", "v2")])
        A = ("u1", "u2", "v1", "v2")
        B = ("u2", "v2", "u1", "v1")
        S = {"u2", "v1"}
        # A(u_2) > B(u_2) and A(v_1) < B(v_1)
        self.assertGreater(A.index("u2"), B.index("u2"))
        self.assertLess(A.index("v1"), B.index("v1"))
        self.assertEqual(trial_exchange(A, B, S),
                         (("v2", "u2", "v1", "u1"), ("u2", "u1", "v2", "v1")))
        self.assertEqual(forced_letters(A, B, S, Q), {"u1", "v2"})
        # as soon as one of them is marked, the trial is legal
        final_marks = {outcome.marks for outcome in all_outcomes(A, B, S, Q)}
        self.assertEqual(final_marks, {frozenset(S | {"u1"}), frozenset(S | {"v2"})})

    def test_example_6_8(self):
        P = Poset.from_chains("abxcd", "a<x", "b<x")
        U, V = tuple("acbxd"), tuple("cabxd")
        self.assertEqual(theta(U, V, "b", "x"), 0)
        self.assertEqual(theta(U, V, "a", "x"), 1)
        self.assertEqual(rectangles(U, V, "a", "x")[0], {"b"})
        arrows = [("x", "b"), ("x", "a"), ("b", "a")]
        self.assertTrue(is_certificate_graph("xba", arrows, U, V, "x", P))
        self.assertFalse(is_certificate_graph("xa", [("x", "a")], U, V, "x", P))
        self.assertTrue(is_missed(U, V, "x", P))
        # "The first trial violates only the relation b < x, and a becomes
        # forced once b is marked."
        top, bottom = U + (BLANK,), (BLANK,) + V
        self.assertEqual(forced_letters(top, bottom, {"x"}, P), {"b"})
        self.assertEqual(forced_letters(top, bottom, {"x", "b"}, P), {"a"})

    def test_remark_6_11_example(self):
        self.assertEqual([remark_6_11_example(d)["ratio"] for d in (1, 2, 3)], [2, 6, 20])

    def test_theorem_1_5_on_one_pair(self):
        # a single admissible set with both end letters shows that a pair is
        # in the image
        U = V = tuple("baxyc")
        self.assertFalse(is_missed(U, V, "x", RUNNING))
        self.assertTrue(is_admissible({"b", "c"}, U, V, "x", RUNNING))
        self.assertEqual(neighbor_counts(RUNNING, "x", 3), (4, 4))


if __name__ == "__main__":
    unittest.main()

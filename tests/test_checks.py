"""Every exhaustive check, on all posets with at most four elements.

The counts for four elements are compared with the counts of the first
run, so that an accidental change in what a check examines is noticed.
"""
import unittest

from checks import (bounds, equality, further_injections, injection, missed_pairs,
                    proof_steps, reversed_hypothesis, switch_lemma)


class SmallPosets(unittest.TestCase):

    def test_switch_lemma(self):
        for n in (1, 2, 3):
            switch_lemma.run(n)
        self.assertEqual(switch_lemma.run(4), dict(posets=40, triples=17504))

    def test_reversed_hypothesis(self):
        for n in (1, 2, 3):
            reversed_hypothesis.run(n)
        self.assertEqual(reversed_hypothesis.run(4),
                         dict(posets=40, trial_exchanges=38464, cases=3136,
                              letters_where_d_fails=5764))

    def test_proof_steps(self):
        for n in (1, 2, 3):
            proof_steps.run(n)
        self.assertEqual(proof_steps.run(4),
                         dict(mark_sets=16012, crossing_instances=11066,
                              persistence_instances=32149, mirror_instances=1200))
        self.assertEqual(proof_steps.run(4, sampled_only=True)["mark_sets"], 0)

    def test_injection(self):
        for n in (1, 2, 3):
            injection.run(n)
        self.assertEqual(injection.run(4),
                         dict(posets=40, forward_runs=902, image_tests=1376,
                              cases_with_positive_defect=180, cases_with_equality=68))

    def test_equality(self):
        for n in (1, 2, 3):
            equality.run(n)
        self.assertEqual(equality.run(4), dict(cases=248, explicit_missed_pairs=284))

    def test_missed_pairs(self):
        for n in (1, 2, 3):
            missed_pairs.run(n)
        self.assertEqual(missed_pairs.run(4),
                         dict(posets=40, pairs=1376, missed_pairs=474,
                              reachable_mark_sets=2442, split_relations=1952,
                              subsets=11008, family_pairs=236, mirror_family_pairs=236))
        self.assertEqual(missed_pairs.run(4, step=3)["posets"], 14)

    def test_bounds(self):
        for n in (1, 2, 3):
            bounds.run(n)
        self.assertEqual(bounds.run(4), dict(cases=320, cases_with_positive_defect=180))

    def test_further_injections(self):
        for n in (1, 2, 3):
            further_injections.run(n)
        self.assertEqual(further_injections.run(4),
                         dict(rank_cases=960, rank_runs=6255, rank_image_tests=8891))
        self.assertEqual(further_injections.run(4, count_only=True)["rank_runs"], 0)


if __name__ == "__main__":
    unittest.main()

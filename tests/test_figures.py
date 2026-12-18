"""The figure files in figures/generated/ are what the generator produces."""
import unittest

from figures import make_figures


class Figures(unittest.TestCase):

    def test_generated_files_are_up_to_date(self):
        self.assertEqual(make_figures.check_files(), [])

    def test_all_eight_figures(self):
        figures = make_figures.generate()
        self.assertEqual(list(figures), ["slide", "example", "diamond", "coords",
                                         "test", "grid", "plot", "rank"])
        for code in figures.values():
            self.assertTrue(code.startswith(r"\begin{tikzpicture}"))
            self.assertTrue(code.endswith(r"\end{tikzpicture}"))


if __name__ == "__main__":
    unittest.main()

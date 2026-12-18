"""The examples in README.md and in the docstrings give what they show."""
import doctest
import unittest
from pathlib import Path

import stanley_switch.injection
import stanley_switch.posets


class Examples(unittest.TestCase):

    def test_readme(self):
        readme = Path(__file__).resolve().parent.parent / "README.md"
        result = doctest.testfile(str(readme), module_relative=False)
        self.assertGreater(result.attempted, 10)
        self.assertEqual(result.failed, 0)

    def test_docstrings(self):
        for module in (stanley_switch.posets, stanley_switch.injection):
            result = doctest.testmod(module)
            self.assertGreater(result.attempted, 0)
            self.assertEqual(result.failed, 0)


if __name__ == "__main__":
    unittest.main()

"""Run a preset list of checks.

    python -m checks quick    all checks on the posets with at most 4 elements
                              (a few seconds)
    python -m checks full     the runs that are listed in checks/README.md
                              (about ten minutes)
"""
from __future__ import annotations

import sys

from . import (bounds, equality, further_injections, injection, missed_pairs, proof_steps,
               reversed_hypothesis, switch_lemma)
from ._cli import timed

QUICK = [(module, n, {})
         for n in (2, 3, 4)
         for module in (switch_lemma, reversed_hypothesis, proof_steps, injection, equality,
                        missed_pairs, bounds, further_injections)]

FULL = [
    (switch_lemma, 5, {}),
    (reversed_hypothesis, 5, {}),
    (proof_steps, 5, {}),
    (proof_steps, 6, {"sampled_only": True}),
    (injection, 6, {}),
    (equality, 6, {}),
    (missed_pairs, 5, {}),
    (missed_pairs, 6, {}),
    (bounds, 6, {}),
    (further_injections, 5, {}),
    (further_injections, 6, {"count_only": True}),
]


def main() -> None:
    presets = {"quick": QUICK, "full": FULL}
    if len(sys.argv) != 2 or sys.argv[1] not in presets:
        sys.exit(__doc__)
    for module, n, options in presets[sys.argv[1]]:
        timed(module.__name__.split(".")[-1], module.run, n, **options)
    for d in (1, 2, 3):
        bounds.remark_6_11_example(d)
    print("Remark 6.11, the example for d = 1, 2, 3: confirmed")


if __name__ == "__main__":
    main()

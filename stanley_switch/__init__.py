"""Code for the paper "An injection for Stanley's inequality".

Modules, in the order of the paper:

``posets``     finite posets and linear extensions (Section 1.3)
``switch``     the trial exchange and the switch (Section 2)
``injection``  the injection and the test for its image (Section 4)
``missed``     the missed pairs in terms of the two words (Section 6)
``further``    the injection for the rank inequality (Section 7)
"""
from .posets import Poset, all_posets
from .switch import (BLANK, SwitchResult, all_outcomes, coordinates, forced_letters,
                     is_legal, satisfies_hypothesis, switch, trial_exchange,
                     violated_relations, violations_in_row)
from .injection import (ImageTest, defect, extensions_by_position, final_marks,
                        image_test, is_missed, missed_pairs, pad_left, pad_right, phi,
                        position_counts, preimage)
from .missed import (certificate_graph, is_admissible, is_certificate_graph,
                     is_missed_by_words, lower_bound, lower_bound_families,
                     marks_without_switch, mirror_families, mirror_lower_bound,
                     neighbor_counts, positions, rectangles, theta)
from .further import rank_injection, rank_preimage

__version__ = "0.1.0"

"""Exhaustive checks of the statements of the paper on all small posets.

Every module has a function ``run(n)`` that examines all posets with ``n``
elements and returns a dictionary of counts, and can be run as a program,
for example ``python -m checks.switch_lemma 5``.  See ``checks/README.md``
for the statement that each module checks.
"""
if not __debug__:
    raise RuntimeError("The checks are assert statements. Run Python without -O.")

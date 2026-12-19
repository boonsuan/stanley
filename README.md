# An injection for Stanley's inequality: code

This repository contains the programs that accompany the paper
[*An injection for Stanley's inequality*](https://hexagonmath.org/2612.03961).
It has four parts:

- a small Python package, `stanley_switch`, with the switch, the injection,
  and the test for its image;
- exhaustive checks of the statements of the paper on all small posets;
- the program that generates the eight figures of the paper;
- a formalization of Sections 2 to 7 of the paper in Lean 4, in the folder
  `lean/`.

The first three parts are plain Python with the standard library only.

The checks examine posets with at most six elements. The formalization
covers all finite posets: Lean checks the proofs of the Switch Lemma, of
the injection, of Stanley's inequality, and of the results of Sections 5
to 7.
[`lean/README.md`](lean/README.md) says exactly what is proved there and
what is not, and how to check it: a reader needs to read only the
statements in [`lean/Challenge.lean`](lean/Challenge.lean).

## What the paper is about

Let *P* be a finite poset with *n* elements, and fix an element *x*. Let
*a_k* be the number of linear extensions of *P* in which *x* is in
position *k*. Stanley's inequality says that *a_k*² ≥ *a_{k−1}* *a_{k+1}*
for 1 < *k* < *n*. The paper proves it by an explicit injection

> Φ: *E_{k−1}* × *E_{k+1}* → *E_k* × *E_k*,

where *E_k* is the set of linear extensions with *x* in position *k*. The
injection is computed by a procedure called the *switch*. The same
procedure decides whether a given pair lies in the image of Φ. The pairs
outside the image are called *missed*; their number is the defect
*a_k*² − *a_{k−1}* *a_{k+1}* of the inequality.

## Quick start

Python 3.9 or later is enough. Nothing has to be installed. Run the
commands from the top folder of the repository.

```
python3 -m unittest            # the quick tests, about one second
python3 -m checks quick        # every check on all posets with at most 4 elements
python3 -m checks full         # the runs listed in checks/README.md, about 10 minutes
```

The running example of the paper is the poset on *a*, *x*, *y*, *b*, *c*
whose only relations are *a* < *x* < *y*:

```python
>>> from stanley_switch import Poset, position_counts, defect, phi, preimage, is_missed
>>> P = Poset.from_chains("axybc", "a<x<y")
>>> position_counts(P, "x")                   # a_1, ..., a_5
[0, 6, 8, 6, 0]
>>> defect(P, "x", 3)                         # 8*8 - 6*6
28
>>> U, V = phi("axybc", "bcaxy", "x", P)      # x is in positions 2 and 4
>>> "".join(U), "".join(V)                    # now x is in position 3 both times
('baxyc', 'baxyc')
>>> preimage(U, V, "x", P) == (tuple("axybc"), tuple("bcaxy"))
True
>>> is_missed("abxyc", "baxyc", "x", P)       # the pair of Figure 5(b)
True

```

The injection is the switch, applied to the two words with a blank added:

```python
>>> from stanley_switch import BLANK, switch
>>> top = (BLANK,) + tuple("axybc")
>>> bottom = tuple("bcaxy") + (BLANK,)
>>> result = switch(top, bottom, {"x"}, P)
>>> "".join(map(str, result.top)), "".join(map(str, result.bottom))
('baxyc_', '_baxyc')
>>> sorted(result.marks)                      # the final set of marks
['a', 'x', 'y']

```

Section 6 of the paper describes the missed pairs without running the
switch:

```python
>>> from stanley_switch import certificate_graph, is_missed_by_words
>>> is_missed_by_words("abxyc", "baxyc", "x", P)
True
>>> certificate_graph("abxyc", "baxyc", "x", P)   # vertices, arrows (parent, child)
(['x', 'a', 'y'], [('x', 'a'), ('x', 'y')])

```

## Layout

| Folder | Contents |
|---|---|
| `stanley_switch/` | The package. One module for each part of the paper; see the next table. |
| `checks/` | Exhaustive checks on all posets with a given number of elements. [`checks/README.md`](checks/README.md) says which statement each check examines, what was run, and what is not covered. |
| `tests/` | Quick tests: the facts that the paper quotes about its examples, the package compared with the definitions on posets with at most four elements, and every check on posets with at most four elements. |
| `figures/` | The generator of the figures, the generated TikZ code, and a file that shows the figures on their own. See [`figures/README.md`](figures/README.md). |
| `lean/` | The formalization in Lean 4 with Mathlib. See [`lean/README.md`](lean/README.md). |
| `.github/workflows/` | The checks that run on every push: the quick tests, the Lean build and its linters, and the trusted checks of the formalization. |

## Where the statements of the paper are in the code

The numbers are those of the version of the paper dated December 18, 2026.

| Paper | Code | Check |
|---|---|---|
| Section 1.3: posets, linear extensions, *E_k*, *a_k* | `posets.Poset`, `Poset.linear_extensions`, `injection.extensions_by_position`, `injection.position_counts` | |
| Definition 2.1: trial exchange | `switch.trial_exchange` | |
| Definition 2.3: the switch, forced letters | `switch.switch`, `switch.forced_letters`, `switch.all_outcomes` (every run) | |
| Theorem 2.5: Switch Lemma | | `checks.switch_lemma` |
| Remark 2.6: the role of the hypothesis | | `checks.reversed_hypothesis` |
| Definition 3.1: coordinates | `switch.coordinates` | |
| Section 3: the steps of the proof | | `checks.proof_steps` |
| Definition 4.1: the injection Φ | `injection.phi` | `checks.injection` |
| Proposition 4.4: test for the image | `injection.image_test`, `injection.preimage`, `injection.is_missed` | `checks.injection` |
| Proposition 4.5: missed pairs and marks | `injection.final_marks` | `checks.injection` |
| Theorems 1.2 and 1.3: the inequality, the injection | `injection.defect`, `injection.missed_pairs` | `checks.injection` |
| Theorem 5.1: cases of equality | | `checks.equality` |
| Section 6.1: the sets *L_uv* and *R_uv*, admissible sets | `missed.rectangles`, `missed.is_admissible` | `checks.missed_pairs` |
| Theorems 1.5 and 6.3: the missed pairs without the switch | `missed.marks_without_switch`, `missed.is_missed_by_words` | `checks.missed_pairs` |
| Theorem 6.5, Remark 6.6: certificate graph, greedy search | `missed.certificate_graph`, `missed.is_certificate_graph` | `checks.missed_pairs` |
| Theorem 6.9, Remarks 6.10 and 6.11: lower bounds for the defect | `missed.lower_bound`, `missed.mirror_lower_bound` | `checks.missed_pairs`, `checks.bounds` |
| Theorems 7.1 and 7.2: the rank inequality and its injection | `further.rank_injection`, `further.rank_preimage` | `checks.further_injections` |

The implementation follows the definitions of the paper word for word. It
is meant to be read next to the paper and makes no attempt to be fast.

The switch of the paper has one initial mark *x*. The function
`switch.switch` takes a set of initial marks, and the switch of the paper
is the call with the set `{x}`, as in the example above.

## Requirements

- Python 3.9 or later, standard library only. The quick tests pass on
  Python 3.9, 3.12, 3.13, 3.14, and 3.15. The exhaustive checks were run
  with Python 3.14, which is the version named in `.python-version`.
- Optional: `pip install -e .` makes the package `stanley_switch`
  importable from anywhere. The commands above do not need it.
- For the figures only: a TeX distribution with TikZ.

## License

The code is released under the MIT license; see [`LICENSE`](LICENSE).

## Statement on AI use

The programs in this repository were written by Claude Fable 5.2
(Anthropic), and the Lean formalization by Claude Fable 5.2 and Claude
Opus 5.5 (Anthropic). The statement on AI use in the paper says who found
and who checked the mathematics.

# Figures

The eight figures of the paper are TikZ pictures. Their code is generated
by `make_figures.py` from the computations of the package
`stanley_switch`: Every row of tiles, every mark, every coordinate, and
every arrow is computed, and nothing is typed by hand. Each figure function
also asserts the facts that the caption and the text of the paper quote
about the figure. For example, the function for Figure 6 asserts that
exactly 28 of the 64 pairs are missed.

Do not edit the generated code by hand. Edit the generator.

## Files

| File | Contents |
|---|---|
| `make_figures.py` | The generator. |
| `generated/<name>.tikz` | The generated code of each figure. |
| `figures.tex` | A LaTeX file that shows the eight figures on their own, one to a page. |

| Figure in the paper | Name | Shows |
|---|---|---|
| 1 | `slide` | The slide fails. |
| 2 | `example` | The running example: the poset and the numbers *a_k*. |
| 3 | `diamond` | The switch on the running example, with both orders of marking. |
| 4 | `coords` | The coordinates of Section 3. |
| 5 | `test` | The test for the image: one pair in the image, one missed pair. |
| 6 | `grid` | All 64 pairs of the running example for *k* = 3. |
| 7 | `plot` | Two missed pairs with their rectangles and certificate graphs. |
| 8 | `rank` | The injection for the rank inequality (a schematic picture). |

## Commands

Run them from the top folder of the repository.

```
python3 -m figures.make_figures                        # write figures/generated/
python3 -m figures.make_figures --check                # are the files up to date?
python3 -m figures.make_figures --inject paper.tex     # rewrite the figures in the paper
```

With `--inject`, the generator replaces the code between the lines
`% BEGIN GENERATED FIGURE <name>` and `% END GENERATED FIGURE <name>` in
the source of the paper, and it leaves the rest of the file alone.

To look at the figures:

```
cd figures
pdflatex figures.tex
```

`figures.tex` needs a TeX distribution with TikZ. Its class, fonts, and
TikZ styles are copies of those in the preamble of the paper. It also
contains the paper's short patch of PGF that removes a stray point from
every circle and rounded rectangle; some PDF viewers draw that point as a
dot.

## What was verified

On December 18, 2026, the generator reproduced the eight figure blocks in
the source of the paper byte for byte, and `figures.tex` compiled without
warnings (pdfTeX, TeX Live 2026). The quick tests check that the files in
`generated/` are what the generator produces.

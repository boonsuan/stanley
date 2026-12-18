"""Generate the TikZ code of the eight figures of the paper.

    python -m figures.make_figures
        write figures/generated/<name>.tikz for every figure

    python -m figures.make_figures --check
        verify that the files in figures/generated/ are up to date

    python -m figures.make_figures --inject path/to/paper.tex
        replace, in the source of the paper, the code between the lines
            % BEGIN GENERATED FIGURE <name>
            % END GENERATED FIGURE <name>

Every row of tiles, every mark, every coordinate, and every arrow is
computed with the package ``stanley_switch``; nothing is typed by hand.
Each function also asserts the facts that the captions and the text of the
paper quote, so a figure cannot silently disagree with the mathematics.

The pictures use the TikZ styles that are defined in ``figures/figures.tex``
(a copy of the styles in the preamble of the paper).
"""
from __future__ import annotations

import argparse
import re
import sys
from fractions import Fraction
from pathlib import Path

from stanley_switch import (BLANK, Poset, certificate_graph, coordinates, switch,
                            trial_exchange, violations_in_row)

if not __debug__:
    raise RuntimeError("The figures are verified by assert statements. Run Python without -O.")

# ---- the running example: a < x < y, with b and c incomparable to everything
NAMES = 'axybc'
a, x, y, b, c = NAMES
RUNNING = Poset.from_chains(NAMES, 'a<x<y')
PITCH = 0.66                              # distance between tile centers, cm

# the figures in the order of the paper (Figures 1 to 8)
ORDER = ['slide', 'example', 'diamond', 'coords', 'test', 'grid', 'plot', 'rank']
GENERATED = Path(__file__).resolve().parent / 'generated'


def tex(v):
    return '' if v is BLANK else '$%s$' % v


def W(s):
    """word from a string such as '_axybc'"""
    return tuple(BLANK if ch == '_' else ch for ch in s)


def row(word, x0, y0, marks=(), forced=(), prefix=None):
    """one row of tiles; x0 is the center of the first tile"""
    out = []
    for i, v in enumerate(word):
        style = 'btile' if v is BLANK else ('mtile' if v in marks else 'tile')
        if v in forced:
            style += ',forced'
        name = '(%s%d)' % (prefix, i + 1) if prefix else ''
        out.append(r'\node[%s] %s at (%.3f,%.3f) {%s};' % (style, name, x0 + i * PITCH, y0, tex(v)))
    return out


def pair(A, B, xc, yc, marks=(), forcedA=(), forcedB=(), prefix=None):
    """two rows, horizontally centered at xc, top row at height yc"""
    x0 = xc - (len(A) - 1) * PITCH / 2
    return row(A, x0, yc, marks, forcedA, prefix and prefix + 't') + \
        row(B, x0, yc - 0.72, marks, forcedB, prefix and prefix + 'b')


def relname(u, v):
    return '$%s<%s$' % (u, v)


def trial_state(A, B, M):
    """trial exchange and the letters that are out of order in each row"""
    A2, B2 = trial_exchange(A, B, M)
    top = violations_in_row(A2, RUNNING)
    bot = violations_in_row(B2, RUNNING)
    fA = {u if u not in M else v for (u, v) in top}
    fB = {u if u not in M else v for (u, v) in bot}
    return A2, B2, top, bot, fA, fB


def wrap(lines):
    opt = '[x=1cm,y=1cm]'
    return '\n'.join([r'\begin{tikzpicture}' + opt] + ['  ' + l for l in lines] + [r'\end{tikzpicture}'])


# ----------------------------------------------------------------------
def fig_example():
    exts = RUNNING.linear_extensions()
    ak = [sum(1 for w in exts if w[k - 1] == x) for k in range(1, 6)]
    assert ak == [0, 6, 8, 6, 0] and len(exts) == 20
    L = []
    # Hasse diagram: the chain a < x < y, and the two isolated elements
    pts = {a: (0, 0), x: (0, 1.0), y: (0, 2.0), b: (1.1, 0), c: (2.0, 0)}
    L.append(r'\draw[line width=0.6pt] (0,0)--(0,2.0);')
    for v, (px, py) in pts.items():
        L.append(r'\fill (%.2f,%.2f) circle (2.2pt);' % (px, py))
        if v in (a, x, y):
            L.append(r'\node[left=3pt,lab] at (%.2f,%.2f) {$%s$};' % (px, py, v))
        else:
            L.append(r'\node[above=3pt,lab] at (%.2f,%.2f) {$%s$};' % (px, py, v))
    # bar chart of a_k
    x0, w, step, sc = 5.4, 0.52, 0.95, 0.25
    L.append(r'\draw[line width=0.6pt] (%.2f,0)--(%.2f,0);' % (x0, x0 + 5 * step + 0.05))
    L.append(r'\draw[line width=0.6pt] (%.2f,0)--(%.2f,%.2f);' % (x0, x0, 8 * sc + 0.35))
    for t in (0, 4, 8):
        L.append(r'\draw[line width=0.5pt] (%.2f,%.3f)--(%.2f,%.3f);' % (x0, t * sc, x0 - 0.09, t * sc))
        L.append(r'\node[left=2pt,font=\footnotesize] at (%.2f,%.3f) {$%d$};' % (x0 - 0.05, t * sc, t))
    L.append(r'\node[above,font=\small] at (%.2f,%.2f) {$a_k$};' % (x0, 8 * sc + 0.35))
    for k, v in enumerate(ak, start=1):
        xc = x0 + (k - 0.5) * step
        if v:
            L.append(r'\filldraw[fill=black!10,line width=0.6pt] (%.3f,0) rectangle (%.3f,%.3f);'
                     % (xc - w / 2, xc + w / 2, v * sc))
        L.append(r'\node[above=1pt] at (%.3f,%.3f) {$%d$};' % (xc, v * sc, v))
        L.append(r'\node[below=2pt] at (%.3f,0) {$%d$};' % (xc, k))
    L.append(r'\node[font=\small] at (%.2f,-0.85) {position $k$ of $x$};' % (x0 + 2.5 * step))
    L.append(r'\node[font=\small] at (1.0,-0.85) {the poset $P$};')
    return wrap(L)


def fig_slide():
    A = W('axybc'); B = W('bcaxy')
    A2 = W('ayxbc'); B2 = W('bcxay')
    # check: these are the slides, and they are illegal
    assert A2 == A[:1] + (A[2], A[1]) + A[3:] and B2 == B[:2] + (B[3], B[2]) + B[4:]
    assert violations_in_row(A2, RUNNING) == [(x, y)] and violations_in_row(B2, RUNNING) == [(a, x)]
    L = []
    L += pair(A, B, 0, 0, marks={x})
    L += pair(A2, B2, 6.4, 0, marks={x}, forcedA={y}, forcedB={a})
    L.append(r'\draw[flow] (2.05,-0.36)--(4.35,-0.36) node[midway,above=1pt,font=\small] {slide $x$};')
    L.append(r'\node[left,font=\small] at (-1.75,0) {$\Wa$};')
    L.append(r'\node[left,font=\small] at (-1.75,-0.72) {$\Wb$};')
    L.append(r'\node[right,font=\small] at (8.15,0) {violates $x<y$};')
    L.append(r'\node[right,font=\small] at (8.15,-0.72) {violates $a<x$};')
    return wrap(L)


def fig_diamond():
    A = W('_axybc'); B = W('bcaxy_')
    L = []
    levels = {0: 0.0, 1: -3.1, 2: -7.0, 3: -10.8}
    # level 0: the original pair
    L += pair(A, B, 0, levels[0], marks={x})
    L.append(r'\node[font=\small] at (0,%.2f) {the original pair of rows, with $x$ marked};' % (levels[0] + 1.25))
    xl = -(len(A) - 1) * PITCH / 2
    for col in range(1, 7):
        L.append(r'\node[font=\footnotesize] at (%.3f,%.2f) {$%d$};' % (xl + (col - 1) * PITCH, levels[0] + 0.58, col))
    L.append(r'\node[left,font=\small] at (%.2f,%.2f) {top row};' % (xl - 0.45, levels[0]))
    L.append(r'\node[left,font=\small] at (%.2f,%.2f) {bottom row};' % (xl - 0.45, levels[0] - 0.72))

    def state(M, xc, yc):
        A2, B2, top, bot, fA, fB = trial_state(A, B, M)
        out = pair(A2, B2, xc, yc, marks=M, forcedA=fA, forcedB=fB)
        names = ','.join(sorted(M, key='axy'.index))
        out.append(r'\node[font=\small] at (%.2f,%.2f) {trial with marks $\{%s\}$};' % (xc, yc + 0.75, names))
        txt = [relname(u, v) + ' (top)' for (u, v) in top] + [relname(u, v) + ' (bottom)' for (u, v) in bot]
        if txt:
            s = 'violated: ' + ', '.join(txt)
        else:
            s = 'both rows are legal'
        out.append(r'\node[font=\small] at (%.2f,%.2f) {%s};' % (xc, yc - 1.42, s))
        return out, (A2, B2)

    s1, _ = state({x}, 0, levels[1])
    s2, _ = state({x, a}, -3.7, levels[2])
    s3, _ = state({x, y}, 3.7, levels[2])
    s4, out = state({x, a, y}, 0, levels[3])
    assert out == switch(A, B, {x}, RUNNING)[:2]
    L += s1 + s2 + s3 + s4
    # arrows
    L.append(r'\draw[flow] (0,%.2f)--(0,%.2f) node[midway,right=2pt,font=\small] {exchange the unmarked subwords};'
             % (levels[0] - 1.15, levels[1] + 1.1))
    ya, yb = levels[1] - 1.8, levels[2] + 1.1
    L.append(r'\draw[flow] (-1.0,%.2f)--(-3.0,%.2f) node[midway,above left=0pt,font=\small] {mark $a$};' % (ya, yb))
    L.append(r'\draw[flow] (1.0,%.2f)--(3.0,%.2f) node[midway,above right=0pt,font=\small] {mark $y$};' % (ya, yb))
    ya, yb = levels[2] - 1.8, levels[3] + 1.1
    L.append(r'\draw[flow] (-3.4,%.2f)--(-1.9,%.2f) node[midway,above right=0pt,font=\small] {mark $y$};' % (ya, yb))
    L.append(r'\draw[flow] (3.4,%.2f)--(1.9,%.2f) node[midway,above left=0pt,font=\small] {mark $a$};' % (ya, yb))
    return wrap(L)


def frac(f):
    return '%d' % f if f.denominator == 1 else r'\tfrac{%d}{%d}' % (f.numerator, f.denominator)


def ruler(word, M, x0, y0, U, label):
    """a row drawn to scale on a number line: an unmarked letter is a tile
    over a unit interval, a marked letter is a pin at an integer point"""
    out = []
    H = 0.6
    nun = sum(1 for v in word if v not in M)
    out.append(r'\draw[line width=0.6pt] (%.3f,%.3f)--(%.3f,%.3f);' % (x0 - 0.2, y0, x0 + nun * U + 0.2, y0))
    for t in range(nun + 1):
        out.append(r'\draw[line width=0.5pt] (%.3f,%.3f)--(%.3f,%.3f);' % (x0 + t * U, y0, x0 + t * U, y0 - 0.09))
        out.append(r'\node[below=2pt,font=\footnotesize] at (%.3f,%.3f) {$%d$};' % (x0 + t * U, y0, t))
    co = coordinates(word, M)
    pins = {}
    for v in word:
        if v in M:
            pins.setdefault(co[v], []).append(v)
        else:
            xm = x0 + float(co[v]) * U
            if v is BLANK:
                out.append(r'\draw[line width=0.5pt,densely dashed] (%.3f,%.3f) rectangle (%.3f,%.3f);'
                           % (xm - U / 2 + 0.06, y0 + 0.06, xm + U / 2 - 0.06, y0 + H - 0.06))
            else:
                out.append(r'\draw[line width=0.5pt] (%.3f,%.3f) rectangle (%.3f,%.3f);'
                           % (xm - U / 2, y0, xm + U / 2, y0 + H))
                out.append(r'\node[lab] at (%.3f,%.3f) {%s};' % (xm, y0 + H / 2, tex(v)))
    for pos, vs in pins.items():
        xx = x0 + float(pos) * U
        top = y0 + H + 0.30
        out.append(r'\draw[line width=1pt] (%.3f,%.3f)--(%.3f,%.3f);' % (xx, y0, xx, top))
        k = len(vs)
        for j, v in enumerate(vs):
            dx = (j - (k - 1) / 2) * 0.62
            hy = top + (0.23 if k == 1 else 0.42)
            if k > 1:
                out.append(r'\draw[line width=1pt] (%.3f,%.3f)--(%.3f,%.3f);' % (xx, top, xx + dx * 0.72, hy - 0.17))
            out.append(r'\node[pinhead] at (%.3f,%.3f) {%s};' % (xx + dx, hy, tex(v)))
    if label:
        out.append(r'\node[left,font=\small] at (%.3f,%.3f) {%s};' % (x0 - 0.4, y0 + H / 2, label))
    return out


def coord_table(A, B, M, xc, yc):
    p = coordinates(A, M); q = coordinates(B, M)
    order = [BLANK, a, x, y, b, c]
    head = ' & '.join(r'$\square$' if v is BLANK else '$%s$' % v for v in order)
    rp = ' & '.join('$%s$' % frac(p[v]) for v in order)
    rq = ' & '.join('$%s$' % frac(q[v]) for v in order)
    body = (r'\begin{tabular}{@{}c@{\quad}*{6}{c@{\ \ }}@{}}'
            r' & %s\\[3pt] $p_M$ & %s\\[5pt] $q_M$ & %s\end{tabular}' % (head, rp, rq))
    return [r'\node at (%.3f,%.3f) {%s};' % (xc, yc, body)]


def fig_coords():
    A = W('_axybc'); B = W('bcaxy_')
    U = 0.8
    L = []
    ytop, ybot, ytab, yhead = 0.0, -2.45, -4.35, 2.0
    # left panel: M = {x}
    L += ruler(A, {x}, 0, ytop, U, 'top row')
    L += ruler(B, {x}, 0, ybot, U, 'bottom row')
    L += coord_table(A, B, {x}, 2.0, ytab)
    L.append(r'\node[font=\small] at (2.0,%.2f) {marks $M=\{x\}$};' % yhead)
    # right panel: M = {a, x}
    xr = 7.6
    L += ruler(A, {x, a}, xr, ytop, U, None)
    L += ruler(B, {x, a}, xr, ybot, U, None)
    L += coord_table(A, B, {x, a}, xr + 1.6, ytab)
    L.append(r'\node[font=\small] at (%.2f,%.2f) {marks $M=\{a,x\}$};' % (xr + 1.6, yhead))
    L.append(r'\draw[flow] (5.0,-0.9)--(6.9,-0.9) node[midway,above=1pt,font=\small] {mark $a$};')
    # sanity: the numbers quoted in the text of the paper
    half = Fraction(1, 2)
    p = coordinates(A, {x}); q = coordinates(B, {x})
    assert (p[x], q[x], p[a], q[a], p[y], q[y]) == (2, 3, 3 * half, 5 * half, 5 * half, 7 * half)
    p2 = coordinates(A, {x, a}); q2 = coordinates(B, {x, a})
    assert (p2[a], q2[a], p2[x], q2[x], p2[y]) == (1, 2, 1, 2, 3 * half)
    return wrap(L)


def fig_test():
    L = []

    def panel(U, V, yc, verdict):
        top = U + (BLANK,); bot = (BLANK,) + V
        A3, B3, C = switch(top, bot, {x}, RUNNING)
        accepted = A3[0] is BLANK and B3[-1] is BLANK
        out = pair(top, bot, 0, yc, marks={x})
        out += pair(A3, B3, 5.9, yc, marks=C)
        out.append(r'\draw[flow] (2.3,%.2f)--(3.6,%.2f) node[midway,above=1pt,font=\small] {switch};'
                   % (yc - 0.36, yc - 0.36))
        out.append(r'\node[right,font=\small,align=left] at (8.05,%.2f) {%s};' % (yc - 0.36, verdict))
        return out, accepted, (A3, B3, C)

    p1, acc1, r1 = panel(W('baxyc'), W('baxyc'), 0, r'blanks in columns~1\\ (top) and 6 (bottom):\\ in the image')
    p2, acc2, r2 = panel(W('abxyc'), W('baxyc'), -2.6, r'top blank in\\ column~2, stopped\\ by $a$: missed')
    assert acc1 and not acc2
    assert r1[0] == W('_axybc') and r1[1] == W('bcaxy_')
    assert a in r2[2] and W('abxyc')[0] == a and r2[0][1] is BLANK
    L += p1 + p2
    L.append(r'\node[left,font=\small] at (-2.1,-0.36) {(a)};')
    L.append(r'\node[left,font=\small] at (-2.1,-2.96) {(b)};')
    return wrap(L)


def fig_rank():
    # schematic for the rank inequality: n = 8 letters, 9 columns, i = 3, j = 6
    n, i, j = 8, 3, 6
    L = []

    def strip(x0, y0, xcol, hatch_cols, blank_col):
        out = []
        for col in range(1, n + 2):
            xx = x0 + (col - 1) * PITCH
            if col == xcol:
                out.append(r'\node[mtile] at (%.3f,%.3f) {$x$};' % (xx, y0))
            elif col == blank_col:
                out.append(r'\node[btile] at (%.3f,%.3f) {};' % (xx, y0))
            elif col in hatch_cols:
                out.append(r'\node[tile,hatch] at (%.3f,%.3f) {};' % (xx, y0))
            else:
                out.append(r'\node[tile] at (%.3f,%.3f) {};' % (xx, y0))
        return out

    def collabels(x0, y0):
        out = []
        for col, lab in ((1, '1'), (i, 'i'), (j, 'j'), (n + 1, 'n{+}1')):
            out.append(r'\node[font=\scriptsize] at (%.3f,%.3f) {$%s$};' % (x0 + (col - 1) * PITCH, y0, lab))
        return out

    xl, xr = 0.0, 8.3
    L += strip(xl, 0, i, set(range(1, j + 1)) - {i}, None)
    L += strip(xl, -0.72, j, set(), n + 1)
    L += collabels(xl, -1.35)
    L += strip(xr, 0, i, set(), n + 1)
    L += strip(xr, -0.72, j, set(range(1, j)), None)
    L += collabels(xr, -1.35)
    L.append(r'\draw[flow] (%.2f,-0.36)--(%.2f,-0.36) node[midway,above=1pt,font=\small] {switch};'
             % (xl + n * PITCH + 0.55, xr - 0.55))
    L.append(r'\node[font=\small] at (%.2f,0.75) {before};' % (xl + n * PITCH / 2))
    L.append(r'\node[font=\small] at (%.2f,0.75) {after};' % (xr + n * PITCH / 2))
    return wrap(L)


def fig_grid():
    """all 64 pairs (U,V) in E_3 x E_3 of the running example; a cell is
    shaded in its upper left half if the switch marks the first letter of U,
    and in its lower right half if it marks the last letter of V"""
    exts = RUNNING.linear_extensions()
    E3 = [w for w in exts if w[2] == x]
    assert len(E3) == 8
    word = ''.join
    rows = sorted(E3, key=lambda w: (w[0] != a, w[3] != y, word(w)))      # U
    cols = sorted(E3, key=lambda w: (w[1] != a, w[4] != y, word(w)))      # V
    S = 0.62
    L = []
    missed = 0; kinds = {'top': 0, 'bottom': 0, 'both': 0}
    for i, Uw in enumerate(rows):
        yy = -i * S
        L.append(r'\node[left,lab] at (-0.12,%.3f) {$%s$};' % (yy - S / 2, word(Uw)))
        for j, Vw in enumerate(cols):
            xx = j * S
            A3, B3, C = switch(Uw + (BLANK,), (BLANK,) + Vw, {x}, RUNNING)
            top = Uw[0] in C; bot = Vw[-1] in C
            # the rule of Example 6.7 for this example
            assert top == (Uw[0] == a and Vw[1] == a)
            assert bot == (Vw[-1] == y and Uw[3] == y)
            assert (top or bot) == (not (A3[0] is BLANK and B3[-1] is BLANK))
            if top:
                L.append(r'\fill[black!45] (%.3f,%.3f)--(%.3f,%.3f)--(%.3f,%.3f)--cycle;'
                         % (xx, yy, xx + S, yy, xx, yy - S))
            if bot:
                L.append(r'\fill[black!20] (%.3f,%.3f)--(%.3f,%.3f)--(%.3f,%.3f)--cycle;'
                         % (xx + S, yy, xx + S, yy - S, xx, yy - S))
            if top or bot:
                missed += 1
                kinds['both' if top and bot else ('top' if top else 'bottom')] += 1
    assert missed == 28 and kinds == {'top': 12, 'bottom': 12, 'both': 4}, (missed, kinds)
    for j, Vw in enumerate(cols):
        L.append(r'\node[rotate=90,anchor=west,lab] at (%.3f,0.12) {$%s$};' % ((j + 0.5) * S, word(Vw)))
    for t in range(9):
        L.append(r'\draw[line width=0.5pt] (%.3f,0)--(%.3f,%.3f);' % (t * S, t * S, -8 * S))
        L.append(r'\draw[line width=0.5pt] (0,%.3f)--(%.3f,%.3f);' % (-t * S, 8 * S, -t * S))
    L.append(r'\node[font=\small] at (%.3f,1.55) {bottom word $V$};' % (4 * S))
    L.append(r'\node[font=\small,rotate=90] at (-1.75,%.3f) {top word $U$};' % (-4 * S))
    # legend
    lx, ly = 8 * S + 0.9, -0.9
    def legend(yy, top, bot, text):
        o = []
        if top:
            o.append(r'\fill[black!45] (%.3f,%.3f)--(%.3f,%.3f)--(%.3f,%.3f)--cycle;' % (lx, yy, lx + S, yy, lx, yy - S))
        if bot:
            o.append(r'\fill[black!20] (%.3f,%.3f)--(%.3f,%.3f)--(%.3f,%.3f)--cycle;' % (lx + S, yy, lx + S, yy - S, lx, yy - S))
        o.append(r'\draw[line width=0.5pt] (%.3f,%.3f) rectangle (%.3f,%.3f);' % (lx, yy, lx + S, yy - S))
        o.append(r'\node[right,font=\small,align=left] at (%.3f,%.3f) {%s};' % (lx + S + 0.15, yy - S / 2, text))
        return o
    L += legend(ly, False, False, 'in the image (%d pairs)' % (64 - missed))
    L += legend(ly - 1.25, True, False, r'missed: the first letter\\ of $U$ is marked')
    L += legend(ly - 2.5, False, True, r'missed: the last letter\\ of $V$ is marked')
    L += legend(ly - 3.75, True, True, 'missed: both (%d pairs)' % kinds['both'])
    return wrap(L)


def fig_plot():
    """Section 6: the letters plotted at (U(z), V(z)), the two rectangles of
    one relation, and the largest certificate graph, for two pairs"""
    S = 0.78                                   # one position, in cm

    def panel(x0, poset, xx, Uw, Vw, show, title, bends):
        names = poset.elements
        n = poset.n
        U = tuple(Uw); V = tuple(Vw)
        pu = {z: i + 1 for i, z in enumerate(U)}; pv = {z: i + 1 for i, z in enumerate(V)}
        A3, B3, C = switch(U + (BLANK,), (BLANK,) + V, {xx}, poset)
        D, arrows = certificate_graph(U, V, xx, poset)
        assert set(D) == set(C)                 # the largest certificate graph has vertex set C
        assert U[0] in C or V[-1] in C          # the pair is missed
        u, v = show
        cx, cy = pu[v], pv[u]                   # the corner point (U(v), V(u))
        P = lambda i, j: (x0 + i * S, j * S)
        out = []
        lo, hi = 0.45, n + 0.55
        # the two open rectangles
        out.append(r'\fill[hatch] (%.3f,%.3f) rectangle (%.3f,%.3f);' % (P(lo, cy) + P(cx, hi)))
        out.append(r'\fill[dots] (%.3f,%.3f) rectangle (%.3f,%.3f);' % (P(cx, lo) + P(hi, cy)))
        out.append(r'\draw[line width=0.5pt,densely dashed] (%.3f,%.3f)--(%.3f,%.3f);' % (P(lo, cy) + P(hi, cy)))
        out.append(r'\draw[line width=0.5pt,densely dashed] (%.3f,%.3f)--(%.3f,%.3f);' % (P(cx, lo) + P(cx, hi)))
        out.append(r'\draw[line width=0.6pt] (%.3f,%.3f) rectangle (%.3f,%.3f);' % (P(lo, lo) + P(hi, hi)))
        out.append(r'\node[lab,fill=white,inner sep=1.5pt,font=\small] at (%.3f,%.3f) {$L_{%s%s}$};'
                   % (P((lo + cx) / 2 - 0.05, hi - 0.45) + (u, v)))
        out.append(r'\node[lab,right,font=\small] at (%.3f,%.3f) {$R_{%s%s}$};'
                   % (P(hi + 0.08, (lo + cy) / 2) + (u, v)))
        for i in range(1, n + 1):
            out.append(r'\draw[line width=0.5pt] (%.3f,%.3f)--(%.3f,%.3f);' % (P(i, lo) + P(i, lo - 0.12)))
            out.append(r'\node[below=2pt,font=\footnotesize] at (%.3f,%.3f) {$%d$};' % (P(i, lo - 0.1) + (i,)))
            out.append(r'\draw[line width=0.5pt] (%.3f,%.3f)--(%.3f,%.3f);' % (P(lo, i) + P(lo - 0.12, i)))
            out.append(r'\node[left=2pt,font=\footnotesize] at (%.3f,%.3f) {$%d$};' % (P(lo - 0.1, i) + (i,)))
        out.append(r'\node[font=\small] at (%.3f,%.3f) {position in $U$};' % P((lo + hi) / 2, lo - 1.15))
        out.append(r'\node[font=\small,rotate=90] at (%.3f,%.3f) {position in $V$};' % P(lo - 1.1, (lo + hi) / 2))
        out.append(r'\node[font=\small] at (%.3f,%.3f) {%s};' % (P((lo + hi) / 2, hi + 0.45) + (title,)))
        for z in names:
            style = 'pinhead' if z in D else 'pinhead,fill=white,line width=0.5pt'
            out.append(r'\node[%s] (%s%s) at (%.3f,%.3f) {$%s$};'
                       % ((style, title[1], z) + P(pu[z], pv[z]) + (z,)))
        for (p_, c_) in arrows:
            bend = bends.get((p_, c_), '')
            out.append(r'\draw[white,line width=2.6pt] (%s%s) to%s (%s%s);' % (title[1], p_, bend, title[1], c_))
            out.append(r'\draw[flow] (%s%s) to%s (%s%s);' % (title[1], p_, bend, title[1], c_))
        return out, arrows

    L = []
    o1, arrows1 = panel(0, RUNNING, 'x', 'abxyc', 'baxyc', ('a', 'x'), '(a)', {})
    beyond = Poset.from_chains('axbcd', 'a<x', 'b<x')                 # Example 6.8
    o2, arrows2 = panel(7.3, beyond, 'x', 'acbxd', 'cabxd', ('a', 'x'), '(b)',
                        {('x', 'a'): '[bend right=28]'})
    # the facts quoted in the text
    assert sorted(arrows1) == [('x', 'a'), ('x', 'y')]
    assert sorted(arrows2) == [('b', 'a'), ('x', 'a'), ('x', 'b')]
    L += o1 + o2
    return wrap(L)


FIGURES = {'example': fig_example, 'grid': fig_grid, 'plot': fig_plot, 'slide': fig_slide,
           'diamond': fig_diamond, 'coords': fig_coords, 'test': fig_test, 'rank': fig_rank}
assert sorted(FIGURES) == sorted(ORDER)


def generate():
    """The TikZ code of every figure, as a dictionary name -> code."""
    return {name: FIGURES[name]() for name in ORDER}


def write_files(directory=GENERATED):
    directory = Path(directory)
    directory.mkdir(exist_ok=True)
    for name, code in generate().items():
        (directory / (name + '.tikz')).write_text(code + '\n')
    print('written to %s: %s' % (directory, ', '.join(ORDER)))


def check_files(directory=GENERATED):
    """The names of the figures whose file is missing or out of date."""
    directory = Path(directory)
    stale = []
    for name, code in generate().items():
        path = directory / (name + '.tikz')
        if not path.exists() or path.read_text() != code + '\n':
            stale.append(name)
    return stale


def inject(path):
    """Replace the generated blocks in the source of the paper.  Returns
    whether the file changed."""
    path = Path(path)
    old = path.read_text()
    src = old
    for name, code in generate().items():
        pat = re.compile(r'(% BEGIN GENERATED FIGURE ' + name + r'\n).*?(% END GENERATED FIGURE ' + name + r'\n)', re.S)
        if not pat.search(src):
            raise SystemExit('marker for figure %s not found in %s' % (name, path))
        src = pat.sub(lambda m: m.group(1) + code + '\n' + m.group(2), src)
    if src != old:
        path.write_text(src)
    return src != old


def main(argv=None):
    parser = argparse.ArgumentParser(prog='python -m figures.make_figures',
                                     description=__doc__,
                                     formatter_class=argparse.RawDescriptionHelpFormatter)
    group = parser.add_mutually_exclusive_group()
    group.add_argument('--check', action='store_true',
                       help='verify that the files in figures/generated/ are up to date')
    group.add_argument('--inject', metavar='PAPER.tex',
                       help='rewrite the generated blocks in the source of the paper')
    args = parser.parse_args(argv)
    if args.check:
        stale = check_files()
        if stale:
            sys.exit('out of date: ' + ', '.join(stale))
        print('figures/generated/ is up to date')
    elif args.inject:
        changed = inject(args.inject)
        print('%s: %s' % (args.inject, 'figures rewritten' if changed else 'figures already up to date'))
    else:
        write_files()


if __name__ == '__main__':
    main()

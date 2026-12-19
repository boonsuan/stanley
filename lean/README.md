# An injection for Stanley's inequality: Lean formalization

This folder contains a formalization, in Lean 4 with Mathlib, of Sections 2
to 7 of the paper
[*An injection for Stanley's inequality*](https://hexagonmath.org/2612.03961):
the switch, the
Switch Lemma, the injection Φ with the test for its image, and Stanley's
inequality as a consequence (Sections 2 to 4); the cases of equality
(Section 5); the description of the missed pairs without the switch, the
certificate graphs, and the lower bound for the defect (Section 6); and the
rank inequality (Section 7). The claims on running times and on the class
#P are not formalized.

Every proof is checked by Lean. There is no `sorry`, and the main results
depend only on the three standard axioms of Lean and Mathlib (`propext`,
`Classical.choice`, `Quot.sound`).

To trust the results without reading the library, read
[`Challenge.lean`](Challenge.lean) and run the checks described in
"What a reader has to trust" below.

## What is proved

The file [`StanleySwitch/MainResults.lean`](StanleySwitch/MainResults.lean)
states the main results in one place, and says which definitions have to be
read in order to trust them. Stanley's inequality, in the numbering of the
paper, needs only the one-line definition at the top:

```lean
/-- The number `a_k` of the paper: the number of linear extensions of `α` in which `x` is in
position `k`, where the positions are numbered from `1`, as in the paper. -/
noncomputable def numLinExtAt {α : Type*} [PartialOrder α] [Fintype α] (x : α) (k : ℕ) : ℕ :=
  Nat.card {f : α ≃ Fin (Fintype.card α) // StrictMono f ∧ (f x : ℕ) + 1 = k}

theorem stanley_inequality_paper {α : Type*} [PartialOrder α] [Fintype α] (x : α) {k : ℕ}
    (hk : 1 < k) : numLinExtAt x (k - 1) * numLinExtAt x (k + 1) ≤ numLinExtAt x k ^ 2
```

Here a linear extension of the finite partial order `α` is a strictly
monotone bijection from `α` to `Fin (Fintype.card α)`. The same statement
with the definition unfolded, so that it mentions only notions of Mathlib, is
`stanley_inequality_unfolded`.

| Result of the paper | Lean |
|---|---|
| Theorem 1.2, Stanley's inequality | `stanley_inequality`, `stanley_inequality_unfolded`, `stanley_inequality_paper` |
| Theorem 1.3, the injection, without the running times in (a) and (b) | `injection` |
| Theorem 2.5, the Switch Lemma, (a) to (d) | `switch_lemma` |
| Proposition 4.4, the test for the image | `mem_image_phi_iff` |
| Proposition 4.5, missed pairs and their marks | `notMem_image_phi_iff` |
| The defect counts the missed pairs (Section 1.4) | `ncard_missed` |
| Remark 2.6, the role of the hypothesis (2.2) | `switch_swap`, `switch_lemma_of_ge`; its example: `HypothesisNeeded.First.not_le_switch_fst` |
| Theorem 5.1, the cases of equality | `equality_tfae` |
| Theorem 1.5, which pairs are missed | `notMem_image_phi_iff_rect` |
| Theorem 6.3, the marks without the switch | `isGreatest_unmarkedLetters_finalMarks` |
| Theorem 6.5, certificate graphs | `notMem_image_phi_iff_exists_isCertificateGraph` |
| Theorem 6.9, a lower bound for the defect | `sum_le_defect` |
| Theorem 7.1, the rank inequality | `rank_inequality` |
| An example with two initial marks (not in the paper) | `HypothesisNeeded.Second.not_unique` |

All names are in the namespace `StanleySwitch`.

## How to check it

[elan](https://github.com/leanprover/elan) installs the version of Lean
named in `lean-toolchain`. Run the commands in this folder.

```
lake exe cache get    # downloads the compiled Mathlib, about 8 GB on disk
lake build            # checks every proof; under a minute after the download
lake lint             # Mathlib's linters for declarations
```

`lake build` prints no warning. The project is built with the options that
Mathlib is built with, including its style linters; see `lakefile.toml`.

The versions are Lean 4.37.0 and the release `v4.37.0` of Mathlib.

## What a reader has to trust

A reader who wants to trust the results without reading the library needs
to read one file, [`Challenge.lean`](Challenge.lean), and to run two
commands. Everything else is checked by machine.

**The statements.** `Challenge.lean` states the main results of the paper
with `sorry` in place of the proofs. It imports only Mathlib, and its
definitions contain no proofs: each describes an object of the paper by its
defining properties. For instance, `IsTrialRow M A B T` says that `T` is the
row `A_M` of Definition 2.1, and `IsPhi x G H U V` says that Φ sends
`(G, H)` to `(U, V)`. The file is about 350 lines, and its comment lists the
statement of the paper that each theorem formalizes.

| Result of the paper | Statement in `Challenge.lean` |
|---|---|
| Theorem 2.5, the Switch Lemma, (a) to (d) | `switch_lemma` |
| Theorem 1.3 and Proposition 4.2: Φ is a map from `𝓔_{k-1} × 𝓔_{k+1}` to `𝓔_k × 𝓔_k` | `phi_exists_unique` |
| Theorem 1.3 and Proposition 4.2: Φ is injective | `phi_injective` |
| Proposition 4.4, the test for the image | `image_test` |
| Proposition 4.5, missed pairs and their marks | `missed_iff` |
| Section 1.4, the defect counts the missed pairs | `defect_eq_card_missed` |
| Theorem 5.1, the cases of equality | `equality_cases` |
| Theorem 6.3, the marks without the switch | `largest_admissible` |
| Theorem 1.5, which pairs are missed | `missed_iff_rectangles` |
| Theorem 6.5, certificate graphs | `missed_iff_certificate_graph` |
| Theorem 6.9, a lower bound for the defect | `defect_lower_bound` |
| Theorem 7.1, the rank inequality | `rank_inequality` |
| Theorem 1.2, Stanley's inequality | `stanley_inequality` |

**The proofs.** [`Solution.lean`](Solution.lean) repeats the definitions and
statements of `Challenge.lean` word for word and proves the statements from
the library.

**The check.** The tool `lake comparator`, part of Lean, compiles both files
and compares them. It accepts only if

- every definition that the statements use, and every statement, is the same
  in both files, down to the term that Lean elaborates;
- every proof in `Solution.lean` is accepted by Lean's kernel; and
- the proofs use no axioms beyond `propext`, `Classical.choice`, and
  `Quot.sound`, the three axioms that Mathlib itself uses.

`comparator.json` lists the statements and the permitted axioms. With
`--paranoid`, the proofs are checked again by five more kernels written
independently of Lean's: `lean4lean`, `nanoda`, `con-leche`, `con-ron`, and
Lean's own kernel in a paranoid mode.

**The whole library.** `lake check --paranoid` builds the library, replays
every declaration in it and in Mathlib through the same six kernels, and
fails if any of them uses an axiom other than the three above.

**Running the checks.** Both commands compile the code inside a sandbox,
`bubblewrap`, which exists only on Linux. On Linux, run

```
scripts/verify.sh
```

On macOS, with Docker, run `scripts/verify-in-docker.sh`, which runs the
same script in a Linux container; its comment names a kernel setting that
the Docker machine needs. Both commands also run on every push, in
the workflow in `.github/workflows/ci.yml` at the top of the repository.

Without the sandbox, `lake comparator --inadvisably-no-sandbox` and
`lake check --inadvisably-no-sandbox` give the same answers but are not to
be trusted against a hostile proof, because the code that they compile runs
unconfined.

**Evidence that the check is strict.** Comparator rejected each of four
deliberate mistakes, each planted in a copy of the files:

- `Solution.lean` with a different definition of a row with a blank: Lean
  refused to compile it;
- `Challenge.lean` with positions in `𝓔_k` counted from 0: "Const does not
  match between challenge and target `StanleyInjection.linExt`";
- `Solution.lean` with the extra hypothesis `1 < k` in Stanley's
  inequality: "Challenge and solution theorem statement do not match";
- `Solution.lean` with a new axiom used in a proof: "Illegal axiom
  detected".

**For the Palomar registry.** `formalization.yaml` describes the
formalization in the format of the
[Palomar registry](https://palomar-registry.org) of formalized mathematics,
and `Challenge.lean`, `Solution.lean`, and `comparator.json` are the files
that the registry checks.

## Layout

The files follow the sections of the paper. Every file begins with a
description of its contents, and every declaration that corresponds to a
numbered statement of the paper cites it in its comment.

| File | Section of the paper | Contents |
|---|---|---|
| `Row.lean` | 2.1 | Rows, legal rows, violated relations; counting the unmarked letters to the left of a letter |
| `TrialExchange.lean` | 2.2 | The trial exchange (Definition 2.1), equation (2.1), Lemma 2.2 |
| `Switch.lean` | 2.3 | Forced letters, runs of the switch, the final set of marks, the output (Definition 2.3) |
| `SwitchLemma/Coordinates.lean` | 3.1 | Coordinates (Definition 3.1), formulas (3.1) and (3.2), Lemma 3.2 |
| `SwitchLemma/Crossing.lean` | 3.2 | The invariant (3.3), the crossing criterion (Lemma 3.3), the chain (3.5) |
| `SwitchLemma/Persistence.lean` | 3.3 | Persistence (Lemma 3.4) |
| `SwitchLemma/ForcedMarks.lean` | 3.4 | Proposition 3.5 |
| `SwitchLemma/Uniqueness.lean` | 3.5 | Uniqueness (Proposition 3.6) |
| `SwitchLemma/Reversal.lean` | 3.6 | Equation (3.7), reversal (Proposition 3.7) |
| `SwitchLemma/ColumnBounds.lean` | 3.7 | Column bounds (Proposition 3.8) |
| `SwitchLemma.lean` | 2.4 | The four parts of the Switch Lemma (Theorem 2.5) |
| `Symmetry.lean` | 2.4 | Remark 2.6: The switch treats the two rows alike; the Switch Lemma under the reversed hypothesis |
| `Padding.lean` | 4.1, 7 | The poset with a blank; the rows `□W` and `W□`; erasing the blank; inserting a blank into any column |
| `Injection.lean` | 4 | The sets `𝓔_k`, the map Φ (Definition 4.1), Propositions 4.2, 4.4, and 4.5, equation (4.1) |
| `Stanley.lean` | 1 | Stanley's inequality (Theorem 1.2); the defect counts the missed pairs |
| `Equality.lean` | 5 | The cases of equality (Theorem 5.1) |
| `Missed.lean` | 6 | Lemma 6.2, Theorems 6.3, 1.5, 6.5, and 6.9, Remark 6.4, the reformulation (6.3) |
| `Rank.lean` | 7 | The rank inequality (Theorem 7.1) and the injection that proves it (Theorem 7.2), with the test for the image |
| `MainResults.lean` | | The main results in one place, with the axioms that they depend on |
| `RunningExample.lean` | 2.3 | Example 2.4 and Figure 3: The definitions compute what the paper says, step by step |
| `HypothesisNeeded.lean` | 2.4 | The example of Remark 2.6: Without the hypothesis (2.2), part (d) of the Switch Lemma fails as it stands. An example that is not in the paper: With two initial marks of opposite kinds, part (a) fails |

Outside the folder `StanleySwitch`:

| File | Contents |
|---|---|
| `Challenge.lean` | The main results, stated with definitions that contain no proofs and that use only Mathlib |
| `Solution.lean` | The proofs of the statements in `Challenge.lean`, from the library |
| `comparator.json` | The statements that `lake comparator` compares, and the permitted axioms |
| `formalization.yaml` | The description of the formalization for the Palomar registry |
| `scripts/` | `verify.sh`, the trusted checks; `verify-in-docker.sh` and `Dockerfile`, to run them on macOS |

## Where the statements of the paper are

The numbers are those of the version of the paper dated December 18, 2026.

| Paper | Lean |
|---|---|
| Row, column `A(v)` | `Row α n`, `A v` |
| Legal row; violated relation | `Row.Legal`; `Row.Violates` |
| Definition 2.1, `τ_M(A, B) = (A_M, B_M)` | `trial M (A, B) = (A.refill M B, B.refill M A)`; `Row.refill`, `Row.eq_refill_iff` |
| Equation (2.1) | `trial_trial` |
| Lemma 2.2 | `Violates.mem_iff_notMem`, `TrialViolates.mem_iff_notMem` |
| Definition 2.3 | `Forced`, `Run`, `finalMarks`, `switch`; with the one initial mark `x`: `finalMarks A B {x}`, `switch {x}` |
| Example 2.4 | `RunningExample.switch_eq`, `RunningExample.phi_eq` |
| Theorem 2.5(a) | `Run.eq_finalMarks`, `run_iff_eq_finalMarks`, `legal_switch_fst`, `legal_switch_snd` |
| Theorem 2.5(b) | `switch_fst_apply_of_mem`, `switch_snd_apply_of_mem`, `switch_fst_le_switch_snd` |
| Theorem 2.5(c) | `switch_switch`, `finalMarks_switch` |
| Theorem 2.5(d) | `le_switch_fst_of_notMem`, `switch_snd_le_of_notMem` |
| Remark 2.6, the two rows | `trial_swap`, `forced_comm`, `run_comm`, `finalMarks_comm`, `switch_swap`, `switch_comm` |
| Remark 2.6, the hypothesis reversed | `switch_lemma_of_ge`; its parts: (a) `Run.eq_finalMarks_of_ge`, `run_iff_eq_finalMarks_of_ge`; (b) `switch_snd_le_switch_fst`; (c) `switch_switch_of_ge`, `finalMarks_switch_of_ge`; (d) reversed: `switch_fst_le_of_notMem`, `le_switch_snd_of_notMem` |
| Remark 2.6, one initial mark: (a) and (c) without a hypothesis | `run_singleton_iff_eq_finalMarks`, `switch_switch_singleton`, `finalMarks_switch_singleton` |
| Remark 2.6, the example | `HypothesisNeeded.First.not_le_switch_fst` |
| Definition 3.1 | `Row.coord` (twice the coordinate of the paper) |
| Formulas (3.1), (3.2) | `Row.coord_add_two_mul_markedBefore`, `Row.coord_empty` |
| Lemma 3.2 | `Row.lt_iff_coord_lt`, `Row.coord_refill_of_mem`, `Row.coord_refill_of_notMem` |
| Invariant (3.3) | `Invariant` |
| Lemma 3.3, chain (3.5) | `trialViolates_iff`, `coord_chain` |
| Lemma 3.4 | `persistence` |
| Proposition 3.5 | (i) `invariant_of_forall_le`, `Invariant.insert`, `Run.invariant`; (ii) `Forced.coord_lt`; (iii) `Forced.insert` |
| Proposition 3.6 | `Run.unique` |
| Equation (3.7), Proposition 3.7 | `coord_refill_of_subset`, `Run.reverse`, `finalMarks_switch` |
| Proposition 3.8 | `le_refill_of_notMem`, `refill_le_of_notMem` |
| The poset with a blank, `□W`, `W□` | `WithBlank α`, `blank`, `Row.blankLeft`, `Row.blankRight` |
| `𝓔_k` | `linExtAt n x (k - 1)` |
| Definition 4.1 | `phi` |
| Proposition 4.2, equation (4.1) | `switch_blankLeft_blankRight`, `phi_mapsTo`, `phi_injOn`, `switch_blankRight_blankLeft_phi` |
| Proposition 4.4 | `mem_image_phi_iff`, `phiInv_mem_of_mem_image`, `eq_phiInv_of_phi_eq` |
| Proposition 4.5 | `notMem_image_phi_iff` |
| Theorem 5.1 | `equality_tfae`; the words of the proof of (a) ⇒ (c): `Row.moveToFront`; its two cases: `exists_notMem_image_phi_of_lt_left`, `exists_notMem_image_phi_of_gt_right` |
| The sets `L_{uv}`, `R_{uv}`; Definition 6.1 | `lSet`, `rSet`; `Splits`, `Admissible` |
| Formula (6.2) | `card_filter_add_card_inter_rSet`, `trialViolates_iff_inter` |
| Lemma 6.2 | `trialViolates_iff_rect` |
| Theorem 6.3 | `isGreatest_unmarkedLetters_finalMarks`; its two halves: `admissible_unmarkedLetters_finalMarks`, `Admissible.subset_unmarkedLetters_finalMarks` |
| Theorem 1.5 | `notMem_image_phi_iff_rect` |
| Remark 6.4 | `Splits.exists_covBy`, `exists_covBy_rect` |
| `θ_{uv}`, reformulation (6.3) | `theta`, `card_lSet_add`, `card_inter_lSet_le_iff` |
| Theorem 6.5 | `IsCertificateGraph`, `notMem_image_phi_iff_exists_isCertificateGraph`; the "if" direction: `IsCertificateGraph.exists_covBy_rect`; the graphs of the "only if" direction: `IsPreGraph`, `IsPreGraph.exists_insert` |
| Theorem 6.9 | `lowerWords`, `blockWords`, `notMem_image_phi_of_mem_lowerWords_of_mem_blockWords`, `sum_le_defect` |
| Theorems 7.1 and 7.2 | `Row.insertBlank`, `rankDomain`, `rankTarget`, `rankMap`, `rankDomainRows`, `rankTargetRows`, `ncard_rankDomainRows`, `ncard_rankTargetRows`, `rankMap_mapsTo`, `rankMap_injOn`, `mem_image_rankMap_iff`, `rank_inequality` |
| An example with two initial marks (not in the paper) | `HypothesisNeeded.Second.not_unique`; `Second.B_u₂_lt_A_u₂`, `Second.A_v₁_lt_B_v₁`, `Second.trial_eq`, `Second.forced_u₁`, `Second.forced_v₂`, `Second.run_u₁`, `Second.run_v₂` |

## Where the formalization differs from the letter of the paper

None of these changes the mathematics. Each is explained in the file where
it occurs.

- **A set of initial marks.** The switch of the paper has one initial mark
  `x`, and the Switch Lemma has the hypothesis *A*(*x*) ≤ *B*(*x*). Here the
  switch starts with any set `S` of initial marks, and the Switch Lemma has
  the hypothesis `A s ≤ B s` for every `s ∈ S`. The paper's switch and its
  Switch Lemma are the case `S = {x}`: `finalMarks A B {x}`,
  `switch {x} (A, B)`. The same holds for Section 3 and for Remark 2.6,
  whose reversed hypothesis is `B s ≤ A s` for every `s ∈ S` here and
  *A*(*x*) > *B*(*x*) in the paper. `HypothesisNeeded.lean` has an example
  that is not in the paper: One of two initial marks satisfies the
  hypothesis and the other one the reversed hypothesis, and part (a)
  fails.
- **Counting from 0.** Columns and positions are numbered from 0. So
  `linExtAt n x k` is the set `𝓔_{k+1}` of the paper, and Φ is a map from
  `linExtAt n x k ×ˢ linExtAt n x (k + 2)` to
  `linExtAt n x (k + 1) ×ˢ linExtAt n x (k + 1)`. The theorem
  `stanley_inequality_paper` is stated in the numbering of the paper.
- **No condition on `k`.** The paper assumes 1 < *k* < *n*. The statements
  here hold for every `k`, because the sets `𝓔_k` are empty when the
  position does not exist.
- **Rows as bijections.** A row is a bijection from the letters to the
  columns, not a word. The trial exchange is defined literally as in
  Definition 2.1, and `Row.eq_refill_iff` characterizes it without reference
  to the construction.
- **Doubled coordinates.** `Row.coord` is twice the coordinate of
  Definition 3.1, so that it is a natural number.
- **Runs as an inductive predicate.** The choices in step 3 of the switch
  are expressed by a predicate: `Run A B M C` says that some sequence of
  choices leads from the marks `M` to the final marks `C`. The function
  `finalMarks` makes one sequence of choices, and Theorem 2.5(a) says that
  the choices do not matter.
- **The invariant in place of reachable sets.** Section 3 of the paper
  speaks of the sets of marks that a run can reach, and so does Lemma 6.2.
  Here the statements assume the invariant (3.3) of the set of marks in
  question, and for Lemma 6.2 also that the blank is unmarked, which is what
  the proofs use. Reachable sets have both properties.
- **Preorders.** The order on the letters is only assumed to be a preorder,
  since only the relation `<` is used.
- **The number of columns is a parameter.** A row is a bijection
  `α ≃ Fin n`, so rows exist only when `n` is the number of elements of `α`.
  For any other `n`, the statements about rows hold because there are no
  rows. The final forms of Stanley's inequality fix `n = Fintype.card α`.
- **Fewer hypotheses in Sections 6 and 7.** Theorems 1.5, 6.3, 6.5, and
  6.9 hold for every position `k`, and so does Theorem 7.1 for every
  `j > i ≥ 1`: The paper assumes 1 < *k* < *n* and *j* ≤ *n*.
- **Graphs as finite sets.** A certificate graph (Theorem 6.5) is a finite
  set `D` of vertices and a finite set `E` of arrows. "No directed cycles"
  says that no vertex can be reached from itself along arrows. In the
  proof, the new vertex gets arrows from all letters of `D ∩ L_uv`, where
  the paper chooses `θ_uv` of them.
- **The words counted by `α_w`.** In Theorem 6.9, "the first `|I_w|`
  letters of `U` are the letters of `I_w`" is stated as "every letter
  `z ≤ w` is to the left of every other letter", which says the same.

## What is not formalized

- The running times and the membership in #P: Theorem 1.3(a) and (b) and
  Corollary 1.4.
- Remark 4.3, that the first trial of Φ is the slide of the introduction.
- The claims of Theorem 7.2 that the image can be recognized in polynomial
  time and that the difference of the two sides is in #P. The injection
  and the test for its image are formalized.
- Remark 6.6 (the greedy search finds the final marks), Remark 6.10 (the
  mirror image of Theorem 6.9), and Remark 6.11 (an example where the
  lower bounds are far from the defect).
- Examples 6.7 and 6.8.
- The numbers that the paper quotes for its running example, apart from
  Example 2.4: the values of *a_k* in Example 1.1, the coordinates of
  Figure 4, and the 28 missed pairs of Figure 6.
- Section 8 of the paper, which consists of remarks and open questions.
  The example of Section 8.1 is checked by the Python tests.

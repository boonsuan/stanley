/-
Copyright (c) 2026 Ho Boon Suan. Released under the MIT license as described in the file LICENSE.
-/
module

public import StanleySwitch.Equality
public import StanleySwitch.Missed
public import StanleySwitch.Rank
public import StanleySwitch.Symmetry

/-!
# The main results, in one place

This file collects the main results of the formalization of the paper
*An injection for Stanley's inequality*. It contains no new mathematics: Every proof is one
line that refers to the files where the work is done. It is meant for a reader who wants to
check **what** has been proved without reading the proofs.

## What to read

To trust Stanley's inequality, nothing of this project has to be read except the statement of
`StanleySwitch.stanley_inequality_unfolded`: It mentions only notions of Mathlib (`StrictMono`,
`Equiv`, `Fin`, `Nat.card`). The last theorem, `StanleySwitch.stanley_inequality_paper`, states
the same in the numbering of the paper, and it uses in addition the one-line definition
`StanleySwitch.numLinExtAt`.

To trust that the theorems about the switch say what the paper says, read these definitions,
in this order. The pair `(A_M, B_M)` of the paper is `(A.refill M B, B.refill M A)`.

| Paper | Lean | File |
|---|---|---|
| row; column `A(v)` (§2.1) | `Row α n`; `A v` | `Row.lean` |
| legal row (§2.1) | `Row.Legal` | `Row.lean` |
| violated relation (§2.1) | `Row.Violates` | `Row.lean` |
| trial exchange `τ_M` (Definition 2.1) | `trial M`, `Row.refill` | `TrialExchange.lean` |
| forced letter (Definition 2.3) | `Forced` | `Switch.lean` |
| run of the switch (Definition 2.3) | `Run` | `Switch.lean` |
| final set of marks `C` (Definition 2.3) | `finalMarks A B {x}` | `Switch.lean` |
| output `σ_x(A, B) = (A', B')` (Definition 2.3) | `switch {x} (A, B)` | `Switch.lean` |
| the poset with a blank (§4.1) | `WithBlank α`, `blank` | `Padding.lean` |
| the rows `□W` and `W□` (§4.1) | `W.blankLeft`, `W.blankRight` | `Padding.lean` |
| erasing the blank (Definition 4.1) | `Row.eraseBlank` | `Padding.lean` |
| `𝓔_k` (§1.3) | `linExtAt n x (k - 1)` | `Injection.lean` |
| the injection `Φ` (Definition 4.1) | `phi x` | `Injection.lean` |

The switch of the paper has one initial mark `x`. Here the switch starts with any set `S` of
initial marks: `finalMarks A B S` and `switch S (A, B)`. The paper's switch is the case `S = {x}`.

The definition of `Row.refill` uses a function of Mathlib, `Finset.orderEmbOfFin`. A reader who
prefers not to unfold it can read `StanleySwitch.Row.eq_refill_iff` instead: `A.refill M B` is
the only row in which every marked letter is in the same column as in `A`, and in which the
unmarked letters stand in the order in which they stand in `B`.

## Conventions

Columns and positions are numbered from `0`, and the paper numbers them from `1`. Among the
statements of this file, this matters only in the sets `linExtAt n x k`, which is the set `𝓔_{k+1}`
of the paper; see `StanleySwitch.Injection`. The last theorem of this file is stated in the
numbering of the paper.

A row is a bijection `α ≃ Fin n`, so rows exist only when `n` is the number of elements of `α`.
For any other `n`, the statements about rows hold for the trivial reason that there are none.

## Main statements

* `StanleySwitch.switch_lemma`: Theorem 2.5, the Switch Lemma.
* `StanleySwitch.injection`: Theorem 1.3, without the statements (a) and (b) on running time.
* `StanleySwitch.stanley_inequality_unfolded`, `StanleySwitch.stanley_inequality_paper`:
  Theorem 1.2, Stanley's inequality.

## Further results

The other results of the paper that are formalized are stated in the files where they are
proved. Their statements in the numbering of the paper, with notions of Mathlib only, are in
`Challenge.lean` at the root of the project.

* Remark 2.6, the role of the hypothesis (2.2): `switch_swap` and `switch_lemma_of_ge`, in
  `Symmetry.lean`; its example, `HypothesisNeeded.First.not_le_switch_fst`, in
  `HypothesisNeeded.lean`.
* Theorem 5.1, the cases of equality: `equality_tfae`, in `Equality.lean`.
* Lemma 6.2, violations and rectangles: `trialViolates_iff_rect`, in `Missed.lean`.
* Theorem 6.3, the marks without the switch: `isGreatest_unmarkedLetters_finalMarks`, in
  `Missed.lean`.
* Theorem 1.5, which pairs are missed: `notMem_image_phi_iff_rect`, in `Missed.lean`.
* Remark 6.4, covers suffice: `exists_covBy_rect`, in `Missed.lean`.
* Theorem 6.5, certificate graphs: `notMem_image_phi_iff_exists_isCertificateGraph`, in
  `Missed.lean`.
* Theorem 6.9, a lower bound for the defect: `sum_le_defect`, in `Missed.lean`.
* Theorem 7.1, the rank inequality: `rank_inequality`; Theorem 7.2, its injection and the test
  for the image: `rankMap_injOn` and `mem_image_rankMap_iff`, in `Rank.lean`.
* An example with two initial marks of opposite kinds, which is not in the paper:
  `HypothesisNeeded.Second.not_unique`, in `HypothesisNeeded.lean`.
-/

@[expose] public section

namespace StanleySwitch

/-! ### Theorem 2.5 -/

/-- **Theorem 2.5** (Switch Lemma). Let `S` be a set of letters of a finite poset, and let
`(A, B)` be a pair of legal rows such that `A s ≤ B s` for every `s ∈ S`. Write `C` for the
final set of marks `finalMarks A B S` and `(A', B')` for the output `switch S (A, B)`. The paper
states the lemma for one initial mark `x`; that is the case `S = {x}`. Then:

* (a) The switch is well defined: A set is the final set of marks of some run of the switch if
  and only if it is `C`. In particular, all runs have the same output `(A', B')`, which is a
  pair of legal rows.
* (b) Marked letters keep their columns: `A' e = A e` and `B' e = B e` for every `e ∈ C`. In
  particular, `(A', B')` satisfies the hypothesis (2.2) again.
* (c) The switch is an involution: Applied to `(A', B')`, it has the output `(A, B)` and the
  same final set of marks `C`.
* (d) Unmarked letters obey column bounds: `B z ≤ A' z` and `B' z ≤ A z` for every `z ∉ C`. -/
theorem switch_lemma {α : Type*} {n : ℕ} [Fintype α] [DecidableEq α] [Preorder α]
    {A B : Row α n} {S : Finset α} (hA : A.Legal) (hB : B.Legal) (hS : ∀ s ∈ S, A s ≤ B s) :
    -- (a)
    ((∀ D, Run A B S D ↔ D = finalMarks A B S) ∧
      (switch S (A, B)).1.Legal ∧ (switch S (A, B)).2.Legal) ∧
    -- (b)
    ((∀ e ∈ finalMarks A B S, (switch S (A, B)).1 e = A e ∧ (switch S (A, B)).2 e = B e) ∧
      ∀ s ∈ S, (switch S (A, B)).1 s ≤ (switch S (A, B)).2 s) ∧
    -- (c)
    (switch S (switch S (A, B)) = (A, B) ∧
      finalMarks (switch S (A, B)).1 (switch S (A, B)).2 S = finalMarks A B S) ∧
    -- (d)
    (∀ z ∉ finalMarks A B S, B z ≤ (switch S (A, B)).1 z ∧ (switch S (A, B)).2 z ≤ A z) :=
  ⟨⟨fun _ => run_iff_eq_finalMarks hA hB hS, legal_switch_fst hA hB S, legal_switch_snd hA hB S⟩,
    ⟨fun _ he => ⟨switch_fst_apply_of_mem S A B he, switch_snd_apply_of_mem S A B he⟩,
      fun _ hs => switch_fst_le_switch_snd hS hs⟩,
    ⟨switch_switch hA hB hS, finalMarks_switch hA hB hS⟩,
    fun _ hz => ⟨le_switch_fst_of_notMem hA hB hS hz, switch_snd_le_of_notMem hA hB hS hz⟩⟩

/-! ### Theorem 1.3 -/

/-- **Theorem 1.3** (The injection). Let `x` be an element of a finite poset. The map `Φ` is an
injection from `𝓔_{j-1} × 𝓔_{j+1}` to `𝓔_j × 𝓔_j`.

Here `linExtAt n x k` is the set of linear extensions with `x` in position `k`, counted
from `0`, which is the set `𝓔_{k+1}` of the paper. So the statement below is the theorem for
`j = k + 2`, and `k` ranges over all natural numbers.

The statements (a) and (b) of Theorem 1.3, that `Φ` and the test for its image can be computed
in polynomial time, are not formalized. The test itself is Proposition 4.4,
`StanleySwitch.mem_image_phi_iff`. -/
theorem injection {α : Type*} {n : ℕ} [Fintype α] [DecidableEq α] [Preorder α] (x : α)
    (k : ℕ) :
    Set.MapsTo (phi x) (linExtAt n x k ×ˢ linExtAt n x (k + 2))
        (linExtAt n x (k + 1) ×ˢ linExtAt n x (k + 1)) ∧
      Set.InjOn (phi x) (linExtAt n x k ×ˢ linExtAt n x (k + 2)) :=
  ⟨phi_mapsTo x k, phi_injOn x k⟩

/-! ### Theorem 1.2 -/

/-- **Theorem 1.2** (Stanley's inequality), stated with notions of Mathlib only.

A linear extension of a finite partial order `α` is a strictly monotone bijection `f` from `α`
to `Fin (Fintype.card α)`, and `f x` is the position of `x`, counted from `0`. For every
natural number `k`, the number of linear extensions with `x` in position `k`, times the number
with `x` in position `k + 2`, is at most the square of the number with `x` in position
`k + 1`. -/
theorem stanley_inequality_unfolded {α : Type*} [PartialOrder α] [Fintype α] (x : α) (k : ℕ) :
    Nat.card {f : α ≃ Fin (Fintype.card α) // StrictMono f ∧ (f x : ℕ) = k} *
        Nat.card {f : α ≃ Fin (Fintype.card α) // StrictMono f ∧ (f x : ℕ) = k + 2} ≤
      Nat.card {f : α ≃ Fin (Fintype.card α) // StrictMono f ∧ (f x : ℕ) = k + 1} ^ 2 :=
  stanley_inequality (n := Fintype.card α) x k

/-- The number `a_k` of the paper: the number of linear extensions of `α` in which `x` is in
position `k`, where the positions are numbered from `1`, as in the paper. -/
noncomputable def numLinExtAt {α : Type*} [PartialOrder α] [Fintype α] (x : α) (k : ℕ) : ℕ :=
  Nat.card {f : α ≃ Fin (Fintype.card α) // StrictMono f ∧ (f x : ℕ) + 1 = k}

/-- **Theorem 1.2** (Stanley's inequality), in the numbering of the paper: `a_k² ≥ a_{k-1} a_{k+1}`
for `1 < k`.

The paper also assumes `k < n`. This is not needed: For `k ≥ n` there is no position `k + 1`,
so that `a_{k+1} = 0`. -/
theorem stanley_inequality_paper {α : Type*} [PartialOrder α] [Fintype α] (x : α) {k : ℕ}
    (hk : 1 < k) : numLinExtAt x (k - 1) * numLinExtAt x (k + 1) ≤ numLinExtAt x k ^ 2 := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
  have key : ∀ i, numLinExtAt x (i + 1) =
      Nat.card {f : α ≃ Fin (Fintype.card α) // StrictMono f ∧ (f x : ℕ) = i} := fun i => by
    simp only [numLinExtAt, Nat.add_right_cancel_iff]
  rw [show j + 2 - 1 = j + 1 from rfl, key j, key (j + 2), key (j + 1)]
  exact stanley_inequality_unfolded x j

/-! ### Axioms

The results depend only on the three standard axioms of Lean and Mathlib. The following
commands fail to compile if this ever changes. -/

/--
info: 'StanleySwitch.switch_lemma' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms switch_lemma

/--
info: 'StanleySwitch.injection' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms injection

/--
info: 'StanleySwitch.stanley_inequality_paper' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms stanley_inequality_paper

/--
info: 'StanleySwitch.equality_tfae' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms equality_tfae

/--
info: 'StanleySwitch.notMem_image_phi_iff_exists_isCertificateGraph' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms notMem_image_phi_iff_exists_isCertificateGraph

/--
info: 'StanleySwitch.sum_le_defect' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms sum_le_defect

/--
info: 'StanleySwitch.switch_lemma_of_ge' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms switch_lemma_of_ge

/--
info: 'StanleySwitch.rank_inequality' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms rank_inequality

end StanleySwitch

/-
Copyright (c) 2026 Ho Boon Suan. Released under the MIT license as described in the file LICENSE.
-/
module

public import StanleySwitch.SwitchLemma.Uniqueness
public import StanleySwitch.SwitchLemma.Reversal
public import StanleySwitch.SwitchLemma.ColumnBounds

/-!
# The Switch Lemma

This file states and proves Theorem 2.5, the Switch Lemma, of the paper
*An injection for Stanley's inequality*. The work is done in the files of the folder
`StanleySwitch/SwitchLemma`, which follow Section 3 of the paper subsection by subsection.

Let `(A, B)` be a pair of legal rows and `S` a set of letters with

  `A s ≤ B s` for every `s ∈ S`.  (2.2)

Then the switch with initial marks `S` has the following properties.

* (a) *It is well defined.* The final set of marks `C`, and therefore the output `(A', B')`, do
  not depend on the choices made in step 3: `StanleySwitch.Run.eq_finalMarks`.
* (b) *Marked letters keep their columns.* `StanleySwitch.switch_fst_apply_of_mem`,
  `StanleySwitch.switch_snd_apply_of_mem`. In particular, the output satisfies (2.2) again:
  `StanleySwitch.switch_fst_le_switch_snd`.
* (c) *It is an involution.* The switch with initial marks `S`, applied to `(A', B')`, has the
  output `(A, B)` and the same final set of marks: `StanleySwitch.switch_switch`,
  `StanleySwitch.finalMarks_switch`.
* (d) *Unmarked letters obey column bounds.* `StanleySwitch.le_switch_fst_of_notMem`,
  `StanleySwitch.switch_snd_le_of_notMem`.

The output of the switch is `switch S (A, B)`, and its final set of marks is `finalMarks A B S`;
see `StanleySwitch.Switch`.

The paper states the lemma for one initial mark `x`, with the hypothesis `A(x) ≤ B(x)`. That is
the case `S = {x}`. What remains true when the hypothesis fails is Remark 2.6 of the paper; see
`StanleySwitch.Symmetry`.
-/

@[expose] public section

open Finset

namespace StanleySwitch

variable {α : Type*} {n : ℕ} [Fintype α] [DecidableEq α] [Preorder α]
variable {A B : Row α n} {S C : Finset α} {e s z : α}

/-! ### The output is legal -/

/-- The top row of the output of the switch is legal. -/
theorem legal_switch_fst (hA : A.Legal) (hB : B.Legal) (S : Finset α) :
    (switch S (A, B)).1.Legal :=
  (run_finalMarks hA hB S).legal_fst

/-- The bottom row of the output of the switch is legal. -/
theorem legal_switch_snd (hA : A.Legal) (hB : B.Legal) (S : Finset α) :
    (switch S (A, B)).2.Legal :=
  (run_finalMarks hA hB S).legal_snd

/-! ### Part (a): the switch is well defined -/

/-- **Theorem 2.5(a)**. The final set of marks does not depend on the choices made in step 3:
Every run of the switch ends with the set `finalMarks A B S`. -/
theorem Run.eq_finalMarks (hA : A.Legal) (hB : B.Legal) (hS : ∀ s ∈ S, A s ≤ B s)
    (h : Run A B S C) : C = finalMarks A B S :=
  h.unique hA hB (invariant_of_forall_le hS) (run_finalMarks hA hB S)

/-- **Theorem 2.5(a)**. A set `C` is the final set of marks of a run of the switch if and only
if it is the set `finalMarks A B S`. -/
theorem run_iff_eq_finalMarks (hA : A.Legal) (hB : B.Legal) (hS : ∀ s ∈ S, A s ≤ B s) :
    Run A B S C ↔ C = finalMarks A B S :=
  ⟨Run.eq_finalMarks hA hB hS, fun h => h ▸ run_finalMarks hA hB S⟩

/-- A letter that is forced at the initial marks belongs to the final set of marks: Some run
marks it first, and by part (a) every run ends with the same set. -/
theorem Forced.mem_finalMarks (hA : A.Legal) (hB : B.Legal) (hS : ∀ s ∈ S, A s ≤ B s)
    {f : α} (hf : Forced A B S f) : f ∈ finalMarks A B S := by
  rw [← Run.eq_finalMarks hA hB hS (Run.mark hf (run_finalMarks hA hB (Insert.insert f S)))]
  exact subset_finalMarks A B _ (Finset.mem_insert_self f S)

/-! ### Part (b): marked letters keep their columns -/

/-- **Theorem 2.5(b)**, top row: `A'(e) = A(e)` for every letter `e` of the final set of
marks. -/
theorem switch_fst_apply_of_mem (S : Finset α) (A B : Row α n)
    (he : e ∈ finalMarks A B S) : (switch S (A, B)).1 e = A e :=
  A.refill_apply_of_mem B he

/-- **Theorem 2.5(b)**, bottom row: `B'(e) = B(e)` for every letter `e` of the final set of
marks. -/
theorem switch_snd_apply_of_mem (S : Finset α) (A B : Row α n)
    (he : e ∈ finalMarks A B S) : (switch S (A, B)).2 e = B e :=
  B.refill_apply_of_mem A he

/-- **Theorem 2.5(b)**, the last sentence: The output of the switch satisfies the
hypothesis (2.2) again. -/
theorem switch_fst_le_switch_snd (hS : ∀ s ∈ S, A s ≤ B s) (hs : s ∈ S) :
    (switch S (A, B)).1 s ≤ (switch S (A, B)).2 s := by
  rw [switch_fst_apply_of_mem S A B (subset_finalMarks A B S hs),
    switch_snd_apply_of_mem S A B (subset_finalMarks A B S hs)]
  exact hS s hs

/-! ### Part (c): the switch is an involution -/

/-- **Theorem 2.5(c)**. The switch on the output `(A', B')` has the same final set of marks as
the switch on `(A, B)`. -/
theorem finalMarks_switch (hA : A.Legal) (hB : B.Legal) (hS : ∀ s ∈ S, A s ≤ B s) :
    finalMarks (switch S (A, B)).1 (switch S (A, B)).2 S = finalMarks A B S :=
  (((run_finalMarks hA hB S).reverse hA hB hS).eq_finalMarks (legal_switch_fst hA hB S)
    (legal_switch_snd hA hB S) fun _ hs => switch_fst_le_switch_snd hS hs).symm

/-- **Theorem 2.5(c)** (The switch is an involution). The switch with initial marks `S`, applied
to the output `(A', B')`, has the output `(A, B)`. -/
theorem switch_switch (hA : A.Legal) (hB : B.Legal) (hS : ∀ s ∈ S, A s ≤ B s) :
    switch S (switch S (A, B)) = (A, B) := by
  rw [switch, finalMarks_switch hA hB hS]
  exact trial_trial _ (A, B)

/-! ### Part (d): column bounds for the unmarked letters -/

/-- The invariant (3.3) holds for the final set of marks. -/
theorem invariant_finalMarks (hA : A.Legal) (hB : B.Legal) (hS : ∀ s ∈ S, A s ≤ B s) :
    Invariant A B (finalMarks A B S) :=
  (run_finalMarks hA hB S).invariant hA hB (invariant_of_forall_le hS)

/-- **Theorem 2.5(d)**, top row: `A'(z) ≥ B(z)` for every letter `z` outside the final set of
marks. An unmarked letter does not move to the left when it passes from the bottom row to the
top row. -/
theorem le_switch_fst_of_notMem (hA : A.Legal) (hB : B.Legal) (hS : ∀ s ∈ S, A s ≤ B s)
    (hz : z ∉ finalMarks A B S) : B z ≤ (switch S (A, B)).1 z :=
  le_refill_of_notMem (invariant_finalMarks hA hB hS) hz

/-- **Theorem 2.5(d)**, bottom row: `B'(z) ≤ A(z)` for every letter `z` outside the final set
of marks. An unmarked letter does not move to the right when it passes from the top row to the
bottom row. -/
theorem switch_snd_le_of_notMem (hA : A.Legal) (hB : B.Legal) (hS : ∀ s ∈ S, A s ≤ B s)
    (hz : z ∉ finalMarks A B S) : (switch S (A, B)).2 z ≤ A z :=
  refill_le_of_notMem (invariant_finalMarks hA hB hS) hz

end StanleySwitch

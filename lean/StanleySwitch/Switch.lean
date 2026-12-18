/-
Copyright (c) 2026 Ho Boon Suan. Released under the MIT license as described in the file LICENSE.
-/
module

public import StanleySwitch.TrialExchange

/-!
# The switch

This file formalizes Section 2.3, "The procedure", of the paper
*An injection for Stanley's inequality*.

The switch of Definition 2.3 starts with a pair `(A, B)` of legal rows and an initial mark `x`.
Here it starts with a set `S` of initial marks, and the switch of the paper is the case `S = {x}`.
It runs as follows.

1. Put `M = S`.
2. Compute the trial exchange `(A_M, B_M)`. If both rows are legal, stop. The output is
   `(A_M, B_M)`, and `C = M` is the final set of marks.
3. Otherwise, choose a relation `u < v` that is violated in `A_M` or in `B_M`. Exactly one of `u`
   and `v` is unmarked. Add this letter to `M`, and return to step 2.

Step 3 involves a choice, so the procedure has many runs. We describe all of them by the
inductive predicate `StanleySwitch.Run`: `Run A B M C` says that some run that has arrived at the
marks `M` ends with the final set `C`. The two constructors are steps 2 and 3. For the output we
fix one run, `StanleySwitch.finalMarks`. That this involves no loss is the Switch Lemma
(`StanleySwitch.Run.eq_finalMarks` in `StanleySwitch.SwitchLemma`): Under its hypothesis, all
runs end with the same set of marks.

## Main definitions

* `StanleySwitch.TrialViolates`: a relation is violated in one of the two rows of a trial.
* `StanleySwitch.Forced`: a letter is *forced* at `M` if step 3 can add it to `M`.
* `StanleySwitch.Run`: the runs of the switch.
* `StanleySwitch.finalMarks`: the final set of marks of one particular run.
* `StanleySwitch.switch`: the output of the switch, as a map `σ_S` on pairs of rows. The map
  `σ_x` of the paper is `switch {x}`.

## Main statements

* `StanleySwitch.legal_trial_iff_forall_not_forced`: the trial exchange of two legal rows is
  legal exactly when no letter is forced. So a run can stop exactly when it cannot continue.
* `StanleySwitch.run_finalMarks`: the switch terminates. On legal rows, `finalMarks` is the
  final set of a run.
-/

@[expose] public section

open Finset

namespace StanleySwitch

variable {α : Type*} {n : ℕ} [Fintype α] [DecidableEq α] [Preorder α]

/-! ### Violated relations and forced letters -/

section Forced

variable (A B : Row α n) (M : Finset α) {f u v : α}

/-- The relation `u < v` is violated in the top row or in the bottom row of the trial exchange
with marks `M`. -/
def TrialViolates (u v : α) : Prop :=
  (A.refill M B).Violates u v ∨ (B.refill M A).Violates u v

/-- The letter `f` is *forced at `M`*: It is unmarked, and it is one of the two letters of a
relation that is violated in the trial exchange with marks `M`. These are the letters that step 3
of the switch can add to `M`. -/
def Forced (f : α) : Prop :=
  f ∉ M ∧ ∃ u v, TrialViolates A B M u v ∧ (f = u ∨ f = v)

variable {A B M}

theorem TrialViolates.lt (h : TrialViolates A B M u v) : u < v :=
  h.elim Row.Violates.lt Row.Violates.lt

/-- **Lemma 2.2** for both rows of the trial: A relation that is violated in the trial exchange
of two legal rows has exactly one marked letter. -/
theorem TrialViolates.mem_iff_notMem (hA : A.Legal) (hB : B.Legal)
    (h : TrialViolates A B M u v) : u ∈ M ↔ v ∉ M :=
  h.elim (Row.Violates.mem_iff_notMem hA hB) (Row.Violates.mem_iff_notMem hB hA)

theorem Forced.notMem (hf : Forced A B M f) : f ∉ M :=
  hf.1

/-- The trial exchange of two legal rows is legal exactly when no letter is forced. -/
theorem legal_trial_iff_forall_not_forced (hA : A.Legal) (hB : B.Legal) :
    (A.refill M B).Legal ∧ (B.refill M A).Legal ↔ ∀ f, ¬Forced A B M f := by
  constructor
  · rintro ⟨hA', hB'⟩ f ⟨-, u, v, h | h, -⟩
    · exact hA'.not_violates u v h
    · exact hB'.not_violates u v h
  · intro h
    have key : ∀ u v, ¬TrialViolates A B M u v := by
      intro u v huv
      by_cases hu : u ∈ M
      · exact h v ⟨(huv.mem_iff_notMem hA hB).1 hu, u, v, huv, Or.inr rfl⟩
      · exact h u ⟨hu, u, v, huv, Or.inl rfl⟩
    exact ⟨Row.legal_iff_forall_not_violates.2 fun u v huv => key u v (Or.inl huv),
      Row.legal_iff_forall_not_violates.2 fun u v huv => key u v (Or.inr huv)⟩

end Forced

/-! ### Runs of the switch -/

section Run

variable (A B : Row α n)

/-- The runs of the switch on the pair of rows `(A, B)` (Definition 2.3).

`Run A B M C` says that some run of the switch that has arrived at the set of marks `M` ends
with the final set of marks `C`. In particular, `Run A B S C` says that `C` is the final set of
some run with the initial marks `S`. The output of such a run is the trial exchange with
marks `C`. -/
inductive Run : Finset α → Finset α → Prop
  /-- Step 2: If both rows of the trial exchange with marks `M` are legal, the run stops, and
  `M` is the final set of marks. -/
  | stop {M : Finset α} (hA : (A.refill M B).Legal) (hB : (B.refill M A).Legal) : Run M M
  /-- Step 3: The run adds a letter that is forced at `M`, and continues. -/
  | mark {M C : Finset α} {f : α} (hf : Forced A B M f) (h : Run (insert f M) C) : Run M C

variable {A B} {M C : Finset α}

/-- Marks are never removed. -/
theorem Run.subset (h : Run A B M C) : M ⊆ C := by
  induction h with
  | stop => exact Subset.rfl
  | mark _ _ ih => exact (subset_insert _ _).trans ih

/-- The top row of the output of a run is legal. -/
theorem Run.legal_fst (h : Run A B M C) : (A.refill C B).Legal := by
  induction h with
  | stop hA _ => exact hA
  | mark _ _ ih => exact ih

/-- The bottom row of the output of a run is legal. -/
theorem Run.legal_snd (h : Run A B M C) : (B.refill C A).Legal := by
  induction h with
  | stop _ hB => exact hB
  | mark _ _ ih => exact ih

/-- A letter that occurs in no relation is never marked, unless it is an initial mark. -/
theorem Run.notMem_of_forall_not_lt {z : α} (h : Run A B M C) (hz : z ∉ M)
    (hlt : ∀ w, ¬z < w ∧ ¬w < z) : z ∉ C := by
  induction h with
  | stop => exact hz
  | mark hf _ ih =>
    refine ih fun hmem => ?_
    rcases mem_insert.1 hmem with rfl | hmem
    · obtain ⟨-, u, v, huv, rfl | rfl⟩ := hf
      · exact (hlt v).1 huv.lt
      · exact (hlt u).2 huv.lt
    · exact hz hmem

end Run

/-! ### One run, and the output of the switch -/

open Classical in
/-- The final set of marks of the switch on the pair of rows `(A, B)` with initial marks `S`.

This is the final set of the run that makes its choices in step 3 by a choice function
(`Classical.choose`), not by an explicit rule. By the Switch
Lemma, every other run ends with the same set (`StanleySwitch.Run.eq_finalMarks`). -/
noncomputable def finalMarks (A B : Row α n) (M : Finset α) : Finset α :=
  if h : ∃ f, Forced A B M f then finalMarks A B (insert h.choose M) else M
termination_by #Mᶜ
decreasing_by
  rw [compl_insert]
  exact card_erase_lt_of_mem (mem_compl.2 h.choose_spec.notMem)

/-- The initial marks are among the final marks. -/
theorem subset_finalMarks (A B : Row α n) (S : Finset α) : S ⊆ finalMarks A B S := by
  fun_induction finalMarks A B S with
  | case1 M h ih => exact (subset_insert _ M).trans ih
  | case2 M h => exact Subset.rfl

/-- The switch terminates: On a pair of legal rows, `finalMarks` is the final set of a run. -/
theorem run_finalMarks {A B : Row α n} (hA : A.Legal) (hB : B.Legal) (M : Finset α) :
    Run A B M (finalMarks A B M) := by
  fun_induction finalMarks A B M with
  | case1 M h ih => exact .mark h.choose_spec ih
  | case2 M h =>
    obtain ⟨hA', hB'⟩ := (legal_trial_iff_forall_not_forced hA hB).2 (not_exists.1 h)
    exact .stop hA' hB'

/-- The *switch* `σ_S` with initial marks `S` (Definition 2.3), as a map on pairs of rows. Its
value at `(A, B)` is the output `(A', B')` of the switch, that is, the trial exchange with the
final set of marks. The map `σ_x` of the paper, with the one initial mark `x`, is `switch {x}`. -/
noncomputable def switch (S : Finset α) (P : Row α n × Row α n) : Row α n × Row α n :=
  trial (finalMarks P.1 P.2 S) P

theorem switch_fst (S : Finset α) (A B : Row α n) :
    (switch S (A, B)).1 = A.refill (finalMarks A B S) B :=
  rfl

theorem switch_snd (S : Finset α) (A B : Row α n) :
    (switch S (A, B)).2 = B.refill (finalMarks A B S) A :=
  rfl

end StanleySwitch

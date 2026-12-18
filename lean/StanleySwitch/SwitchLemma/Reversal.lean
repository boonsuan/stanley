/-
Copyright (c) 2026 Ho Boon Suan. Released under the MIT license as described in the file LICENSE.
-/
module

public import StanleySwitch.SwitchLemma.ForcedMarks

/-!
# Reversal

This file formalizes Section 3.6, "Reversal", of the paper
*An injection for Stanley's inequality*.

Let `C` be the final set of marks of a run of the switch on `(A, B)`, and let
`(A', B') = (A.refill C B, B.refill C A)` be its output. The proof shows that the same sequence
of sets of marks is a run of the switch on `(A', B')`: The letters of `C` are in the same
columns in `A'` as in `A`, and in `B'` as in `B`, so the coordinates of these letters agree
(equation (3.7)), and the crossing criterion gives the same forced letters.

## Main statements

* `StanleySwitch.Run.reverse`: Proposition 3.7. The run on the output `(A', B')` ends with the
  same final set `C`. Its output is the trial exchange of `(A', B')` with marks `C`, which is
  `(A, B)` by `StanleySwitch.trial_trial`.
-/

@[expose] public section

open Finset

namespace StanleySwitch

variable {α : Type*} {n : ℕ} [Fintype α] [DecidableEq α] [Preorder α]
variable {A B : Row α n} {M S C : Finset α}

omit [Preorder α] in
/-- **Equation (3.7)**. For marks `M ⊆ C`, a letter of `C` has the same coordinate in
`A.refill C B` as in `A`. -/
theorem coord_refill_of_subset (A B : Row α n) (hMC : M ⊆ C) {v : α} (hv : v ∈ C) :
    (A.refill C B).coord M v = A.coord M v :=
  Row.coord_congr M (fun _ he => A.refill_apply_of_mem B (hMC he)) (A.refill_apply_of_mem B hv)

/-- The inductive statement in the proof of Proposition 3.7: A run on `(A, B)` from `M` to `C`
is also a run on the output `(A', B')`, if the invariant (3.3) holds at `M` for both pairs. -/
private theorem Run.reverse_aux (hA : A.Legal) (hB : B.Legal) (h : Run A B M C)
    (hM : Invariant A B M) (hM' : Invariant (A.refill C B) (B.refill C A) M) :
    Run (A.refill C B) (B.refill C A) M C := by
  induction h with
  | @stop M hA' hB' =>
    -- The trial exchange of `(A', B')` with marks `C` is the legal pair `(A, B)`.
    refine .stop ?_ ?_
    · rwa [Row.refill_refill]
    · rwa [Row.refill_refill]
  | @mark M C f hf hfC ih =>
    have hA' := hfC.legal_fst
    have hB' := hfC.legal_snd
    -- The letter `f` is forced at `M` for the pair `(A', B')` as well.
    have hf' : Forced (A.refill C B) (B.refill C A) M f := by
      obtain ⟨hfM, u, v, huv, hfuv⟩ := hf
      have hone := huv.mem_iff_notMem hA hB
      refine ⟨hfM, u, v, ?_, hfuv⟩
      -- Both `u` and `v` belong to `M ∪ {f}`, hence to `C`.
      have hsub : insert f M ⊆ C := hfC.subset
      have hMC : M ⊆ C := (subset_insert f M).trans hsub
      have huC : u ∈ C := by
        by_cases hu : u ∈ M
        · exact hMC hu
        · have hv : v ∈ M := not_not.1 (mt hone.2 hu)
          have hfu : f = u := hfuv.resolve_right fun hfv => hfM (hfv ▸ hv)
          exact hsub (hfu ▸ mem_insert_self f M)
      have hvC : v ∈ C := by
        by_cases hv : v ∈ M
        · exact hMC hv
        · have hu : u ∈ M := hone.2 hv
          have hfv : f = v := hfuv.resolve_left fun hfu => hfM (hfu ▸ hu)
          exact hsub (hfv ▸ mem_insert_self f M)
      refine (trialViolates_iff hA' hB' hM' huv.lt hone).2 ?_
      rw [coord_refill_of_subset A B hMC hvC, coord_refill_of_subset B A hMC huC]
      exact huv.coord_le hA hB hM
    exact .mark hf' (ih (hM.insert hA hB hf) (hM'.insert hA' hB' hf'))

/-- **Proposition 3.7** (Reversal). Let `C` be the final set of marks of a run of the switch on
`(A, B)` with initial marks `S`, and let `(A', B') = (A.refill C B, B.refill C A)` be its output.
Then some run of the switch on `(A', B')` with initial marks `S` has the final set `C`. Its
output is `(A, B)`, by equation (2.1).

The paper says that *the* switch on `(A', B')` has the final set `C`. Together with the
uniqueness of Proposition 3.6, this is `StanleySwitch.finalMarks_switch`. -/
theorem Run.reverse (hA : A.Legal) (hB : B.Legal) (hS : ∀ s ∈ S, A s ≤ B s)
    (h : Run A B S C) : Run (A.refill C B) (B.refill C A) S C := by
  refine h.reverse_aux hA hB (invariant_of_forall_le hS) (invariant_of_forall_le fun s hs => ?_)
  rw [A.refill_apply_of_mem B (h.subset hs), B.refill_apply_of_mem A (h.subset hs)]
  exact hS s hs

end StanleySwitch

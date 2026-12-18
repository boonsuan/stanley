/-
Copyright (c) 2026 Ho Boon Suan. Released under the MIT license as described in the file LICENSE.
-/
module

public import StanleySwitch.SwitchLemma.ForcedMarks

/-!
# The final set of marks is unique

This file formalizes Section 3.5, "The final set of marks is unique", of the paper
*An injection for Stanley's inequality*.

The proof is the argument of Figure 3 of the paper: Two different first steps can always be
completed to a diamond.

## Main statements

* `StanleySwitch.Run.unique`: Proposition 3.6. All runs that pass through a set of marks for
  which the invariant (3.3) holds end with the same final set of marks.
-/

@[expose] public section

open Finset

namespace StanleySwitch

variable {α : Type*} {n : ℕ} [Fintype α] [DecidableEq α] [Preorder α]
variable {A B : Row α n} {M C C' : Finset α}

/-- **Proposition 3.6** (Uniqueness). All runs of the switch that pass through a set `M` of
marks for which the invariant (3.3) holds end with the same final set of marks.

This is the "more general statement" in the proof of the paper. The paper states it for
reachable sets `M`; the invariant is all that the proof uses. -/
theorem Run.unique (hA : A.Legal) (hB : B.Legal) (hM : Invariant A B M) (h : Run A B M C)
    (h' : Run A B M C') : C = C' := by
  -- Induction on the number of unmarked letters.
  induction hk : #Mᶜ using Nat.strong_induction_on generalizing M C C' with
  | _ k ih =>
    subst hk
    -- A run that passes through `M ∪ {f}` has fewer unmarked letters ahead of it.
    have hlt : ∀ {f : α}, f ∉ M → #(insert f M)ᶜ < #Mᶜ := fun hf => by
      rw [compl_insert]
      exact card_erase_lt_of_mem (mem_compl.2 hf)
    cases h with
    | stop hA' hB' =>
      cases h' with
      | stop => rfl
      | mark hg _ =>
        exact absurd hg ((legal_trial_iff_forall_not_forced hA hB).1 ⟨hA', hB'⟩ _)
    | @mark _ _ f hf hfC =>
      cases h' with
      | stop hA' hB' =>
        exact absurd hf ((legal_trial_iff_forall_not_forced hA hB).1 ⟨hA', hB'⟩ _)
      | @mark _ _ g hg hgC =>
        by_cases hfg : f = g
        · subst hfg
          exact ih _ (hlt hf.notMem) (hM.insert hA hB hf) hfC hgC rfl
        · -- The diamond: `g` is forced at `M ∪ {f}`, and `f` is forced at `M ∪ {g}`. So some
          -- run passes through `M ∪ {f}` and then through `M ∪ {f, g}`, and some run passes
          -- through `M ∪ {g}` and then through `M ∪ {f, g}`. Let `D` be the final set of a run
          -- that continues from `M ∪ {f, g}`.
          have hgf : Forced A B (insert f M) g := hg.insert hA hB hM hf (Ne.symm hfg)
          have hfg' : Forced A B (insert g M) f := hf.insert hA hB hM hg hfg
          have hD := run_finalMarks hA hB (insert g (insert f M))
          have hD' : Run A B (insert f (insert g M)) (finalMarks A B (insert g (insert f M))) := by
            rw [insert_comm f g M]
            exact hD
          have h1 := ih _ (hlt hf.notMem) (hM.insert hA hB hf) hfC (.mark hgf hD) rfl
          have h2 := ih _ (hlt hg.notMem) (hM.insert hA hB hg) hgC (.mark hfg' hD') rfl
          exact h1.trans h2.symm

end StanleySwitch

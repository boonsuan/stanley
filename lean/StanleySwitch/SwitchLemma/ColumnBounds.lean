/-
Copyright (c) 2026 Ho Boon Suan. Released under the MIT license as described in the file LICENSE.
-/
module

public import StanleySwitch.SwitchLemma.Crossing

/-!
# Column bounds

This file formalizes Section 3.7, "Column bounds", of the paper
*An injection for Stanley's inequality*.

An unmarked letter does not move to the left when it passes from the bottom row to the top row,
and it does not move to the right when it passes from the top row to the bottom row. The proof
needs only the invariant (3.3) for the set of marks.

The paper compares the `m`th free columns of the two rows. Here the same comparison is made
letter by letter: The column of a letter is the number of unmarked letters to its left plus the
number of marked letters to its left (`StanleySwitch.Row.unmarkedBefore_add_markedBefore`), and
by Lemma 3.2 a marked letter is to the left of an unmarked letter exactly when its coordinate is
smaller.

## Main statements

* `StanleySwitch.le_refill_of_notMem`, `StanleySwitch.refill_le_of_notMem`: Proposition 3.8.
-/

@[expose] public section

open Finset

namespace StanleySwitch

variable {α : Type*} {n : ℕ} [Fintype α] [DecidableEq α]
variable {A B : Row α n} {C : Finset α} {z : α}

/-- **Proposition 3.8**, first bound: `A'(z) ≥ B(z)` for every unmarked letter `z`, where
`A' = A.refill C B` is the top row of the trial exchange with marks `C`. -/
theorem le_refill_of_notMem (hC : Invariant A B C) (hz : z ∉ C) : B z ≤ A.refill C B z := by
  have h1 := B.unmarkedBefore_add_markedBefore C z
  have h2 := (A.refill C B).unmarkedBefore_add_markedBefore C z
  rw [A.unmarkedBefore_refill_of_notMem B hz] at h2
  -- Every marked letter to the left of `z` in `B` is to the left of `z` in `A'`.
  have h3 : B.markedBefore C z ≤ (A.refill C B).markedBefore C z := by
    refine card_le_card fun e he => ?_
    obtain ⟨heC, hlt⟩ := mem_filter.1 he
    refine mem_filter.2 ⟨heC, ((A.refill C B).lt_iff_coord_lt (Or.inr hz)).2 ?_⟩
    rw [A.coord_refill_of_mem B heC, A.coord_refill_of_notMem B hz]
    exact (hC e heC).trans_lt (B.coord_lt_coord_of_lt (Or.inr hz) hlt)
  rw [Fin.le_def]
  omega

/-- **Proposition 3.8**, second bound: `B'(z) ≤ A(z)` for every unmarked letter `z`, where
`B' = B.refill C A` is the bottom row of the trial exchange with marks `C`. -/
theorem refill_le_of_notMem (hC : Invariant A B C) (hz : z ∉ C) : B.refill C A z ≤ A z := by
  have h1 := A.unmarkedBefore_add_markedBefore C z
  have h2 := (B.refill C A).unmarkedBefore_add_markedBefore C z
  rw [B.unmarkedBefore_refill_of_notMem A hz] at h2
  -- Every marked letter to the left of `z` in `B'` is to the left of `z` in `A`.
  have h3 : (B.refill C A).markedBefore C z ≤ A.markedBefore C z := by
    refine card_le_card fun e he => ?_
    obtain ⟨heC, hlt⟩ := mem_filter.1 he
    refine mem_filter.2 ⟨heC, (A.lt_iff_coord_lt (Or.inr hz)).2 ?_⟩
    have h4 := (B.refill C A).coord_lt_coord_of_lt (Or.inr hz) hlt
    rw [B.coord_refill_of_mem A heC, B.coord_refill_of_notMem A hz] at h4
    exact (hC e heC).trans_lt h4
  rw [Fin.le_def]
  omega

end StanleySwitch

/-
Copyright (c) 2026 Ho Boon Suan. Released under the MIT license as described in the file LICENSE.
-/
module

public import StanleySwitch.SwitchLemma.Coordinates

/-!
# Persistence

This file formalizes Section 3.3, "Persistence", of the paper
*An injection for Stanley's inequality*.

The lemma of this section is the heart of the proof of the Switch Lemma. It says that a
comparison between a top coordinate and a bottom coordinate survives when one more letter `f` is
marked, provided that the coordinates of `f` itself are in the right order.

## Main statements

* `StanleySwitch.persistence`: Lemma 3.4.
-/

@[expose] public section

open Finset

namespace StanleySwitch

variable {α : Type*} {n : ℕ} [Fintype α] [DecidableEq α]
variable {A B : Row α n} {M : Finset α} {f u v : α}

/-- **Lemma 3.4** (Persistence). Let `f` be an unmarked letter with `p_M(f) ≤ q_M(f)`. Then for
all letters `u` and `v`, which may be marked or unmarked, equal or different, `p_M(u) ≤ q_M(v)`
implies the same inequality for the marks `M ∪ {f}`. -/
theorem persistence (hf : f ∉ M) (hpq : A.coord M f ≤ B.coord M f)
    (h : A.coord M u ≤ B.coord M v) : A.coord (insert f M) u ≤ B.coord (insert f M) v := by
  -- When `f` becomes marked, the coordinates of `u`, `v`, and `f` decrease by known amounts.
  have hu := A.coord_insert hf u
  have hv := B.coord_insert hf v
  have hfA := A.coord_insert hf f
  have hfB := B.coord_insert hf f
  simp only [lt_irrefl, ite_false, ite_true] at hfA hfB
  rcases lt_trichotomy (A u) (A f) with hAu | hAu | hAu
  · -- `u` is to the left of `f` in the top row: Its coordinate does not change.
    rw [ite_eq_left hAu] at hu
    have h1 := A.coord_le_coord_of_lt (insert f M) hAu
    rcases lt_trichotomy (B v) (B f) with hBv | hBv | hBv
    · rw [ite_eq_left hBv] at hv
      omega
    · obtain rfl : v = f := B.injective hBv
      omega
    · have h2 := B.coord_le_coord_of_lt (insert f M) hBv
      omega
  · -- `u = f`: Its coordinate decreases by `1`.
    obtain rfl : u = f := A.injective hAu
    rcases lt_trichotomy (B v) (B u) with hBv | hBv | hBv
    · rw [ite_eq_left hBv] at hv
      omega
    · obtain rfl : v = u := B.injective hBv
      omega
    · have h2 := B.coord_le_coord_of_lt (insert u M) hBv
      omega
  · -- `u` is to the right of `f` in the top row: Its coordinate decreases by `2`, and this
    -- is the largest amount by which the coordinate of `v` can decrease.
    have hne : u ≠ f := fun huf => hAu.ne' (congrArg A huf)
    rw [ite_eq_right hAu.asymm, ite_eq_right hne] at hu
    split_ifs at hv <;> omega

end StanleySwitch

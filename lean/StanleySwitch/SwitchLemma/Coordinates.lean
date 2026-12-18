/-
Copyright (c) 2026 Ho Boon Suan. Released under the MIT license as described in the file LICENSE.
-/
module

public import StanleySwitch.TrialExchange

/-!
# Coordinates

This file formalizes Section 3.1, "Coordinates", of the paper
*An injection for Stanley's inequality*.

Fix a set `M` of marks. The paper gives every unmarked letter the length `1` and every marked
letter the length `0`, lays the letters of a row end to end on the number line, and calls the
midpoint of the piece that a letter covers its *coordinate*. So the coordinate of a letter `v` is
the number of unmarked letters to the left of `v`, plus `1/2` if `v` is itself unmarked
(Definition 3.1).

**We work with twice this number**, so that all coordinates are natural numbers:
`StanleySwitch.Row.coord A M v` is twice the coordinate of `v` in the row `A`. The paper writes
`p_M(v)` for the coordinate in the top row `A` and `q_M(v)` for the coordinate in the bottom
row `B`; here `A.coord M v = 2 p_M(v)` and `B.coord M v = 2 q_M(v)`. Every statement of
Section 3 compares two coordinates, so it reads the same for the doubled numbers. The constants
in formulas (3.1) and (3.2) and the amounts in `StanleySwitch.Row.coord_insert` are doubled:
`0`, `1`, `2` in place of `0`, `1/2`, `1`. In (3.1) and (3.2), the columns are also shifted by
one, because they are counted from `0`.

## Main statements

* `StanleySwitch.Row.coord_add_two_mul_markedBefore`: formula (3.1).
* `StanleySwitch.Row.coord_empty`: formula (3.2), the coordinates with no marks.
* `StanleySwitch.Row.coord_le_coord_of_lt`, `StanleySwitch.Row.coord_lt_coord_of_lt`,
  `StanleySwitch.Row.lt_iff_coord_lt`: Lemma 3.2(i), coordinates and order.
* `StanleySwitch.Row.coord_refill_of_mem`, `StanleySwitch.Row.coord_refill_of_notMem`:
  Lemma 3.2(ii). The trial exchange keeps the coordinates of the marked letters and swaps the two
  coordinates of every unmarked letter.
* `StanleySwitch.Row.coord_insert`: how the coordinates change when one more letter is marked.
-/

@[expose] public section

open Finset

namespace StanleySwitch.Row

variable {α : Type*} {n : ℕ} [Fintype α] [DecidableEq α]
variable (A : Row α n) (M : Finset α) (B : Row α n) {e f v w z : α}

/-- **Definition 3.1**, doubled. `A.coord M v` is twice the coordinate of the letter `v` in the
row `A` with respect to the marks `M`: twice the number of unmarked letters to the left of `v`,
plus `1` if `v` is itself unmarked. -/
def coord (v : α) : ℕ :=
  2 * A.unmarkedBefore M v + if v ∈ M then 0 else 1

variable {M}

theorem coord_of_mem (he : e ∈ M) : A.coord M e = 2 * A.unmarkedBefore M e := by
  simp [coord, he]

theorem coord_of_notMem (hz : z ∉ M) : A.coord M z = 2 * A.unmarkedBefore M z + 1 := by
  simp [coord, hz]

variable (M)

/-- **Formula (3.1)**. The coordinate of `v` is given by the column of `v`, the number of marked
letters to its left, and whether `v` is marked.

The paper writes `p_M(v) = A(v) - 1 - |{e ∈ M : A(e) < A(v)}| + (1/2 if v ∉ M)`, with columns
counted from `1`. Here `A v` counts from `0`, so it is `A(v) - 1`, and both sides are doubled. -/
theorem coord_add_two_mul_markedBefore (v : α) :
    A.coord M v + 2 * A.markedBefore M v = 2 * A v + if v ∈ M then 0 else 1 := by
  have h := A.unmarkedBefore_add_markedBefore M v
  rw [coord]
  omega

/-- **Formula (3.2)**. With no marks, the coordinate of a letter is given by its column.

The paper writes `p_∅(v) = A(v) - 1/2`, with columns counted from `1`. Here `A v` counts from
`0`, so it is `A(v) - 1`, and `2 * A v + 1 = 2 A(v) - 1` is twice the coordinate. -/
theorem coord_empty (v : α) : A.coord ∅ v = 2 * A v + 1 := by
  simp [coord, unmarkedBefore_empty]

/-- The coordinate of `v` depends only on the column of `v`, on the columns of the marked
letters, and on whether `v` is marked. This is the remark after formula (3.1) that the proof of
the reversal uses. -/
theorem coord_congr {A A' : Row α n} (hM : ∀ e ∈ M, A' e = A e) (hv : A' v = A v) :
    A'.coord M v = A.coord M v := by
  have h := A.coord_add_two_mul_markedBefore M v
  have h' := A'.coord_add_two_mul_markedBefore M v
  have hm : A'.markedBefore M v = A.markedBefore M v :=
    congrArg card <| filter_congr fun e he => by rw [hM e he, hv]
  rw [hm, hv] at h'
  omega

/-! ### Coordinates and order: Lemma 3.2(i) -/

/-- **Lemma 3.2(i)**. If `v` is to the left of `w`, then the coordinate of `v` is at most the
coordinate of `w`. -/
theorem coord_le_coord_of_lt (h : A v < A w) : A.coord M v ≤ A.coord M w := by
  by_cases hv : v ∈ M
  · have := A.unmarkedBefore_mono M h.le
    simp only [coord, hv, ite_true]
    omega
  · have := A.unmarkedBefore_lt_of_lt M hv h
    simp only [coord, hv, ite_false]
    omega

variable {M}

/-- **Lemma 3.2(i)**. If `v` is to the left of `w`, and `v` and `w` are not both marked, then the
coordinate of `v` is smaller than the coordinate of `w`. -/
theorem coord_lt_coord_of_lt (hvw : v ∉ M ∨ w ∉ M) (h : A v < A w) :
    A.coord M v < A.coord M w := by
  by_cases hv : v ∈ M
  · have := A.unmarkedBefore_mono M h.le
    have hw : w ∉ M := hvw.resolve_left (not_not.2 hv)
    simp only [coord, hv, hw, ite_true, ite_false]
    omega
  · have := A.unmarkedBefore_lt_of_lt M hv h
    simp only [coord, hv, ite_false]
    omega

/-- **Lemma 3.2(i)**. If `v` and `w` are not both marked, then `v` is to the left of `w` if and
only if the coordinate of `v` is smaller than the coordinate of `w`. -/
theorem lt_iff_coord_lt (hvw : v ∉ M ∨ w ∉ M) : A v < A w ↔ A.coord M v < A.coord M w := by
  refine ⟨A.coord_lt_coord_of_lt hvw, fun h => ?_⟩
  by_contra hlt
  rcases (not_lt.1 hlt).eq_or_lt with heq | hwv
  · rw [A.injective heq] at h
    exact lt_irrefl _ h
  · exact h.asymm (A.coord_lt_coord_of_lt hvw.symm hwv)

/-! ### Coordinates in the trial exchange: Lemma 3.2(ii) -/

/-- **Lemma 3.2(ii)**. A marked letter keeps its coordinate in the trial exchange. -/
theorem coord_refill_of_mem (he : e ∈ M) : (A.refill M B).coord M e = A.coord M e := by
  rw [coord, coord, A.unmarkedBefore_refill_of_mem B he]

/-- **Lemma 3.2(ii)**. An unmarked letter enters the row `A.refill M B` with the coordinate that
it has in `B`. So the trial exchange swaps the two coordinates of every unmarked letter. -/
theorem coord_refill_of_notMem (hz : z ∉ M) : (A.refill M B).coord M z = B.coord M z := by
  rw [coord, coord, A.unmarkedBefore_refill_of_notMem B hz]

/-! ### Marking one more letter -/

/-- When a letter `f` becomes marked, the coordinate of a letter `w` decreases by `0` if `w` is
to the left of `f`, by `1` if `w = f`, and by `2` if `w` is to the right of `f`. In the paper
these amounts are `0`, `1/2`, and `1`: The tile of `f` shrinks to its midpoint. This is the
first step of the proof of Lemma 3.4. -/
theorem coord_insert (hf : f ∉ M) (w : α) :
    A.coord (insert f M) w + (if A w < A f then 0 else if w = f then 1 else 2) =
      A.coord M w := by
  have h := A.unmarkedBefore_insert M hf w
  rcases lt_trichotomy (A w) (A f) with hlt | heq | hgt
  · have hne : w ≠ f := fun hwf => hlt.ne (congrArg A hwf)
    rw [ite_eq_right hlt.asymm] at h
    simp only [coord, mem_insert, hne, false_or, ite_eq_left hlt]
    omega
  · obtain rfl : w = f := A.injective heq
    rw [ite_eq_right (lt_irrefl _)] at h
    simp only [coord, mem_insert, true_or, hf, lt_irrefl, ite_true, ite_false]
    omega
  · have hne : w ≠ f := fun hwf => hgt.ne' (congrArg A hwf)
    rw [ite_eq_left hgt] at h
    simp only [coord, mem_insert, hne, false_or, ite_eq_right hgt.asymm, ite_false]
    omega

end StanleySwitch.Row

/-
Copyright (c) 2026 Ho Boon Suan. Released under the MIT license as described in the file LICENSE.
-/
module

public import StanleySwitch.Switch
public import StanleySwitch.SwitchLemma.Coordinates

/-!
# The crossing criterion

This file formalizes Section 3.2, "The crossing criterion", of the paper
*An injection for Stanley's inequality*.

Recall from `StanleySwitch.SwitchLemma.Coordinates` that `A.coord M v` and `B.coord M v` are
twice the coordinates `p_M(v)` and `q_M(v)` of the paper.

## Main definitions

* `StanleySwitch.Invariant`: the invariant (3.3) of the procedure, `p_M(e) ≤ q_M(e)` for every
  marked letter `e`.

## Main statements

* `StanleySwitch.trialViolates_iff`: Lemma 3.3. Under the invariant, a relation `u < v` with
  exactly one marked letter is violated in the trial exchange if and only if `p_M(v) ≤ q_M(u)`.
* `StanleySwitch.coord_chain`: the chain (3.5), `p_M(u) < p_M(v) ≤ q_M(u) < q_M(v)`.
-/

@[expose] public section

namespace StanleySwitch

variable {α : Type*} {n : ℕ} [Fintype α] [DecidableEq α] [Preorder α]
variable {A B : Row α n} {M : Finset α} {u v : α}

/-- **The invariant (3.3)** of the switch: Every marked letter is at least as far to the left
in the top row as in the bottom row, measured by coordinates. -/
def Invariant (A B : Row α n) (M : Finset α) : Prop :=
  ∀ e ∈ M, A.coord M e ≤ B.coord M e

/-- In a legal row, the two letters of a relation `u < v` have coordinates in the same order,
unless both are marked. This is (3.6) in the proof of Lemma 3.3. -/
theorem Row.Legal.coord_lt_coord (hA : A.Legal) (huv : u < v) (h : u ∉ M ∨ v ∉ M) :
    A.coord M u < A.coord M v :=
  A.coord_lt_coord_of_lt h (hA.lt huv)

/-- A relation `u < v` whose letters are not both marked is violated in a row exactly when the
coordinates of `u` and `v` in this row are in the wrong order. -/
theorem Row.violates_iff_coord_le (huv : u < v) (h : u ∉ M ∨ v ∉ M) :
    A.Violates u v ↔ A.coord M v ≤ A.coord M u := by
  rw [Row.Violates, and_iff_right huv, ← not_lt, ← A.lt_iff_coord_lt h, not_lt]
  exact ⟨le_of_lt, fun hle => lt_of_le_of_ne hle (A.injective.ne huv.ne')⟩

/-! ### Lemma 3.3 -/

/-- **Lemma 3.3**, for a marked letter `v` and the top row: The relation `u < v` is violated in
the top row of the trial exchange exactly when `p_M(v) ≤ q_M(u)`. -/
theorem violates_refill_iff_of_mem_right (huv : u < v) (hu : u ∉ M) (hv : v ∈ M) :
    (A.refill M B).Violates u v ↔ A.coord M v ≤ B.coord M u := by
  rw [Row.violates_iff_coord_le huv (Or.inl hu), A.coord_refill_of_mem B hv,
    A.coord_refill_of_notMem B hu]

/-- **Lemma 3.3**, for a marked letter `v` and the bottom row: The relation `u < v` is never
violated in the bottom row of the trial exchange. -/
theorem not_violates_refill_of_mem_right (hA : A.Legal) (hM : Invariant A B M) (huv : u < v)
    (hu : u ∉ M) (hv : v ∈ M) : ¬(B.refill M A).Violates u v := by
  rw [Row.violates_iff_coord_le huv (Or.inl hu), B.coord_refill_of_mem A hv,
    B.coord_refill_of_notMem A hu, not_le]
  exact (hA.coord_lt_coord huv (Or.inl hu)).trans_le (hM v hv)

/-- **Lemma 3.3**, for a marked letter `u` and the bottom row: The relation `u < v` is violated
in the bottom row of the trial exchange exactly when `p_M(v) ≤ q_M(u)`. -/
theorem violates_refill_iff_of_mem_left (huv : u < v) (hu : u ∈ M) (hv : v ∉ M) :
    (B.refill M A).Violates u v ↔ A.coord M v ≤ B.coord M u := by
  rw [Row.violates_iff_coord_le huv (Or.inr hv), B.coord_refill_of_mem A hu,
    B.coord_refill_of_notMem A hv]

/-- **Lemma 3.3**, for a marked letter `u` and the top row: The relation `u < v` is never
violated in the top row of the trial exchange. -/
theorem not_violates_refill_of_mem_left (hB : B.Legal) (hM : Invariant A B M) (huv : u < v)
    (hu : u ∈ M) (hv : v ∉ M) : ¬(A.refill M B).Violates u v := by
  rw [Row.violates_iff_coord_le huv (Or.inr hv), A.coord_refill_of_mem B hu,
    A.coord_refill_of_notMem B hv, not_le]
  exact (hM u hu).trans_lt (hB.coord_lt_coord huv (Or.inr hv))

/-- **Lemma 3.3** (Crossing criterion). Let `M` be a set of marks for which the invariant (3.3)
holds, and let `u < v` be a relation such that exactly one of `u` and `v` is marked. Then the
relation is violated in the trial exchange with marks `M` if and only if `p_M(v) ≤ q_M(u)`.
This inequality is (3.4). -/
theorem trialViolates_iff (hA : A.Legal) (hB : B.Legal) (hM : Invariant A B M) (huv : u < v)
    (h : u ∈ M ↔ v ∉ M) : TrialViolates A B M u v ↔ A.coord M v ≤ B.coord M u := by
  by_cases hu : u ∈ M
  · have hv := h.1 hu
    rw [TrialViolates, violates_refill_iff_of_mem_left (A := A) (B := B) huv hu hv]
    exact or_iff_right (not_violates_refill_of_mem_left hB hM huv hu hv)
  · have hv := not_not.1 (mt h.2 hu)
    rw [TrialViolates, violates_refill_iff_of_mem_right (A := A) (B := B) huv hu hv]
    exact or_iff_left (not_violates_refill_of_mem_right hA hM huv hu hv)

/-- The crossing criterion for a relation that is known to be violated: It has exactly one
marked letter by Lemma 2.2, so (3.4) holds. -/
theorem TrialViolates.coord_le (hA : A.Legal) (hB : B.Legal) (hM : Invariant A B M)
    (h : TrialViolates A B M u v) : A.coord M v ≤ B.coord M u :=
  (trialViolates_iff hA hB hM h.lt (h.mem_iff_notMem hA hB)).1 h

/-- **The chain (3.5)** of Lemma 3.3: If `u < v` is a relation whose letters are not both
marked, and `p_M(v) ≤ q_M(u)`, then `p_M(u) < p_M(v) ≤ q_M(u) < q_M(v)`. -/
theorem coord_chain (hA : A.Legal) (hB : B.Legal) (huv : u < v) (h : u ∉ M ∨ v ∉ M)
    (hc : A.coord M v ≤ B.coord M u) :
    A.coord M u < A.coord M v ∧ A.coord M v ≤ B.coord M u ∧ B.coord M u < B.coord M v :=
  ⟨hA.coord_lt_coord huv h, hc, hB.coord_lt_coord huv h⟩

end StanleySwitch

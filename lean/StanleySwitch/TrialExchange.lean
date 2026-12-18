/-
Copyright (c) 2026 Ho Boon Suan. Released under the MIT license as described in the file LICENSE.
-/
module

public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Fintype.EquivFin
public import StanleySwitch.Row

/-!
# The trial exchange

This file formalizes Section 2.2, "The trial exchange", of the paper
*An injection for Stanley's inequality*.

Let `(A, B)` be a pair of rows and `M` a set of marks. The trial exchange with marks `M`
produces the pair `(A_M, B_M)` of Definition 2.1:

* In `A_M`, every marked letter is in the same column as in `A`, and the free columns of `A` are
  filled, from left to right, with the unmarked subword of `B`.
* In `B_M`, the same with the roles of `A` and `B` exchanged.

The two rows are built by one operation, `StanleySwitch.Row.refill`: The row `A_M` is
`A.refill M B`, and the row `B_M` is `B.refill M A`.

## Main definitions

* `StanleySwitch.Row.freeCols`: the free columns of a row.
* `StanleySwitch.Row.refill`: keep the marked letters of a row in their columns, and fill its
  free columns with the unmarked subword of another row.
* `StanleySwitch.trial`: the trial exchange `τ_M` as a map on pairs of rows.

## Main statements

* `StanleySwitch.Row.refill_apply_of_mem`: marked letters keep their columns.
* `StanleySwitch.Row.refill_lt_refill_iff`: the unmarked letters of `A.refill M B` stand in the
  order in which they stand in `B`.
* `StanleySwitch.Row.eq_of_unmarkedBefore_eq`: a row is determined by the columns of its marked
  letters and the order of its unmarked letters.
* `StanleySwitch.Row.eq_refill_iff`: a characterization of the trial exchange that does not refer
  to its construction.
* `StanleySwitch.Row.refill_eq_zero_iff`, `StanleySwitch.Row.refill_eq_last_iff`: where the
  trial exchange puts a letter that is in the first or in the last column.
* `StanleySwitch.trial_trial`: the trial exchange is undone by repeating it, equation (2.1).
* `StanleySwitch.Row.Violates.mem_iff_notMem`: Lemma 2.2, what a trial can violate.
-/

@[expose] public section

open Finset

namespace StanleySwitch

variable {α : Type*} {n : ℕ} [Fintype α] [DecidableEq α]

namespace Row

variable (A : Row α n) (M : Finset α) (B : Row α n) {c : Fin n} {e v w z : α}

/-! ### Free columns -/

/-- The *free columns* of the row `A`: the columns of its unmarked letters. -/
def freeCols : Finset (Fin n) :=
  Mᶜ.map A.toEmbedding

theorem mem_freeCols : c ∈ A.freeCols M ↔ A.symm c ∉ M := by
  rw [freeCols, mem_map_equiv, mem_compl]

@[simp]
theorem apply_mem_freeCols : A v ∈ A.freeCols M ↔ v ∉ M := by
  rw [mem_freeCols, Equiv.symm_apply_apply]

theorem card_freeCols : #(A.freeCols M) = #Mᶜ :=
  card_map _

/-- The free columns of a row depend only on the columns of its marked letters. -/
theorem freeCols_congr {A A' : Row α n} (h : ∀ e ∈ M, A' e = A e) :
    A'.freeCols M = A.freeCols M := by
  ext c
  rw [mem_freeCols, mem_freeCols, not_iff_not]
  constructor <;> intro hc
  · have hAc : A.symm c = A'.symm c :=
      A.symm_apply_eq.2 (by rw [← h _ hc, A'.apply_symm_apply])
    rwa [hAc]
  · have hAc : A'.symm c = A.symm c :=
      A'.symm_apply_eq.2 (by rw [h _ hc, A.apply_symm_apply])
    rwa [hAc]

/-- The number of unmarked letters to the left of `v`, counted by their columns. -/
theorem unmarkedBefore_eq_card_freeCols (v : α) :
    A.unmarkedBefore M v = #{c ∈ A.freeCols M | c < A v} := by
  rw [unmarkedBefore, freeCols, filter_map, card_map]
  rfl

/-- A free column is determined by the number of free columns to its left. -/
private theorem eq_of_card_filter_lt_eq {F : Finset (Fin n)} {c d : Fin n} (hc : c ∈ F)
    (hd : d ∈ F) (h : #{x ∈ F | x < c} = #{x ∈ F | x < d}) : c = d := by
  have key : ∀ {c d : Fin n}, c ∈ F → c < d → #{x ∈ F | x < c} < #{x ∈ F | x < d} := by
    intro c d hc hcd
    refine card_lt_card ⟨fun x hx => ?_, fun hsub => ?_⟩
    · exact mem_filter.2 ⟨(mem_filter.1 hx).1, (mem_filter.1 hx).2.trans hcd⟩
    · exact lt_irrefl _ (mem_filter.1 (hsub (mem_filter.2 ⟨hc, hcd⟩))).2
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · exact (key hc hlt).ne h
  · exact (key hd hlt).ne' h

/-- A row is determined by the columns of its marked letters and the order of its unmarked
letters. -/
theorem eq_of_unmarkedBefore_eq {A A' : Row α n} (hM : ∀ e ∈ M, A' e = A e)
    (hu : ∀ z ∉ M, A'.unmarkedBefore M z = A.unmarkedBefore M z) : A' = A := by
  ext v : 1
  by_cases hv : v ∈ M
  · exact hM v hv
  · refine eq_of_card_filter_lt_eq (F := A.freeCols M) ?_ ((A.apply_mem_freeCols M).2 hv) ?_
    · rw [← freeCols_congr M hM]
      exact (A'.apply_mem_freeCols M).2 hv
    · rw [← A.unmarkedBefore_eq_card_freeCols, ← hu v hv, A'.unmarkedBefore_eq_card_freeCols,
        freeCols_congr M hM]

/-! ### Refilling a row -/

/-- The function behind `StanleySwitch.Row.refill`; use `refill` instead. A marked letter keeps
its column in `A`. An unmarked letter that has `m` unmarked letters to its left in `B` is entered
into the free column of `A` that has `m` free columns to its left. -/
def refillAux (v : α) : Fin n :=
  if hv : v ∈ M then A v
  else (A.freeCols M).orderEmbOfFin (A.card_freeCols M)
    ⟨B.unmarkedBefore M v, B.unmarkedBefore_lt_card_compl M hv⟩

theorem refillAux_mem_freeCols (hv : v ∉ M) : refillAux A M B v ∈ A.freeCols M := by
  rw [refillAux, dite_eq_right hv]
  exact orderEmbOfFin_mem _ _ _

theorem refillAux_injective : Function.Injective (refillAux A M B) := by
  intro v w h
  by_cases hv : v ∈ M <;> by_cases hw : w ∈ M
  · simpa [refillAux, hv, hw] using h
  · have hmem := refillAux_mem_freeCols A M B hw
    rw [← h, refillAux, dite_eq_left hv, apply_mem_freeCols] at hmem
    exact absurd hv hmem
  · have hmem := refillAux_mem_freeCols A M B hv
    rw [h, refillAux, dite_eq_left hw, apply_mem_freeCols] at hmem
    exact absurd hw hmem
  · rw [refillAux, refillAux, dite_eq_right hv, dite_eq_right hw] at h
    exact B.unmarkedBefore_injOn M hv hw (congrArg Fin.val (RelEmbedding.injective _ h))

/-- One row of the trial exchange (Definition 2.1). In `A.refill M B`, every marked letter is in
the same column as in `A`, and the free columns of `A` are filled, from left to right, with the
unmarked subword of `B`.

For a pair of rows `(A, B)`, the trial exchange with marks `M` is the pair
`(A.refill M B, B.refill M A)`, which the paper calls `(A_M, B_M)`. -/
noncomputable def refill : Row α n :=
  Equiv.ofBijective (refillAux A M B) <|
    (Fintype.bijective_iff_injective_and_card _).2
      ⟨refillAux_injective A M B, Fintype.card_congr A⟩

variable {M}

/-- Marked letters keep their columns. -/
theorem refill_apply_of_mem (he : e ∈ M) : A.refill M B e = A e :=
  dite_eq_left he

/-- The unmarked letters of `A.refill M B` stand in the order in which they stand in `B`. -/
theorem refill_lt_refill_iff (hz : z ∉ M) (hw : w ∉ M) :
    A.refill M B z < A.refill M B w ↔ B z < B w := by
  simp only [refill, Equiv.ofBijective_apply, refillAux, dite_eq_right hz, dite_eq_right hw,
    OrderEmbedding.lt_iff_lt, Fin.mk_lt_mk]
  exact B.unmarkedBefore_lt_iff M hz

variable (M)

/-- The rows `A` and `A.refill M B` have the same free columns. -/
@[simp]
theorem freeCols_refill : (A.refill M B).freeCols M = A.freeCols M :=
  freeCols_congr M fun _ he => A.refill_apply_of_mem B he

variable {M}

/-- An unmarked letter has as many unmarked letters to its left in `A.refill M B` as in `B`. -/
theorem unmarkedBefore_refill_of_notMem (hz : z ∉ M) :
    (A.refill M B).unmarkedBefore M z = B.unmarkedBefore M z :=
  congrArg card <| filter_congr fun _ hw => A.refill_lt_refill_iff B (mem_compl.1 hw) hz

/-- A marked letter has as many unmarked letters to its left in `A.refill M B` as in `A`. -/
theorem unmarkedBefore_refill_of_mem (he : e ∈ M) :
    (A.refill M B).unmarkedBefore M e = A.unmarkedBefore M e := by
  rw [unmarkedBefore_eq_card_freeCols, unmarkedBefore_eq_card_freeCols, freeCols_refill,
    refill_apply_of_mem A B he]

/-- A characterization of the trial exchange that does not refer to its construction:
`A.refill M B` is the only row in which every marked letter is in the same column as in `A`, and
in which the unmarked letters stand in the order in which they stand in `B`. -/
theorem eq_refill_iff {T : Row α n} :
    T = A.refill M B ↔
      (∀ e ∈ M, T e = A e) ∧ ∀ z ∉ M, ∀ w ∉ M, (T z < T w ↔ B z < B w) := by
  constructor
  · rintro rfl
    exact ⟨fun e he => A.refill_apply_of_mem B he, fun z hz w hw => A.refill_lt_refill_iff B hz hw⟩
  · rintro ⟨h1, h2⟩
    refine eq_of_unmarkedBefore_eq M (fun e he => ?_) (fun z hz => ?_)
    · rw [h1 e he, A.refill_apply_of_mem B he]
    · rw [A.unmarkedBefore_refill_of_notMem B hz]
      exact congrArg card <| filter_congr fun w hw => h2 w (mem_compl.1 hw) z hz

variable (M)

/-- Refilling twice gives back the row: This is one half of equation (2.1). -/
@[simp]
theorem refill_refill : (A.refill M B).refill M (B.refill M A) = A := by
  refine eq_of_unmarkedBefore_eq M (fun e he => ?_) (fun z hz => ?_)
  · rw [refill_apply_of_mem _ _ he, refill_apply_of_mem _ _ he]
  · rw [unmarkedBefore_refill_of_notMem _ _ hz, unmarkedBefore_refill_of_notMem _ _ hz]

/-- With no marks, the trial exchange exchanges the two rows. -/
@[simp]
theorem refill_empty : A.refill ∅ B = B :=
  eq_of_unmarkedBefore_eq ∅ (fun _ he => absurd he (notMem_empty _)) fun _ hz =>
    A.unmarkedBefore_refill_of_notMem B hz

/-- With all letters marked, the trial exchange changes nothing. -/
@[simp]
theorem refill_univ : A.refill univ B = A :=
  Equiv.ext fun v => A.refill_apply_of_mem B (mem_univ v)

/-! ### The first and the last free column

These two statements are used for Proposition 4.5: They say where the trial exchange puts a
letter that is in the first or in the last column of the row that it comes from. -/

variable {M}

/-- An unmarked letter in the first column of `B` is entered into the first free column of `A`.
This is the first column if and only if the letter in the first column of `A` is unmarked. -/
theorem refill_eq_zero_iff {n : ℕ} (A B : Row α (n + 1)) {M : Finset α} {z : α} (hz : z ∉ M)
    (hB : B z = 0) : A.refill M B z = 0 ↔ A.symm 0 ∉ M := by
  rw [← mem_freeCols, ← A.freeCols_refill M B]
  refine ⟨fun h => h ▸ (apply_mem_freeCols _ M).2 hz, fun h => ?_⟩
  -- Some unmarked letter `y` is in the first column of `A.refill M B`. It is not to the left
  -- of `z` there, because it is not to the left of `z` in `B`.
  rw [mem_freeCols] at h
  by_contra hne
  have hlt : A.refill M B ((A.refill M B).symm 0) < A.refill M B z := by
    rw [Equiv.apply_symm_apply]
    exact Fin.pos_of_ne_zero hne
  have hlt' := (A.refill_lt_refill_iff B h hz).1 hlt
  rw [hB] at hlt'
  exact Fin.not_lt_zero _ hlt'

/-- An unmarked letter in the last column of `B` is entered into the last free column of `A`.
This is the last column if and only if the letter in the last column of `A` is unmarked. -/
theorem refill_eq_last_iff {n : ℕ} (A B : Row α (n + 1)) {M : Finset α} {z : α} (hz : z ∉ M)
    (hB : B z = Fin.last n) : A.refill M B z = Fin.last n ↔ A.symm (Fin.last n) ∉ M := by
  rw [← mem_freeCols, ← A.freeCols_refill M B]
  refine ⟨fun h => h ▸ (apply_mem_freeCols _ M).2 hz, fun h => ?_⟩
  rw [mem_freeCols] at h
  by_contra hne
  have hlt : A.refill M B z < A.refill M B ((A.refill M B).symm (Fin.last n)) := by
    rw [Equiv.apply_symm_apply]
    exact Fin.lt_last_iff_ne_last.2 hne
  have hlt' := (A.refill_lt_refill_iff B hz h).1 hlt
  rw [hB] at hlt'
  exact (Fin.le_last _).not_gt hlt'

variable {A B}

/-- **Lemma 2.2** (What a trial can violate). If a relation `u < v` is violated in a row of the
trial exchange of two legal rows, then exactly one of the letters `u` and `v` is marked. -/
theorem Violates.mem_iff_notMem [Preorder α] {u v : α} (hA : A.Legal) (hB : B.Legal)
    (h : (A.refill M B).Violates u v) : u ∈ M ↔ v ∉ M := by
  by_cases hu : u ∈ M <;> by_cases hv : v ∈ M
  · have h2 := h.2
    rw [refill_apply_of_mem _ _ hu, refill_apply_of_mem _ _ hv] at h2
    exact absurd h2 (hA.lt h.1).asymm
  · exact iff_of_true hu hv
  · exact iff_of_false hu (not_not.2 hv)
  · exact absurd ((refill_lt_refill_iff _ _ hv hu).1 h.2) (hB.lt h.1).asymm

end Row

/-! ### The trial exchange on pairs of rows -/

/-- The *trial exchange* `τ_M` with marks `M` (Definition 2.1). It sends the pair of rows
`(A, B)` to the pair `(A_M, B_M)`. -/
noncomputable def trial (M : Finset α) (P : Row α n × Row α n) : Row α n × Row α n :=
  (P.1.refill M P.2, P.2.refill M P.1)

@[simp]
theorem trial_fst (M : Finset α) (P : Row α n × Row α n) :
    (trial M P).1 = P.1.refill M P.2 :=
  rfl

@[simp]
theorem trial_snd (M : Finset α) (P : Row α n × Row α n) :
    (trial M P).2 = P.2.refill M P.1 :=
  rfl

/-- **Equation (2.1)**. The trial exchange is undone by repeating it. -/
@[simp]
theorem trial_trial (M : Finset α) (P : Row α n × Row α n) : trial M (trial M P) = P :=
  Prod.ext (P.1.refill_refill M P.2) (P.2.refill_refill M P.1)

theorem trial_involutive (M : Finset α) :
    Function.Involutive (trial M : Row α n × Row α n → Row α n × Row α n) :=
  trial_trial M

end StanleySwitch

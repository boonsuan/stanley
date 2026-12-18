/-
Copyright (c) 2026 Ho Boon Suan. Released under the MIT license as described in the file LICENSE.
-/
module

public import Mathlib.Data.Set.Card
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Order.Sum.Order
public import StanleySwitch.Row

/-!
# Padding with a blank

This file formalizes Section 4.1, "Padding", of the paper
*An injection for Stanley's inequality*.

Let `α` be a poset with `n` elements. The paper adds one new element, the blank `□`, which is
incomparable with every element of `α`. Here the new poset is `StanleySwitch.WithBlank α`, the
disjoint sum `α ⊕ Unit` with its usual order, in which elements of different summands are
incomparable. A letter `v` of `α` is the letter `Sum.inl v` of `WithBlank α`, and the blank is
`StanleySwitch.blank`.

For a word `W` of `α`, the paper writes `□W` and `W□` for the rows of the new poset with the
blank in the first and in the last column. Here they are `W.blankLeft` and `W.blankRight`. In
the other direction, `R.eraseBlank` is the word that remains when the blank is erased from a
row `R` of the new poset.

## Main definitions

* `StanleySwitch.WithBlank`, `StanleySwitch.blank`: the poset with a blank added.
* `StanleySwitch.Row.blankLeft`, `StanleySwitch.Row.blankRight`: the rows `□W` and `W□`.
* `StanleySwitch.Row.eraseBlank`: erase the blank from a row.

## Main statements

* `StanleySwitch.Row.blankLeft_eraseBlank`, `StanleySwitch.Row.blankRight_eraseBlank`: a row with
  the blank in the first column is `□W`, and a row with the blank in the last column is `W□`,
  where `W` is the row with the blank erased.
* `StanleySwitch.Row.legal_blankLeft`, `StanleySwitch.Row.legal_blankRight`: `□W` and `W□` are
  legal exactly when `W` is a linear extension.
* `StanleySwitch.Row.Legal.eraseBlank`: erasing the blank from a legal row of the new poset
  gives a linear extension of `α`.

The paper also notes the converse of the last statement, that a blank can be inserted into a
linear extension in any column: This is `StanleySwitch.Row.insertBlank`, which the rank
inequality of Section 7 uses. Its first and last columns give `□W` and `W□`
(`StanleySwitch.Row.insertBlank_zero`, `StanleySwitch.Row.insertBlank_last`).
-/

@[expose] public section

namespace StanleySwitch

variable {α : Type*} {n : ℕ}

/-- The poset `α` with a *blank* added: one new element that is incomparable with every element
of `α`. The paper writes `P^□` for this poset. -/
abbrev WithBlank (α : Type*) : Type _ := α ⊕ Unit

/-- The blank `□`. -/
abbrev blank : WithBlank α := Sum.inr ()

theorem not_blank_lt [Preorder α] (w : WithBlank α) : ¬blank < w := by
  rcases w with w | w
  · exact Sum.not_inr_lt_inl
  · exact fun h => lt_irrefl _ (Sum.inr_lt_inr_iff.1 h)

theorem not_lt_blank [Preorder α] (w : WithBlank α) : ¬w < blank := by
  rcases w with w | w
  · exact Sum.not_inl_lt_inr
  · exact fun h => lt_irrefl _ (Sum.inr_lt_inr_iff.1 h)

namespace Row

variable (W : Row α n) (R : Row (WithBlank α) (n + 1)) {v w : α}

/-! ### The rows `□W` and `W□` -/

/-- The row `□W`: the word `W` with a blank in front. -/
def blankLeft : Row (WithBlank α) (n + 1) where
  toFun := Sum.elim (fun v => (W v).succ) fun _ => 0
  invFun := Fin.cases blank fun c => Sum.inl (W.symm c)
  left_inv := by rintro (v | _) <;> simp
  right_inv c := by cases c using Fin.cases <;> simp

/-- The row `W□`: the word `W` followed by a blank. -/
def blankRight : Row (WithBlank α) (n + 1) where
  toFun := Sum.elim (fun v => (W v).castSucc) fun _ => Fin.last n
  invFun := Fin.lastCases blank fun c => Sum.inl (W.symm c)
  left_inv := by rintro (v | _) <;> simp
  right_inv c := by cases c using Fin.lastCases <;> simp

/-- A letter is one column further to the right in `□W` than in `W`. -/
@[simp]
theorem blankLeft_inl (v : α) : W.blankLeft (Sum.inl v) = (W v).succ :=
  rfl

@[simp]
theorem blankLeft_blank : W.blankLeft blank = 0 :=
  rfl

/-- A letter is in the same column in `W□` as in `W`. -/
@[simp]
theorem blankRight_inl (v : α) : W.blankRight (Sum.inl v) = (W v).castSucc :=
  rfl

@[simp]
theorem blankRight_blank : W.blankRight blank = Fin.last n :=
  rfl

/-! ### Erasing the blank -/

/-- The letters of `α` are the letters of `WithBlank α` other than the blank. -/
def inlEquiv : α ≃ {y : WithBlank α // y ≠ blank} where
  toFun v := ⟨Sum.inl v, Sum.inl_ne_inr⟩
  invFun
    | ⟨Sum.inl v, _⟩ => v
    | ⟨Sum.inr _, h⟩ => absurd rfl h
  left_inv _ := rfl
  right_inv := by
    rintro ⟨v | _, hy⟩
    · rfl
    · exact absurd rfl hy

/-- Erase the blank from a row of `WithBlank α`. What remains is a row of `α`: The letters to
the right of the blank move one column to the left. -/
def eraseBlank : Row α n :=
  (inlEquiv.trans (R.subtypeEquiv fun _ => R.injective.ne_iff.symm)).trans
    (finSuccAboveEquiv (R blank)).symm

/-- The defining property of `eraseBlank`: Putting the column of the blank back gives the
column of the letter in `R`. -/
theorem succAbove_eraseBlank (v : α) :
    (R blank).succAbove (R.eraseBlank v) = R (Sum.inl v) :=
  congrArg Subtype.val <| (finSuccAboveEquiv (R blank)).apply_symm_apply
    ⟨R (Sum.inl v), R.injective.ne Sum.inl_ne_inr⟩

/-- Erasing the blank does not change the order of the letters. -/
theorem eraseBlank_lt_eraseBlank_iff :
    R.eraseBlank v < R.eraseBlank w ↔ R (Sum.inl v) < R (Sum.inl w) := by
  rw [← R.succAbove_eraseBlank v, ← R.succAbove_eraseBlank w, Fin.succAbove_lt_succAbove_iff]

@[simp]
theorem eraseBlank_blankLeft : W.blankLeft.eraseBlank = W := by
  ext v : 1
  have h := W.blankLeft.succAbove_eraseBlank v
  rw [blankLeft_blank, Fin.succAbove_zero, blankLeft_inl] at h
  exact Fin.succ_injective _ h

@[simp]
theorem eraseBlank_blankRight : W.blankRight.eraseBlank = W := by
  ext v : 1
  have h := W.blankRight.succAbove_eraseBlank v
  rw [blankRight_blank, Fin.succAbove_last, blankRight_inl] at h
  exact Fin.castSucc_injective _ h

theorem blankLeft_injective : Function.Injective (blankLeft : Row α n → _) :=
  Function.LeftInverse.injective eraseBlank_blankLeft

theorem blankRight_injective : Function.Injective (blankRight : Row α n → _) :=
  Function.LeftInverse.injective eraseBlank_blankRight

variable {R}

/-- A row with the blank in the first column is `□W`, where `W` is the row with the blank
erased. -/
theorem blankLeft_eraseBlank (h : R blank = 0) : R.eraseBlank.blankLeft = R := by
  ext y : 1
  rcases y with v | _
  · rw [blankLeft_inl, ← R.succAbove_eraseBlank v, h, Fin.succAbove_zero]
  · exact h.symm

/-- A row with the blank in the last column is `W□`, where `W` is the row with the blank
erased. -/
theorem blankRight_eraseBlank (h : R blank = Fin.last n) : R.eraseBlank.blankRight = R := by
  ext y : 1
  rcases y with v | _
  · rw [blankRight_inl, ← R.succAbove_eraseBlank v, h, Fin.succAbove_last]
  · exact h.symm

/-! ### Legal rows -/

section Legal

variable [Preorder α] {W}

/-- Erasing the blank from a legal row gives a linear extension of `α`. -/
theorem Legal.eraseBlank (hR : R.Legal) : R.eraseBlank.Legal := fun _ _ huv =>
  R.eraseBlank_lt_eraseBlank_iff.2 (hR.lt (Sum.inl_lt_inl_iff.2 huv))

private theorem legal_of_forall_inl {R : Row (WithBlank α) (n + 1)}
    (h : ∀ u v : α, u < v → R (Sum.inl u) < R (Sum.inl v)) : R.Legal := by
  rintro (u | _) (v | _) huv
  · exact h u v (Sum.inl_lt_inl_iff.1 huv)
  · exact absurd huv (not_lt_blank _)
  · exact absurd huv (not_blank_lt _)
  · exact absurd huv (not_blank_lt _)

/-- The row `□W` is legal exactly when `W` is a linear extension. -/
@[simp]
theorem legal_blankLeft : W.blankLeft.Legal ↔ W.Legal := by
  refine ⟨fun h => ?_, fun h => legal_of_forall_inl fun u v huv => ?_⟩
  · simpa using h.eraseBlank
  · simpa using h.lt huv

/-- The row `W□` is legal exactly when `W` is a linear extension. -/
@[simp]
theorem legal_blankRight : W.blankRight.Legal ↔ W.Legal := by
  refine ⟨fun h => ?_, fun h => legal_of_forall_inl fun u v huv => ?_⟩
  · simpa using h.eraseBlank
  · simpa using h.lt huv

end Legal

/-! ### Inserting a blank into any column

The rows `□W` and `W□` have the blank in the first and in the last column. The rank inequality
of Section 7 needs the blank in any column. -/

section InsertBlank

variable (W : Row α n) (c : Fin (n + 1))

/-- The row of `WithBlank α` obtained by inserting a blank into the column `c` of `W`. The
letters to the right of the blank move one column to the right. -/
noncomputable def insertBlank : Row (WithBlank α) (n + 1) :=
  Equiv.ofBijective (Sum.elim (fun v => c.succAbove (W v)) fun _ => c) <| by
    refine ⟨?_, fun d => ?_⟩
    · rintro (v | ⟨⟩) (w | ⟨⟩) h <;> simp only [Sum.elim_inl, Sum.elim_inr] at h
      · exact congrArg Sum.inl (W.injective (Fin.succAbove_right_injective h))
      · exact absurd h (Fin.succAbove_ne _ _)
      · exact absurd h.symm (Fin.succAbove_ne _ _)
      · rfl
    · by_cases h : d = c
      · exact ⟨blank, h.symm⟩
      · obtain ⟨k, hk⟩ := Fin.exists_succAbove_eq h
        exact ⟨Sum.inl (W.symm k), by simp [hk]⟩

/-- A letter of `α` moves one column to the right if it is not to the left of the blank. -/
@[simp]
theorem insertBlank_inl (v : α) : W.insertBlank c (Sum.inl v) = c.succAbove (W v) :=
  rfl

/-- The blank is in the column `c`. -/
@[simp]
theorem insertBlank_blank : W.insertBlank c blank = c :=
  rfl

/-- Inserting a blank into `W` and erasing it again gives `W`. -/
@[simp]
theorem eraseBlank_insertBlank : (W.insertBlank c).eraseBlank = W := by
  ext v : 1
  have h := (W.insertBlank c).succAbove_eraseBlank v
  rw [insertBlank_blank, insertBlank_inl] at h
  exact Fin.succAbove_right_injective h

/-- Inserting the blank into the first column gives `□W`. -/
theorem insertBlank_zero : W.insertBlank 0 = W.blankLeft := by
  ext y : 1
  rcases y with v | ⟨⟩
  · simp [blankLeft_inl]
  · rfl

/-- Inserting the blank into the last column gives `W□`. -/
theorem insertBlank_last : W.insertBlank (Fin.last n) = W.blankRight := by
  ext y : 1
  rcases y with v | ⟨⟩
  · simp [blankRight_inl]
  · rfl

variable {W c}

/-- A row of `WithBlank α` is obtained by inserting the blank into the row with the blank
erased. -/
theorem insertBlank_eraseBlank (R : Row (WithBlank α) (n + 1)) :
    R.eraseBlank.insertBlank (R blank) = R := by
  ext y : 1
  rcases y with v | ⟨⟩
  · rw [insertBlank_inl, R.succAbove_eraseBlank v]
  · rfl

/-- A row with a blank determines the row and the column of the blank: Erase the blank, and
look up its column. -/
theorem insertBlank_injective :
    Function.Injective fun P : Row α n × Fin (n + 1) => P.1.insertBlank P.2 := by
  rintro ⟨W, c⟩ ⟨W', c'⟩ h
  simp only at h
  have h1 := congrArg eraseBlank h
  have h2 := congrArg (fun R => R blank) h
  simp only [eraseBlank_insertBlank, insertBlank_blank] at h1 h2
  rw [h1, h2]

/-- A row with a blank inserted is legal exactly when the row is a linear extension. -/
theorem legal_insertBlank [Preorder α] : (W.insertBlank c).Legal ↔ W.Legal := by
  refine ⟨fun h => by simpa using h.eraseBlank, fun h => ?_⟩
  rintro (u | ⟨⟩) (v | ⟨⟩) huv
  · rw [insertBlank_inl, insertBlank_inl, Fin.succAbove_lt_succAbove_iff]
    exact h.lt (Sum.inl_lt_inl_iff.1 huv)
  · exact absurd huv (not_lt_blank _)
  · exact absurd huv (not_blank_lt _)
  · exact absurd huv (not_blank_lt _)

/-- A row of `WithBlank α` is legal exactly when the row with the blank erased is a linear
extension. -/
theorem legal_iff_legal_eraseBlank [Preorder α] {R : Row (WithBlank α) (n + 1)} :
    R.Legal ↔ R.eraseBlank.Legal := by
  conv_lhs => rw [← insertBlank_eraseBlank R]
  exact legal_insertBlank

/-- The rows with the blank in a column of `C` whose other letters form a row of `E` are as many
as the pairs in `E × C`. -/
theorem ncard_eraseBlank_mem (E : Set (Row α n)) (C : Set (Fin (n + 1))) :
    {R : Row (WithBlank α) (n + 1) | R.eraseBlank ∈ E ∧ R blank ∈ C}.ncard =
      E.ncard * C.ncard := by
  have h : {R : Row (WithBlank α) (n + 1) | R.eraseBlank ∈ E ∧ R blank ∈ C} =
      (fun P : Row α n × Fin (n + 1) => P.1.insertBlank P.2) '' (E ×ˢ C) := by
    ext R
    constructor
    · rintro ⟨hE, hC⟩
      exact ⟨(R.eraseBlank, R blank), ⟨hE, hC⟩, insertBlank_eraseBlank R⟩
    · rintro ⟨⟨W, c⟩, ⟨hW, hc⟩, rfl⟩
      exact ⟨by simpa using hW, by simpa using hc⟩
  rw [h, Set.ncard_image_of_injective _ insertBlank_injective, Set.ncard_prod]

end InsertBlank

end Row

end StanleySwitch

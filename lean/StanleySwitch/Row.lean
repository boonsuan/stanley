/-
Copyright (c) 2026 Ho Boon Suan. Released under the MIT license as described in the file LICENSE.
-/
module

public import Mathlib.Data.Finset.BooleanAlgebra
public import Mathlib.Data.Finset.Card
public import Mathlib.Order.Interval.Finset.Fin
public import Mathlib.Order.UpperLower.Basic
public import Mathlib.Tactic.Tauto

/-!
# Rows of a finite poset

This file formalizes Section 2.1, "Rows and columns", of the paper
*An injection for Stanley's inequality*, together with the counting functions that the later
files are built on.

Throughout, `α` is the set of letters of the poset `Q` of the paper, and `n` is the number of
columns of a row. A row is a bijection `α ≃ Fin n`, so rows exist only when `n` is the number of
elements of `α`. For any other `n`, every statement about rows holds for the trivial reason that
there are none.

## Main definitions

* `StanleySwitch.Row α n`: a *row*, that is, a word in which every letter of `α` occurs exactly
  once. We record a row by the column of each letter: a row is a bijection `A : α ≃ Fin n`, and
  `A v` is the column of the letter `v`. This is the notation `A(v)` of the paper. The letter in
  column `c` is `A.symm c`.
* `StanleySwitch.Row.Legal`: a row is *legal* if it is a linear extension.
* `StanleySwitch.Row.Violates`: a relation `u < v` is *violated* in a row if `v` stands to the
  left of `u`.
* `StanleySwitch.Row.unmarkedBefore`, `StanleySwitch.Row.markedBefore`: for a set `M` of marked
  letters, the number of unmarked letters, and of marked letters, to the left of a letter.

## Conventions

* Columns are numbered from `0`, as usual in Lean; the paper numbers them from `1`. Most
  statements of Sections 2 and 3 only compare columns with each other, and they read the same in
  both conventions. Where a formula names a column, it changes by the shift: see formulas (3.1)
  and (3.2) in `StanleySwitch.SwitchLemma.Coordinates`, the sets `𝓔_k` in
  `StanleySwitch.Injection`, and the first and last columns in Proposition 4.5.
* A set of marks is a `Finset α`, and it is always called `M`, `S`, or `C`, as in the paper.
* We assume only `Preorder α`, because nothing uses more than the strict relation `<`. The paper
  defines a poset by its strict relation, so this is the same generality.
-/

@[expose] public section

open Finset

namespace StanleySwitch

variable {α : Type*} {n : ℕ}

/-- A *row* of `α` with `n` columns: a word in which every letter of `α` occurs exactly once.
It is given by the bijection that sends each letter to its column, so that `A v` is the column of
the letter `v` in the row `A`. -/
abbrev Row (α : Type*) (n : ℕ) : Type _ := α ≃ Fin n

namespace Row

/-! ### Legal rows and violated relations -/

section Legal

variable [Preorder α] {A : Row α n} {u v : α}

/-- A row is *legal* if it is a linear extension: `u` stands to the left of `v` whenever
`u < v`. -/
def Legal (A : Row α n) : Prop :=
  StrictMono A

/-- The relation `u < v` is *violated* in the row `A`: it is a relation of the poset, and `v`
stands to the left of `u`. -/
def Violates (A : Row α n) (u v : α) : Prop :=
  u < v ∧ A v < A u

theorem Legal.lt (hA : A.Legal) (h : u < v) : A u < A v :=
  hA h

theorem Violates.lt (h : A.Violates u v) : u < v :=
  h.1

theorem Legal.not_violates (hA : A.Legal) (u v : α) : ¬A.Violates u v :=
  fun h => (hA h.1).asymm h.2

/-- A row is legal exactly when no relation is violated in it. -/
theorem legal_iff_forall_not_violates : A.Legal ↔ ∀ u v, ¬A.Violates u v := by
  refine ⟨Legal.not_violates, fun h u v huv => ?_⟩
  exact lt_of_le_of_ne (not_lt.1 fun hvu => h u v ⟨huv, hvu⟩) (A.injective.ne huv.ne)

/-- Exchanging two adjacent letters that are incomparable keeps a row legal. Here `b` stands
directly to the left of `a`, and the new row has `a` in the column of `b` and `b` in the column
of `a`. -/
theorem Legal.trans_swap (hA : A.Legal) {a b : α} (hab : (A b : ℕ) + 1 = A a) (h₁ : ¬a < b)
    (h₂ : ¬b < a) : Legal (A.trans (Equiv.swap (A a) (A b))) := by
  classical
  intro u v huv
  have huv' := Fin.lt_def.1 (hA.lt huv)
  have hne (y z : α) (h : y ≠ z) : (A y : ℕ) ≠ A z := Fin.val_injective.ne (A.injective.ne h)
  simp only [Equiv.trans_apply, Equiv.swap_apply_def, A.injective.eq_iff]
  split_ifs <;> subst_vars
  all_goals first
    | exact absurd huv h₁
    | exact absurd huv h₂
    | exact absurd huv (lt_irrefl _)
    | (rw [Fin.lt_def]
       try have := hne u a (by assumption)
       try have := hne u b (by assumption)
       try have := hne v a (by assumption)
       try have := hne v b (by assumption)
       omega)

end Legal

/-! ### Counting the letters to the left of a letter

Fix a set `M` of marks. The trial exchange and the coordinates of Section 3 are both defined by
counting the unmarked letters to the left of a letter. -/

section Count

variable [Fintype α] [DecidableEq α] (A : Row α n) (M : Finset α) {f v w : α}

/-- The number of unmarked letters to the left of `v` in the row `A`. If `v` is itself unmarked,
this is the place of `v` in the unmarked subword of `A`, counted from `0`. -/
def unmarkedBefore (v : α) : ℕ :=
  #{w ∈ Mᶜ | A w < A v}

/-- The number of marked letters to the left of `v` in the row `A`. -/
def markedBefore (v : α) : ℕ :=
  #{e ∈ M | A e < A v}

omit [DecidableEq α] in
/-- The number of letters to the left of `v` is the column of `v`. -/
theorem card_filter_lt (v : α) : #{w | A w < A v} = (A v : ℕ) := by
  rw [← Fin.card_Iio (A v), ← card_map A.toEmbedding]
  congr 1
  ext c
  simp only [mem_map, mem_filter, mem_univ, true_and, Equiv.coe_toEmbedding, mem_Iio]
  exact ⟨fun ⟨w, hw, hc⟩ => hc ▸ hw, fun hc => ⟨A.symm c, by simpa using hc, by simp⟩⟩

omit [DecidableEq α] in
/-- The number of letters in the columns up to the column of `v` is the column of `v`, plus one. -/
theorem card_filter_le (v : α) : #{w | A w ≤ A v} = (A v : ℕ) + 1 := by
  classical
  have h : univ.filter (fun w => A w ≤ A v) = insert v (univ.filter fun w => A w < A v) := by
    ext w
    simp only [mem_filter, mem_univ, true_and, mem_insert, le_iff_lt_or_eq, A.injective.eq_iff]
    tauto
  rw [h, card_insert_of_notMem (by simp), A.card_filter_lt v]

omit [DecidableEq α] in
/-- The number of letters in the columns from the column of `v` on is `n` minus the column
of `v`. -/
theorem card_filter_ge (v : α) : #{w | A v ≤ A w} = n - (A v : ℕ) := by
  have h := card_filter_add_card_filter_not (s := univ) (fun w => A w < A v)
  simp only [not_lt, card_univ, Fintype.card_congr A, Fintype.card_fin] at h
  rw [← A.card_filter_lt v]
  omega

omit [DecidableEq α] in
/-- If `v` is to the left of `w`, then the number of letters strictly between them is the
difference of their columns, minus one. -/
theorem card_filter_between {v w : α} (h : A v < A w) :
    #{p | A v < A p ∧ A p < A w} + ((A v : ℕ) + 1) = A w := by
  classical
  have hs := card_sdiff_add_card_inter (univ.filter fun p => A p < A w)
    (univ.filter fun p => A p ≤ A v)
  have h1 : (univ.filter fun p => A p < A w) \ (univ.filter fun p => A p ≤ A v) =
      univ.filter fun p => A v < A p ∧ A p < A w := by
    ext p
    simp [and_comm]
  have h2 : (univ.filter fun p => A p < A w) ∩ (univ.filter fun p => A p ≤ A v) =
      univ.filter fun p => A p ≤ A v := by
    ext p
    simp only [mem_inter, mem_filter, mem_univ, true_and]
    exact ⟨fun h => h.2, fun h' => ⟨h'.trans_lt h, h'⟩⟩
  rw [h1, h2, A.card_filter_lt, A.card_filter_le] at hs
  exact hs

/-- The letters to the left of `v` are the unmarked ones and the marked ones. This is the
counting behind formula (3.1) of the paper. -/
theorem unmarkedBefore_add_markedBefore (v : α) :
    A.unmarkedBefore M v + A.markedBefore M v = A v := by
  rw [← A.card_filter_lt v, unmarkedBefore, markedBefore,
    ← card_union_of_disjoint (disjoint_filter_filter disjoint_compl_left), ← filter_union,
    union_comm, union_compl]

theorem unmarkedBefore_empty (v : α) : A.unmarkedBefore ∅ v = A v := by
  simpa [markedBefore] using A.unmarkedBefore_add_markedBefore ∅ v

theorem unmarkedBefore_mono (h : A v ≤ A w) : A.unmarkedBefore M v ≤ A.unmarkedBefore M w :=
  card_le_card fun _ hz => mem_filter.2 ⟨(mem_filter.1 hz).1, (mem_filter.1 hz).2.trans_le h⟩

/-- An unmarked letter is counted for every letter to its right. -/
theorem unmarkedBefore_lt_of_lt (hv : v ∉ M) (h : A v < A w) :
    A.unmarkedBefore M v < A.unmarkedBefore M w := by
  refine card_lt_card ⟨fun z hz => ?_, fun hsub => ?_⟩
  · exact mem_filter.2 ⟨(mem_filter.1 hz).1, (mem_filter.1 hz).2.trans h⟩
  · exact lt_irrefl _ (mem_filter.1 (hsub (mem_filter.2 ⟨mem_compl.2 hv, h⟩))).2

/-- An unmarked letter stands to the left of exactly those letters that have more unmarked
letters to their left. In particular, two unmarked letters stand in the order of their places
in the unmarked subword. -/
theorem unmarkedBefore_lt_iff (hv : v ∉ M) :
    A.unmarkedBefore M v < A.unmarkedBefore M w ↔ A v < A w := by
  refine ⟨fun h => ?_, A.unmarkedBefore_lt_of_lt M hv⟩
  by_contra hvw
  exact h.not_ge (A.unmarkedBefore_mono M (not_lt.1 hvw))

theorem unmarkedBefore_injOn (hv : v ∉ M) (hw : w ∉ M)
    (h : A.unmarkedBefore M v = A.unmarkedBefore M w) : v = w := by
  by_contra hne
  rcases lt_or_gt_of_ne (A.injective.ne hne) with hlt | hlt
  · exact (A.unmarkedBefore_lt_of_lt M hv hlt).ne h
  · exact (A.unmarkedBefore_lt_of_lt M hw hlt).ne' h

/-- The place of an unmarked letter in the unmarked subword is smaller than the length of the
unmarked subword. -/
theorem unmarkedBefore_lt_card_compl (hv : v ∉ M) : A.unmarkedBefore M v < #Mᶜ :=
  card_lt_card <| filter_ssubset.2 ⟨v, mem_compl.2 hv, lt_irrefl _⟩

/-- When one more letter `f` is marked, the count of unmarked letters to the left of `w` drops
by one if `f` is to the left of `w`, and it does not change otherwise. -/
theorem unmarkedBefore_insert (hf : f ∉ M) (w : α) :
    A.unmarkedBefore (insert f M) w + (if A f < A w then 1 else 0) = A.unmarkedBefore M w := by
  have h : {z ∈ (insert f M)ᶜ | A z < A w} = {z ∈ Mᶜ | A z < A w}.erase f := by
    ext z
    simp only [mem_filter, mem_compl, mem_insert, mem_erase, not_or]
    tauto
  rw [unmarkedBefore, unmarkedBefore, h]
  split_ifs with hfw
  · exact card_erase_add_one (mem_filter.2 ⟨mem_compl.2 hf, hfw⟩)
  · have hmem : f ∉ {z ∈ Mᶜ | A z < A w} := fun hmem => hfw (mem_filter.1 hmem).2
    rw [Finset.erase_eq_of_notMem hmem, add_zero]

end Count

/-! ### Moving a set of letters to the front

The proof of Theorem 5.1 builds words by moving a set of letters to the front, or to the back, of
a word. Moving a set to the back is moving its complement to the front, so one construction,
`Row.moveToFront`, serves for both. It is a special case of `Row.ofKey`, the row in which the
letters stand in the order of a key. -/

section MoveToFront

variable [Fintype α] {key : α → ℕ}

/-- Counting the letters with a smaller key preserves the order of the keys. -/
private theorem card_key_lt_lt_card_key_lt_iff (key : α → ℕ) {v w : α} :
    #{u | key u < key v} < #{u | key u < key w} ↔ key v < key w := by
  constructor
  · intro h
    by_contra hwv
    exact h.not_ge (card_le_card fun u hu => by
      simp only [mem_filter, mem_univ, true_and] at hu ⊢
      omega)
  · intro h
    refine card_lt_card ⟨fun u hu => ?_, fun hsub => ?_⟩
    · simp only [mem_filter, mem_univ, true_and] at hu ⊢
      omega
    · have := hsub (mem_filter.2 ⟨mem_univ v, h⟩)
      simp at this

/-- The row in which the letters stand in the order of their keys: The column of `v` is the
number of letters with a smaller key than `v`. -/
noncomputable def ofKey (hkey : Function.Injective key) (hn : Fintype.card α = n) : Row α n :=
  Equiv.ofBijective
    (fun v => ⟨#{u | key u < key v}, (card_lt_card
      (filter_ssubset.2 ⟨v, mem_univ v, lt_irrefl (key v)⟩)).trans_eq (card_univ.trans hn)⟩) <| by
    refine (Fintype.bijective_iff_injective_and_card _).2
      ⟨fun v w h => ?_, hn.trans (Fintype.card_fin n).symm⟩
    have h' := congrArg Fin.val h
    simp only at h'
    by_contra hvw
    rcases lt_or_gt_of_ne (hkey.ne hvw) with hlt | hlt
    · exact h'.not_lt ((card_key_lt_lt_card_key_lt_iff key).2 hlt)
    · exact h'.not_gt ((card_key_lt_lt_card_key_lt_iff key).2 hlt)

/-- In `ofKey`, one letter is to the left of another exactly when its key is smaller. -/
theorem ofKey_lt_ofKey_iff (hkey : Function.Injective key) (hn : Fintype.card α = n) {v w : α} :
    ofKey hkey hn v < ofKey hkey hn w ↔ key v < key w :=
  card_key_lt_lt_card_key_lt_iff key

/-- Rows exist only when `n` is the number of letters. -/
theorem card_eq (W : Row α n) : Fintype.card α = n :=
  (Fintype.card_congr W).trans (Fintype.card_fin n)

variable [DecidableEq α] (W : Row α n) (D : Finset α)

/-- The key that puts the letters of `D` first, and otherwise keeps the order of `W`. -/
def frontKey (v : α) : ℕ :=
  (if v ∈ D then 0 else n) + (W v : ℕ)

omit [Fintype α] in
/-- Different letters have different keys `frontKey W D`. -/
theorem injective_frontKey : Function.Injective (frontKey W D) := by
  intro v w h
  have hv := (W v).isLt
  have hw := (W w).isLt
  refine W.injective (Fin.ext ?_)
  simp only [frontKey] at h
  split_ifs at h <;> omega

/-- The row obtained from `W` by moving the letters of `D` to the front: The letters of `D` come
first, then the other letters, and within each of the two groups the letters stand in the order
in which they stand in `W`. -/
noncomputable def moveToFront : Row α n :=
  ofKey (injective_frontKey W D) W.card_eq

variable {W D}

/-- In `W.moveToFront D`, a letter `v` is to the left of a letter `w` if `v` is in `D` and `w` is
not, or if both or neither are in `D` and `v` is to the left of `w` in `W`. -/
theorem moveToFront_lt_moveToFront_iff {v w : α} :
    W.moveToFront D v < W.moveToFront D w ↔ v ∈ D ∧ w ∉ D ∨ (v ∈ D ↔ w ∈ D) ∧ W v < W w := by
  rw [moveToFront, ofKey_lt_ofKey_iff, Fin.lt_def, frontKey, frontKey]
  have hv := (W v).isLt
  have hw := (W w).isLt
  by_cases hvD : v ∈ D <;> by_cases hwD : w ∈ D <;> simp [hvD, hwD] <;> omega

/-- Moving a lower set to the front of a linear extension gives a linear extension. -/
theorem Legal.moveToFront [Preorder α] (hW : W.Legal) (hD : IsLowerSet (D : Set α)) :
    (W.moveToFront D).Legal := fun u v huv => by
  rw [moveToFront_lt_moveToFront_iff]
  by_cases hv : v ∈ D
  · exact Or.inr ⟨iff_of_true (hD huv.le hv) hv, hW.lt huv⟩
  · by_cases hu : u ∈ D
    · exact Or.inl ⟨hu, hv⟩
    · exact Or.inr ⟨iff_of_false hu hv, hW.lt huv⟩

omit [Fintype α] [DecidableEq α] in
/-- Two rows put a letter `x` in the same column if the same letters stand to its left. -/
theorem apply_eq_of_lt_iff [Finite α] {A B : Row α n} {x : α}
    (h : ∀ w, A w < A x ↔ B w < B x) : A x = B x := by
  classical
  have := Fintype.ofFinite α
  exact Fin.ext <| by rw [← A.card_filter_lt, ← B.card_filter_lt, filter_congr fun w _ => h w]

/-- A letter outside `D` keeps its column if all letters of `D` stand to its left in `W`. -/
theorem moveToFront_apply_of_notMem {x : α} (hx : x ∉ D) (h : ∀ w ∈ D, W w < W x) :
    W.moveToFront D x = W x :=
  apply_eq_of_lt_iff fun w => by
    rw [moveToFront_lt_moveToFront_iff]
    by_cases hw : w ∈ D
    · simp [hw, hx, h w hw]
    · simp [hw, hx]

/-- A letter of `D` keeps its column if all letters outside `D` stand to its right in `W`. -/
theorem moveToFront_apply_of_mem {x : α} (hx : x ∈ D) (h : ∀ w ∉ D, W x < W w) :
    W.moveToFront D x = W x :=
  apply_eq_of_lt_iff fun w => by
    rw [moveToFront_lt_moveToFront_iff]
    by_cases hw : w ∈ D
    · simp [hw, hx]
    · simp [hw, hx, (h w hw).not_gt]

/-- The letters of `D` fill the first `#D` columns of `W.moveToFront D`. -/
theorem val_moveToFront_lt_card_iff {v : α} : (W.moveToFront D v : ℕ) < #D ↔ v ∈ D := by
  rw [← (W.moveToFront D).card_filter_lt]
  constructor
  · intro h
    by_contra hv
    refine h.not_ge (card_le_card fun u hu => ?_)
    rw [mem_filter, moveToFront_lt_moveToFront_iff]
    exact ⟨mem_univ u, Or.inl ⟨hu, hv⟩⟩
  · intro hv
    refine (card_le_card fun u hu => ?_).trans_lt (card_erase_lt_of_mem hv)
    rw [mem_filter, moveToFront_lt_moveToFront_iff] at hu
    rcases hu.2 with ⟨-, hv'⟩ | ⟨hiff, hlt⟩
    · exact absurd hv hv'
    · exact mem_erase.2 ⟨fun h => lt_irrefl _ (h ▸ hlt), hiff.2 hv⟩

end MoveToFront

end Row

end StanleySwitch

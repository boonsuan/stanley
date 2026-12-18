/-
Copyright (c) 2026 Ho Boon Suan. Released under the MIT license as described in the file LICENSE.
-/
module

public import Mathlib.Order.Interval.Finset.Fin
public import StanleySwitch.Injection

/-!
# The rank inequality

This file formalizes Section 7, "The rank inequality", of the paper
*An injection for Stanley's inequality*: Theorem 7.1, an inequality of Virtanen that was
conjectured by Chan and Pak, and Theorem 7.2, the injection that proves it. With `a_0 = 0`, the
inequality says that for `1 ≤ i < j ≤ n`,

  `(j - 1) a_i a_{j-1} ≥ ((i - 1) a_{i-1} + (j - i) a_i) a_j`.

The proof applies the switch, with the single initial mark `x`, to pairs of rows `(R, H□)` in
which the blank of `R` may stand in any of the first `j` columns (in the numbering of the paper,
from `1`). Counting these pairs gives the
right side, and counting the possible outputs gives the left side.

## Positions are numbered from `0`

As in `StanleySwitch.Injection`, `linExtAt n x i` is the set `𝓔_{i+1}` of the paper. With
`i` and `j` counted from `0`, the inequality reads

  `j N(i) N(j - 1) ≥ (i N(i - 1) + (j - i) N(i)) N(j)`  for `i < j`,

where `N(i)` is the number of elements of `linExtAt n x i`. For `i = 0` the term `i N(i - 1)`
is `0`, in accordance with `a_0 = 0`. Columns of rows are counted from `0` as well: The paper's
"the blank is in one of the columns `1, …, j`" is here "the blank is in a column `c ≤ j`".

## Main definitions

* `StanleySwitch.rankDomainRows`, `StanleySwitch.rankTargetRows`: the rows of `WithBlank α` that
  occur in the domain and in the target.
* `StanleySwitch.rankDomain`, `StanleySwitch.rankTarget`: the domain and the target of the
  injection.
* `StanleySwitch.rankMap`: the injection, and `StanleySwitch.rankInv`, its inverse on the image.

The rows of `WithBlank α` with the blank in any column are built with
`StanleySwitch.Row.insertBlank`, in `StanleySwitch.Padding`.

## Main statements

* `StanleySwitch.ncard_rankDomainRows`, `StanleySwitch.ncard_rankTargetRows`: the two sides of
  the inequality count the domain and the target.
* `StanleySwitch.rankMap_mapsTo`, `StanleySwitch.rankMap_injOn`: the injection.
* `StanleySwitch.mem_image_rankMap_iff`: the test for the image.
* `StanleySwitch.rank_inequality`: Theorem 7.1.

That the test runs in polynomial time, and that the difference of the two sides is in `#P`, is
not formalized.
-/

@[expose] public section

open Finset

namespace StanleySwitch

variable {α : Type*} {n : ℕ}

/-! ### The domain and the target -/

variable [Preorder α]

/-- The first rows of the domain: the legal rows `R` of `WithBlank α` with `x` in column `i` and
the blank in one of the columns `0, …, j`. -/
def rankDomainRows (n : ℕ) (x : α) (i j : ℕ) : Set (Row (WithBlank α) (n + 1)) :=
  {R | R.Legal ∧ (R (Sum.inl x) : ℕ) = i ∧ (R blank : ℕ) ≤ j}

/-- **Theorem 7.2**, the domain: the pairs of legal rows `(R, H□)` in which `H ∈ 𝓔_{j+1}`, the
letter `x` is in column `i` of `R`, and the blank of `R` is in one of the columns `0, …, j`. The
second component is the word `H`. -/
def rankDomain (n : ℕ) (x : α) (i j : ℕ) : Set (Row (WithBlank α) (n + 1) × Row α n) :=
  rankDomainRows n x i j ×ˢ linExtAt n x j

/-- The second rows of the target: the legal rows `T` of `WithBlank α` with `x` in column `j`
and the blank in one of the columns `0, …, j - 1`. -/
def rankTargetRows (n : ℕ) (x : α) (j : ℕ) : Set (Row (WithBlank α) (n + 1)) :=
  {T | T.Legal ∧ (T (Sum.inl x) : ℕ) = j ∧ (T blank : ℕ) < j}

/-- **Theorem 7.2**, the target: the pairs of legal rows `(U□, T)` in which `U ∈ 𝓔_{i+1}`, the
letter `x` is in column `j` of `T`, and the blank of `T` is in one of the columns
`0, …, j - 1`. The first component is the word `U`. -/
def rankTarget (n : ℕ) (x : α) (i j : ℕ) : Set (Row α n × Row (WithBlank α) (n + 1)) :=
  linExtAt n x i ×ˢ rankTargetRows n x j

variable {x : α} {i j : ℕ}

/-- The value of `c.succAbove k`: it is `k` if `k` is to the left of `c`, and `k + 1` otherwise. -/
private theorem val_succAbove_eq_ite (c : Fin (n + 1)) (k : Fin n) :
    (c.succAbove k : ℕ) = if (k : ℕ) < c then (k : ℕ) else (k : ℕ) + 1 := by
  split_ifs with h
  · rw [Fin.succAbove_of_castSucc_lt _ _ (Fin.lt_def.2 h), Fin.val_castSucc]
  · rw [Fin.succAbove_of_le_castSucc _ _ (Fin.le_def.2 (by simpa using h)), Fin.val_succ]

omit [Preorder α] in
/-- Erasing the blank from a row with `x` in column `k` puts `x` in position `k - 1` if the
blank was to the left of `x`, and in position `k` if it was to the right. -/
private theorem val_inl_eq_iff (R : Row (WithBlank α) (n + 1)) (k : ℕ) :
    (R (Sum.inl x) : ℕ) = k ↔
      ((R.eraseBlank x : ℕ) + 1 = k ∧ (R blank : ℕ) < k) ∨
        ((R.eraseBlank x : ℕ) = k ∧ k < (R blank : ℕ)) := by
  have hne := Fin.val_injective.ne (Fin.succAbove_ne (R blank) (R.eraseBlank x))
  rw [← R.succAbove_eraseBlank x, val_succAbove_eq_ite]
  rw [val_succAbove_eq_ite] at hne
  split_ifs at hne ⊢ <;> omega

/-- **Theorem 7.2**, counting the domain: Erasing the blank leaves a word of `𝓔_i` if the blank
is in one of the `i` columns to the left of `x`, and a word of `𝓔_{i+1}` if it is in one of
the `j - i` columns `i + 1, …, j`. -/
theorem ncard_rankDomainRows (hij : i < j) (hjn : j < n) :
    (rankDomainRows n x i j).ncard =
      i * (linExtAt n x (i - 1)).ncard + (j - i) * (linExtAt n x i).ncard := by
  set a : Fin (n + 1) := ⟨i, by omega⟩
  set b : Fin (n + 1) := ⟨j, by omega⟩
  have h : rankDomainRows n x i j =
      {R | R.eraseBlank ∈ linExtAt n x (i - 1) ∧ R blank ∈ Set.Iio a} ∪
        {R | R.eraseBlank ∈ linExtAt n x i ∧ R blank ∈ Set.Ioc a b} := by
    ext R
    simp only [rankDomainRows, linExtAt, Set.mem_ofPred_eq, Set.mem_union, Set.mem_Iio,
      Set.mem_Ioc, Fin.lt_def, Fin.le_def, a, b, ← Row.legal_iff_legal_eraseBlank,
      val_inl_eq_iff]
    constructor
    · rintro ⟨hR, (⟨h1, h2⟩ | ⟨h1, h2⟩), h3⟩
      · exact Or.inl ⟨⟨hR, by omega⟩, h2⟩
      · exact Or.inr ⟨⟨hR, h1⟩, h2, h3⟩
    · rintro (⟨⟨hR, h1⟩, h2⟩ | ⟨⟨hR, h1⟩, h2, h3⟩)
      · exact ⟨hR, Or.inl ⟨by omega, h2⟩, by omega⟩
      · exact ⟨hR, Or.inr ⟨h1, h2⟩, h3⟩
  have hdisj : Disjoint
      {R : Row (WithBlank α) (n + 1) | R.eraseBlank ∈ linExtAt n x (i - 1) ∧ R blank ∈ Set.Iio a}
      {R | R.eraseBlank ∈ linExtAt n x i ∧ R blank ∈ Set.Ioc a b} :=
    Set.disjoint_left.2 fun R h1 h2 => (Set.mem_Iio.1 h1.2).not_gt (Set.mem_Ioc.1 h2.2).1
  rw [h, Set.ncard_union_eq hdisj, Row.ncard_eraseBlank_mem, Row.ncard_eraseBlank_mem,
    ← coe_Iio, ← coe_Ioc, Set.ncard_coe_finset, Set.ncard_coe_finset, Fin.card_Iio,
    Fin.card_Ioc, mul_comm, mul_comm (linExtAt n x i).ncard]

/-- **Theorem 7.2**, counting the target: Erasing the blank, which is to the left of `x`, leaves
a word of `𝓔_j`, and the blank can be in any of the `j` columns to the left of `x`. -/
theorem ncard_rankTargetRows (hjn : j < n) :
    (rankTargetRows n x j).ncard = j * (linExtAt n x (j - 1)).ncard := by
  set b : Fin (n + 1) := ⟨j, by omega⟩
  have h : rankTargetRows n x j =
      {R | R.eraseBlank ∈ linExtAt n x (j - 1) ∧ R blank ∈ Set.Iio b} := by
    ext R
    simp only [rankTargetRows, linExtAt, Set.mem_ofPred_eq, Set.mem_Iio, Fin.lt_def, b,
      ← Row.legal_iff_legal_eraseBlank, val_inl_eq_iff]
    constructor
    · rintro ⟨hR, (⟨h1, h2⟩ | ⟨h1, h2⟩), h3⟩
      · exact ⟨⟨hR, by omega⟩, h2⟩
      · omega
    · rintro ⟨⟨hR, h1⟩, h2⟩
      exact ⟨hR, Or.inl ⟨by omega, h2⟩, h2⟩
  rw [h, Row.ncard_eraseBlank_mem, ← coe_Iio, Set.ncard_coe_finset, Fin.card_Iio, mul_comm]

/-! ### The injection -/

variable [Fintype α] [DecidableEq α]

/-- **Theorem 7.2**, the map: Apply the switch, with the single initial mark `x`, to the pair of
rows `(R, H□)`. The output has the form `(U□, T)`, and the map sends `(R, H)` to `(U, T)`. -/
noncomputable def rankMap (x : α) (P : Row (WithBlank α) (n + 1) × Row α n) :
    Row α n × Row (WithBlank α) (n + 1) :=
  ((switch {Sum.inl x} (P.1, P.2.blankRight)).1.eraseBlank,
    (switch {Sum.inl x} (P.1, P.2.blankRight)).2)

/-- The inverse of `rankMap` on its image: Apply the switch to `(U□, T)`, and erase the blank
from the second row of the output. -/
noncomputable def rankInv (x : α) (Q : Row α n × Row (WithBlank α) (n + 1)) :
    Row (WithBlank α) (n + 1) × Row α n :=
  ((switch {Sum.inl x} (Q.1.blankRight, Q.2)).1,
    (switch {Sum.inl x} (Q.1.blankRight, Q.2)).2.eraseBlank)

omit [Fintype α] [DecidableEq α] in
/-- On the domain, the hypothesis (2.2) of the Switch Lemma holds: The letter `x` is in column
`i` of `R` and in column `j` of `H□`. -/
theorem hyp_of_mem_rankDomain {P : Row (WithBlank α) (n + 1) × Row α n}
    (hP : P ∈ rankDomain n x i j) (hij : i < j) :
    ∀ s ∈ ({Sum.inl x} : Finset (WithBlank α)), P.1 s ≤ P.2.blankRight s :=
  hyp_singleton (by
    rw [Row.blankRight_inl, Fin.le_def, Fin.val_castSucc, hP.1.2.1, hP.2.2]
    exact hij.le)

omit [Fintype α] [DecidableEq α] in
/-- On the target, the hypothesis (2.2) of the Switch Lemma holds: The letter `x` is in column
`i` of `U□` and in column `j` of `T`. -/
theorem hyp_of_mem_rankTarget {Q : Row α n × Row (WithBlank α) (n + 1)}
    (hQ : Q ∈ rankTarget n x i j) (hij : i < j) :
    ∀ s ∈ ({Sum.inl x} : Finset (WithBlank α)), Q.1.blankRight s ≤ Q.2 s :=
  hyp_singleton (by
    rw [Row.blankRight_inl, Fin.le_def, Fin.val_castSucc, hQ.1.2, hQ.2.2.1]
    exact hij.le)

/-- On the domain, the top row of the output is `U□` for the first component `U` of the image:
The blank is unmarked, and by Theorem 2.5(d) its column in the top row of the output is at
least its column `n` in `H□`. -/
theorem switch_fst_eq_blankRight_of_mem_rankDomain {P : Row (WithBlank α) (n + 1) × Row α n}
    (hP : P ∈ rankDomain n x i j) (hij : i < j) :
    (switch {Sum.inl x} (P.1, P.2.blankRight)).1 = (rankMap x P).1.blankRight := by
  have hS := hyp_of_mem_rankDomain hP hij
  obtain ⟨⟨hR, -, -⟩, hH, -⟩ := hP
  have hB := Row.legal_blankRight.2 hH
  exact (Row.blankRight_eraseBlank <| switch_fst_blank hR hB hS blank_notMem_singleton
    P.2.blankRight_blank).symm

/-- On the domain, the output of the switch is `(U□, T)`, where `(U, T)` is the image under
`rankMap`. This is the analogue of equation (4.1). -/
theorem switch_eq_rankMap {P : Row (WithBlank α) (n + 1) × Row α n}
    (hP : P ∈ rankDomain n x i j) (hij : i < j) :
    switch {Sum.inl x} (P.1, P.2.blankRight) = ((rankMap x P).1.blankRight, (rankMap x P).2) :=
  Prod.ext (switch_fst_eq_blankRight_of_mem_rankDomain hP hij) rfl

/-- **Theorem 7.2**, the map: `rankMap` sends the domain into the target. -/
theorem rankMap_mapsTo (hij : i < j) :
    Set.MapsTo (rankMap (n := n) x) (rankDomain n x i j) (rankTarget n x i j) := by
  intro P hP
  have hfst := switch_fst_eq_blankRight_of_mem_rankDomain hP hij
  have hS := hyp_of_mem_rankDomain hP hij
  obtain ⟨⟨hR, hRx, hRb⟩, hH, hHx⟩ := hP
  have hB := Row.legal_blankRight.2 hH
  have hb := blank_notMem_finalMarks hR hB (blank_notMem_singleton (x := x))
  set A' := (switch {Sum.inl x} (P.1, P.2.blankRight)).1
  set B' := (switch {Sum.inl x} (P.1, P.2.blankRight)).2
  -- The letter `x` keeps its columns.
  have hA'x : A' (Sum.inl x) = P.1 (Sum.inl x) := switch_fst_apply_of_mem _ _ _
    (inl_mem_finalMarks _ _)
  have hB'x : B' (Sum.inl x) = P.2.blankRight (Sum.inl x) := switch_snd_apply_of_mem _ _ _
    (inl_mem_finalMarks _ _)
  -- By Theorem 2.5(d), the blank of `B'` is at most in the column of the blank of `R`.
  have hB'b : B' blank ≤ P.1 blank := switch_snd_le_of_notMem hR hB hS hb
  refine ⟨⟨(legal_switch_fst hR hB _).eraseBlank, ?_⟩, legal_switch_snd hR hB _, ?_, ?_⟩
  · have := congrArg (fun R => (R (Sum.inl x) : ℕ)) hfst
    simp only [Row.blankRight_inl, Fin.val_castSucc] at this
    change ((rankMap x P).1 x : ℕ) = i
    rw [← this, hA'x, hRx]
  · change (B' (Sum.inl x) : ℕ) = j
    rw [hB'x, Row.blankRight_inl, Fin.val_castSucc, hHx]
  · change (B' blank : ℕ) < j
    rw [Fin.le_def] at hB'b
    refine lt_of_le_of_ne (by omega) fun h => ?_
    have : B' blank = B' (Sum.inl x) := Fin.ext (by
      rw [h, hB'x, Row.blankRight_inl, Fin.val_castSucc, hHx])
    exact Sum.inr_ne_inl (B'.injective this)

/-- On the domain, `rankInv` undoes `rankMap`: This is the reversal of the Switch Lemma,
Theorem 2.5(c). -/
theorem rankInv_rankMap {P : Row (WithBlank α) (n + 1) × Row α n}
    (hP : P ∈ rankDomain n x i j) (hij : i < j) : rankInv x (rankMap x P) = P := by
  have h := switch_switch hP.1.1 (Row.legal_blankRight.2 hP.2.1) (hyp_of_mem_rankDomain hP hij)
  rw [switch_eq_rankMap hP hij] at h
  rw [rankInv, h, Row.eraseBlank_blankRight]

/-- **Theorem 7.2**, injectivity: By Theorem 2.5(c), the switch sends the output back. -/
theorem rankMap_injOn (hij : i < j) :
    Set.InjOn (rankMap (n := n) x) (rankDomain n x i j) :=
  Set.LeftInvOn.injOn (f₁' := rankInv x) fun _ hP => rankInv_rankMap hP hij

/-- **Theorem 7.2**, the test for the image. A pair `(U, T)` of the target lies in the image if
and only if the switch on `(U□, T)` sends it to a pair of the domain: The blank of the bottom
row of the output is in the last column, and the blank of the top row is in one of the columns
`0, …, j`. -/
theorem mem_image_rankMap_iff (hij : i < j) {Q : Row α n × Row (WithBlank α) (n + 1)}
    (hQ : Q ∈ rankTarget n x i j) :
    Q ∈ rankMap x '' rankDomain n x i j ↔
      (switch {Sum.inl x} (Q.1.blankRight, Q.2)).2 blank = Fin.last n ∧
        ((switch {Sum.inl x} (Q.1.blankRight, Q.2)).1 blank : ℕ) ≤ j := by
  have hS := hyp_of_mem_rankTarget hQ hij
  obtain ⟨⟨hU, hUx⟩, hT, hTx, -⟩ := hQ
  have hA := Row.legal_blankRight.2 hU
  constructor
  · -- The switch sends the image of `P` back to `P`, by Theorem 2.5(c).
    rintro ⟨P, hP, rfl⟩
    have h := switch_switch hP.1.1 (Row.legal_blankRight.2 hP.2.1) (hyp_of_mem_rankDomain hP hij)
    rw [switch_eq_rankMap hP hij] at h
    change (switch {Sum.inl x} ((rankMap x P).1.blankRight, (rankMap x P).2)).2 blank = _ ∧ _
    rw [h]
    exact ⟨P.2.blankRight_blank, hP.1.2.2⟩
  · -- The output of the switch on `(U□, T)` is a pair of the domain, and its image is `(U, T)`.
    rintro ⟨hl, hb⟩
    set A' := (switch {Sum.inl x} (Q.1.blankRight, Q.2)).1
    set B' := (switch {Sum.inl x} (Q.1.blankRight, Q.2)).2
    have hB'eq : B'.eraseBlank.blankRight = B' := Row.blankRight_eraseBlank hl
    have hA'x : A' (Sum.inl x) = Q.1.blankRight (Sum.inl x) := switch_fst_apply_of_mem _ _ _
      (inl_mem_finalMarks _ _)
    have hB'x : B' (Sum.inl x) = Q.2 (Sum.inl x) := switch_snd_apply_of_mem _ _ _
      (inl_mem_finalMarks _ _)
    have hP : (A', B'.eraseBlank) ∈ rankDomain n x i j := by
      refine ⟨⟨legal_switch_fst hA hT _, ?_, hb⟩,
        (legal_switch_snd hA hT _).eraseBlank, ?_⟩
      · rw [hA'x, Row.blankRight_inl, Fin.val_castSucc, hUx]
      · have := congrArg (fun R => (R (Sum.inl x) : ℕ)) hB'eq
        simp only [Row.blankRight_inl, Fin.val_castSucc] at this
        rw [this, hB'x, hTx]
    refine ⟨(A', B'.eraseBlank), hP, ?_⟩
    have h := switch_switch hA hT hS
    have hsw : switch {Sum.inl x} (A', B'.eraseBlank.blankRight) = (Q.1.blankRight, Q.2) := by
      rw [hB'eq]
      exact h
    rw [rankMap, hsw, Row.eraseBlank_blankRight]

/-! ### Theorem 7.1 -/

omit [Fintype α] [DecidableEq α] in
/-- **Theorem 7.1** (Rank inequality; Virtanen). Put `a_0 = 0`. For `1 ≤ i < j ≤ n`,
`(j - 1) a_i a_{j-1} ≥ ((i - 1) a_{i-1} + (j - i) a_i) a_j`. The statement is in the numbering
from `0` of the module docstring: `j N(i) N(j - 1) ≥ (i N(i - 1) + (j - i) N(i)) N(j)`. -/
theorem rank_inequality [Finite α] (x : α) {i j : ℕ} (hij : i < j) :
    (i * (linExtAt n x (i - 1)).ncard + (j - i) * (linExtAt n x i).ncard) *
        (linExtAt n x j).ncard ≤
      j * (linExtAt n x i).ncard * (linExtAt n x (j - 1)).ncard := by
  classical
  have := Fintype.ofFinite α
  by_cases hjn : j < n
  · have h := Set.ncard_le_ncard_of_injOn (rankMap (n := n) x) (rankMap_mapsTo hij)
      (rankMap_injOn hij)
    rw [rankDomain, rankTarget, Set.ncard_prod, Set.ncard_prod, ncard_rankDomainRows hij hjn,
      ncard_rankTargetRows hjn] at h
    exact h.trans_eq (by rw [Nat.mul_left_comm, Nat.mul_assoc])
  · -- If `j` is not a position, then `𝓔_{j+1}` is empty.
    simp [linExtAt_eq_empty_of_le (x := x) (not_lt.1 hjn)]

end StanleySwitch

/-
Copyright (c) 2026 Ho Boon Suan. Released under the MIT license as described in the file LICENSE.
-/
module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Order.Atoms
public import StanleySwitch.Stanley

/-!
# Which pairs are missed

This file formalizes Section 6, "Which pairs are missed", of the paper
*An injection for Stanley's inequality*: Lemma 6.2 (violations and rectangles), Theorem 6.3 (the
marks, without the switch), Theorem 1.5 (which pairs are missed), Remark 6.4 (covers suffice),
the reformulation (6.3) of the rectangle condition, Theorem 6.5 (certificate graph), and
Theorem 6.9 (lower bound for the defect). Remarks 6.6, 6.10, and 6.11 and Examples 6.7 and 6.8
are not formalized.

Throughout, `U` and `V` are two words, and every letter `z` is plotted at the point
`(U z, V z)`. For a relation `u < v`, the sets `L_{uv}` and `R_{uv}` of the paper are the
letters strictly to the upper left and strictly to the lower right of the point `(U v, V u)`:

* `StanleySwitch.lSet U V u v`: the letters to the left of `v` in `U` and to the right of `u` in
  `V`;
* `StanleySwitch.rSet U V u v`: the letters to the right of `v` in `U` and to the left of `u` in
  `V`.

A set `F` of letters *splits* `u < v` if it contains exactly one of `u` and `v`, and `F` is
*admissible* if it does not contain `x` and every relation `u < v` that it splits satisfies
`|R_{uv}| < |F ∩ L_{uv}|` (Definition 6.1). The *rectangle condition* (6.1) is the opposite
inequality `|F ∩ L_{uv}| ≤ |R_{uv}|`.

## The reachable sets of marks

Lemma 6.2 of the paper is stated for a reachable set of marks. As in the rest of the library
(see `StanleySwitch.SwitchLemma`), it is formalized here for every set of marks that satisfies
the invariant (3.3) and does not contain the blank. Reachable sets have these two properties, by
Proposition 3.5(i) and because the blank is in no relation.

## Columns are counted from `0`

Columns and positions are counted from `0`. This changes none of the sets `L_{uv}` and `R_{uv}`,
and none of the differences of columns: the number `θ_{uv} = max{0, U(v) - V(u) - 1}` of
Section 6.2 is `StanleySwitch.theta U V u v = U v - V u - 1`, in truncated subtraction of
natural numbers.

As in `StanleySwitch.Injection`, `linExtAt n x k` is the set `𝓔_{k+1}` of the paper, and **in
the comments below, `k` is always the `k` of the Lean statement**. So Theorems 1.5, 6.5, and 6.9
are about pairs `(U, V)` of words of `linExtAt (m + 1) x (k + 1)`, which is `𝓔_{k+2}`; here
`m + 1` is the number of letters, written so that the first and the last column exist.

## Main definitions

* `StanleySwitch.lSet`, `StanleySwitch.rSet`: the sets `L_{uv}` and `R_{uv}`.
* `StanleySwitch.Splits`, `StanleySwitch.Admissible`: Definition 6.1.
* `StanleySwitch.unmarkedLetters`: the letters of `α` that are not marked.
* `StanleySwitch.theta`: the number `θ_{uv}` of Section 6.2.
* `StanleySwitch.IsPreGraph`, `StanleySwitch.IsCertificateGraph`: the certificate graphs of
  Theorem 6.5, and the graphs with all their properties except that they need not contain an
  end letter.
* `StanleySwitch.lowerWords`, `StanleySwitch.blockWords`: the words counted by `α_w` and `β_w`
  in Theorem 6.9.

## Main statements

* `StanleySwitch.trialViolates_iff_rect`: Lemma 6.2 (violations and rectangles).
* `StanleySwitch.isGreatest_unmarkedLetters_finalMarks`: Theorem 6.3, the unmarked letters
  form the largest admissible set. Its two halves are
  `StanleySwitch.admissible_unmarkedLetters_finalMarks` and
  `StanleySwitch.Admissible.subset_unmarkedLetters_finalMarks`.
* `StanleySwitch.notMem_image_phi_iff_rect`: Theorem 1.5 (which pairs are missed).
* `StanleySwitch.exists_covBy_rect`: Remark 6.4 (covers suffice).
* `StanleySwitch.card_inter_lSet_le_iff`: the reformulation (6.3) of the rectangle condition.
* `StanleySwitch.notMem_image_phi_iff_exists_isCertificateGraph`: Theorem 6.5 (certificate
  graph). Its "if" direction is `StanleySwitch.IsCertificateGraph.exists_covBy_rect`.
* `StanleySwitch.sum_le_defect`: Theorem 6.9 (lower bound for the defect).
-/

@[expose] public section

open Finset

namespace StanleySwitch

variable {α : Type*} {n : ℕ} [Fintype α] [DecidableEq α]

/-! ### Rectangles and admissible sets -/

section Defs

variable [Preorder α] (U V : Row α n)

/-- The set `L_{uv}` of Section 6: the letters that are to the left of `v` in `U` and to the
right of `u` in `V`. Plotted at `(U z, V z)`, they are strictly to the upper left of the point
`(U v, V u)`. -/
def lSet (u v : α) : Finset α :=
  {z | U z < U v ∧ V u < V z}

/-- The set `R_{uv}` of Section 6: the letters that are to the right of `v` in `U` and to the
left of `u` in `V`. Plotted at `(U z, V z)`, they are strictly to the lower right of the point
`(U v, V u)`. -/
def rSet (u v : α) : Finset α :=
  {z | U v < U z ∧ V z < V u}

/-- **Definition 6.1**. The set `F` *splits* the relation `u < v` if it contains exactly one of
the letters `u` and `v`. -/
def Splits (F : Finset α) (u v : α) : Prop :=
  u ∈ F ↔ v ∉ F

/-- **Definition 6.1** (Admissible sets). A set `F` of letters that does not contain `x` is
*admissible* if every relation `u < v` that it splits satisfies `|F ∩ L_{uv}| > |R_{uv}|`. -/
def Admissible (x : α) (F : Finset α) : Prop :=
  x ∉ F ∧ ∀ u v, u < v → Splits F u v → #(rSet U V u v) < #(F ∩ lSet U V u v)

/-- The number `θ_{uv} = max{0, U(v) - V(u) - 1}` of Section 6.2. The subtraction of natural
numbers is truncated at `0`, which is the maximum with `0`. -/
def theta (u v : α) : ℕ :=
  (U v : ℕ) - V u - 1

end Defs

/-- The letters of `α` that are not in the set `M` of marks of the padded rows. This is the set
`F` of Lemma 6.2. -/
def unmarkedLetters (M : Finset (WithBlank α)) : Finset α :=
  {z | Sum.inl z ∉ M}

@[simp]
theorem mem_unmarkedLetters {M : Finset (WithBlank α)} {z : α} :
    z ∈ unmarkedLetters M ↔ Sum.inl z ∉ M := by
  simp [unmarkedLetters]

section Rect

variable [Preorder α] {U V : Row α n} {u v : α}

/-- The cancellation in the proof of Lemma 6.2, in a form without subtraction: For every set `F`
and every relation `u < v`, `|X| + |F ∩ R_{uv}| = |Y| + |F ∩ L_{uv}|`, where `X` is the set of
letters of `F` that are to the left of `v` in `U`, and `Y` is the set of letters of `F` that are
not to the right of `u` in `V`. Combined with the coordinates, it gives the formula (6.2); see
`StanleySwitch.trialViolates_iff_inter`. -/
theorem card_filter_add_card_inter_rSet (hU : U.Legal) (hV : V.Legal) (huv : u < v)
    (F : Finset α) :
    #{w ∈ F | U w < U v} + #(F ∩ rSet U V u v) = #{w ∈ F | V w ≤ V u} + #(F ∩ lSet U V u v) := by
  set X := {w ∈ F | U w < U v}
  set Y := {w ∈ F | V w ≤ V u}
  -- The letters of `X` that are not in `Y` are the letters of `F ∩ L_{uv}`.
  have hXY : X \ Y = F ∩ lSet U V u v := by
    ext w
    simp only [X, Y, lSet, mem_sdiff, mem_filter, mem_inter, mem_univ, true_and, not_and, not_le]
    tauto
  -- The letters of `Y` that are not in `X` are the letters of `F ∩ R_{uv}`: Such a letter is
  -- neither `u`, which is to the left of `v` in `U`, nor `v`, which is to the right of `u` in
  -- `V`, so both inequalities are strict.
  have hYX : Y \ X = F ∩ rSet U V u v := by
    ext w
    simp only [X, Y, rSet, mem_sdiff, mem_filter, mem_inter, mem_univ, true_and, not_and,
      not_lt]
    constructor
    · rintro ⟨⟨hw, h1⟩, h2⟩
      replace h2 := h2 hw
      refine ⟨hw, lt_of_le_of_ne h2 fun h => ?_, lt_of_le_of_ne h1 fun h => ?_⟩
      · obtain rfl := U.injective h.symm
        exact (hV.lt huv).not_ge h1
      · obtain rfl := V.injective h
        exact (hU.lt huv).not_ge h2
    · rintro ⟨hw, h1, h2⟩
      exact ⟨⟨hw, h2.le⟩, fun _ => h1.le⟩
  have h1 := card_sdiff_add_card_inter X Y
  have h2 := card_sdiff_add_card_inter Y X
  rw [hXY] at h1
  rw [hYX, inter_comm Y X] at h2
  omega

omit [DecidableEq α] in
/-- **The identity before (6.3)**: `|L_{uv}| - |R_{uv}| = U(v) - 1 - V(u)`. With columns counted
from `0`, it reads `|L_{uv}| + V u + 1 = |R_{uv}| + U v`. -/
theorem card_lSet_add (hU : U.Legal) (hV : V.Legal) (huv : u < v) :
    #(lSet U V u v) + V u + 1 = #(rSet U V u v) + U v := by
  classical
  have h := card_filter_add_card_inter_rSet hU hV huv univ
  rw [U.card_filter_lt, V.card_filter_le, univ_inter, univ_inter] at h
  omega

/-- **The reformulation (6.3)** of the rectangle condition (6.1): `|F ∩ L_{uv}| ≤ |R_{uv}|` holds
if and only if at least `θ_{uv}` letters of `L_{uv}` are not in `F`. -/
theorem card_inter_lSet_le_iff (hU : U.Legal) (hV : V.Legal) (huv : u < v) (F : Finset α) :
    #(F ∩ lSet U V u v) ≤ #(rSet U V u v) ↔ theta U V u v ≤ #(lSet U V u v \ F) := by
  have h := card_lSet_add hU hV huv
  have h' := card_sdiff_add_card_inter (lSet U V u v) F
  rw [inter_comm] at h'
  rw [theta]
  omega

end Rect

/-! ### Lemma 6.2: violations and rectangles -/

section Lemma62

variable [Preorder α] {U V : Row α n} {M : Finset (WithBlank α)} {u v : α}

omit [Preorder α] in
/-- Counting the letters of `WithBlank α` with a property: those of `α`, and the blank. -/
private theorem card_compl_filter (p : WithBlank α → Prop) [DecidablePred p] :
    #{w ∈ Mᶜ | p w} =
      #{z ∈ unmarkedLetters M | p (Sum.inl z)} + if blank ∉ M ∧ p blank then 1 else 0 := by
  have h1 : Mᶜ.filter p = univ.filter fun w => w ∉ M ∧ p w := by
    ext w
    simp
  have h2 : (unmarkedLetters M).filter (fun z => p (Sum.inl z)) =
      univ.filter fun z => Sum.inl z ∉ M ∧ p (Sum.inl z) := by
    ext z
    simp
  rw [h1, h2, card_filter, card_filter, Fintype.sum_sum_type]
  simp

omit [Preorder α] in
/-- The coordinate of a letter `z` of `α` in the top row `U□`, as in the proof of Lemma 6.2. The
coordinates of the library are doubled (Definition 3.1), and the term `if … then 0 else 1` is
`2ε(z)` of the paper. The blank is in the last column, so it is to the right of every letter and
does not count. -/
theorem coord_blankRight (z : α) :
    U.blankRight.coord M (Sum.inl z) =
      2 * #{w ∈ unmarkedLetters M | U w < U z} + if Sum.inl z ∈ M then 0 else 1 := by
  have h : ¬Fin.last n < (U z).castSucc := not_lt.2 (Fin.castSucc_lt_last _).le
  rw [Row.coord, Row.unmarkedBefore, card_compl_filter]
  simp [h]

omit [Preorder α] in
/-- The coordinate of a letter `z` of `α` in the bottom row `□V`, as in the proof of Lemma 6.2.
The coordinates of the library are doubled (Definition 3.1), and the term `if … then 0 else 1`
is `2ε(z)` of the paper. The blank is unmarked and in the first column, so it is an unmarked
letter to the left of `z`, and it contributes `2` to the doubled coordinate. -/
theorem coord_blankLeft (hb : blank ∉ M) (z : α) :
    V.blankLeft.coord M (Sum.inl z) =
      2 + 2 * #{w ∈ unmarkedLetters M | V w < V z} + if Sum.inl z ∈ M then 0 else 1 := by
  rw [Row.coord, Row.unmarkedBefore, card_compl_filter]
  simp only [Row.blankLeft_inl, Row.blankLeft_blank, Fin.succ_lt_succ_iff, hb,
    not_false_eq_true, Fin.succ_pos, and_self, ite_true]
  omega

/-- In the proof of Lemma 6.2: The relation is violated if and only if
`|F ∩ L_{uv}| ≤ |F ∩ R_{uv}|`. This combines the crossing criterion (Lemma 3.3) with the
identity (6.2). -/
theorem trialViolates_iff_inter (hU : U.Legal) (hV : V.Legal) (hb : blank ∉ M)
    (hM : Invariant U.blankRight V.blankLeft M) (huv : u < v)
    (h : Sum.inl u ∈ M ↔ Sum.inl v ∉ M) :
    TrialViolates U.blankRight V.blankLeft M (Sum.inl u) (Sum.inl v) ↔
      #(unmarkedLetters M ∩ lSet U V u v) ≤ #(unmarkedLetters M ∩ rSet U V u v) := by
  rw [trialViolates_iff (Row.legal_blankRight.2 hU) (Row.legal_blankLeft.2 hV) hM
    (Sum.inl_lt_inl_iff.2 huv) h, coord_blankRight, coord_blankLeft hb]
  have hid := card_filter_add_card_inter_rSet hU hV huv (unmarkedLetters M)
  -- The set `Y` of the paper counts `u` exactly when `u` is unmarked.
  have hY : #{w ∈ unmarkedLetters M | V w ≤ V u} =
      #{w ∈ unmarkedLetters M | V w < V u} + if u ∈ unmarkedLetters M then 1 else 0 := by
    have : (unmarkedLetters M).filter (fun w => V w ≤ V u) =
        (unmarkedLetters M).filter (fun w => V w < V u) ∪
          (unmarkedLetters M).filter (fun w => w = u) := by
      ext w
      simp only [mem_union, mem_filter, le_iff_lt_or_eq, V.injective.eq_iff]
      tauto
    rw [this, card_union_of_disjoint (disjoint_filter.2 fun w _ h h' => by simp [h'] at h),
      filter_eq']
    split_ifs <;> simp
  by_cases hu : Sum.inl u ∈ M
  · have hv := h.1 hu
    have hu' : u ∉ unmarkedLetters M := by simpa using hu
    simp only [hu, hv, ite_true, ite_false, hu'] at hY ⊢
    omega
  · have hv : Sum.inl v ∈ M := not_not.1 (mt h.2 hu)
    have hu' : u ∈ unmarkedLetters M := by simpa using hu
    simp only [hu, hv, ite_true, ite_false, hu'] at hY ⊢
    omega

/-- **Lemma 6.2** (Violations and rectangles). Let `M` be a set of marks of the switch on
`(U□, □V)` that satisfies the invariant (3.3) and does not contain the blank, and let `F` be the
set of letters of `α` that are not in `M`. Let `u < v` be a relation with exactly one letter in
`M`. Then the relation is violated in the trial exchange with marks `M` if and only if the
rectangle condition (6.1), `|F ∩ L_{uv}| ≤ |R_{uv}|`, holds. -/
theorem trialViolates_iff_rect (hU : U.Legal) (hV : V.Legal) (hb : blank ∉ M)
    (hM : Invariant U.blankRight V.blankLeft M) (huv : u < v)
    (h : Sum.inl u ∈ M ↔ Sum.inl v ∉ M) :
    TrialViolates U.blankRight V.blankLeft M (Sum.inl u) (Sum.inl v) ↔
      #(unmarkedLetters M ∩ lSet U V u v) ≤ #(rSet U V u v) := by
  rw [trialViolates_iff_inter hU hV hb hM huv h]
  constructor
  · exact fun h' => h'.trans (card_le_card inter_subset_right)
  · intro hr
    by_contra hnot
    -- If the relation is not violated, then no letter of `R_{uv}` is marked: A marked letter
    -- `e` of `R_{uv}` would give `p_M(v) ≤ p_M(e) ≤ q_M(e) ≤ q_M(u)`, and by the crossing
    -- criterion the relation would be violated.
    have hR : rSet U V u v ⊆ unmarkedLetters M := by
      intro e he
      rw [mem_unmarkedLetters]
      intro heM
      simp only [rSet, mem_filter, mem_univ, true_and] at he
      have hviol : TrialViolates U.blankRight V.blankLeft M (Sum.inl u) (Sum.inl v) := by
        rw [trialViolates_iff (Row.legal_blankRight.2 hU) (Row.legal_blankLeft.2 hV) hM
          (Sum.inl_lt_inl_iff.2 huv) h]
        have h1 := U.blankRight.coord_le_coord_of_lt M (v := Sum.inl v) (w := Sum.inl e)
          (by simpa using he.1)
        have h2 := V.blankLeft.coord_le_coord_of_lt M (v := Sum.inl e) (w := Sum.inl u)
          (by simpa using he.2)
        exact h1.trans ((hM _ heM).trans h2)
      exact hnot ((trialViolates_iff_inter hU hV hb hM huv h).1 hviol)
    rw [inter_eq_right.2 hR] at hnot
    exact hnot hr

end Lemma62

/-! ### Theorem 6.3: the marks, without the switch -/

section Largest

variable [Preorder α] {U V : Row α n} {x : α} {F : Finset α}

omit [Preorder α] in
private theorem splits_unmarkedLetters_iff {M : Finset (WithBlank α)} {u v : α} :
    Splits (unmarkedLetters M) u v ↔ (Sum.inl u ∈ M ↔ Sum.inl v ∉ M) := by
  simp only [Splits, mem_unmarkedLetters]
  tauto

/-- Every relation that is violated in a trial exchange of padded rows is a relation `u < v` of
`α`: The blank is in no relation. -/
private theorem TrialViolates.exists_inl {A B : Row (WithBlank α) (n + 1)} {M : Finset _}
    {a b : WithBlank α} (h : TrialViolates A B M a b) :
    ∃ u v, a = Sum.inl u ∧ b = Sum.inl v ∧ u < v := by
  have hab := h.lt
  rcases a with u | ⟨⟩
  · rcases b with v | ⟨⟩
    · exact ⟨u, v, rfl, rfl, Sum.inl_lt_inl_iff.1 hab⟩
    · exact absurd hab (not_lt_blank _)
  · exact absurd hab (not_blank_lt _)

/-- **Theorem 6.3**, first half: The set of letters of `α` that are not in `C` is admissible. -/
theorem admissible_unmarkedLetters_finalMarks (hU : U.Legal) (hV : V.Legal)
    (hx : (U x : ℕ) ≤ V x + 1) :
    Admissible U V x (unmarkedLetters (finalMarks U.blankRight V.blankLeft {Sum.inl x})) := by
  have hA := Row.legal_blankRight.2 hU
  have hB := Row.legal_blankLeft.2 hV
  have hS := hyp_blankRight_blankLeft hx
  refine ⟨by simpa using inl_mem_finalMarks (x := x) _ _,
    fun u v huv hs => ?_⟩
  -- No relation is violated in the trial exchange with marks `C`, so by Lemma 6.2 the
  -- rectangle condition fails for every relation that is split.
  have hrun := run_finalMarks hA hB {Sum.inl x}
  have hnot : ¬TrialViolates U.blankRight V.blankLeft
      (finalMarks U.blankRight V.blankLeft {Sum.inl x}) (Sum.inl u) (Sum.inl v) :=
    fun h => h.elim (hrun.legal_fst.not_violates _ _) (hrun.legal_snd.not_violates _ _)
  rw [trialViolates_iff_rect hU hV (blank_notMem_finalMarks hA hB (by simp))
    (invariant_finalMarks hA hB hS) huv (splits_unmarkedLetters_iff.1 hs), not_le] at hnot
  exact hnot

/-- The second half of the proof of Theorem 6.3, for any run: If no letter of the admissible set
`F` is marked at the start of a run, then none is marked at its end. Consider the first letter
`f` of `F` that becomes marked. It is forced by a violated relation `u < v` whose other letter
is marked, so `F` splits this relation, and by Lemma 6.2
`|F ∩ L_{uv}| ≤ |F' ∩ L_{uv}| ≤ |R_{uv}|`, where `F'` is the set of unmarked letters. This
contradicts the admissibility of `F`. -/
theorem Admissible.notMem_of_run (hU : U.Legal) (hV : V.Legal) (hF : Admissible U V x F)
    {M C : Finset (WithBlank α)} (h : Run U.blankRight V.blankLeft M C) (hb : blank ∉ M)
    (hM : Invariant U.blankRight V.blankLeft M) (hFM : ∀ f ∈ F, Sum.inl f ∉ M) :
    ∀ f ∈ F, Sum.inl f ∉ C := by
  have hA := Row.legal_blankRight.2 hU
  have hB := Row.legal_blankLeft.2 hV
  induction h with
  | stop => exact hFM
  | @mark M C f hf _ ih =>
    obtain ⟨hfM, a, b, hab, hfab⟩ := hf
    obtain ⟨u, v, rfl, rfl, huv⟩ := TrialViolates.exists_inl hab
    have hsplit := hab.mem_iff_notMem hA hB
    -- The letter `f` is not in `F`.
    have hfF : ∀ g ∈ F, Sum.inl g ≠ f := by
      rintro g hg rfl
      have hrect := (trialViolates_iff_rect hU hV hb hM huv hsplit).1 hab
      have hsub : F ⊆ unmarkedLetters M := fun z hz => mem_unmarkedLetters.2 (hFM z hz)
      -- The relation is split by `F`: One of its letters is `f`, which is in `F`, and the other
      -- one is marked, so it is not in `F`.
      have hs : Splits F u v := by
        rcases hfab with h' | h'
        · obtain rfl := Sum.inl_injective h'
          have hv : Sum.inl v ∈ M := not_not.1 (mt hsplit.2 hfM)
          exact ⟨fun _ hv' => hFM v hv' hv, fun _ => hg⟩
        · obtain rfl := Sum.inl_injective h'
          have hu : Sum.inl u ∈ M := hsplit.2 hfM
          exact ⟨fun hu' => absurd hu (hFM u hu'), fun h'' => absurd hg h''⟩
      exact (hF.2 u v huv hs).not_ge
        ((card_le_card (inter_subset_inter_right hsub)).trans hrect)
    have hfb : f ≠ blank := by
      rcases hfab with rfl | rfl <;> exact Sum.inl_ne_inr
    refine ih (by simpa [hfb.symm] using hb) (hM.insert hA hB ⟨hfM, _, _, hab, hfab⟩)
      fun g hg => ?_
    rw [mem_insert, not_or]
    exact ⟨hfF g hg, hFM g hg⟩

/-- **Theorem 6.3**, second half: The set of letters of `α` that are not in `C` contains every
admissible set. -/
theorem Admissible.subset_unmarkedLetters_finalMarks (hU : U.Legal) (hV : V.Legal)
    (hx : (U x : ℕ) ≤ V x + 1) (hF : Admissible U V x F) :
    F ⊆ unmarkedLetters (finalMarks U.blankRight V.blankLeft {Sum.inl x}) := by
  have hA := Row.legal_blankRight.2 hU
  have hB := Row.legal_blankLeft.2 hV
  intro f hf
  refine mem_unmarkedLetters.2 (hF.notMem_of_run hU hV (run_finalMarks hA hB _) (by simp)
    (invariant_of_forall_le (hyp_blankRight_blankLeft hx)) (fun g hg h => ?_) f hf)
  obtain rfl := Sum.inl_injective (mem_singleton.1 h)
  exact hF.1 hg

/-- **Theorem 6.3** (The marks, without the switch). Let `C` be the final set of marks of the
switch on `(U□, □V)` with the initial mark `x`. The set of letters of `α` that are not in `C` is
the largest admissible set. -/
theorem isGreatest_unmarkedLetters_finalMarks (hU : U.Legal) (hV : V.Legal)
    (hx : (U x : ℕ) ≤ V x + 1) :
    IsGreatest {F | Admissible U V x F}
      (unmarkedLetters (finalMarks U.blankRight V.blankLeft {Sum.inl x})) :=
  ⟨admissible_unmarkedLetters_finalMarks hU hV hx,
    fun _ hF => Admissible.subset_unmarkedLetters_finalMarks hU hV hx hF⟩

end Largest

/-! ### Theorem 1.5: which pairs are missed -/

section Missed

variable [Preorder α] {m k : ℕ} {U V : Row α (m + 1)} {x : α}

/-- **Theorem 1.5** (Which pairs are missed). Let `(U, V) ∈ 𝓔_{k+2} × 𝓔_{k+2}`. Then `(U, V)` is
missed by `Φ` if and only if every set `F` of letters that contains the first letter of `U` and
the last letter of `V`, but not `x`, has the following property: Some relation `u < v` has
exactly one of its two letters in `F` and satisfies `|F ∩ L_{uv}| ≤ |R_{uv}|`.

The proof is the one of the paper: By Proposition 4.5, the pair is missed exactly when an end
letter is marked, and by Theorem 6.3 this is the case exactly when no admissible set contains
both end letters. -/
theorem notMem_image_phi_iff_rect (hU : U ∈ linExtAt (m + 1) x (k + 1))
    (hV : V ∈ linExtAt (m + 1) x (k + 1)) :
    (U, V) ∉ phi x '' (linExtAt (m + 1) x k ×ˢ linExtAt (m + 1) x (k + 2)) ↔
      ∀ F : Finset α, U.symm 0 ∈ F → V.symm (Fin.last m) ∈ F → x ∉ F →
        ∃ u v, u < v ∧ Splits F u v ∧ #(F ∩ lSet U V u v) ≤ #(rSet U V u v) := by
  have hx : (U x : ℕ) ≤ V x + 1 := by
    rw [hU.2, hV.2]
    omega
  set C := finalMarks U.blankRight V.blankLeft {Sum.inl x}
  rw [notMem_image_phi_iff hU hV]
  -- A set `F` without `x` fails to be admissible exactly when it splits a relation with (6.1).
  have hnot : ∀ F : Finset α, x ∉ F → (¬Admissible U V x F ↔
      ∃ u v, u < v ∧ Splits F u v ∧ #(F ∩ lSet U V u v) ≤ #(rSet U V u v)) := by
    intro F hxF
    simp only [Admissible, hxF, not_false_eq_true, true_and, not_forall, not_lt, exists_prop]
  constructor
  · intro hC F h0 hl hxF
    refine (hnot F hxF).1 fun hF => ?_
    have hsub := hF.subset_unmarkedLetters_finalMarks hU.1 hV.1 hx
    rcases hC with hC | hC
    · exact mem_unmarkedLetters.1 (hsub h0) hC
    · exact mem_unmarkedLetters.1 (hsub hl) hC
  · intro h
    by_contra hC
    rw [not_or] at hC
    have hF := admissible_unmarkedLetters_finalMarks hU.1 hV.1 hx
    exact (hnot _ hF.1).2 (h _ (mem_unmarkedLetters.2 hC.1) (mem_unmarkedLetters.2 hC.2) hF.1) hF

end Missed

/-! ### Remark 6.4: covers suffice -/

section Covers

variable [PartialOrder α] {U V : Row α n} {F : Finset α}

omit [Fintype α] [DecidableEq α] in
/-- If `F` splits a relation `u < v`, then it splits a cover `a ⋖ b` with `u ≤ a` and `b ≤ v`:
Along a chain of covers from `u` to `v`, the set `F` contains exactly one of the two ends, so
it splits one of the links. The proof walks up from `u` by induction. -/
theorem Splits.exists_covBy [Finite α] {u v : α} (huv : u < v) (hs : Splits F u v) :
    ∃ a b, a ⋖ b ∧ u ≤ a ∧ b ≤ v ∧ Splits F a b := by
  induction u using WellFoundedGT.induction with
  | _ u ih =>
    obtain ⟨w, huw, hwv⟩ := exists_covBy_le_of_lt huv
    by_cases hsw : Splits F u w
    · exact ⟨u, w, huw, le_rfl, hwv, hsw⟩
    · have hwv' : w < v := lt_of_le_of_ne hwv fun h => hsw (h ▸ hs)
      have hs' : Splits F w v := by
        simp only [Splits] at hs hsw ⊢
        tauto
      obtain ⟨a, b, hab, hwa, hbv, hsab⟩ := ih w huw.lt hwv' hs'
      exact ⟨a, b, hab, huw.lt.le.trans hwa, hbv, hsab⟩

/-- **Remark 6.4** (Covers suffice). If `F` splits a relation `u < v` with the rectangle
condition (6.1), then it splits a cover `a ⋖ b` with (6.1). For the cover, `L_{ab} ⊆ L_{uv}` and
`R_{ab} ⊇ R_{uv}`. -/
theorem exists_covBy_rect (hU : U.Legal) (hV : V.Legal) {u v : α} (huv : u < v)
    (hs : Splits F u v) (hr : #(F ∩ lSet U V u v) ≤ #(rSet U V u v)) :
    ∃ a b, a ⋖ b ∧ Splits F a b ∧ #(F ∩ lSet U V a b) ≤ #(rSet U V a b) := by
  obtain ⟨a, b, hab, hua, hbv, hsab⟩ := hs.exists_covBy huv
  refine ⟨a, b, hab, hsab, le_trans (card_le_card ?_) (hr.trans (card_le_card ?_))⟩
  · refine inter_subset_inter_left fun z hz => ?_
    simp only [lSet, mem_filter, mem_univ, true_and] at hz ⊢
    exact ⟨hz.1.trans_le (hU.monotone hbv), (hV.monotone hua).trans_lt hz.2⟩
  · intro z hz
    simp only [rSet, mem_filter, mem_univ, true_and] at hz ⊢
    exact ⟨(hU.monotone hbv).trans_lt hz.1, hz.2.trans_le (hV.monotone hua)⟩

end Covers

/-! ### Theorem 6.5: certificate graphs -/

section Graph

variable [PartialOrder α] {m k : ℕ} {U V : Row α (m + 1)} {x : α}

/-- A directed graph with the vertex set `D` and the set `E` of arrows that has every property of
a certificate graph for `(U, V)` (Theorem 6.5) except, possibly, that it contains an end letter.
An arrow `(w, z) ∈ E` goes from `w` to `z`, and `w` is then a *parent* of `z`.

These graphs are the ones that the "only if" direction of the proof of Theorem 6.5 enlarges, one
vertex at a time. -/
structure IsPreGraph (U V : Row α (m + 1)) (x : α) (D : Finset α) (E : Finset (α × α)) :
    Prop where
  /-- The arrows join vertices. -/
  arrows_subset : ∀ a ∈ E, a.1 ∈ D ∧ a.2 ∈ D
  /-- There are no directed cycles: No vertex can be reached from itself along arrows. -/
  acyclic : ∀ z, ¬Relation.TransGen (fun w z => (w, z) ∈ E) z z
  /-- (i) The letter `x` is a vertex. -/
  x_mem : x ∈ D
  /-- (ii) Every vertex `z` other than `x` has a parent `w` such that `z` and `w` are the two
  letters of a cover `u ⋖ v`, in either order; and `z` has at least `θ_{uv}` parents in
  `L_{uv}`. -/
  exists_parent : ∀ z ∈ D, z ≠ x → ∃ w, (w, z) ∈ E ∧ ∃ u v, u ⋖ v ∧
    (z = u ∧ w = v ∨ z = v ∧ w = u) ∧ theta U V u v ≤ #{p ∈ lSet U V u v | (p, z) ∈ E}

/-- **Theorem 6.5** (Certificate graph). A *certificate graph* for the pair `(U, V)` is a
directed graph with the vertex set `D` and the set `E` of arrows: an arrow `(w, z) ∈ E` goes from
`w` to `z`, and `w` is then a *parent* of `z`. It has the following properties.

* The arrows join vertices, and there are no directed cycles.
* (i) The letter `x` is a vertex, and so is at least one of the two end letters: the first
  letter of `U` and the last letter of `V`.
* (ii) Every vertex `z` other than `x` has a parent `w` such that `z` and `w` are the two letters
  of a cover `u ⋖ v`, in either order; and `z` has at least `θ_{uv}` parents in `L_{uv}`.

All of these properties but the end letter are those of `StanleySwitch.IsPreGraph`. -/
structure IsCertificateGraph (U V : Row α (m + 1)) (x : α) (D : Finset α)
    (E : Finset (α × α)) : Prop extends IsPreGraph U V x D E where
  /-- (i) At least one of the two end letters is a vertex. -/
  end_mem : U.symm 0 ∈ D ∨ V.symm (Fin.last m) ∈ D

omit [Fintype α] [DecidableEq α] [PartialOrder α] in
/-- In a finite directed graph without directed cycles, every nonempty set of vertices contains
a vertex that has no parent in the set. -/
private theorem exists_noParent [Finite α] {r : α → α → Prop}
    (hr : ∀ z, ¬Relation.TransGen r z z) {S : Set α} (hS : S.Nonempty) :
    ∃ z ∈ S, ∀ w ∈ S, ¬r w z := by
  have : IsTrans α (Relation.TransGen r) := ⟨fun _ _ _ => Relation.TransGen.trans⟩
  have : Std.Irrefl (Relation.TransGen r) := ⟨hr⟩
  have hwf : WellFounded r :=
    Subrelation.wf (fun h => Relation.TransGen.single h)
      (Finite.wellFounded_of_trans_of_irrefl (Relation.TransGen r))
  exact hwf.has_min S hS

omit [Fintype α] [PartialOrder α] in
/-- The graph that is obtained by adding a new vertex `y` with arrows into `y` from vertices
only has no directed cycles: The new vertex has no outgoing arrow. -/
private theorem acyclic_union {D : Finset α} {E : Finset (α × α)}
    (hE : ∀ a ∈ E, a.1 ∈ D ∧ a.2 ∈ D) (hc : ∀ z, ¬Relation.TransGen (fun w z => (w, z) ∈ E) z z)
    {y : α} (hy : y ∉ D) {Pa : Finset α} (hPa : Pa ⊆ D) (z : α) :
    ¬Relation.TransGen (fun w z => (w, z) ∈ E ∪ Pa ×ˢ {y}) z z := by
  -- No arrow leaves `y`.
  have hout : ∀ c, (y, c) ∉ E ∪ Pa ×ˢ {y} := by
    intro c h
    rcases mem_union.1 h with h | h
    · exact hy (hE _ h).1
    · exact hy (hPa (mem_product.1 h).1)
  -- A path in the new graph is a path in the old graph, or it ends at `y`.
  have key : ∀ a b, Relation.TransGen (fun w z => (w, z) ∈ E ∪ Pa ×ˢ {y}) a b →
      Relation.TransGen (fun w z => (w, z) ∈ E) a b ∨ b = y := by
    intro a b h
    induction h with
    | single h =>
      rcases mem_union.1 h with h | h
      · exact Or.inl (.single h)
      · exact Or.inr (mem_singleton.1 (mem_product.1 h).2)
    | tail _ h ih =>
      rcases ih with ih | rfl
      · rcases mem_union.1 h with h | h
        · exact Or.inl (ih.tail h)
        · exact Or.inr (mem_singleton.1 (mem_product.1 h).2)
      · exact absurd h (hout _)
  intro h
  rcases key z z h with h' | rfl
  · exact hc z h'
  · obtain ⟨c, hc', -⟩ := Relation.TransGen.head'_iff.1 h
    exact hout c hc'

omit [Fintype α] [DecidableEq α] [PartialOrder α] in
/-- In a graph without arrows, there are no paths. -/
theorem not_transGen_empty (a b : α) :
    ¬Relation.TransGen (fun w z => (w, z) ∈ (∅ : Finset (α × α))) a b := by
  intro h
  induction h with
  | single h => simp at h
  | tail _ h => simp at h

/-- **Theorem 6.5**, the "if" direction. A certificate graph shows that `(U, V)` is missed: Every
set `F` that contains both end letters and not `x` splits a cover `u ⋖ v` with (6.1), in the
form `|F ∩ L_{uv}| ≤ |R_{uv}|`. Take for `u` or `v` a letter of `F` that is a vertex without a
parent in `F`; its parent along the cover and its parents in `L_{uv}` are not in `F`, and by
(6.3) these are enough. -/
theorem IsCertificateGraph.exists_covBy_rect (hU : U.Legal) (hV : V.Legal) {D : Finset α}
    {E : Finset (α × α)} (hG : IsCertificateGraph U V x D E) {F : Finset α} (h0 : U.symm 0 ∈ F)
    (hl : V.symm (Fin.last m) ∈ F) (hxF : x ∉ F) :
    ∃ u v, u ⋖ v ∧ Splits F u v ∧ #(F ∩ lSet U V u v) ≤ #(rSet U V u v) := by
  obtain ⟨z, ⟨hzD, hzF⟩, hmin⟩ := exists_noParent hG.acyclic (S := {z | z ∈ D ∧ z ∈ F})
    (hG.end_mem.elim (fun h => ⟨_, h, h0⟩) fun h => ⟨_, h, hl⟩)
  have hzx : z ≠ x := fun h => hxF (h ▸ hzF)
  obtain ⟨w, hwz, u, v, huv, hzw, hθ⟩ := hG.exists_parent z hzD hzx
  -- The parents of `z` are vertices, so they are not in `F`.
  have hpar : ∀ p, (p, z) ∈ E → p ∉ F := fun p hp hpF =>
    hmin p ⟨(hG.arrows_subset _ hp).1, hpF⟩ hp
  refine ⟨u, v, huv, ?_, ?_⟩
  · have := hpar w hwz
    rcases hzw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨fun _ h => this h, fun _ => hzF⟩
    · exact ⟨fun h => absurd h this, fun h => absurd hzF h⟩
  · rw [card_inter_lSet_le_iff hU hV huv.lt]
    refine hθ.trans (card_le_card fun p hp => ?_)
    rw [mem_filter] at hp
    exact mem_sdiff.2 ⟨hp.1, hpar p hp.2⟩

/-- The graph with the single vertex `x` and no arrows is a graph of the proof. -/
theorem isPreGraph_singleton : IsPreGraph U V x {x} ∅ :=
  ⟨by simp, fun z => not_transGen_empty z z, mem_singleton_self x,
    fun z hz hzx => absurd (mem_singleton.1 hz) hzx⟩

/-- The step of the proof of Theorem 6.5: Let `(D, E)` be a graph of the proof, and suppose
that the set `univ \ D` of the letters that are not vertices splits a relation `u < v` with
`|(univ \ D) ∩ L_{uv}| ≤ |R_{uv}|`. Then a new vertex can be added. By Remark 6.4, the relation
may be taken to be a cover `a ⋖ b`; the new vertex `y` is the one of `a` and `b` that is not in
`D`, and its parents are the other one and the vertices in `L_{ab}`. By (6.3), there are at
least `θ_{ab}` of the latter. -/
theorem IsPreGraph.exists_insert (hU : U.Legal) (hV : V.Legal) {D : Finset α}
    {E : Finset (α × α)} (hG : IsPreGraph U V x D E) {u v : α} (huv : u < v)
    (hs : Splits (univ \ D) u v) (hr : #((univ \ D) ∩ lSet U V u v) ≤ #(rSet U V u v)) :
    ∃ y ∉ D, ∃ E', IsPreGraph U V x (insert y D) E' := by
  obtain ⟨hDE, hc, hxD, hpar⟩ := hG
  obtain ⟨a, b, hab, hsab, hrab⟩ := exists_covBy_rect hU hV huv hs hr
  rw [card_inter_lSet_le_iff hU hV hab.lt] at hrab
  have hLD : lSet U V a b \ (univ \ D) = lSet U V a b ∩ D := by
    ext z
    simp
  rw [hLD] at hrab
  -- One of `a` and `b`, say `w`, is in `D`, and the other one, `y`, is not.
  obtain ⟨w, y, hwD, hyD, hwy⟩ : ∃ w y, w ∈ D ∧ y ∉ D ∧ (y = a ∧ w = b ∨ y = b ∧ w = a) := by
    simp only [Splits, mem_sdiff, mem_univ, true_and, not_not] at hsab
    by_cases ha : a ∈ D
    · exact ⟨a, b, ha, fun hb => hsab.2 hb ha, Or.inr ⟨rfl, rfl⟩⟩
    · exact ⟨b, a, hsab.1 ha, ha, Or.inl ⟨rfl, rfl⟩⟩
  set Pa := insert w (lSet U V a b ∩ D)
  have hPa : Pa ⊆ D := insert_subset hwD inter_subset_right
  refine ⟨y, hyD, E ∪ Pa ×ˢ {y}, fun e he => ?_, acyclic_union hDE hc hyD hPa,
    mem_insert_of_mem hxD, fun z hz hzx => ?_⟩
  · rcases mem_union.1 he with he | he
    · exact ⟨mem_insert_of_mem (hDE e he).1, mem_insert_of_mem (hDE e he).2⟩
    · obtain ⟨h1, h2⟩ := mem_product.1 he
      exact ⟨mem_insert_of_mem (hPa h1), by simp [mem_singleton.1 h2]⟩
  · rcases mem_insert.1 hz with rfl | hz
    · -- The new vertex has the parent `w` along the cover, and its parents in `L_{ab}`.
      refine ⟨w, by simp [Pa], a, b, hab, hwy, hrab.trans (card_le_card fun p hp => ?_)⟩
      simp only [mem_filter, mem_union, mem_product, mem_singleton, and_true, Pa]
      exact ⟨(mem_inter.1 hp).1, Or.inr (mem_insert_of_mem hp)⟩
    · -- The old vertices keep their parents.
      obtain ⟨w', hw', u', v', huv', hzw', hθ⟩ := hpar z hz hzx
      refine ⟨w', mem_union_left _ hw', u', v', huv', hzw',
        hθ.trans (card_le_card fun p hp => ?_)⟩
      simp only [mem_filter] at hp ⊢
      exact ⟨hp.1, mem_union_left _ hp.2⟩

/-- **Theorem 6.5** (Certificate graph). Let `(U, V) ∈ 𝓔_{k+2} × 𝓔_{k+2}`. The pair `(U, V)` is
missed by `Φ` if and only if it has a certificate graph. -/
theorem notMem_image_phi_iff_exists_isCertificateGraph (hU : U ∈ linExtAt (m + 1) x (k + 1))
    (hV : V ∈ linExtAt (m + 1) x (k + 1)) :
    (U, V) ∉ phi x '' (linExtAt (m + 1) x k ×ˢ linExtAt (m + 1) x (k + 2)) ↔
      ∃ D E, IsCertificateGraph U V x D E := by
  classical
  rw [notMem_image_phi_iff_rect hU hV]
  constructor
  · -- Among the graphs of the proof, choose one with as many vertices as possible.
    intro hmiss
    obtain ⟨⟨D, E⟩, hmem, hmax⟩ := exists_max_image
      {G : Finset α × Finset (α × α) | IsPreGraph U V x G.1 G.2} (fun G => #G.1)
      ⟨({x}, ∅), mem_filter.2 ⟨mem_univ _, isPreGraph_singleton⟩⟩
    have hG : IsPreGraph U V x D E := (mem_filter.1 hmem).2
    refine ⟨D, E, hG, ?_⟩
    -- If it contained neither end letter, then by Theorem 1.5 it could be enlarged.
    by_contra hend
    rw [not_or] at hend
    obtain ⟨u, v, huv, hs, hr⟩ := hmiss (univ \ D) (by simpa using hend.1) (by simpa using hend.2)
      (by simpa using hG.x_mem)
    obtain ⟨y, hyD, E', hG'⟩ := IsPreGraph.exists_insert hU.1 hV.1 hG huv hs hr
    have := hmax (insert y D, E') (mem_filter.2 ⟨mem_univ _, hG'⟩)
    dsimp only at this
    rw [card_insert_of_notMem hyD] at this
    omega
  · rintro ⟨D, E, hG⟩ F h0 hl hxF
    obtain ⟨u, v, huv, hs, hr⟩ := hG.exists_covBy_rect hU.1 hV.1 h0 hl hxF
    exact ⟨u, v, huv.lt, hs, hr⟩

end Graph

/-! ### Theorem 6.9: a lower bound for the defect -/

section Bound

variable [PartialOrder α] {m k : ℕ} {x w : α} {U V : Row α (m + 1)}

/-- **Theorem 6.9**, the words counted by `α_w`: the words of `𝓔_{k+1}` whose first `|I_w|`
letters are the letters of `I_w = {z : z ≤ w}`. Equivalently, as stated here: Every letter of
`I_w` is to the left of every letter outside `I_w`. -/
def lowerWords (n : ℕ) (x : α) (k : ℕ) (w : α) : Set (Row α n) :=
  {U | U ∈ linExtAt n x k ∧ ∀ z z', z ≤ w → ¬z' ≤ w → U z < U z'}

/-- **Theorem 6.9**, the words counted by `β_w`: the words of `𝓔_{k+1}` in which all the letters
in the positions from `V w` up to the position just before `x` are smaller than `x`. The paper
calls these positions the *block*. -/
def blockWords (n : ℕ) (x : α) (k : ℕ) (w : α) : Set (Row α n) :=
  {V | V ∈ linExtAt n x k ∧ ∀ z, V w ≤ V z → V z < V x → z < x}

/-- **Theorem 6.9**, the main step of the proof: For `w ⋖ x`, every pair `(U, V)` with `U`
counted by `α_w` and `V` counted by `β_w` is missed by `Φ`. -/
theorem notMem_image_phi_of_mem_lowerWords_of_mem_blockWords (hw : w ⋖ x)
    (hU : U ∈ lowerWords (m + 1) x (k + 1) w) (hV : V ∈ blockWords (m + 1) x (k + 1) w) :
    (U, V) ∉ phi x '' (linExtAt (m + 1) x k ×ˢ linExtAt (m + 1) x (k + 2)) := by
  classical
  obtain ⟨⟨hUl, hUx⟩, hUw⟩ := hU
  obtain ⟨⟨hVl, hVx⟩, hVw⟩ := hV
  rw [notMem_image_phi_iff_rect ⟨hUl, hUx⟩ ⟨hVl, hVx⟩]
  intro F h0 _ hxF
  by_cases hblock : ∃ z ∈ F, V w ≤ V z ∧ V z < V x
  · -- First case: `F` contains a letter of the block. Let `z` be the last such letter in `V`.
    obtain ⟨z, hzS, hmax⟩ := exists_max_image (F.filter fun z => V w ≤ V z ∧ V z < V x)
      (fun z => V z) (by simpa [Finset.Nonempty] using hblock)
    obtain ⟨hzF, hwz, hzx'⟩ := by simpa using hzS
    have hzx : z < x := hVw z hwz hzx'
    refine ⟨z, x, hzx, ⟨fun _ => hxF, fun _ => hzF⟩, ?_⟩
    rw [card_inter_lSet_le_iff hUl hVl hzx, theta]
    -- The `V x - V z - 1` letters strictly between `z` and `x` in `V` are in the block, so they
    -- are smaller than `x` and not in `F`; they belong to `L_{zx} \ F`.
    set T := (univ : Finset α).filter fun p => V z < V p ∧ V p < V x
    have hT : #T + (V z + 1) = V x := V.card_filter_between hzx'
    have hsub : T ⊆ lSet U V z x \ F := by
      intro p hp
      simp only [T, mem_filter, mem_univ, true_and] at hp
      have hpx : p < x := hVw p (hwz.trans hp.1.le) hp.2
      refine mem_sdiff.2 ⟨by simpa [lSet] using ⟨hUl.lt hpx, hp.1⟩, fun hpF => ?_⟩
      exact (hmax p (by simpa using ⟨hpF, hwz.trans hp.1.le, hp.2⟩)).not_gt hp.1
    have := card_le_card hsub
    have hUV : (U x : ℕ) = V x := by rw [hUx, hVx]
    omega
  · -- Second case: `F` contains no letter of the block. Then `w ∉ F`, and the first letter of
    -- `U` belongs to `I_w`. Let `z` be the last letter of `F ∩ I_w` in `V`.
    push Not at hblock
    have hwF : w ∉ F := fun h => (hblock w h le_rfl).not_gt (hVl.lt hw.lt)
    have h0w : U.symm 0 ≤ w := by
      by_contra h
      have := hUw w _ le_rfl h
      rw [Equiv.apply_symm_apply] at this
      exact Fin.not_lt_zero _ this
    obtain ⟨z, hzS, hmax⟩ := exists_max_image (F.filter fun z => z ≤ w) (fun z => V z)
      ⟨_, mem_filter.2 ⟨h0, h0w⟩⟩
    obtain ⟨hzF, hzw⟩ := mem_filter.1 hzS
    have hzw' : z < w := lt_of_le_of_ne hzw fun h => hwF (h ▸ hzF)
    refine ⟨z, w, hzw', ⟨fun _ => hwF, fun _ => hzF⟩, ?_⟩
    -- A letter of `L_{zw}` is to the left of `w` in `U`, so it is in `I_w`; and it is to the
    -- right of `z` in `V`, so it is not in `F`. Hence `F ∩ L_{zw}` is empty.
    rw [card_eq_zero.2 (eq_empty_of_forall_notMem fun p hp => ?_)]
    · exact Nat.zero_le _
    obtain ⟨hpF, hp⟩ := mem_inter.1 hp
    simp only [lSet, mem_filter, mem_univ, true_and] at hp
    have hpw : p ≤ w := by
      by_contra h
      exact (hUw w p le_rfl h).not_gt hp.1
    exact (hmax p (mem_filter.2 ⟨hpF, hpw⟩)).not_gt hp.2

omit [Fintype α] [DecidableEq α] [PartialOrder α] in
/-- Disjoint subsets of a finite set have at most as many elements in all as the set. -/
private theorem sum_ncard_le {ι β : Type*} [Finite β] (W : Finset ι) (S : ι → Set β) (T : Set β)
    (hS : ∀ i ∈ W, S i ⊆ T) (hd : ∀ i ∈ W, ∀ j ∈ W, i ≠ j → Disjoint (S i) (S j)) :
    ∑ i ∈ W, (S i).ncard ≤ T.ncard := by
  classical
  suffices h : ∑ i ∈ W, (S i).ncard = (⋃ i ∈ W, S i).ncard from
    h ▸ Set.ncard_le_ncard (Set.iUnion₂_subset hS)
  induction W using Finset.induction_on with
  | empty => simp
  | insert a W ha ih =>
    rw [sum_insert ha, Finset.set_biUnion_insert,
      Set.ncard_union_eq (Set.disjoint_iUnion₂_right.2 fun j hj =>
        hd a (mem_insert_self a W) j (mem_insert_of_mem hj) fun h => ha (h ▸ hj)),
      ih (fun i hi => hS i (mem_insert_of_mem hi))
        (fun i hi j hj => hd i (mem_insert_of_mem hi) j (mem_insert_of_mem hj))]

omit [DecidableEq α] in
/-- **Theorem 6.9** (Lower bound for the defect). For a letter `w` with `w ⋖ x`, let `α_w` be
the number of words of `𝓔_{k+2}` whose first `|I_w|` letters are the letters of
`I_w = {z : z ≤ w}`, and let `β_w` be the number of words `V` of `𝓔_{k+2}` in which all the
letters in the positions from `V w` to the position just before `x` are smaller than `x`. Then
the defect `a_{k+2}² - a_{k+1} a_{k+3}` is at least `∑_{w ⋖ x} α_w β_w`. -/
theorem sum_le_defect (x : α) (k : ℕ) [DecidablePred (· ⋖ x)] :
    ∑ w ∈ univ.filter (· ⋖ x),
        (lowerWords (m + 1) x (k + 1) w).ncard * (blockWords (m + 1) x (k + 1) w).ncard ≤
      (linExtAt (m + 1) x (k + 1)).ncard ^ 2 -
        (linExtAt (m + 1) x k).ncard * (linExtAt (m + 1) x (k + 2)).ncard := by
  classical
  rw [← ncard_missed]
  simp_rw [← Set.ncard_prod]
  refine sum_ncard_le _ _ _ (fun w hw => ?_) fun w₁ hw₁ w₂ hw₂ hne => ?_
  · rintro ⟨U, V⟩ ⟨hU, hV⟩
    exact ⟨⟨hU.1, hV.1⟩,
      notMem_image_phi_of_mem_lowerWords_of_mem_blockWords (mem_filter.1 hw).2 hU hV⟩
  · -- If the letters of `I_{w₁}` and those of `I_{w₂}` both begin the same word `U`, then one
    -- of the two sets contains the other, and `w₁ = w₂` because both are covered by `x`.
    rw [Set.disjoint_left]
    rintro ⟨U, V⟩ ⟨⟨-, h₁⟩, -⟩ ⟨⟨-, h₂⟩, -⟩
    have hc₁ := (mem_filter.1 hw₁).2
    have hc₂ := (mem_filter.1 hw₂).2
    have key : ∀ {a b : α}, a ⋖ x → b ⋖ x → a ≤ b → a = b := fun ha hb hab =>
      (lt_or_eq_of_le hab).resolve_left fun h => ha.2 h hb.lt
    by_cases h12 : w₁ ≤ w₂
    · exact hne (key hc₁ hc₂ h12)
    by_cases h21 : w₂ ≤ w₁
    · exact hne (key hc₂ hc₁ h21).symm
    exact (h₂ w₂ w₁ le_rfl h12).asymm (h₁ w₁ w₂ le_rfl h21)

end Bound

end StanleySwitch

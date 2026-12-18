/-
Copyright (c) 2026 Ho Boon Suan. Released under the MIT license as described in the file LICENSE.
-/
module

public import Mathlib.Tactic.TFAE
public import StanleySwitch.Stanley

/-!
# The cases of equality

This file formalizes Section 5, "The cases of equality", of the paper
*An injection for Stanley's inequality*: Theorem 5.1, the part of the theorem of Shenfeld and
van Handel that describes when Stanley's inequality is an equality.

Let `1 < k < n` and `a_k > 0`. Theorem 5.1 says that the following are equivalent:

* (a) `a_k² = a_{k-1} a_{k+1}`;
* (b) `a_{k-1} = a_k = a_{k+1}`;
* (c) in every linear extension with `x` in position `k`, both neighbors of `x` are incomparable
  with `x`.

The implications (c) ⇒ (b) ⇒ (a) are elementary: Exchanging `x` with an incomparable neighbor
gives injections `𝓔_k → 𝓔_{k-1}` and `𝓔_k → 𝓔_{k+1}`. The paper proves (a) ⇒ (c) with the test
for the image: When (c) fails, it writes down a pair that `Φ` misses, so the defect is positive.

## Positions are numbered from `0`

As in `StanleySwitch.Injection`, `linExtAt n x k` is the set `𝓔_{k+1}` of the paper, and **in
the comments below, `k` is always the `k` of the Lean statement**. Theorem 5.1 is stated for the
three sets `linExtAt n x k`, `linExtAt n x (k + 1)`, and `linExtAt n x (k + 2)`, which are the
sets `𝓔_{k+1}`, `𝓔_{k+2}`, and `𝓔_{k+3}` of the paper. The condition `1 < k + 2 < n` of the paper
reads `k + 2 < n`.

## Main statements

* `StanleySwitch.ncard_linExtAt_le_of_incomparable`: (c) ⇒ (b), exchanging `x` with an
  incomparable neighbor.
* `StanleySwitch.exists_notMem_image_phi_of_lt_left`: the first case of the proof of (a) ⇒ (c).
* `StanleySwitch.exists_notMem_image_phi_of_gt_right`: the second case, the mirror image of the
  first.
* `StanleySwitch.equality_tfae`: Theorem 5.1.

The words of the proof of (a) ⇒ (c) are built with `StanleySwitch.Row.moveToFront`.
-/

@[expose] public section

open Finset

namespace StanleySwitch

variable {α : Type*} {n : ℕ}

variable [Fintype α] [DecidableEq α] [PartialOrder α] {x : α} {k : ℕ}

/-! ### (a) ⇒ (c): the missed pairs -/

/-- **Theorem 5.1**, the first case of the proof of (a) ⇒ (c). Let `V ∈ 𝓔_{k+2}`, and let the
left neighbor `f` of `x` in `V` satisfy `f < x`. Let `U` be the word that consists of the letters
`v ≤ f`, in the order in which they occur in `V`, followed by all other letters, again in the
order in which they occur in `V`. Then `U ∈ 𝓔_{k+2}`, and `Φ` misses the pair `(U, V)`. -/
theorem exists_notMem_image_phi_of_lt_left {V : Row α n} (hV : V ∈ linExtAt n x (k + 1))
    {f : α} (hf : (V f : ℕ) + 1 = V x) (hfx : f < x) :
    ∃ U ∈ linExtAt n x (k + 1), (U, V) ∉ phi x '' (linExtAt n x k ×ˢ linExtAt n x (k + 2)) := by
  classical
  -- The word `U`: the letters `I` below `f` are moved to the front of `V`.
  set I : Finset α := univ.filter (· ≤ f) with hI
  have hfI : f ∈ I := by simp [hI]
  have hxI : x ∉ I := by simpa [hI] using hfx.not_ge
  set U := V.moveToFront I
  have hU : U.Legal := hV.1.moveToFront fun u v hvu hu => by
    simp only [hI, mem_coe, mem_filter, mem_univ, true_and] at hu ⊢
    exact hvu.trans hu
  -- The letters of `I` stand to the left of `x` in `V`, so `x` keeps its column.
  have hUx : U x = V x := Row.moveToFront_apply_of_notMem hxI fun w hw => by
    have hwf : w ≤ f := by simpa [hI] using hw
    rcases hwf.lt_or_eq with hwf | rfl
    · exact (hV.1.lt hwf).trans (Fin.lt_def.2 (by omega))
    · exact Fin.lt_def.2 (by omega)
  have hUf : (U f : ℕ) < #I := Row.val_moveToFront_lt_card_iff.2 hfI
  have hUmem : U ∈ linExtAt n x (k + 1) := ⟨hU, (congrArg Fin.val hUx).trans hV.2⟩
  refine ⟨U, hUmem, fun hmem => ?_⟩
  -- The switch on `(U□, □V)` with the initial mark `x`.
  set M : Finset (WithBlank α) := {Sum.inl x}
  have hA := Row.legal_blankRight.2 hU
  have hB := Row.legal_blankLeft.2 hV.1
  have hS := hyp_blankRight_blankLeft (U := U) (V := V) (x := x) (by rw [hUx]; omega)
  have hfM : Sum.inl f ∉ M := by simpa [M] using hfx.ne
  -- In the top row of the first trial, `f` stands to the right of `x`, so `f < x` is violated:
  -- In `□V`, the letter `f` is unmarked and has `V f` unmarked letters to its left, and the
  -- trial keeps this count. So the column of `f` in the top row is at least `V f + 1 = U x`,
  -- and it is not `U x`, which is the column of the marked letter `x`.
  have hviol : (U.blankRight.refill M V.blankLeft).Violates (Sum.inl f) (Sum.inl x) := by
    refine ⟨Sum.inl_lt_inl_iff.2 hfx, ?_⟩
    have hx := U.blankRight.refill_apply_of_mem V.blankLeft (mem_singleton_self (Sum.inl x))
    have h1 := (U.blankRight.refill M V.blankLeft).unmarkedBefore_add_markedBefore M (Sum.inl f)
    have h2 := V.blankLeft.unmarkedBefore_add_markedBefore M (Sum.inl f)
    have h3 : V.blankLeft.markedBefore M (Sum.inl f) = 0 := by
      rw [Row.markedBefore, card_eq_zero, filter_eq_empty_iff]
      intro e he
      obtain rfl := mem_singleton.1 he
      rw [Row.blankLeft_inl, Row.blankLeft_inl, not_lt, Fin.le_def, Fin.val_succ, Fin.val_succ]
      omega
    rw [Row.unmarkedBefore_refill_of_notMem _ _ hfM] at h1
    rw [h3, add_zero, Row.blankLeft_inl, Fin.val_succ] at h2
    have hRx : ((U.blankRight.refill M V.blankLeft) (Sum.inl x) : ℕ) = U x := by
      rw [hx, Row.blankRight_inl, Fin.val_castSucc]
    rw [Fin.lt_def, hRx]
    refine lt_of_le_of_ne (by rw [hUx]; omega) fun h => hfx.ne ?_
    exact Sum.inl_injective ((U.blankRight.refill M V.blankLeft).injective
      (a₁ := Sum.inl f) (a₂ := Sum.inl x) (Fin.ext (h.symm.trans hRx.symm)))
  -- So `f` is forced, and it belongs to the final set of marks.
  have hfC : Sum.inl f ∈ finalMarks U.blankRight V.blankLeft M :=
    Forced.mem_finalMarks hA hB hS ⟨hfM, _, _, Or.inl hviol, Or.inl rfl⟩
  -- In the top row `A'` of the output, `f` keeps its column, and the letters of `I` fill the
  -- columns up to it. So the blank is not in the first column.
  set A' := (switch M (U.blankRight, V.blankLeft)).1
  have hA' : A'.Legal := legal_switch_fst hA hB M
  have hA'f : A' (Sum.inl f) = (U f).castSucc := switch_fst_apply_of_mem _ _ _ hfC
  have hsub : I.map Function.Embedding.inl ⊆ univ.filter fun y => A' y ≤ A' (Sum.inl f) := by
    intro y hy
    obtain ⟨w, hw, rfl⟩ := mem_map.1 hy
    have hwf : w ≤ f := by simpa [hI] using hw
    rw [mem_filter]
    refine ⟨mem_univ _, ?_⟩
    rcases hwf.lt_or_eq with hwf | rfl
    · exact (hA'.lt (Sum.inl_lt_inl_iff.2 hwf)).le
    · exact le_rfl
  have heq := eq_of_subset_of_card_le hsub (by
    rw [A'.card_filter_le, card_map, hA'f, Fin.val_castSucc]
    exact hUf)
  have hblank : blank ∉ univ.filter fun y => A' y ≤ A' (Sum.inl f) := by
    rw [← heq]
    simp
  obtain ⟨h0, -⟩ := (mem_image_phi_iff hUmem hV).1 hmem
  exact hblank (mem_filter.2 ⟨mem_univ _, h0 ▸ Fin.zero_le _⟩)

/-- **Theorem 5.1**, the second case of the proof of (a) ⇒ (c), the mirror image of the first.
Let `U ∈ 𝓔_{k+2}`, and let the right neighbor `f` of `x` in `U` satisfy `x < f`. Let `V` be the
word that consists of the letters other than the letters `v ≥ f`, in the order in which they
occur in `U`, followed by the letters `v ≥ f`, again in the order in which they occur in `U`.
Then `V ∈ 𝓔_{k+2}`, and `Φ` misses the pair `(U, V)`. -/
theorem exists_notMem_image_phi_of_gt_right {U : Row α n} (hU : U ∈ linExtAt n x (k + 1))
    {f : α} (hf : (U f : ℕ) = U x + 1) (hxf : x < f) :
    ∃ V ∈ linExtAt n x (k + 1), (U, V) ∉ phi x '' (linExtAt n x k ×ˢ linExtAt n x (k + 2)) := by
  classical
  -- The word `V`: the letters `J` above `f` are moved to the back of `U`, which is to say that
  -- the other letters `Jᶜ` are moved to the front.
  set J : Finset α := univ.filter (f ≤ ·) with hJ
  have hfJ : f ∉ Jᶜ := by simp [hJ]
  have hxJ : x ∈ Jᶜ := by simpa [hJ] using hxf.not_ge
  set V := U.moveToFront Jᶜ
  have hV : V.Legal := hU.1.moveToFront fun u v hvu hu => by
    simp only [hJ, mem_coe, mem_compl, mem_filter, mem_univ, true_and] at hu ⊢
    exact fun hfv => hu (hfv.trans hvu)
  -- The letters of `J` stand to the right of `x` in `U`, so `x` keeps its column.
  have hVx : V x = U x := Row.moveToFront_apply_of_mem hxJ fun w hw => by
    have hfw : f ≤ w := by simpa [hJ] using hw
    rcases hfw.lt_or_eq with hfw | rfl
    · exact (Fin.lt_def.2 (by omega)).trans (hU.1.lt hfw)
    · exact Fin.lt_def.2 (by omega)
  have hVf : n ≤ (V f : ℕ) + #J := by
    have h : #Jᶜ ≤ (V f : ℕ) := not_lt.1 (mt Row.val_moveToFront_lt_card_iff.1 hfJ)
    rw [card_compl, U.card_eq] at h
    have := card_le_univ J
    rw [U.card_eq] at this
    omega
  have hVmem : V ∈ linExtAt n x (k + 1) := ⟨hV, (congrArg Fin.val hVx).trans hU.2⟩
  refine ⟨V, hVmem, fun hmem => ?_⟩
  -- The switch on `(U□, □V)` with the initial mark `x`.
  set M : Finset (WithBlank α) := {Sum.inl x} with hM
  have hA := Row.legal_blankRight.2 hU.1
  have hB := Row.legal_blankLeft.2 hV
  have hS := hyp_blankRight_blankLeft (U := U) (V := V) (x := x) (by rw [hVx]; omega)
  have hfM : Sum.inl f ∉ M := by simpa [M] using hxf.ne'
  -- In the bottom row of the first trial, `f` stands to the left of `x`, so `x < f` is violated:
  -- In `U□`, the letter `f` is unmarked and has `U f - 1 = U x` unmarked letters to its left,
  -- and the trial keeps this count. If `f` stood to the right of `x` in the bottom row, the
  -- marked letter `x` would be to its left as well, and the column of `f` would be `U x + 1`,
  -- which is the column `V x + 1` of `x` in `□V`.
  have hviol : (V.blankLeft.refill M U.blankRight).Violates (Sum.inl x) (Sum.inl f) := by
    refine ⟨Sum.inl_lt_inl_iff.2 hxf, ?_⟩
    set B' := V.blankLeft.refill M U.blankRight
    have hx : B' (Sum.inl x) = (V x).succ :=
      V.blankLeft.refill_apply_of_mem U.blankRight (mem_singleton_self (Sum.inl x))
    have h1 := B'.unmarkedBefore_add_markedBefore M (Sum.inl f)
    have h2 := U.blankRight.unmarkedBefore_add_markedBefore M (Sum.inl f)
    have h3 : U.blankRight.markedBefore M (Sum.inl f) = 1 := by
      have : U x < U f := Fin.lt_def.2 (by omega)
      simp [Row.markedBefore, hM, filter_singleton, this]
    rw [Row.unmarkedBefore_refill_of_notMem _ _ hfM] at h1
    rw [h3, Row.blankRight_inl, Fin.val_castSucc] at h2
    by_contra hlt
    rcases (not_lt.1 hlt).lt_or_eq with hlt | heq
    · -- If `x` stood to the left of `f`, then `f` would be in the column of `x`.
      have h4 : B'.markedBefore M (Sum.inl f) = 1 := by
        simp [Row.markedBefore, hM, filter_singleton, hlt]
      rw [h4] at h1
      rw [hx, Fin.lt_def, Fin.val_succ, hVx] at hlt
      omega
    · exact hxf.ne (Sum.inl_injective (B'.injective heq))
  -- So `f` is forced, and it belongs to the final set of marks.
  have hfC : Sum.inl f ∈ finalMarks U.blankRight V.blankLeft M :=
    Forced.mem_finalMarks hA hB hS ⟨hfM, _, _, Or.inr hviol, Or.inr rfl⟩
  -- In the bottom row `B'` of the output, `f` keeps its column, and the letters of `J` fill the
  -- columns from it on. So the blank is not in the last column.
  set B' := (switch M (U.blankRight, V.blankLeft)).2
  have hB' : B'.Legal := legal_switch_snd hA hB M
  have hB'f : B' (Sum.inl f) = (V f).succ := switch_snd_apply_of_mem _ _ _ hfC
  have hsub : J.map Function.Embedding.inl ⊆ univ.filter fun y => B' (Sum.inl f) ≤ B' y := by
    intro y hy
    obtain ⟨w, hw, rfl⟩ := mem_map.1 hy
    have hfw : f ≤ w := by simpa [hJ] using hw
    rw [mem_filter]
    refine ⟨mem_univ _, ?_⟩
    rcases hfw.lt_or_eq with hfw | rfl
    · exact (hB'.lt (Sum.inl_lt_inl_iff.2 hfw)).le
    · exact le_rfl
  have heq := eq_of_subset_of_card_le hsub (by
    rw [B'.card_filter_ge, card_map, hB'f, Fin.val_succ]
    omega)
  have hblank : blank ∉ univ.filter fun y => B' (Sum.inl f) ≤ B' y := by
    rw [← heq]
    simp
  obtain ⟨-, hl⟩ := (mem_image_phi_iff hU hVmem).1 hmem
  exact hblank (mem_filter.2 ⟨mem_univ _, hl ▸ Fin.le_last _⟩)

/-! ### (c) ⇒ (b): exchanging `x` with a neighbor -/

omit [Fintype α] [DecidableEq α] in
/-- Exchanging `x` with an incomparable neighbor. Let `c` and `d` be adjacent positions. If in
every word with `x` in position `c` the letter in position `d` is incomparable with `x`, then
exchanging the two letters is an injection `linExtAt n x c → linExtAt n x d`. -/
theorem ncard_linExtAt_le_of_incomparable [Finite α] {c d : ℕ} (hcd : c + 1 = d ∨ d + 1 = c)
    (hd : d < n) (h : ∀ W ∈ linExtAt n x c, ∀ w, (W w : ℕ) = d → ¬w < x ∧ ¬x < w) :
    (linExtAt n x c).ncard ≤ (linExtAt n x d).ncard := by
  classical
  have := Fintype.ofFinite α
  by_cases hc : c < n
  swap
  · rw [linExtAt_eq_empty_of_le (not_lt.1 hc), Set.ncard_empty]
    exact Nat.zero_le _
  set c' : Fin n := ⟨c, hc⟩
  set d' : Fin n := ⟨d, hd⟩
  refine Set.ncard_le_ncard_of_injOn (fun W => W.trans (Equiv.swap c' d')) ?_ ?_
  · intro W hW
    set w := W.symm d'
    have hWx : W x = c' := Fin.ext hW.2
    have hWw : W w = d' := W.apply_symm_apply d'
    have hinc := h W hW w (congrArg Fin.val hWw)
    refine ⟨?_, ?_⟩
    · rcases hcd with hcd | hcd
      · -- `x` stands directly to the left of `w`.
        have := hW.1.trans_swap (a := w) (b := x) (by rw [hWw, hWx]; exact hcd) hinc.1 hinc.2
        rwa [hWx, hWw, Equiv.swap_comm] at this
      · -- `w` stands directly to the left of `x`.
        have := hW.1.trans_swap (a := x) (b := w) (by rw [hWw, hWx]; exact hcd) hinc.2 hinc.1
        rwa [hWx, hWw] at this
    · change ((Equiv.swap c' d') (W x) : ℕ) = d
      rw [hWx, Equiv.swap_apply_left]
  · intro W _ W' _ hWW
    have := congrArg (fun T => T.trans (Equiv.swap c' d')) hWW
    simpa [Equiv.trans_assoc] using this

/-! ### Theorem 5.1 -/

omit [Fintype α] [DecidableEq α] in
/-- **Theorem 5.1** (Shenfeld and van Handel). Let `1 < k < n`, and suppose that `a_k > 0`. Then
the following are equivalent:

* (a) `a_k² = a_{k-1} a_{k+1}`;
* (b) `a_{k-1} = a_k = a_{k+1}`;
* (c) in every word of `𝓔_k`, both neighbors of `x` are incomparable with `x`.

The statement is the case `k = k + 2`; see the module docstring. The proof of (a) ⇒ (c) is that
of the paper: When (c) fails, `Φ` misses a pair, so the defect is positive. -/
theorem equality_tfae [Finite α] (x : α) (k : ℕ) (hk : k + 2 < n)
    (hpos : 0 < (linExtAt n x (k + 1)).ncard) :
    [(linExtAt n x (k + 1)).ncard ^ 2 = (linExtAt n x k).ncard * (linExtAt n x (k + 2)).ncard,
      (linExtAt n x k).ncard = (linExtAt n x (k + 1)).ncard ∧
        (linExtAt n x (k + 1)).ncard = (linExtAt n x (k + 2)).ncard,
      ∀ W ∈ linExtAt n x (k + 1), ∀ w,
        ((W w : ℕ) + 1 = W x ∨ (W w : ℕ) = W x + 1) → ¬w < x ∧ ¬x < w].TFAE := by
  classical
  have := Fintype.ofFinite α
  tfae_have 3 → 2 := by
    intro h
    have hl := ncard_linExtAt_le_of_incomparable (c := k + 1) (d := k) (Or.inr rfl) (by omega)
      fun W hW w hw => h W hW w (Or.inl (by rw [hw, hW.2]))
    have hr := ncard_linExtAt_le_of_incomparable (c := k + 1) (d := k + 2) (Or.inl rfl) hk
      fun W hW w hw => h W hW w (Or.inr (by rw [hw, hW.2]))
    have hs := stanley_inequality (n := n) x k
    set a := (linExtAt n x k).ncard
    set b := (linExtAt n x (k + 1)).ncard
    set c := (linExtAt n x (k + 2)).ncard
    -- From `b ≤ a`, `b ≤ c`, `a c ≤ b²`, and `b > 0`, it follows that `a = b = c`.
    have h1 : b * c ≤ a * c := Nat.mul_le_mul_right c hl
    have h2 : b * b ≤ b * c := Nat.mul_le_mul_left b hr
    rw [sq] at hs
    have hbc : b = c := Nat.eq_of_mul_eq_mul_left hpos (le_antisymm h2 (h1.trans hs))
    have hab : a * c = b * c := le_antisymm (hs.trans h2) h1
    exact ⟨Nat.eq_of_mul_eq_mul_right (hpos.trans_le hr) hab, hbc⟩
  tfae_have 2 → 1 := by
    rintro ⟨h1, h2⟩
    rw [h1, ← h2, sq]
  tfae_have 1 → 3 := by
    intro h
    by_contra hc
    push Not at hc
    obtain ⟨W, hW, w, hnb, hcomp⟩ := hc
    -- If (c) fails, then `Φ` misses a pair.
    have hmissed : ∃ U V, (U, V) ∈ (linExtAt n x (k + 1) ×ˢ linExtAt n x (k + 1)) \
        phi x '' (linExtAt n x k ×ˢ linExtAt n x (k + 2)) := by
      have hWl := hW.1
      rcases hnb with hnb | hnb
      · -- A left neighbor that is comparable with `x` is smaller than `x`.
        have hwx : w < x := by
          by_contra hwx
          have := hWl.lt (hcomp hwx)
          rw [Fin.lt_def] at this
          omega
        obtain ⟨U, hU, hUV⟩ := exists_notMem_image_phi_of_lt_left hW hnb hwx
        exact ⟨U, W, ⟨hU, hW⟩, hUV⟩
      · -- A right neighbor that is comparable with `x` is larger than `x`.
        have hxw : x < w := by
          by_contra hxw
          have hwx : w < x := by
            by_contra hwx
            exact hxw (hcomp hwx)
          have := hWl.lt hwx
          rw [Fin.lt_def] at this
          omega
        obtain ⟨V, hV, hUV⟩ := exists_notMem_image_phi_of_gt_right hW hnb hxw
        exact ⟨W, V, ⟨hW, hV⟩, hUV⟩
    obtain ⟨U, V, hUV⟩ := hmissed
    -- So the defect is positive, and (a) fails.
    have hne : 0 < ((linExtAt n x (k + 1) ×ˢ linExtAt n x (k + 1)) \
        phi x '' (linExtAt n x k ×ˢ linExtAt n x (k + 2))).ncard :=
      (Set.ncard_pos (Set.toFinite _)).2 ⟨_, hUV⟩
    rw [ncard_missed x k, h] at hne
    omega
  tfae_finish

end StanleySwitch

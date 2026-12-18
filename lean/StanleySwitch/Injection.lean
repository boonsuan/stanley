/-
Copyright (c) 2026 Ho Boon Suan. Released under the MIT license as described in the file LICENSE.
-/
module

public import Mathlib.Data.Fintype.Sum
public import StanleySwitch.SwitchLemma
public import StanleySwitch.Padding

/-!
# The injection

This file formalizes Section 4, "The injection", of the paper
*An injection for Stanley's inequality*: the map `Φ` of Definition 4.1, Proposition 4.2 (the
switch on padded rows), Proposition 4.4 (the test for the image), and Proposition 4.5 (missed
pairs).

Here `α` is the poset `P` of the paper, with `n` elements, and `x` is the fixed element.

## Positions are numbered from `0`

A linear extension of `α` is a legal row `W : Row α n`, and `W x : Fin n` is the position of `x`
in it, **counted from `0`**. The paper counts positions from `1`. So the set
`StanleySwitch.linExtAt n x k` of linear extensions with `W x = k` is the set that the paper
calls `𝓔_{k+1}`, and the map of Theorem 1.3,

  `Φ : 𝓔_{k-1} × 𝓔_{k+1} → 𝓔_k × 𝓔_k`  for `1 < k < n`,

is here a map

  `linExtAt n x k ×ˢ linExtAt n x (k + 2) → linExtAt n x (k + 1) ×ˢ linExtAt n x (k + 1)`

for every natural number `k`. No condition on `k` is needed: The sets are empty when the
positions do not exist.

**In the comments below, `k` is always the `k` of the Lean statement**, so that the sets are
`𝓔_{k+1} × 𝓔_{k+3}` and `𝓔_{k+2} × 𝓔_{k+2}` in the notation of the paper.

## Main definitions

* `StanleySwitch.linExtAt`: the linear extensions with `x` in a given position.
* `StanleySwitch.phi`: the map `Φ` of Definition 4.1. `phi x (G, H)` is obtained by applying
  the switch with the single initial mark `x` to the pair of rows `(□G, H□)`, and erasing the
  blanks from the output.
* `StanleySwitch.phiInv`: the same with the pair of rows `(U□, □V)`. This is the computation of
  the test for the image.

## Main statements

* `StanleySwitch.switch_blankLeft_blankRight`: Proposition 4.2, the output of the switch on
  `(□G, H□)` has the form `(U□, □V)`.
* `StanleySwitch.phi_mapsTo`, `StanleySwitch.phi_injOn`: Proposition 4.2, the map `Φ` is an
  injection from `𝓔_{k+1} × 𝓔_{k+3}` to `𝓔_{k+2} × 𝓔_{k+2}`.
* `StanleySwitch.phiInv_mem_of_mem_image`, `StanleySwitch.eq_phiInv_of_phi_eq`: Proposition 4.4,
  the last sentence: the test for the image computes the preimage.
* `StanleySwitch.switch_blankRight_blankLeft_phi`: equation (4.1).
* `StanleySwitch.mem_image_phi_iff`: Proposition 4.4, the test for the image.
* `StanleySwitch.notMem_image_phi_iff`: Proposition 4.5, the missed pairs are recognized by
  their marks.

Several statements are proved for two linear extensions `G` and `H` with `G x < H x`, which is
all that the proofs use. The paper needs the case `H x = G x + 2`.
-/

@[expose] public section

open Finset

namespace StanleySwitch

variable {α : Type*} {n : ℕ} [Preorder α]

/-! ### Linear extensions with `x` in a given position -/

/-- The set of linear extensions of `α` in which `x` is in position `k`, counted from `0`. This
is the set `𝓔_{k+1}` of the paper. -/
def linExtAt (n : ℕ) (x : α) (k : ℕ) : Set (Row α n) :=
  {W | W.Legal ∧ (W x : ℕ) = k}

theorem mem_linExtAt {W : Row α n} {x : α} {k : ℕ} :
    W ∈ linExtAt n x k ↔ W.Legal ∧ (W x : ℕ) = k :=
  Iff.rfl

/-- There are no linear extensions with `x` in a position that does not exist. -/
theorem linExtAt_eq_empty_of_le {x : α} {k : ℕ} (h : n ≤ k) : linExtAt n x k = ∅ :=
  Set.eq_empty_of_forall_notMem fun W hW => by
    have := (W x).isLt
    have := hW.2
    omega

variable [Fintype α] [DecidableEq α]

/-! ### The switch on rows with a blank

The blank occurs in no relation, so it is never forced, and it is never marked unless it is an
initial mark. The column bounds of the Switch Lemma therefore apply to it. -/

section Blank

variable {A B : Row (WithBlank α) (n + 1)} {S : Finset (WithBlank α)}

/-- The blank is never marked. -/
theorem blank_notMem_finalMarks (hA : A.Legal) (hB : B.Legal) (hbS : blank ∉ S) :
    blank ∉ finalMarks A B S :=
  (run_finalMarks hA hB S).notMem_of_forall_not_lt hbS fun w => ⟨not_blank_lt w, not_lt_blank w⟩

/-- If the blank is in the last column of the bottom row, then the switch moves it to the last
column of the top row. -/
theorem switch_fst_blank (hA : A.Legal) (hB : B.Legal) (hS : ∀ s ∈ S, A s ≤ B s)
    (hbS : blank ∉ S) (h : B blank = Fin.last n) : (switch S (A, B)).1 blank = Fin.last n :=
  Fin.last_le_iff.1 <|
    h ▸ le_switch_fst_of_notMem hA hB hS (blank_notMem_finalMarks hA hB hbS)

/-- If the blank is in the first column of the top row, then the switch moves it to the first
column of the bottom row. -/
theorem switch_snd_blank (hA : A.Legal) (hB : B.Legal) (hS : ∀ s ∈ S, A s ≤ B s)
    (hbS : blank ∉ S) (h : A blank = 0) : (switch S (A, B)).2 blank = 0 :=
  Fin.le_zero_iff.1 <|
    h ▸ switch_snd_le_of_notMem hA hB hS (blank_notMem_finalMarks hA hB hbS)

end Blank

/-! ### The map `Φ` -/

/-- **Definition 4.1** (The injection `Φ`). Apply the switch of the poset `WithBlank α`, with
the single initial mark `x`, to the pair of rows `(□G, H□)`, and erase the blanks from the
output. By Proposition 4.2 (`StanleySwitch.switch_blankLeft_blankRight`), the output has the
form `(U□, □V)`, and then `phi x (G, H) = (U, V)`. -/
noncomputable def phi (x : α) (P : Row α n × Row α n) : Row α n × Row α n :=
  ((switch {Sum.inl x} (P.1.blankLeft, P.2.blankRight)).1.eraseBlank,
    (switch {Sum.inl x} (P.1.blankLeft, P.2.blankRight)).2.eraseBlank)

/-- The computation of the test for the image (Proposition 4.4): Apply the switch, with the
single initial mark `x`, to the pair of rows `(U□, □V)`, and erase the blanks from the output.
On the image of `Φ`, this is the inverse of `Φ`. -/
noncomputable def phiInv (x : α) (P : Row α n × Row α n) : Row α n × Row α n :=
  ((switch {Sum.inl x} (P.1.blankRight, P.2.blankLeft)).1.eraseBlank,
    (switch {Sum.inl x} (P.1.blankRight, P.2.blankLeft)).2.eraseBlank)

variable {G H U V : Row α n} {x : α} {k : ℕ}

/-! ### The single initial mark `x`

The switch in `phi` and `phiInv`, and in the rank inequality of Section 7, starts from the
single mark `x`. These lemmas say that the blank is not marked at the start, and that the
hypothesis (2.2) of the Switch Lemma holds. -/

omit [Preorder α] [Fintype α] [DecidableEq α] in
/-- The blank is not the initial mark `x`. -/
theorem blank_notMem_singleton : blank ∉ ({Sum.inl x} : Finset (WithBlank α)) := by
  simp

/-- The initial mark `x` is a final mark. -/
theorem inl_mem_finalMarks (A B : Row (WithBlank α) (n + 1)) :
    Sum.inl x ∈ finalMarks A B {Sum.inl x} :=
  subset_finalMarks A B _ (mem_singleton_self _)

omit [Preorder α] [Fintype α] [DecidableEq α] in
/-- The hypothesis (2.2) of the Switch Lemma for the single mark `x`: It says only that `x` is
not further to the right in the top row than in the bottom row. -/
theorem hyp_singleton {A B : Row (WithBlank α) (n + 1)} (h : A (Sum.inl x) ≤ B (Sum.inl x)) :
    ∀ s ∈ ({Sum.inl x} : Finset (WithBlank α)), A s ≤ B s := by
  intro s hs
  obtain rfl := mem_singleton.1 hs
  exact h

omit [Preorder α] [Fintype α] [DecidableEq α] in
/-- The hypothesis (2.2) of the Switch Lemma for the pair `(□G, H□)`: The letter `x` is in
column `G x + 1` of `□G` and in column `H x` of `H□`. -/
theorem hyp_blankLeft_blankRight (hx : G x < H x) :
    ∀ s ∈ ({Sum.inl x} : Finset (WithBlank α)), G.blankLeft s ≤ H.blankRight s :=
  hyp_singleton (by rwa [Row.blankLeft_inl, Row.blankRight_inl, Fin.le_def, Fin.val_succ,
    Fin.val_castSucc])

omit [Preorder α] [Fintype α] [DecidableEq α] in
/-- The hypothesis (2.2) of the Switch Lemma for the pair `(U□, □V)`: The letter `x` is in
column `U x` of `U□` and in column `V x + 1` of `□V`. -/
theorem hyp_blankRight_blankLeft (hx : (U x : ℕ) ≤ V x + 1) :
    ∀ s ∈ ({Sum.inl x} : Finset (WithBlank α)), U.blankRight s ≤ V.blankLeft s :=
  hyp_singleton (by rwa [Row.blankRight_inl, Row.blankLeft_inl, Fin.le_def, Fin.val_succ,
    Fin.val_castSucc])

/-! ### Proposition 4.2: the switch on padded rows -/

/-- **Proposition 4.2**, first statement. The output of the switch on `(□G, H□)` has the form
`(U□, □V)`, where `(U, V) = phi x (G, H)`. -/
theorem switch_blankLeft_blankRight (hG : G.Legal) (hH : H.Legal) (hx : G x < H x) :
    switch {Sum.inl x} (G.blankLeft, H.blankRight) =
      ((phi x (G, H)).1.blankRight, (phi x (G, H)).2.blankLeft) := by
  have hA := Row.legal_blankLeft.2 hG
  have hB := Row.legal_blankRight.2 hH
  have hS := hyp_blankLeft_blankRight hx
  refine Prod.ext ?_ ?_
  · exact (Row.blankRight_eraseBlank <| switch_fst_blank hA hB hS blank_notMem_singleton
      H.blankRight_blank).symm
  · exact (Row.blankLeft_eraseBlank <| switch_snd_blank hA hB hS blank_notMem_singleton
      G.blankLeft_blank).symm

theorem legal_phi_fst (hG : G.Legal) (hH : H.Legal) (x : α) : (phi x (G, H)).1.Legal :=
  (legal_switch_fst (Row.legal_blankLeft.2 hG) (Row.legal_blankRight.2 hH) _).eraseBlank

theorem legal_phi_snd (hG : G.Legal) (hH : H.Legal) (x : α) : (phi x (G, H)).2.Legal :=
  (legal_switch_snd (Row.legal_blankLeft.2 hG) (Row.legal_blankRight.2 hH) _).eraseBlank

/-- In the first word of `phi x (G, H)`, the letter `x` is one position further to the right
than in `G`. -/
theorem phi_fst_apply (hG : G.Legal) (hH : H.Legal) (hx : G x < H x) :
    ((phi x (G, H)).1 x : ℕ) = G x + 1 := by
  have h := congrArg (fun P => (P.1 (Sum.inl x) : ℕ)) (switch_blankLeft_blankRight hG hH hx)
  simp only [switch_fst_apply_of_mem _ _ _ (inl_mem_finalMarks _ _), Row.blankLeft_inl,
    Row.blankRight_inl, Fin.val_succ, Fin.val_castSucc] at h
  exact h.symm

/-- In the second word of `phi x (G, H)`, the letter `x` is one position further to the left
than in `H`. -/
theorem phi_snd_apply (hG : G.Legal) (hH : H.Legal) (hx : G x < H x) :
    ((phi x (G, H)).2 x : ℕ) + 1 = H x := by
  have h := congrArg (fun P => (P.2 (Sum.inl x) : ℕ)) (switch_blankLeft_blankRight hG hH hx)
  simp only [switch_snd_apply_of_mem _ _ _ (inl_mem_finalMarks _ _), Row.blankLeft_inl,
    Row.blankRight_inl, Fin.val_succ, Fin.val_castSucc] at h
  exact h.symm

/-- **Equation (4.1)**. The switch on `(U□, □V)` gives back `(□G, H□)` whenever
`(U, V) = phi x (G, H)`. -/
theorem switch_blankRight_blankLeft_phi (hG : G.Legal) (hH : H.Legal) (hx : G x < H x) :
    switch {Sum.inl x} ((phi x (G, H)).1.blankRight, (phi x (G, H)).2.blankLeft) =
      (G.blankLeft, H.blankRight) := by
  rw [← switch_blankLeft_blankRight hG hH hx]
  exact switch_switch (Row.legal_blankLeft.2 hG) (Row.legal_blankRight.2 hH)
    (hyp_blankLeft_blankRight hx)

/-- The pair `(G, H)` can be recovered from `phi x (G, H)`. -/
theorem phiInv_phi (hG : G.Legal) (hH : H.Legal) (hx : G x < H x) :
    phiInv x (phi x (G, H)) = (G, H) := by
  rw [phiInv, switch_blankRight_blankLeft_phi hG hH hx, Row.eraseBlank_blankLeft,
    Row.eraseBlank_blankRight]

/-- **Proposition 4.2**, in the generality in which the proof works: The map `Φ` is injective on
the pairs `(G, H)` of linear extensions in which `x` is further to the left in `G` than
in `H`. -/
theorem phi_injOn_of_lt (x : α) :
    Set.InjOn (phi x) {P : Row α n × Row α n | P.1.Legal ∧ P.2.Legal ∧ P.1 x < P.2 x} :=
  Set.LeftInvOn.injOn (f₁' := phiInv x) fun _ hP => phiInv_phi hP.1 hP.2.1 hP.2.2

/-- **Proposition 4.2**. The map `Φ` sends `𝓔_{k+1} × 𝓔_{k+3}` to `𝓔_{k+2} × 𝓔_{k+2}`. -/
theorem phi_mapsTo (x : α) (k : ℕ) :
    Set.MapsTo (phi x) (linExtAt n x k ×ˢ linExtAt n x (k + 2))
      (linExtAt n x (k + 1) ×ˢ linExtAt n x (k + 1)) := by
  rintro ⟨G, H⟩ hP
  obtain ⟨⟨hG, hGx⟩, hH, hHx⟩ :
    (G.Legal ∧ (G x : ℕ) = k) ∧ H.Legal ∧ (H x : ℕ) = k + 2 := hP
  have hx : G x < H x := Fin.lt_def.2 (by omega)
  have h1 := phi_fst_apply hG hH hx
  have h2 := phi_snd_apply hG hH hx
  exact ⟨⟨legal_phi_fst hG hH x, by omega⟩, legal_phi_snd hG hH x, by omega⟩

/-- **Proposition 4.2**. The map `Φ` is an injection on `𝓔_{k+1} × 𝓔_{k+3}`. -/
theorem phi_injOn (x : α) (k : ℕ) :
    Set.InjOn (phi x) (linExtAt n x k ×ˢ linExtAt n x (k + 2)) :=
  Set.InjOn.mono (fun P hP => by
    obtain ⟨⟨hG, hGx⟩, hH, hHx⟩ :
      (P.1.Legal ∧ (P.1 x : ℕ) = k) ∧ P.2.Legal ∧ (P.2 x : ℕ) = k + 2 := hP
    exact ⟨hG, hH, Fin.lt_def.2 (by omega)⟩) (phi_injOn_of_lt x)

/-! ### Proposition 4.4: the test for the image -/

/-- If the switch on `(U□, □V)` returns the blank to the first column of the top row and to the
last column of the bottom row, then `Φ` sends the pair `phiInv x (U, V)` to `(U, V)`. -/
theorem phi_phiInv (hU : U.Legal) (hV : V.Legal) (hx : (U x : ℕ) ≤ V x + 1)
    (h0 : (switch {Sum.inl x} (U.blankRight, V.blankLeft)).1 blank = 0)
    (hl : (switch {Sum.inl x} (U.blankRight, V.blankLeft)).2 blank = Fin.last n) :
    phi x (phiInv x (U, V)) = (U, V) := by
  have h : switch {Sum.inl x} ((phiInv x (U, V)).1.blankLeft, (phiInv x (U, V)).2.blankRight) =
      (U.blankRight, V.blankLeft) := by
    rw [phiInv, Row.blankLeft_eraseBlank h0, Row.blankRight_eraseBlank hl]
    exact switch_switch (Row.legal_blankRight.2 hU) (Row.legal_blankLeft.2 hV)
      (hyp_blankRight_blankLeft hx)
  rw [phi, h, Row.eraseBlank_blankRight, Row.eraseBlank_blankLeft]

theorem legal_phiInv_fst (hU : U.Legal) (hV : V.Legal) (x : α) : (phiInv x (U, V)).1.Legal :=
  (legal_switch_fst (Row.legal_blankRight.2 hU) (Row.legal_blankLeft.2 hV) _).eraseBlank

theorem legal_phiInv_snd (hU : U.Legal) (hV : V.Legal) (x : α) : (phiInv x (U, V)).2.Legal :=
  (legal_switch_snd (Row.legal_blankRight.2 hU) (Row.legal_blankLeft.2 hV) _).eraseBlank

/-- If the test for the image succeeds, then in the first word of `phiInv x (U, V)` the letter
`x` is one position further to the left than in `U`. -/
theorem phiInv_fst_apply
    (h0 : (switch {Sum.inl x} (U.blankRight, V.blankLeft)).1 blank = 0) :
    ((phiInv x (U, V)).1 x : ℕ) + 1 = U x := by
  have h := congrArg (fun R => (R (Sum.inl x) : ℕ)) (Row.blankLeft_eraseBlank h0)
  simp only [switch_fst_apply_of_mem _ _ _ (inl_mem_finalMarks _ _), Row.blankLeft_inl,
    Row.blankRight_inl, Fin.val_succ, Fin.val_castSucc] at h
  exact h

/-- If the test for the image succeeds, then in the second word of `phiInv x (U, V)` the letter
`x` is one position further to the right than in `V`. -/
theorem phiInv_snd_apply
    (hl : (switch {Sum.inl x} (U.blankRight, V.blankLeft)).2 blank = Fin.last n) :
    ((phiInv x (U, V)).2 x : ℕ) = V x + 1 := by
  have h := congrArg (fun R => (R (Sum.inl x) : ℕ)) (Row.blankRight_eraseBlank hl)
  simp only [switch_snd_apply_of_mem _ _ _ (inl_mem_finalMarks _ _), Row.blankLeft_inl,
    Row.blankRight_inl, Fin.val_succ, Fin.val_castSucc] at h
  exact h

/-- If the test for the image succeeds on `(U, V) ∈ 𝓔_{k+2} × 𝓔_{k+2}`, then `phiInv x (U, V)`
lies in `𝓔_{k+1} × 𝓔_{k+3}`. -/
theorem phiInv_mem_of_test (hU : U ∈ linExtAt n x (k + 1)) (hV : V ∈ linExtAt n x (k + 1))
    (h0 : (switch {Sum.inl x} (U.blankRight, V.blankLeft)).1 blank = 0)
    (hl : (switch {Sum.inl x} (U.blankRight, V.blankLeft)).2 blank = Fin.last n) :
    phiInv x (U, V) ∈ linExtAt n x k ×ˢ linExtAt n x (k + 2) := by
  have h1 := phiInv_fst_apply h0
  have h2 := phiInv_snd_apply hl
  have := hU.2
  have := hV.2
  exact ⟨⟨legal_phiInv_fst hU.1 hV.1 x, by omega⟩, legal_phiInv_snd hU.1 hV.1 x, by omega⟩

/-- **Proposition 4.4** (Test for the image). Let `(U, V) ∈ 𝓔_{k+2} × 𝓔_{k+2}`, and let
`(A', B')` be the output of the switch on `(U□, □V)` with the initial mark `x`. Then `(U, V)`
lies in the image of `Φ` if and only if the blank is in the first column of `A'` and in the last
column of `B'`. -/
theorem mem_image_phi_iff (hU : U ∈ linExtAt n x (k + 1)) (hV : V ∈ linExtAt n x (k + 1)) :
    (U, V) ∈ phi x '' (linExtAt n x k ×ˢ linExtAt n x (k + 2)) ↔
      (switch {Sum.inl x} (U.blankRight, V.blankLeft)).1 blank = 0 ∧
        (switch {Sum.inl x} (U.blankRight, V.blankLeft)).2 blank = Fin.last n := by
  constructor
  · rintro ⟨⟨G, H⟩, hP, hGH⟩
    obtain ⟨⟨hG, hGx⟩, hH, hHx⟩ :
      (G.Legal ∧ (G x : ℕ) = k) ∧ H.Legal ∧ (H x : ℕ) = k + 2 := hP
    have hx : G x < H x := Fin.lt_def.2 (by omega)
    obtain rfl : (phi x (G, H)).1 = U := congrArg Prod.fst hGH
    obtain rfl : (phi x (G, H)).2 = V := congrArg Prod.snd hGH
    rw [switch_blankRight_blankLeft_phi hG hH hx]
    exact ⟨G.blankLeft_blank, H.blankRight_blank⟩
  · rintro ⟨h0, hl⟩
    exact ⟨phiInv x (U, V), phiInv_mem_of_test hU hV h0 hl,
      phi_phiInv hU.1 hV.1 (by have := hU.2; have := hV.2; omega) h0 hl⟩

/-- **Proposition 4.4**, the last sentence, existence: If `(U, V)` lies in the image of `Φ`, then
the output of the switch on `(U□, □V)`, with the blanks erased, is a pair in
`𝓔_{k+1} × 𝓔_{k+3}` that `Φ` sends to `(U, V)`. -/
theorem phiInv_mem_of_mem_image (hU : U ∈ linExtAt n x (k + 1)) (hV : V ∈ linExtAt n x (k + 1))
    (h : (U, V) ∈ phi x '' (linExtAt n x k ×ˢ linExtAt n x (k + 2))) :
    phiInv x (U, V) ∈ linExtAt n x k ×ˢ linExtAt n x (k + 2) ∧
      phi x (phiInv x (U, V)) = (U, V) := by
  obtain ⟨h0, hl⟩ := (mem_image_phi_iff hU hV).1 h
  exact ⟨phiInv_mem_of_test hU hV h0 hl,
    phi_phiInv hU.1 hV.1 (by have := hU.2; have := hV.2; omega) h0 hl⟩

/-- **Proposition 4.4**, the last sentence, uniqueness: The pair `phiInv x (U, V)` is the only
pair in `𝓔_{k+1} × 𝓔_{k+3}` that `Φ` sends to `(U, V)`. -/
theorem eq_phiInv_of_phi_eq {P : Row α n × Row α n}
    (hP : P ∈ linExtAt n x k ×ˢ linExtAt n x (k + 2)) (h : phi x P = (U, V)) :
    P = phiInv x (U, V) := by
  obtain ⟨⟨hG, hGx⟩, hH, hHx⟩ :
    (P.1.Legal ∧ (P.1 x : ℕ) = k) ∧ P.2.Legal ∧ (P.2 x : ℕ) = k + 2 := hP
  rw [← h, phiInv_phi hG hH (Fin.lt_def.2 (by omega))]

/-! ### Proposition 4.5: missed pairs and their marks -/

section Missed

variable {m : ℕ} {U V : Row α (m + 1)}

omit [Preorder α] [Fintype α] [DecidableEq α] in
/-- The letter in the first column of `U□` is the first letter of `U`. -/
private theorem blankRight_symm_zero : U.blankRight.symm 0 = Sum.inl (U.symm 0) := by
  rw [Equiv.symm_apply_eq, Row.blankRight_inl, Equiv.apply_symm_apply]
  rfl

omit [Preorder α] [Fintype α] [DecidableEq α] in
/-- The letter in the last column of `□V` is the last letter of `V`. -/
private theorem blankLeft_symm_last :
    V.blankLeft.symm (Fin.last (m + 1)) = Sum.inl (V.symm (Fin.last m)) := by
  rw [Equiv.symm_apply_eq, Row.blankLeft_inl, Equiv.apply_symm_apply]
  rfl

/-- **Proposition 4.5** (Missed pairs). Let `(U, V) ∈ 𝓔_{k+2} × 𝓔_{k+2}`, and let `C` be the
final set of marks of the switch on `(U□, □V)` with the initial mark `x`. Then `(U, V)` is missed
by `Φ` if and only if `C` contains the first letter of `U` or the last letter of `V`. -/
theorem notMem_image_phi_iff (hU : U ∈ linExtAt (m + 1) x (k + 1))
    (hV : V ∈ linExtAt (m + 1) x (k + 1)) :
    (U, V) ∉ phi x '' (linExtAt (m + 1) x k ×ˢ linExtAt (m + 1) x (k + 2)) ↔
      Sum.inl (U.symm 0) ∈ finalMarks U.blankRight V.blankLeft {Sum.inl x} ∨
        Sum.inl (V.symm (Fin.last m)) ∈ finalMarks U.blankRight V.blankLeft {Sum.inl x} := by
  have hb : blank ∉ finalMarks U.blankRight V.blankLeft {Sum.inl x} :=
    blank_notMem_finalMarks (Row.legal_blankRight.2 hU.1) (Row.legal_blankLeft.2 hV.1)
      blank_notMem_singleton
  -- The blank is the first unmarked letter of `□V` and the last unmarked letter of `U□`. So it
  -- is entered into the first free column of the top row and into the last free column of the
  -- bottom row.
  rw [mem_image_phi_iff hU hV, switch_fst, switch_snd,
    Row.refill_eq_zero_iff _ _ hb V.blankLeft_blank,
    Row.refill_eq_last_iff _ _ hb U.blankRight_blank, blankRight_symm_zero, blankLeft_symm_last]
  tauto

end Missed

end StanleySwitch

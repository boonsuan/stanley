/-
Copyright (c) 2026 Ho Boon Suan. Released under the MIT license as described in the file LICENSE.
-/
module

public import Mathlib.Data.List.TFAE
public import Mathlib.Order.Cover
public import Mathlib.SetTheory.Cardinal.Finite
public import StanleySwitch

/-!
# An injection for Stanley's inequality: the proofs of the statements

This file proves the statements of `Challenge.lean`. It repeats the definitions of that file word
for word, and it proves each statement by translating it into the results of the library
`StanleySwitch`, where the work is done.

The tool `lake comparator`, configured by `comparator.json`, checks that the definitions and the
statements here are the same as in `Challenge.lean`, that the proofs are accepted by the kernel,
and that they use no axioms beyond `propext`, `Classical.choice`, and `Quot.sound`.

The definitions of `Challenge.lean` describe each object by its properties: for instance,
`IsTrialRow M A B T` says that `T` is the row `A_M`. The library constructs the objects instead:
`StanleySwitch.Row.refill A M B` is the row `A_M`. The lemmas in the sections "Translation" say
that the two agree.
-/

@[expose] public section

namespace StanleyInjection

variable {α : Type*}

/-! ## The switch (Section 2) -/

/-- **Definition 2.1** (Trial exchange). `IsTrialRow M A B T` says that `T` is the row `A_M` of
the trial exchange of the pair of rows `(A, B)` with marks `M`: Every marked letter is in the
same column in `T` as in `A`, and the unmarked letters stand in `T` in the order in which they
stand in `B`.

Since `T` is a bijection, its unmarked letters then fill the free columns of `A`, from left to
right, with the unmarked subword of `B`; this is the definition in the paper. The row `B_M` is
the row `T` with `IsTrialRow M B A T`. -/
def IsTrialRow {n : ℕ} (M : Finset α) (A B T : α ≃ Fin n) : Prop :=
  (∀ e ∈ M, T e = A e) ∧ ∀ z ∉ M, ∀ w ∉ M, (T z < T w ↔ B z < B w)

/-- **Definition 2.3** (The switch). `Run A B M C` says that a run of the switch on the pair of
rows `(A, B)` that has arrived at the set of marks `M` can end with the final set of marks `C`.
A run with initial marks `S` starts at `M = S`; the switch of the paper has one initial mark `x`,
which is the case `S = {x}`. Each constructor is one step of the procedure:

1. `stop`: The trial exchange `(A_M, B_M)` consists of two legal rows. The run stops, and `M` is
   the final set of marks.
2. `mark`: A relation `u < v` is violated in `A_M` or in `B_M`, that is, `v` stands to the left
   of `u` there. The run adds the unmarked one of the two letters to `M`, and continues. -/
inductive Run [DecidableEq α] [PartialOrder α] {n : ℕ} (A B : α ≃ Fin n) :
    Finset α → Finset α → Prop
  /-- Step 2 of Definition 2.3: If both rows of the trial exchange are legal, stop. -/
  | stop {M : Finset α} {A' B' : α ≃ Fin n} :
      IsTrialRow M A B A' → IsTrialRow M B A B' → StrictMono A' → StrictMono B' → Run A B M M
  /-- Step 3 of Definition 2.3: Mark the unmarked letter `f` of a violated relation `u < v`. -/
  | mark {M C : Finset α} {A' B' : α ≃ Fin n} {u v f : α} :
      IsTrialRow M A B A' → IsTrialRow M B A B' → u < v → (A' v < A' u ∨ B' v < B' u) →
      (f = u ∨ f = v) → f ∉ M → Run A B (insert f M) C → Run A B M C

/-- **Definition 2.3**, the output. `IsSwitchOutput S A B C A' B'` says that some run of the
switch on `(A, B)` with initial marks `S` ends with the final set of marks `C` and the output
`(A', B') = (A_C, B_C)`. -/
def IsSwitchOutput [DecidableEq α] [PartialOrder α] {n : ℕ} (S : Finset α) (A B : α ≃ Fin n)
    (C : Finset α) (A' B' : α ≃ Fin n) : Prop :=
  Run A B S C ∧ IsTrialRow C A B A' ∧ IsTrialRow C B A B'

/-! ### Translation: the switch -/

section Translation

variable [Fintype α] [DecidableEq α] [PartialOrder α] {n : ℕ}

omit [PartialOrder α] in
/-- `IsTrialRow M A B T` says that `T` is the row `A.refill M B` of the library. -/
theorem isTrialRow_iff {M : Finset α} {A B T : α ≃ Fin n} :
    IsTrialRow M A B T ↔ T = StanleySwitch.Row.refill A M B :=
  (StanleySwitch.Row.eq_refill_iff A B).symm

/-- The runs of `Run` are the runs `StanleySwitch.Run` of the library. -/
theorem run_iff {A B : α ≃ Fin n} {M C : Finset α} : Run A B M C ↔ StanleySwitch.Run A B M C := by
  constructor
  · intro h
    induction h with
    | stop h₁ h₂ hA' hB' =>
      rw [isTrialRow_iff] at h₁ h₂
      subst h₁ h₂
      exact .stop hA' hB'
    | mark h₁ h₂ huv hviol hf hfM _ ih =>
      rw [isTrialRow_iff] at h₁ h₂
      subst h₁ h₂
      exact .mark ⟨hfM, _, _, hviol.imp (fun h => ⟨huv, h⟩) (fun h => ⟨huv, h⟩), hf⟩ ih
  · intro h
    induction h with
    | stop hA' hB' => exact .stop (isTrialRow_iff.2 rfl) (isTrialRow_iff.2 rfl) hA' hB'
    | mark hf _ ih =>
      obtain ⟨hfM, u, v, huv, hfuv⟩ := hf
      exact .mark (isTrialRow_iff.2 rfl) (isTrialRow_iff.2 rfl) huv.lt
        (huv.imp And.right And.right) hfuv hfM ih

/-- Under the hypotheses of the Switch Lemma, the output of the switch is the output
`StanleySwitch.switch S (A, B)` of the library, with the final set of marks
`StanleySwitch.finalMarks A B S`. -/
theorem isSwitchOutput_iff {S C : Finset α} {A B A' B' : α ≃ Fin n} (hA : StrictMono A)
    (hB : StrictMono B) (hS : ∀ s ∈ S, A s ≤ B s) :
    IsSwitchOutput S A B C A' B' ↔
      C = StanleySwitch.finalMarks A B S ∧ (A', B') = StanleySwitch.switch S (A, B) := by
  rw [IsSwitchOutput, run_iff, StanleySwitch.run_iff_eq_finalMarks hA hB hS, isTrialRow_iff,
    isTrialRow_iff, Prod.ext_iff, StanleySwitch.switch_fst, StanleySwitch.switch_snd]
  constructor
  · rintro ⟨rfl, h₁, h₂⟩
    exact ⟨rfl, h₁, h₂⟩
  · rintro ⟨rfl, h₁, h₂⟩
    exact ⟨rfl, h₁, h₂⟩

end Translation

/-- **Theorem 2.5** (Switch Lemma). Let `(A, B)` be a pair of legal rows, and let `S` be a set of
letters with `A(s) ≤ B(s)` for every `s ∈ S` (the hypothesis (2.2)). Then the switch with initial
marks `S` has an output `(A', B')` with a final set of marks `C`, and:

* (a) It is well defined: Every run has the same final set of marks `C` and the same output
  `(A', B')`, which is a pair of legal rows.
* (b) Marked letters keep their columns: `A'(e) = A(e)` and `B'(e) = B(e)` for every `e ∈ C`.
  In particular, `(A', B')` satisfies the hypothesis (2.2) again.
* (c) It is an involution: The switch with initial marks `S`, applied to `(A', B')`, has the
  output `(A, B)` and the final set of marks `C`. (By (a), applied to `(A', B')`, this is the
  only output.)
* (d) Unmarked letters obey column bounds: `A'(z) ≥ B(z)` and `B'(z) ≤ A(z)` for every `z ∉ C`.

The paper states the lemma for one initial mark `x`, with the hypothesis `A(x) ≤ B(x)`. That is
the case `S = {x}` of the statement below, which allows any set `S` of initial marks. -/
theorem switch_lemma [DecidableEq α] [PartialOrder α] {n : ℕ} {A B : α ≃ Fin n}
    {S : Finset α} (hA : StrictMono A) (hB : StrictMono B) (hS : ∀ s ∈ S, A s ≤ B s) :
    ∃ (C : Finset α) (A' B' : α ≃ Fin n), IsSwitchOutput S A B C A' B' ∧
      -- (a)
      (∀ C₂ A₂ B₂, IsSwitchOutput S A B C₂ A₂ B₂ → C₂ = C ∧ A₂ = A' ∧ B₂ = B') ∧
      StrictMono A' ∧ StrictMono B' ∧
      -- (b)
      (∀ e ∈ C, A' e = A e ∧ B' e = B e) ∧ (∀ s ∈ S, A' s ≤ B' s) ∧
      -- (c)
      IsSwitchOutput S A' B' C A B ∧
      -- (d)
      ∀ z ∉ C, B z ≤ A' z ∧ B' z ≤ A z := by
  let : Fintype α := Fintype.ofEquiv (Fin n) A.symm
  have hA' := StanleySwitch.legal_switch_fst hA hB S
  have hB' := StanleySwitch.legal_switch_snd hA hB S
  have hS' : ∀ s ∈ S, (StanleySwitch.switch S (A, B)).1 s ≤ (StanleySwitch.switch S (A, B)).2 s :=
    fun s hs => StanleySwitch.switch_fst_le_switch_snd hS hs
  refine ⟨StanleySwitch.finalMarks A B S, (StanleySwitch.switch S (A, B)).1,
    (StanleySwitch.switch S (A, B)).2, (isSwitchOutput_iff hA hB hS).2 ⟨rfl, rfl⟩,
    fun C₂ A₂ B₂ h => ?_, hA', hB',
    fun e he => ⟨StanleySwitch.switch_fst_apply_of_mem S A B he,
      StanleySwitch.switch_snd_apply_of_mem S A B he⟩, hS',
    (isSwitchOutput_iff hA' hB' hS').2
      ⟨(StanleySwitch.finalMarks_switch hA hB hS).symm,
        (StanleySwitch.switch_switch hA hB hS).symm⟩,
    fun z hz => ⟨StanleySwitch.le_switch_fst_of_notMem hA hB hS hz,
      StanleySwitch.switch_snd_le_of_notMem hA hB hS hz⟩⟩
  obtain ⟨rfl, hAB⟩ := (isSwitchOutput_iff hA hB hS).1 h
  exact ⟨rfl, congrArg Prod.fst hAB, congrArg Prod.snd hAB⟩

/-! ## The injection (Section 4) -/

/-- The row `□W` of Section 4.1: `IsBlankLeft W R` says that `R` is the row `W` with a blank in
front. The blank is in column `0`, and every letter is one column further to the right than
in `W`. -/
def IsBlankLeft {n : ℕ} (W : α ≃ Fin n) (R : α ⊕ Unit ≃ Fin (n + 1)) : Prop :=
  R (Sum.inr ()) = 0 ∧ ∀ v, R (Sum.inl v) = (W v).succ

/-- The row `W□` of Section 4.1: `IsBlankRight W R` says that `R` is the row `W` followed by a
blank. The blank is in the last column, and every letter is in the same column as in `W`. -/
def IsBlankRight {n : ℕ} (W : α ≃ Fin n) (R : α ⊕ Unit ≃ Fin (n + 1)) : Prop :=
  R (Sum.inr ()) = Fin.last n ∧ ∀ v, R (Sum.inl v) = (W v).castSucc

/-- The set `𝓔_k` of Section 1.3: the linear extensions of `α` in which `x` is in position `k`,
**counted from `1`**, as in the paper. -/
def linExt [Fintype α] [PartialOrder α] (x : α) (k : ℕ) : Set (α ≃ Fin (Fintype.card α)) :=
  {W | StrictMono W ∧ (W x : ℕ) + 1 = k}

/-- **Definition 4.1** (The injection `Φ`). `IsPhi x G H U V` says that `Φ(G, H) = (U, V)`:
The switch with the single initial mark `x`, applied to the pair of rows `(□G, H□)`, has the
output `(U□, □V)`.

That the output always has this form, and that `(U, V)` is unique, is part of
`phi_exists_unique`. -/
def IsPhi [Fintype α] [DecidableEq α] [PartialOrder α] (x : α)
    (G H U V : α ≃ Fin (Fintype.card α)) : Prop :=
  ∃ (A B A' B' : α ⊕ Unit ≃ Fin (Fintype.card α + 1)) (C : Finset (α ⊕ Unit)),
    IsBlankLeft G A ∧ IsBlankRight H B ∧ IsSwitchOutput {Sum.inl x} A B C A' B' ∧
      IsBlankRight U A' ∧ IsBlankLeft V B'

/-! ### Translation: the injection -/

section Translation

variable [Fintype α] [DecidableEq α] [PartialOrder α]

omit [Fintype α] [DecidableEq α] [PartialOrder α] in
/-- `IsBlankLeft W R` says that `R` is the row `W.blankLeft` of the library. -/
theorem isBlankLeft_iff {n : ℕ} {W : α ≃ Fin n} {R : α ⊕ Unit ≃ Fin (n + 1)} :
    IsBlankLeft W R ↔ R = StanleySwitch.Row.blankLeft W := by
  constructor
  · rintro ⟨h₀, h₁⟩
    refine Equiv.ext fun a => ?_
    rcases a with v | ⟨⟩
    · exact h₁ v
    · exact h₀
  · rintro rfl
    exact ⟨rfl, fun _ => rfl⟩

omit [Fintype α] [DecidableEq α] [PartialOrder α] in
/-- `IsBlankRight W R` says that `R` is the row `W.blankRight` of the library. -/
theorem isBlankRight_iff {n : ℕ} {W : α ≃ Fin n} {R : α ⊕ Unit ≃ Fin (n + 1)} :
    IsBlankRight W R ↔ R = StanleySwitch.Row.blankRight W := by
  constructor
  · rintro ⟨h₀, h₁⟩
    refine Equiv.ext fun a => ?_
    rcases a with v | ⟨⟩
    · exact h₁ v
    · exact h₀
  · rintro rfl
    exact ⟨rfl, fun _ => rfl⟩

omit [DecidableEq α] in
/-- The set `𝓔_{j+1}`, with positions counted from `1`, is the set `linExtAt _ x j` of the
library, with positions counted from `0`. -/
theorem linExt_succ (x : α) (j : ℕ) :
    linExt x (j + 1) = StanleySwitch.linExtAt (Fintype.card α) x j := by
  ext W
  exact ⟨fun h => ⟨h.1, by have := h.2; omega⟩, fun h => ⟨h.1, by have := h.2; omega⟩⟩

omit [DecidableEq α] in
theorem linExt_zero (x : α) : linExt x 0 = ∅ := by
  ext W
  exact ⟨fun h => absurd h.2 (Nat.succ_ne_zero _), fun h => h.elim⟩

/-- `IsPhi x G H U V` says that `StanleySwitch.phi x (G, H) = (U, V)`. -/
theorem isPhi_iff {x : α} {G H U V : α ≃ Fin (Fintype.card α)} (hG : StrictMono G)
    (hH : StrictMono H) (hx : G x < H x) :
    IsPhi x G H U V ↔ StanleySwitch.phi x (G, H) = (U, V) := by
  have hA := StanleySwitch.Row.legal_blankLeft.2 hG
  have hB := StanleySwitch.Row.legal_blankRight.2 hH
  have hS := StanleySwitch.hyp_blankLeft_blankRight hx
  have hsw := StanleySwitch.switch_blankLeft_blankRight hG hH hx
  constructor
  · rintro ⟨A, B, A', B', C, hA₀, hB₀, hout, hU, hV⟩
    rw [isBlankLeft_iff] at hA₀ hV
    rw [isBlankRight_iff] at hB₀ hU
    subst hA₀ hB₀ hU hV
    obtain ⟨-, h⟩ := (isSwitchOutput_iff hA hB hS).1 hout
    rw [hsw, Prod.mk.injEq] at h
    exact Prod.ext (StanleySwitch.Row.blankRight_injective h.1).symm
      (StanleySwitch.Row.blankLeft_injective h.2).symm
  · intro h
    refine ⟨_, _, StanleySwitch.Row.blankRight U, StanleySwitch.Row.blankLeft V,
      StanleySwitch.finalMarks (StanleySwitch.Row.blankLeft G) (StanleySwitch.Row.blankRight H)
        {Sum.inl x}, isBlankLeft_iff.2 rfl, isBlankRight_iff.2 rfl,
      (isSwitchOutput_iff hA hB hS).2 ⟨rfl, ?_⟩, isBlankRight_iff.2 rfl, isBlankLeft_iff.2 rfl⟩
    rw [hsw, h]

/-- In positions counted from `1`, the pairs in `𝓔_{j+1} × 𝓔_{j+3}` that `Φ` sends to `(U, V)`
are those of the image of `StanleySwitch.phi` in the library. -/
theorem exists_isPhi_iff {x : α} {U V : α ≃ Fin (Fintype.card α)} (j : ℕ) :
    (∃ G ∈ linExt x (j + 1), ∃ H ∈ linExt x (j + 1 + 2), IsPhi x G H U V) ↔
      (U, V) ∈ StanleySwitch.phi x ''
        (StanleySwitch.linExtAt (Fintype.card α) x j ×ˢ
          StanleySwitch.linExtAt (Fintype.card α) x (j + 2)) := by
  rw [linExt_succ, show j + 1 + 2 = j + 2 + 1 from rfl, linExt_succ]
  constructor
  · rintro ⟨G, hG, H, hH, h⟩
    have hx : G x < H x := Fin.lt_def.2 (by have := hG.2; have := hH.2; omega)
    exact ⟨(G, H), ⟨hG, hH⟩, (isPhi_iff hG.1 hH.1 hx).1 h⟩
  · rintro ⟨⟨G, H⟩, hGH, h⟩
    obtain ⟨hG, hH⟩ : G ∈ StanleySwitch.linExtAt (Fintype.card α) x j ∧
      H ∈ StanleySwitch.linExtAt (Fintype.card α) x (j + 2) := hGH
    have hx : G x < H x := Fin.lt_def.2 (by have := hG.2; have := hH.2; omega)
    exact ⟨G, hG, H, hH, (isPhi_iff hG.1 hH.1 hx).2 h⟩

/-- Proposition 4.5 of the library, for a number of columns that is not yet known to be
positive. -/
theorem notMem_image_phi_iff' {n : ℕ} {x : α} {j : ℕ} {U V : α ≃ Fin n}
    (hU : U ∈ StanleySwitch.linExtAt n x (j + 1)) (hV : V ∈ StanleySwitch.linExtAt n x (j + 1)) :
    (U, V) ∉ StanleySwitch.phi x ''
        (StanleySwitch.linExtAt n x j ×ˢ StanleySwitch.linExtAt n x (j + 2)) ↔
      (∃ y, (U y : ℕ) = 0 ∧ Sum.inl y ∈ StanleySwitch.finalMarks
          (StanleySwitch.Row.blankRight U) (StanleySwitch.Row.blankLeft V) {Sum.inl x}) ∨
        ∃ y, (V y : ℕ) + 1 = n ∧ Sum.inl y ∈ StanleySwitch.finalMarks
          (StanleySwitch.Row.blankRight U) (StanleySwitch.Row.blankLeft V) {Sum.inl x} := by
  cases n with
  | zero => exact (U x).elim0
  | succ m =>
    rw [StanleySwitch.notMem_image_phi_iff hU hV]
    refine or_congr ⟨fun h => ⟨U.symm 0, by simp, h⟩, ?_⟩
      ⟨fun h => ⟨V.symm (Fin.last m), by simp, h⟩, ?_⟩
    · rintro ⟨y, hy, h⟩
      obtain rfl : y = U.symm 0 := U.eq_symm_apply.2 (Fin.ext hy)
      exact h
    · rintro ⟨y, hy, h⟩
      obtain rfl : y = V.symm (Fin.last m) := V.eq_symm_apply.2 (Fin.ext (by simp; omega))
      exact h

end Translation

/-- **Theorem 1.3** and **Proposition 4.2**, first part: `Φ` is a well-defined map from
`𝓔_{k-1} × 𝓔_{k+1}` to `𝓔_k × 𝓔_k`. For every `(G, H) ∈ 𝓔_{k-1} × 𝓔_{k+1}` there is exactly one
pair `(U, V)` with `Φ(G, H) = (U, V)`, and it lies in `𝓔_k × 𝓔_k`. -/
theorem phi_exists_unique [Fintype α] [DecidableEq α] [PartialOrder α] (x : α) {k : ℕ}
    {G H : α ≃ Fin (Fintype.card α)} (hG : G ∈ linExt x (k - 1)) (hH : H ∈ linExt x (k + 1)) :
    ∃ U V, IsPhi x G H U V ∧ U ∈ linExt x k ∧ V ∈ linExt x k ∧
      ∀ U' V', IsPhi x G H U' V' → U' = U ∧ V' = V := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by have := hG.2; omega⟩
  rw [show j + 2 - 1 = j + 1 from rfl, linExt_succ] at hG
  rw [linExt_succ] at hH
  have hx : G x < H x := Fin.lt_def.2 (by have := hG.2; have := hH.2; omega)
  obtain ⟨hU, hV⟩ := StanleySwitch.phi_mapsTo x j (show (G, H) ∈ _ from ⟨hG, hH⟩)
  refine ⟨(StanleySwitch.phi x (G, H)).1, (StanleySwitch.phi x (G, H)).2,
    (isPhi_iff hG.1 hH.1 hx).2 rfl, ?_, ?_, fun U' V' h => ?_⟩
  · rw [linExt_succ]
    exact hU
  · rw [linExt_succ]
    exact hV
  · have hUV := (isPhi_iff hG.1 hH.1 hx).1 h
    exact ⟨(congrArg Prod.fst hUV).symm, (congrArg Prod.snd hUV).symm⟩

/-- **Theorem 1.3** and **Proposition 4.2**, second part: `Φ` is injective on
`𝓔_{k-1} × 𝓔_{k+1}`. -/
theorem phi_injective [Fintype α] [DecidableEq α] [PartialOrder α] (x : α) {k : ℕ}
    {G H G' H' U V : α ≃ Fin (Fintype.card α)}
    (hG : G ∈ linExt x (k - 1)) (hH : H ∈ linExt x (k + 1))
    (hG' : G' ∈ linExt x (k - 1)) (hH' : H' ∈ linExt x (k + 1))
    (h : IsPhi x G H U V) (h' : IsPhi x G' H' U V) : G = G' ∧ H = H' := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by have := hG.2; omega⟩
  rw [show j + 2 - 1 = j + 1 from rfl, linExt_succ] at hG hG'
  rw [linExt_succ] at hH hH'
  have hx : G x < H x := Fin.lt_def.2 (by have := hG.2; have := hH.2; omega)
  have hx' : G' x < H' x := Fin.lt_def.2 (by have := hG'.2; have := hH'.2; omega)
  have := StanleySwitch.phi_injOn x j (show (G, H) ∈ _ from ⟨hG, hH⟩)
    (show (G', H') ∈ _ from ⟨hG', hH'⟩)
    (((isPhi_iff hG.1 hH.1 hx).1 h).trans ((isPhi_iff hG'.1 hH'.1 hx').1 h').symm)
  exact Prod.ext_iff.1 this

/-- **Proposition 4.4** (Test for the image). Let `(U, V) ∈ 𝓔_k × 𝓔_k`, and let `(A', B')` be
an output, with final set of marks `C`, of the switch with the single initial mark `x` on the
pair of rows `(U□, □V)`. (By `switch_lemma`, there is exactly one.) Then `(U, V)` lies in the
image of `Φ` if and only if the blank is in the first column of `A'` and in the last column
of `B'`. In that case, `(A', B') = (□G, H□)` for every preimage `(G, H)` of `(U, V)`. -/
theorem image_test [Fintype α] [DecidableEq α] [PartialOrder α] (x : α) {k : ℕ}
    {U V : α ≃ Fin (Fintype.card α)} (hU : U ∈ linExt x k) (hV : V ∈ linExt x k)
    {A B A' B' : α ⊕ Unit ≃ Fin (Fintype.card α + 1)} {C : Finset (α ⊕ Unit)}
    (hA : IsBlankRight U A) (hB : IsBlankLeft V B) (hC : IsSwitchOutput {Sum.inl x} A B C A' B') :
    ((∃ G ∈ linExt x (k - 1), ∃ H ∈ linExt x (k + 1), IsPhi x G H U V) ↔
        A' (Sum.inr ()) = 0 ∧ B' (Sum.inr ()) = Fin.last (Fintype.card α)) ∧
      ∀ G ∈ linExt x (k - 1), ∀ H ∈ linExt x (k + 1), IsPhi x G H U V →
        IsBlankLeft G A' ∧ IsBlankRight H B' := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by have := hU.2; omega⟩
  rw [linExt_succ] at hU hV
  rw [isBlankRight_iff] at hA
  rw [isBlankLeft_iff] at hB
  subst hA hB
  have hA := StanleySwitch.Row.legal_blankRight.2 hU.1
  have hB := StanleySwitch.Row.legal_blankLeft.2 hV.1
  have hS := StanleySwitch.hyp_blankRight_blankLeft (U := U) (V := V) (x := x)
    (by have := hU.2; have := hV.2; omega)
  obtain ⟨rfl, hout⟩ := (isSwitchOutput_iff hA hB hS).1 hC
  rw [Prod.ext_iff] at hout
  obtain ⟨rfl, rfl⟩ := hout
  rw [show j + 1 - 1 = j from rfl]
  cases j with
  | zero =>
    rw [linExt_zero]
    refine ⟨⟨fun ⟨G, hG, _⟩ => hG.elim, fun ⟨h₀, _⟩ => ?_⟩, fun G hG => hG.elim⟩
    have := StanleySwitch.phiInv_fst_apply h₀
    have := hU.2
    omega
  | succ j =>
    rw [exists_isPhi_iff, StanleySwitch.mem_image_phi_iff hU hV]
    refine ⟨Iff.rfl, fun G hG H hH h => ?_⟩
    rw [linExt_succ] at hG
    rw [show j + 1 + 1 = j + 2 from rfl, linExt_succ] at hH
    have hx : G x < H x := Fin.lt_def.2 (by have := hG.2; have := hH.2; omega)
    have hsw := StanleySwitch.switch_blankRight_blankLeft_phi hG.1 hH.1 hx
    rw [(isPhi_iff hG.1 hH.1 hx).1 h] at hsw
    rw [hsw]
    exact ⟨isBlankLeft_iff.2 rfl, isBlankRight_iff.2 rfl⟩

/-- **Proposition 4.5** (Missed pairs). With the notation of `image_test`, the pair `(U, V)` is
missed by `Φ`, that is, it does not lie in the image of `Φ`, if and only if the final set of
marks `C` contains the first letter of `U` or the last letter of `V`. -/
theorem missed_iff [Fintype α] [DecidableEq α] [PartialOrder α] (x : α) {k : ℕ}
    {U V : α ≃ Fin (Fintype.card α)} (hU : U ∈ linExt x k) (hV : V ∈ linExt x k)
    {A B A' B' : α ⊕ Unit ≃ Fin (Fintype.card α + 1)} {C : Finset (α ⊕ Unit)}
    (hA : IsBlankRight U A) (hB : IsBlankLeft V B) (hC : IsSwitchOutput {Sum.inl x} A B C A' B') :
    (¬∃ G ∈ linExt x (k - 1), ∃ H ∈ linExt x (k + 1), IsPhi x G H U V) ↔
      (∃ y, (U y : ℕ) = 0 ∧ Sum.inl y ∈ C) ∨
        ∃ y, (V y : ℕ) + 1 = Fintype.card α ∧ Sum.inl y ∈ C := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by have := hU.2; omega⟩
  rw [linExt_succ] at hU hV
  rw [isBlankRight_iff] at hA
  rw [isBlankLeft_iff] at hB
  subst hA hB
  have hA := StanleySwitch.Row.legal_blankRight.2 hU.1
  have hB := StanleySwitch.Row.legal_blankLeft.2 hV.1
  have hS := StanleySwitch.hyp_blankRight_blankLeft (U := U) (V := V) (x := x)
    (by have := hU.2; have := hV.2; omega)
  obtain ⟨rfl, hout⟩ := (isSwitchOutput_iff hA hB hS).1 hC
  rw [Prod.ext_iff] at hout
  obtain ⟨rfl, rfl⟩ := hout
  rw [show j + 1 - 1 = j from rfl]
  cases j with
  | zero =>
    rw [linExt_zero]
    refine ⟨fun _ => Or.inl ⟨x, hU.2, StanleySwitch.subset_finalMarks _ _ _ ?_⟩,
      fun _ ⟨G, hG, _⟩ => hG.elim⟩
    exact Finset.mem_singleton_self _
  | succ j =>
    rw [exists_isPhi_iff]
    exact notMem_image_phi_iff' hU hV

/-- **The defect counts the missed pairs** (Section 1.4). The number of pairs in `𝓔_k × 𝓔_k`
that do not lie in the image of `Φ` is the defect `a_k² - a_{k-1} a_{k+1}` of Stanley's
inequality, where `a_k` is the number of elements of `𝓔_k`. -/
theorem defect_eq_card_missed [Fintype α] [DecidableEq α] [PartialOrder α] (x : α) (k : ℕ) :
    Nat.card {P : (α ≃ Fin (Fintype.card α)) × (α ≃ Fin (Fintype.card α)) //
        P.1 ∈ linExt x k ∧ P.2 ∈ linExt x k ∧
          ¬∃ G ∈ linExt x (k - 1), ∃ H ∈ linExt x (k + 1), IsPhi x G H P.1 P.2} =
      Nat.card (linExt x k) ^ 2 - Nat.card (linExt x (k - 1)) * Nat.card (linExt x (k + 1)) := by
  rcases k with _ | _ | j
  · rw [linExt_zero]
    simp
  · have h₀ : Nat.card (∅ : Set (α ≃ Fin (Fintype.card α))) = 0 := by simp
    rw [show 0 + 1 - 1 = 0 from rfl, linExt_zero, h₀, zero_mul, Nat.sub_zero, sq, ← Nat.card_prod]
    exact Nat.card_congr
      { toFun P := (⟨P.val.1, P.property.1⟩, ⟨P.val.2, P.property.2.1⟩)
        invFun P := ⟨(P.1.val, P.2.val), P.1.property, P.2.property, fun ⟨_, hG, _⟩ => hG⟩
        left_inv _ := rfl
        right_inv _ := rfl }
  · rw [show j + 1 + 1 - 1 = j + 1 from rfl, show j + 1 + 1 + 1 = j + 2 + 1 from rfl,
      linExt_succ, linExt_succ, linExt_succ, Nat.card_coe_set_eq, Nat.card_coe_set_eq,
      Nat.card_coe_set_eq, ← StanleySwitch.ncard_missed x j, ← Nat.card_coe_set_eq]
    refine Nat.card_congr (Equiv.subtypeEquivRight fun P => ?_)
    have := exists_isPhi_iff (x := x) (U := P.1) (V := P.2) j
    simp only [linExt_succ] at this
    rw [this, Prod.mk.eta, Set.mem_sdiff, Set.mem_prod, and_assoc]

/-! ## The cases of equality (Section 5) -/

section Translation

variable [Fintype α] [PartialOrder α]

/-- The number `a_{j+1}` of linear extensions with `x` in position `j + 1`, counted from `1`, is
the number of elements of `linExtAt _ x j` in the library. -/
theorem card_linExt_succ (x : α) (j : ℕ) :
    Nat.card (linExt x (j + 1)) = (StanleySwitch.linExtAt (Fintype.card α) x j).ncard := by
  rw [linExt_succ, Nat.card_coe_set_eq]

end Translation

/-- **Theorem 5.1** (Shenfeld and van Handel). Let `1 < k < n`, where `n` is the number of
elements of `α`, and suppose that `a_k > 0`. Then the following conditions are equivalent.

* (a) `a_k² = a_{k-1} a_{k+1}`.
* (b) `a_{k-1} = a_k = a_{k+1}`.
* (c) In every word of `𝓔_k`, both neighbors of `x` are incomparable with `x`. The neighbors are
  the letters directly to the left and to the right of `x`. -/
theorem equality_cases [Fintype α] [PartialOrder α] (x : α) {k : ℕ} (hk : 1 < k)
    (hkn : k < Fintype.card α) (hpos : 0 < Nat.card (linExt x k)) :
    [Nat.card (linExt x k) ^ 2 = Nat.card (linExt x (k - 1)) * Nat.card (linExt x (k + 1)),
      Nat.card (linExt x (k - 1)) = Nat.card (linExt x k) ∧
        Nat.card (linExt x k) = Nat.card (linExt x (k + 1)),
      ∀ W ∈ linExt x k, ∀ w, ((W w : ℕ) + 1 = W x ∨ (W w : ℕ) = W x + 1) →
        ¬w < x ∧ ¬x < w].TFAE := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
  have e : linExt x (j + 2) = StanleySwitch.linExtAt (Fintype.card α) x (j + 1) :=
    linExt_succ x (j + 1)
  have c₀ : Nat.card (linExt x (j + 2 - 1)) =
      (StanleySwitch.linExtAt (Fintype.card α) x j).ncard := card_linExt_succ x j
  have c₁ : Nat.card (linExt x (j + 2)) =
      (StanleySwitch.linExtAt (Fintype.card α) x (j + 1)).ncard := card_linExt_succ x (j + 1)
  have c₂ : Nat.card (linExt x (j + 2 + 1)) =
      (StanleySwitch.linExtAt (Fintype.card α) x (j + 2)).ncard := card_linExt_succ x (j + 2)
  rw [c₁] at hpos
  rw [c₀, c₁, c₂, e]
  exact StanleySwitch.equality_tfae x j (by omega) hpos

/-! ## Which pairs are missed (Section 6) -/

/-- The set `L_{uv}` of Section 6, for two words `U` and `V`: the letters that are to the left of
`v` in `U` and to the right of `u` in `V`. -/
def lSet [Fintype α] {n : ℕ} (U V : α ≃ Fin n) (u v : α) : Finset α :=
  {z | U z < U v ∧ V u < V z}

/-- The set `R_{uv}` of Section 6, for two words `U` and `V`: the letters that are to the right
of `v` in `U` and to the left of `u` in `V`. -/
def rSet [Fintype α] {n : ℕ} (U V : α ≃ Fin n) (u v : α) : Finset α :=
  {z | U v < U z ∧ V z < V u}

/-- **Definition 6.1** (Admissible sets). A set `F` of letters that does not contain `x` is
*admissible* if every relation `u < v` that `F` *splits*, that is, of whose two letters `F`
contains exactly one, satisfies `|F ∩ L_{uv}| > |R_{uv}|`. -/
def IsAdmissible [Fintype α] [DecidableEq α] [PartialOrder α] {n : ℕ} (U V : α ≃ Fin n)
    (x : α) (F : Finset α) : Prop :=
  x ∉ F ∧ ∀ u v, u < v → (u ∈ F ↔ v ∉ F) → (rSet U V u v).card < (F ∩ lSet U V u v).card

/-! ### Translation: which pairs are missed -/

section Translation

variable [Fintype α] [DecidableEq α] [PartialOrder α]

omit [Fintype α] [PartialOrder α] [DecidableEq α] in
/-- The first letter of a word `U` is the letter `y` with `U y = 0`. -/
theorem forall_first_iff {m : ℕ} {U : α ≃ Fin (m + 1)} {F : Finset α} :
    (∀ y, (U y : ℕ) = 0 → y ∈ F) ↔ U.symm 0 ∈ F :=
  ⟨fun h => h _ (by simp), fun h y hy => by
    obtain rfl : y = U.symm 0 := U.eq_symm_apply.2 (Fin.ext hy)
    exact h⟩

omit [Fintype α] [PartialOrder α] [DecidableEq α] in
/-- The last letter of a word `V` is the letter `y` with `V y + 1 = m + 1`. -/
theorem forall_last_iff {m : ℕ} {V : α ≃ Fin (m + 1)} {F : Finset α} :
    (∀ y, (V y : ℕ) + 1 = m + 1 → y ∈ F) ↔ V.symm (Fin.last m) ∈ F :=
  ⟨fun h => h _ (by simp), fun h y hy => by
    obtain rfl : y = V.symm (Fin.last m) := V.eq_symm_apply.2 (Fin.ext (by simp; omega))
    exact h⟩

/-- Theorem 1.5 of the library, for a number of columns that is not yet known to be positive. -/
theorem notMem_image_phi_iff_rect' {n : ℕ} {x : α} {j : ℕ} {U V : α ≃ Fin n}
    (hU : U ∈ StanleySwitch.linExtAt n x (j + 1)) (hV : V ∈ StanleySwitch.linExtAt n x (j + 1)) :
    (U, V) ∉ StanleySwitch.phi x ''
        (StanleySwitch.linExtAt n x j ×ˢ StanleySwitch.linExtAt n x (j + 2)) ↔
      ∀ F : Finset α, (∀ y, (U y : ℕ) = 0 → y ∈ F) → (∀ y, (V y : ℕ) + 1 = n → y ∈ F) →
        x ∉ F → ∃ u v, u < v ∧ (u ∈ F ↔ v ∉ F) ∧
          (F ∩ lSet U V u v).card ≤ (rSet U V u v).card := by
  cases n with
  | zero => exact (U x).elim0
  | succ m =>
    rw [StanleySwitch.notMem_image_phi_iff_rect hU hV]
    refine forall_congr' fun F => ?_
    rw [forall_first_iff, forall_last_iff]
    rfl

end Translation

/-- **Theorem 6.3** (The marks, without the switch). With the notation of `image_test`, the set
of letters of `α` that are not in the final set of marks `C` is admissible, and it contains every
admissible set. -/
theorem largest_admissible [Fintype α] [DecidableEq α] [PartialOrder α] (x : α) {k : ℕ}
    {U V : α ≃ Fin (Fintype.card α)} (hU : U ∈ linExt x k) (hV : V ∈ linExt x k)
    {A B A' B' : α ⊕ Unit ≃ Fin (Fintype.card α + 1)} {C : Finset (α ⊕ Unit)}
    (hA : IsBlankRight U A) (hB : IsBlankLeft V B) (hC : IsSwitchOutput {Sum.inl x} A B C A' B') :
    IsAdmissible U V x {y | Sum.inl y ∉ C} ∧
      ∀ F, IsAdmissible U V x F → ∀ y ∈ F, Sum.inl y ∉ C := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by have := hU.2; omega⟩
  rw [linExt_succ] at hU hV
  rw [isBlankRight_iff] at hA
  rw [isBlankLeft_iff] at hB
  subst hA hB
  have hA := StanleySwitch.Row.legal_blankRight.2 hU.1
  have hB := StanleySwitch.Row.legal_blankLeft.2 hV.1
  have hx : (U x : ℕ) ≤ V x + 1 := by
    have := hU.2
    have := hV.2
    omega
  obtain ⟨rfl, -⟩ := (isSwitchOutput_iff hA hB (StanleySwitch.hyp_blankRight_blankLeft hx)).1 hC
  exact ⟨StanleySwitch.admissible_unmarkedLetters_finalMarks hU.1 hV.1 hx,
    fun F hF y hy => StanleySwitch.mem_unmarkedLetters.1
      (StanleySwitch.Admissible.subset_unmarkedLetters_finalMarks hU.1 hV.1 hx hF hy)⟩

/-- **Theorem 1.5** (Which pairs are missed). Let `(U, V) ∈ 𝓔_k × 𝓔_k`. Then the pair `(U, V)` is
missed by `Φ` if and only if every set `F` of letters that contains the first letter of `U` and
the last letter of `V`, but not `x`, has the following property: Some relation `u < v` has
exactly one of its two letters in `F` and satisfies `|F ∩ L_{uv}| ≤ |R_{uv}|`. -/
theorem missed_iff_rectangles [Fintype α] [DecidableEq α] [PartialOrder α] (x : α) {k : ℕ}
    {U V : α ≃ Fin (Fintype.card α)} (hU : U ∈ linExt x k) (hV : V ∈ linExt x k) :
    (¬∃ G ∈ linExt x (k - 1), ∃ H ∈ linExt x (k + 1), IsPhi x G H U V) ↔
      ∀ F : Finset α, (∀ y, (U y : ℕ) = 0 → y ∈ F) →
        (∀ y, (V y : ℕ) + 1 = Fintype.card α → y ∈ F) → x ∉ F →
          ∃ u v, u < v ∧ (u ∈ F ↔ v ∉ F) ∧ (F ∩ lSet U V u v).card ≤ (rSet U V u v).card := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by have := hU.2; omega⟩
  rw [linExt_succ] at hU hV
  rw [show j + 1 - 1 = j from rfl]
  cases j with
  | zero =>
    rw [linExt_zero]
    exact ⟨fun _ F h₀ _ hxF => absurd (h₀ x hU.2) hxF, fun _ ⟨G, hG, _⟩ => hG.elim⟩
  | succ j =>
    rw [exists_isPhi_iff]
    exact notMem_image_phi_iff_rect' hU hV

/-- **Theorem 6.5** (Certificate graph). A *certificate graph* for the pair of words `(U, V)` is
a directed graph with the set `D` of vertices and the set `E` of arrows, where `(w, z) ∈ E` is an
arrow from `w` to `z` and makes `w` a *parent* of `z`, such that:

* the arrows join vertices, and there are no directed cycles;
* (i) `x` is a vertex, and so is at least one of the two end letters: the first letter of `U`
  and the last letter of `V`;
* (ii) every vertex `z` other than `x` has a parent `w` such that `z` and `w` are the two letters
  of a cover `u ⋖ v`, in either order, and `z` has at least `θ_{uv} = max{0, U(v) - V(u) - 1}`
  parents in `L_{uv}`. The subtraction of natural numbers below is truncated at `0`. -/
def IsCertificateGraph [Fintype α] [DecidableEq α] [PartialOrder α] {n : ℕ} (U V : α ≃ Fin n)
    (x : α) (D : Finset α) (E : Finset (α × α)) : Prop :=
  (∀ a ∈ E, a.1 ∈ D ∧ a.2 ∈ D) ∧ (∀ z, ¬Relation.TransGen (fun w z => (w, z) ∈ E) z z) ∧
    x ∈ D ∧ (∃ y ∈ D, (U y : ℕ) = 0 ∨ (V y : ℕ) + 1 = n) ∧
    ∀ z ∈ D, z ≠ x → ∃ w, (w, z) ∈ E ∧ ∃ u v, u ⋖ v ∧ (z = u ∧ w = v ∨ z = v ∧ w = u) ∧
      (U v : ℕ) - V u - 1 ≤ ((lSet U V u v).filter fun p => (p, z) ∈ E).card

section Translation

variable [Fintype α] [DecidableEq α] [PartialOrder α]

/-- Theorem 6.5 of the library, for a number of columns that is not yet known to be positive. -/
theorem notMem_image_phi_iff_graph' {n : ℕ} {x : α} {j : ℕ} {U V : α ≃ Fin n}
    (hU : U ∈ StanleySwitch.linExtAt n x (j + 1)) (hV : V ∈ StanleySwitch.linExtAt n x (j + 1)) :
    (U, V) ∉ StanleySwitch.phi x ''
        (StanleySwitch.linExtAt n x j ×ˢ StanleySwitch.linExtAt n x (j + 2)) ↔
      ∃ D E, IsCertificateGraph U V x D E := by
  cases n with
  | zero => exact (U x).elim0
  | succ m =>
    rw [StanleySwitch.notMem_image_phi_iff_exists_isCertificateGraph hU hV]
    refine exists₂_congr fun D E =>
      ⟨fun h => ⟨h.arrows_subset, h.acyclic, h.x_mem, ?_, h.exists_parent⟩,
        fun ⟨h₁, h₂, h₃, h₄, h₅⟩ => ⟨⟨h₁, h₂, h₃, h₅⟩, ?_⟩⟩
    · rcases h.end_mem with h' | h'
      · exact ⟨_, h', Or.inl (by simp)⟩
      · exact ⟨_, h', Or.inr (by simp)⟩
    · obtain ⟨y, hy, h | h⟩ := h₄
      · obtain rfl : y = U.symm 0 := U.eq_symm_apply.2 (Fin.ext h)
        exact Or.inl hy
      · obtain rfl : y = V.symm (Fin.last m) := V.eq_symm_apply.2 (Fin.ext (by simp; omega))
        exact Or.inr hy

end Translation

/-- **Theorem 6.5** (Certificate graph). Let `(U, V) ∈ 𝓔_k × 𝓔_k`. The pair `(U, V)` is missed by
`Φ` if and only if it has a certificate graph. -/
theorem missed_iff_certificate_graph [Fintype α] [DecidableEq α] [PartialOrder α] (x : α)
    {k : ℕ} {U V : α ≃ Fin (Fintype.card α)} (hU : U ∈ linExt x k) (hV : V ∈ linExt x k) :
    (¬∃ G ∈ linExt x (k - 1), ∃ H ∈ linExt x (k + 1), IsPhi x G H U V) ↔
      ∃ D E, IsCertificateGraph U V x D E := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by have := hU.2; omega⟩
  rw [linExt_succ] at hU hV
  rw [show j + 1 - 1 = j from rfl]
  cases j with
  | zero =>
    rw [linExt_zero]
    -- `x` is the first letter of `U`, so the graph with the single vertex `x` is a certificate.
    refine ⟨fun _ => ⟨{x}, ∅, by simp, fun z => StanleySwitch.not_transGen_empty z z,
      Finset.mem_singleton_self x, ⟨x, Finset.mem_singleton_self x, Or.inl hU.2⟩,
      fun z hz hzx => absurd (Finset.mem_singleton.1 hz) hzx⟩, fun _ ⟨G, hG, _⟩ => hG.elim⟩
  | succ j =>
    rw [exists_isPhi_iff]
    exact notMem_image_phi_iff_graph' hU hV

open scoped Classical in
/-- Theorem 6.9 of the library, for a number of columns that is not yet known to be positive. -/
theorem sum_le_defect' [Fintype α] [PartialOrder α] {n : ℕ} (x : α) (j : ℕ) :
    ∑ w ∈ Finset.univ.filter (· ⋖ x),
        (StanleySwitch.lowerWords n x (j + 1) w).ncard *
          (StanleySwitch.blockWords n x (j + 1) w).ncard ≤
      (StanleySwitch.linExtAt n x (j + 1)).ncard ^ 2 -
        (StanleySwitch.linExtAt n x j).ncard * (StanleySwitch.linExtAt n x (j + 2)).ncard := by
  cases n with
  | zero =>
    refine (Finset.sum_eq_zero fun w _ => ?_).trans_le (Nat.zero_le _)
    rw [show StanleySwitch.lowerWords 0 x (j + 1) w = ∅ from
      Set.eq_empty_of_forall_notMem fun U _ => (U x).elim0, Set.ncard_empty, zero_mul]
  | succ m => exact StanleySwitch.sum_le_defect x j

open scoped Classical in
/-- **Theorem 6.9** (Lower bound for the defect). For a letter `w` with `w ⋖ x`, let `α_w` be the
number of words of `𝓔_k` whose first letters are the letters `z ≤ w`; that is, every letter
`z ≤ w` is to the left of every other letter. Let `β_w` be the number of words `V` of `𝓔_k` in
which all the letters in the positions from that of `w` up to the position just before `x` are
smaller than `x`. Then the defect `a_k² - a_{k-1} a_{k+1}` is at least `∑_{w ⋖ x} α_w β_w`. -/
theorem defect_lower_bound [Fintype α] [PartialOrder α] (x : α) (k : ℕ) :
    ∑ w ∈ Finset.univ.filter (· ⋖ x),
        Nat.card {U // U ∈ linExt x k ∧ ∀ z z', z ≤ w → ¬z' ≤ w → U z < U z'} *
          Nat.card {V // V ∈ linExt x k ∧ ∀ z, V w ≤ V z → V z < V x → z < x} ≤
      Nat.card (linExt x k) ^ 2 - Nat.card (linExt x (k - 1)) * Nat.card (linExt x (k + 1)) := by
  rcases k with _ | _ | j
  · -- No word has `x` in position `0`.
    refine (Finset.sum_eq_zero fun w _ => ?_).trans_le (Nat.zero_le _)
    have : IsEmpty {U // U ∈ linExt x 0 ∧ ∀ z z', z ≤ w → ¬z' ≤ w → U z < U z'} :=
      ⟨fun U => by have := U.property.1.2; omega⟩
    exact mul_eq_zero_of_left Nat.card_of_isEmpty _
  · -- If `x` is in position `1`, no letter `w < x` can be to its left.
    refine (Finset.sum_eq_zero fun w hw => ?_).trans_le (Nat.zero_le _)
    have hw : w < x := (Finset.mem_filter.1 hw).2.lt
    have : IsEmpty {V // V ∈ linExt x (0 + 1) ∧ ∀ z, V w ≤ V z → V z < V x → z < x} :=
      ⟨fun V => by
        have h₁ := V.property.1.2
        have h₂ := Fin.lt_def.1 (V.property.1.1 hw)
        omega⟩
    exact mul_eq_zero_of_right _ Nat.card_of_isEmpty
  · rw [show j + 1 + 1 - 1 = j + 1 from rfl, show j + 1 + 1 + 1 = j + 2 + 1 from rfl,
      linExt_succ, linExt_succ, linExt_succ, Nat.card_coe_set_eq, Nat.card_coe_set_eq,
      Nat.card_coe_set_eq]
    exact (Finset.sum_congr rfl fun w _ => rfl).trans_le (sum_le_defect' x j)

/-! ## The rank inequality (Section 7) -/

/-- **Theorem 7.1** (Rank inequality; Virtanen). Put `a_0 = 0`. For `1 ≤ i < j`,
`(j - 1) a_i a_{j-1} ≥ ((i - 1) a_{i-1} + (j - i) a_i) a_j`. (The paper also assumes `j ≤ n`;
for `j > n` the right side is `0`.) -/
theorem rank_inequality [Fintype α] [PartialOrder α] (x : α) {i j : ℕ} (hi : 1 ≤ i)
    (hij : i < j) :
    ((i - 1) * Nat.card (linExt x (i - 1)) + (j - i) * Nat.card (linExt x i)) *
        Nat.card (linExt x j) ≤
      (j - 1) * Nat.card (linExt x i) * Nat.card (linExt x (j - 1)) := by
  obtain ⟨i, rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
  obtain ⟨j, rfl⟩ : ∃ j', j = j' + 2 := ⟨j - 2, by omega⟩
  have h := StanleySwitch.rank_inequality (n := Fintype.card α) x (i := i) (j := j + 1) (by omega)
  have hi' : i * Nat.card (linExt x i) =
      i * (StanleySwitch.linExtAt (Fintype.card α) x (i - 1)).ncard := by
    rcases i with _ | i
    · simp
    · rw [card_linExt_succ]
      rfl
  rw [Nat.add_sub_cancel] at h
  rw [show i + 1 - 1 = i from rfl, show j + 2 - (i + 1) = j + 1 - i by omega,
    show j + 2 - 1 = j + 1 from rfl, hi', show j + 2 = j + 1 + 1 from rfl, card_linExt_succ,
    card_linExt_succ, card_linExt_succ]
  exact h

/-! ## Stanley's inequality -/

/-- **Theorem 1.2** (Stanley's inequality), stated with notions of Mathlib only. Let `x` be an
element of a finite poset `α`, and let `a_k` be the number of linear extensions of `α` in which
`x` is in position `k`, counted from `1`. Then `a_{k-1} a_{k+1} ≤ a_k²`.

A linear extension is a strictly monotone bijection `f : α ≃ Fin (Fintype.card α)`, and `x` is
in position `f x + 1`. -/
theorem stanley_inequality [Fintype α] [PartialOrder α] (x : α) (k : ℕ) :
    Nat.card {f : α ≃ Fin (Fintype.card α) // StrictMono f ∧ (f x : ℕ) + 1 = k - 1} *
        Nat.card {f : α ≃ Fin (Fintype.card α) // StrictMono f ∧ (f x : ℕ) + 1 = k + 1} ≤
      Nat.card {f : α ≃ Fin (Fintype.card α) // StrictMono f ∧ (f x : ℕ) + 1 = k} ^ 2 := by
  rcases Nat.lt_or_ge 1 k with hk | hk
  · exact StanleySwitch.stanley_inequality_paper x hk
  · have : IsEmpty {f : α ≃ Fin (Fintype.card α) // StrictMono f ∧ (f x : ℕ) + 1 = k - 1} :=
      ⟨fun f => by have := f.property.2; omega⟩
    rw [Nat.card_of_isEmpty, zero_mul]
    exact Nat.zero_le _

end StanleyInjection

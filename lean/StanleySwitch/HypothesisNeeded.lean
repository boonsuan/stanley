/-
Copyright (c) 2026 Ho Boon Suan. Released under the MIT license as described in the file LICENSE.
-/
module

public import Mathlib.Tactic.DeriveFintype
public import StanleySwitch.SwitchLemma

/-!
# The hypothesis of the Switch Lemma is needed

This file formalizes two examples for the paper *An injection for Stanley's inequality*. They show
what goes wrong in the Switch Lemma (Theorem 2.5) without the hypothesis (2.2), `A(s) ≤ B(s)` for
every initial mark `s`.

* The first example is the example of Remark 2.6, "The role of the hypothesis". It has two
  incomparable letters `u` and `x`, and the one initial mark `x` with `A(x) > B(x)`. Part (d) of
  the Switch Lemma fails as it stands: An unmarked letter ends up to the left of its column
  in `B`. The other parts hold, and part (d) holds with both inequalities reversed; this is
  proved in `StanleySwitch.Symmetry`.
* The second example is not in the paper, which states the Switch Lemma for one initial mark. It
  has the four letters `u₁, u₂, v₁, v₂`, the two relations `u₁ < v₁` and `u₂ < v₂`, and two initial
  marks: `u₂` with `A(u₂) > B(u₂)`, and `v₁` with `A(v₁) < B(v₁)`. Part (a) fails: Two runs of the
  switch end with different sets of marks. Here, where the Switch Lemma is stated for a set `S` of
  initial marks, the example shows that part (a) needs the hypothesis for every letter of `S`: The
  reversed hypothesis for all of `S` would do as well (`StanleySwitch.Symmetry`), but a mixture of
  the two does not.

All claims are checked by `decide` on the concrete rows. Columns are counted from `0` here, and
from `1` in the paper. Nothing in the other files depends on this file.
-/

@[expose] public section

open Finset

namespace StanleySwitch.HypothesisNeeded

/-- The row with `k` columns that reads as the word `w`. The two hypotheses say that `w`
contains every letter exactly once; they are checked by `decide`. -/
def ofWord {β : Type*} [DecidableEq β] [Inhabited β] (k : ℕ) [NeZero k] (w : List β)
    (h₁ : ∀ v : β, w.getD (Fin.ofNat k (w.idxOf v)) default = v := by decide)
    (h₂ : ∀ i : Fin k, Fin.ofNat k (w.idxOf (w.getD i default)) = i := by decide) :
    Row β k where
  toFun v := Fin.ofNat k (w.idxOf v)
  invFun i := w.getD i default
  left_inv := h₁
  right_inv := h₂

/-! ### The example of Remark 2.6: part (d) fails as it stands -/

namespace First

/-- The two letters of the first example. -/
inductive Letter
  | u | x
  deriving DecidableEq, Fintype, Inhabited

open Letter

/-- The two letters are incomparable: The order is equality. -/
instance : PartialOrder Letter where
  le := Eq
  le_refl := Eq.refl
  le_trans _ _ _ := Eq.trans
  le_antisymm _ _ h _ := h

instance : DecidableRel (α := Letter) (· ≤ ·) := fun a b => inferInstanceAs (Decidable (a = b))

instance : DecidableRel (α := Letter) (· < ·) := fun a b =>
  inferInstanceAs (Decidable (a ≤ b ∧ ¬b ≤ a))

/-- The top row `A = ux`. -/
def A : Row Letter 2 := ofWord 2 [u, x]

/-- The bottom row `B = xu`. -/
def B : Row Letter 2 := ofWord 2 [x, u]

/-- The one initial mark `x`, as the set `S = {x}`. -/
def S : Finset Letter := {x}

/-- The hypothesis (2.2) fails: `A(x) > B(x)`. -/
theorem not_hyp : ¬∀ s ∈ S, A s ≤ B s := by
  decide

/-- No letter is forced at `S`: There are no relations at all. -/
theorem not_forced (f : Letter) : ¬Forced A B S f := by
  rintro ⟨-, a, b, h, -⟩
  exact (by decide : ∀ a b : Letter, ¬a < b) a b h.lt

/-- The switch stops at once: The final set of marks is `S`. -/
theorem finalMarks_eq : finalMarks A B S = S := by
  rw [finalMarks]
  split_ifs with h
  · exact absurd h.choose_spec (not_forced _)
  · rfl

/-- "The first trial returns `(A, B)` itself, which is legal." -/
theorem switch_eq : switch S (A, B) = (A, B) := by
  rw [switch, finalMarks_eq]
  exact Prod.ext ((Row.eq_refill_iff _ _).2 (by decide)).symm
    ((Row.eq_refill_iff _ _).2 (by decide)).symm

/-- **Remark 2.6**, the example: Part (d) of the Switch Lemma can fail without the
hypothesis (2.2). The unmarked letter `u` stays in column `1` of the top row (counted from `1`),
although it is in column `2` of `B`. -/
theorem not_le_switch_fst :
    u ∉ finalMarks A B S ∧ (switch S (A, B)).1 u < B u := by
  rw [finalMarks_eq, switch_eq]
  decide

end First

/-! ### An example with two initial marks of opposite kinds: part (a) fails -/

namespace Second

/-- The four letters of the second example. -/
inductive Letter
  | u₁ | u₂ | v₁ | v₂
  deriving DecidableEq, Fintype, Inhabited

open Letter

/-- The order of the second example: the two relations `u₁ < v₁` and `u₂ < v₂`. -/
def Letter.le (a b : Letter) : Prop :=
  a = b ∨ (a = u₁ ∧ b = v₁) ∨ (a = u₂ ∧ b = v₂)

instance : DecidableRel Letter.le := fun _ _ => by
  unfold Letter.le
  infer_instance

instance : PartialOrder Letter where
  le := Letter.le
  le_refl := by decide
  le_trans := by decide
  le_antisymm := by decide

instance : DecidableRel (α := Letter) (· ≤ ·) :=
  inferInstanceAs (DecidableRel Letter.le)

instance : DecidableRel (α := Letter) (· < ·) := fun a b =>
  inferInstanceAs (Decidable (a ≤ b ∧ ¬b ≤ a))

/-- The top row `A = u₁u₂v₁v₂`. -/
def A : Row Letter 4 := ofWord 4 [u₁, u₂, v₁, v₂]

/-- The bottom row `B = u₂v₂u₁v₁`. -/
def B : Row Letter 4 := ofWord 4 [u₂, v₂, u₁, v₁]

/-- The two initial marks `u₂` and `v₁`, as the set `S = {u₂, v₁}`. -/
def S : Finset Letter := {u₂, v₁}

/-- The row `A` is legal. -/
theorem legal_A : A.Legal := show ∀ a b : Letter, a < b → _ by decide

/-- The row `B` is legal. -/
theorem legal_B : B.Legal := show ∀ a b : Letter, a < b → _ by decide

/-- The first initial mark is further to the right in the top row: "`A(u₂) > B(u₂)`". -/
theorem B_u₂_lt_A_u₂ : B u₂ < A u₂ := by
  decide

/-- The second initial mark is further to the left in the top row: "`A(v₁) < B(v₁)`". -/
theorem A_v₁_lt_B_v₁ : A v₁ < B v₁ := by
  decide

/-- The hypothesis (2.2) fails: `A(u₂) > B(u₂)`. -/
theorem not_hyp : ¬∀ s ∈ S, A s ≤ B s := by
  decide

/-- The reversed hypothesis fails as well: `A(v₁) < B(v₁)`. So the results of
`StanleySwitch.Symmetry` do not apply either. -/
theorem not_hyp_reversed : ¬∀ s ∈ S, B s ≤ A s := by
  decide

/-- "The first trial gives the rows `v₂u₂v₁u₁` and `u₂u₁v₂v₁`." -/
theorem trial_eq : trial S (A, B) = (ofWord 4 [v₂, u₂, v₁, u₁], ofWord 4 [u₂, u₁, v₂, v₁]) :=
  Prod.ext ((Row.eq_refill_iff _ _).2 (by decide)).symm
    ((Row.eq_refill_iff _ _).2 (by decide)).symm

/-- In the first trial, the relation `u₁ < v₁` is violated in the top row, so `u₁` is forced. -/
theorem forced_u₁ : Forced A B S u₁ := by
  refine ⟨by decide, u₁, v₁, Or.inl ⟨by decide, ?_⟩, Or.inl rfl⟩
  rw [show A.refill S B = _ from congrArg Prod.fst trial_eq]
  decide

/-- In the first trial, the relation `u₂ < v₂` is violated in the top row, so `v₂` is forced. -/
theorem forced_v₂ : Forced A B S v₂ := by
  refine ⟨by decide, u₂, v₂, Or.inl ⟨by decide, ?_⟩, Or.inr rfl⟩
  rw [show A.refill S B = _ from congrArg Prod.fst trial_eq]
  decide

/-- Marking `u₁` makes the trial legal, so the run stops with the marks `{u₁, u₂, v₁}`. -/
theorem run_u₁ : Run A B S (insert u₁ S) := by
  refine .mark forced_u₁ (.stop ?_ ?_)
  · rw [show A.refill (insert u₁ S) B = ofWord 4 [u₁, u₂, v₁, v₂] from
      ((Row.eq_refill_iff _ _).2 (by decide)).symm]
    exact show ∀ a b : Letter, a < b → _ by decide
  · rw [show B.refill (insert u₁ S) A = ofWord 4 [u₂, v₂, u₁, v₁] from
      ((Row.eq_refill_iff _ _).2 (by decide)).symm]
    exact show ∀ a b : Letter, a < b → _ by decide

/-- Marking `v₂` makes the trial legal as well, so the run stops with the marks
`{u₂, v₁, v₂}`. -/
theorem run_v₂ : Run A B S (insert v₂ S) := by
  refine .mark forced_v₂ (.stop ?_ ?_)
  · rw [show A.refill (insert v₂ S) B = ofWord 4 [u₁, u₂, v₁, v₂] from
      ((Row.eq_refill_iff _ _).2 (by decide)).symm]
    exact show ∀ a b : Letter, a < b → _ by decide
  · rw [show B.refill (insert v₂ S) A = ofWord 4 [u₂, v₂, u₁, v₁] from
      ((Row.eq_refill_iff _ _).2 (by decide)).symm]
    exact show ∀ a b : Letter, a < b → _ by decide

/-- An example with two initial marks of opposite kinds (not in the paper): Part (a) of the Switch
Lemma fails. The rows are legal, but two runs of the switch end with different sets of marks. -/
theorem not_unique :
    A.Legal ∧ B.Legal ∧ ∃ C C', Run A B S C ∧ Run A B S C' ∧ C ≠ C' :=
  ⟨legal_A, legal_B, _, _, run_u₁, run_v₂, by decide⟩

end Second

end StanleySwitch.HypothesisNeeded

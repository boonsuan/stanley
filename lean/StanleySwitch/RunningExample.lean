/-
Copyright (c) 2026 Ho Boon Suan. Released under the MIT license as described in the file LICENSE.
-/
module

public import Mathlib.Tactic.DeriveFintype
public import StanleySwitch.Injection

/-!
# The running example

This file checks the definitions of the formalization against Example 2.4 of the paper
*An injection for Stanley's inequality*, "The switch on the running example", which is also
Figure 3 of the paper.

The poset of the running example (Example 1.1) has the elements `a`, `x`, `y`, `b`, `c` and the
relations `a < x`, `x < y`, `a < y`. With a blank added, the switch is applied, with the single
initial mark `x`, to the pair of rows

  `□ a x y b c` (top),  `b c a x y □` (bottom).

The paper computes three trial exchanges, finds the forced letters, and arrives at the final
marks `{a, x, y}` and the output `(b a x y c □, □ b a x y c)`. So `Φ(axybc, bcaxy)` is the pair
`(baxyc, baxyc)`. Every one of these claims is a theorem below.

Nothing in the other files depends on this file. Its purpose is to show that the definitions
compute what the paper says they compute.
-/

@[expose] public section

open Finset

namespace StanleySwitch.RunningExample

/-! ### The poset -/

/-- The letters of the running example. -/
inductive Letter
  | a | x | y | b | c
  deriving DecidableEq, Fintype

open Letter

/-- The order of the running example: `a < x < y`, and `b` and `c` are incomparable with
everything. -/
def Letter.le (u v : Letter) : Prop :=
  u = v ∨ (u = a ∧ v = x) ∨ (u = x ∧ v = y) ∨ (u = a ∧ v = y)

instance : DecidableRel Letter.le := fun _ _ => by
  unfold Letter.le
  infer_instance

instance : Preorder Letter where
  le := Letter.le
  le_refl := by decide
  le_trans := by decide

instance : DecidableRel (α := Letter) (· ≤ ·) :=
  inferInstanceAs (DecidableRel Letter.le)

instance : DecidableRel (α := Letter) (· < ·) := fun u v =>
  inferInstanceAs (Decidable (u ≤ v ∧ ¬v ≤ u))

/-! ### Rows from words -/

/-- The row of the running example that reads as the word `w`. The two hypotheses say that `w`
contains every letter exactly once; they are checked by `decide`. -/
def ofWord (w : List Letter)
    (h₁ : ∀ v : Letter, w.getD (Fin.ofNat 5 (w.idxOf v)) a = v := by decide)
    (h₂ : ∀ i : Fin 5, Fin.ofNat 5 (w.idxOf (w.getD i a)) = i := by decide) : Row Letter 5 where
  toFun v := Fin.ofNat 5 (w.idxOf v)
  invFun i := w.getD i a
  left_inv := h₁
  right_inv := h₂

/-- The letter `v` as a letter of the poset with a blank. -/
local notation "ℓ" => (Sum.inl : Letter → WithBlank Letter)

/-- The top row `□ a x y b c` of Example 2.4. -/
def top : Row (WithBlank Letter) 6 := (ofWord [a, x, y, b, c]).blankLeft

/-- The bottom row `b c a x y □` of Example 2.4. -/
def bot : Row (WithBlank Letter) 6 := (ofWord [b, c, a, x, y]).blankRight

theorem legal_top : top.Legal :=
  Row.legal_blankLeft.2 <| show ∀ u v : Letter, u < v → _ by decide

theorem legal_bot : bot.Legal :=
  Row.legal_blankRight.2 <| show ∀ u v : Letter, u < v → _ by decide

/-- The hypothesis (2.2) of the Switch Lemma: The letter `x` is in column 3 of the top row and
in column 4 of the bottom row (counted from 1). -/
theorem hyp : ∀ s ∈ ({ℓ x} : Finset (WithBlank Letter)), top s ≤ bot s := by
  decide

/-! ### The three trial exchanges of Figure 3 -/

/-- The first trial, with the marks `{x}`: "Exchanging them gives the rows `b c x a y □` and
`□ a y x b c`." -/
theorem trial_x : trial {ℓ x} (top, bot) =
    ((ofWord [b, c, x, a, y]).blankRight, (ofWord [a, y, x, b, c]).blankLeft) :=
  Prod.ext ((Row.eq_refill_iff _ _).2 (by decide)).symm
    ((Row.eq_refill_iff _ _).2 (by decide)).symm

/-- The second trial, with the marks `{a, x}`: "The trial with marks `{a, x}` gives
`b a x c y □` and `□ y a x b c`." -/
theorem trial_ax : trial {ℓ a, ℓ x} (top, bot) =
    ((ofWord [b, a, x, c, y]).blankRight, (ofWord [y, a, x, b, c]).blankLeft) :=
  Prod.ext ((Row.eq_refill_iff _ _).2 (by decide)).symm
    ((Row.eq_refill_iff _ _).2 (by decide)).symm

/-- The last trial, with the marks `{a, x, y}`, gives the rows `b a x y c □` and
`□ b a x y c`. -/
theorem trial_axy : trial {ℓ y, ℓ a, ℓ x} (top, bot) =
    ((ofWord [b, a, x, y, c]).blankRight, (ofWord [b, a, x, y, c]).blankLeft) :=
  Prod.ext ((Row.eq_refill_iff _ _).2 (by decide)).symm
    ((Row.eq_refill_iff _ _).2 (by decide)).symm

/-! ### The forced letters -/

/-- After the first trial, the letter `a` is forced: The relation `a < x` is violated in the top
row `b c x a y □`. -/
theorem forced_a : Forced top bot {ℓ x} (ℓ a) := by
  refine ⟨by decide, ℓ a, ℓ x, Or.inl ⟨Sum.inl_lt_inl_iff.2 (by decide), ?_⟩, Or.inl rfl⟩
  rw [show top.refill {ℓ x} bot = _ from congrArg Prod.fst trial_x]
  decide

/-- After the first trial, the letter `y` is forced as well: The relation `x < y` is violated in
the bottom row `□ a y x b c`. -/
theorem forced_y : Forced top bot {ℓ x} (ℓ y) := by
  refine ⟨by decide, ℓ x, ℓ y, Or.inr ⟨Sum.inl_lt_inl_iff.2 (by decide), ?_⟩, Or.inr rfl⟩
  rw [show bot.refill {ℓ x} top = _ from congrArg Prod.snd trial_x]
  decide

/-- "Suppose that we mark `a`. ... The top row is legal now, but in the bottom row `y` stands to
the left of `a` and `x`. So `y` is still forced." -/
theorem forced_y_after_a : Forced top bot {ℓ a, ℓ x} (ℓ y) := by
  refine ⟨by decide, ℓ x, ℓ y, Or.inr ⟨Sum.inl_lt_inl_iff.2 (by decide), ?_⟩, Or.inr rfl⟩
  rw [show bot.refill {ℓ a, ℓ x} top = _ from congrArg Prod.snd trial_ax]
  decide

/-! ### The run, the output, and the value of `Φ` -/

/-- The run of Figure 3 that marks `a` first and then `y`. It ends with the marks
`{a, x, y}`. -/
theorem run : Run top bot {ℓ x} {ℓ y, ℓ a, ℓ x} := by
  refine .mark forced_a (.mark forced_y_after_a (.stop ?_ ?_))
  · rw [show top.refill {ℓ y, ℓ a, ℓ x} bot = _ from congrArg Prod.fst trial_axy]
    exact Row.legal_blankRight.2 <| show ∀ u v : Letter, u < v → _ by decide
  · rw [show bot.refill {ℓ y, ℓ a, ℓ x} top = _ from congrArg Prod.snd trial_axy]
    exact Row.legal_blankLeft.2 <| show ∀ u v : Letter, u < v → _ by decide

/-- The final set of marks is `{a, x, y}`, whatever choices are made. -/
theorem finalMarks_eq : finalMarks top bot {ℓ x} = {ℓ y, ℓ a, ℓ x} :=
  (run.eq_finalMarks legal_top legal_bot hyp).symm

/-- **Example 2.4.** The output of the switch is the pair of rows `b a x y c □` (top) and
`□ b a x y c` (bottom). -/
theorem switch_eq : switch {ℓ x} (top, bot) =
    ((ofWord [b, a, x, y, c]).blankRight, (ofWord [b, a, x, y, c]).blankLeft) := by
  rw [switch, finalMarks_eq, trial_axy]

/-- **Example 2.4**, the last sentence: `Φ(axybc, bcaxy) = (baxyc, baxyc)`. -/
theorem phi_eq : phi x (ofWord [a, x, y, b, c], ofWord [b, c, a, x, y]) =
    (ofWord [b, a, x, y, c], ofWord [b, a, x, y, c]) := by
  have h : switch {ℓ x} ((ofWord [a, x, y, b, c]).blankLeft, (ofWord [b, c, a, x, y]).blankRight) =
      ((ofWord [b, a, x, y, c]).blankRight, (ofWord [b, a, x, y, c]).blankLeft) := switch_eq
  rw [phi, h, Row.eraseBlank_blankRight, Row.eraseBlank_blankLeft]

end StanleySwitch.RunningExample

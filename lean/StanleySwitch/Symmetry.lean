/-
Copyright (c) 2026 Ho Boon Suan. Released under the MIT license as described in the file LICENSE.
-/
module

public import StanleySwitch.SwitchLemma

/-!
# The role of the hypothesis: exchanging the two rows

This file formalizes the first paragraph of Remark 2.6, "The role of the hypothesis", of the
paper *An injection for Stanley's inequality*.

The trial exchange treats the two rows alike: The trial exchange of the pair `(B, A)` with marks
`M` is the pair `(B_M, A_M)`. So the switch on `(B, A)` makes the same trials as the switch on
`(A, B)`, with the two rows exchanged, and the same letters are forced. Hence the two switches
have the same runs and the same final set of marks, and the output of one is the output of the
other with the rows exchanged. None of this needs a hypothesis on the initial marks.

Now suppose that the hypothesis (2.2) of the Switch Lemma (Theorem 2.5) holds in the reversed
direction, `B(s) ≤ A(s)` for every initial mark `s`. Then the Switch Lemma applies to the pair
`(B, A)`. It shows that the switch on `(A, B)` is again well defined, keeps the marked letters in
their columns, and is an involution, as in parts (a), (b), and (c); and that the column bounds of
part (d) hold with both inequalities reversed. So the hypothesis (2.2) only fixes the direction of
the column bounds.

The paper has one initial mark `x`. Then one of `A(x) ≤ B(x)` and `B(x) ≤ A(x)` holds, so that
parts (a), (b), and (c) hold with no hypothesis at all. For a set of initial marks this is not so:
See the second example of `StanleySwitch.HypothesisNeeded`, in which one initial mark satisfies
the hypothesis and the other one satisfies the reversed hypothesis.

The second paragraph of Remark 2.6, an example in which part (d) fails as it stands, is the first
example of `StanleySwitch.HypothesisNeeded`.

## Main statements

* `StanleySwitch.trial_swap`: the trial exchange of `(B, A)` is the pair `(B_M, A_M)`.
* `StanleySwitch.forced_comm`, `StanleySwitch.run_comm`, `StanleySwitch.finalMarks_comm`: the
  switches on `(B, A)` and on `(A, B)` have the same forced letters, the same runs, and the same
  final set of marks.
* `StanleySwitch.switch_swap`: the output of the switch on `(B, A)` is the output of the switch
  on `(A, B)` with the rows exchanged.
* `StanleySwitch.switch_lemma_of_ge`: the Switch Lemma under the reversed hypothesis.
* `StanleySwitch.run_singleton_iff_eq_finalMarks`, `StanleySwitch.switch_switch_singleton`: with
  one initial mark, the switch is well defined and an involution without a hypothesis.
-/

@[expose] public section

open Finset

namespace StanleySwitch

variable {α : Type*} {n : ℕ} [Fintype α] [DecidableEq α] [Preorder α]
variable {A B : Row α n} {M S C : Finset α} {e f s u v z : α}

/-! ### The trial exchange treats the two rows alike -/

omit [Preorder α] in
/-- **Remark 2.6**. "The trial exchange of the pair `(B, A)` with marks `M` is the pair
`(B_M, A_M)`." -/
theorem trial_swap (M : Finset α) (P : Row α n × Row α n) : trial M P.swap = (trial M P).swap :=
  rfl

/-- The trials on `(B, A)` and on `(A, B)` violate the same relations. -/
theorem trialViolates_comm : TrialViolates B A M u v ↔ TrialViolates A B M u v :=
  or_comm

/-- **Remark 2.6**. "The same letters are forced" in the switch on `(B, A)` and in the switch
on `(A, B)`. -/
theorem forced_comm : Forced B A M f ↔ Forced A B M f :=
  and_congr_right fun _ => exists₂_congr fun _ _ => and_congr_left fun _ => trialViolates_comm

/-- A run of the switch on `(A, B)` is a run of the switch on `(B, A)`. -/
theorem Run.swap (h : Run A B M C) : Run B A M C := by
  induction h with
  | stop hA hB => exact .stop hB hA
  | mark hf _ ih => exact .mark (forced_comm.2 hf) ih

/-- **Remark 2.6**. The switches on `(B, A)` and on `(A, B)` have the same runs: They "make the
same trials, with the two rows exchanged". -/
theorem run_comm : Run B A M C ↔ Run A B M C :=
  ⟨Run.swap, Run.swap⟩

/-- **Remark 2.6**. The switches on `(B, A)` and on `(A, B)` have the same final set of marks.
No hypothesis is needed: The two switches have the same forced letters at every set of marks, so
the run that `finalMarks` follows makes the same choices in both. -/
theorem finalMarks_comm (A B : Row α n) (M : Finset α) :
    finalMarks B A M = finalMarks A B M := by
  have choose_congr : ∀ {p q : α → Prop} (_ : p = q) (hp : ∃ f, p f) (hq : ∃ f, q f),
      hp.choose = hq.choose := by
    rintro p _ rfl _ _
    rfl
  fun_induction finalMarks A B M with
  | case1 M h ih =>
    have h' : ∃ f, Forced B A M f := h.imp fun _ => forced_comm.2
    rw [← ih]
    conv_lhs => rw [finalMarks, dite_eq_left h']
    rw [choose_congr (funext fun _ => propext forced_comm) h' h]
  | case2 M h =>
    rw [finalMarks, dite_eq_right fun ⟨f, hf⟩ => h ⟨f, forced_comm.1 hf⟩]

/-- **Remark 2.6**. The output of the switch on the pair with the rows exchanged is the output of
the switch with the rows exchanged. -/
theorem switch_swap (S : Finset α) (P : Row α n × Row α n) :
    switch S P.swap = (switch S P).swap := by
  rw [switch, switch, Prod.fst_swap, Prod.snd_swap, finalMarks_comm, trial_swap]

/-- **Remark 2.6**. The output of the switch on `(B, A)` is the output of the switch on `(A, B)`
with the rows exchanged. -/
theorem switch_comm (S : Finset α) (A B : Row α n) :
    switch S (B, A) = (switch S (A, B)).swap :=
  switch_swap S (A, B)

/-! ### The Switch Lemma under the reversed hypothesis

In this section the hypothesis (2.2) is reversed: `B s ≤ A s` for every initial mark `s`. Each
statement is the corresponding part of the Switch Lemma for the pair `(B, A)`. -/

/-- **Remark 2.6**, part (a): Under the reversed hypothesis, every run of the switch ends with the
set `finalMarks A B S`. -/
theorem Run.eq_finalMarks_of_ge (hA : A.Legal) (hB : B.Legal) (hS : ∀ s ∈ S, B s ≤ A s)
    (h : Run A B S C) : C = finalMarks A B S :=
  (h.swap.eq_finalMarks hB hA hS).trans (finalMarks_comm A B S)

/-- **Remark 2.6**, part (a): Under the reversed hypothesis, a set `C` is the final set of marks
of a run of the switch if and only if it is the set `finalMarks A B S`. -/
theorem run_iff_eq_finalMarks_of_ge (hA : A.Legal) (hB : B.Legal) (hS : ∀ s ∈ S, B s ≤ A s) :
    Run A B S C ↔ C = finalMarks A B S :=
  ⟨Run.eq_finalMarks_of_ge hA hB hS, fun h => h ▸ run_finalMarks hA hB S⟩

/-- **Remark 2.6**, part (b): The output of the switch satisfies the reversed hypothesis again.
(That marked letters keep their columns needs no hypothesis; see
`StanleySwitch.switch_fst_apply_of_mem` and `StanleySwitch.switch_snd_apply_of_mem`.) -/
theorem switch_snd_le_switch_fst (hS : ∀ s ∈ S, B s ≤ A s) (hs : s ∈ S) :
    (switch S (A, B)).2 s ≤ (switch S (A, B)).1 s := by
  rw [switch_fst_apply_of_mem S A B (subset_finalMarks A B S hs),
    switch_snd_apply_of_mem S A B (subset_finalMarks A B S hs)]
  exact hS s hs

/-- **Remark 2.6**, part (c): Under the reversed hypothesis, the switch on the output `(A', B')`
has the same final set of marks as the switch on `(A, B)`. -/
theorem finalMarks_switch_of_ge (hA : A.Legal) (hB : B.Legal) (hS : ∀ s ∈ S, B s ≤ A s) :
    finalMarks (switch S (A, B)).1 (switch S (A, B)).2 S = finalMarks A B S := by
  have h := finalMarks_switch hB hA hS
  rw [switch_comm S A B, Prod.fst_swap, Prod.snd_swap] at h
  exact (finalMarks_comm _ _ S).symm.trans (h.trans (finalMarks_comm A B S))

/-- **Remark 2.6**, part (c): Under the reversed hypothesis, the switch is an involution. -/
theorem switch_switch_of_ge (hA : A.Legal) (hB : B.Legal) (hS : ∀ s ∈ S, B s ≤ A s) :
    switch S (switch S (A, B)) = (A, B) := by
  have h := switch_switch hB hA hS
  rw [switch_comm S A B, switch_swap] at h
  exact Prod.swap_injective h

/-- **Remark 2.6**, part (d) reversed, top row: `A'(z) ≤ B(z)` for every letter `z` outside the
final set of marks. Under the reversed hypothesis, an unmarked letter does not move to the right
when it passes from the bottom row to the top row. -/
theorem switch_fst_le_of_notMem (hA : A.Legal) (hB : B.Legal) (hS : ∀ s ∈ S, B s ≤ A s)
    (hz : z ∉ finalMarks A B S) : (switch S (A, B)).1 z ≤ B z := by
  have h := switch_snd_le_of_notMem hB hA hS (z := z) (by rwa [finalMarks_comm])
  rwa [switch_comm S A B, Prod.snd_swap] at h

/-- **Remark 2.6**, part (d) reversed, bottom row: `B'(z) ≥ A(z)` for every letter `z` outside
the final set of marks. Under the reversed hypothesis, an unmarked letter does not move to the
left when it passes from the top row to the bottom row. -/
theorem le_switch_snd_of_notMem (hA : A.Legal) (hB : B.Legal) (hS : ∀ s ∈ S, B s ≤ A s)
    (hz : z ∉ finalMarks A B S) : A z ≤ (switch S (A, B)).2 z := by
  have h := le_switch_fst_of_notMem hB hA hS (z := z) (by rwa [finalMarks_comm])
  rwa [switch_comm S A B, Prod.fst_swap] at h

/-- **Remark 2.6** (The role of the hypothesis). Let `(A, B)` be a pair of legal rows such that
`B s ≤ A s` for every initial mark `s ∈ S`; this is the hypothesis (2.2) reversed. Write `C` for
the final set of marks `finalMarks A B S` and `(A', B')` for the output `switch S (A, B)`. Then
parts (a), (b), and (c) of the Switch Lemma (Theorem 2.5) hold, and part (d) holds with both
inequalities reversed:

* (a) The switch is well defined: A set is the final set of marks of some run of the switch if
  and only if it is `C`, and `(A', B')` is a pair of legal rows.
* (b) Marked letters keep their columns: `A' e = A e` and `B' e = B e` for every `e ∈ C`. In
  particular, `(A', B')` satisfies the reversed hypothesis again.
* (c) The switch is an involution: Applied to `(A', B')`, it has the output `(A, B)` and the
  same final set of marks `C`.
* (d) reversed: `A' z ≤ B z` and `A z ≤ B' z` for every `z ∉ C`.

The paper states this for one initial mark `x` with `A(x) > B(x)`, the case `S = {x}`. -/
theorem switch_lemma_of_ge (hA : A.Legal) (hB : B.Legal) (hS : ∀ s ∈ S, B s ≤ A s) :
    -- (a)
    ((∀ D, Run A B S D ↔ D = finalMarks A B S) ∧
      (switch S (A, B)).1.Legal ∧ (switch S (A, B)).2.Legal) ∧
    -- (b)
    ((∀ e ∈ finalMarks A B S, (switch S (A, B)).1 e = A e ∧ (switch S (A, B)).2 e = B e) ∧
      ∀ s ∈ S, (switch S (A, B)).2 s ≤ (switch S (A, B)).1 s) ∧
    -- (c)
    (switch S (switch S (A, B)) = (A, B) ∧
      finalMarks (switch S (A, B)).1 (switch S (A, B)).2 S = finalMarks A B S) ∧
    -- (d), with both inequalities reversed
    (∀ z ∉ finalMarks A B S, (switch S (A, B)).1 z ≤ B z ∧ A z ≤ (switch S (A, B)).2 z) :=
  ⟨⟨fun _ => run_iff_eq_finalMarks_of_ge hA hB hS, legal_switch_fst hA hB S,
      legal_switch_snd hA hB S⟩,
    ⟨fun _ he => ⟨switch_fst_apply_of_mem S A B he, switch_snd_apply_of_mem S A B he⟩,
      fun _ hs => switch_snd_le_switch_fst hS hs⟩,
    ⟨switch_switch_of_ge hA hB hS, finalMarks_switch_of_ge hA hB hS⟩,
    fun _ hz => ⟨switch_fst_le_of_notMem hA hB hS hz, le_switch_snd_of_notMem hA hB hS hz⟩⟩

/-! ### One initial mark

With one initial mark `x`, as in the paper, one of `A x ≤ B x` and `B x ≤ A x` holds. So parts
(a), (b), and (c) of the Switch Lemma hold for every pair of legal rows: "The hypothesis (2.2)
only fixes the direction of the column bounds." Part (b) needs no hypothesis in any case; see
`StanleySwitch.switch_fst_apply_of_mem` and `StanleySwitch.switch_snd_apply_of_mem`. -/

/-- **Remark 2.6**, part (a): With one initial mark, the switch is well defined on every pair of
legal rows. -/
theorem run_singleton_iff_eq_finalMarks (hA : A.Legal) (hB : B.Legal) (x : α) :
    Run A B {x} C ↔ C = finalMarks A B {x} := by
  rcases le_total (A x) (B x) with h | h
  · exact run_iff_eq_finalMarks hA hB (by simpa using h)
  · exact run_iff_eq_finalMarks_of_ge hA hB (by simpa using h)

/-- **Remark 2.6**, part (c): With one initial mark, the switch on the output `(A', B')` has the
same final set of marks as the switch on `(A, B)`, for every pair of legal rows. -/
theorem finalMarks_switch_singleton (hA : A.Legal) (hB : B.Legal) (x : α) :
    finalMarks (switch {x} (A, B)).1 (switch {x} (A, B)).2 {x} = finalMarks A B {x} := by
  rcases le_total (A x) (B x) with h | h
  · exact finalMarks_switch hA hB (by simpa using h)
  · exact finalMarks_switch_of_ge hA hB (by simpa using h)

/-- **Remark 2.6**, part (c): With one initial mark, the switch is an involution on the pairs of
legal rows. -/
theorem switch_switch_singleton (hA : A.Legal) (hB : B.Legal) (x : α) :
    switch {x} (switch {x} (A, B)) = (A, B) := by
  rcases le_total (A x) (B x) with h | h
  · exact switch_switch hA hB (by simpa using h)
  · exact switch_switch_of_ge hA hB (by simpa using h)

end StanleySwitch

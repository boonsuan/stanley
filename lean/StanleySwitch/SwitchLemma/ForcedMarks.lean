/-
Copyright (c) 2026 Ho Boon Suan. Released under the MIT license as described in the file LICENSE.
-/
module

public import StanleySwitch.SwitchLemma.Crossing
public import StanleySwitch.SwitchLemma.Persistence

/-!
# Forced marks stay forced

This file formalizes Section 3.4, "Forced marks stay forced", of the paper
*An injection for Stanley's inequality*.

The paper calls a set `M` of marks *reachable* if some run of the switch arrives at it, and
Proposition 3.5 has three parts: (i) the invariant (3.3) holds for every reachable set; (ii) a
letter `f` that is forced at a reachable set `M` has `p_M(f) < q_M(f)`; (iii) if two different
letters are forced at a reachable set `M`, then each of them is still forced after the other one
has been marked.

Here we do not introduce reachable sets. Parts (ii) and (iii) use only that the invariant holds
for `M`, and we state them with this hypothesis. Part (i) becomes two statements: The invariant
holds for the initial marks, and it is preserved when a forced letter is marked. The hypothesis
(2.2) of the Switch Lemma, `A(s) ≤ B(s)` for every initial mark `s`, is used only for the first
of these two statements.

## Main statements

* `StanleySwitch.invariant_of_forall_le`: Proposition 3.5(i) for the initial marks.
* `StanleySwitch.Invariant.insert`: Proposition 3.5(i), the step.
* `StanleySwitch.Run.invariant`: Proposition 3.5(i) for the final set of marks.
* `StanleySwitch.Forced.coord_lt`: Proposition 3.5(ii).
* `StanleySwitch.Forced.insert`: Proposition 3.5(iii).
-/

@[expose] public section

open Finset

namespace StanleySwitch

variable {α : Type*} {n : ℕ} [Fintype α] [DecidableEq α] [Preorder α]
variable {A B : Row α n} {M S C : Finset α} {f g : α}

omit [Preorder α] in
/-- **Proposition 3.5(i)** for the initial marks: The hypothesis (2.2) of the Switch Lemma
implies the invariant (3.3) for the set `S`.

The proof marks the letters of `S` one at a time, and applies Lemma 3.4 at every step. In the
paper `S = {x}`, and this is one step: from no marks at all to the mark `x`. -/
theorem invariant_of_forall_le (hS : ∀ s ∈ S, A s ≤ B s) : Invariant A B S := by
  -- The claim of the paper: `p_T(s) ≤ q_T(s)` for every `s ∈ S` and every `T ⊆ S`.
  have key : ∀ T : Finset α, T ⊆ S → ∀ s ∈ S, A.coord T s ≤ B.coord T s := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
      intro _ s hs
      have h : (A s : ℕ) ≤ B s := hS s hs
      rw [Row.coord_empty, Row.coord_empty]
      omega
    | insert t T ht ih =>
      intro hT s hs
      have ih' := ih ((subset_insert t T).trans hT)
      exact persistence ht (ih' t (hT (mem_insert_self t T))) (ih' s hs)
  exact key S Subset.rfl

/-- **Proposition 3.5(ii)**. If the invariant holds for `M` and the letter `f` is forced at `M`,
then `p_M(f) < q_M(f)`. -/
theorem Forced.coord_lt (hA : A.Legal) (hB : B.Legal) (hM : Invariant A B M)
    (hf : Forced A B M f) : A.coord M f < B.coord M f := by
  obtain ⟨-, u, v, huv, hfuv⟩ := hf
  have hone := huv.mem_iff_notMem hA hB
  have hnot : u ∉ M ∨ v ∉ M := (em (u ∈ M)).symm.imp_right hone.1
  -- The chain (3.5) contains both `p_M(u) < q_M(u)` and `p_M(v) < q_M(v)`.
  obtain ⟨h1, h2, h3⟩ := coord_chain hA hB huv.lt hnot (huv.coord_le hA hB hM)
  rcases hfuv with rfl | rfl
  · exact h1.trans_le h2
  · exact h2.trans_lt h3

/-- **Proposition 3.5(i)**, the step: The invariant (3.3) is preserved when a forced letter is
marked. -/
theorem Invariant.insert (hA : A.Legal) (hB : B.Legal) (hM : Invariant A B M)
    (hf : Forced A B M f) : Invariant A B (insert f M) := by
  have hpq := (hf.coord_lt hA hB hM).le
  intro e he
  rcases mem_insert.1 he with rfl | he
  · exact persistence hf.notMem hpq hpq
  · exact persistence hf.notMem hpq (hM e he)

/-- **Proposition 3.5(i)** for the final set of marks: If the invariant (3.3) holds at some
point of a run, it holds for the final set of marks of this run. -/
theorem Run.invariant (hA : A.Legal) (hB : B.Legal) (h : Run A B M C) (hM : Invariant A B M) :
    Invariant A B C := by
  induction h with
  | stop => exact hM
  | mark hf _ ih => exact ih (hM.insert hA hB hf)

/-- **Proposition 3.5(iii)** (Forced marks stay forced). If the invariant holds for `M`, and two
different letters `f` and `g` are both forced at `M`, then `f` is forced at `M ∪ {g}`. -/
theorem Forced.insert (hA : A.Legal) (hB : B.Legal) (hM : Invariant A B M)
    (hf : Forced A B M f) (hg : Forced A B M g) (hfg : f ≠ g) :
    Forced A B (insert g M) f := by
  have hgM := hg.notMem
  have hpq := (hg.coord_lt hA hB hM).le
  obtain ⟨hfM, u, v, huv, hfuv⟩ := hf
  have hone := huv.mem_iff_notMem hA hB
  refine ⟨fun hmem => (mem_insert.1 hmem).elim hfg hfM, u, v, ?_, hfuv⟩
  -- The letter `g` is unmarked and different from `f`, so it is neither `u` nor `v`.
  have hgu : u ≠ g := by
    rintro rfl
    exact hfuv.elim hfg fun hfv => hfM (hfv ▸ not_not.1 (mt hone.2 hgM))
  have hgv : v ≠ g := by
    rintro rfl
    exact hfuv.elim (fun hfu => hfM (hfu ▸ hone.2 hgM)) hfg
  -- So exactly one of `u` and `v` is marked in `M ∪ {g}`, and the crossing criterion applies
  -- to the comparison that Lemma 3.4 provides.
  refine (trialViolates_iff hA hB (hM.insert hA hB hg) huv.lt ?_).2
    (persistence hgM hpq (huv.coord_le hA hB hM))
  simp only [mem_insert, hgu, hgv, false_or]
  exact hone

end StanleySwitch

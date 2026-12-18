/-
Copyright (c) 2026 Ho Boon Suan. Released under the MIT license as described in the file LICENSE.
-/
module

public import Mathlib.Data.List.TFAE
public import Mathlib.Order.Cover
public import Mathlib.SetTheory.Cardinal.Finite

/-!
# An injection for Stanley's inequality: the statements

This file states the main results of the paper *An injection for Stanley's inequality* that are
proved in this repository. It is self-contained: It imports only Mathlib, it defines every notion
that its statements use, and the definitions contain no proofs. The proofs are in `Solution.lean`
and in the library `StanleySwitch`. The tool `lake comparator`, configured by `comparator.json`,
checks that `Solution.lean` proves exactly these statements, with no axioms beyond `propext`,
`Classical.choice`, and `Quot.sound`.

So, to know what has been proved, it suffices to read this file.

## Conventions

* A *row* of a finite poset `α` with `n` columns is a bijection `A : α ≃ Fin n`. The number
  `A v` is the column of the letter `v`. **Columns are counted from `0`** here, and from `1` in
  the paper. A row is *legal*, that is, a linear extension, if it is strictly monotone.
* A *linear extension* of `α` is a legal row with `Fintype.card α` columns. **Positions of
  linear extensions are counted from `1`, as in the paper**: `linExt x k` is the set that the
  paper calls `𝓔_k`.
* The poset with a blank added (Section 4.1 of the paper) is `α ⊕ Unit`, with Mathlib's order on
  a disjoint sum, in which elements of different summands are incomparable. The blank is
  `Sum.inr ()`, and the letter `v` of `α` is `Sum.inl v`.
* The paper assumes `1 < k < n` in Theorems 1.2, 1.3, and 1.5 and throughout Section 6. Except
  for `equality_cases`, which keeps this hypothesis and needs it, the statements below hold for
  every natural number `k`, because the sets `𝓔_k` are empty for positions that do not exist. Here
  `k - 1` is subtraction of natural numbers, so `𝓔_{k-1}` is `𝓔_0 = ∅` for `k ≤ 1`.

## Correspondence with the paper

| Paper | Here |
|---|---|
| Definition 2.1, the rows `A_M` and `B_M` | `IsTrialRow M A B` and `IsTrialRow M B A` |
| Definition 2.3, runs of the switch | `Run` |
| Definition 2.3, output and final set of marks | `IsSwitchOutput` |
| Theorem 2.5, the Switch Lemma | `switch_lemma` |
| Section 4.1, the rows `□W` and `W□` | `IsBlankLeft W`, `IsBlankRight W` |
| Section 1.3, the sets `𝓔_k` | `linExt x k` |
| Definition 4.1, `Φ(G, H) = (U, V)` | `IsPhi x G H U V` |
| Theorem 1.3, without the running times | `phi_exists_unique`, `phi_injective` |
| Proposition 4.4, the test for the image | `image_test` |
| Proposition 4.5, missed pairs and marks | `missed_iff` |
| Section 1.4, the defect counts the missed pairs | `defect_eq_card_missed` |
| Theorem 5.1, the cases of equality | `equality_cases` |
| Section 6, the sets `L_{uv}` and `R_{uv}` | `lSet U V u v`, `rSet U V u v` |
| Definition 6.1, admissible sets | `IsAdmissible U V x F` |
| Theorem 6.3, the marks without the switch | `largest_admissible` |
| Theorem 1.5, which pairs are missed | `missed_iff_rectangles` |
| Theorem 6.5, certificate graphs | `IsCertificateGraph`, `missed_iff_certificate_graph` |
| Theorem 6.9, a lower bound for the defect | `defect_lower_bound` |
| Theorem 7.1, the rank inequality | `rank_inequality` |
| Theorem 1.2, Stanley's inequality | `stanley_inequality` |

The running times in Theorem 1.3(a) and (b), Corollary 1.4 on the class `#P`, and the claims of
Theorem 7.2 on polynomial time and `#P` are not formalized.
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
  sorry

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

/-- **Theorem 1.3** and **Proposition 4.2**, first part: `Φ` is a well-defined map from
`𝓔_{k-1} × 𝓔_{k+1}` to `𝓔_k × 𝓔_k`. For every `(G, H) ∈ 𝓔_{k-1} × 𝓔_{k+1}` there is exactly one
pair `(U, V)` with `Φ(G, H) = (U, V)`, and it lies in `𝓔_k × 𝓔_k`. -/
theorem phi_exists_unique [Fintype α] [DecidableEq α] [PartialOrder α] (x : α) {k : ℕ}
    {G H : α ≃ Fin (Fintype.card α)} (hG : G ∈ linExt x (k - 1)) (hH : H ∈ linExt x (k + 1)) :
    ∃ U V, IsPhi x G H U V ∧ U ∈ linExt x k ∧ V ∈ linExt x k ∧
      ∀ U' V', IsPhi x G H U' V' → U' = U ∧ V' = V := by
  sorry

/-- **Theorem 1.3** and **Proposition 4.2**, second part: `Φ` is injective on
`𝓔_{k-1} × 𝓔_{k+1}`. -/
theorem phi_injective [Fintype α] [DecidableEq α] [PartialOrder α] (x : α) {k : ℕ}
    {G H G' H' U V : α ≃ Fin (Fintype.card α)}
    (hG : G ∈ linExt x (k - 1)) (hH : H ∈ linExt x (k + 1))
    (hG' : G' ∈ linExt x (k - 1)) (hH' : H' ∈ linExt x (k + 1))
    (h : IsPhi x G H U V) (h' : IsPhi x G' H' U V) : G = G' ∧ H = H' := by
  sorry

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
  sorry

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
  sorry

/-- **The defect counts the missed pairs** (Section 1.4). The number of pairs in `𝓔_k × 𝓔_k`
that do not lie in the image of `Φ` is the defect `a_k² - a_{k-1} a_{k+1}` of Stanley's
inequality, where `a_k` is the number of elements of `𝓔_k`. -/
theorem defect_eq_card_missed [Fintype α] [DecidableEq α] [PartialOrder α] (x : α) (k : ℕ) :
    Nat.card {P : (α ≃ Fin (Fintype.card α)) × (α ≃ Fin (Fintype.card α)) //
        P.1 ∈ linExt x k ∧ P.2 ∈ linExt x k ∧
          ¬∃ G ∈ linExt x (k - 1), ∃ H ∈ linExt x (k + 1), IsPhi x G H P.1 P.2} =
      Nat.card (linExt x k) ^ 2 - Nat.card (linExt x (k - 1)) * Nat.card (linExt x (k + 1)) := by
  sorry

/-! ## The cases of equality (Section 5) -/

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
  sorry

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

/-- **Theorem 6.3** (The marks, without the switch). With the notation of `image_test`, the set
of letters of `α` that are not in the final set of marks `C` is admissible, and it contains every
admissible set. -/
theorem largest_admissible [Fintype α] [DecidableEq α] [PartialOrder α] (x : α) {k : ℕ}
    {U V : α ≃ Fin (Fintype.card α)} (hU : U ∈ linExt x k) (hV : V ∈ linExt x k)
    {A B A' B' : α ⊕ Unit ≃ Fin (Fintype.card α + 1)} {C : Finset (α ⊕ Unit)}
    (hA : IsBlankRight U A) (hB : IsBlankLeft V B) (hC : IsSwitchOutput {Sum.inl x} A B C A' B') :
    IsAdmissible U V x {y | Sum.inl y ∉ C} ∧
      ∀ F, IsAdmissible U V x F → ∀ y ∈ F, Sum.inl y ∉ C := by
  sorry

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
  sorry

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

/-- **Theorem 6.5** (Certificate graph). Let `(U, V) ∈ 𝓔_k × 𝓔_k`. The pair `(U, V)` is missed by
`Φ` if and only if it has a certificate graph. -/
theorem missed_iff_certificate_graph [Fintype α] [DecidableEq α] [PartialOrder α] (x : α)
    {k : ℕ} {U V : α ≃ Fin (Fintype.card α)} (hU : U ∈ linExt x k) (hV : V ∈ linExt x k) :
    (¬∃ G ∈ linExt x (k - 1), ∃ H ∈ linExt x (k + 1), IsPhi x G H U V) ↔
      ∃ D E, IsCertificateGraph U V x D E := by
  sorry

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
  sorry

/-! ## The rank inequality (Section 7) -/

/-- **Theorem 7.1** (Rank inequality; Virtanen). Put `a_0 = 0`. For `1 ≤ i < j`,
`(j - 1) a_i a_{j-1} ≥ ((i - 1) a_{i-1} + (j - i) a_i) a_j`. (The paper also assumes `j ≤ n`;
for `j > n` the right side is `0`.) -/
theorem rank_inequality [Fintype α] [PartialOrder α] (x : α) {i j : ℕ} (hi : 1 ≤ i)
    (hij : i < j) :
    ((i - 1) * Nat.card (linExt x (i - 1)) + (j - i) * Nat.card (linExt x i)) *
        Nat.card (linExt x j) ≤
      (j - 1) * Nat.card (linExt x i) * Nat.card (linExt x (j - 1)) := by
  sorry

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
  sorry

end StanleyInjection

/-
Copyright (c) 2026 Ho Boon Suan. Released under the MIT license as described in the file LICENSE.
-/
module

public import Mathlib.Data.Set.Card
public import StanleySwitch.Injection

/-!
# Stanley's inequality

This file derives Theorem 1.2 of the paper *An injection for Stanley's inequality* from the
injection `Φ` of `StanleySwitch.Injection`, and it shows that the defect of the inequality is the
number of pairs that `Φ` misses.

Recall that positions are counted from `0` here: `linExtAt n x k` is the set of linear
extensions with `x` in position `k`, which the paper calls `𝓔_{k+1}`, and its number of elements
is the number `a_{k+1}` of the paper. So the inequality `a_k² ≥ a_{k-1} a_{k+1}` for `1 < k < n`
reads

  `(linExtAt n x k).ncard * (linExtAt n x (k + 2)).ncard ≤ (linExtAt n x (k + 1)).ncard ^ 2`

for every natural number `k`.

## Main statements

* `StanleySwitch.stanley_inequality`: Theorem 1.2, Stanley's inequality.
* `StanleySwitch.ncard_missed`: the defect `a_j² - a_{j-1} a_{j+1}` is the number of pairs in
  `𝓔_j × 𝓔_j` that do not lie in the image of `Φ`. This is the counting statement behind
  Corollary 1.4. That the missed pairs can be recognized in polynomial time, which is what
  membership in `#P` requires, is not formalized.
-/

@[expose] public section

namespace StanleySwitch

variable {α : Type*} {n : ℕ} [Preorder α]

/-- **Theorem 1.2** (Stanley's inequality). Let `x` be an element of a finite poset, and let
`a_j` be the number of linear extensions in which `x` is in position `j`, counted from `1`.
Then `a_{j-1} a_{j+1} ≤ a_j²`. The statement below is the case `j = k + 2`, since
`linExtAt n x k` has `a_{k+1}` elements.

The proof is the last sentence of the proof of Theorem 1.3: An injection from a set with
`a_{j-1} a_{j+1}` elements into a set with `a_j²` elements exists only if
`a_{j-1} a_{j+1} ≤ a_j²`. -/
theorem stanley_inequality [Finite α] (x : α) (k : ℕ) :
    (linExtAt n x k).ncard * (linExtAt n x (k + 2)).ncard ≤ (linExtAt n x (k + 1)).ncard ^ 2 := by
  classical
  have := Fintype.ofFinite α
  rw [sq, ← Set.ncard_prod, ← Set.ncard_prod]
  exact Set.ncard_le_ncard_of_injOn (phi x) (phi_mapsTo x k) (phi_injOn x k)

/-- **The defect counts the missed pairs.** The number of pairs in `𝓔_j × 𝓔_j` that do not lie
in the image of `Φ` is the defect `a_j² - a_{j-1} a_{j+1}` of Stanley's inequality. As in
`StanleySwitch.stanley_inequality`, the statement below is the case `j = k + 2`. -/
theorem ncard_missed [Fintype α] [DecidableEq α] (x : α) (k : ℕ) :
    ((linExtAt n x (k + 1) ×ˢ linExtAt n x (k + 1)) \
        phi x '' (linExtAt n x k ×ˢ linExtAt n x (k + 2))).ncard =
      (linExtAt n x (k + 1)).ncard ^ 2 - (linExtAt n x k).ncard * (linExtAt n x (k + 2)).ncard := by
  rw [Set.ncard_sdiff (phi_mapsTo x k).image_subset, (phi_injOn x k).ncard_image,
    Set.ncard_prod, Set.ncard_prod, sq]

end StanleySwitch

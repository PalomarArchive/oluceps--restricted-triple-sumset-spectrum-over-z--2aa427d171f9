/-
Copyright (c) 2026 Secia Y. Ng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Secia Y. Ng
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Int.Basic

/-!
# The restricted triple sumset spectrum

This is the statement to audit. `sums j A` is copied character for character from
`MathFruit/RestrictedSums/Basic.lean`, with the same imports, so that it elaborates
identically to its counterpart on the solution side. Comparator identifies the two by name.
The `sorry` below is deliberate.
-/

@[expose] public section

open scoped BigOperators

namespace MathFruit.RestrictedSums

/-- Distinct sums of `j` distinct elements of `A`. -/
def sums (j : ℕ) (A : Finset ℤ) : Finset ℤ :=
  (A.powersetCard j).image (fun U => ∑ u ∈ U, u)

/-- For `k ≥ 3`, a natural number `m` is the number of distinct sums of three distinct
elements of some `k`-element set of integers exactly when `3 * k - 8 ≤ m ≤ k.choose 3`. -/
theorem spectrum_three (k m : ℕ) (hk : 3 ≤ k) :
    (∃ A : Finset ℤ, A.card = k ∧ (sums 3 A).card = m) ↔
      3 * k - 8 ≤ m ∧ m ≤ k.choose 3 := by
  sorry

end MathFruit.RestrictedSums

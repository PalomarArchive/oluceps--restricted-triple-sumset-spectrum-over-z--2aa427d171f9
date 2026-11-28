/-
Copyright (c) 2026 Secia Y. Ng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Secia Y. Ng
-/
module

public import MathFruit

/-!
# Proof of the advertised statement

`spectrum_three` below repeats the statement in `Challenge.lean` and proves it from the library
theorem `exists_card_sums_three_eq_iff`. Comparator checks that the statements agree and that the
proof uses only `propext`, `Classical.choice` and `Quot.sound`.
-/

public section

namespace MathFruit.RestrictedSums

/-- For `k ≥ 3`, a natural number `m` is the number of distinct sums of three distinct
elements of some `k`-element set of integers exactly when `3 * k - 8 ≤ m ≤ k.choose 3`. -/
theorem spectrum_three (k m : ℕ) (hk : 3 ≤ k) :
    (∃ A : Finset ℤ, A.card = k ∧ (sums 3 A).card = m) ↔
      3 * k - 8 ≤ m ∧ m ≤ k.choose 3 :=
  exists_card_sums_three_eq_iff k m hk

end MathFruit.RestrictedSums

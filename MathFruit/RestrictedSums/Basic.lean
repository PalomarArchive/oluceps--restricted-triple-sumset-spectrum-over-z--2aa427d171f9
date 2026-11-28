import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Int.Basic

open scoped BigOperators

namespace MathFruit.RestrictedSums

/-- Distinct sums of `j` distinct elements of `A`. -/
def sums (j : ℕ) (A : Finset ℤ) : Finset ℤ :=
  (A.powersetCard j).image (fun U => ∑ u ∈ U, u)

theorem sums_insert {j : ℕ} {A : Finset ℤ} {t : ℤ} (ht : t ∉ A) :
    sums (j + 1) (insert t A) = sums (j + 1) A ∪ (sums j A).image (t + ·) := by
  rw [sums, Finset.powersetCard_succ_insert ht, Finset.image_union]
  congr 1
  rw [Finset.image_image, sums, Finset.image_image]
  apply Finset.image_congr
  intro U hU
  change ∑ u ∈ insert t U, u = t + ∑ u ∈ U, u
  exact Finset.sum_insert (fun h => ht ((Finset.mem_powersetCard.mp hU).1 h))

theorem sums_one (A : Finset ℤ) : sums 1 A = A := by
  ext x
  simp only [sums, Finset.mem_image, Finset.mem_powersetCard]
  constructor
  · rintro ⟨U, ⟨hU, hc⟩, hsum⟩
    obtain ⟨u, rfl⟩ := Finset.card_eq_one.mp hc
    simp only [Finset.sum_singleton] at hsum
    exact hsum ▸ hU (Finset.mem_singleton_self u)
  · intro hx
    exact ⟨{x}, ⟨Finset.singleton_subset_iff.mpr hx, Finset.card_singleton x⟩,
      Finset.sum_singleton _ _⟩

end MathFruit.RestrictedSums

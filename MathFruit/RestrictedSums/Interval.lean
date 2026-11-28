/-
Copyright (c) 2026 Secia Y. Ng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Secia Y. Ng
-/
module

public import MathFruit.RestrictedSums.Basic
public import Mathlib.Data.Int.Interval

public section

namespace MathFruit.RestrictedSums

open Finset

private theorem ico_succ (n : ℕ) :
    Ico (0 : ℤ) (↑(n + 1) : ℤ) = insert (n : ℤ) (Ico 0 (n : ℤ)) := by
  ext x
  simp only [mem_Ico, mem_insert, Nat.cast_add, Nat.cast_one]
  omega

private theorem ico_eq_icc (n : ℕ) : Ico (0 : ℤ) (n : ℤ) = Icc 0 ((n : ℤ) - 1) := by
  ext x
  simp only [mem_Ico, mem_Icc]
  omega

private theorem image_add_icc (t a b : ℤ) :
    (Icc a b).image (t + ·) = Icc (t + a) (t + b) := by
  ext x
  simp only [mem_image, mem_Icc]
  constructor
  · rintro ⟨y, hy, rfl⟩
    omega
  · intro hx
    exact ⟨x - t, by omega, by omega⟩

private theorem icc_union_icc {a b c d : ℤ} (hac : a ≤ c) (hbd : b ≤ d)
    (hcb : c ≤ b + 1) : Icc a b ∪ Icc c d = Icc a d := by
  ext x
  simp only [mem_union, mem_Icc]
  omega

private theorem sums_two_ico (n : ℕ) (hn : 2 ≤ n) :
    sums 2 (Ico (0 : ℤ) (n : ℤ)) = Icc 1 (2 * (n : ℤ) - 3) := by
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    have ht : (n : ℤ) ∉ Ico (0 : ℤ) (n : ℤ) := by simp
    rw [ico_succ, sums_insert (j := 1) ht, ih, sums_one, ico_eq_icc, image_add_icc,
      icc_union_icc (by omega) (by omega) (by omega)]
    congr 1
    omega

private theorem sums_three_ico (n : ℕ) (hn : 3 ≤ n) :
    sums 3 (Ico (0 : ℤ) (n : ℤ)) = Icc 3 (3 * (n : ℤ) - 6) := by
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    have ht : (n : ℤ) ∉ Ico (0 : ℤ) (n : ℤ) := by simp
    rw [ico_succ, sums_insert (j := 2) ht, ih, sums_two_ico n (by omega), image_add_icc,
      icc_union_icc (by omega) (by omega) (by omega)]
    congr 1
    omega

private theorem card_icc_union_icc {a b c d : ℤ} (hac : a ≤ c) :
    (Icc a b ∪ Icc c d).card = (Icc a b).card +
      min (d + 1 - c).toNat (d - b).toNat := by
  have hdiff : Icc c d \ Icc a b = Icc (max c (b + 1)) d := by
    ext x
    simp only [mem_sdiff, mem_Icc, max_le_iff]
    omega
  calc
    (Icc a b ∪ Icc c d).card = (Icc a b).card + (Icc c d \ Icc a b).card := by
      rw [Nat.add_comm, card_sdiff_add_card, union_comm]
    _ = _ := by
      rw [hdiff, Int.card_Icc (max c (b + 1)) d]
      rcases le_total c (b + 1) with h | h
      · rw [max_eq_right h, min_eq_right (by omega)]
        omega
      · rw [max_eq_left h, min_eq_left (by omega)]

/-- For `n ≥ 3`, some `n`-element set of integers has `2 * n - 3` pair sums and `3 * n - 8`
triple sums. The witness is `{0, …, n - 1}`. -/
theorem interval_witness (n : ℕ) (hn : 3 ≤ n) :
    ∃ A : Finset ℤ, A.card = n ∧ (sums 2 A).card = 2 * n - 3 ∧
      (sums 3 A).card = 3 * n - 8 := by
  refine ⟨Ico (0 : ℤ) (n : ℤ), by simp, ?_, ?_⟩
  · rw [sums_two_ico n (by omega), Int.card_Icc]
    omega
  · rw [sums_three_ico n hn, Int.card_Icc]
    omega

/-- For `3 ≤ n ≤ u`, some `(n + 1)`-element set of integers has
`(2 * n - 3) + min n (u + 2 - n)` pair sums and `(3 * n - 8) + min (2 * n - 3) (u + 3 - n)`
triple sums. The witness is `{0, …, n - 1} ∪ {u}`. -/
theorem interval_extension_witness (n u : ℕ) (hn : 3 ≤ n) (hnu : n ≤ u) :
    ∃ A : Finset ℤ, A.card = n + 1 ∧ (sums 2 A).card = (2 * n - 3) + min n (u + 2 - n) ∧
      (sums 3 A).card = (3 * n - 8) + min (2 * n - 3) (u + 3 - n) := by
  let B := Ico (0 : ℤ) (n : ℤ)
  have ht : (u : ℤ) ∉ B := by
    simp only [B, mem_Ico]
    omega
  have htwo : sums 2 B = Icc 1 (2 * (n : ℤ) - 3) := sums_two_ico n (by omega)
  have hthree : sums 3 B = Icc 3 (3 * (n : ℤ) - 6) := sums_three_ico n (by omega)
  refine ⟨insert (u : ℤ) B, ?_, ?_, ?_⟩
  · rw [card_insert_of_notMem ht]
    simp [B]
  · rw [sums_insert (j := 1) ht, htwo, sums_one, show B = Icc 0 ((n : ℤ) - 1) from
      ico_eq_icc n, image_add_icc, card_icc_union_icc (by omega), Int.card_Icc]
    congr 1
    · omega
    · congr 1 <;> omega
  · rw [sums_insert (j := 2) ht, hthree, htwo, image_add_icc,
      card_icc_union_icc (by omega), Int.card_Icc]
    congr 1
    · omega
    · congr 1 <;> omega

end MathFruit.RestrictedSums

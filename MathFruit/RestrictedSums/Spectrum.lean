/-
Copyright (c) 2026 Secia Y. Ng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Secia Y. Ng
-/
module

public import MathFruit.RestrictedSums.Bounds
public import MathFruit.RestrictedSums.Interval
public import MathFruit.RestrictedSums.Lift
public import Mathlib.Logic.Relation

public section

namespace MathFruit.RestrictedSums

open Relation

private abbrev Counts := ℕ × ℕ

private def counts (A : Finset ℤ) : Counts := ((sums 2 A).card, (sums 3 A).card)

private def Realizes (n : ℕ) (p : Counts) : Prop :=
  ∃ A : Finset ℤ, A.card = n ∧ counts A = p

private def Step (n : ℕ) (p q : Counts) : Prop :=
  Realizes n p ∧ Realizes n q ∧ p.1 ≤ q.1 ∧ q.1 ≤ p.1 + 1 ∧ p.2 ≤ q.2 ∧ q.2 ≤ p.2 + 1

private abbrev Path (n : ℕ) := ReflTransGen (Step n)

private def leastCounts (n : ℕ) : Counts := (2 * n - 3, 3 * n - 8)

private def greatestCounts (n : ℕ) : Counts := (n.choose 2, n.choose 3)

private theorem five_path : Path 5 (leastCounts 5) (greatestCounts 5) := by
  change Path 5 (7, 7) (10, 10)
  have h7 : Realizes 5 (7, 7) :=
    ⟨{0, 1, 2, 3, 4}, by decide, by decide⟩
  have h8 : Realizes 5 (8, 8) :=
    ⟨{0, 1, 2, 3, 5}, by decide, by decide⟩
  have h9 : Realizes 5 (9, 9) :=
    ⟨{0, 1, 2, 3, 6}, by decide, by decide⟩
  have h10 : Realizes 5 (10, 10) :=
    ⟨{0, 1, 2, 4, 8}, by decide, by decide⟩
  exact ((ReflTransGen.single ⟨h7, h8, by decide, by decide, by decide, by decide⟩).tail
    ⟨h8, h9, by decide, by decide, by decide, by decide⟩).tail
    ⟨h9, h10, by decide, by decide, by decide, by decide⟩

private def liftLow (n : ℕ) (p : Counts) : Counts := (p.1 + n, p.1 + p.2 - 1)

private def liftHigh (n : ℕ) (p : Counts) : Counts := (p.1 + n, p.1 + p.2)

private theorem lift_realizes {n : ℕ} (hn : 5 ≤ n) {p : Counts} (hp : Realizes n p) :
    Realizes (n + 1) (liftLow n p) ∧ Realizes (n + 1) (liftHigh n p) := by
  obtain ⟨A, hA, rfl⟩ := hp
  obtain ⟨B, C, hB, hC, h₂B, h₂C, h₃B, h₃C⟩ := lift_witnesses A (by omega)
  refine ⟨⟨B, by omega, ?_⟩, ⟨C, by omega, ?_⟩⟩
  · apply Prod.ext <;> simp only [counts, liftLow] <;> omega
  · apply Prod.ext <;> simp only [counts, liftHigh] <;> omega

private theorem lift_path {n : ℕ} (hn : 5 ≤ n) {p q : Counts} (hpq : Path n p q) :
    Path (n + 1) (liftHigh n p) (liftHigh n q) := by
  induction hpq with
  | refl => exact .refl
  | @tail a b _ hab ih =>
    obtain ⟨ha, hb, h₁, h₂, h₃, h₄⟩ := hab
    -- Repeating a profile would make its lower lift go down from its higher lift.
    by_cases heq : a = b
    · rwa [← heq]
    have hincrease : a.1 + a.2 < b.1 + b.2 := by
      by_contra! h
      apply heq
      exact Prod.ext (by omega) (by omega)
    obtain ⟨_, haHigh⟩ := lift_realizes hn ha
    obtain ⟨hbLow, hbHigh⟩ := lift_realizes hn hb
    have hcross : Step (n + 1) (liftHigh n a) (liftLow n b) := by
      refine ⟨haHigh, hbLow, ?_, ?_, ?_, ?_⟩ <;> simp only [liftLow, liftHigh] <;> omega
    have hfinish : Step (n + 1) (liftLow n b) (liftHigh n b) := by
      refine ⟨hbLow, hbHigh, ?_, ?_, ?_, ?_⟩ <;> simp only [liftLow, liftHigh] <;> omega
    exact (ih.tail hcross).tail hfinish

private def intervalCounts (n u : ℕ) : Counts :=
  (2 * n - 3 + min n (u + 2 - n), 3 * n - 8 + min (2 * n - 3) (u + 3 - n))

private theorem interval_path_to {n : ℕ} (hn : 5 ≤ n) {u : ℕ} (hu : n ≤ u) :
    Path (n + 1) (intervalCounts n n) (intervalCounts n u) := by
  have witness (u : ℕ) (hu : n ≤ u) : Realizes (n + 1) (intervalCounts n u) := by
    obtain ⟨A, hA, h₂, h₃⟩ := interval_extension_witness n u (by omega) hu
    exact ⟨A, hA, Prod.ext h₂ h₃⟩
  induction u, hu using Nat.le_induction with
  | base => exact .refl
  | @succ u hu ih =>
    apply ih.tail
    refine ⟨witness u hu, witness (u + 1) (by omega), ?_, ?_, ?_, ?_⟩ <;>
      simp only [intervalCounts] <;> omega

private theorem interval_path {n : ℕ} (hn : 5 ≤ n) :
    Path (n + 1) (leastCounts (n + 1)) (liftHigh n (leastCounts n)) := by
  have hstart : intervalCounts n n = leastCounts (n + 1) := by
    apply Prod.ext <;> simp only [intervalCounts, leastCounts] <;> omega
  have hend : intervalCounts n (3 * n - 6) = liftHigh n (leastCounts n) := by
    apply Prod.ext <;> simp only [intervalCounts, liftHigh, leastCounts] <;> omega
  rw [← hstart, ← hend]
  exact interval_path_to hn (by omega)

private theorem liftHigh_greatest (n : ℕ) :
    liftHigh n (greatestCounts n) = greatestCounts (n + 1) := by
  apply Prod.ext
  · simp only [liftHigh, greatestCounts]
    rw [Nat.choose_succ_succ' n 1, Nat.choose_one_right, Nat.add_comm]
  · exact (Nat.choose_succ_succ' n 2).symm

private theorem spectrum_path (n : ℕ) (hn : 5 ≤ n) :
    Path n (leastCounts n) (greatestCounts n) := by
  induction n, hn using Nat.le_induction with
  | base => exact five_path
  | succ n hn ih =>
    have h := (interval_path hn).trans (lift_path hn ih)
    rwa [liftHigh_greatest] at h

private theorem path_visits {n m : ℕ} {p q : Counts} (hp : Realizes n p)
    (hpath : Path n p q) (hlo : p.2 ≤ m) (hhi : m ≤ q.2) :
    ∃ A : Finset ℤ, A.card = n ∧ (sums 3 A).card = m := by
  induction hpath with
  | refl =>
    obtain ⟨A, hA, hc⟩ := hp
    exact ⟨A, hA, by simpa [← le_antisymm hhi hlo, counts] using congrArg Prod.snd hc⟩
  | @tail a b _ hab ih =>
    by_cases hm : m ≤ a.2
    · exact ih hm
    · have heq : b.2 = m := by rw [Step] at hab; omega
      obtain ⟨A, hA, hc⟩ := hab.2.1
      exact ⟨A, hA, by simpa [heq, counts] using congrArg Prod.snd hc⟩

/-- For `k ≥ 3`, the possible sizes of the restricted triple sumset of a
`k`-element integer set are exactly `3 * k - 8` through `k.choose 3`. -/
theorem exists_card_sums_three_eq_iff (k m : ℕ) (hk : 3 ≤ k) :
    (∃ A : Finset ℤ, A.card = k ∧ (sums 3 A).card = m) ↔
      3 * k - 8 ≤ m ∧ m ≤ k.choose 3 := by
  constructor
  · rintro ⟨A, rfl, rfl⟩
    exact ⟨sums_three_lower_bound A hk, sums_three_upper_bound A⟩
  · rintro ⟨hlo, hhi⟩
    obtain ⟨A, hA, h₂, h₃⟩ := interval_witness k hk
    by_cases h : 5 ≤ k
    · have hstart : Realizes k (leastCounts k) := ⟨A, hA, Prod.ext h₂ h₃⟩
      exact path_visits hstart (spectrum_path k h) hlo hhi
    · have hend : k.choose 3 = 3 * k - 8 := by
        have hk' : k = 3 ∨ k = 4 := by omega
        rcases hk' with rfl | rfl <;> decide
      exact ⟨A, hA, by omega⟩

end MathFruit.RestrictedSums

import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Large prime divisors of a bounded integer (the counting half of Lemma 2.5)

A nonzero `D` with `|D| < 2^B` has fewer than `B / L + 1` prime divisors `p ≥ 2^L`; precisely,
`L * #{p ∣ D prime, 2^L ≤ p} < B`. Dividing by the number of primes in the sampling range bounds the
chance that a random such prime divides `D`.
-/

open Finset

namespace SS.Fast

theorem card_large_primeFactors (D L B : ℕ) (hD : D ≠ 0) (hB : D < 2 ^ B) :
    L * (D.primeFactors.filter fun p => 2 ^ L ≤ p).card < B := by
  set S := D.primeFactors.filter fun p => 2 ^ L ≤ p
  have hdvd : ∏ p ∈ S, p ∣ D :=
    (Finset.prod_dvd_prod_of_subset _ _ id (filter_subset _ _)).trans (Nat.prod_primeFactors_dvd D)
  have hle : ∏ p ∈ S, p ≤ D := Nat.le_of_dvd (Nat.pos_of_ne_zero hD) hdvd
  have hlow : (2 ^ L) ^ S.card ≤ ∏ p ∈ S, p := by
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod' fun p hp => (mem_filter.mp hp).2
  rw [← Nat.pow_mul] at hlow
  have : 2 ^ (L * S.card) < 2 ^ B := lt_of_le_of_lt (hlow.trans hle) hB
  exact (Nat.pow_lt_pow_iff_right Nat.one_lt_two).mp this

/-- The integer form: for `D : ℤ`, `D ≠ 0`, `|D| < 2^B`. -/
theorem card_large_prime_dvd (D : ℤ) (L B : ℕ) (hD : D ≠ 0) (hB : D.natAbs < 2 ^ B) (Q : Finset ℕ)
    (hQ : ∀ p ∈ Q, p.Prime ∧ 2 ^ L ≤ p) :
    L * (Q.filter fun p : ℕ => (p : ℤ) ∣ D).card < B := by
  have hsub : (Q.filter fun p : ℕ => (p : ℤ) ∣ D) ⊆ D.natAbs.primeFactors.filter fun p : ℕ => 2 ^ L ≤ p := by
    intro p hp
    obtain ⟨hpQ, hpD⟩ := mem_filter.mp hp
    obtain ⟨hpr, hpL⟩ := hQ p hpQ
    refine mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hpr, Int.natCast_dvd.mp hpD, by omega⟩, hpL⟩
  calc L * (Q.filter fun p : ℕ => (p : ℤ) ∣ D).card
      ≤ L * (D.natAbs.primeFactors.filter fun p : ℕ => 2 ^ L ≤ p).card := Nat.mul_le_mul_left _ (card_le_card hsub)
    _ < B := card_large_primeFactors _ L B (Int.natAbs_ne_zero.mpr hD) hB

end SS.Fast

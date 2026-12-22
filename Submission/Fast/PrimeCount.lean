import Mathlib.NumberTheory.Chebyshev
import Submission.Fast.PrimeDiv

/-!
# Enough primes in a dyadic range

From `2^M ≤ (M+1)·lcm(1..M)` and `lcm(1..M) = ∏_{p ≤ M} p^{⌊log_p M⌋} ≤ M^{π(M)}` (Mathlib), every
range `(m, M]` holds at least `(M - log₂(M+1)) / log₂ M - m` primes. Taken at `M = 2^(L+k)`,
`m = 2^L`, this gives the sampling range for the random-prime fingerprint.
-/

open Finset

namespace SS.Fast

theorem lcmUpto_le (M : ℕ) (hM : 1 ≤ M) : Nat.lcmUpto M ≤ M ^ (Nat.primesLE M).card := by
  rw [Nat.lcmUpto_eq_prod_pow_log, ← Finset.prod_const]
  refine Finset.prod_le_prod fun p hp => ?_
  have hpr := Nat.prime_of_mem_primesLE hp
  exact Nat.pow_log_le_self p (by omega)

/-- Primes in `(m, M]`. -/
def primesIn (m M : ℕ) : Finset ℕ := (Nat.primesLE M).filter fun p => m < p

theorem card_primesLE_le (m M : ℕ) : (Nat.primesLE M).card ≤ m + (primesIn m M).card := by
  have h := Finset.card_filter_add_card_filter_not (s := Nat.primesLE M) (fun p => m < p)
  have h2 : ((Nat.primesLE M).filter fun p => ¬ m < p).card ≤ m := by
    calc ((Nat.primesLE M).filter fun p => ¬ m < p).card ≤ (Finset.Icc 1 m).card := by
          refine card_le_card fun p hp => ?_
          obtain ⟨hp1, hp2⟩ := mem_filter.mp hp
          have := (Nat.prime_of_mem_primesLE hp1).one_le
          exact mem_Icc.mpr ⟨this, by omega⟩
      _ = m := by simp
  unfold primesIn; omega

/-- `2^M ≤ (M+1) · M^(m + #primes in (m, M])`. -/
theorem two_pow_le_primesIn (m M : ℕ) (hM : 1 ≤ M) :
    2 ^ M ≤ (M + 1) * M ^ (m + (primesIn m M).card) := by
  calc 2 ^ M ≤ (M + 1) * Nat.lcmUpto M := Chebyshev.two_pow_le_mul_lcmUpto M
    _ ≤ (M + 1) * M ^ (Nat.primesLE M).card := Nat.mul_le_mul_left _ (lcmUpto_le M hM)
    _ ≤ (M + 1) * M ^ (m + (primesIn m M).card) :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (card_primesLE_le m M))

/-- Dyadic form: `2^(L+k) ≤ (L+k+1) + (L+k) · (2^L + #primes in (2^L, 2^(L+k)])`. -/
theorem primesIn_dyadic (L k : ℕ) :
    2 ^ (L + k) ≤ (L + k + 1) + (L + k) * (2 ^ L + (primesIn (2 ^ L) (2 ^ (L + k))).card) := by
  set M := 2 ^ (L + k)
  set c := 2 ^ L + (primesIn (2 ^ L) M).card
  have hM : 1 ≤ M := Nat.one_le_two_pow
  have h := two_pow_le_primesIn (2 ^ L) M hM
  -- (M+1) ≤ 2^(L+k+1) and M^c = 2^((L+k)c)
  have h1 : M + 1 ≤ 2 ^ (L + k + 1) := by rw [pow_succ]; omega
  have h2 : M ^ c = 2 ^ ((L + k) * c) := by rw [← pow_mul]
  rw [h2] at h
  have h3 : 2 ^ M ≤ 2 ^ (L + k + 1 + (L + k) * c) := by
    rw [pow_add]; exact h.trans (Nat.mul_le_mul_right _ h1)
  exact (Nat.pow_le_pow_iff_right (by omega)).mp h3

/-- The fingerprint bound (Lemma 2.5, counting form): a nonzero `D` with `|D| < 2^B` is divisible by
fewer than `B / L` of the primes in `(2^L, 2^(L+k)]`, while that range holds, by `primesIn_dyadic`,
about `2^(L+k)/(L+k) - 2^L` primes. -/
theorem fingerprint_bound (D : ℤ) (hD : D ≠ 0) (L B k : ℕ) (hB : D.natAbs < 2 ^ B) :
    L * ((primesIn (2 ^ L) (2 ^ (L + k))).filter fun p : ℕ => (p : ℤ) ∣ D).card < B ∧
      2 ^ (L + k) ≤ (L + k + 1) + (L + k) * (2 ^ L + (primesIn (2 ^ L) (2 ^ (L + k))).card) := by
  refine ⟨card_large_prime_dvd D L B hD hB _ fun p hp => ?_, primesIn_dyadic L k⟩
  obtain ⟨h1, h2⟩ := mem_filter.mp hp
  exact ⟨Nat.prime_of_mem_primesLE h1, h2.le⟩

end SS.Fast

import Submission.Fast.PrimeCount
import Submission.Fast.Restriction

/-!
# Uniform random primes from a dyadic window

`primeSet L k` is the set of primes in `(2^L, 2^(L+k)]`.  When `2(L+k) ≤ 2^k` it has at least
`2^L - 2` elements, so a nonzero `D` with `|D| < 2^B` is divisible by a uniform member with probability
at most `B / (L (2^L - 2))`.
-/

open Finset

namespace SS.Fast

def primeSet (L k : ℕ) : Finset ℕ := primesIn (2 ^ L) (2 ^ (L + k))

theorem mem_primeSet {L k p : ℕ} (hp : p ∈ primeSet L k) : p.Prime ∧ 2 ^ L < p ∧ p ≤ 2 ^ (L + k) := by
  unfold primeSet primesIn at hp
  obtain ⟨h1, h2⟩ := mem_filter.mp hp
  exact ⟨Nat.prime_of_mem_primesLE h1, h2, (Nat.mem_primesLE.mp h1).1⟩

theorem card_primeSet (L k : ℕ) (hL : 1 ≤ L) (hk : 2 * (L + k) ≤ 2 ^ k) :
    2 ^ L ≤ (primeSet L k).card + 2 := by
  have h := primesIn_dyadic L k
  set c := (primeSet L k).card
  change 2 ^ (L + k) ≤ (L + k + 1) + (L + k) * (2 ^ L + c) at h
  have e : 2 ^ (L + k) = 2 ^ L * 2 ^ k := pow_add _ _ _
  have h2 : 2 ^ L * (2 * (L + k)) ≤ 2 ^ (L + k) := by rw [e]; exact Nat.mul_le_mul_left _ hk
  have h3 : (L + k) * 2 ^ L ≤ (L + k) * (c + 2) := by nlinarith
  exact Nat.le_of_mul_le_mul_left h3 (by omega)

theorem primeSet_nonempty (L k : ℕ) (hL : 2 ≤ L) (hk : 2 * (L + k) ≤ 2 ^ k) : (primeSet L k).Nonempty := by
  rw [← card_pos]
  have h := card_primeSet L k (by omega) hk
  have : 4 ≤ 2 ^ L := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ L := Nat.pow_le_pow_right (by norm_num) hL
  omega

/-- Probability that a uniform prime of the window divides a fixed nonzero integer. -/
theorem prob_dvd_le (L k B : ℕ) (hL : 2 ≤ L) (hk : 2 * (L + k) ≤ 2 ^ k) (D : ℤ) (hD : D ≠ 0)
    (hB : D.natAbs < 2 ^ B) :
    avg (primeSet L k) (fun p => if (p : ℤ) ∣ D then (1 : ℝ) else 0) ≤ B / (L * ((2 : ℝ) ^ L - 2)) := by
  have hf := (fingerprint_bound D hD L B k hB).1
  change L * ((primeSet L k).filter fun p : ℕ => (p : ℤ) ∣ D).card < B at hf
  have hc := card_primeSet L k (by omega) hk
  have h4 : (4 : ℝ) ≤ 2 ^ L := by
    have : (2 : ℝ) ^ 2 ≤ 2 ^ L := pow_le_pow_right₀ (by norm_num) hL
    linarith
  have hcR : (2 : ℝ) ^ L - 2 ≤ (primeSet L k).card := by
    have : ((2 ^ L : ℕ) : ℝ) ≤ ((primeSet L k).card + 2 : ℕ) := by exact_mod_cast hc
    push_cast at this; linarith
  have hfR : (L : ℝ) * ((primeSet L k).filter fun p : ℕ => (p : ℤ) ∣ D).card ≤ B := by
    exact_mod_cast hf.le
  unfold avg
  rw [sum_boole]
  have hLpos : (0 : ℝ) < L := by exact_mod_cast (show 0 < L by omega)
  have hpos : (0 : ℝ) < 2 ^ L - 2 := by linarith
  rw [div_le_div_iff₀ (by linarith) (by positivity)]
  calc (((primeSet L k).filter fun p : ℕ => (p : ℤ) ∣ D).card : ℝ) * (L * (2 ^ L - 2))
      = (L * ((primeSet L k).filter fun p : ℕ => (p : ℤ) ∣ D).card) * (2 ^ L - 2) := by ring
    _ ≤ B * (primeSet L k).card := mul_le_mul hfR hcR hpos.le (by positivity)

/-- Union form: the probability that a uniform prime divides at least one of a family of nonzero
integers, all below `2^B` in absolute value. -/
theorem prob_dvd_any_le (L k B : ℕ) (hL : 2 ≤ L) (hk : 2 * (L + k) ≤ 2 ^ k) {ι : Type*} (s : Finset ι)
    (D : ι → ℤ) (hD : ∀ i ∈ s, D i ≠ 0) (hB : ∀ i ∈ s, (D i).natAbs < 2 ^ B) :
    avg (primeSet L k) (fun p => if ∃ i ∈ s, (p : ℤ) ∣ D i then (1 : ℝ) else 0) ≤
      s.card * (B / (L * ((2 : ℝ) ^ L - 2))) := by
  have hne := primeSet_nonempty L k hL hk
  have hcard : (0 : ℝ) < (primeSet L k).card := by exact_mod_cast hne.card_pos
  have step : avg (primeSet L k) (fun p => if ∃ i ∈ s, (p : ℤ) ∣ D i then (1 : ℝ) else 0) ≤
      ∑ i ∈ s, avg (primeSet L k) (fun p => if (p : ℤ) ∣ D i then (1 : ℝ) else 0) := by
    unfold avg
    rw [← sum_div, sum_comm]
    apply div_le_div_of_nonneg_right _ hcard.le
    apply sum_le_sum
    intro p _
    split_ifs with h
    · obtain ⟨i, hi, hd⟩ := h
      calc (1 : ℝ) = if (p : ℤ) ∣ D i then 1 else 0 := by rw [if_pos hd]
        _ ≤ ∑ j ∈ s, if (p : ℤ) ∣ D j then (1 : ℝ) else 0 :=
            single_le_sum (f := fun j => if (p : ℤ) ∣ D j then (1 : ℝ) else 0)
              (fun j _ => by split_ifs <;> norm_num) hi
    · exact sum_nonneg fun j _ => by split_ifs <;> norm_num
  refine step.trans ?_
  rw [← nsmul_eq_mul, ← sum_const]
  exact sum_le_sum fun i hi => prob_dvd_le L k B hL hk (D i) (hD i hi) (hB i hi)

end SS.Fast

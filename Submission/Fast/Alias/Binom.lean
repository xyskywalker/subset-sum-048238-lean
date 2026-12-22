import Submission.Fast.Alias.Prime

/-!
# Binomial coefficient bounds

* `binom_term_le`: `C(N,K) p^K (1-p)^(N-K) ≤ 1`;
* `choose_pair_le`: `C(2h,k) C(2h,h-k) ≤ (256/27)^h` (the entropy bound `2^{2h·2h(1/4)}`);
* `sum_choose_le`: `Σ_{j ≤ m} C(N,j) ≤ p^{-m} (1-p)^{-(N-m)}` for `p ≤ 1/2`.
-/

open Finset

namespace SS.Fast

theorem binom_term_le (N K : ℕ) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (N.choose K : ℝ) * p ^ K * (1 - p) ^ (N - K) ≤ 1 := by
  by_cases hK : K ≤ N
  · have h := add_pow p (1 - p) N
    rw [show p + (1 - p) = 1 by ring, one_pow] at h
    have := single_le_sum (s := range (N + 1)) (f := fun m => p ^ m * (1 - p) ^ (N - m) * (N.choose m : ℝ))
      (fun i _ => by have : 0 ≤ 1 - p := by linarith
                     positivity) (mem_range.mpr (by omega : K < N + 1))
    calc (N.choose K : ℝ) * p ^ K * (1 - p) ^ (N - K) = p ^ K * (1 - p) ^ (N - K) * (N.choose K : ℝ) := by ring
      _ ≤ _ := this
      _ = 1 := h.symm
  · rw [Nat.choose_eq_zero_of_lt (by omega)]; simp

theorem choose_pair_le (h k : ℕ) (hk : k ≤ h) :
    ((2 * h).choose k : ℝ) * (2 * h).choose (h - k) ≤ (256 / 27 : ℝ) ^ h := by
  have h1 := binom_term_le (2 * h) k (1 / 4) (by norm_num) (by norm_num)
  have h2 := binom_term_le (2 * h) (h - k) (1 / 4) (by norm_num) (by norm_num)
  have e : ((1 : ℝ) / 4) ^ k * (1 - 1 / 4) ^ (2 * h - k) * ((1 / 4) ^ (h - k) * (1 - 1 / 4) ^ (2 * h - (h - k)))
      = (27 / 256 : ℝ) ^ h := by
    rw [← mul_assoc, mul_right_comm _ ((1 - 1 / 4 : ℝ) ^ (2 * h - k)), ← pow_add, mul_assoc, ← pow_add,
      show k + (h - k) = h by omega, show 2 * h - k + (2 * h - (h - k)) = 3 * h by omega, pow_mul,
      ← mul_pow]
    norm_num
  have hpos : (0 : ℝ) < (27 / 256) ^ h := by positivity
  have key : ((2 * h).choose k : ℝ) * (2 * h).choose (h - k) * (27 / 256 : ℝ) ^ h ≤ 1 := by
    rw [← e]
    have a1 : (0 : ℝ) ≤ ((2 * h).choose k : ℝ) * (1 / 4) ^ k * (1 - 1 / 4) ^ (2 * h - k) := by positivity
    calc ((2 * h).choose k : ℝ) * (2 * h).choose (h - k) *
          ((1 / 4) ^ k * (1 - 1 / 4) ^ (2 * h - k) * ((1 / 4) ^ (h - k) * (1 - 1 / 4) ^ (2 * h - (h - k))))
        = (((2 * h).choose k : ℝ) * (1 / 4) ^ k * (1 - 1 / 4) ^ (2 * h - k)) *
          (((2 * h).choose (h - k) : ℝ) * (1 / 4) ^ (h - k) * (1 - 1 / 4) ^ (2 * h - (h - k))) := by ring
      _ ≤ 1 * 1 := mul_le_mul h1 h2 (by positivity) zero_le_one
      _ = 1 := by ring
  have e2 : (256 / 27 : ℝ) ^ h * (27 / 256) ^ h = 1 := by rw [← mul_pow]; norm_num
  nlinarith

theorem sum_choose_le (N m : ℕ) (p : ℝ) (hp0 : 0 < p) (hp : p ≤ 1 / 2) (hm : m ≤ N) :
    (∑ j ∈ range (m + 1), (N.choose j : ℝ)) * (p ^ m * (1 - p) ^ (N - m)) ≤ 1 := by
  have hq : 0 < 1 - p := by linarith
  have hpq : p ≤ 1 - p := by linarith
  -- p^m (1-p)^(N-m) ≤ p^j (1-p)^(N-j) for j ≤ m
  have mono : ∀ j ≤ m, p ^ m * (1 - p) ^ (N - m) ≤ p ^ j * (1 - p) ^ (N - j) := by
    intro j hj
    have e1 : p ^ m = p ^ j * p ^ (m - j) := by rw [← pow_add]; congr 1; omega
    have e2 : (1 - p) ^ (N - j) = (1 - p) ^ (N - m) * (1 - p) ^ (m - j) := by rw [← pow_add]; congr 1; omega
    rw [e1, e2]
    have : p ^ (m - j) ≤ (1 - p) ^ (m - j) := pow_le_pow_left₀ hp0.le hpq _
    have h3 : 0 ≤ p ^ j * (1 - p) ^ (N - m) := by positivity
    nlinarith
  have h := add_pow p (1 - p) N
  rw [show p + (1 - p) = 1 by ring, one_pow] at h
  rw [sum_mul]
  calc ∑ j ∈ range (m + 1), (N.choose j : ℝ) * (p ^ m * (1 - p) ^ (N - m))
      ≤ ∑ j ∈ range (m + 1), p ^ j * (1 - p) ^ (N - j) * (N.choose j : ℝ) :=
        sum_le_sum fun j hj => by
          have := mono j (by have := mem_range.mp hj; omega)
          have h0 : (0 : ℝ) ≤ N.choose j := by positivity
          nlinarith
    _ ≤ ∑ j ∈ range (N + 1), p ^ j * (1 - p) ^ (N - j) * (N.choose j : ℝ) :=
        sum_le_sum_of_subset_of_nonneg (fun x hx => mem_range.mpr (by have := mem_range.mp hx; omega)) fun i _ _ => by positivity
    _ = 1 := h.symm

end SS.Fast

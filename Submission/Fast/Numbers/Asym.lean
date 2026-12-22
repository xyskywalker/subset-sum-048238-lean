import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Asymptotic smallness

`Small f`: eventually `f n ≤ C n^K r^n` with `0 ≤ r < 1`. Closed under sums and polynomial factors, and a small
function is eventually below any positive constant.
-/

open Filter Topology

namespace SS.Fast.Numbers

def Small (f : ℕ → ℝ) : Prop :=
  ∃ C : ℝ, ∃ K : ℕ, ∃ r : ℝ, 0 ≤ r ∧ r < 1 ∧ ∀ᶠ n in atTop, f n ≤ C * (n : ℝ) ^ K * r ^ n

theorem small_tendsto (C : ℝ) (K : ℕ) {r : ℝ} (h0 : 0 ≤ r) (h1 : r < 1) :
    Tendsto (fun n : ℕ => C * (n : ℝ) ^ K * r ^ n) atTop (𝓝 0) := by
  have := tendsto_pow_const_mul_const_pow_of_abs_lt_one K (show |r| < 1 by rw [abs_of_nonneg h0]; exact h1)
  have := this.const_mul C
  simp only [mul_zero] at this
  refine this.congr fun n => ?_
  ring

theorem Small.eventually_le {f : ℕ → ℝ} (hf : Small f) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ n in atTop, f n ≤ ε := by
  obtain ⟨C, K, r, h0, h1, hev⟩ := hf
  have ht := small_tendsto C K h0 h1
  have : ∀ᶠ n : ℕ in atTop, C * (n : ℝ) ^ K * r ^ n < ε := ht.eventually (gt_mem_nhds hε)
  filter_upwards [hev, this] with n a b
  linarith

theorem Small.mono {f g : ℕ → ℝ} (hg : Small g) (h : ∀ᶠ n in atTop, f n ≤ g n) : Small f := by
  obtain ⟨C, K, r, h0, h1, hev⟩ := hg
  exact ⟨C, K, r, h0, h1, by filter_upwards [hev, h] with n a b; linarith⟩

theorem small_of_le (C : ℝ) (K : ℕ) {r : ℝ} (h0 : 0 ≤ r) (h1 : r < 1) {f : ℕ → ℝ}
    (h : ∀ᶠ n in atTop, f n ≤ C * (n : ℝ) ^ K * r ^ n) : Small f := ⟨C, K, r, h0, h1, h⟩

/-- A small sequence's tail is below every positive constant, so it is small with a fixed bound shape: we
re-express `C n^K r^n` with a larger power and the larger base `√r`... simpler: sums. -/
theorem Small.add {f g : ℕ → ℝ} (hf : Small f) (hg : Small g) : Small (fun n => f n + g n) := by
  obtain ⟨C1, K1, r1, a0, a1, e1⟩ := hf
  obtain ⟨C2, K2, r2, b0, b1, e2⟩ := hg
  refine ⟨|C1| + |C2|, K1 + K2, max r1 r2, le_max_of_le_left a0, max_lt a1 b1, ?_⟩
  filter_upwards [e1, e2, eventually_ge_atTop 1] with n h1 h2 hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have p1 : (n : ℝ) ^ K1 ≤ (n : ℝ) ^ (K1 + K2) := pow_le_pow_right₀ hn1 (by omega)
  have p2 : (n : ℝ) ^ K2 ≤ (n : ℝ) ^ (K1 + K2) := pow_le_pow_right₀ hn1 (by omega)
  have q1 : r1 ^ n ≤ (max r1 r2) ^ n := pow_le_pow_left₀ a0 (le_max_left _ _) n
  have q2 : r2 ^ n ≤ (max r1 r2) ^ n := pow_le_pow_left₀ b0 (le_max_right _ _) n
  have s1 : C1 * (n : ℝ) ^ K1 * r1 ^ n ≤ |C1| * ((n : ℝ) ^ (K1 + K2) * (max r1 r2) ^ n) := by
    calc C1 * (n : ℝ) ^ K1 * r1 ^ n ≤ |C1| * ((n : ℝ) ^ K1 * r1 ^ n) := by
          rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)) (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul p1 q1 (by positivity) (by positivity)) (abs_nonneg _)
  have s2 : C2 * (n : ℝ) ^ K2 * r2 ^ n ≤ |C2| * ((n : ℝ) ^ (K1 + K2) * (max r1 r2) ^ n) := by
    calc C2 * (n : ℝ) ^ K2 * r2 ^ n ≤ |C2| * ((n : ℝ) ^ K2 * r2 ^ n) := by
          rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)) (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul p2 q2 (by positivity) (by positivity)) (abs_nonneg _)
  calc f n + g n ≤ C1 * (n : ℝ) ^ K1 * r1 ^ n + C2 * (n : ℝ) ^ K2 * r2 ^ n := add_le_add h1 h2
    _ ≤ _ := by nlinarith

theorem Small.mul_pow {f : ℕ → ℝ} (hf : Small f) (j : ℕ) (hf0 : ∀ᶠ n in atTop, 0 ≤ f n) :
    Small (fun n => (n : ℝ) ^ j * f n) := by
  obtain ⟨C, K, r, h0, h1, e⟩ := hf
  refine ⟨C, K + j, r, h0, h1, ?_⟩
  filter_upwards [e] with n h
  calc (n : ℝ) ^ j * f n ≤ (n : ℝ) ^ j * (C * (n : ℝ) ^ K * r ^ n) :=
        mul_le_mul_of_nonneg_left h (by positivity)
    _ = C * (n : ℝ) ^ (K + j) * r ^ n := by rw [pow_add]; ring

theorem Small.const_mul {f : ℕ → ℝ} (hf : Small f) (a : ℝ) (ha : 0 ≤ a) : Small (fun n => a * f n) := by
  obtain ⟨C, K, r, h0, h1, e⟩ := hf
  refine ⟨a * C, K, r, h0, h1, ?_⟩
  filter_upwards [e] with n h
  calc a * f n ≤ a * (C * (n : ℝ) ^ K * r ^ n) := mul_le_mul_of_nonneg_left h ha
    _ = _ := by ring

/-- `2^(-c n)` as a power with base below one. -/
theorem two_rpow_neg_mul (c : ℝ) (n : ℕ) : (2 : ℝ) ^ (-(c * n)) = ((2 : ℝ) ^ (-c)) ^ n := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; ring_nf

theorem two_rpow_neg_lt_one {c : ℝ} (hc : 0 < c) : (2 : ℝ) ^ (-c) < 1 :=
  Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)

/-- The basic small sequence `C n^K 2^(-c n)`. -/
theorem small_exp (C : ℝ) (K : ℕ) {c : ℝ} (hc : 0 < c) {f : ℕ → ℝ}
    (h : ∀ᶠ n in atTop, f n ≤ C * (n : ℝ) ^ K * (2 : ℝ) ^ (-(c * n))) : Small f := by
  refine ⟨C, K, (2 : ℝ) ^ (-c), by positivity, two_rpow_neg_lt_one hc, ?_⟩
  filter_upwards [h] with n hn
  rwa [← two_rpow_neg_mul]

/-- Bernoulli. -/
theorem one_sub_one_sub_pow_le {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) (k : ℕ) : 1 - (1 - x) ^ k ≤ k * x := by
  have := one_add_mul_le_pow (show (-2 : ℝ) ≤ -x by linarith) k
  rw [← sub_eq_add_neg] at this
  linarith

theorem one_sub_pow_le_exp {y : ℝ} (h0 : 0 ≤ y) (h1 : y ≤ 1) (k : ℕ) : (1 - y) ^ k ≤ Real.exp (-(k * y)) := by
  have h := Real.add_one_le_exp (-y)
  calc (1 - y) ^ k ≤ (Real.exp (-y)) ^ k := pow_le_pow_left₀ (by linarith) (by linarith) k
    _ = Real.exp (-(k * y)) := by rw [← Real.exp_nat_mul]; ring_nf

end SS.Fast.Numbers

namespace SS.Fast.Numbers

/-! ## Monomial bounds `0 ≤ f n ≤ C n^K 2^(e n)` -/

def Bd (f : ℕ → ℝ) (C : ℝ) (K : ℕ) (e : ℝ) : Prop :=
  ∀ᶠ n in atTop, 0 ≤ f n ∧ f n ≤ C * (n : ℝ) ^ K * (2 : ℝ) ^ (e * n)

theorem Bd.small {f : ℕ → ℝ} {C : ℝ} {K : ℕ} {e : ℝ} (h : Bd f C K e) (he : e < 0) : Small f := by
  refine small_exp C K (c := -e) (by linarith) ?_
  filter_upwards [h] with n hn
  rw [neg_mul, neg_neg]; exact hn.2

theorem Bd.mul {f g : ℕ → ℝ} {C1 C2 : ℝ} {K1 K2 : ℕ} {e1 e2 : ℝ} (hf : Bd f C1 K1 e1) (hg : Bd g C2 K2 e2) :
    Bd (fun n => f n * g n) (C1 * C2) (K1 + K2) (e1 + e2) := by
  filter_upwards [hf, hg] with n a b
  refine ⟨mul_nonneg a.1 b.1, ?_⟩
  have hc1 : 0 ≤ C1 * (n : ℝ) ^ K1 * (2 : ℝ) ^ (e1 * n) := a.1.trans a.2
  calc f n * g n ≤ (C1 * (n : ℝ) ^ K1 * (2 : ℝ) ^ (e1 * n)) * (C2 * (n : ℝ) ^ K2 * (2 : ℝ) ^ (e2 * n)) :=
        mul_le_mul a.2 b.2 b.1 hc1
    _ = C1 * C2 * (n : ℝ) ^ (K1 + K2) * (2 : ℝ) ^ ((e1 + e2) * n) := by
        rw [pow_add, add_mul, Real.rpow_add (by norm_num)]; ring

theorem Bd.add {f g : ℕ → ℝ} {C1 C2 : ℝ} {K1 K2 : ℕ} {e1 e2 : ℝ} (hf : Bd f C1 K1 e1) (hg : Bd g C2 K2 e2) :
    Bd (fun n => f n + g n) (C1 + C2) (K1 + K2) (max e1 e2) := by
  filter_upwards [hf, hg, eventually_ge_atTop 1] with n a b hn
  refine ⟨add_nonneg a.1 b.1, ?_⟩
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) ≤ n := by linarith
  have p1 : (n : ℝ) ^ K1 ≤ (n : ℝ) ^ (K1 + K2) := pow_le_pow_right₀ hn1 (by omega)
  have p2 : (n : ℝ) ^ K2 ≤ (n : ℝ) ^ (K1 + K2) := pow_le_pow_right₀ hn1 (by omega)
  have q1 : (2 : ℝ) ^ (e1 * n) ≤ (2 : ℝ) ^ (max e1 e2 * n) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (mul_le_mul_of_nonneg_right (le_max_left _ _) hn0)
  have q2 : (2 : ℝ) ^ (e2 * n) ≤ (2 : ℝ) ^ (max e1 e2 * n) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (mul_le_mul_of_nonneg_right (le_max_right _ _) hn0)
  have hC1 : 0 ≤ C1 := by
    by_contra hc; push_neg at hc
    have : C1 * (n : ℝ) ^ K1 * (2 : ℝ) ^ (e1 * n) < 0 :=
      mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hc (by positivity)) (by positivity)
    linarith [a.1, a.2]
  have hC2 : 0 ≤ C2 := by
    by_contra hc; push_neg at hc
    have : C2 * (n : ℝ) ^ K2 * (2 : ℝ) ^ (e2 * n) < 0 :=
      mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hc (by positivity)) (by positivity)
    linarith [b.1, b.2]
  have s1 : C1 * (n : ℝ) ^ K1 * (2 : ℝ) ^ (e1 * n) ≤ C1 * (n : ℝ) ^ (K1 + K2) * (2 : ℝ) ^ (max e1 e2 * n) :=
    mul_le_mul (mul_le_mul_of_nonneg_left p1 hC1) q1 (by positivity) (by positivity)
  have s2 : C2 * (n : ℝ) ^ K2 * (2 : ℝ) ^ (e2 * n) ≤ C2 * (n : ℝ) ^ (K1 + K2) * (2 : ℝ) ^ (max e1 e2 * n) :=
    mul_le_mul (mul_le_mul_of_nonneg_left p2 hC2) q2 (by positivity) (by positivity)
  calc f n + g n ≤ _ := add_le_add (a.2.trans s1) (b.2.trans s2)
    _ = _ := by ring

theorem Bd.mono {f g : ℕ → ℝ} {C : ℝ} {K : ℕ} {e : ℝ} (hg : Bd g C K e)
    (h : ∀ᶠ n in atTop, 0 ≤ f n ∧ f n ≤ g n) : Bd f C K e := by
  filter_upwards [hg, h] with n a b
  exact ⟨b.1, b.2.trans a.2⟩

theorem Bd.weaken {f : ℕ → ℝ} {C C' : ℝ} {K K' : ℕ} {e e' : ℝ} (h : Bd f C K e) (hC : C ≤ C') (hK : K ≤ K')
    (he : e ≤ e') : Bd f C' K' e' := by
  filter_upwards [h, eventually_ge_atTop 1] with n a hn
  refine ⟨a.1, a.2.trans ?_⟩
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hC0 : 0 ≤ C := by
    by_contra hc; push_neg at hc
    have : C * (n : ℝ) ^ K * (2 : ℝ) ^ (e * n) < 0 :=
      mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hc (by positivity)) (by positivity)
    linarith [a.1, a.2]
  exact mul_le_mul (mul_le_mul hC (pow_le_pow_right₀ hn1 hK) (by positivity) (by linarith))
    (Real.rpow_le_rpow_of_exponent_le (by norm_num) (mul_le_mul_of_nonneg_right he (by linarith)))
    (by positivity) (mul_nonneg (by linarith) (by positivity))

theorem bd_const (a : ℝ) (ha : 0 ≤ a) : Bd (fun _ => a) a 0 0 :=
  Eventually.of_forall fun n => ⟨ha, by simp⟩

theorem bd_pow (K : ℕ) : Bd (fun n => (n : ℝ) ^ K) 1 K 0 :=
  Eventually.of_forall fun n => ⟨by positivity, by simp⟩

theorem bd_exp (e : ℝ) : Bd (fun n => (2 : ℝ) ^ (e * n)) 1 0 e :=
  Eventually.of_forall fun n => ⟨by positivity, by simp⟩

theorem bd_of {f : ℕ → ℝ} (C : ℝ) (K : ℕ) (e : ℝ)
    (h : ∀ᶠ n in atTop, 0 ≤ f n ∧ f n ≤ C * (n : ℝ) ^ K * (2 : ℝ) ^ (e * n)) : Bd f C K e := h

end SS.Fast.Numbers

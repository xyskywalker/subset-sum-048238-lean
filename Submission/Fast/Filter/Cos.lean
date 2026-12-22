import Submission.Fast.Filter.Arc
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Rational upper bounds for the coordinate factor `M(x)^2 = 4 cos^2(π x / P)` on each arc
-/

open Real

namespace SS.Fast.Filter

/-- Rational lower bound for π used for arc angles. -/
def piL : ℚ := 3141592 / 1000000
/-- Rational upper bound for π. -/
def piU : ℚ := 3141593 / 1000000

theorem piL_lt : ((piL : ℚ) : ℝ) < π := by
  have := pi_gt_d6; unfold piL; push_cast; linarith

theorem lt_piU : π < ((piU : ℚ) : ℝ) := by
  have := pi_lt_d6; unfold piU; push_cast; linarith

/-- Upper bound for `cos y` on `[0, π/2]`: Taylor at 0 for `y ≤ 1`, Taylor of `sin` at `π/2` beyond. -/
def CU (y : ℚ) : ℚ :=
  if y ≤ 1 then 1 - y ^ 2 / 2 + 5 * y ^ 4 / 96
  else (piU / 2 - y) - (piU / 2 - y) ^ 3 / 6 + 5 * (piU / 2 - y) ^ 4 / 96

theorem cos_le_CU (y : ℚ) (h0 : 0 ≤ y) (hy : (y : ℝ) ≤ π / 2) : cos (y : ℝ) ≤ (CU y : ℝ) := by
  unfold CU
  split_ifs with h1
  · have h1' : (y : ℝ) ≤ 1 := by exact_mod_cast h1
    have h0' : (0 : ℝ) ≤ y := by exact_mod_cast h0
    have hb := cos_bound (x := (y : ℝ)) (by rw [abs_of_nonneg h0']; exact h1')
    rw [abs_of_nonneg h0'] at hb
    have := (abs_le.mp hb).2
    push_cast; linarith
  · have h1' : (1 : ℝ) < y := by exact_mod_cast not_le.mp h1
    have hU := lt_piU
    have hpi := pi_gt_d6
    set z : ℝ := ((piU : ℚ) : ℝ) / 2 - y with hz
    have hz1 : z ≤ 1 := by
      have : ((piU : ℚ) : ℝ) = 3141593 / 1000000 := by unfold piU; push_cast; ring
      rw [hz, this]; linarith
    have hz0 : 0 ≤ z := by rw [hz]; linarith
    have hc : cos (y : ℝ) = sin (π / 2 - y) := (sin_pi_div_two_sub _).symm
    have hs : sin (π / 2 - y) ≤ sin z :=
      sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by rw [hz]; linarith) (by rw [hz]; linarith)
    have hb := sin_bound (x := z) (by rw [abs_of_nonneg hz0]; exact hz1)
    rw [abs_of_nonneg hz0] at hb
    have h5 : z ^ 5 / 100 ≤ 5 * z ^ 4 / 96 := by
      have : z ^ 5 ≤ z ^ 4 := by
        calc z ^ 5 = z ^ 4 * z := by ring
          _ ≤ z ^ 4 * 1 := mul_le_mul_of_nonneg_left hz1 (by positivity)
          _ = z ^ 4 := by ring
      have : 0 ≤ z ^ 4 := by positivity
      linarith
    have := (abs_le.mp hb).2
    have e : (((piU / 2 - y - (piU / 2 - y) ^ 3 / 6 + 5 * (piU / 2 - y) ^ 4 / 96 : ℚ)) : ℝ) =
        z - z ^ 3 / 6 + 5 * z ^ 4 / 96 := by rw [hz]; push_cast; ring
    rw [e, hc]; linarith

end SS.Fast.Filter

namespace SS.Fast.Filter

variable {P : ℕ} [NeZero P] (M : ℕ)

/-- Lower bound for the angle distance of arc `j` from `{0, π}`. -/
def yL (j : ℕ) : ℚ := piL * (min j (M - 1 - j) : ℕ) / M

theorem cos_sq_arc (hM : 0 < M) (x : ZMod P) :
    (2 * cos (π * x.val / P)) ^ 2 ≤ 4 * ((CU (yL M (arc M x)) : ℚ) : ℝ) ^ 2 := by
  have hP : (0 : ℝ) < P := cast_P_pos
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM
  set j := arc M x with hj
  set v := x.val with hv
  have hjM : j < M := arc_lt M hM x
  have hlo : j * P ≤ v * M := by rw [hj]; unfold arc; exact Nat.div_mul_le_self _ _
  have hhi : v * M < (j + 1) * P := by
    rw [hj]; unfold arc
    have := Nat.lt_mul_div_succ (v * M) (P_pos (P := P))
    calc v * M < P * (v * M / P + 1) := this
      _ = (v * M / P + 1) * P := Nat.mul_comm _ _
  have hlo' : (j : ℝ) * P ≤ v * M := by exact_mod_cast hlo
  have hhi' : (v : ℝ) * M ≤ (j + 1) * P := by exact_mod_cast hhi.le
  set k := min j (M - 1 - j) with hk
  have hkj : (k : ℝ) ≤ j := by exact_mod_cast min_le_left _ _
  have hkM : (k : ℝ) ≤ M - 1 - j := by
    have : k ≤ M - 1 - j := min_le_right _ _
    have e : ((M - 1 - j : ℕ) : ℝ) = M - 1 - j := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; simp
    rw [← e]; exact_mod_cast this
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  have hpiL := piL_lt
  have hpiL0 : (0 : ℝ) ≤ ((piL : ℚ) : ℝ) := by unfold piL; push_cast; norm_num
  have hy0 : ((yL M j : ℚ) : ℝ) = ((piL : ℚ) : ℝ) * k / M := by
    show ((piL * (k : ℕ) / M : ℚ) : ℝ) = _; push_cast; ring
  set θ := π * v / P with hθ
  -- y0 ≤ πk/M
  have hyk : ((yL M j : ℚ) : ℝ) ≤ π * k / M := by
    rw [hy0]; apply div_le_div_of_nonneg_right _ hMr.le
    exact mul_le_mul_of_nonneg_right hpiL.le hk0
  have h1 : π * k / M ≤ θ := by
    rw [hθ, div_le_div_iff₀ hMr hP]
    have : (k : ℝ) * P ≤ v * M := le_trans (mul_le_mul_of_nonneg_right hkj hP.le) hlo'
    nlinarith [pi_pos]
  have h2 : π * k / M ≤ π - θ := by
    have : π - θ = π * (P - v) / P := by rw [hθ]; field_simp
    rw [this, div_le_div_iff₀ hMr hP]
    have : (k : ℝ) * P ≤ (P - v) * M := by nlinarith
    nlinarith [pi_pos]
  set y0 : ℝ := ((yL M j : ℚ) : ℝ) with hy0d
  have y0nn : 0 ≤ y0 := by rw [hy0]; positivity
  set φ := min θ (π - θ) with hφ
  have hφθ : cos θ ^ 2 = cos φ ^ 2 := by
    rcases min_choice θ (π - θ) with h | h <;> rw [hφ, h]
    rw [cos_pi_sub]; ring
  have hyφ : y0 ≤ φ := le_min (le_trans hyk h1) (le_trans hyk h2)
  have hφ2 : φ ≤ π / 2 := by
    rcases le_total θ (π - θ) with h | h
    · have : φ = θ := min_eq_left h
      linarith
    · have : φ = π - θ := min_eq_right h
      linarith
  have hφc : 0 ≤ cos φ := cos_nonneg_of_mem_Icc ⟨by linarith [pi_pos], hφ2⟩
  have hcc : cos φ ≤ cos y0 := cos_le_cos_of_nonneg_of_le_pi y0nn (by linarith [pi_pos]) hyφ
  have hCU : cos y0 ≤ ((CU (yL M j) : ℚ) : ℝ) :=
    cos_le_CU _ (Rat.cast_nonneg.mp y0nn) (by linarith)
  have : cos φ ^ 2 ≤ ((CU (yL M j) : ℚ) : ℝ) ^ 2 := pow_le_pow_left₀ hφc (hcc.trans hCU) 2
  rw [mul_pow, hφθ]; nlinarith

end SS.Fast.Filter

import Submission.Fast.Det.Trig
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Fixed-point complex exponentials

Fixed-point complex numbers are integer pairs `(a, b)` read as `(a + b i) / 2^F`. `cmulF` multiplies them with
floor rounding (error at most `2 / 2^F`). `expA F L y ≈ 2^F e(y / 2^L)` multiplies the table entries of the
set bits of `y`; `expA_err`: error at most `30 L / 2^F` while `30 L ≤ 2^F`. `eeA` approximates the standard
character of `ZMod P` by rounding `x / P` down to `L` bits (extra error `2π / 2^L`).
-/

open Real Complex

namespace SS.Fast.Det

/-- `e(t) = exp(2π i t)`. -/
noncomputable def cis1 (t : ℝ) : ℂ := Complex.exp (2 * π * I * t)

theorem cis1_add (a b : ℝ) : cis1 (a + b) = cis1 a * cis1 b := by
  unfold cis1; rw [← Complex.exp_add]; congr 1; push_cast; ring

theorem norm_cis1 (t : ℝ) : ‖cis1 t‖ = 1 := by
  unfold cis1
  have : 2 * (π : ℂ) * I * t = ((2 * π * t : ℝ) : ℂ) * I := by push_cast; ring
  rw [this, norm_exp_ofReal_mul_I]

theorem cis1_eq (t : ℝ) : cis1 t = ((Real.cos (2 * π * t) : ℝ) : ℂ) + ((Real.sin (2 * π * t) : ℝ) : ℂ) * I := by
  unfold cis1
  have : 2 * (π : ℂ) * I * t = ((2 * π * t : ℝ) : ℂ) * I := by push_cast; ring
  rw [this, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]

theorem cis1_re (t : ℝ) : (cis1 t).re = Real.cos (2 * π * t) := by
  rw [cis1_eq, Complex.add_re, Complex.ofReal_re, Complex.re_ofReal_mul, Complex.I_re]; ring
theorem cis1_im (t : ℝ) : (cis1 t).im = Real.sin (2 * π * t) := by
  rw [cis1_eq, Complex.add_im, Complex.ofReal_im, Complex.im_ofReal_mul, Complex.I_im]; ring

theorem cis1_sub_le (a b : ℝ) : ‖cis1 a - cis1 b‖ ≤ 2 * π * |a - b| := by
  have e : cis1 a - cis1 b = cis1 b * (Complex.exp (I * ((2 * π * (a - b) : ℝ) : ℂ)) - 1) := by
    have : cis1 a = cis1 b * cis1 (a - b) := by rw [← cis1_add]; ring_nf
    rw [this, mul_sub, mul_one]; congr 2; unfold cis1; congr 1; push_cast; ring
  rw [e, norm_mul, norm_cis1, one_mul]
  refine le_trans norm_exp_I_mul_ofReal_sub_one_le (le_of_eq ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * π)]

theorem cis1_one : cis1 1 = 1 := by
  rw [cis1_eq, mul_one, Real.cos_two_pi, Real.sin_two_pi]; simp

theorem cis1_half : cis1 (1 / 2) = -1 := by
  rw [cis1_eq, show 2 * π * (1 / 2) = π by ring, Real.cos_pi, Real.sin_pi]; simp

/-- The fixed-point reading. -/
noncomputable def toC (F : ℕ) (z : ℤ × ℤ) : ℂ := ⟨(z.1 : ℝ) / 2 ^ F, (z.2 : ℝ) / 2 ^ F⟩

theorem toC_sub_norm (F : ℕ) (z : ℤ × ℤ) (w : ℂ) :
    ‖toC F z - w‖ ≤ (|(z.1 : ℝ) - 2 ^ F * w.re| + |(z.2 : ℝ) - 2 ^ F * w.im|) / 2 ^ F := by
  have hK : (0 : ℝ) < 2 ^ F := by positivity
  refine le_trans (Complex.norm_le_abs_re_add_abs_im _) (le_of_eq ?_)
  simp only [Complex.sub_re, Complex.sub_im, toC]
  have e1 : (z.1 : ℝ) / 2 ^ F - w.re = ((z.1 : ℝ) - 2 ^ F * w.re) / 2 ^ F := by field_simp
  have e2 : (z.2 : ℝ) / 2 ^ F - w.im = ((z.2 : ℝ) - 2 ^ F * w.im) / 2 ^ F := by field_simp
  rw [e1, e2, abs_div, abs_div, abs_of_pos hK, add_div]

/-- Fixed-point product. -/
def cmulF (F : ℕ) (u v : ℤ × ℤ) : ℤ × ℤ :=
  ((u.1 * v.1 - u.2 * v.2) / 2 ^ F, (u.1 * v.2 + u.2 * v.1) / 2 ^ F)

theorem cmulF_err (F : ℕ) (u v : ℤ × ℤ) : ‖toC F (cmulF F u v) - toC F u * toC F v‖ ≤ 2 / 2 ^ F := by
  refine le_trans (toC_sub_norm F _ _) ?_
  have hK : (0 : ℝ) < 2 ^ F := by positivity
  have hKz : (0 : ℤ) < 2 ^ F := by positivity
  apply div_le_div_of_nonneg_right _ hK.le
  have hre : 2 ^ F * (toC F u * toC F v).re = ((u.1 * v.1 - u.2 * v.2 : ℤ) : ℝ) / 2 ^ F := by
    simp only [toC, Complex.mul_re]; push_cast; field_simp
  have him : 2 ^ F * (toC F u * toC F v).im = ((u.1 * v.2 + u.2 * v.1 : ℤ) : ℝ) / 2 ^ F := by
    simp only [toC, Complex.mul_im]; push_cast; field_simp
  rw [hre, him]
  have h1 := floor_div_err (u.1 * v.1 - u.2 * v.2) (2 ^ F) hKz
  have h2 := floor_div_err (u.1 * v.2 + u.2 * v.1) (2 ^ F) hKz
  push_cast at h1 h2 ⊢
  unfold cmulF; push_cast
  linarith

/-- Error propagation through one product. -/
theorem cmulF_step (F : ℕ) (u v : ℤ × ℤ) (U V : ℂ) (hU : ‖U‖ ≤ 1) (hV : ‖V‖ ≤ 1) (e δ : ℝ)
    (he : ‖toC F u - U‖ ≤ e) (he1 : e ≤ 1) (hδ : ‖toC F v - V‖ ≤ δ) (hδ0 : 0 ≤ δ) :
    ‖toC F (cmulF F u v) - U * V‖ ≤ e + 2 * δ + 2 / 2 ^ F := by
  have h1 := cmulF_err F u v
  have hv : ‖toC F v‖ ≤ 1 + δ := by
    calc ‖toC F v‖ = ‖(toC F v - V) + V‖ := by ring_nf
      _ ≤ ‖toC F v - V‖ + ‖V‖ := norm_add_le _ _
      _ ≤ δ + 1 := add_le_add hδ hV
      _ = 1 + δ := by ring
  have he0 : 0 ≤ e := le_trans (norm_nonneg _) he
  have h2 : ‖toC F u * toC F v - U * V‖ ≤ e * (1 + δ) + δ := by
    have : toC F u * toC F v - U * V = (toC F u - U) * toC F v + U * (toC F v - V) := by ring
    rw [this]
    refine le_trans (norm_add_le _ _) ?_
    rw [norm_mul, norm_mul]
    apply add_le_add
    · exact mul_le_mul he hv (norm_nonneg _) he0
    · calc ‖U‖ * ‖toC F v - V‖ ≤ 1 * δ := mul_le_mul hU hδ (norm_nonneg _) zero_le_one
        _ = δ := one_mul _
  calc _ = ‖(toC F (cmulF F u v) - toC F u * toC F v) + (toC F u * toC F v - U * V)‖ := by ring_nf
    _ ≤ _ := norm_add_le _ _
    _ ≤ 2 / 2 ^ F + (e * (1 + δ) + δ) := add_le_add h1 h2
    _ ≤ e + 2 * δ + 2 / 2 ^ F := by nlinarith

/-- `tabE F m ≈ 2^F e(2^{-m})` for `m ≥ 1`. -/
def tabE (F : ℕ) : ℕ → ℤ × ℤ
  | 0 => (2 ^ F, 0)
  | 1 => (-2 ^ F, 0)
  | m + 2 => hv F m

theorem tabE_err (F : ℕ) (hF : 8 ≤ F) (m : ℕ) : ‖toC F (tabE F m) - cis1 (1 / 2 ^ m)‖ ≤ 14 / 2 ^ F := by
  have hK : (0 : ℝ) < 2 ^ F := by positivity
  match m with
  | 0 =>
    simp only [tabE, pow_zero, div_one, cis1_one]
    have : toC F (2 ^ F, 0) = 1 := by
      apply Complex.ext <;> simp [toC]
    rw [this]; simp; positivity
  | 1 =>
    simp only [tabE, pow_one, cis1_half]
    have : toC F (-2 ^ F, 0) = -1 := by
      apply Complex.ext <;> simp [toC]
    rw [this]; simp; positivity
  | m + 2 =>
    simp only [tabE]
    refine le_trans (toC_sub_norm F _ _) ?_
    apply div_le_div_of_nonneg_right _ hK.le
    have h := hv_err F hF m
    have e : 2 * π * (1 / 2 ^ (m + 2)) = π / 2 ^ (m + 1) := by rw [pow_succ]; field_simp
    rw [cis1_re, cis1_im, e]
    linarith [h.1, h.2]

/-- `expA F L y ≈ 2^F e(y / 2^L)`. -/
def expA (F : ℕ) : ℕ → ℕ → ℤ × ℤ
  | 0, _ => (2 ^ F, 0)
  | L + 1, y => if y % 2 = 1 then cmulF F (expA F L (y / 2)) (tabE F (L + 1)) else expA F L (y / 2)

theorem expA_err (F : ℕ) (hF : 8 ≤ F) (L y : ℕ) (hL : 30 * L ≤ 2 ^ F) :
    ‖toC F (expA F L y) - cis1 (y / 2 ^ L)‖ ≤ 30 * L / 2 ^ F := by
  have hK : (0 : ℝ) < 2 ^ F := by positivity
  induction L generalizing y with
  | zero =>
    simp only [expA, pow_zero, div_one]
    have : toC F (2 ^ F, 0) = 1 := by apply Complex.ext <;> simp [toC]
    rw [this]
    have hy : cis1 (y : ℝ) = 1 := by
      rw [cis1_eq]
      have h1 := Real.cos_nat_mul_two_pi y
      have h2 := Real.sin_nat_mul_pi (2 * y)
      rw [show 2 * π * y = y * (2 * π) by ring, h1, show (y : ℝ) * (2 * π) = ((2 * y : ℕ) : ℝ) * π by push_cast; ring,
        h2]; simp
    rw [hy]; simp
  | succ L ih =>
    have hL' : 30 * L ≤ 2 ^ F := by omega
    have ih' := ih (y / 2) hL'
    have hsplit : (y : ℝ) / 2 ^ (L + 1) = ((y / 2 : ℕ) : ℝ) / 2 ^ L + ((y % 2 : ℕ) : ℝ) * (1 / 2 ^ (L + 1)) := by
      have : (y : ℝ) = 2 * ((y / 2 : ℕ) : ℝ) + ((y % 2 : ℕ) : ℝ) := by
        exact_mod_cast (Nat.div_add_mod y 2).symm
      rw [this, pow_succ]; field_simp
    have hU : ‖cis1 (((y / 2 : ℕ) : ℝ) / 2 ^ L)‖ ≤ 1 := le_of_eq (norm_cis1 _)
    have he1 : 30 * (L : ℝ) / 2 ^ F ≤ 1 := by
      rw [div_le_one hK]; exact_mod_cast hL'
    have hstep : (30 * (L : ℝ) / 2 ^ F) + 2 * (14 / 2 ^ F) + 2 / 2 ^ F = 30 * ((L + 1 : ℕ) : ℝ) / 2 ^ F := by
      push_cast; ring
    simp only [expA]
    split_ifs with hb
    · rw [hsplit, hb, cis1_add]
      simp only [Nat.cast_one, one_mul]
      have := cmulF_step F _ _ _ _ hU (le_of_eq (norm_cis1 _)) _ _ ih' he1 (tabE_err F hF (L + 1))
        (by positivity)
      rw [← hstep]; exact this
    · have hb0 : y % 2 = 0 := by omega
      rw [hsplit, hb0]
      simp only [Nat.cast_zero, zero_mul, add_zero]
      refine le_trans ih' ?_
      apply div_le_div_of_nonneg_right _ hK.le
      push_cast; linarith

end SS.Fast.Det

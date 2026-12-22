import Submission.Fast.Det.Cexp
import Submission.Fast.Harmonic.PhaseRec
import Submission.Fast.Harmonic.Score
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Single-Word Fixed-Point NUFFT, Half-Angle Geometric Sum, and `J_norm` Class Index (`Harmonic/Nufft.lean`)

Pure-math error analysis for the single-word fixed-point engine (`F = ⌊11n/5⌋`):
1. `eeF` (`expA F L (x * 2^L / P)`) without any `Checksum/*` dependency.
2. `twopiF F = (hv F (F / 2)).2 * 2^(F / 2 + 2)` approximating `2π` to error `≤ 100 / 2^(F/2)`
   using the existing `Det.hv` table (zero Machin/arctan code).
3. Half-angle real-denominator geometric sum `geomSum_eq_halfAngle` and fixed-point `geomSumF_err`.
4. Exact complex exponential Taylor remainder `norm_exp_sub_taylor_le` (`≤ exp ‖z‖ * ‖z‖^M / M!`)
   via 7-line FTC induction, plus factorial decay for `M = 2n`.
5. Radix-2 Cooley-Tukey fixed-point FFT `fftF` with tight `L^1`-additive error `fftF_err`
   (no `2^k` blowup on input weight!).
6. Fixed-point `J_norm(k) = 2^{-n} J(k)` (`jcQ`, exact `Q ∣ 2^L` shift for `φ_i`) and
   log-free deterministic class index `classIdx D Zpow z` satisfying both `λ < j + 2` (`j < D`)
   and `j - 1/4 ≤ λ` (`0 < j`).
-/

open Real Complex Finset MeasureTheory

namespace SS.Fast.Harmonic

open SS.Fast.Det

/-! ## 1. Self-Contained `eeF`, `hlfF`, and `twopiF` -/

/-- `2^F e(x / P)`, rounded to `L` angle bits (self-contained copy of `Det.eeA`, zero `Checksum` import). -/
def eeF (F L P x : ℕ) : ℤ × ℤ := expA F L (x * 2 ^ L / P)

theorem eeF_err (F L P x : ℕ) (hF : 8 ≤ F) (hL : 30 * L ≤ 2 ^ F) (hP : 0 < P) :
    ‖toC F (eeF F L P x) - cis1 ((x : ℝ) / P)‖ ≤ 30 * L / 2 ^ F + 7 / 2 ^ L := by
  have h1 := expA_err F hF L (x * 2 ^ L / P) hL
  have hPr : (0 : ℝ) < P := by exact_mod_cast hP
  have hLr : (0 : ℝ) < 2 ^ L := by positivity
  have h2 := cis1_sub_le (((x * 2 ^ L / P : ℕ) : ℝ) / 2 ^ L) ((x : ℝ) / P)
  have hy1 : ((x * 2 ^ L / P : ℕ) : ℝ) * P ≤ x * 2 ^ L := by
    exact_mod_cast Nat.div_mul_le_self (x * 2 ^ L) P
  have hy2 : (x : ℝ) * 2 ^ L < (((x * 2 ^ L / P : ℕ) : ℝ) + 1) * P := by
    have hlt := Nat.lt_div_mul_add (a := x * 2 ^ L) hP
    have hlt' : x * 2 ^ L < (x * 2 ^ L / P + 1) * P := by rw [add_mul, one_mul]; exact hlt
    exact_mod_cast hlt'
  have hd : |((x * 2 ^ L / P : ℕ) : ℝ) / 2 ^ L - (x : ℝ) / P| ≤ 1 / 2 ^ L := by
    rw [abs_sub_comm]
    have e : (x : ℝ) / P - ((x * 2 ^ L / P : ℕ) : ℝ) / 2 ^ L =
        ((x : ℝ) * 2 ^ L - ((x * 2 ^ L / P : ℕ) : ℝ) * P) / (P * 2 ^ L) := by field_simp
    rw [e, abs_of_nonneg (div_nonneg (by linarith) (by positivity)), div_le_div_iff₀ (by positivity) hLr]
    nlinarith
  calc ‖toC F (eeF F L P x) - cis1 ((x : ℝ) / P)‖
      = ‖(toC F (eeF F L P x) - cis1 (((x * 2 ^ L / P : ℕ) : ℝ) / 2 ^ L)) +
          (cis1 (((x * 2 ^ L / P : ℕ) : ℝ) / 2 ^ L) - cis1 ((x : ℝ) / P))‖ := by ring_nf
    _ ≤ ‖toC F (eeF F L P x) - cis1 (((x * 2 ^ L / P : ℕ) : ℝ) / 2 ^ L)‖ +
          ‖cis1 (((x * 2 ^ L / P : ℕ) : ℝ) / 2 ^ L) - cis1 ((x : ℝ) / P)‖ := norm_add_le _ _
    _ ≤ 30 * L / 2 ^ F + 2 * π * (1 / 2 ^ L) :=
        add_le_add h1 (h2.trans (mul_le_mul_of_nonneg_left hd (by positivity)))
    _ ≤ 30 * L / 2 ^ F + 7 / 2 ^ L := by
        have hpi := Real.pi_lt_d2
        have : 2 * π * (1 / 2 ^ L) ≤ 7 / 2 ^ L := by
          rw [mul_one_div]; exact div_le_div_of_nonneg_right (by linarith) hLr.le
        linarith

/-- Halving `(1 + z) / 2` in fixed point. -/
def hlfF (F : ℕ) (g : ℤ × ℤ) : ℤ × ℤ := ((2 ^ F + g.1) / 2, g.2 / 2)

theorem hlfF_err (F : ℕ) (g : ℤ × ℤ) (E : ℂ) :
    ‖toC F (hlfF F g) - (1 + E) / 2‖ ≤ ‖toC F g - E‖ / 2 + 1 / 2 ^ F := by
  have hK : (0 : ℝ) < 2 ^ F := by positivity
  have h1 := floor_div_err (2 ^ F + g.1) 2 (by norm_num)
  have h2 := floor_div_err g.2 2 (by norm_num)
  have he : toC F (hlfF F g) - (1 + E) / 2 = (toC F g - E) / 2 +
      (⟨(((2 ^ F + g.1) / 2 : ℤ) : ℝ) / 2 ^ F - ((2 ^ F + g.1 : ℤ) : ℝ) / 2 / 2 ^ F,
        ((g.2 / 2 : ℤ) : ℝ) / 2 ^ F - (g.2 : ℝ) / 2 / 2 ^ F⟩ : ℂ) := by
    apply Complex.ext <;> simp [toC, hlfF] <;> field_simp <;> ring
  rw [he]
  have h1 := norm_add_le ((toC F g - E) / 2)
    (⟨(((2 ^ F + g.1) / 2 : ℤ) : ℝ) / 2 ^ F - ((2 ^ F + g.1 : ℤ) : ℝ) / 2 / 2 ^ F,
      ((g.2 / 2 : ℤ) : ℝ) / 2 ^ F - (g.2 : ℝ) / 2 / 2 ^ F⟩ : ℂ)
  rw [norm_div, Complex.norm_two] at h1
  have h2 : ‖(⟨(((2 ^ F + g.1) / 2 : ℤ) : ℝ) / 2 ^ F - ((2 ^ F + g.1 : ℤ) : ℝ) / 2 / 2 ^ F,
      ((g.2 / 2 : ℤ) : ℝ) / 2 ^ F - (g.2 : ℝ) / 2 / 2 ^ F⟩ : ℂ)‖ ≤
      |(((2 ^ F + g.1) / 2 : ℤ) : ℝ) / 2 ^ F - ((2 ^ F + g.1 : ℤ) : ℝ) / 2 / 2 ^ F| +
      |((g.2 / 2 : ℤ) : ℝ) / 2 ^ F - (g.2 : ℝ) / 2 / 2 ^ F| :=
    Complex.norm_le_abs_re_add_abs_im _
  have ha : |(((2 ^ F + g.1) / 2 : ℤ) : ℝ) / 2 ^ F - ((2 ^ F + g.1 : ℤ) : ℝ) / 2 / 2 ^ F| ≤ (1 / 2) / 2 ^ F := by
    rw [← sub_div, abs_div, abs_of_pos hK]
    refine div_le_div_of_nonneg_right ?_ hK.le
    rcases Int.emod_two_eq_zero_or_one (2 ^ F + g.1) with h | h
    · have hdiv : ((2 ^ F + g.1 : ℤ) : ℝ) = 2 * (((2 ^ F + g.1) / 2 : ℤ) : ℝ) := by
        have := Int.mul_ediv_add_emod (2 ^ F + g.1) 2; rw [h, add_zero] at this; exact_mod_cast this.symm
      rw [hdiv]; simp
    · have hdiv : ((2 ^ F + g.1 : ℤ) : ℝ) = 2 * (((2 ^ F + g.1) / 2 : ℤ) : ℝ) + 1 := by
        have := Int.mul_ediv_add_emod (2 ^ F + g.1) 2; rw [h] at this; exact_mod_cast this.symm
      rw [hdiv]; rw [abs_le]; constructor <;> linarith
  have hb : |((g.2 / 2 : ℤ) : ℝ) / 2 ^ F - (g.2 : ℝ) / 2 / 2 ^ F| ≤ (1 / 2) / 2 ^ F := by
    rw [← sub_div, abs_div, abs_of_pos hK]
    refine div_le_div_of_nonneg_right ?_ hK.le
    rcases Int.emod_two_eq_zero_or_one g.2 with h | h
    · have hdiv : (g.2 : ℝ) = 2 * ((g.2 / 2 : ℤ) : ℝ) := by
        have := Int.mul_ediv_add_emod g.2 2; rw [h, add_zero] at this; exact_mod_cast this.symm
      rw [hdiv]; simp
    · have hdiv : (g.2 : ℝ) = 2 * ((g.2 / 2 : ℤ) : ℝ) + 1 := by
        have := Int.mul_ediv_add_emod g.2 2; rw [h] at this; exact_mod_cast this.symm
      rw [hdiv]; rw [abs_le]; constructor <;> linarith
  have hsum_half : (1 / 2 : ℝ) / 2 ^ F + (1 / 2 : ℝ) / 2 ^ F = 1 / 2 ^ F := by ring
  linarith [h1, h2, ha, hb, hsum_half]

/-- Elementary cubic lower bound `x - x^3 / 6 ≤ sin x` for `x ≥ 0`. -/
theorem sub_cube_div_six_le_sin {x : ℝ} (hx : 0 ≤ x) : x - x ^ 3 / 6 ≤ Real.sin x := by
  have hcos : ∀ t ≥ (0 : ℝ), 1 - t ^ 2 / 2 ≤ Real.cos t := by
    intro t ht
    have hf : ∀ u ∈ Set.Icc (0 : ℝ) t,
        HasDerivAt (fun s => Real.cos s - (1 - s ^ 2 / 2)) (-Real.sin u + u) u := fun u _ => by
      have h1 := Real.hasDerivAt_cos u
      have h2 : HasDerivAt (fun s : ℝ => 1 - s ^ 2 / 2) (-u) u := by
        convert (hasDerivAt_const u (1 : ℝ)).sub ((hasDerivAt_pow 2 u).div_const 2) using 1; ring
      convert h1.sub h2 using 1; ring
    have hmono : MonotoneOn (fun s => Real.cos s - (1 - s ^ 2 / 2)) (Set.Icc 0 t) :=
      monotoneOn_of_deriv_nonneg (convex_Icc 0 t)
        (fun u hu => (hf u hu).continuousAt.continuousWithinAt)
        (fun u hu => (hf u (interior_subset hu)).differentiableAt.differentiableWithinAt)
        (fun u hu => by
          rw [(hf u (interior_subset hu)).deriv]
          linarith [Real.sin_le (interior_subset hu).1])
    have h0 := hmono (Set.left_mem_Icc.mpr ht) (Set.right_mem_Icc.mpr ht) ht
    simp only [Real.cos_zero, sq, mul_zero, zero_div, sub_zero, sub_self] at h0
    linarith
  have hf : ∀ u ∈ Set.Icc (0 : ℝ) x,
      HasDerivAt (fun s => Real.sin s - (s - s ^ 3 / 6)) (Real.cos u - (1 - u ^ 2 / 2)) u := fun u _ => by
    have h1 := Real.hasDerivAt_sin u
    have h2 : HasDerivAt (fun s : ℝ => s - s ^ 3 / 6) (1 - u ^ 2 / 2) u := by
      have hp : HasDerivAt (fun s : ℝ => s ^ 3 / 6) (u ^ 2 / 2) u := by
        convert (hasDerivAt_pow 3 u).div_const (6 : ℝ) using 1; norm_num; ring
      exact (hasDerivAt_id' u).sub hp
    exact h1.sub h2
  have hmono : MonotoneOn (fun s => Real.sin s - (s - s ^ 3 / 6)) (Set.Icc 0 x) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 x)
      (fun u hu => (hf u hu).continuousAt.continuousWithinAt)
      (fun u hu => (hf u (interior_subset hu)).differentiableAt.differentiableWithinAt)
      (fun u hu => by
        rw [(hf u (interior_subset hu)).deriv]
        linarith [hcos u (interior_subset hu).1])
  have h0 := hmono (Set.left_mem_Icc.mpr hx) (Set.right_mem_Icc.mpr hx) hx
  simp only [Real.sin_zero, zero_pow (by norm_num : 3 ≠ 0), zero_div, sub_self] at h0
  linarith

/-- Fixed-point `2π` directly from `Det.hv` at `j = F / 2` (zero Machin/arctan code!). -/
def twopiF (F : ℕ) : ℤ := (hv F (F / 2)).2 * 2 ^ (F / 2 + 2)

theorem twopiF_err (F : ℕ) (hF : 8 ≤ F) :
    |((twopiF F : ℝ) / 2 ^ F) - 2 * π| ≤ 100 / 2 ^ (F / 2) := by
  set j := F / 2
  have hsin := (hv_err F hF j).2
  set θ : ℝ := π / 2 ^ (j + 1)
  have hθ0 : 0 ≤ θ := by positivity
  have hscale : (2 : ℝ) ^ (j + 2) * θ = 2 * π := by
    dsimp only [θ]; rw [pow_succ]; field_simp [(show (2 : ℝ) ^ (j + 1) ≠ 0 by positivity)]
  have hsin_err : |2 * π - (2 : ℝ) ^ (j + 2) * Real.sin θ| ≤ 3 / (4 : ℝ) ^ j := by
    have h1 := Real.sin_le hθ0
    have h2 := sub_cube_div_six_le_sin hθ0
    have hnn : 0 ≤ 2 * π - (2 : ℝ) ^ (j + 2) * Real.sin θ := by
      have := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 2 ^ (j + 2))
      linarith
    rw [abs_of_nonneg hnn]
    have h3 : 2 * π - (2 : ℝ) ^ (j + 2) * Real.sin θ ≤ (2 : ℝ) ^ (j + 2) * (θ ^ 3 / 6) := by
      have := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ 2 ^ (j + 2))
      linarith
    have h4 : (2 : ℝ) ^ (j + 2) * (θ ^ 3 / 6) = (π ^ 3 / 12) / (4 : ℝ) ^ j := by
      dsimp only [θ]
      have h4j : (4 : ℝ) ^ j = ((2 : ℝ) ^ j) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
      rw [h4j, pow_add, pow_add]
      have h2j : (2 : ℝ) ^ j ≠ 0 := by positivity
      field_simp [h2j]; ring
    have hpi : π ^ 3 / 12 ≤ 3 := by
      have := Real.pi_lt_d2
      have h1 : π ^ 3 ≤ (3.15 : ℝ) ^ 3 := pow_le_pow_left₀ Real.pi_pos.le this.le 3
      linarith [show (3.15 : ℝ) ^ 3 / 12 ≤ 3 by norm_num]
    rw [h4] at h3
    exact h3.trans (div_le_div_of_nonneg_right hpi (by positivity))
  have hhv_err : |((twopiF F : ℝ) / 2 ^ F) - (2 : ℝ) ^ (j + 2) * Real.sin θ| ≤ 96 / (2 : ℝ) ^ j := by
    have heq : ((twopiF F : ℝ) / 2 ^ F) - (2 : ℝ) ^ (j + 2) * Real.sin θ =
        ((2 : ℝ) ^ (j + 2) / 2 ^ F) * (((hv F j).2 : ℝ) - 2 ^ F * Real.sin θ) := by
      unfold twopiF; change (((hv F j).2 * 2 ^ (j + 2) : ℤ) : ℝ) / 2 ^ F - _ = _
      push_cast; field_simp [(show (2 : ℝ) ^ F ≠ 0 by positivity)]
    rw [heq, abs_mul, abs_of_pos (by positivity)]
    have hmul := mul_le_mul_of_nonneg_left hsin (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (j + 2) / 2 ^ F)
    have hpow : (2 : ℝ) ^ (j + 2) / 2 ^ F * 12 ≤ 96 / (2 : ℝ) ^ j := by
      have hFge : 2 * j ≤ F := Nat.mul_div_le F 2
      have hFle : F ≤ 2 * j + 1 := by omega
      have h2F : (2 : ℝ) ^ (2 * j) ≤ (2 : ℝ) ^ F := pow_le_pow_right₀ (by norm_num) hFge
      have hdiv : (2 : ℝ) ^ (j + 2) * 12 / (2 : ℝ) ^ F ≤ (2 : ℝ) ^ (j + 2) * 12 / (2 : ℝ) ^ (2 * j) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) h2F
      have hsimp : (2 : ℝ) ^ (j + 2) * 12 / (2 : ℝ) ^ (2 * j) = 48 / (2 : ℝ) ^ j := by
        rw [pow_add, two_mul, pow_add]; field_simp [(show (2 : ℝ) ^ j ≠ 0 by positivity)]; ring
      have h48 : 48 / (2 : ℝ) ^ j ≤ 96 / (2 : ℝ) ^ j :=
        div_le_div_of_nonneg_right (by norm_num) (by positivity)
      linarith [show (2 : ℝ) ^ (j + 2) / 2 ^ F * 12 = (2 : ℝ) ^ (j + 2) * 12 / 2 ^ F by ring]
    exact hmul.trans hpow
  have h4le : 3 / (4 : ℝ) ^ j ≤ 4 / (2 : ℝ) ^ j := by
    have h24 : (2 : ℝ) ^ j ≤ (4 : ℝ) ^ j := pow_le_pow_left₀ (by norm_num) (by norm_num) j
    exact (div_le_div_of_nonneg_left (by norm_num) (by positivity) h24).trans
      (div_le_div_of_nonneg_right (by norm_num) (by positivity))
  have htri := abs_add_le (((twopiF F : ℝ) / 2 ^ F) - (2 : ℝ) ^ (j + 2) * Real.sin θ)
    ((2 : ℝ) ^ (j + 2) * Real.sin θ - 2 * π)
  rw [abs_sub_comm ((2 : ℝ) ^ (j + 2) * Real.sin θ) (2 * π)] at htri
  have hcomb : ((twopiF F : ℝ) / 2 ^ F) - 2 * π =
      (((twopiF F : ℝ) / 2 ^ F) - (2 : ℝ) ^ (j + 2) * Real.sin θ) +
        ((2 : ℝ) ^ (j + 2) * Real.sin θ - 2 * π) := by ring
  rw [hcomb]
  have h100 : (96 : ℝ) / (2 : ℝ) ^ j + 4 / (2 : ℝ) ^ j = 100 / (2 : ℝ) ^ j := by ring
  exact htri.trans (by linarith)

/-! ## 2. Half-Angle Real-Denominator Geometric Sum -/

/-- Exact geometric sum `∑_{d < L} cis1 (θ * d)`. -/
noncomputable def geomSum (L : ℕ) (θ : ℝ) : ℂ := ∑ d ∈ range L, cis1 (θ * (d : ℝ))

theorem geomSum_norm_le (L : ℕ) (θ : ℝ) : ‖geomSum L θ‖ ≤ (L : ℝ) := by
  unfold geomSum
  calc ‖∑ d ∈ range L, cis1 (θ * (d : ℝ))‖
      ≤ ∑ d ∈ range L, ‖cis1 (θ * (d : ℝ))‖ := norm_sum_le _ _
    _ = ∑ _d ∈ range L, (1 : ℝ) := sum_congr rfl fun _ _ => norm_cis1 _
    _ = (L : ℝ) := by simp

theorem geomSum_int (L : ℕ) (k : ℤ) : geomSum L (k : ℝ) = (L : ℂ) := by
  unfold geomSum
  have h1 : ∀ d ∈ range L, cis1 ((k : ℝ) * (d : ℝ)) = 1 := fun d _ => by
    rw [show (k : ℝ) * (d : ℝ) = ((k * (d : ℤ) : ℤ) : ℝ) by push_cast; ring, cis1_int]
  rw [sum_congr rfl h1, sum_const, card_range, nsmul_eq_mul, mul_one]

/-- **Half-Angle Real-Denominator Identity**:
`∑_{d < L} e(θ d) = e(((L - 1) / 2) θ) · sin(π L θ) / sin(π θ)` whenever `sin(π θ) ≠ 0`. -/
theorem geomSum_eq_halfAngle (L : ℕ) (θ : ℝ) (hsin : Real.sin (π * θ) ≠ 0) :
    geomSum L θ = cis1 ((((L : ℝ) - 1) / 2) * θ) * ((Real.sin (π * (L : ℝ) * θ) / Real.sin (π * θ) : ℝ) : ℂ) := by
  have hdiff : ∀ u : ℝ, cis1 (u / 2) - cis1 (-(u / 2)) = ((2 * Real.sin (π * u) : ℝ) : ℂ) * I := fun u => by
    rw [cis1_eq, cis1_eq, show 2 * π * (u / 2) = π * u by ring,
      show 2 * π * -(u / 2) = -(π * u) by ring, Real.cos_neg, Real.sin_neg]
    push_cast; ring
  have hden_ne : ((2 * Real.sin (π * θ) : ℝ) : ℂ) * I ≠ 0 := by
    refine mul_ne_zero ?_ Complex.I_ne_zero
    exact Complex.ofReal_ne_zero.mpr (mul_ne_zero (by norm_num) hsin)
  apply mul_left_cancel₀ hden_ne
  rw [← hdiff θ]
  unfold geomSum
  rw [mul_sum]
  have htele : ∀ d : ℕ, (cis1 (θ / 2) - cis1 (-(θ / 2))) * cis1 (θ * (d : ℝ)) =
      cis1 (θ * ((d + 1 : ℕ) : ℝ) - θ / 2) - cis1 (θ * (d : ℝ) - θ / 2) := fun d => by
    rw [sub_mul, ← cis1_add, ← cis1_add]; congr 2 <;> push_cast <;> ring
  rw [sum_congr rfl fun d _ => htele d, sum_range_sub (fun d => cis1 (θ * (d : ℝ) - θ / 2)) L]
  simp only [Nat.cast_zero, mul_zero, zero_sub]
  have hfac : cis1 (θ * (L : ℝ) - θ / 2) - cis1 (-(θ / 2)) =
      cis1 ((((L : ℝ) - 1) / 2) * θ) * (cis1 (((L : ℝ) * θ) / 2) - cis1 (-(((L : ℝ) * θ) / 2))) := by
    rw [mul_sub, ← cis1_add, ← cis1_add]; congr 2 <;> ring
  rw [hfac, hdiff ((L : ℝ) * θ), hdiff θ, show π * ((L : ℝ) * θ) = π * (L : ℝ) * θ by ring]
  have hneC : (Real.sin (π * θ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsin
  simp only [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_ofNat]
  rw [div_eq_mul_inv]
  calc cis1 ((((L : ℝ) - 1) / 2) * θ) * (2 * (Real.sin (π * (L : ℝ) * θ) : ℂ) * I)
      = (2 * (Real.sin (π * (L : ℝ) * θ) : ℂ) * I * cis1 ((((L : ℝ) - 1) / 2) * θ)) *
          ((Real.sin (π * θ) : ℂ) * (Real.sin (π * θ) : ℂ)⁻¹) := by
        rw [mul_inv_cancel₀ hneC, mul_one]; ring
    _ = 2 * (Real.sin (π * θ) : ℂ) * I *
          (cis1 ((((L : ℝ) - 1) / 2) * θ) * ((Real.sin (π * (L : ℝ) * θ) : ℂ) * (Real.sin (π * θ) : ℂ)⁻¹)) := by ring

/-- Lower bound on `sin (π r / P)` for `1 ≤ r < P`: `2 / P ≤ sin (π r / P)`. -/
theorem sin_pi_div_ge {P r : ℕ} (hr1 : 1 ≤ r) (hrP : r < P) :
    2 / (P : ℝ) ≤ Real.sin (π * (r : ℝ) / P) := by
  have hP0 : (0 : ℝ) < P := by exact_mod_cast (show 0 < P by omega)
  have hpi0 : (0 : ℝ) < π := Real.pi_pos
  by_cases hhalf : 2 * r ≤ P
  · have hle : π * (r : ℝ) / P ≤ π / 2 := by
      rw [div_le_div_iff₀ hP0 (by norm_num)]
      have : 2 * (r : ℝ) ≤ P := by exact_mod_cast hhalf
      nlinarith
    have hlin := Real.mul_le_sin (by positivity) hle
    have hsimp : (2 / π) * (π * (r : ℝ) / P) = 2 * (r : ℝ) / P := by field_simp [hpi0.ne']
    have hr1R : (1 : ℝ) ≤ r := by exact_mod_cast hr1
    rw [hsimp] at hlin
    exact (div_le_div_of_nonneg_right (by linarith) hP0.le).trans hlin
  · have hsym : Real.sin (π * (r : ℝ) / P) = Real.sin (π * ((P - r : ℕ) : ℝ) / P) := by
      have hcast : ((P - r : ℕ) : ℝ) = (P : ℝ) - (r : ℝ) := Nat.cast_sub hrP.le
      rw [hcast, show π * ((P : ℝ) - (r : ℝ)) / P = π - π * (r : ℝ) / P by field_simp [hP0.ne'],
        Real.sin_pi_sub]
    rw [hsym]
    have hle : π * ((P - r : ℕ) : ℝ) / P ≤ π / 2 := by
      rw [div_le_div_iff₀ hP0 (by norm_num)]
      have : 2 * ((P - r : ℕ) : ℝ) ≤ P := by exact_mod_cast (show 2 * (P - r) ≤ P by omega)
      nlinarith
    have hlin := Real.mul_le_sin (by positivity) hle
    have hsimp : (2 / π) * (π * ((P - r : ℕ) : ℝ) / P) = 2 * ((P - r : ℕ) : ℝ) / P := by field_simp [hpi0.ne']
    have h1R : (1 : ℝ) ≤ ((P - r : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ P - r by omega)
    rw [hsimp] at hlin
    exact (div_le_div_of_nonneg_right (by linarith) hP0.le).trans hlin

/-- Fixed-point half-angle geometric sum `geomSumF F L_ang P L a ≈ 2^F ∑_{d < L} e(a d / P)`.
Uses ONLY `eeF F L_ang (2 * P)` (3 calls) + 1 integer division (zero overflow for `L ≤ 2^{0.05 n}`). -/
def geomSumF (F L_ang P L a : ℕ) : ℤ × ℤ :=
  if L = 0 then (0, 0)
  else
    let r := a % P
    if r = 0 then ((L : ℤ) * 2 ^ F, 0)
    else
      let den := (eeF F L_ang (2 * P) r).2
      let num := (eeF F L_ang (2 * P) ((L * r) % (2 * P))).2
      let ph := eeF F L_ang (2 * P) (((L - 1) * r) % (2 * P))
      let rat := (num * 2 ^ F) / den
      ((ph.1 * rat) / 2 ^ F, (ph.2 * rat) / 2 ^ F)

theorem geomSumF_err (F L_ang P L a : ℕ)
    (hF : 8 ≤ F) (hLang : 30 * L_ang ≤ 2 ^ F) (hP : 0 < P)
    (hε : 30 * (L_ang : ℝ) / 2 ^ F + 7 / 2 ^ L_ang ≤ 1 / (2 * (P : ℝ))) :
    ‖toC F (geomSumF F L_ang P L a) - geomSum L ((a : ℝ) / P)‖ ≤
      (2 * (L : ℝ) + 4) * (P : ℝ) * (30 * (L_ang : ℝ) / 2 ^ F + 7 / 2 ^ L_ang) + 6 / 2 ^ F := by
  set ε : ℝ := 30 * (L_ang : ℝ) / 2 ^ F + 7 / 2 ^ L_ang
  have hε0 : 0 ≤ ε := by positivity
  have hK : (0 : ℝ) < 2 ^ F := by positivity
  have hKz : (0 : ℤ) < 2 ^ F := by positivity
  have hP0 : (0 : ℝ) < P := by exact_mod_cast hP
  unfold geomSumF
  by_cases hL0 : L = 0
  · subst hL0
    have h0 : toC F (0, 0) = 0 := by apply Complex.ext <;> simp [toC]
    simp only [↓reduceIte, h0, geomSum, range_zero, sum_empty, sub_self, norm_zero]
    positivity
  simp only [hL0, ↓reduceIte]
  set r := a % P
  have hr_eq : geomSum L ((a : ℝ) / P) = geomSum L ((r : ℝ) / P) := by
    unfold geomSum; refine sum_congr rfl fun d _ => ?_
    have hdiv : a = P * (a / P) + r := (Nat.div_add_mod a P).symm
    have hcast : (a : ℝ) = (P : ℝ) * ((a / P : ℕ) : ℝ) + (r : ℝ) := by exact_mod_cast hdiv
    have heq : (a : ℝ) / P * (d : ℝ) = (r : ℝ) / P * (d : ℝ) + ((((a / P) * d : ℕ) : ℤ) : ℝ) := by
      rw [hcast, Int.cast_natCast, Nat.cast_mul]; field_simp [hP0.ne']; ring
    rw [heq, cis1_add_int]
  rw [hr_eq]
  by_cases hr0 : r = 0
  · simp only [hr0, ↓reduceIte]
    have h0 : geomSum L ((0 : ℕ) / (P : ℝ)) = (L : ℂ) := by
      simpa using geomSum_int L 0
    rw [h0]
    have htoC : toC F ((L : ℤ) * 2 ^ F, 0) = (L : ℂ) := by
      apply Complex.ext <;> simp [toC, hK.ne']
    rw [htoC, sub_self, norm_zero]; positivity
  simp only [hr0, ↓reduceIte]
  have hr1 : 1 ≤ r := by omega
  have hrP : r < P := Nat.mod_lt a hP
  have hsin_ge : 2 / (P : ℝ) ≤ Real.sin (π * (r : ℝ) / P) := sin_pi_div_ge hr1 hrP
  have hsin_pos : 0 < Real.sin (π * (r : ℝ) / P) := lt_of_lt_of_le (by positivity) hsin_ge
  have h2P : 0 < 2 * P := by omega
  -- Exact rewrite of `geomSum` via `geomSum_eq_halfAngle`
  rw [geomSum_eq_halfAngle L ((r : ℝ) / P) (by
    rw [show π * ((r : ℝ) / P) = π * (r : ℝ) / P by ring]; exact hsin_pos.ne')]
  -- Error bounds for the 3 calls to `eeF F L_ang (2 * P)`
  have herr_den_c := eeF_err F L_ang (2 * P) r hF hLang h2P
  have herr_num_c := eeF_err F L_ang (2 * P) ((L * r) % (2 * P)) hF hLang h2P
  have herr_ph_c := eeF_err F L_ang (2 * P) (((L - 1) * r) % (2 * P)) hF hLang h2P
  -- Rewrite `cis1 (x % (2*P) / (2*P)) = cis1 (x / (2*P))`
  have hcis_mod : ∀ x : ℕ, cis1 (((x % (2 * P) : ℕ) : ℝ) / ((2 * P : ℕ) : ℝ)) =
      cis1 ((x : ℝ) / (2 * (P : ℝ))) := fun x => by
    have hdiv : x = 2 * P * (x / (2 * P)) + x % (2 * P) := (Nat.div_add_mod x (2 * P)).symm
    have hcast : (x : ℝ) = 2 * (P : ℝ) * ((x / (2 * P) : ℕ) : ℝ) + ((x % (2 * P) : ℕ) : ℝ) := by
      exact_mod_cast hdiv
    have heq : (x : ℝ) / (2 * (P : ℝ)) =
        ((x % (2 * P) : ℕ) : ℝ) / ((2 * P : ℕ) : ℝ) + (((x / (2 * P) : ℕ) : ℤ) : ℝ) := by
      rw [hcast, Nat.cast_mul, Nat.cast_ofNat, Int.cast_natCast]; field_simp [hP0.ne']; ring
    rw [heq, cis1_add_int]
  set den := (eeF F L_ang (2 * P) r).2
  set num := (eeF F L_ang (2 * P) ((L * r) % (2 * P))).2
  set ph := eeF F L_ang (2 * P) (((L - 1) * r) % (2 * P))
  set rat := (num * 2 ^ F) / den
  set sDen : ℝ := Real.sin (π * (r : ℝ) / P)
  set sNum : ℝ := Real.sin (π * (L : ℝ) * ((r : ℝ) / P))
  set phEx : ℂ := cis1 ((((L : ℝ) - 1) / 2) * ((r : ℝ) / P))
  have hden_err : |(den : ℝ) / 2 ^ F - sDen| ≤ ε := by
    have him := (Complex.abs_im_le_norm (toC F (eeF F L_ang (2 * P) r) - cis1 ((r : ℝ) / ((2 * P : ℕ) : ℝ)))).trans herr_den_c
    have harg : 2 * π * ((r : ℝ) / ((2 * P : ℕ) : ℝ)) = π * (r : ℝ) / P := by
      push_cast; field_simp [hP0.ne']
    rw [Complex.sub_im, cis1_im, harg] at him
    simpa [toC, den, sDen, ε] using him
  have hnum_err : |(num : ℝ) / 2 ^ F - sNum| ≤ ε := by
    rw [hcis_mod (L * r)] at herr_num_c
    have him := (Complex.abs_im_le_norm (toC F (eeF F L_ang (2 * P) ((L * r) % (2 * P))) -
      cis1 (((L * r : ℕ) : ℝ) / (2 * (P : ℝ))))).trans herr_num_c
    have harg : 2 * π * (((L * r : ℕ) : ℝ) / (2 * (P : ℝ))) = π * (L : ℝ) * ((r : ℝ) / P) := by
      push_cast; field_simp [hP0.ne']
    rw [Complex.sub_im, cis1_im, harg] at him
    simpa [toC, num, sNum, ε] using him
  have hph_err : ‖toC F ph - phEx‖ ≤ ε := by
    rw [hcis_mod ((L - 1) * r)] at herr_ph_c
    have hL1 : (((L - 1 : ℕ) : ℝ)) = (L : ℝ) - 1 := by simpa using Nat.cast_sub (show 1 ≤ L by omega)
    have heq : (((L - 1) * r : ℕ) : ℝ) / (2 * (P : ℝ)) = (((L : ℝ) - 1) / 2) * ((r : ℝ) / P) := by
      rw [Nat.cast_mul, hL1]; ring
    rw [heq] at herr_ph_c
    exact herr_ph_c
  -- `den / 2^F ≥ 3 / (2 P) > 0`, hence `den > 0`
  have hden_lo : 3 / (2 * (P : ℝ)) ≤ (den : ℝ) / 2 ^ F := by
    have := (abs_le.mp hden_err).1; linarith [show 2 / (P : ℝ) - 1 / (2 * (P : ℝ)) = 3 / (2 * (P : ℝ)) by ring]
  have hden_posR : 0 < (den : ℝ) := by
    have : 0 < (den : ℝ) / 2 ^ F := lt_of_lt_of_le (by positivity) hden_lo
    exact (div_pos_iff_of_pos_right hK).mp this
  have hden_posZ : (0 : ℤ) < den := by exact_mod_cast hden_posR
  -- `|sNum / sDen| ≤ L` (since `‖geomSum L‖ ≤ L` and `‖phEx‖ = 1`!)
  have hrat_ex_bd : |sNum / sDen| ≤ (L : ℝ) := by
    have h1 := geomSum_norm_le L ((r : ℝ) / P)
    rw [geomSum_eq_halfAngle L ((r : ℝ) / P) (by
      rw [show π * ((r : ℝ) / P) = π * (r : ℝ) / P by ring]; exact hsin_pos.ne')] at h1
    rw [norm_mul, norm_cis1, one_mul, Complex.norm_real, Real.norm_eq_abs] at h1
    simpa [sNum, sDen, show π * (L : ℝ) * ((r : ℝ) / P) = π * (L : ℝ) * ((r : ℝ) / P) from rfl,
      show π * ((r : ℝ) / P) = π * (r : ℝ) / P by ring] using h1
  -- Error of `rat / 2^F` from `sNum / sDen`
  have hrat_err : |(rat : ℝ) / 2 ^ F - sNum / sDen| ≤ ((2 / 3 : ℝ) * ((L : ℝ) + 1) * (P : ℝ)) * ε + 1 / 2 ^ F := by
    have hfl := floor_div_err (num * 2 ^ F) den hden_posZ
    have hfl' : |(rat : ℝ) / 2 ^ F - ((num : ℝ) / 2 ^ F) / ((den : ℝ) / 2 ^ F)| ≤ 1 / 2 ^ F := by
      have heq : (rat : ℝ) / 2 ^ F - ((num : ℝ) / 2 ^ F) / ((den : ℝ) / 2 ^ F) =
          ((rat : ℝ) - ((num * 2 ^ F : ℤ) : ℝ) / (den : ℝ)) / 2 ^ F := by
        push_cast; field_simp [hK.ne', hden_posR.ne']
      rw [heq, abs_div, abs_of_pos hK]
      exact div_le_div_of_nonneg_right (by simpa [rat] using hfl) hK.le
    have hq_err : |((num : ℝ) / 2 ^ F) / ((den : ℝ) / 2 ^ F) - sNum / sDen| ≤
        ((2 / 3 : ℝ) * ((L : ℝ) + 1) * (P : ℝ)) * ε := by
      have heq : ((num : ℝ) / 2 ^ F) / ((den : ℝ) / 2 ^ F) - sNum / sDen =
          (((num : ℝ) / 2 ^ F - sNum) - (sNum / sDen) * ((den : ℝ) / 2 ^ F - sDen)) / ((den : ℝ) / 2 ^ F) := by
        field_simp [hden_posR.ne', hK.ne', hsin_pos.ne']; ring
      rw [heq, abs_div, abs_of_pos (div_pos hden_posR hK)]
      have hnum_b : |((num : ℝ) / 2 ^ F - sNum) - (sNum / sDen) * ((den : ℝ) / 2 ^ F - sDen)| ≤
          ((L : ℝ) + 1) * ε := by
        calc _ ≤ |(num : ℝ) / 2 ^ F - sNum| + |(sNum / sDen) * ((den : ℝ) / 2 ^ F - sDen)| := abs_sub _ _
          _ = |(num : ℝ) / 2 ^ F - sNum| + |sNum / sDen| * |(den : ℝ) / 2 ^ F - sDen| := by rw [abs_mul]
          _ ≤ ε + (L : ℝ) * ε := add_le_add hnum_err (mul_le_mul hrat_ex_bd hden_err (abs_nonneg _) (by positivity))
          _ = ((L : ℝ) + 1) * ε := by ring
      calc _ ≤ (((L : ℝ) + 1) * ε) / (3 / (2 * (P : ℝ))) :=
            div_le_div₀ (by positivity) hnum_b (by positivity) hden_lo
        _ = ((2 / 3 : ℝ) * ((L : ℝ) + 1) * (P : ℝ)) * ε := by field_simp [hP0.ne']
    have htri := abs_add_le ((rat : ℝ) / 2 ^ F - ((num : ℝ) / 2 ^ F) / ((den : ℝ) / 2 ^ F))
      (((num : ℝ) / 2 ^ F) / ((den : ℝ) / 2 ^ F) - sNum / sDen)
    rw [show (rat : ℝ) / 2 ^ F - sNum / sDen =
      ((rat : ℝ) / 2 ^ F - ((num : ℝ) / 2 ^ F) / ((den : ℝ) / 2 ^ F)) +
      (((num : ℝ) / 2 ^ F) / ((den : ℝ) / 2 ^ F) - sNum / sDen) by ring]
    exact htri.trans (by linarith)
  -- Final product `(ph * rat) / 2^F` error bound
  have hprod_fl : ‖toC F ((ph.1 * rat) / 2 ^ F, (ph.2 * rat) / 2 ^ F) -
      toC F ph * (((rat : ℝ) / 2 ^ F : ℝ) : ℂ)‖ ≤ 2 / 2 ^ F := by
    refine (toC_sub_norm F _ _).trans (div_le_div_of_nonneg_right ?_ hK.le)
    have hre : 2 ^ F * (toC F ph * (((rat : ℝ) / 2 ^ F : ℝ) : ℂ)).re = ((ph.1 * rat : ℤ) : ℝ) / 2 ^ F := by
      simp only [toC, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
      push_cast; field_simp [hK.ne']
    have him : 2 ^ F * (toC F ph * (((rat : ℝ) / 2 ^ F : ℝ) : ℂ)).im = ((ph.2 * rat : ℤ) : ℝ) / 2 ^ F := by
      simp only [toC, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add]
      push_cast; field_simp [hK.ne']
    rw [hre, him]
    have hf1 := floor_div_err (ph.1 * rat) (2 ^ F) hKz
    have hf2 := floor_div_err (ph.2 * rat) (2 ^ F) hKz
    dsimp only; push_cast at hf1 hf2 ⊢; linarith
  have hph_norm : ‖toC F ph‖ ≤ 1 + ε := by
    calc ‖toC F ph‖ = ‖(toC F ph - phEx) + phEx‖ := by ring_nf
      _ ≤ ‖toC F ph - phEx‖ + ‖phEx‖ := norm_add_le _ _
      _ ≤ ε + 1 := add_le_add hph_err (le_of_eq (norm_cis1 _))
      _ = 1 + ε := by ring
  have hε_half : ε ≤ 1 / 2 := hε.trans (by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have : (1 : ℝ) ≤ P := by exact_mod_cast hP
    linarith)
  have hP1 : (1 : ℝ) ≤ P := by exact_mod_cast hP
  have hmain : ‖toC F ph * (((rat : ℝ) / 2 ^ F : ℝ) : ℂ) - phEx * ((sNum / sDen : ℝ) : ℂ)‖ ≤
      (2 * (L : ℝ) + 4) * (P : ℝ) * ε + 4 / 2 ^ F := by
    have heq : toC F ph * (((rat : ℝ) / 2 ^ F : ℝ) : ℂ) - phEx * ((sNum / sDen : ℝ) : ℂ) =
        toC F ph * ((((rat : ℝ) / 2 ^ F - sNum / sDen : ℝ) : ℂ)) +
        (toC F ph - phEx) * ((sNum / sDen : ℝ) : ℂ) := by push_cast; ring
    rw [heq]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
    have ht1 : ‖toC F ph‖ * |(rat : ℝ) / 2 ^ F - sNum / sDen| ≤
        (3 / 2) * (((2 / 3 : ℝ) * ((L : ℝ) + 1) * (P : ℝ)) * ε + 1 / 2 ^ F) :=
      mul_le_mul (by linarith) hrat_err (abs_nonneg _) (by positivity)
    have ht2 : ‖toC F ph - phEx‖ * |sNum / sDen| ≤ ε * (L : ℝ) :=
      mul_le_mul hph_err hrat_ex_bd (abs_nonneg _) hε0
    have hLε : ε * (L : ℝ) ≤ (L : ℝ) * (P : ℝ) * ε := by
      have := mul_le_mul_of_nonneg_left hP1 (by positivity : 0 ≤ (L : ℝ) * ε)
      linarith
    have hPε : 0 ≤ (P : ℝ) * ε := mul_nonneg hP0.le hε0
    have ht1' : (3 / 2) * (((2 / 3 : ℝ) * ((L : ℝ) + 1) * (P : ℝ)) * ε + 1 / 2 ^ F) =
        ((L : ℝ) + 1) * (P : ℝ) * ε + (3 / 2) / 2 ^ F := by ring
    have h2L : ((L : ℝ) + 1) * (P : ℝ) * ε + (L : ℝ) * (P : ℝ) * ε + 3 * ((P : ℝ) * ε) =
        (2 * (L : ℝ) + 4) * (P : ℝ) * ε := by ring
    have h32 : (3 / 2 : ℝ) / 2 ^ F ≤ 4 / 2 ^ F := div_le_div_of_nonneg_right (by norm_num) hK.le
    linarith [ht1, ht2, ht1', hLε, hPε, h2L, h32]
  have hfinal := norm_add_le
    (toC F ((ph.1 * rat) / 2 ^ F, (ph.2 * rat) / 2 ^ F) - toC F ph * (((rat : ℝ) / 2 ^ F : ℝ) : ℂ))
    (toC F ph * (((rat : ℝ) / 2 ^ F : ℝ) : ℂ) - phEx * ((sNum / sDen : ℝ) : ℂ))
  have hcomb : toC F ((ph.1 * rat) / 2 ^ F, (ph.2 * rat) / 2 ^ F) - phEx * ((sNum / sDen : ℝ) : ℂ) =
      (toC F ((ph.1 * rat) / 2 ^ F, (ph.2 * rat) / 2 ^ F) - toC F ph * (((rat : ℝ) / 2 ^ F : ℝ) : ℂ)) +
      (toC F ph * (((rat : ℝ) / 2 ^ F : ℝ) : ℂ) - phEx * ((sNum / sDen : ℝ) : ℂ)) := by ring
  have hgoal_eq : toC F ((ph.1 * rat) / 2 ^ F, (ph.2 * rat) / 2 ^ F) -
      cis1 ((((L : ℝ) - 1) / 2) * ((r : ℝ) / P)) *
        ((Real.sin (π * (L : ℝ) * ((r : ℝ) / P)) / Real.sin (π * ((r : ℝ) / P)) : ℝ) : ℂ) =
      toC F ((ph.1 * rat) / 2 ^ F, (ph.2 * rat) / 2 ^ F) - phEx * ((sNum / sDen : ℝ) : ℂ) := by
    dsimp only [phEx, sNum, sDen]; rw [show π * ((r : ℝ) / P) = π * (r : ℝ) / P by ring]
  change ‖toC F ((ph.1 * rat) / 2 ^ F, (ph.2 * rat) / 2 ^ F) - _‖ ≤ _
  rw [hgoal_eq, hcomb]
  have h6 : (2 : ℝ) / 2 ^ F + 4 / 2 ^ F = 6 / 2 ^ F := by ring
  exact hfinal.trans (by linarith [hprod_fl, hmain, h6])

/-! ## 3. Exact Complex Exponential Taylor Remainder (`M = 2n`) -/

/-- Exact Taylor remainder for `Complex.exp` on `[0, 1]`, proved by 8-line FTC induction on `M`:
`‖exp (t z) - ∑_{a < M} (t z)^a / a!‖ ≤ exp ‖z‖ · (t ‖z‖)^M / M!` for all `t ∈ [0, 1]`. -/
theorem norm_exp_sub_taylor_le_aux (z : ℂ) (M : ℕ) :
    ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ‖Complex.exp ((t : ℂ) * z) - ∑ a ∈ range M, ((t : ℂ) * z) ^ a / (a.factorial : ℂ)‖ ≤
        Real.exp ‖z‖ * (t * ‖z‖) ^ M / (M.factorial : ℝ) := by
  induction M with
  | zero =>
    intro t ht
    simp only [range_zero, sum_empty, sub_zero, pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one, div_one]
    rw [Complex.norm_exp]
    refine Real.exp_le_exp.mpr ?_
    calc ((t : ℂ) * z).re ≤ ‖(t : ℂ) * z‖ := Complex.re_le_norm _
      _ = |t| * ‖z‖ := by rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      _ = t * ‖z‖ := by rw [abs_of_nonneg ht.1]
      _ ≤ 1 * ‖z‖ := mul_le_mul_of_nonneg_right ht.2 (norm_nonneg z)
      _ = ‖z‖ := one_mul _
  | succ M ih =>
    intro t ht
    let g : ℝ → ℂ := fun s => Complex.exp ((s : ℂ) * z) - ∑ a ∈ range (M + 1), ((s : ℂ) * z) ^ a / (a.factorial : ℂ)
    let g' : ℝ → ℂ := fun s => z * (Complex.exp ((s : ℂ) * z) - ∑ a ∈ range M, ((s : ℂ) * z) ^ a / (a.factorial : ℂ))
    have hg0 : g 0 = 0 := by
      dsimp only [g]
      rw [Complex.ofReal_zero, zero_mul, Complex.exp_zero, sum_range_succ']
      simp [Nat.factorial_zero]
    have hderiv : ∀ s : ℝ, HasDerivAt g (g' s) s := fun s => by
      have h1 : HasDerivAt (fun u : ℝ => Complex.exp ((u : ℂ) * z)) (Complex.exp ((s : ℂ) * z) * z) s := by
        have hlin : HasDerivAt (fun u : ℝ => (u : ℂ) * z) z s := by
          simpa using (Complex.ofRealCLM.hasDerivAt (x := s)).mul_const z
        simpa [mul_comm] using hlin.cexp
      have h2 : HasDerivAt (fun u : ℝ => ∑ a ∈ range (M + 1), ((u : ℂ) * z) ^ a / (a.factorial : ℂ))
          (∑ a ∈ range M, z * (((s : ℂ) * z) ^ a / (a.factorial : ℂ))) s := by
        rw [show (fun u : ℝ => ∑ a ∈ range (M + 1), ((u : ℂ) * z) ^ a / (a.factorial : ℂ)) =
            (fun u : ℝ => (1 : ℂ) + ∑ a ∈ range M, ((u : ℂ) * z) ^ (a + 1) / ((a + 1).factorial : ℂ)) by
          funext u; rw [sum_range_succ']; simp [Nat.factorial_zero, add_comm]]
        have hsum : HasDerivAt (fun u : ℝ => ∑ a ∈ range M, ((u : ℂ) * z) ^ (a + 1) / ((a + 1).factorial : ℂ))
            (∑ a ∈ range M, z * (((s : ℂ) * z) ^ a / (a.factorial : ℂ))) s := by
          refine HasDerivAt.fun_sum fun a _ => ?_
          have hlin : HasDerivAt (fun u : ℝ => (u : ℂ) * z) z s := by
            simpa using (Complex.ofRealCLM.hasDerivAt (x := s)).mul_const z
          have hpow := (hlin.pow (a + 1)).div_const (((a + 1).factorial : ℕ) : ℂ)
          convert hpow using 1
          rw [Nat.factorial_succ, Nat.cast_mul, Nat.add_sub_cancel]
          have ha1 : ((a + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero a)
          field_simp [ha1]
        convert (hasDerivAt_const s (1 : ℂ)).add hsum using 1
        simp
      convert h1.sub h2 using 1
      dsimp only [g']; rw [← mul_sum]; ring
    have hcont_g' : Continuous g' := by
      dsimp only [g']
      refine continuous_const.mul ((Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const)).sub ?_)
      exact continuous_finsetSum _ fun a _ =>
        ((Complex.continuous_ofReal.mul continuous_const).pow a).div_const _
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hderiv s)
      (hcont_g'.intervalIntegrable 0 t)
    rw [hg0, sub_zero] at hftc
    have hnorm_le : ‖g t‖ ≤ ∫ s in (0 : ℝ)..t, ‖g' s‖ := by
      rw [← hftc]
      exact intervalIntegral.norm_integral_le_integral_norm ht.1
    have hbound : ∫ s in (0 : ℝ)..t, ‖g' s‖ ≤
        ∫ s in (0 : ℝ)..t, (Real.exp ‖z‖ * ‖z‖ ^ (M + 1) / (M.factorial : ℝ)) * s ^ M := by
      refine intervalIntegral.integral_mono_on ht.1 (hcont_g'.norm.intervalIntegrable 0 t)
        ((continuous_const.mul (continuous_pow M)).intervalIntegrable 0 t) fun s hs => ?_
      dsimp only [g']; rw [norm_mul]
      have hih := ih s ⟨hs.1, hs.2.trans ht.2⟩
      calc ‖z‖ * ‖Complex.exp ((s : ℂ) * z) - ∑ a ∈ range M, ((s : ℂ) * z) ^ a / (a.factorial : ℂ)‖
          ≤ ‖z‖ * (Real.exp ‖z‖ * (s * ‖z‖) ^ M / (M.factorial : ℝ)) :=
            mul_le_mul_of_nonneg_left hih (norm_nonneg z)
        _ = (Real.exp ‖z‖ * ‖z‖ ^ (M + 1) / (M.factorial : ℝ)) * s ^ M := by
            rw [mul_pow, pow_succ]; ring
    have hint : ∫ s in (0 : ℝ)..t, (Real.exp ‖z‖ * ‖z‖ ^ (M + 1) / (M.factorial : ℝ)) * s ^ M =
        Real.exp ‖z‖ * (t * ‖z‖) ^ (M + 1) / ((M + 1).factorial : ℝ) := by
      have hpow_int : ∫ s in (0 : ℝ)..t, s ^ M = t ^ (M + 1) / ((M + 1 : ℕ) : ℝ) := by
        have hd : ∀ s : ℝ, HasDerivAt (fun u : ℝ => u ^ (M + 1) / ((M + 1 : ℕ) : ℝ)) (s ^ M) s := fun s => by
          have hm1 : ((M + 1 : ℕ) : ℝ) ≠ 0 := by positivity
          convert (hasDerivAt_pow (M + 1) s).div_const ((M + 1 : ℕ) : ℝ) using 1
          rw [Nat.add_sub_cancel]; field_simp [hm1]
        have hftc2 := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hd s)
          ((continuous_pow M).intervalIntegrable 0 t)
        simpa [zero_pow (Nat.succ_ne_zero M)] using hftc2
      rw [intervalIntegral.integral_const_mul, hpow_int, Nat.factorial_succ, Nat.cast_mul, mul_pow]
      ring
    exact hnorm_le.trans (hbound.trans (le_of_eq hint))

theorem norm_exp_sub_taylor_le (z : ℂ) (M : ℕ) :
    ‖Complex.exp z - ∑ a ∈ range M, z ^ a / (a.factorial : ℂ)‖ ≤
      Real.exp ‖z‖ * ‖z‖ ^ M / (M.factorial : ℝ) := by
  simpa using norm_exp_sub_taylor_le_aux z M 1 ⟨by norm_num, le_rfl⟩

/-- Rapid factorial decay: for all `M : ℕ` and `0 ≤ c ≤ 4`, `c^M / M! ≤ (1 / 2)^M * 2^24`. -/
theorem pow_div_factorial_le {c : ℝ} (hc0 : 0 ≤ c) (hc4 : c ≤ 4) :
    ∀ M : ℕ, c ^ M / (M.factorial : ℝ) ≤ (1 / 2 : ℝ) ^ M * 2 ^ 24 := by
  intro M
  induction M with
  | zero => simp; norm_num
  | succ m ih =>
    by_cases hm : m < 8
    · have h1 : c ^ (m + 1) / ((m + 1).factorial : ℝ) ≤ 4 ^ (m + 1) := by
        refine (div_le_self (pow_nonneg hc0 _) (by exact_mod_cast Nat.factorial_pos (m + 1))).trans ?_
        exact pow_le_pow_left₀ hc0 hc4 (m + 1)
      have h2 : (4 : ℝ) ^ (m + 1) ≤ (1 / 2 : ℝ) ^ (m + 1) * 2 ^ 24 := by
        have h8 : (8 : ℝ) ^ (m + 1) ≤ (2 : ℝ) ^ 24 := by
          calc (8 : ℝ) ^ (m + 1) = ((2 : ℝ) ^ 3) ^ (m + 1) := by norm_num
            _ = (2 : ℝ) ^ (3 * (m + 1)) := by rw [← pow_mul]
            _ ≤ (2 : ℝ) ^ 24 := pow_le_pow_right₀ (by norm_num) (by omega)
        have heq : (4 : ℝ) ^ (m + 1) = (1 / 2 : ℝ) ^ (m + 1) * (8 : ℝ) ^ (m + 1) := by
          rw [← mul_pow]; norm_num
        rw [heq]
        exact mul_le_mul_of_nonneg_left h8 (by positivity)
      exact h1.trans h2
    · rw [pow_succ, Nat.factorial_succ, Nat.cast_mul, mul_comm ((m + 1 : ℕ) : ℝ), mul_div_mul_comm]
      have hstep : c / ((m + 1 : ℕ) : ℝ) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        have : (8 : ℝ) ≤ m := by exact_mod_cast (show 8 ≤ m by omega)
        push_cast; linarith
      calc c ^ m / (m.factorial : ℝ) * (c / ((m + 1 : ℕ) : ℝ))
          ≤ ((1 / 2 : ℝ) ^ m * 2 ^ 24) * (1 / 2) :=
            mul_le_mul ih hstep (by positivity) (by positivity)
        _ = (1 / 2 : ℝ) ^ (m + 1) * 2 ^ 24 := by rw [pow_succ]; ring

/-! ## 4. Radix-2 Cooley-Tukey Fixed-Point FFT (`fftF`) & Tight `L^1`-Additive Error -/

/-- Exact DFT of length `2^k`: `dft k X h = ∑_{p < 2^k} X p * e(p * h / 2^k)`. -/
noncomputable def dft (k : ℕ) (X : Fin (2 ^ k) → ℂ) (h : Fin (2 ^ k)) : ℂ :=
  ∑ p : Fin (2 ^ k), X p * cis1 (((p.val * h.val : ℕ) : ℝ) / 2 ^ k)

/-- Recursive radix-2 Cooley-Tukey fixed-point FFT (identical values to iterative in-place FFT). -/
def fftF (F : ℕ) : (k : ℕ) → (Fin (2 ^ k) → ℤ × ℤ) → (Fin (2 ^ k) → ℤ × ℤ)
  | 0, x => x
  | k + 1, x =>
    let xe : Fin (2 ^ k) → ℤ × ℤ := fun p => x ⟨2 * p.val, by rw [pow_succ']; omega⟩
    let xo : Fin (2 ^ k) → ℤ × ℤ := fun p => x ⟨2 * p.val + 1, by rw [pow_succ']; omega⟩
    let E := fftF F k xe
    let O := fftF F k xo
    fun h =>
      let j : Fin (2 ^ k) := ⟨h.val % 2 ^ k, Nat.mod_lt _ (by positivity)⟩
      let tw := expA F (k + 1) j.val
      let t := cmulF F (O j) tw
      if h.val < 2 ^ k then ((E j).1 + t.1, (E j).2 + t.2)
      else ((E j).1 - t.1, (E j).2 - t.2)

/-- Exact Cooley-Tukey splitting identity for `dft (k + 1)`. -/
theorem dft_succ (k : ℕ) (X : Fin (2 ^ (k + 1)) → ℂ) (h : Fin (2 ^ (k + 1))) :
    let Xe : Fin (2 ^ k) → ℂ := fun p => X ⟨2 * p.val, by rw [pow_succ']; omega⟩
    let Xo : Fin (2 ^ k) → ℂ := fun p => X ⟨2 * p.val + 1, by rw [pow_succ']; omega⟩
    let j : Fin (2 ^ k) := ⟨h.val % 2 ^ k, Nat.mod_lt _ (by positivity)⟩
    dft (k + 1) X h =
      if h.val < 2 ^ k then
        dft k Xe j + dft k Xo j * cis1 ((j.val : ℝ) / 2 ^ (k + 1))
      else
        dft k Xe j - dft k Xo j * cis1 ((j.val : ℝ) / 2 ^ (k + 1)) := by
  intro Xe Xo j
  unfold dft
  -- Split `∑ p : Fin (2^(k+1))` into even `2*q` and odd `2*q + 1`
  have hsplit : ∀ f : Fin (2 ^ (k + 1)) → ℂ,
      ∑ p : Fin (2 ^ (k + 1)), f p =
        (∑ q : Fin (2 ^ k), f ⟨2 * q.val, by rw [pow_succ']; omega⟩) +
        (∑ q : Fin (2 ^ k), f ⟨2 * q.val + 1, by rw [pow_succ']; omega⟩) := by
    intro f
    have hev : (univ : Finset (Fin (2 ^ (k + 1)))).filter (fun p => p.val % 2 = 0) =
        univ.image (fun q : Fin (2 ^ k) => (⟨2 * q.val, by rw [pow_succ']; omega⟩ : Fin (2 ^ (k + 1)))) := by
      ext p; simp only [mem_filter, mem_univ, true_and, mem_image]
      constructor
      · intro hp
        have hp2 : p.val < 2 * 2 ^ k := by simpa [pow_succ'] using p.isLt
        exact ⟨⟨p.val / 2, by omega⟩, Fin.ext (by simp; omega)⟩
      · rintro ⟨q, rfl⟩; simp
    have hodd : (univ : Finset (Fin (2 ^ (k + 1)))).filter (fun p => ¬ p.val % 2 = 0) =
        univ.image (fun q : Fin (2 ^ k) => (⟨2 * q.val + 1, by rw [pow_succ']; omega⟩ : Fin (2 ^ (k + 1)))) := by
      ext p; simp only [mem_filter, mem_univ, true_and, mem_image]
      constructor
      · intro hp
        have hp2 : p.val < 2 * 2 ^ k := by simpa [pow_succ'] using p.isLt
        exact ⟨⟨p.val / 2, by omega⟩, Fin.ext (by simp; omega)⟩
      · rintro ⟨q, rfl⟩; simp
    rw [← sum_filter_add_sum_filter_not univ (fun p : Fin (2 ^ (k + 1)) => p.val % 2 = 0), hev, hodd,
      sum_image (fun a _ b _ hab => Fin.ext (by have := congrArg Fin.val hab; dsimp at this; omega)),
      sum_image (fun a _ b _ hab => Fin.ext (by have := congrArg Fin.val hab; dsimp at this; omega))]
  rw [hsplit]
  have hpow : (2 : ℝ) ^ (k + 1) = 2 * (2 : ℝ) ^ k := pow_succ' 2 k
  have h2k : (2 : ℝ) ^ k ≠ 0 := by positivity
  by_cases hlt : h.val < 2 ^ k
  · simp only [hlt, ↓reduceIte]
    have hj_val : j.val = h.val := Nat.mod_eq_of_lt hlt
    congr 1
    · refine sum_congr rfl fun q _ => ?_
      dsimp only [Xe]; congr 2; rw [hj_val, Nat.cast_mul, Nat.cast_mul, hpow]; push_cast; field_simp [h2k]
    · rw [sum_mul]; refine sum_congr rfl fun q _ => ?_
      dsimp only [Xo]; rw [mul_assoc, ← cis1_add]; congr 2
      rw [hj_val, Nat.cast_mul, Nat.cast_add, Nat.cast_mul, hpow]; push_cast; field_simp [h2k]
  · simp only [hlt, ↓reduceIte]
    have hge : 2 ^ k ≤ h.val := Nat.le_of_not_lt hlt
    have hj_val : h.val = j.val + 2 ^ k := by
      have hlt2 : h.val < 2 * 2 ^ k := by simpa [pow_succ'] using h.isLt
      have hsub : h.val - 2 ^ k < 2 ^ k := by omega
      have hmod : j.val = h.val - 2 ^ k := by
        dsimp only [j]; rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt hsub]
      omega
    have hE_eq : ∑ q : Fin (2 ^ k), X ⟨2 * q.val, by rw [pow_succ']; omega⟩ * cis1 (((2 * q.val * h.val : ℕ) : ℝ) / 2 ^ (k + 1)) =
        ∑ q : Fin (2 ^ k), Xe q * cis1 (((q.val * j.val : ℕ) : ℝ) / 2 ^ k) := by
      refine sum_congr rfl fun q _ => ?_
      dsimp only [Xe]; congr 1
      have heq : ((2 * q.val * h.val : ℕ) : ℝ) / 2 ^ (k + 1) =
          ((q.val * j.val : ℕ) : ℝ) / 2 ^ k + ((q.val : ℤ) : ℝ) := by
        rw [hj_val, hpow]; push_cast; field_simp [h2k]
      rw [heq, cis1_add_int]
    have hO_eq : ∑ q : Fin (2 ^ k), X ⟨2 * q.val + 1, by rw [pow_succ']; omega⟩ * cis1 ((((2 * q.val + 1) * h.val : ℕ) : ℝ) / 2 ^ (k + 1)) =
        -(∑ q : Fin (2 ^ k), Xo q * cis1 (((q.val * j.val : ℕ) : ℝ) / 2 ^ k)) * cis1 ((j.val : ℝ) / 2 ^ (k + 1)) := by
      rw [neg_mul, sum_mul, ← sum_neg_distrib]
      refine sum_congr rfl fun q _ => ?_
      dsimp only [Xo]
      have heq : (((2 * q.val + 1) * h.val : ℕ) : ℝ) / 2 ^ (k + 1) =
          ((q.val * j.val : ℕ) : ℝ) / 2 ^ k + (j.val : ℝ) / 2 ^ (k + 1) + 1 / 2 + ((q.val : ℤ) : ℝ) := by
        rw [hj_val, hpow]; push_cast; field_simp [h2k]; ring
      rw [heq, cis1_add_int, cis1_add, cis1_add, cis1_half]; ring
    rw [hE_eq, hO_eq]; ring

/-- Tight `L^1`-additive FFT error bound (NO `2^k` blowup on `∑ ‖X p‖` or `∑ ‖err p‖`!). -/
theorem fftF_err_aux (F K : ℕ) (hF : 8 ≤ F) (hK : 30 * K ≤ 2 ^ F) :
    ∀ k ≤ K, ∀ (x : Fin (2 ^ k) → ℤ × ℤ) (X : Fin (2 ^ k) → ℂ) (h : Fin (2 ^ k)),
      let δ : ℝ := 30 * (K : ℝ) / 2 ^ F
      ‖toC F (fftF F k x h) - dft k X h‖ ≤
        (1 + δ) ^ k * (∑ p : Fin (2 ^ k), ‖toC F (x p) - X p‖) +
        ((1 + δ) ^ k - 1) * (∑ p : Fin (2 ^ k), ‖X p‖) +
        ((2 : ℝ) ^ k - 1) * (1 + δ) ^ k * (2 / 2 ^ F) := by
  intro k hk
  induction k with
  | zero =>
    intro x X h δ
    have h0 : h = ⟨0, by norm_num⟩ := Fin.ext (by omega)
    subst h0
    have hdft0 : dft 0 X ⟨0, by norm_num⟩ = X ⟨0, by norm_num⟩ := by
      unfold dft
      have hc0 : cis1 (0 : ℝ) = 1 := by simpa using cis1_int 0
      simp [hc0]
    have hsum0 : ∑ p : Fin (2 ^ 0), ‖toC F (x p) - X p‖ = ‖toC F (x ⟨0, by norm_num⟩) - X ⟨0, by norm_num⟩‖ := by
      simp
    rw [fftF, hdft0, hsum0]; simp only [pow_zero, one_mul, sub_self, zero_mul, add_zero]
    exact le_rfl
  | succ k ih =>
    intro x X h δ
    have hδ0 : 0 ≤ δ := by positivity
    have h1δ : 1 ≤ 1 + δ := by linarith
    have hkK : k ≤ K := by omega
    set xe : Fin (2 ^ k) → ℤ × ℤ := fun p => x ⟨2 * p.val, by rw [pow_succ']; omega⟩
    set xo : Fin (2 ^ k) → ℤ × ℤ := fun p => x ⟨2 * p.val + 1, by rw [pow_succ']; omega⟩
    set Xe : Fin (2 ^ k) → ℂ := fun p => X ⟨2 * p.val, by rw [pow_succ']; omega⟩
    set Xo : Fin (2 ^ k) → ℂ := fun p => X ⟨2 * p.val + 1, by rw [pow_succ']; omega⟩
    set j : Fin (2 ^ k) := ⟨h.val % 2 ^ k, Nat.mod_lt _ (by positivity)⟩
    set tw := expA F (k + 1) j.val
    set twEx : ℂ := cis1 ((j.val : ℝ) / 2 ^ (k + 1))
    -- Split `∑ ‖toC F (x p) - X p‖` and `∑ ‖X p‖` into even + odd halves
    have hsplitR : ∀ f : Fin (2 ^ (k + 1)) → ℝ,
        ∑ p : Fin (2 ^ (k + 1)), f p =
          (∑ q : Fin (2 ^ k), f ⟨2 * q.val, by rw [pow_succ']; omega⟩) +
          (∑ q : Fin (2 ^ k), f ⟨2 * q.val + 1, by rw [pow_succ']; omega⟩) := by
      intro f
      have hev : (univ : Finset (Fin (2 ^ (k + 1)))).filter (fun p => p.val % 2 = 0) =
          univ.image (fun q : Fin (2 ^ k) => (⟨2 * q.val, by rw [pow_succ']; omega⟩ : Fin (2 ^ (k + 1)))) := by
        ext p; simp only [mem_filter, mem_univ, true_and, mem_image]
        constructor
        · intro hp
          have hp2 : p.val < 2 * 2 ^ k := by simpa [pow_succ'] using p.isLt
          exact ⟨⟨p.val / 2, by omega⟩, Fin.ext (by simp; omega)⟩
        · rintro ⟨q, rfl⟩; simp
      have hodd : (univ : Finset (Fin (2 ^ (k + 1)))).filter (fun p => ¬ p.val % 2 = 0) =
          univ.image (fun q : Fin (2 ^ k) => (⟨2 * q.val + 1, by rw [pow_succ']; omega⟩ : Fin (2 ^ (k + 1)))) := by
        ext p; simp only [mem_filter, mem_univ, true_and, mem_image]
        constructor
        · intro hp
          have hp2 : p.val < 2 * 2 ^ k := by simpa [pow_succ'] using p.isLt
          exact ⟨⟨p.val / 2, by omega⟩, Fin.ext (by simp; omega)⟩
        · rintro ⟨q, rfl⟩; simp
      rw [← sum_filter_add_sum_filter_not univ (fun p : Fin (2 ^ (k + 1)) => p.val % 2 = 0), hev, hodd,
        sum_image (fun a _ b _ hab => Fin.ext (by have := congrArg Fin.val hab; dsimp at this; omega)),
        sum_image (fun a _ b _ hab => Fin.ext (by have := congrArg Fin.val hab; dsimp at this; omega))]
    set Ee : ℝ := ∑ q : Fin (2 ^ k), ‖toC F (xe q) - Xe q‖
    set Eo : ℝ := ∑ q : Fin (2 ^ k), ‖toC F (xo q) - Xo q‖
    set Se : ℝ := ∑ q : Fin (2 ^ k), ‖Xe q‖
    set So : ℝ := ∑ q : Fin (2 ^ k), ‖Xo q‖
    have hE_sum : ∑ p : Fin (2 ^ (k + 1)), ‖toC F (x p) - X p‖ = Ee + Eo := hsplitR _
    have hS_sum : ∑ p : Fin (2 ^ (k + 1)), ‖X p‖ = Se + So := hsplitR _
    have heE := ih hkK xe Xe j
    have heO := ih hkK xo Xo j
    -- Twiddle error `≤ δ`
    have htw_err : ‖toC F tw - twEx‖ ≤ δ := by
      have h1 := expA_err F hF (k + 1) j.val (by omega)
      refine h1.trans (div_le_div_of_nonneg_right ?_ (by positivity))
      have : ((k + 1 : ℕ) : ℝ) ≤ (K : ℝ) := by exact_mod_cast hk
      linarith
    have htw_norm : ‖toC F tw‖ ≤ 1 + δ := by
      calc ‖toC F tw‖ = ‖(toC F tw - twEx) + twEx‖ := by ring_nf
        _ ≤ ‖toC F tw - twEx‖ + ‖twEx‖ := norm_add_le _ _
        _ ≤ δ + 1 := add_le_add htw_err (le_of_eq (norm_cis1 _))
        _ = 1 + δ := by ring
    have hOex_bd : ‖dft k Xo j‖ ≤ So := by
      unfold dft
      calc ‖∑ q : Fin (2 ^ k), Xo q * cis1 _‖
          ≤ ∑ q : Fin (2 ^ k), ‖Xo q * cis1 _‖ := norm_sum_le _ _
        _ = ∑ q : Fin (2 ^ k), ‖Xo q‖ := sum_congr rfl fun q _ => by rw [norm_mul, norm_cis1, mul_one]
    -- Product error `‖toC F (cmulF F (O j) tw) - dft k Xo j * twEx‖`
    have hprod_err : ‖toC F (cmulF F (fftF F k xo j) tw) - dft k Xo j * twEx‖ ≤
        2 / 2 ^ F + ‖toC F (fftF F k xo j) - dft k Xo j‖ * (1 + δ) + So * δ := by
      have hcm := cmulF_err F (fftF F k xo j) tw
      have heq : toC F (cmulF F (fftF F k xo j) tw) - dft k Xo j * twEx =
          (toC F (cmulF F (fftF F k xo j) tw) - toC F (fftF F k xo j) * toC F tw) +
          (toC F (fftF F k xo j) - dft k Xo j) * toC F tw +
          dft k Xo j * (toC F tw - twEx) := by ring
      rw [heq]
      have h1 := norm_add_le
        ((toC F (cmulF F (fftF F k xo j) tw) - toC F (fftF F k xo j) * toC F tw) +
          (toC F (fftF F k xo j) - dft k Xo j) * toC F tw)
        (dft k Xo j * (toC F tw - twEx))
      have h2 := norm_add_le
        (toC F (cmulF F (fftF F k xo j) tw) - toC F (fftF F k xo j) * toC F tw)
        ((toC F (fftF F k xo j) - dft k Xo j) * toC F tw)
      rw [norm_mul] at h1 h2
      have hm1 := mul_le_mul_of_nonneg_left htw_norm (norm_nonneg (toC F (fftF F k xo j) - dft k Xo j))
      have hm2 := mul_le_mul hOex_bd htw_err (norm_nonneg _) (by positivity)
      linarith
    -- Combine even & odd halves (identical for `+` and `-` branches!)
    have hcomb_bd : ‖toC F (fftF F k xe j) - dft k Xe j‖ +
        ‖toC F (cmulF F (fftF F k xo j) tw) - dft k Xo j * twEx‖ ≤
        (1 + δ) ^ (k + 1) * (Ee + Eo) + ((1 + δ) ^ (k + 1) - 1) * (Se + So) +
        ((2 : ℝ) ^ (k + 1) - 1) * (1 + δ) ^ (k + 1) * (2 / 2 ^ F) := by
      have hmO := mul_le_mul_of_nonneg_right heO (by positivity : 0 ≤ 1 + δ)
      have hpow_ge : (1 + δ) ^ k ≤ (1 + δ) ^ (k + 1) := by
        rw [pow_succ]; nlinarith [pow_nonneg (by positivity : (0 : ℝ) ≤ 1 + δ) k]
      have hEe_le : (1 + δ) ^ k * Ee ≤ (1 + δ) ^ (k + 1) * Ee :=
        mul_le_mul_of_nonneg_right hpow_ge (sum_nonneg fun _ _ => norm_nonneg _)
      have hSe_le : ((1 + δ) ^ k - 1) * Se ≤ ((1 + δ) ^ (k + 1) - 1) * Se :=
        mul_le_mul_of_nonneg_right (by linarith) (sum_nonneg fun _ _ => norm_nonneg _)
      have hconst_le : ((2 : ℝ) ^ k - 1) * (1 + δ) ^ k * (2 / 2 ^ F) +
          ((2 : ℝ) ^ k - 1) * (1 + δ) ^ k * (2 / 2 ^ F) * (1 + δ) + 2 / 2 ^ F ≤
          ((2 : ℝ) ^ (k + 1) - 1) * (1 + δ) ^ (k + 1) * (2 / 2 ^ F) := by
        have h1pow : (1 : ℝ) ≤ (1 + δ) ^ (k + 1) := one_le_pow₀ h1δ
        have h2k_ge : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
        have h1 : ((2 : ℝ) ^ k - 1) * (1 + δ) ^ k ≤ ((2 : ℝ) ^ k - 1) * (1 + δ) ^ (k + 1) :=
          mul_le_mul_of_nonneg_left hpow_ge (by linarith)
        have h2 : ((2 : ℝ) ^ k - 1) * (1 + δ) ^ k + ((2 : ℝ) ^ k - 1) * (1 + δ) ^ (k + 1) + 1 ≤
            ((2 : ℝ) ^ (k + 1) - 1) * (1 + δ) ^ (k + 1) := by
          rw [pow_succ (2 : ℝ) k]; linarith
        have h3 := mul_le_mul_of_nonneg_right h2 (by positivity : (0 : ℝ) ≤ 2 / 2 ^ F)
        linarith [show ((2 : ℝ) ^ k - 1) * (1 + δ) ^ k * (2 / 2 ^ F) * (1 + δ) =
          ((2 : ℝ) ^ k - 1) * (1 + δ) ^ (k + 1) * (2 / 2 ^ F) by rw [pow_succ]; ring]
      have hId1 : (1 + δ) ^ k * Eo * (1 + δ) = (1 + δ) ^ (k + 1) * Eo := by rw [pow_succ]; ring
      have hId2 : ((1 + δ) ^ k - 1) * So * (1 + δ) + So * δ = ((1 + δ) ^ (k + 1) - 1) * So := by
        rw [pow_succ]; ring
      linarith
    rw [hE_sum, hS_sum, dft_succ]
    simp only [fftF]
    split_ifs with hlt
    · have hadd : toC F ((fftF F k xe j).1 + (cmulF F (fftF F k xo j) tw).1,
          (fftF F k xe j).2 + (cmulF F (fftF F k xo j) tw).2) =
          toC F (fftF F k xe j) + toC F (cmulF F (fftF F k xo j) tw) := by
        apply Complex.ext <;> simp [toC, add_div]
      rw [hadd, show toC F (fftF F k xe j) + toC F (cmulF F (fftF F k xo j) tw) -
          (dft k Xe j + dft k Xo j * twEx) =
          (toC F (fftF F k xe j) - dft k Xe j) +
          (toC F (cmulF F (fftF F k xo j) tw) - dft k Xo j * twEx) by ring]
      exact (norm_add_le _ _).trans hcomb_bd
    · have hsub : toC F ((fftF F k xe j).1 - (cmulF F (fftF F k xo j) tw).1,
          (fftF F k xe j).2 - (cmulF F (fftF F k xo j) tw).2) =
          toC F (fftF F k xe j) - toC F (cmulF F (fftF F k xo j) tw) := by
        apply Complex.ext <;> simp [toC, sub_div]
      rw [hsub, show toC F (fftF F k xe j) - toC F (cmulF F (fftF F k xo j) tw) -
          (dft k Xe j - dft k Xo j * twEx) =
          (toC F (fftF F k xe j) - dft k Xe j) -
          (toC F (cmulF F (fftF F k xo j) tw) - dft k Xo j * twEx) by ring]
      exact (norm_sub_le _ _).trans hcomb_bd

/-- Clean simplified `fftF` error bound when `60 * k^2 ≤ 2^F`:
`‖toC F (fftF F k x h) - dft k X h‖ ≤ 2 ∑ ‖err_p‖ + 60 k^2 / 2^F * ∑ ‖X_p‖ + 4 * 2^k / 2^F`. -/
theorem fftF_err (F k : ℕ) (hF : 8 ≤ F) (hk : 60 * k * k ≤ 2 ^ F)
    (x : Fin (2 ^ k) → ℤ × ℤ) (X : Fin (2 ^ k) → ℂ) (h : Fin (2 ^ k)) :
    ‖toC F (fftF F k x h) - dft k X h‖ ≤
      2 * (∑ p : Fin (2 ^ k), ‖toC F (x p) - X p‖) +
      (60 * (k : ℝ) ^ 2 / 2 ^ F) * (∑ p : Fin (2 ^ k), ‖X p‖) +
      4 * (2 : ℝ) ^ k / 2 ^ F := by
  have hk30 : 30 * k ≤ 2 ^ F := by
    by_cases hk0 : k = 0
    · subst hk0; simp
    · have hk1 : 1 ≤ k := by omega
      have hle : 30 * k ≤ 60 * k * k := by nlinarith
      omega
  have haux := fftF_err_aux F k hF hk30 k le_rfl x X h
  set δ : ℝ := 30 * (k : ℝ) / 2 ^ F
  have hkδ : (k : ℝ) * δ ≤ 1 / 2 := by
    dsimp only [δ]
    rw [show (k : ℝ) * (30 * (k : ℝ) / 2 ^ F) = 30 * (k : ℝ) * (k : ℝ) / 2 ^ F by ring,
      div_le_div_iff₀ (by positivity) (by norm_num)]
    have : 60 * (k : ℝ) * (k : ℝ) ≤ (2 : ℝ) ^ F := by exact_mod_cast hk
    linarith
  have h1d_exp : 1 + δ ≤ Real.exp δ := by rw [add_comm]; exact Real.add_one_le_exp δ
  have hpow2 : (1 + δ) ^ k ≤ 2 := by
    have h1 : (1 + δ) ^ k ≤ Real.exp ((k : ℝ) * δ) := by
      calc (1 + δ) ^ k ≤ (Real.exp δ) ^ k := pow_le_pow_left₀ (by positivity) h1d_exp k
        _ = Real.exp ((k : ℝ) * δ) := by rw [← Real.exp_nat_mul]
    have h2 : Real.exp (1 / 2 : ℝ) ≤ 2 := by
      have hneg : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) := by
        linarith [Real.add_one_le_exp (-(1 / 2 : ℝ))]
      have hmul := mul_le_mul_of_nonneg_left hneg (Real.exp_pos (1 / 2 : ℝ)).le
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at hmul
      linarith
    exact h1.trans ((Real.exp_le_exp.mpr hkδ).trans h2)
  have hsub_le : (1 + δ) ^ k - 1 ≤ 2 * (k : ℝ) * δ := by
    have h1 : (1 + δ) ^ k ≤ Real.exp ((k : ℝ) * δ) := by
      calc (1 + δ) ^ k ≤ (Real.exp δ) ^ k := pow_le_pow_left₀ (by positivity) h1d_exp k
        _ = Real.exp ((k : ℝ) * δ) := by rw [← Real.exp_nat_mul]
    -- Elementary `exp x - 1 ≤ 2 x` for `0 ≤ x ≤ 1/2` (from `exp (-x) ≥ 1 - x`!)
    have hexp_lin : ∀ u : ℝ, 0 ≤ u → u ≤ 1 / 2 → Real.exp u - 1 ≤ 2 * u := fun u hu0 hu1 => by
      have hneg := Real.add_one_le_exp (-u)
      have hmul := mul_le_mul_of_nonneg_left hneg (Real.exp_pos u).le
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at hmul
      nlinarith [Real.exp_pos u]
    linarith [hexp_lin ((k : ℝ) * δ) (by positivity) hkδ]
  have h2kδ : 2 * (k : ℝ) * δ = 60 * (k : ℝ) ^ 2 / 2 ^ F := by dsimp only [δ]; ring
  have hterm1 : (1 + δ) ^ k * (∑ p : Fin (2 ^ k), ‖toC F (x p) - X p‖) ≤
      2 * (∑ p : Fin (2 ^ k), ‖toC F (x p) - X p‖) :=
    mul_le_mul_of_nonneg_right hpow2 (sum_nonneg fun _ _ => norm_nonneg _)
  have hterm2 : ((1 + δ) ^ k - 1) * (∑ p : Fin (2 ^ k), ‖X p‖) ≤
      (60 * (k : ℝ) ^ 2 / 2 ^ F) * (∑ p : Fin (2 ^ k), ‖X p‖) := by
    rw [← h2kδ]; exact mul_le_mul_of_nonneg_right hsub_le (sum_nonneg fun _ _ => norm_nonneg _)
  have hterm3 : ((2 : ℝ) ^ k - 1) * (1 + δ) ^ k * (2 / 2 ^ F) ≤ 4 * (2 : ℝ) ^ k / 2 ^ F := by
    have h1 : ((2 : ℝ) ^ k - 1) * (1 + δ) ^ k ≤ (2 : ℝ) ^ k * 2 :=
      mul_le_mul (by linarith) hpow2 (by positivity) (by positivity)
    have h2 := mul_le_mul_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ 2 / 2 ^ F)
    linarith [show (2 : ℝ) ^ k * 2 * (2 / 2 ^ F) = 4 * (2 : ℝ) ^ k / 2 ^ F by ring]
  linarith

/-! ## 5. Fixed-Point `J_norm(k) = 2^{-n} J(k)` and Log-Free Class Index `classIdx` -/

/-- Fixed-point `J_norm(k) = 2^{-n} e(-k t / P) ∏_i (1 + e(φ_i / Q + k w_i / P)) / 2`
using exact `Q ∣ 2^L` shift for `φ_i` and `expA F L`! -/
def jcQ {n : ℕ} (F L P Q t k : ℕ) (φ w : Fin n → ℕ) : ℤ × ℤ :=
  let init := eeF F L P ((P - (k * t) % P) % P)
  (List.finRange n).foldl (fun acc i =>
    let ang := (φ i % Q) * (2 ^ L / Q) + ((k * w i) % P) * 2 ^ L / P
    cmulF F acc (hlfF F (expA F L (ang % 2 ^ L)))) init

theorem jcQ_err {n : ℕ} (F L P t k : ℕ) [NeZero P]
    (hF : 8 ≤ F) (hL : 30 * L ≤ 2 ^ F) (hQL : Qmod n ∣ 2 ^ L)
    (φ : Fin n → ZMod (Qmod n)) (w : Fin n → ℕ)
    (hD : ((n : ℝ) + 1) * (30 * (L : ℝ) / 2 ^ F + 7 / 2 ^ L + 4 / 2 ^ F) ≤ 1) :
    ‖toC F (jcQ F L P (Qmod n) t k (fun i => (φ i).val) w) -
        ((2 : ℝ) ^ n : ℂ)⁻¹ * Jval n P (fun i => (w i : ℤ)) (t : ℤ) k φ‖ ≤
      ((n : ℝ) + 1) * (30 * (L : ℝ) / 2 ^ F + 7 / 2 ^ L + 4 / 2 ^ F) := by
  have hP : 0 < P := Nat.pos_of_ne_zero (NeZero.ne P)
  have hP0 : (0 : ℝ) < P := by exact_mod_cast hP
  have hQ0 : 0 < Qmod n := by unfold Qmod; positivity
  have hQr : (0 : ℝ) < Qmod n := by exact_mod_cast hQ0
  set D : ℝ := 30 * (L : ℝ) / 2 ^ F + 7 / 2 ^ L + 4 / 2 ^ F
  have hD0 : 0 ≤ D := by positivity
  -- Generic foldl error lemma on `List (Fin n)`
  have hfold : ∀ (l : List (Fin n)) (p : ℤ × ℤ) (U : ℂ) (e : ℝ),
      ‖U‖ ≤ 1 → ‖toC F p - U‖ ≤ e → e + (l.length : ℝ) * D ≤ 1 →
      ‖toC F (l.foldl (fun acc i =>
          cmulF F acc (hlfF F (expA F L ((((φ i).val % Qmod n) * (2 ^ L / Qmod n) +
            ((k * w i) % P) * 2 ^ L / P) % 2 ^ L)))) p) -
        U * (l.map fun i => (1 + cis1 (((φ i).val : ℝ) / Qmod n +
          (((k * w i) % P : ℕ) : ℝ) / P)) / 2).prod‖ ≤ e + (l.length : ℝ) * D := by
    intro l
    induction l with
    | nil => intro p U e _ he _; simpa using he
    | cons i l ih =>
      intro p U e hU he hle
      simp only [List.foldl_cons, List.map_cons, List.prod_cons, List.length_cons] at hle ⊢
      push_cast at hle
      have he1 : e ≤ 1 := by nlinarith [mul_nonneg (Nat.cast_nonneg l.length) hD0]
      set x := (k * w i) % P
      set ang := ((φ i).val % Qmod n) * (2 ^ L / Qmod n) + x * 2 ^ L / P
      set θEx : ℝ := ((φ i).val : ℝ) / Qmod n + (x : ℝ) / P
      have hG_bd : ‖(1 + cis1 θEx) / 2‖ ≤ 1 := by
        rw [norm_div, Complex.norm_two]
        have := norm_add_le (1 : ℂ) (cis1 θEx)
        rw [norm_one, norm_cis1] at this; linarith
      have hexp_err : ‖toC F (expA F L (ang % 2 ^ L)) - cis1 θEx‖ ≤ 30 * (L : ℝ) / 2 ^ F + 7 / 2 ^ L := by
        have h1 := expA_err F hF L (ang % 2 ^ L) hL
        have hcis_m : cis1 (((ang % 2 ^ L : ℕ) : ℝ) / 2 ^ L) = cis1 ((ang : ℝ) / 2 ^ L) := by
          have hdiv := (Nat.div_add_mod ang (2 ^ L)).symm
          have hcast : (ang : ℝ) = (2 : ℝ) ^ L * ((ang / 2 ^ L : ℕ) : ℝ) + ((ang % 2 ^ L : ℕ) : ℝ) := by
            exact_mod_cast hdiv
          have heq : (ang : ℝ) / 2 ^ L = ((ang % 2 ^ L : ℕ) : ℝ) / 2 ^ L + (((ang / 2 ^ L : ℕ) : ℤ) : ℝ) := by
            rw [hcast, Int.cast_natCast]; field_simp [(show (2 : ℝ) ^ L ≠ 0 by positivity)]; ring
          rw [heq, cis1_add_int]
        rw [hcis_m] at h1
        have hQ_exact : ((((φ i).val % Qmod n) * (2 ^ L / Qmod n) : ℕ) : ℝ) / 2 ^ L =
            ((φ i).val : ℝ) / Qmod n := by
          rw [Nat.mod_eq_of_lt (ZMod.val_lt (φ i)), Nat.cast_mul]
          have hmul : (Qmod n : ℝ) * ((2 ^ L / Qmod n : ℕ) : ℝ) = (2 : ℝ) ^ L := by
            exact_mod_cast Nat.mul_div_cancel' hQL
          field_simp [hQr.ne', (show (2 : ℝ) ^ L ≠ 0 by positivity)]
          linarith [show ((φ i).val : ℝ) * ((2 ^ L / Qmod n : ℕ) : ℝ) * (Qmod n : ℝ) =
            ((φ i).val : ℝ) * ((Qmod n : ℝ) * ((2 ^ L / Qmod n : ℕ) : ℝ)) by ring,
            congrArg (fun u => ((φ i).val : ℝ) * u) hmul]
        have hLr : (0 : ℝ) < 2 ^ L := by positivity
        have hx_err : |((x * 2 ^ L / P : ℕ) : ℝ) / 2 ^ L - (x : ℝ) / P| ≤ 1 / 2 ^ L := by
          have hy1 : ((x * 2 ^ L / P : ℕ) : ℝ) * P ≤ x * 2 ^ L := by
            exact_mod_cast Nat.div_mul_le_self (x * 2 ^ L) P
          have hy2 : (x : ℝ) * 2 ^ L < (((x * 2 ^ L / P : ℕ) : ℝ) + 1) * P := by
            have := Nat.lt_div_mul_add (a := x * 2 ^ L) hP
            have : x * 2 ^ L < (x * 2 ^ L / P + 1) * P := by rw [add_mul, one_mul]; exact this
            exact_mod_cast this
          rw [abs_sub_comm]
          have e : (x : ℝ) / P - ((x * 2 ^ L / P : ℕ) : ℝ) / 2 ^ L =
              ((x : ℝ) * 2 ^ L - ((x * 2 ^ L / P : ℕ) : ℝ) * P) / (P * 2 ^ L) := by field_simp
          rw [e, abs_of_nonneg (div_nonneg (by linarith) (by positivity)), div_le_div_iff₀ (by positivity) hLr]
          nlinarith
        have hang_diff : |(ang : ℝ) / 2 ^ L - θEx| ≤ 1 / 2 ^ L := by
          have heq : (ang : ℝ) / 2 ^ L - θEx = ((x * 2 ^ L / P : ℕ) : ℝ) / 2 ^ L - (x : ℝ) / P := by
            dsimp only [ang, θEx]; rw [Nat.cast_add, add_div, hQ_exact]; ring
          rw [heq]; exact hx_err
        have h2 := (cis1_sub_le ((ang : ℝ) / 2 ^ L) θEx).trans (mul_le_mul_of_nonneg_left hang_diff (by positivity))
        have hpi := Real.pi_lt_d2
        have h2pi : 2 * π * (1 / 2 ^ L) ≤ 7 / 2 ^ L := by
          rw [mul_one_div]; exact div_le_div_of_nonneg_right (by linarith) hLr.le
        have htri := norm_add_le (toC F (expA F L (ang % 2 ^ L)) - cis1 ((ang : ℝ) / 2 ^ L))
          (cis1 ((ang : ℝ) / 2 ^ L) - cis1 θEx)
        rw [show toC F (expA F L (ang % 2 ^ L)) - cis1 θEx =
          (toC F (expA F L (ang % 2 ^ L)) - cis1 ((ang : ℝ) / 2 ^ L)) +
          (cis1 ((ang : ℝ) / 2 ^ L) - cis1 θEx) by ring]
        exact htri.trans (by linarith)
      have hhlf : ‖toC F (hlfF F (expA F L (ang % 2 ^ L))) - (1 + cis1 θEx) / 2‖ ≤
          (30 * (L : ℝ) / 2 ^ F + 7 / 2 ^ L) / 2 + 1 / 2 ^ F :=
        (hlfF_err F _ _).trans (by linarith [hexp_err])
      have hstep := cmulF_step F p (hlfF F (expA F L (ang % 2 ^ L))) U ((1 + cis1 θEx) / 2) hU hG_bd e _ he he1 hhlf (by positivity)
      have hUG : ‖U * ((1 + cis1 θEx) / 2)‖ ≤ 1 := by
        rw [norm_mul]; nlinarith [norm_nonneg U, norm_nonneg ((1 + cis1 θEx) / 2)]
      have heD : e + 2 * ((30 * (L : ℝ) / 2 ^ F + 7 / 2 ^ L) / 2 + 1 / 2 ^ F) + 2 / 2 ^ F = e + D := by
        dsimp only [D]; ring
      rw [heD] at hstep
      have hrec := ih _ _ _ hUG hstep (by linarith)
      rw [mul_assoc] at hrec
      exact hrec.trans (le_of_eq (by push_cast; ring))
  -- Apply `hfold` to `List.finRange n` and match initial factor `e(-k t / P)`
  have hinit_eq : cis1 ((((P - (k * t) % P) % P : ℕ) : ℝ) / P) =
      cis1 (-((k : ℝ) * (t : ℝ)) / P) := by
    set Qkt : ℕ := k * t / P
    have hdiv : k * t = P * Qkt + (k * t) % P := (Nat.div_add_mod (k * t) P).symm
    have hcast : (k : ℝ) * (t : ℝ) = (P : ℝ) * (Qkt : ℝ) + (((k * t) % P : ℕ) : ℝ) := by
      exact_mod_cast hdiv
    by_cases h0 : (k * t) % P = 0
    · rw [h0, Nat.sub_zero, Nat.mod_self, Nat.cast_zero, zero_div]
      have hkt0 : -((k : ℝ) * (t : ℝ)) / P = ((-(Qkt : ℤ) : ℤ) : ℝ) := by
        rw [hcast, h0]; push_cast; field_simp [hP0.ne']; ring
      rw [hkt0, cis1_int]
      simpa using cis1_int 0
    · have hlt : (k * t) % P < P := Nat.mod_lt _ hP
      have hsub_lt : P - (k * t) % P < P := by omega
      rw [Nat.mod_eq_of_lt hsub_lt, Nat.cast_sub hlt.le]
      have heq : ((P : ℝ) - (((k * t) % P : ℕ) : ℝ)) / P =
          -((k : ℝ) * (t : ℝ)) / P + (((Qkt : ℤ) + 1 : ℤ) : ℝ) := by
        rw [hcast]; push_cast; field_simp [hP0.ne']; ring
      rw [heq, cis1_add_int]
  have hinit_err : ‖toC F (eeF F L P ((P - (k * t) % P) % P)) -
      cis1 (-((k : ℝ) * (t : ℝ)) / P)‖ ≤ D := by
    rw [← hinit_eq]
    exact (eeF_err F L P _ hF hL hP).trans (by dsimp only [D]; linarith [show (0 : ℝ) ≤ 4 / 2 ^ F by positivity])
  have hres := hfold (List.finRange n) (eeF F L P ((P - (k * t) % P) % P))
    (cis1 (-((k : ℝ) * (t : ℝ)) / P)) D
    (le_of_eq (norm_cis1 _)) hinit_err (by simp only [List.length_finRange]; linarith)
  -- Identify `(List.finRange n).map ... .prod` with `2^{-n} * Jval`
  have hprod_eq : cis1 (-((k : ℝ) * (t : ℝ)) / P) *
      ((List.finRange n).map fun i => (1 + cis1 (((φ i).val : ℝ) / Qmod n +
        (((k * w i) % P : ℕ) : ℝ) / P)) / 2).prod =
      ((2 : ℝ) ^ n : ℂ)⁻¹ * Jval n P (fun i => (w i : ℤ)) (t : ℤ) k φ := by
    have hlist_prod : ((List.finRange n).map fun i => (1 + cis1 (((φ i).val : ℝ) / Qmod n +
        (((k * w i) % P : ℕ) : ℝ) / P)) / 2).prod =
        ∏ i : Fin n, ((1 + cis1 (((φ i).val : ℝ) / Qmod n + (((k * w i) % P : ℕ) : ℝ) / P)) / 2) := by
      rw [Fin.prod_univ_def]
    rw [hlist_prod, Finset.prod_div_distrib, Finset.prod_const, card_univ, Fintype.card_fin]
    unfold Jval xAngle
    have hfac_eq : ∀ i : Fin n,
        cis1 (((φ i).val : ℝ) / Qmod n + (((k * w i) % P : ℕ) : ℝ) / P) =
        Complex.exp (Complex.I * ((2 * π * (((φ i).val : ℝ) / (Qmod n : ℝ) + ((k : ℝ) * ((w i : ℤ) : ℝ)) / (P : ℝ)) : ℝ) : ℂ)) := fun i => by
      have hdiv := (Nat.div_add_mod (k * w i) P).symm
      have hcast : (k : ℝ) * (w i : ℝ) = (P : ℝ) * ((k * w i / P : ℕ) : ℝ) + (((k * w i) % P : ℕ) : ℝ) := by
        exact_mod_cast hdiv
      have heq : ((φ i).val : ℝ) / Qmod n + ((k : ℝ) * (w i : ℝ)) / P =
          (((φ i).val : ℝ) / Qmod n + (((k * w i) % P : ℕ) : ℝ) / P) +
            (((k * w i / P : ℕ) : ℤ) : ℝ) := by
        rw [hcast, Int.cast_natCast]; field_simp [hP0.ne']; ring
      have hcis_e : cis1 (((φ i).val : ℝ) / Qmod n + ((k : ℝ) * (w i : ℝ)) / P) =
          Complex.exp (Complex.I * ((2 * π * (((φ i).val : ℝ) / (Qmod n : ℝ) + ((k : ℝ) * ((w i : ℤ) : ℝ)) / (P : ℝ)) : ℝ) : ℂ)) := by
        unfold cis1; congr 1; push_cast; ring
      rw [← hcis_e, heq, cis1_add_int]
    rw [prod_congr rfl fun i _ => by rw [hfac_eq i]]
    have ht_cast : ((t : ℤ) : ℝ) = (t : ℝ) := Int.cast_natCast t
    rw [ht_cast, Complex.ofReal_ofNat, div_eq_mul_inv]
    dsimp only; ring
  unfold jcQ
  rw [hprod_eq] at hres
  simp only [List.length_finRange] at hres
  exact hres.trans (le_of_eq (by ring))

/-- Log-free deterministic class index `j̃(k) ∈ {0, ..., D}` from `z ≈ 2^F * 2^{-n} J(k)` and
`Zpow ≈ 2^{2F - 2n} Z_n^n`: literally `min D (Nat.log2 ((z.1^2 + z.2^2) / Zpow))`! -/
def classIdx (D Zpow : ℕ) (z : ℤ × ℤ) : ℕ :=
  min D (Nat.log2 ((z.1.natAbs ^ 2 + z.2.natAbs ^ 2) / Zpow))

/-- **Class Index Soundness**: whenever `Zpow` approximates `2^{2F - 2n} Z_n^n` within `±10%`
and `z` approximates `2^{-n} J` to `2^{-n - 10}`:
1. If `classIdx < D`, then `lamVal < classIdx + 2`.
2. If `0 < classIdx`, then `(classIdx : ℝ) - 1/4 ≤ lamVal`. -/
theorem classIdx_spec {n F D Zpow : ℕ} {J : ℂ} {z : ℤ × ℤ}
    (hFn : n ≤ F) (hZpow_pos : 0 < Zpow)
    (hZlo : (9 / 10 : ℝ) * (2 : ℝ) ^ (2 * F - 2 * n) * (ZFun n) ^ n ≤ (Zpow : ℝ))
    (hZhi : (Zpow : ℝ) ≤ (11 / 10 : ℝ) * (2 : ℝ) ^ (2 * F - 2 * n) * (ZFun n) ^ n)
    (hJ_err : ‖toC F z - ((2 : ℝ) ^ n : ℂ)⁻¹ * J‖ ≤ 2 ^ (-(n : ℝ) - 10)) :
    (classIdx D Zpow z < D → ‖J‖ ^ 2 / (ZFun n) ^ n < (2 : ℝ) ^ (classIdx D Zpow z + 2)) ∧
    (0 < classIdx D Zpow z → (2 : ℝ) ^ ((classIdx D Zpow z : ℝ) - 1 / 4) ≤ ‖J‖ ^ 2 / (ZFun n) ^ n) := by
  have hZ_ge1 : (1 : ℝ) ≤ (ZFun n) ^ n := one_le_pow₀ (by unfold ZFun; linarith [vFun_nonneg n])
  have hZ_pos : 0 < (ZFun n) ^ n := lt_of_lt_of_le zero_lt_one hZ_ge1
  have h2F_pos : (0 : ℝ) < (2 : ℝ) ^ (2 * F) := by positivity
  have h2n_pos : (0 : ℝ) < (2 : ℝ) ^ (2 * n) := by positivity
  set u : ℕ := z.1.natAbs ^ 2 + z.2.natAbs ^ 2
  have hu_eq : (u : ℝ) = (2 : ℝ) ^ (2 * F) * ‖toC F z‖ ^ 2 := by
    have hnorm : ‖toC F z‖ ^ 2 = ((z.1 : ℝ) / 2 ^ F) ^ 2 + ((z.2 : ℝ) / 2 ^ F) ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; simp [toC, sq]
    rw [hnorm]
    have ha1 : ((z.1.natAbs : ℝ)) ^ 2 = (z.1 : ℝ) ^ 2 := by
      rw [← Int.cast_natCast, ← Int.cast_pow, Int.natAbs_sq, Int.cast_pow]
    have ha2 : ((z.2.natAbs : ℝ)) ^ 2 = (z.2 : ℝ) ^ 2 := by
      rw [← Int.cast_natCast, ← Int.cast_pow, Int.natAbs_sq, Int.cast_pow]
    dsimp only [u]; push_cast; rw [ha1, ha2, pow_mul, show ((2 : ℝ) ^ 2) ^ F = ((2 : ℝ) ^ F) ^ 2 by
      rw [← pow_mul, ← pow_mul, mul_comm]]
    field_simp [(show (2 : ℝ) ^ F ≠ 0 by positivity)]
  have hpow_sub : (2 : ℝ) ^ (2 * F - 2 * n) * (2 : ℝ) ^ (2 * n) = (2 : ℝ) ^ (2 * F) := by
    rw [← pow_add, Nat.sub_add_cancel (by omega)]
  have hscale_J : ‖((2 : ℝ) ^ n : ℂ)⁻¹ * J‖ = ‖J‖ / (2 : ℝ) ^ n := by
    rw [norm_mul, norm_inv, norm_pow, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by norm_num : (0 : ℝ) < 2), div_eq_inv_mul]
  have herr_J : |‖toC F z‖ - ‖J‖ / (2 : ℝ) ^ n| ≤ 2 ^ (-(n : ℝ) - 10) := by
    rw [← hscale_J]
    exact (abs_norm_sub_norm_le _ _).trans hJ_err
  have h2n10 : (2 : ℝ) ^ (-(n : ℝ) - 10) = (1 / 1024 : ℝ) / (2 : ℝ) ^ n := by
    rw [sub_eq_add_neg, Real.rpow_add (by norm_num), Real.rpow_neg (by norm_num),
      Real.rpow_natCast, Real.rpow_neg (by norm_num), show (2 : ℝ) ^ (10 : ℝ) = 1024 by norm_num]
    ring
  rw [h2n10] at herr_J
  have herr_scaled : |(2 : ℝ) ^ n * ‖toC F z‖ - ‖J‖| ≤ 1 / 1024 := by
    have heq : (2 : ℝ) ^ n * ‖toC F z‖ - ‖J‖ = (2 : ℝ) ^ n * (‖toC F z‖ - ‖J‖ / (2 : ℝ) ^ n) := by
      field_simp [(show (2 : ℝ) ^ n ≠ 0 by positivity)]
    rw [heq, abs_mul, abs_of_pos (by positivity)]
    have hmul := mul_le_mul_of_nonneg_left herr_J (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ n)
    have hsimp : (2 : ℝ) ^ n * ((1 / 1024 : ℝ) / (2 : ℝ) ^ n) = 1 / 1024 := by
      field_simp [(show (2 : ℝ) ^ n ≠ 0 by positivity)]
    linarith
  have hu_ratio : (u : ℝ) / ((2 : ℝ) ^ (2 * F - 2 * n) * (ZFun n) ^ n) =
      ((2 : ℝ) ^ n * ‖toC F z‖) ^ 2 / (ZFun n) ^ n := by
    rw [hu_eq, ← hpow_sub, mul_pow, show ((2 : ℝ) ^ n) ^ 2 = (2 : ℝ) ^ (2 * n) by rw [← pow_mul]; ring]
    field_simp [(show (2 : ℝ) ^ (2 * F - 2 * n) ≠ 0 by positivity), hZ_pos.ne']
  constructor
  · -- Part 1: `classIdx < D → ‖J‖² / Z^n < 2^(j + 2)`
    intro hlt
    set j := classIdx D Zpow z
    have hj_eq : j = Nat.log2 (u / Zpow) := by
      dsimp only [j, classIdx] at hlt ⊢
      rcases le_total D (Nat.log2 (u / Zpow)) with h | h
      · rw [min_eq_left h] at hlt; omega
      · exact min_eq_right h
    have hq_lt : u / Zpow < 2 ^ (j + 1) := by
      rw [hj_eq]
      by_cases hq0 : u / Zpow = 0
      · rw [hq0]; simp
      · exact Nat.lt_log2_self
    have hu_lt : (u : ℝ) < (2 : ℝ) ^ (j + 1) * (Zpow : ℝ) := by
      have h1 : u < 2 ^ (j + 1) * Zpow := by
        have hdm := Nat.div_add_mod u Zpow
        have hml := Nat.mod_lt u hZpow_pos
        have hmul : (u / Zpow + 1) * Zpow ≤ 2 ^ (j + 1) * Zpow := Nat.mul_le_mul_right Zpow hq_lt
        have hcomm : Zpow * (u / Zpow) = (u / Zpow) * Zpow := Nat.mul_comm _ _
        have hadd : (u / Zpow + 1) * Zpow = (u / Zpow) * Zpow + Zpow := by rw [Nat.add_mul, one_mul]
        omega
      exact_mod_cast h1
    have hnorm_sq_lt : ((2 : ℝ) ^ n * ‖toC F z‖) ^ 2 / (ZFun n) ^ n < (11 / 10 : ℝ) * (2 : ℝ) ^ (j + 1) := by
      rw [← hu_ratio, div_lt_iff₀ (by positivity)]
      calc (u : ℝ) < (2 : ℝ) ^ (j + 1) * (Zpow : ℝ) := hu_lt
        _ ≤ (2 : ℝ) ^ (j + 1) * ((11 / 10 : ℝ) * (2 : ℝ) ^ (2 * F - 2 * n) * (ZFun n) ^ n) :=
            mul_le_mul_of_nonneg_left hZhi (by positivity)
        _ = (11 / 10 : ℝ) * (2 : ℝ) ^ (j + 1) * ((2 : ℝ) ^ (2 * F - 2 * n) * (ZFun n) ^ n) := by ring
    have hJ_le : ‖J‖ ≤ (2 : ℝ) ^ n * ‖toC F z‖ + 1 / 1024 := by linarith [(abs_le.mp herr_scaled).1]
    have hJ_sq : ‖J‖ ^ 2 ≤ 1.1 * ((2 : ℝ) ^ n * ‖toC F z‖) ^ 2 + 1 := by
      have ha : 0 ≤ (2 : ℝ) ^ n * ‖toC F z‖ := by positivity
      have h1 := pow_le_pow_left₀ (norm_nonneg J) hJ_le 2
      nlinarith [sq_nonneg ((2 : ℝ) ^ n * ‖toC F z‖ - 1 / 10)]
    have h2j1 : (1 : ℝ) ≤ (2 : ℝ) ^ j := one_le_pow₀ (by norm_num)
    calc ‖J‖ ^ 2 / (ZFun n) ^ n
        ≤ (1.1 * ((2 : ℝ) ^ n * ‖toC F z‖) ^ 2 + 1) / (ZFun n) ^ n :=
          div_le_div_of_nonneg_right hJ_sq hZ_pos.le
      _ = 1.1 * (((2 : ℝ) ^ n * ‖toC F z‖) ^ 2 / (ZFun n) ^ n) + 1 / (ZFun n) ^ n := by ring
      _ < 1.1 * ((11 / 10 : ℝ) * (2 : ℝ) ^ (j + 1)) + 1 := by
          have hinv : 1 / (ZFun n) ^ n ≤ 1 := (div_le_one hZ_pos).mpr hZ_ge1
          linarith
      _ ≤ (2 : ℝ) ^ (j + 2) := by
          have hp1 : (2 : ℝ) ^ (j + 1) = 2 * (2 : ℝ) ^ j := by rw [pow_succ]; ring
          have hp2 : (2 : ℝ) ^ (j + 2) = 4 * (2 : ℝ) ^ j := by rw [pow_succ, pow_succ]; ring
          linarith
  · -- Part 2: `0 < classIdx → 2^(j - 1/4) ≤ ‖J‖² / Z^n`
    intro hpos
    set j := classIdx D Zpow z
    have hj_le : j ≤ Nat.log2 (u / Zpow) := min_le_right _ _
    have hq_pos : 0 < u / Zpow := by
      by_contra h0; push Not at h0
      have hqz : u / Zpow = 0 := Nat.eq_zero_of_le_zero h0
      have hlog0 : Nat.log2 (u / Zpow) = 0 := by rw [hqz]; rfl
      omega
    have h2j_le : 2 ^ j ≤ u / Zpow :=
      (Nat.pow_le_pow_right (by norm_num) hj_le).trans (Nat.log2_self_le (Nat.ne_of_gt hq_pos))
    have hu_ge : (2 : ℝ) ^ j * (Zpow : ℝ) ≤ (u : ℝ) := by
      have h1 : 2 ^ j * Zpow ≤ u :=
        (Nat.mul_le_mul_right Zpow h2j_le).trans (Nat.div_mul_le_self u Zpow)
      exact_mod_cast h1
    have hnorm_sq_ge : (9 / 10 : ℝ) * (2 : ℝ) ^ j ≤ ((2 : ℝ) ^ n * ‖toC F z‖) ^ 2 / (ZFun n) ^ n := by
      rw [← hu_ratio, le_div_iff₀ (by positivity)]
      calc (9 / 10 : ℝ) * (2 : ℝ) ^ j * ((2 : ℝ) ^ (2 * F - 2 * n) * (ZFun n) ^ n)
          = (2 : ℝ) ^ j * ((9 / 10 : ℝ) * (2 : ℝ) ^ (2 * F - 2 * n) * (ZFun n) ^ n) := by ring
        _ ≤ (2 : ℝ) ^ j * (Zpow : ℝ) := mul_le_mul_of_nonneg_left hZlo (by positivity)
        _ ≤ (u : ℝ) := hu_ge
    have hA_sq : (9 / 10 : ℝ) * (2 : ℝ) ^ j * (ZFun n) ^ n ≤ ((2 : ℝ) ^ n * ‖toC F z‖) ^ 2 :=
      (le_div_iff₀ hZ_pos).mp hnorm_sq_ge
    have hA_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ n * ‖toC F z‖ := by
      have h2j : (2 : ℝ) ≤ (2 : ℝ) ^ j := by
        simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hpos
      have : (1 : ℝ) ≤ ((2 : ℝ) ^ n * ‖toC F z‖) ^ 2 := by nlinarith
      nlinarith [show 0 ≤ (2 : ℝ) ^ n * ‖toC F z‖ by positivity]
    have hJ_ge : (2 : ℝ) ^ n * ‖toC F z‖ - 1 / 1024 ≤ ‖J‖ := by linarith [(abs_le.mp herr_scaled).2]
    have hJ_sq : (99 / 100 : ℝ) * ((2 : ℝ) ^ n * ‖toC F z‖) ^ 2 ≤ ‖J‖ ^ 2 := by
      have h1 := pow_le_pow_left₀ (by linarith) hJ_ge 2
      nlinarith
    have h2_m14 : (2 : ℝ) ^ (-(1 / 4 : ℝ)) ≤ 89 / 100 := by
      have h4 : ((2 : ℝ) ^ (-(1 / 4 : ℝ))) ^ 4 = 1 / 2 := by
        rw [← Real.rpow_natCast ((2 : ℝ) ^ _), ← Real.rpow_mul (by norm_num)]
        norm_num
      have h89 : (1 / 2 : ℝ) ≤ (89 / 100 : ℝ) ^ 4 := by norm_num
      by_contra hgt; push Not at hgt
      have hlt := pow_lt_pow_left₀ hgt (by norm_num) (by norm_num : 4 ≠ 0)
      linarith
    calc (2 : ℝ) ^ ((j : ℝ) - 1 / 4)
        = (2 : ℝ) ^ j * (2 : ℝ) ^ (-(1 / 4 : ℝ)) := by
          rw [sub_eq_add_neg, Real.rpow_add (by norm_num), Real.rpow_natCast]
      _ ≤ (2 : ℝ) ^ j * (89 / 100) := mul_le_mul_of_nonneg_left h2_m14 (by positivity)
      _ ≤ (99 / 100 : ℝ) * ((9 / 10 : ℝ) * (2 : ℝ) ^ j) := by nlinarith [show (0 : ℝ) ≤ (2 : ℝ) ^ j by positivity]
      _ ≤ (99 / 100 : ℝ) * (((2 : ℝ) ^ n * ‖toC F z‖) ^ 2 / (ZFun n) ^ n) :=
          mul_le_mul_of_nonneg_left hnorm_sq_ge (by norm_num)
      _ = ((99 / 100 : ℝ) * ((2 : ℝ) ^ n * ‖toC F z‖) ^ 2) / (ZFun n) ^ n := by ring
      _ ≤ ‖J‖ ^ 2 / (ZFun n) ^ n := div_le_div_of_nonneg_right hJ_sq hZ_pos.le

end SS.Fast.Harmonic

import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic

/-!
# Zero-Gamma Fourier Series & Complete Monotonicity for `|1 + e^(i x)|^a` (`Harmonic/FourierCore.lean`)

Self-contained classical analysis foundation for `LM08-R3` (`0.48238 = 24119/50000`), avoiding
Gamma/Beta/Legendre/Log-Gamma machinery completely:

1. `rSeq b j`: rational recurrence `r_0 = 1`, `r_{j+1} = r_j * (b - j) / (b + j + 1)`.
2. `iterDelta`: closed-form complete monotonicity
   `Δ^k u_j = u_j * ∏_{m=1}^k (m + 2b) / (j + 1 + m + b) > 0` for all `k ≥ 0, j ≥ 0` (`0 < b < 1`).
3. `uSeq_le_pow` & `summable_rSeq`: elementary `O(j^{-(1+2b)})` decay via `ln(1 - t) ≤ -t`.
4. `alt_midpoint_step` & `S_telescoping_bounds`: 3-step alternating midpoint telescoping enclosing
   `S(b) = 1 + 2 ∑' j, rSeq b (j + 1)` to width `≤ Δ^3 u_N / 4` (for `N = 40`, width `~3e-8`).
5. `gPow a x := ‖1 + exp(i x)‖^a`, `IA a := (1 / (2π)) ∫_{-π}^π gPow a x`, `CA a := log_2 (IA a)`.
6. Integration by parts on `cos^{a+1}(u) sin((2j-1)u)` (`[0, π/2]`) => `c_j(a) = IA a * rSeq (a/2) j`.
7. Mathlib `hasSum_fourier_series_of_summable` => uniform Fourier series, `CA a = a - log_2 S(a/2)`,
   `2 ∑' |r_j| = 1`, and Parseval `IA a / (IA (a/2))^2 = 1 + 2 ∑' r_{j+1}(a/4)^2`.
-/

open Finset Real MeasureTheory Filter Topology

namespace SS.Fast.Harmonic

/-! ## 1. Fourier Coefficient Recurrence `rSeq` & Complete Monotonicity `iterDelta` -/

/-- Fourier ratio recurrence: `r_0 = 1`, `r_{j+1} = r_j * (b - j) / (b + j + 1)`. -/
noncomputable def rSeq (b : ℝ) : ℕ → ℝ
  | 0 => 1
  | j + 1 => rSeq b j * (b - j) / (b + j + 1)

/-- Unsigned tail sequence `u_j = |r_{j+1}|` for `j ≥ 0` (so `u_0 = r_1 = b / (b + 1)`). -/
noncomputable def uSeq (b : ℝ) : ℕ → ℝ
  | 0 => b / (b + 1)
  | j + 1 => uSeq b j * ((j + 1 : ℝ) - b) / ((j + 2 : ℝ) + b)

/-- `k`-th forward difference `Δ^k f j`: `(Δ^0 f) j = f j`, `(Δ^{k+1} f) j = Δ^k f j - Δ^k f (j + 1)`. -/
def iterDelta : ℕ → (ℕ → ℝ) → ℕ → ℝ
  | 0, f, j => f j
  | k + 1, f, j => iterDelta k f j - iterDelta k f (j + 1)

theorem uSeq_pos {b : ℝ} (hb0 : 0 < b) (hb1 : b < 1) : ∀ j, 0 < uSeq b j
  | 0 => div_pos hb0 (by linarith)
  | j + 1 => by
    have ih := uSeq_pos hb0 hb1 j
    have hnum : 0 < (j + 1 : ℝ) - b := by
      have : (1 : ℝ) ≤ (j + 1 : ℝ) := by exact_mod_cast Nat.succ_pos j
      linarith
    have hden : 0 < (j + 2 : ℝ) + b := by positivity
    exact div_pos (mul_pos ih hnum) hden

theorem rSeq_succ_eq_alt {b : ℝ} : ∀ j, rSeq b (j + 1) = (-1 : ℝ) ^ j * uSeq b j
  | 0 => by simp [rSeq, uSeq]
  | j + 1 => by
    rw [rSeq, rSeq_succ_eq_alt j, uSeq, pow_succ]
    push_cast
    ring

theorem abs_rSeq_succ {b : ℝ} (hb0 : 0 < b) (hb1 : b < 1) (j : ℕ) :
    |rSeq b (j + 1)| = uSeq b j := by
  rw [rSeq_succ_eq_alt, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
    abs_of_pos (uSeq_pos hb0 hb1 j)]

/-- Closed-form complete monotonicity of `uSeq b`:
`Δ^k (uSeq b) j = uSeq b j * ∏ m ∈ range k, ((m + 1 + 2b) / (j + m + 2 + b))`. -/
theorem iterDelta_uSeq_eq {b : ℝ} (hb0 : 0 < b) :
    ∀ k j, iterDelta k (uSeq b) j =
      uSeq b j * ∏ m ∈ range k, (((m + 1 : ℝ) + 2 * b) / ((j + m + 2 : ℝ) + b))
  | 0, j => by simp [iterDelta]
  | k + 1, j => by
    rw [iterDelta, iterDelta_uSeq_eq hb0 k j, iterDelta_uSeq_eq hb0 k (j + 1), uSeq]
    rw [prod_range_succ]
    have hprod_shift :
        (∏ m ∈ range k, (((m + 1 : ℝ) + 2 * b) / (((j + 1 : ℕ) + m + 2 : ℝ) + b))) *
            (((j + 1 : ℝ) - b) / ((j + 2 : ℝ) + b)) =
        (∏ m ∈ range k, (((m + 1 : ℝ) + 2 * b) / ((j + m + 2 : ℝ) + b))) *
            (((j + 1 : ℝ) - b) / ((j + k + 2 : ℝ) + b)) := by
      induction k with
      | zero => simp
      | succ r ih =>
        rw [prod_range_succ, prod_range_succ]
        have hstep :
            (∏ m ∈ range r, (((m + 1 : ℝ) + 2 * b) / (((j + 1 : ℕ) + m + 2 : ℝ) + b))) *
              (((r + 1 : ℝ) + 2 * b) / (((j + 1 : ℕ) + r + 2 : ℝ) + b)) *
              (((j + 1 : ℝ) - b) / ((j + 2 : ℝ) + b)) =
            ((∏ m ∈ range r, (((m + 1 : ℝ) + 2 * b) / (((j + 1 : ℕ) + m + 2 : ℝ) + b))) *
              (((j + 1 : ℝ) - b) / ((j + 2 : ℝ) + b))) *
              (((r + 1 : ℝ) + 2 * b) / (((j + 1 : ℕ) + r + 2 : ℝ) + b)) := by ring
        rw [hstep, ih]
        have h1 : (((j + 1 : ℕ) + r + 2 : ℝ) + b) = ((j + (r + 1 : ℕ) + 2 : ℝ) + b) := by push_cast; ring
        rw [h1]
        ring
    have hmul :
        uSeq b j * ((j + 1 : ℝ) - b) / ((j + 2 : ℝ) + b) *
            ∏ m ∈ range k, (((m + 1 : ℝ) + 2 * b) / (((j + 1 : ℕ) + m + 2 : ℝ) + b)) =
        uSeq b j * ((∏ m ∈ range k, (((m + 1 : ℝ) + 2 * b) / (((j + 1 : ℕ) + m + 2 : ℝ) + b))) *
            (((j + 1 : ℝ) - b) / ((j + 2 : ℝ) + b))) := by ring
    rw [hmul, hprod_shift]
    have hden : ((j + k + 2 : ℝ) + b) ≠ 0 := by positivity
    have hdiff : (1 : ℝ) - ((j + 1 : ℝ) - b) / ((j + k + 2 : ℝ) + b) =
        ((k + 1 : ℝ) + 2 * b) / ((j + k + 2 : ℝ) + b) := by
      field_simp [hden]; ring
    calc uSeq b j * (∏ m ∈ range k, (((m + 1 : ℝ) + 2 * b) / ((j + m + 2 : ℝ) + b))) -
          uSeq b j * ((∏ m ∈ range k, (((m + 1 : ℝ) + 2 * b) / ((j + m + 2 : ℝ) + b))) *
            (((j + 1 : ℝ) - b) / ((j + k + 2 : ℝ) + b)))
        = uSeq b j * (∏ m ∈ range k, (((m + 1 : ℝ) + 2 * b) / ((j + m + 2 : ℝ) + b))) *
            (1 - ((j + 1 : ℝ) - b) / ((j + k + 2 : ℝ) + b)) := by ring
      _ = uSeq b j * ((∏ m ∈ range k, (((m + 1 : ℝ) + 2 * b) / ((j + m + 2 : ℝ) + b))) *
            (((k + 1 : ℝ) + 2 * b) / ((j + k + 2 : ℝ) + b))) := by rw [hdiff]; ring

theorem iterDelta_uSeq_pos {b : ℝ} (hb0 : 0 < b) (hb1 : b < 1) (k j : ℕ) :
    0 < iterDelta k (uSeq b) j := by
  rw [iterDelta_uSeq_eq hb0 k j]
  refine mul_pos (uSeq_pos hb0 hb1 j) (prod_pos fun m _ => div_pos (by positivity) (by positivity))

theorem iterDelta_uSeq_antitone {b : ℝ} (hb0 : 0 < b) (hb1 : b < 1) (k : ℕ) :
    Antitone (iterDelta k (uSeq b)) :=
  antitone_nat_of_succ_le fun j => by
    have h := iterDelta_uSeq_pos hb0 hb1 (k + 1) j
    rw [iterDelta] at h
    linarith

/-! ## 2. Elementary Decay `O(j^{-(1+2b)})`, Summability & 3-Step Alternating Telescoping -/

/-- Elementary step bound `u_j ≤ (b/(b+1)) * ((j + 2 + b)/(2 + b))^{-(1+2b)}` -> `O(j^{-(1+2b)})`. -/
theorem uSeq_le_rpow {b : ℝ} (hb0 : 0 < b) (hb1 : b < 1) (j : ℕ) :
    uSeq b j ≤ (b / (b + 1)) * ((2 + b) / ((j : ℝ) + 2 + b)) ^ (1 + 2 * b) := by
  have hlog : ∀ m : ℕ, Real.log (((m + 1 : ℝ) - b) / ((m + 2 : ℝ) + b)) ≤
      -(1 + 2 * b) * (Real.log ((m + 3 : ℝ) + b) - Real.log ((m + 2 : ℝ) + b)) := by
    intro m
    have h1 : 0 < (m + 1 : ℝ) - b := by
      have : (1 : ℝ) ≤ (m + 1 : ℝ) := by exact_mod_cast Nat.succ_pos m
      linarith
    have h2 : 0 < (m + 2 : ℝ) + b := by positivity
    have h3 : 0 < (m + 3 : ℝ) + b := by positivity
    have ha : Real.log (((m + 1 : ℝ) - b) / ((m + 2 : ℝ) + b)) ≤ -(1 + 2 * b) / ((m + 2 : ℝ) + b) := by
      have hle := Real.log_le_sub_one_of_pos (div_pos h1 h2)
      have heq : ((m + 1 : ℝ) - b) / ((m + 2 : ℝ) + b) - 1 = -(1 + 2 * b) / ((m + 2 : ℝ) + b) := by
        field_simp [h2.ne']; ring
      linarith
    have hb_log : Real.log ((m + 3 : ℝ) + b) - Real.log ((m + 2 : ℝ) + b) ≤ 1 / ((m + 2 : ℝ) + b) := by
      rw [← Real.log_div h3.ne' h2.ne']
      have hle := Real.log_le_sub_one_of_pos (div_pos h3 h2)
      have heq : ((m + 3 : ℝ) + b) / ((m + 2 : ℝ) + b) - 1 = 1 / ((m + 2 : ℝ) + b) := by
        field_simp [h2.ne']; ring
      linarith
    have h12b : 0 < 1 + 2 * b := by linarith
    have hmul := mul_le_mul_of_nonneg_left hb_log h12b.le
    calc Real.log (((m + 1 : ℝ) - b) / ((m + 2 : ℝ) + b))
        ≤ -(1 + 2 * b) / ((m + 2 : ℝ) + b) := ha
      _ = -((1 + 2 * b) * (1 / ((m + 2 : ℝ) + b))) := by ring
      _ ≤ -((1 + 2 * b) * (Real.log ((m + 3 : ℝ) + b) - Real.log ((m + 2 : ℝ) + b))) := by linarith
      _ = -(1 + 2 * b) * (Real.log ((m + 3 : ℝ) + b) - Real.log ((m + 2 : ℝ) + b)) := by ring
  have hlog_u : Real.log (uSeq b j) ≤ Real.log (b / (b + 1)) -
      (1 + 2 * b) * (Real.log ((j : ℝ) + 2 + b) - Real.log (2 + b)) := by
    induction j with
    | zero => simp [uSeq]
    | succ m ih =>
      have hnum : 0 < (m + 1 : ℝ) - b := by
        have : (1 : ℝ) ≤ (m + 1 : ℝ) := by exact_mod_cast Nat.succ_pos m
        linarith
      have hratio : 0 < ((m + 1 : ℝ) - b) / ((m + 2 : ℝ) + b) := div_pos hnum (by positivity)
      rw [uSeq, mul_div_assoc, Real.log_mul (uSeq_pos hb0 hb1 m).ne' hratio.ne']
      have hstep := hlog m
      have hcast : ((m + 1 : ℕ) : ℝ) + 2 + b = (m : ℝ) + 3 + b := by push_cast; ring
      rw [hcast]
      linarith
  have hpos_rhs : 0 < (b / (b + 1)) * ((2 + b) / ((j : ℝ) + 2 + b)) ^ (1 + 2 * b) :=
    mul_pos (div_pos hb0 (by linarith)) (Real.rpow_pos_of_pos (div_pos (by positivity) (by positivity)) _)
  rw [← Real.exp_log (uSeq_pos hb0 hb1 j), ← Real.exp_log hpos_rhs]
  apply Real.exp_le_exp.mpr
  rw [Real.log_mul (div_pos hb0 (by linarith)).ne' (Real.rpow_pos_of_pos (div_pos (by positivity) (by positivity)) _).ne',
    Real.log_rpow (div_pos (by positivity) (by positivity)),
    Real.log_div (show (2 + b : ℝ) ≠ 0 by positivity) (show ((j : ℝ) + 2 + b) ≠ 0 by positivity)]
  linarith

theorem summable_uSeq {b : ℝ} (hb0 : 0 < b) (hb1 : b < 1) : Summable (uSeq b) := by
  have hp : Summable (fun j : ℕ => ((j : ℝ) + 2 + b) ^ (-(1 + 2 * b))) := by
    have h1 : Summable (fun j : ℕ => ((j : ℝ)) ^ (-(1 + 2 * b))) :=
      Real.summable_nat_rpow.mpr (by linarith)
    refine Summable.of_nonneg_of_le (fun j => Real.rpow_nonneg (by positivity) _) (fun j => ?_) (h1.comp_injective Nat.succ_injective)
    have hge : (j.succ : ℝ) ≤ (j : ℝ) + 2 + b := by push_cast; linarith
    exact Real.rpow_le_rpow_of_nonpos (by positivity) hge (by linarith)
  refine Summable.of_nonneg_of_le (fun j => (uSeq_pos hb0 hb1 j).le) (fun j => ?_)
    (hp.mul_left ((b / (b + 1)) * (2 + b) ^ (1 + 2 * b)))
  calc uSeq b j ≤ (b / (b + 1)) * ((2 + b) / ((j : ℝ) + 2 + b)) ^ (1 + 2 * b) := uSeq_le_rpow hb0 hb1 j
    _ = (b / (b + 1)) * (2 + b) ^ (1 + 2 * b) * ((j : ℝ) + 2 + b) ^ (-(1 + 2 * b)) := by
      rw [Real.div_rpow (by positivity) (by positivity), Real.rpow_neg (by positivity)]; ring

theorem summable_rSeq {b : ℝ} (hb0 : 0 < b) (hb1 : b < 1) : Summable (rSeq b) := by
  rw [← summable_nat_add_iff 1]
  refine Summable.of_norm ?_
  simpa only [Real.norm_eq_abs, abs_rSeq_succ hb0 hb1] using summable_uSeq hb0 hb1

theorem summable_iterDelta_uSeq {b : ℝ} (hb0 : 0 < b) (hb1 : b < 1) :
    ∀ k, Summable (iterDelta k (uSeq b))
  | 0 => summable_uSeq hb0 hb1
  | k + 1 => (summable_iterDelta_uSeq hb0 hb1 k).sub
      ((summable_iterDelta_uSeq hb0 hb1 k).comp_injective Nat.succ_injective)

theorem summable_alt_iterDelta {b : ℝ} (hb0 : 0 < b) (hb1 : b < 1) (k : ℕ) :
    Summable (fun j : ℕ => (-1 : ℝ) ^ j * iterDelta k (uSeq b) j) := by
  refine Summable.of_norm ?_
  have heq : (fun j : ℕ => ‖(-1 : ℝ) ^ j * iterDelta k (uSeq b) j‖) = iterDelta k (uSeq b) := by
    funext j
    rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, Real.norm_eq_abs,
      abs_of_pos (iterDelta_uSeq_pos hb0 hb1 k j)]
  rw [heq]
  exact summable_iterDelta_uSeq hb0 hb1 k

/-- Elementary Leibniz bracket for any antitone nonnegative summable sequence:
`0 ≤ ∑' j, (-1)^j * w (N + j) ≤ w N`. -/
theorem tsum_alt_bounds {w : ℕ → ℝ} (hw0 : ∀ j, 0 ≤ w j) (hant : Antitone w)
    (hs : Summable w) :
    0 ≤ (∑' j : ℕ, (-1 : ℝ) ^ j * w j) ∧ (∑' j : ℕ, (-1 : ℝ) ^ j * w j) ≤ w 0 := by
  have hsa : Summable (fun j : ℕ => (-1 : ℝ) ^ j * w j) := by
    refine Summable.of_norm ?_
    simpa [norm_mul, Real.norm_eq_abs, abs_of_nonneg (hw0 _)] using hs
  have hts : Tendsto (fun M => ∑ j ∈ range (2 * M), (-1 : ℝ) ^ j * w j) atTop
      (𝓝 (∑' j : ℕ, (-1 : ℝ) ^ j * w j)) :=
    hsa.hasSum.tendsto_sum_nat.comp (tendsto_atTop_mono (fun M => by omega : ∀ M, M ≤ 2 * M) tendsto_id)
  have hts1 : Tendsto (fun M => ∑ j ∈ range (2 * M + 1), (-1 : ℝ) ^ j * w j) atTop
      (𝓝 (∑' j : ℕ, (-1 : ℝ) ^ j * w j)) :=
    hsa.hasSum.tendsto_sum_nat.comp (tendsto_atTop_mono (fun M => by omega : ∀ M, M ≤ 2 * M + 1) tendsto_id)
  constructor
  · refine ge_of_tendsto' hts fun M => ?_
    induction M with
    | zero => simp
    | succ m ih =>
      rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega, sum_range_succ, sum_range_succ]
      have h1 : (-1 : ℝ) ^ (2 * m) = 1 := by simp [pow_mul]
      have h2 : (-1 : ℝ) ^ (2 * m + 1) = -1 := by rw [pow_succ, h1]; ring
      rw [h1, h2]
      have hge := hant (show 2 * m ≤ 2 * m + 1 by omega)
      linarith
  · refine le_of_tendsto' hts1 fun M => ?_
    induction M with
    | zero => simp
    | succ m ih =>
      rw [show 2 * (m + 1) + 1 = (2 * m + 1 + 1) + 1 by omega, sum_range_succ, sum_range_succ]
      have h1 : (-1 : ℝ) ^ (2 * m + 1) = -1 := by rw [pow_succ, show (-1 : ℝ) ^ (2 * m) = 1 by simp [pow_mul]]; ring
      have h2 : (-1 : ℝ) ^ (2 * m + 1 + 1) = 1 := by rw [pow_succ, h1]; ring
      rw [h1, h2]
      have hge := hant (show 2 * m + 1 ≤ 2 * m + 1 + 1 by omega)
      linarith

/-- One step of alternating midpoint telescoping:
`∑' j, (-1)^j * w j = w 0 / 2 + (1 / 2) * ∑' j, (-1)^j * (w j - w (j + 1))`. -/
theorem tsum_alt_midpoint {w : ℕ → ℝ} (hs : Summable w) :
    (∑' j : ℕ, (-1 : ℝ) ^ j * w j) =
      w 0 / 2 + (1 / 2) * (∑' j : ℕ, (-1 : ℝ) ^ j * (w j - w (j + 1))) := by
  have hsa : Summable (fun j : ℕ => (-1 : ℝ) ^ j * w j) :=
    Summable.of_norm (by simpa [norm_mul, Real.norm_eq_abs] using hs.abs)
  have hsa1 : Summable (fun j : ℕ => (-1 : ℝ) ^ j * w (j + 1)) :=
    Summable.of_norm (by simpa [norm_mul, Real.norm_eq_abs] using (hs.comp_injective Nat.succ_injective).abs)
  have hshift : (∑' j : ℕ, (-1 : ℝ) ^ j * w j) = w 0 - (∑' j : ℕ, (-1 : ℝ) ^ j * w (j + 1)) := by
    rw [hsa.tsum_eq_zero_add]
    simp only [pow_zero, one_mul, pow_succ]
    have : (fun j : ℕ => (-1 : ℝ) ^ j * (-1) * w (j + 1)) = fun j : ℕ => -((-1 : ℝ) ^ j * w (j + 1)) := by
      funext j; ring
    rw [this, tsum_neg]; ring
  have hsub : (∑' j : ℕ, (-1 : ℝ) ^ j * (w j - w (j + 1))) =
      (∑' j : ℕ, (-1 : ℝ) ^ j * w j) - (∑' j : ℕ, (-1 : ℝ) ^ j * w (j + 1)) := by
    have : (fun j : ℕ => (-1 : ℝ) ^ j * (w j - w (j + 1))) =
        fun j : ℕ => (-1 : ℝ) ^ j * w j - (-1 : ℝ) ^ j * w (j + 1) := by funext j; ring
    rw [this, hsa.tsum_sub hsa1]
  linarith

/-- **3-step alternating midpoint telescoping bound for `S(b) = 1 + 2 ∑' j, rSeq b (j + 1)`**
at any even truncation `N`:
`base ≤ S(b) ≤ base + Δ^3 u_N / 4` where `u_N = |r_{N+1}|`. -/
theorem S_telescoping_bounds {b : ℝ} (hb0 : 0 < b) (hb1 : b < 1) {N : ℕ} (hEven : Even N) :
    let S := 1 + 2 * ∑' j : ℕ, rSeq b (j + 1)
    let base := 1 + 2 * (∑ j ∈ range N, rSeq b (j + 1)) +
      2 * (iterDelta 0 (uSeq b) N / 2 + iterDelta 1 (uSeq b) N / 4 + iterDelta 2 (uSeq b) N / 8)
    base ≤ S ∧ S ≤ base + iterDelta 3 (uSeq b) N / 4 := by
  intro S base
  have hsr : Summable (fun j : ℕ => rSeq b (j + 1)) := (summable_nat_add_iff 1).mpr (summable_rSeq hb0 hb1)
  have hsplit : (∑' j : ℕ, rSeq b (j + 1)) =
      (∑ j ∈ range N, rSeq b (j + 1)) + ∑' j : ℕ, rSeq b (N + j + 1) := by
    rw [← hsr.sum_add_tsum_nat_add N]
    congr 1; refine tsum_congr fun j => by congr 1; omega
  have heven_pow : (-1 : ℝ) ^ N = 1 := hEven.neg_one_pow
  have htail_eq : (∑' j : ℕ, rSeq b (N + j + 1)) = ∑' j : ℕ, (-1 : ℝ) ^ j * iterDelta 0 (uSeq b) (N + j) := by
    refine tsum_congr fun j => ?_
    rw [rSeq_succ_eq_alt (N + j), pow_add, heven_pow, one_mul]; rfl
  have hs_shift : ∀ k, Summable (fun j : ℕ => iterDelta k (uSeq b) (N + j)) := fun k =>
    (summable_iterDelta_uSeq hb0 hb1 k).comp_injective (add_right_injective N)
  have step1 := tsum_alt_midpoint (hs_shift 0)
  have step2 := tsum_alt_midpoint (hs_shift 1)
  have step3 := tsum_alt_midpoint (hs_shift 2)
  have hdiff_eq : ∀ k j, iterDelta k (uSeq b) (N + j) - iterDelta k (uSeq b) (N + (j + 1)) =
      iterDelta (k + 1) (uSeq b) (N + j) := fun k j => by
    rw [show N + (j + 1) = (N + j) + 1 by omega]; rfl
  simp only [hdiff_eq] at step1 step2 step3
  have hbd3 := tsum_alt_bounds (w := fun j => iterDelta 3 (uSeq b) (N + j))
    (fun j => (iterDelta_uSeq_pos hb0 hb1 3 (N + j)).le)
    (fun i j hij => iterDelta_uSeq_antitone hb0 hb1 3 (by omega))
    (hs_shift 3)
  simp only [Nat.add_zero] at step1 step2 step3 hbd3
  have hS_eq : S = base + (1 / 4) * ∑' j : ℕ, (-1 : ℝ) ^ j * iterDelta 3 (uSeq b) (N + j) := by
    dsimp only [S, base]
    rw [hsplit, htail_eq, step1, step2, step3]; ring
  rw [hS_eq]
  constructor <;> linarith [hbd3.1, hbd3.2]

/-! ## 3. Integral `I(a) = (1/(2π)) ∫_{-π}^π |1 + e^(ix)|^a dx` & Fourier Series -/

/-- `gPow a x = ‖1 + exp(i x)‖^a`, `2π`-periodic and continuous for `a > 0`. -/
noncomputable def gPow (a x : ℝ) : ℝ := ‖(1 : ℂ) + Complex.exp (Complex.I * x)‖ ^ a

/-- Normalized circle average `I(a) = (1 / (2π)) ∫_{-π}^π |1 + e^(ix)|^a dx`. -/
noncomputable def IA (a : ℝ) : ℝ := (1 / (2 * π)) * ∫ x in (-π)..π, gPow a x

/-- Log-base-2 moment exponent `C(a) = log_2 I(a)`. -/
noncomputable def CA (a : ℝ) : ℝ := Real.logb 2 (IA a)

theorem norm_one_add_exp_I_eq (x : ℝ) :
    ‖(1 : ℂ) + Complex.exp (Complex.I * x)‖ = 2 * |Real.cos (x / 2)| := by
  have h1 : (1 : ℂ) + Complex.exp (Complex.I * x) =
      Complex.exp (Complex.I * (x / 2)) * (Complex.exp (-(Complex.I * (x / 2))) + Complex.exp (Complex.I * (x / 2))) := by
    rw [mul_add, ← Complex.exp_add, ← Complex.exp_add]
    have ha : Complex.I * (x / 2) + -(Complex.I * (x / 2)) = 0 := by ring
    have hb : Complex.I * (x / 2) + Complex.I * (x / 2) = Complex.I * x := by ring
    rw [ha, hb, Complex.exp_zero]
  have h2 : Complex.exp (-(Complex.I * (x / 2))) + Complex.exp (Complex.I * (x / 2)) =
      ((2 * Real.cos (x / 2) : ℝ) : ℂ) := by
    have e1 : Complex.I * ((x : ℂ) / 2) = ((x / 2 : ℝ) : ℂ) * Complex.I := by push_cast; ring
    have e2 : -(Complex.I * ((x : ℂ) / 2)) = ((-(x / 2) : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [e2, e1, Complex.exp_mul_I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
    push_cast; ring
  have e3 : Complex.I * ((x : ℂ) / 2) = ((x / 2 : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [h1, h2, norm_mul, e3, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real,
    Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]

theorem gPow_eq_two_cos {a x : ℝ} (hx : x ∈ Set.Icc (-π) π) :
    gPow a x = (2 * Real.cos (x / 2)) ^ a := by
  unfold gPow
  rw [norm_one_add_exp_I_eq, abs_of_nonneg (Real.cos_nonneg_of_mem_Icc ⟨by linarith [hx.1], by linarith [hx.2]⟩)]

theorem gPow_periodic (a : ℝ) : Function.Periodic (gPow a) (2 * π) := fun x => by
  unfold gPow
  have h : Complex.I * ((x + 2 * π : ℝ) : ℂ) = Complex.I * (x : ℂ) + (2 * π * Complex.I) := by push_cast; ring
  rw [h, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]

theorem gPow_even (a x : ℝ) : gPow a (-x) = gPow a x := by
  unfold gPow
  rw [norm_one_add_exp_I_eq, norm_one_add_exp_I_eq, neg_div, Real.cos_neg]

theorem gPow_continuous {a : ℝ} (ha : 0 < a) : Continuous (gPow a) := by
  unfold gPow
  refine Continuous.rpow_const ?_ (fun _ => Or.inr ha.le)
  exact (continuous_const.add (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))).norm

theorem IA_eq_half_pi {a : ℝ} (ha : 0 < a) :
    IA a = (2 / π) * ∫ u in (0 : ℝ)..(π / 2), (2 * Real.cos u) ^ a := by
  unfold IA
  have hcongr : ∫ x in (-π)..π, gPow a x = ∫ x in (-π)..π, (2 * Real.cos (x / 2)) ^ a := by
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [Set.uIcc_of_le (by linarith [Real.pi_pos])] at hx
    exact gPow_eq_two_cos hx
  rw [hcongr]
  have heven : ∫ x in (-π)..π, (2 * Real.cos (x / 2)) ^ a =
      2 * ∫ x in (0 : ℝ)..π, (2 * Real.cos (x / 2)) ^ a := by
    have hcont : Continuous (fun x : ℝ => (2 * Real.cos (x / 2)) ^ a) :=
      (continuous_const.mul (Real.continuous_cos.comp (continuous_id.div_const 2))).rpow_const fun _ => Or.inr ha.le
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable (μ := volume) (-π) 0) (hcont.intervalIntegrable (μ := volume) 0 π)
    rw [← hsplit]
    have hneg : ∫ x in (-π)..(0 : ℝ), (2 * Real.cos (x / 2)) ^ a =
        ∫ x in (0 : ℝ)..π, (2 * Real.cos (x / 2)) ^ a := by
      have := intervalIntegral.integral_comp_neg (f := fun x => (2 * Real.cos (x / 2)) ^ a) (a := 0) (b := π)
      simp only [neg_zero, neg_div, Real.cos_neg] at this
      exact this.symm
    linarith
  rw [heven]
  have hsub : ∫ x in (0 : ℝ)..π, (2 * Real.cos (x / 2)) ^ a =
      2 * ∫ u in (0 : ℝ)..(π / 2), (2 * Real.cos u) ^ a := by
    have h := intervalIntegral.integral_comp_mul_left (f := fun u => (2 * Real.cos u) ^ a)
      (a := (0 : ℝ)) (b := π) (c := (1 / 2 : ℝ)) (by norm_num)
    simp only [mul_zero, one_div, inv_inv] at h
    have heq : (fun x => (2 * Real.cos (x / 2)) ^ a) = fun x => (2 * Real.cos (2⁻¹ * x)) ^ a := by
      funext x; ring_nf
    rw [heq, h, show (2⁻¹ * π : ℝ) = π / 2 by ring, smul_eq_mul]
  rw [hsub]
  field_simp [Real.pi_pos.ne']

theorem IA_pos {a : ℝ} (ha : 0 < a) : 0 < IA a := by
  rw [IA_eq_half_pi ha]
  refine mul_pos (div_pos (by norm_num) Real.pi_pos) ?_
  refine intervalIntegral.integral_pos (by linarith [Real.pi_pos]) ?_ (fun u hu => ?_) ⟨0, ⟨le_rfl, by linarith [Real.pi_pos]⟩, ?_⟩
  · exact ((continuous_const.mul Real.continuous_cos).rpow_const fun _ => Or.inr ha.le).continuousOn
  · exact Real.rpow_nonneg (mul_nonneg (by norm_num) (Real.cos_nonneg_of_mem_Icc ⟨by linarith [hu.1, Real.pi_pos], hu.2⟩)) _
  · simp [Real.cos_zero, Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2)]

/-- Cosine moment integral `cInt a j = (2 / π) ∫_0^{π/2} (2 cos u)^a cos(2 j u) du`. -/
noncomputable def cInt (a : ℝ) (j : ℕ) : ℝ :=
  (2 / π) * ∫ u in (0 : ℝ)..(π / 2), (2 * Real.cos u) ^ a * Real.cos (2 * j * u)

theorem cInt_zero {a : ℝ} (ha : 0 < a) : cInt a 0 = IA a := by
  rw [cInt, IA_eq_half_pi ha]; simp

/-- Key integration-by-parts recurrence for `cInt a`:
`cInt a (j + 1) = cInt a j * ((a/2) - j) / ((a/2) + j + 1)`. -/
theorem cInt_succ {a : ℝ} (ha : 0 < a) (j : ℕ) :
    cInt a (j + 1) = cInt a j * (a / 2 - j) / (a / 2 + j + 1) := by
  let F : ℝ → ℝ := fun u => (2 * Real.cos u) ^ (a + 1) * Real.sin ((2 * j + 1 : ℝ) * u)
  let F' : ℝ → ℝ := fun u =>
    (2 * j + 1 : ℝ) * (2 * Real.cos u) ^ (a + 1) * Real.cos ((2 * j + 1 : ℝ) * u) -
    2 * (a + 1) * (2 * Real.cos u) ^ a * Real.sin u * Real.sin ((2 * j + 1 : ℝ) * u)
  have hcontF : ContinuousOn F (Set.Icc 0 (π / 2)) := by
    refine Continuous.continuousOn ?_
    exact ((continuous_const.mul Real.continuous_cos).rpow_const fun _ => Or.inr (by linarith)).mul
      (Real.continuous_sin.comp (continuous_const.mul continuous_id))
  have hderiv : ∀ u ∈ Set.Ioo (0 : ℝ) (π / 2), HasDerivAt F (F' u) u := by
    intro u hu
    have hcos_pos : 0 < Real.cos u := Real.cos_pos_of_mem_Ioo ⟨by linarith [hu.1, Real.pi_pos], hu.2⟩
    have hd1 : HasDerivAt (fun x => (2 * Real.cos x) ^ (a + 1))
        ((a + 1) * (2 * Real.cos u) ^ (a + 1 - 1) * (2 * (-Real.sin u))) u := by
      have hc : HasDerivAt (fun x => 2 * Real.cos x) (2 * (-Real.sin u)) u :=
        (Real.hasDerivAt_cos u).const_mul 2
      exact (Real.hasDerivAt_rpow_const (Or.inl (mul_pos (by norm_num) hcos_pos).ne')).comp u hc
    have hd2 : HasDerivAt (fun x => Real.sin ((2 * j + 1 : ℝ) * x))
        (Real.cos ((2 * j + 1 : ℝ) * u) * (2 * j + 1 : ℝ)) u :=
      (Real.hasDerivAt_sin _).comp u (by simpa using (hasDerivAt_id u).const_mul (2 * j + 1 : ℝ))
    convert hd1.mul hd2 using 1
    simp only [F', add_sub_cancel_right]; ring
  -- Product-to-sum algebraic identity for `F' u`:
  have hF'_eq : ∀ u ∈ Set.Icc (0 : ℝ) (π / 2),
      F' u = ((2 * j + 1 + (a + 1)) * ((2 * Real.cos u) ^ a * Real.cos (2 * ((j + 1 : ℕ) : ℝ) * u)) +
              (2 * j + 1 - (a + 1)) * ((2 * Real.cos u) ^ a * Real.cos (2 * (j : ℝ) * u))) := by
    intro u hu
    have hcos_nn : 0 ≤ 2 * Real.cos u :=
      mul_nonneg (by norm_num) (Real.cos_nonneg_of_mem_Icc ⟨by linarith [hu.1, Real.pi_pos], hu.2⟩)
    have hpow : (2 * Real.cos u) ^ (a + 1) = (2 * Real.cos u) ^ a * (2 * Real.cos u) := by
      rw [Real.rpow_add_one' hcos_nn (by linarith)]
    have hcc : 2 * Real.cos u * Real.cos ((2 * j + 1 : ℝ) * u) =
        Real.cos (2 * ((j + 1 : ℕ) : ℝ) * u) + Real.cos (2 * (j : ℝ) * u) := by
      have := Real.two_mul_cos_mul_cos ((2 * j + 1 : ℝ) * u) u
      have e1 : (2 * j + 1 : ℝ) * u + u = 2 * ((j + 1 : ℕ) : ℝ) * u := by push_cast; ring
      have e2 : (2 * j + 1 : ℝ) * u - u = 2 * (j : ℝ) * u := by ring
      rw [e1, e2] at this; linarith
    have hss : 2 * Real.sin u * Real.sin ((2 * j + 1 : ℝ) * u) =
        Real.cos (2 * (j : ℝ) * u) - Real.cos (2 * ((j + 1 : ℕ) : ℝ) * u) := by
      have := Real.two_mul_sin_mul_sin ((2 * j + 1 : ℝ) * u) u
      have e1 : (2 * j + 1 : ℝ) * u + u = 2 * ((j + 1 : ℕ) : ℝ) * u := by push_cast; ring
      have e2 : (2 * j + 1 : ℝ) * u - u = 2 * (j : ℝ) * u := by ring
      rw [e1, e2] at this; linarith
    simp only [F', hpow]
    linear_combination (2 * j + 1 : ℝ) * (2 * Real.cos u) ^ a * hcc - (a + 1) * (2 * Real.cos u) ^ a * hss
  have hint : IntervalIntegrable F' volume 0 (π / 2) := by
    have hcont : Continuous F' := by
      unfold F'
      exact ((continuous_const.mul ((continuous_const.mul Real.continuous_cos).rpow_const fun _ => Or.inr (by linarith))).mul
        (Real.continuous_cos.comp (continuous_const.mul continuous_id))).sub
        (((continuous_const.mul ((continuous_const.mul Real.continuous_cos).rpow_const fun _ => Or.inr ha.le)).mul
          Real.continuous_sin).mul (Real.continuous_sin.comp (continuous_const.mul continuous_id)))
    exact hcont.intervalIntegrable 0 (π / 2)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by linarith [Real.pi_pos]) hcontF hderiv hint
  have hF0 : F 0 = 0 := by simp [F]
  have hFpi : F (π / 2) = 0 := by
    simp only [F, Real.cos_pi_div_two, mul_zero, Real.zero_rpow (by linarith : a + 1 ≠ 0), zero_mul]
  rw [hFpi, hF0, sub_self] at hftc
  have hcongr : ∫ u in (0 : ℝ)..(π / 2), F' u =
      (2 * j + 1 + (a + 1)) * (∫ u in (0 : ℝ)..(π / 2), (2 * Real.cos u) ^ a * Real.cos (2 * ((j + 1 : ℕ) : ℝ) * u)) +
      (2 * j + 1 - (a + 1)) * (∫ u in (0 : ℝ)..(π / 2), (2 * Real.cos u) ^ a * Real.cos (2 * (j : ℝ) * u)) := by
    have hc1 : IntervalIntegrable (fun u => (2 * Real.cos u) ^ a * Real.cos (2 * ((j + 1 : ℕ) : ℝ) * u)) volume 0 (π / 2) :=
      (((continuous_const.mul Real.continuous_cos).rpow_const fun _ => Or.inr ha.le).mul
        (Real.continuous_cos.comp (continuous_const.mul continuous_id))).intervalIntegrable _ _
    have hc2 : IntervalIntegrable (fun u => (2 * Real.cos u) ^ a * Real.cos (2 * (j : ℝ) * u)) volume 0 (π / 2) :=
      (((continuous_const.mul Real.continuous_cos).rpow_const fun _ => Or.inr ha.le).mul
        (Real.continuous_cos.comp (continuous_const.mul continuous_id))).intervalIntegrable _ _
    rw [intervalIntegral.integral_congr (fun u hu => hF'_eq u (by rwa [Set.uIcc_of_le (by linarith [Real.pi_pos])] at hu)),
      intervalIntegral.integral_add (hc1.const_mul _) (hc2.const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  rw [hcongr] at hftc
  have hden : a / 2 + j + 1 ≠ 0 := by positivity
  unfold cInt
  have hmul : (2 / π) * ((2 * j + 1 + (a + 1)) *
        (∫ u in (0 : ℝ)..(π / 2), (2 * Real.cos u) ^ a * Real.cos (2 * ((j + 1 : ℕ) : ℝ) * u)) +
      (2 * j + 1 - (a + 1)) *
        (∫ u in (0 : ℝ)..(π / 2), (2 * Real.cos u) ^ a * Real.cos (2 * (j : ℝ) * u))) = 0 := by
    rw [hftc, mul_zero]
  have hlin : (a / 2 + j + 1) * ((2 / π) * ∫ u in (0 : ℝ)..(π / 2), (2 * Real.cos u) ^ a * Real.cos (2 * ((j + 1 : ℕ) : ℝ) * u)) =
      ((2 / π) * ∫ u in (0 : ℝ)..(π / 2), (2 * Real.cos u) ^ a * Real.cos (2 * (j : ℝ) * u)) * (a / 2 - j) := by
    linarith
  exact eq_div_of_mul_eq hden (by linarith)

theorem cInt_eq_IA_mul_rSeq {a : ℝ} (ha : 0 < a) : ∀ j, cInt a j = IA a * rSeq (a / 2) j
  | 0 => by rw [cInt_zero ha, rSeq, mul_one]
  | j + 1 => by
    rw [cInt_succ ha j, cInt_eq_IA_mul_rSeq ha j, rSeq]; ring

private lemma cos_int_eq_natAbs (k : ℤ) (x : ℝ) :
    Real.cos ((k : ℝ) * x) = Real.cos ((k.natAbs : ℝ) * x) := by
  obtain h | h := Int.natAbs_eq k
  · rw [show (k : ℝ) = (k.natAbs : ℝ) by simpa using congrArg (Int.cast (R := ℝ)) h]
  · rw [show (k : ℝ) = -(k.natAbs : ℝ) by simpa using congrArg (Int.cast (R := ℝ)) h, neg_mul, Real.cos_neg]

private lemma tsum_int_natAbs {f : ℕ → ℝ} (hf : Summable f) :
    (∑' k : ℤ, f k.natAbs) = f 0 + 2 * ∑' j : ℕ, f (j + 1) := by
  have hint : Summable (fun k : ℤ => f k.natAbs) := by
    rw [summable_int_iff_summable_nat_and_neg]
    exact ⟨by simpa [Int.natAbs_natCast] using hf, by simpa [Int.natAbs_neg, Int.natAbs_natCast] using hf⟩
  rw [tsum_int_eq_zero_add_tsum_pnat hint]
  simp only [Int.natAbs_zero, Int.natAbs_neg, Int.natAbs_natCast]
  have hp : (∑' n : ℕ+, f (n : ℕ)) = ∑' j : ℕ, f (j + 1) := by
    simpa [Equiv.pnatEquivNat] using (Equiv.pnatEquivNat.symm.tsum_eq (fun n : ℕ+ => f (n : ℕ))).symm
  rw [hp]; ring

local instance fact_two_pi_pos : Fact (0 < 2 * π) := ⟨by positivity⟩

/-- Lift `gPow a` to a continuous complex function on `AddCircle (2 * π)`. -/
noncomputable def gPowCircle {a : ℝ} (ha : 0 < a) : C(AddCircle (2 * π), ℂ) :=
  ⟨(gPow_periodic a).lift.comp id |> fun f => fun z => (f z : ℂ), by
    have hq : Topology.IsQuotientMap (QuotientAddGroup.mk : ℝ → AddCircle (2 * π)) :=
      QuotientAddGroup.isQuotientMap_mk _
    rw [hq.continuous_iff]
    exact Complex.continuous_ofReal.comp (gPow_continuous ha)⟩

/-- Exact Fourier coefficients of `gPowCircle ha` on `AddCircle (2 * π)`:
`fourierCoeff (gPowCircle ha) k = IA a * rSeq (a / 2) k.natAbs`. -/
theorem fourierCoeff_gPowCircle {a : ℝ} (ha : 0 < a) (k : ℤ) :
    fourierCoeff (gPowCircle ha) k = ((IA a * rSeq (a / 2) k.natAbs : ℝ) : ℂ) := by
  rw [fourierCoeff_eq_intervalIntegral _ k (-π)]
  have hlim : -π + 2 * π = π := by ring
  rw [hlim]
  have hint_eq : ∫ x in (-π)..π, (fourier (-k)) (x : AddCircle (2 * π)) • (gPowCircle ha) (x : AddCircle (2 * π)) =
      ((∫ x in (-π)..π, gPow a x * Real.cos ((k.natAbs : ℝ) * x) : ℝ) : ℂ) := by
    have hfun : ∀ x : ℝ, (fourier (-k)) (x : AddCircle (2 * π)) • (gPowCircle ha) (x : AddCircle (2 * π)) =
        ((gPow a x * Real.cos ((k.natAbs : ℝ) * x) : ℝ) : ℂ) +
        ((-gPow a x * Real.sin ((k : ℝ) * x) : ℝ) : ℂ) * Complex.I := fun x => by
      rw [smul_eq_mul, fourier_coe_apply]
      have harg : 2 * ↑π * Complex.I * ↑(-k) * ↑x / ↑(2 * π) = ((-(k : ℝ) * x : ℝ) : ℂ) * Complex.I := by
        have hpi : (2 * π : ℂ) ≠ 0 := by exact_mod_cast (show (2 * π : ℝ) ≠ 0 by positivity)
        push_cast; field_simp [hpi]
      rw [harg, Complex.exp_mul_I]
      have hval : (gPowCircle ha) (x : AddCircle (2 * π)) = ((gPow a x : ℝ) : ℂ) := rfl
      rw [hval]
      have hcos : Real.cos (-(k : ℝ) * x) = Real.cos ((k.natAbs : ℝ) * x) := by
        rw [neg_mul, Real.cos_neg, cos_int_eq_natAbs]
      have hsin : Real.sin (-(k : ℝ) * x) = -Real.sin ((k : ℝ) * x) := by rw [neg_mul, Real.sin_neg]
      rw [← Complex.ofReal_cos, ← Complex.ofReal_sin, hcos, hsin]
      push_cast; ring
    simp_rw [hfun]
    have hc : IntervalIntegrable (fun x : ℝ => ((gPow a x * Real.cos ((k.natAbs : ℝ) * x) : ℝ) : ℂ)) volume (-π) π :=
      (Complex.continuous_ofReal.comp ((gPow_continuous ha).mul (Real.continuous_cos.comp (continuous_const.mul continuous_id)))).intervalIntegrable _ _
    have hs : IntervalIntegrable (fun x : ℝ => ((-gPow a x * Real.sin ((k : ℝ) * x) : ℝ) : ℂ)) volume (-π) π :=
      (Complex.continuous_ofReal.comp (((gPow_continuous ha).neg).mul (Real.continuous_sin.comp (continuous_const.mul continuous_id)))).intervalIntegrable _ _
    rw [intervalIntegral.integral_add hc (hs.mul_const _)]
    rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_ofReal, intervalIntegral.integral_ofReal]
    have hodd : ∫ x in (-π)..π, -gPow a x * Real.sin ((k : ℝ) * x) = 0 := by
      have h := intervalIntegral.integral_comp_neg (f := fun x => -gPow a x * Real.sin ((k : ℝ) * x)) (a := -π) (b := π)
      simp only [neg_neg, gPow_even, mul_neg, Real.sin_neg, mul_neg, neg_neg] at h
      have hneg : ∫ x in (-π)..π, -(-gPow a x * Real.sin ((k : ℝ) * x)) =
          -(∫ x in (-π)..π, -gPow a x * Real.sin ((k : ℝ) * x)) := intervalIntegral.integral_neg
      have heq : ∫ x in (-π)..π, gPow a x * Real.sin ((k : ℝ) * x) =
          ∫ x in (-π)..π, -(-gPow a x * Real.sin ((k : ℝ) * x)) := by congr 1; funext x; ring
      linarith
    rw [hodd]; simp
  rw [hint_eq]
  -- Reduce `∫_{-π}^π gPow a x * cos(m x) dx` to `2π * cInt a m`
  have hreal : (1 / (2 * π)) * ∫ x in (-π)..π, gPow a x * Real.cos ((k.natAbs : ℝ) * x) = cInt a k.natAbs := by
    have hcongr : ∫ x in (-π)..π, gPow a x * Real.cos ((k.natAbs : ℝ) * x) =
        ∫ x in (-π)..π, (2 * Real.cos (x / 2)) ^ a * Real.cos ((k.natAbs : ℝ) * x) :=
      intervalIntegral.integral_congr fun x hx => by
        rw [Set.uIcc_of_le (by linarith [Real.pi_pos])] at hx; rw [gPow_eq_two_cos hx]
    rw [hcongr]
    have hev : ∫ x in (-π)..π, (2 * Real.cos (x / 2)) ^ a * Real.cos ((k.natAbs : ℝ) * x) =
        2 * ∫ x in (0 : ℝ)..π, (2 * Real.cos (x / 2)) ^ a * Real.cos ((k.natAbs : ℝ) * x) := by
      have hi : ∀ u v, -π ≤ u → v ≤ π → IntervalIntegrable (fun x => (2 * Real.cos (x / 2)) ^ a * Real.cos ((k.natAbs : ℝ) * x)) volume u v :=
        fun u v _ _ => (((continuous_const.mul (Real.continuous_cos.comp (continuous_id.div_const 2))).rpow_const
          fun _ => Or.inr ha.le).mul (Real.continuous_cos.comp (continuous_const.mul continuous_id))).intervalIntegrable _ _
      rw [← intervalIntegral.integral_add_adjacent_intervals (hi (-π) 0 le_rfl Real.pi_pos.le) (hi 0 π (by linarith [Real.pi_pos]) le_rfl)]
      have hneg := intervalIntegral.integral_comp_neg (f := fun x => (2 * Real.cos (x / 2)) ^ a * Real.cos ((k.natAbs : ℝ) * x)) (a := 0) (b := π)
      simp only [neg_zero, neg_div, mul_neg, Real.cos_neg] at hneg
      linarith
    rw [hev]
    have hsub := intervalIntegral.integral_comp_mul_left
      (f := fun u => (2 * Real.cos u) ^ a * Real.cos (2 * (k.natAbs : ℝ) * u)) (a := (0 : ℝ)) (b := π) (c := (1 / 2 : ℝ)) (by norm_num)
    simp only [mul_zero, one_div, inv_inv, smul_eq_mul] at hsub
    have heq2 : (fun x => (2 * Real.cos (x / 2)) ^ a * Real.cos ((k.natAbs : ℝ) * x)) =
        fun x => (2 * Real.cos (2⁻¹ * x)) ^ a * Real.cos (2 * (k.natAbs : ℝ) * (2⁻¹ * x)) := by
      funext x
      have e1 : x / 2 = 2⁻¹ * x := by ring
      have e2 : (k.natAbs : ℝ) * x = 2 * (k.natAbs : ℝ) * (2⁻¹ * x) := by ring
      rw [e1, e2]
    rw [heq2, hsub, show (2⁻¹ * π : ℝ) = π / 2 by ring, cInt]
    field_simp [Real.pi_pos.ne']
  rw [Complex.real_smul, ← Complex.ofReal_mul, hreal, cInt_eq_IA_mul_rSeq ha]

theorem summable_fourierCoeff_gPow {a : ℝ} (ha0 : 0 < a) (ha2 : a < 2) :
    Summable (fourierCoeff (gPowCircle ha0)) := by
  have hr : Summable (rSeq (a / 2)) := summable_rSeq (by linarith) (by linarith)
  have h1 : Summable (fun k : ℤ => ((IA a * rSeq (a / 2) k.natAbs : ℝ) : ℂ)) := by
    rw [summable_int_iff_summable_nat_and_neg]
    constructor
    · simpa [Int.natAbs_natCast] using (Complex.ofRealCLM.summable (hr.mul_left (IA a)))
    · simpa [Int.natAbs_neg, Int.natAbs_natCast] using (Complex.ofRealCLM.summable (hr.mul_left (IA a)))
  convert h1 using 1
  funext k
  exact fourierCoeff_gPowCircle ha0 k

/-- **Uniform pointwise Fourier series of `|1 + e^(i x)|^a`** for `0 < a < 2`:
`gPow a x = IA a * (1 + 2 * ∑' j, rSeq (a / 2) (j + 1) * cos ((j + 1) * x))`. -/
theorem gPow_eq_fourier_tsum {a : ℝ} (ha0 : 0 < a) (ha2 : a < 2) (x : ℝ) :
    gPow a x = IA a * (1 + 2 * ∑' j : ℕ, rSeq (a / 2) (j + 1) * Real.cos (((j + 1 : ℕ) : ℝ) * x)) := by
  have hsum := hasSum_fourier_series_of_summable (summable_fourierCoeff_gPow ha0 ha2)
  have hpt : HasSum (fun k : ℤ => fourierCoeff (gPowCircle ha0) k * fourier k (x : AddCircle (2 * π)))
      ((gPowCircle ha0) (x : AddCircle (2 * π))) := by
    simpa [smul_eq_mul] using (ContinuousMap.evalCLM ℂ (x : AddCircle (2 * π))).hasSum hsum
  have hre : HasSum (fun k : ℤ => (fourierCoeff (gPowCircle ha0) k * fourier k (x : AddCircle (2 * π))).re) (gPow a x) := by
    have h := Complex.reCLM.hasSum hpt
    have hv : Complex.reCLM ((gPowCircle ha0) (x : AddCircle (2 * π))) = gPow a x := by
      change (((gPow a x : ℝ) : ℂ)).re = gPow a x; exact Complex.ofReal_re _
    rw [hv] at h
    exact h
  have hterm : ∀ k : ℤ,
      (fourierCoeff (gPowCircle ha0) k * fourier k (x : AddCircle (2 * π))).re =
      IA a * rSeq (a / 2) k.natAbs * Real.cos ((k.natAbs : ℝ) * x) := fun k => by
    rw [fourierCoeff_gPowCircle ha0 k, fourier_coe_apply]
    have harg : 2 * ↑π * Complex.I * ↑k * ↑x / ↑(2 * π) = (((k : ℝ) * x : ℝ) : ℂ) * Complex.I := by
      have hpi : (2 * π : ℂ) ≠ 0 := by exact_mod_cast (show (2 * π : ℝ) ≠ 0 by positivity)
      push_cast; field_simp [hpi]
    rw [harg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.add_re,
      Complex.I_re, Complex.I_im, mul_zero, sub_zero, add_zero, zero_mul]
    rw [cos_int_eq_natAbs]
  simp_rw [hterm] at hre
  have hts : (∑' k : ℤ, IA a * rSeq (a / 2) k.natAbs * Real.cos ((k.natAbs : ℝ) * x)) = gPow a x := hre.tsum_eq
  rw [← hts]
  have hs_nat : Summable (fun j : ℕ => IA a * rSeq (a / 2) j * Real.cos ((j : ℝ) * x)) := by
    refine Summable.of_norm ?_
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun j => ?_)
      ((summable_rSeq (b := a / 2) (by linarith) (by linarith)).abs.mul_left (IA a))
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (IA_pos ha0)]
    calc IA a * |rSeq (a / 2) j| * |Real.cos ((j : ℝ) * x)|
        ≤ IA a * |rSeq (a / 2) j| * 1 :=
          mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (mul_nonneg (IA_pos ha0).le (abs_nonneg _))
      _ = IA a * |rSeq (a / 2) j| := mul_one _
  rw [tsum_int_natAbs (f := fun j => IA a * rSeq (a / 2) j * Real.cos ((j : ℝ) * x)) hs_nat]
  have hr0 : rSeq (a / 2) 0 = 1 := rfl
  simp only [hr0, mul_one, Nat.cast_zero, zero_mul, Real.cos_zero]
  have h1 : (∑' j : ℕ, IA a * rSeq (a / 2) (j + 1) * Real.cos (((j + 1 : ℕ) : ℝ) * x)) =
      IA a * ∑' j : ℕ, rSeq (a / 2) (j + 1) * Real.cos (((j + 1 : ℕ) : ℝ) * x) := by
    rw [← tsum_mul_left]; refine tsum_congr fun j => by ring
  rw [h1]; ring

/-- **Zero-Gamma Master Identity**: `2^a = IA a * (1 + 2 * ∑' j, rSeq (a/2) (j+1))`! -/
theorem two_rpow_eq_IA_mul_S {a : ℝ} (ha0 : 0 < a) (ha2 : a < 2) :
    (2 : ℝ) ^ a = IA a * (1 + 2 * ∑' j : ℕ, rSeq (a / 2) (j + 1)) := by
  have h := gPow_eq_fourier_tsum ha0 ha2 0
  have hg0 : gPow a 0 = (2 : ℝ) ^ a := by
    rw [gPow_eq_two_cos ⟨by linarith [Real.pi_pos], Real.pi_pos.le⟩]; simp
  rw [hg0] at h
  simpa [mul_zero, Real.cos_zero] using h

/-- **Exact `C(a)` Formula**: `CA a = a - log_2 (1 + 2 * ∑' j, rSeq (a/2) (j+1))`! -/
theorem CA_eq_sub_logb_S {a : ℝ} (ha0 : 0 < a) (ha2 : a < 2) :
    CA a = a - Real.logb 2 (1 + 2 * ∑' j : ℕ, rSeq (a / 2) (j + 1)) := by
  have hI := IA_pos ha0
  have hmul := two_rpow_eq_IA_mul_S ha0 ha2
  have hS : 0 < 1 + 2 * ∑' j : ℕ, rSeq (a / 2) (j + 1) := by
    have h2 : (0 : ℝ) < (2 : ℝ) ^ a := Real.rpow_pos_of_pos (by norm_num) a
    nlinarith
  have hIA_eq : IA a = (2 : ℝ) ^ a / (1 + 2 * ∑' j : ℕ, rSeq (a / 2) (j + 1)) :=
    eq_div_of_mul_eq hS.ne' hmul.symm
  unfold CA
  rw [hIA_eq, Real.logb_div (Real.rpow_pos_of_pos (by norm_num) a).ne' hS.ne',
    Real.logb_rpow (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1)]

/-- **Exact L1 Fourier norm**: `2 * ∑' j, |rSeq (a / 2) (j + 1)| = 1` (evaluation at `x = π`). -/
theorem two_mul_tsum_abs_rSeq {a : ℝ} (ha0 : 0 < a) (ha2 : a < 2) :
    2 * ∑' j : ℕ, |rSeq (a / 2) (j + 1)| = 1 := by
  have h := gPow_eq_fourier_tsum ha0 ha2 π
  have hgpi : gPow a π = 0 := by
    rw [gPow_eq_two_cos ⟨by linarith [Real.pi_pos], le_rfl⟩, Real.cos_pi_div_two, mul_zero,
      Real.zero_rpow ha0.ne']
  rw [hgpi] at h
  have hcos : ∀ j : ℕ, rSeq (a / 2) (j + 1) * Real.cos (((j + 1 : ℕ) : ℝ) * π) = -|rSeq (a / 2) (j + 1)| := fun j => by
    rw [Real.cos_nat_mul_pi, abs_rSeq_succ (by linarith) (by linarith), rSeq_succ_eq_alt, pow_succ]
    have hsq : (-1 : ℝ) ^ j * (-1 : ℝ) ^ j = 1 := by rw [← mul_pow]; norm_num
    linear_combination uSeq (a / 2) j * (-hsq)
  simp_rw [hcos, tsum_neg] at h
  have hzero : 1 + 2 * -∑' j : ℕ, |rSeq (a / 2) (j + 1)| = 0 :=
    (mul_eq_zero.mp h.symm).resolve_left (IA_pos ha0).ne'
  linarith

/-- **Parseval Identity** (via `tsum_sq_fourierCoeff`):
`IA a / (IA (a / 2)) ^ 2 = 1 + 2 * ∑' j, (rSeq (a / 4) (j + 1)) ^ 2`. -/
theorem parseval_IA {a : ℝ} (ha0 : 0 < a) (ha2 : a < 2) :
    IA a / (IA (a / 2)) ^ 2 = 1 + 2 * ∑' j : ℕ, (rSeq (a / 4) (j + 1)) ^ 2 := by
  have ha2_pos : 0 < a / 2 := by linarith
  have : Fact ((1 : ENNReal) ≤ 2) := ⟨by norm_num⟩
  let fC : C(AddCircle (2 * π), ℂ) := gPowCircle ha2_pos
  let fLp : MeasureTheory.Lp ℂ 2 (AddCircle.haarAddCircle (T := 2 * π)) :=
    ContinuousMap.toLp (p := 2) (μ := AddCircle.haarAddCircle) ℂ fC
  have hpar := tsum_sq_fourierCoeff fLp
  have hae : (fLp : AddCircle (2 * π) → ℂ) =ᵐ[AddCircle.haarAddCircle] fC :=
    ContinuousMap.coeFn_toLp (p := 2) (μ := AddCircle.haarAddCircle) (𝕜 := ℂ) fC
  have hfc_eq : ∀ k : ℤ, fourierCoeff (fLp : AddCircle (2 * π) → ℂ) k = fourierCoeff fC k := fun k =>
    congrFun (fourierCoeff_congr_ae hae) k
  have hrhs : ∫ t : AddCircle (2 * π), ‖(fLp : AddCircle (2 * π) → ℂ) t‖ ^ 2 ∂AddCircle.haarAddCircle = IA a := by
    rw [integral_congr_ae (hae.mono fun t ht => by rw [ht])]
    have hvol : (MeasureTheory.volume : Measure (AddCircle (2 * π))) =
        ENNReal.ofReal (2 * π) • AddCircle.haarAddCircle := AddCircle.volume_eq_smul_haarAddCircle
    have hpre := AddCircle.intervalIntegral_preimage (2 * π) (-π) (fun t => ‖fC t‖ ^ 2)
    rw [hvol, integral_smul_measure, ENNReal.toReal_ofReal (by positivity), smul_eq_mul] at hpre
    have hlim : -π + 2 * π = π := by ring
    rw [hlim] at hpre
    have hsq : ∀ x : ℝ, ‖fC (x : AddCircle (2 * π))‖ ^ 2 = gPow a x := fun x => by
      change ‖((gPow (a / 2) x : ℝ) : ℂ)‖ ^ 2 = gPow a x
      unfold gPow
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),
        ← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]
      congr 1; ring
    simp_rw [hsq] at hpre
    unfold IA
    have hpi : (2 * π : ℝ) ≠ 0 := by positivity
    field_simp [hpi] at hpre ⊢; linarith
  have hlhs : (∑' k : ℤ, ‖fourierCoeff (fLp : AddCircle (2 * π) → ℂ) k‖ ^ 2) =
      (IA (a / 2)) ^ 2 * (1 + 2 * ∑' j : ℕ, (rSeq (a / 4) (j + 1)) ^ 2) := by
    simp_rw [hfc_eq, fC, fourierCoeff_gPowCircle ha2_pos]
    have hnorm : ∀ k : ℤ, ‖((IA (a / 2) * rSeq ((a / 2) / 2) k.natAbs : ℝ) : ℂ)‖ ^ 2 =
        (IA (a / 2)) ^ 2 * (rSeq (a / 4) k.natAbs) ^ 2 := fun k => by
      rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_pow, show (a / 2) / 2 = a / 4 by ring]
    simp_rw [hnorm]
    have hs_sq : Summable (fun j : ℕ => (IA (a / 2)) ^ 2 * (rSeq (a / 4) j) ^ 2) := by
      have hr := (summable_rSeq (b := a / 4) (by linarith) (by linarith)).abs
      have hbd : ∀ j, 0 ≤ (rSeq (a / 4) j) ^ 2 ∧ (rSeq (a / 4) j) ^ 2 ≤ |rSeq (a / 4) j| := fun j => by
        refine ⟨sq_nonneg _, ?_⟩
        have hle1 : |rSeq (a / 4) j| ≤ 1 := by
          cases j with
          | zero => simp [rSeq]
          | succ m =>
            rw [abs_rSeq_succ (by linarith) (by linarith)]
            calc uSeq (a / 4) m ≤ uSeq (a / 4) 0 := iterDelta_uSeq_antitone (by linarith) (by linarith) 0 (Nat.zero_le m)
              _ = (a / 4) / (a / 4 + 1) := rfl
              _ ≤ 1 := by rw [div_le_one (by linarith)]; linarith
        nlinarith [sq_abs (rSeq (a / 4) j), abs_nonneg (rSeq (a / 4) j)]
      exact (Summable.of_nonneg_of_le (fun j => (hbd j).1) (fun j => (hbd j).2) hr).mul_left _
    rw [tsum_int_natAbs (f := fun j => (IA (a / 2)) ^ 2 * (rSeq (a / 4) j) ^ 2) hs_sq]
    have hr0 : rSeq (a / 4) 0 = 1 := rfl
    simp only [hr0, one_pow, mul_one, tsum_mul_left]
    ring
  rw [hlhs, hrhs] at hpar
  exact (eq_div_of_mul_eq (pow_ne_zero 2 (IA_pos ha2_pos).ne') (by rw [mul_comm]; exact hpar)).symm

end SS.Fast.Harmonic

import Submission.Fast.Harmonic.Cert
import Submission.Fast.Det.Cexp
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic

/-!
# Harmonic Score Family, Shifted `Q`-Grid Moments & Moment Bound (`Harmonic/Score.lean`)

Formalizes Liu §2 (adapted to the power-of-2 phase modulus `Q = Qmod n = 2^(4*(Nat.log2 n + 1))`
and power-of-2 damping `epsDen n = 2^(Nat.log2 n / 100 + 1)`):

1. Truncated Fourier score `cFun n x`, `fFun n x = 1 + cFun n x`, `vFun n`, `ZFun n = 1 + vFun n`,
   `LcFun n ≤ 1 / (1 + epsR n)`.
2. Elementary zero-integral tail decay `2 * ∑' j, |rHs (n + j + 1)| ≤ 9 * (n + 1)^(-α/2) ≤ epsR n`,
   giving `fFun n x ≥ f_*(x) / (1 + epsR n)`, `fFun n x ≥ epsR n / (1 + epsR n) > 0`,
   `ZFun n ≤ IA αR3 / (IA (αR3/2))^2`, and `vLoR3 < vFun n < vHiR3` eventually.
3. Exact shifted `Q`-grid orthogonality (`2 * n < Q`):
   `gridAvg Q (cFun n) θ = 0`, `gridAvg Q (cFun n ^ 2) θ = vFun n`,
   `gridAvg Q (fFun n ^ 2 / ZFun n) θ = 1`.
4. `α`-Hölder continuity of `gPow αR3` and grid discrepancy `gridAvg Q (gPow αR3) θ ≤ IA αR3 + (2π/Q)^αR3`.
5. Coordinatewise factorization over `φ : Fin n → ZMod (Qmod n)`:
   - `avg_two_rpow_lam`: `E_φ[2^{λ(k)}] = 1`
   - `avg_J_sq_mul_two_neg_gamma_lam`: Liu eq. (1) moment bound
   - `avg_Hs_sq`: `E_φ[H_s(k)^2] = C(n, s) * v_n^s = VsFun n s`
   - `SPhi_eq_avg_J`: character orthogonality `S(φ) = (1 / P) * ∑_{k < P} J(k)`.
-/

open Finset Real Complex Filter Topology MeasureTheory SS.Fast.Det

namespace SS.Fast.Harmonic

/-! ## 1. Damping `epsR n`, Phase Modulus `Qmod n`, and Truncated Score `cFun`, `fFun` -/

/-- Power-of-2 damping denominator `epsDen n = 2^(Nat.log2 n / 100 + 1) ∈ [n^(1/100), 2 n^(1/100)]`. -/
def epsDen (n : ℕ) : ℕ := 2 ^ (Nat.log2 n / 100 + 1)

/-- Damping parameter `ε_n = 1 / epsDen n`. -/
noncomputable def epsR (n : ℕ) : ℝ := 1 / (epsDen n : ℝ)

/-- Power-of-2 phase modulus `Qmod n = 2^(4 * (Nat.log2 n + 1)) > n^4`. -/
def Qmod (n : ℕ) : ℕ := 2 ^ (4 * (Nat.log2 n + 1))

instance instNeZeroQmod (n : ℕ) : NeZero (Qmod n) := ⟨Nat.pos_iff_ne_zero.mp (Nat.two_pow_pos _)⟩

theorem epsDen_pos (n : ℕ) : 0 < epsDen n := Nat.two_pow_pos _

theorem epsR_pos (n : ℕ) : 0 < epsR n := div_pos one_pos (by exact_mod_cast epsDen_pos n)

theorem epsR_le_half (n : ℕ) : epsR n ≤ 1 / 2 := by
  unfold epsR epsDen
  have h : (2 : ℕ) ≤ 2 ^ (Nat.log2 n / 100 + 1) := by
    simpa using Nat.pow_le_pow_right (by norm_num : 0 < 2) (Nat.le_add_left 1 (Nat.log2 n / 100))
  exact one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast h)

theorem two_mul_lt_Qmod {n : ℕ} (hn : 1 ≤ n) : 2 * n < Qmod n := by
  unfold Qmod
  have hlt : n < 2 ^ (Nat.log2 n + 1) := Nat.lt_log2_self
  have h1 : 2 ^ (Nat.log2 n + 1) ≥ 2 := by
    simpa using Nat.pow_le_pow_right (by norm_num : 0 < 2) (Nat.succ_pos _)
  have hpow : 2 ^ (4 * (Nat.log2 n + 1)) = (2 ^ (Nat.log2 n + 1)) ^ 4 := by rw [← pow_mul, mul_comm]
  rw [hpow]
  have hsq : 2 * 2 ^ (Nat.log2 n + 1) ≤ (2 ^ (Nat.log2 n + 1)) ^ 4 := by
    have : (2 ^ (Nat.log2 n + 1)) ^ 3 ≥ 2 ^ 3 := Nat.pow_le_pow_left h1 3
    nlinarith
  omega

theorem pow_four_lt_Qmod {n : ℕ} : n ^ 4 < Qmod n := by
  unfold Qmod
  have hlt : n < 2 ^ (Nat.log2 n + 1) := Nat.lt_log2_self
  have hpow : 2 ^ (4 * (Nat.log2 n + 1)) = (2 ^ (Nat.log2 n + 1)) ^ 4 := by rw [← pow_mul, mul_comm]
  rw [hpow]
  exact Nat.pow_lt_pow_left hlt (by norm_num)

theorem epsDen_le_two_mul_rpow {n : ℕ} (hn : 1 ≤ n) :
    (epsDen n : ℝ) ≤ 2 * (n : ℝ) ^ (1 / 100 : ℝ) := by
  unfold epsDen
  have hlog : (2 : ℝ) ^ (Nat.log2 n) ≤ (n : ℝ) := by
    exact_mod_cast Nat.log2_self_le (by omega : n ≠ 0)
  have hdiv : ((Nat.log2 n / 100 : ℕ) : ℝ) ≤ (Nat.log2 n : ℝ) / 100 := by
    rw [le_div_iff₀ (by norm_num)]; exact_mod_cast Nat.div_mul_le_self (Nat.log2 n) 100
  rw [pow_succ', Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow, Nat.cast_ofNat]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  calc (2 : ℝ) ^ (Nat.log2 n / 100)
      = (2 : ℝ) ^ ((Nat.log2 n / 100 : ℕ) : ℝ) := (Real.rpow_natCast 2 _).symm
    _ ≤ (2 : ℝ) ^ ((Nat.log2 n : ℝ) / 100) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hdiv
    _ = ((2 : ℝ) ^ (Nat.log2 n : ℝ)) ^ (1 / 100 : ℝ) := by
        rw [← Real.rpow_mul (by norm_num)]; ring_nf
    _ = ((2 : ℝ) ^ (Nat.log2 n)) ^ (1 / 100 : ℝ) := by rw [Real.rpow_natCast]
    _ ≤ (n : ℝ) ^ (1 / 100 : ℝ) := Real.rpow_le_rpow (by positivity) hlog (by norm_num)

theorem tendsto_epsR : Tendsto epsR atTop (𝓝 0) := by
  have hden : Tendsto (fun n : ℕ => (epsDen n : ℝ)) atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro B
    obtain ⟨M, hM⟩ := exists_nat_gt B
    refine ⟨2 ^ (100 * M), fun n hn => ?_⟩
    have hlog : 100 * M ≤ Nat.log2 n := by
      rw [Nat.le_log2 (by have := Nat.two_pow_pos (100 * M); omega)]; exact hn
    have hdiv : M ≤ Nat.log2 n / 100 := by omega
    have hpow : M ≤ epsDen n := by
      unfold epsDen
      calc M ≤ Nat.log2 n / 100 + 1 := by omega
        _ ≤ 2 ^ (Nat.log2 n / 100 + 1) := Nat.lt_two_pow_self.le
    exact hM.le.trans (by exact_mod_cast hpow)
  convert tendsto_inv_atTop_zero.comp hden using 1
  funext n; simp [epsR]

/-- Harmonic Fourier ratio `r_j = rSeq (αR3 / 4) j`. -/
noncomputable def rHs (j : ℕ) : ℝ := rSeq (αR3 / 4) j

/-- Truncated cosine score `c_n(x) = (2 / (1 + ε_n)) * ∑_{j=1}^n r_j cos(j x)`. -/
noncomputable def cFun (n : ℕ) (x : ℝ) : ℝ :=
  (2 / (1 + epsR n)) * ∑ j ∈ range n, rHs (j + 1) * Real.cos (((j + 1 : ℕ) : ℝ) * x)

/-- Positive shifted score `f_n(x) = 1 + c_n(x)`. -/
noncomputable def fFun (n : ℕ) (x : ℝ) : ℝ := 1 + cFun n x

/-- Exact `L^2` variance `v_n = (2 / (1 + ε_n)^2) * ∑_{j=1}^n r_j^2`. -/
noncomputable def vFun (n : ℕ) : ℝ :=
  (2 / (1 + epsR n) ^ 2) * ∑ j ∈ range n, (rHs (j + 1)) ^ 2

/-- Normalization `Z_n = 1 + v_n`. -/
noncomputable def ZFun (n : ℕ) : ℝ := 1 + vFun n

/-- Fourier `L^1` coefficient norm `L_c = (2 / (1 + ε_n)) * ∑_{j=1}^n |r_j|`. -/
noncomputable def LcFun (n : ℕ) : ℝ :=
  (2 / (1 + epsR n)) * ∑ j ∈ range n, |rHs (j + 1)|

/-- Variance of degree-`s` elementary symmetric polynomial `V_s = C(n, s) * v_n^s`. -/
noncomputable def VsFun (n s : ℕ) : ℝ := (n.choose s : ℝ) * (vFun n) ^ s

theorem vFun_nonneg (n : ℕ) : 0 ≤ vFun n := by
  unfold vFun; exact mul_nonneg (by positivity) (sum_nonneg fun _ _ => sq_nonneg _)

theorem ZFun_pos (n : ℕ) : 0 < ZFun n := by
  unfold ZFun; linarith [vFun_nonneg n]

theorem LcFun_nonneg (n : ℕ) : 0 ≤ LcFun n := by
  unfold LcFun
  have h1 : 0 < 1 + epsR n := by linarith [epsR_pos n]
  exact mul_nonneg (div_nonneg (by norm_num) h1.le) (sum_nonneg fun _ _ => abs_nonneg _)

theorem LcFun_le (n : ℕ) : LcFun n ≤ 1 / (1 + epsR n) := by
  have h1 : 2 * ∑' j : ℕ, |rHs (j + 1)| = 1 := by
    have h := two_mul_tsum_abs_rSeq (a := αR3 / 2) (by unfold αR3; norm_num) (by unfold αR3; norm_num)
    simpa only [rHs, show (αR3 / 2) / 2 = αR3 / 4 by ring] using h
  have hs : Summable (fun j : ℕ => |rHs (j + 1)|) :=
    ((summable_nat_add_iff 1).mpr (summable_rSeq (b := αR3 / 4) (by unfold αR3; norm_num) (by unfold αR3; norm_num))).abs
  have hsum_le : ∑ j ∈ range n, |rHs (j + 1)| ≤ ∑' j : ℕ, |rHs (j + 1)| :=
    hs.sum_le_tsum (range n) (fun _ _ => abs_nonneg _)
  have hpos : 0 < 1 + epsR n := by linarith [epsR_pos n]
  unfold LcFun
  calc (2 / (1 + epsR n)) * ∑ j ∈ range n, |rHs (j + 1)|
      = (2 * ∑ j ∈ range n, |rHs (j + 1)|) / (1 + epsR n) := by ring
    _ ≤ (2 * ∑' j : ℕ, |rHs (j + 1)|) / (1 + epsR n) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsum_le (by norm_num)) hpos.le
    _ = 1 / (1 + epsR n) := by rw [h1]

theorem abs_cFun_le_LcFun (n : ℕ) (x : ℝ) : |cFun n x| ≤ LcFun n := by
  unfold cFun LcFun
  have hpos : 0 < 2 / (1 + epsR n) := div_pos (by norm_num) (by linarith [epsR_pos n])
  rw [abs_mul, abs_of_pos hpos]
  refine mul_le_mul_of_nonneg_left ?_ hpos.le
  calc |∑ j ∈ range n, rHs (j + 1) * Real.cos (((j + 1 : ℕ) : ℝ) * x)|
      ≤ ∑ j ∈ range n, |rHs (j + 1) * Real.cos (((j + 1 : ℕ) : ℝ) * x)| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ j ∈ range n, |rHs (j + 1)| := sum_le_sum fun j _ => by
        rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)

theorem abs_cFun_le (n : ℕ) (x : ℝ) : |cFun n x| ≤ 1 / (1 + epsR n) :=
  (abs_cFun_le_LcFun n x).trans (LcFun_le n)

theorem abs_rHs_succ_le_one (j : ℕ) : |rHs (j + 1)| ≤ 1 := by
  unfold rHs
  have hb0 : 0 < αR3 / 4 := by unfold αR3; norm_num
  have hb1 : αR3 / 4 < 1 := by unfold αR3; norm_num
  rw [abs_rSeq_succ hb0 hb1]
  calc uSeq (αR3 / 4) j ≤ uSeq (αR3 / 4) 0 := iterDelta_uSeq_antitone hb0 hb1 0 (Nat.zero_le j)
    _ = (αR3 / 4) / (αR3 / 4 + 1) := rfl
    _ ≤ 1 := by rw [div_le_one (by linarith)]; linarith

theorem vFun_le_LcFun (n : ℕ) : vFun n ≤ LcFun n := by
  unfold vFun LcFun
  have he : 1 ≤ 1 + epsR n := by linarith [epsR_pos n]
  have hcoef : 2 / (1 + epsR n) ^ 2 ≤ 2 / (1 + epsR n) := by
    refine div_le_div_of_nonneg_left (by norm_num) (by linarith) ?_
    nlinarith
  have hsum : ∑ j ∈ range n, (rHs (j + 1)) ^ 2 ≤ ∑ j ∈ range n, |rHs (j + 1)| :=
    sum_le_sum fun j _ => by
      have h1 := abs_rHs_succ_le_one j
      nlinarith [sq_abs (rHs (j + 1)), abs_nonneg (rHs (j + 1))]
  exact mul_le_mul hcoef hsum (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)

theorem ZFun_le_parseval (n : ℕ) : ZFun n ≤ IA αR3 / (IA (αR3 / 2)) ^ 2 := by
  rw [parseval_IA (a := αR3) (by unfold αR3; norm_num) (by unfold αR3; norm_num)]
  unfold ZFun vFun
  have h1 : (1 : ℝ) ≤ (1 + epsR n) ^ 2 := by nlinarith [epsR_pos n]
  have hcoef : 2 / (1 + epsR n) ^ 2 ≤ 2 := by rw [div_le_iff₀ (by positivity)]; linarith
  have hs : Summable (fun j : ℕ => (rHs (j + 1)) ^ 2) := by
    have hr := ((summable_nat_add_iff 1).mpr (summable_rSeq (b := αR3 / 4) (by unfold αR3; norm_num) (by unfold αR3; norm_num))).abs
    refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun j => ?_) hr
    have hle := abs_rHs_succ_le_one j
    unfold rHs at hle ⊢
    nlinarith [sq_abs (rSeq (αR3 / 4) (j + 1)), abs_nonneg (rSeq (αR3 / 4) (j + 1))]
  have hsum_le : ∑ j ∈ range n, (rHs (j + 1)) ^ 2 ≤ ∑' j : ℕ, (rHs (j + 1)) ^ 2 :=
    hs.sum_le_tsum (range n) (fun _ _ => sq_nonneg _)
  have hmul : (2 / (1 + epsR n) ^ 2) * ∑ j ∈ range n, (rHs (j + 1)) ^ 2 ≤
      2 * ∑' j : ℕ, (rHs (j + 1)) ^ 2 :=
    mul_le_mul hcoef hsum_le (sum_nonneg fun _ _ => sq_nonneg _) (by norm_num)
  simpa only [rHs] using add_le_add (le_rfl : (1 : ℝ) ≤ 1) hmul

/-! ## 2. Zero-Integral Tail Bound, Lower Bounds on `fFun`, and Convergence of `vFun` -/

/-- Elementary MVT telescoping upper bound on the `p`-series tail:
for `0 < p`, `∑' j, (n + j + 2)^(-(1 + p)) ≤ (n + 1)^(-p) / p`. -/
private lemma tsum_rpow_tail_le {p : ℝ} (hp : 0 < p) (n : ℕ) :
    ∑' j : ℕ, ((n + j : ℝ) + 2) ^ (-(1 + p)) ≤ ((n : ℝ) + 1) ^ (-p) / p := by
  have hstep : ∀ m : ℕ, ((m : ℝ) + 2) ^ (-(1 + p)) ≤
      (((m : ℝ) + 1) ^ (-p) - ((m : ℝ) + 2) ^ (-p)) / p := fun m => by
    have hlt : (m : ℝ) + 1 < (m : ℝ) + 2 := by linarith
    have hcont : ContinuousOn (fun t : ℝ => -(t ^ (-p))) (Set.Icc ((m : ℝ) + 1) ((m : ℝ) + 2)) :=
      (ContinuousOn.rpow_const continuousOn_id fun t ht => Or.inl (by dsimp only [id_eq]; linarith [ht.1])).neg
    have hderiv : ∀ t ∈ Set.Ioo ((m : ℝ) + 1) ((m : ℝ) + 2),
        HasDerivAt (fun x : ℝ => -(x ^ (-p))) (p * t ^ (-(1 + p))) t := fun t ht => by
      have ht0 : 0 < t := by linarith [ht.1]
      have hd := Real.hasDerivAt_rpow_const (p := -p) (Or.inl ht0.ne')
      convert hd.neg using 1
      have hexp : -p - 1 = -(1 + p) := by ring
      rw [hexp]; ring
    obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ => -(t ^ (-p))) _ hlt hcont hderiv
    have hsub : ((m : ℝ) + 2) - ((m : ℝ) + 1) = 1 := by ring
    rw [hsub, div_one] at hslope
    have hmono : ((m : ℝ) + 2) ^ (-(1 + p)) ≤ ξ ^ (-(1 + p)) :=
      Real.rpow_le_rpow_of_nonpos (by linarith [hξ.1]) hξ.2.le (by linarith)
    rw [le_div_iff₀ hp]
    nlinarith
  have hs : Summable (fun j : ℕ => ((n + j : ℝ) + 2) ^ (-(1 + p))) := by
    have h1 : Summable (fun j : ℕ => (j : ℝ) ^ (-(1 + p))) := Real.summable_nat_rpow.mpr (by linarith)
    refine Summable.of_nonneg_of_le (fun j => Real.rpow_nonneg (by positivity) _) (fun j => ?_)
      (h1.comp_injective Nat.succ_injective)
    exact Real.rpow_le_rpow_of_nonpos (by positivity) (by push_cast; linarith) (by linarith)
  refine le_of_tendsto hs.hasSum.tendsto_sum_nat (Eventually.of_forall fun M => ?_)
  have htel : ∑ j ∈ range M, (((n + j : ℝ) + 1) ^ (-p) - ((n + j : ℝ) + 2) ^ (-p)) =
      ((n : ℝ) + 1) ^ (-p) - ((n + M : ℝ) + 1) ^ (-p) := by
    induction M with
    | zero => simp
    | succ k ih =>
      rw [sum_range_succ, ih]
      have hcast : ((n : ℝ) + ((k + 1 : ℕ) : ℝ) + 1) = (n : ℝ) + (k : ℝ) + 2 := by push_cast; ring
      rw [hcast]; ring
  calc ∑ j ∈ range M, ((n + j : ℝ) + 2) ^ (-(1 + p))
      ≤ ∑ j ∈ range M, ((((n + j : ℝ) + 1) ^ (-p) - ((n + j : ℝ) + 2) ^ (-p)) / p) :=
        sum_le_sum fun j _ => by simpa [Nat.cast_add, add_assoc] using hstep (n + j)
    _ = (∑ j ∈ range M, (((n + j : ℝ) + 1) ^ (-p) - ((n + j : ℝ) + 2) ^ (-p))) / p := by rw [← sum_div]
    _ = (((n : ℝ) + 1) ^ (-p) - ((n + M : ℝ) + 1) ^ (-p)) / p := by rw [htel]
    _ ≤ ((n : ℝ) + 1) ^ (-p) / p := by
        refine div_le_div_of_nonneg_right ?_ hp.le
        linarith [Real.rpow_nonneg (show (0 : ℝ) ≤ (n + M : ℝ) + 1 by positivity) (-p)]

/-- Tail bound `2 * ∑' j, |rHs (n + j + 1)| ≤ 9 * (n + 1)^(-αR3/2)`. -/
theorem tail_rHs_le (n : ℕ) :
    2 * ∑' j : ℕ, |rHs (n + j + 1)| ≤ 9 * ((n : ℝ) + 1) ^ (-(αR3 / 2)) := by
  set b : ℝ := αR3 / 4
  have hb0 : 0 < b := by dsimp only [b]; unfold αR3; norm_num
  have hb1 : b < 1 := by dsimp only [b]; unfold αR3; norm_num
  have h2b : 2 * b = αR3 / 2 := by dsimp only [b]; ring
  have hs0 : Summable (fun j : ℕ => |rSeq b (j + (n + 1))|) :=
    ((summable_nat_add_iff (n + 1)).mpr (summable_rSeq hb0 hb1)).abs
  have hs1 : Summable (fun j : ℕ => |rSeq b (n + j + 1)|) := by
    have heq : (fun j : ℕ => |rSeq b (n + j + 1)|) = fun j : ℕ => |rSeq b (j + (n + 1))| := by
      funext j; rw [show n + j + 1 = j + (n + 1) by omega]
    rw [heq]; exact hs0
  have hs2 : Summable (fun j : ℕ => ((b / (b + 1)) * (2 + b) ^ (1 + 2 * b)) * ((n + j : ℝ) + 2) ^ (-(1 + 2 * b))) := by
    have h1 : Summable (fun j : ℕ => (j : ℝ) ^ (-(1 + 2 * b))) := Real.summable_nat_rpow.mpr (by linarith)
    refine (Summable.of_nonneg_of_le (fun j => Real.rpow_nonneg (by positivity) _) (fun j => ?_)
      (h1.comp_injective Nat.succ_injective)).mul_left _
    exact Real.rpow_le_rpow_of_nonpos (by positivity) (by push_cast; linarith) (by linarith)
  have hts : ∑' j : ℕ, |rSeq b (n + j + 1)| ≤
      ((b / (b + 1)) * (2 + b) ^ (1 + 2 * b)) * ∑' j : ℕ, ((n + j : ℝ) + 2) ^ (-(1 + 2 * b)) := by
    rw [← tsum_mul_left]
    refine Summable.tsum_le_tsum (fun j => ?_) hs1 hs2
    rw [abs_rSeq_succ hb0 hb1 (n + j)]
    calc uSeq b (n + j)
        ≤ (b / (b + 1)) * ((2 + b) / (((n + j : ℕ) : ℝ) + 2 + b)) ^ (1 + 2 * b) := uSeq_le_rpow hb0 hb1 (n + j)
      _ = (b / (b + 1)) * (2 + b) ^ (1 + 2 * b) * (((n + j : ℕ) : ℝ) + 2 + b) ^ (-(1 + 2 * b)) := by
          rw [Real.div_rpow (by positivity) (by positivity), Real.rpow_neg (by positivity)]; ring
      _ ≤ (b / (b + 1)) * (2 + b) ^ (1 + 2 * b) * ((n + j : ℝ) + 2) ^ (-(1 + 2 * b)) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact Real.rpow_le_rpow_of_nonpos (by positivity) (by push_cast; linarith) (by linarith)
  have htail := tsum_rpow_tail_le (p := 2 * b) (by linarith) n
  have hconst : 2 * ((b / (b + 1)) * (2 + b) ^ (1 + 2 * b)) / (2 * b) ≤ 9 := by
    have heq : 2 * ((b / (b + 1)) * (2 + b) ^ (1 + 2 * b)) / (2 * b) = (2 + b) ^ (1 + 2 * b) / (b + 1) := by
      field_simp [hb0.ne', show b + 1 ≠ 0 by linarith]
    rw [heq, div_le_iff₀ (by linarith)]
    have hle1 : (2 + b) ^ (1 + 2 * b) ≤ (3 : ℝ) ^ (2 : ℝ) := by
      calc (2 + b) ^ (1 + 2 * b) ≤ (3 : ℝ) ^ (1 + 2 * b) :=
            Real.rpow_le_rpow (by positivity) (by linarith) (by linarith)
        _ ≤ (3 : ℝ) ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by dsimp only [b]; unfold αR3; norm_num)
    norm_num at hle1; linarith
  change 2 * ∑' j : ℕ, |rSeq b (n + j + 1)| ≤ _
  calc 2 * ∑' j : ℕ, |rSeq b (n + j + 1)|
      ≤ 2 * (((b / (b + 1)) * (2 + b) ^ (1 + 2 * b)) * (((n : ℝ) + 1) ^ (-(2 * b)) / (2 * b))) := by
        exact mul_le_mul_of_nonneg_left (hts.trans (mul_le_mul_of_nonneg_left htail (by positivity))) (by norm_num)
    _ = (2 * ((b / (b + 1)) * (2 + b) ^ (1 + 2 * b)) / (2 * b)) * ((n : ℝ) + 1) ^ (-(2 * b)) := by ring
    _ ≤ 9 * ((n : ℝ) + 1) ^ (-(2 * b)) := mul_le_mul_of_nonneg_right hconst (by positivity)
    _ = 9 * ((n : ℝ) + 1) ^ (-(αR3 / 2)) := by rw [h2b]

/-- Eventually `2 * ∑' j, |rHs (n + j + 1)| ≤ epsR n` (`O(n^{-0.1615}) ≤ 1/(2 n^{0.01})`). -/
theorem tail_rHs_le_epsR_eventually :
    ∀ᶠ n in atTop, 2 * ∑' j : ℕ, |rHs (n + j + 1)| ≤ epsR n := by
  have htend : Tendsto (fun n : ℕ => 18 * (n : ℝ) ^ (-(303 / 2000 : ℝ))) atTop (𝓝 0) := by
    have h := tendsto_rpow_neg_atTop (show (0 : ℝ) < 303 / 2000 by norm_num)
    simpa using (h.comp tendsto_natCast_atTop_atTop).const_mul 18
  filter_upwards [eventually_ge_atTop 1, (tendsto_order.mp htend).2 1 (by norm_num)] with n hn hlt
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have h1 : ((n : ℝ) + 1) ^ (-(αR3 / 2)) ≤ (n : ℝ) ^ (-(αR3 / 2)) :=
    Real.rpow_le_rpow_of_nonpos hnR (by linarith) (by unfold αR3; norm_num)
  have heps : 1 / (2 * (n : ℝ) ^ (1 / 100 : ℝ)) ≤ epsR n := by
    unfold epsR
    exact one_div_le_one_div_of_le (by exact_mod_cast epsDen_pos n) (epsDen_le_two_mul_rpow hn)
  have hpow_eq : (n : ℝ) ^ (-(αR3 / 2)) * (2 * (n : ℝ) ^ (1 / 100 : ℝ)) = 2 * (n : ℝ) ^ (-(303 / 2000 : ℝ)) := by
    rw [mul_left_comm, ← Real.rpow_add hnR]; congr 2; unfold αR3; norm_num
  have hprod : 9 * ((n : ℝ) + 1) ^ (-(αR3 / 2)) ≤ 1 / (2 * (n : ℝ) ^ (1 / 100 : ℝ)) := by
    rw [le_div_iff₀ (by positivity)]
    calc 9 * ((n : ℝ) + 1) ^ (-(αR3 / 2)) * (2 * (n : ℝ) ^ (1 / 100 : ℝ))
        ≤ 9 * (n : ℝ) ^ (-(αR3 / 2)) * (2 * (n : ℝ) ^ (1 / 100 : ℝ)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (by norm_num)) (by positivity)
      _ = 18 * (n : ℝ) ^ (-(303 / 2000 : ℝ)) := by
          calc _ = 9 * ((n : ℝ) ^ (-(αR3 / 2)) * (2 * (n : ℝ) ^ (1 / 100 : ℝ))) := by ring
            _ = 9 * (2 * (n : ℝ) ^ (-(303 / 2000 : ℝ))) := by rw [hpow_eq]
            _ = _ := by ring
      _ ≤ 1 := hlt.le
  exact (tail_rHs_le n).trans (hprod.trans heps)

/-- Whenever the tail is `≤ epsR n`, `fFun n x ≥ f_*(x) / (1 + epsR n)` and `fFun n x ≥ epsR n / (1 + epsR n)`. -/
theorem fFun_lower_bounds {n : ℕ} (htail : 2 * ∑' j : ℕ, |rHs (n + j + 1)| ≤ epsR n) (x : ℝ) :
    gPow (αR3 / 2) x / ((1 + epsR n) * IA (αR3 / 2)) ≤ fFun n x ∧
    epsR n / (1 + epsR n) ≤ fFun n x := by
  have heps_pos : 0 < 1 + epsR n := by linarith [epsR_pos n]
  have hI_pos : 0 < IA (αR3 / 2) := IA_pos (by unfold αR3; norm_num)
  constructor
  · have hfour := gPow_eq_fourier_tsum (a := αR3 / 2) (by unfold αR3; norm_num) (by unfold αR3; norm_num) x
    have hdiv : gPow (αR3 / 2) x / IA (αR3 / 2) =
        1 + 2 * ∑' j : ℕ, rHs (j + 1) * Real.cos (((j + 1 : ℕ) : ℝ) * x) := by
      rw [hfour, mul_div_cancel_left₀ _ hI_pos.ne']
      simp only [rHs, show (αR3 / 2) / 2 = αR3 / 4 by ring]
    have hs : Summable (fun j : ℕ => rHs (j + 1) * Real.cos (((j + 1 : ℕ) : ℝ) * x)) := by
      refine Summable.of_norm ?_
      have hr := ((summable_nat_add_iff 1).mpr (summable_rSeq (b := αR3 / 4) (by unfold αR3; norm_num) (by unfold αR3; norm_num))).abs
      refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun j => ?_) hr
      rw [Real.norm_eq_abs, abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
    have hsplit : ∑' j : ℕ, rHs (j + 1) * Real.cos (((j + 1 : ℕ) : ℝ) * x) =
        (∑ j ∈ range n, rHs (j + 1) * Real.cos (((j + 1 : ℕ) : ℝ) * x)) +
        ∑' j : ℕ, rHs (n + j + 1) * Real.cos (((n + j + 1 : ℕ) : ℝ) * x) := by
      rw [← hs.sum_add_tsum_nat_add n]
      congr 1; refine tsum_congr fun j => ?_
      rw [show j + n + 1 = n + j + 1 by omega]
    have htail_cos : ∑' j : ℕ, rHs (n + j + 1) * Real.cos (((n + j + 1 : ℕ) : ℝ) * x) ≤
        ∑' j : ℕ, |rHs (n + j + 1)| := by
      have hs_t : Summable (fun j : ℕ => rHs (n + j + 1) * Real.cos (((n + j + 1 : ℕ) : ℝ) * x)) := by
        have h := (summable_nat_add_iff n).mpr hs
        have heq : (fun j : ℕ => rHs (n + j + 1) * Real.cos (((n + j + 1 : ℕ) : ℝ) * x)) =
            fun j : ℕ => rHs (j + n + 1) * Real.cos (((j + n + 1 : ℕ) : ℝ) * x) := by
          funext j; rw [show n + j + 1 = j + n + 1 by omega]
        rw [heq]; exact h
      have hs_a : Summable (fun j : ℕ => |rHs (n + j + 1)|) := by
        have h := ((summable_nat_add_iff (n + 1)).mpr (summable_rSeq (b := αR3 / 4) (by unfold αR3; norm_num) (by unfold αR3; norm_num))).abs
        have heq : (fun j : ℕ => |rHs (n + j + 1)|) = fun j : ℕ => |rSeq (αR3 / 4) (j + (n + 1))| := by
          funext j; unfold rHs; rw [show n + j + 1 = j + (n + 1) by omega]
        rw [heq]; exact h
      refine Summable.tsum_le_tsum (fun j => ?_) hs_t hs_a
      calc rHs (n + j + 1) * Real.cos (((n + j + 1 : ℕ) : ℝ) * x)
          ≤ |rHs (n + j + 1) * Real.cos (((n + j + 1 : ℕ) : ℝ) * x)| := le_abs_self _
        _ = |rHs (n + j + 1)| * |Real.cos (((n + j + 1 : ℕ) : ℝ) * x)| := abs_mul _ _
        _ ≤ |rHs (n + j + 1)| := mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
    have hmul_le : gPow (αR3 / 2) x / IA (αR3 / 2) ≤ (1 + epsR n) * fFun n x := by
      rw [hdiv, hsplit]
      unfold fFun cFun
      have h_eq : (1 + epsR n) * (1 + (2 / (1 + epsR n)) * ∑ j ∈ range n, rHs (j + 1) * Real.cos (((j + 1 : ℕ) : ℝ) * x)) =
          1 + epsR n + 2 * ∑ j ∈ range n, rHs (j + 1) * Real.cos (((j + 1 : ℕ) : ℝ) * x) := by
        rw [mul_add, mul_one, ← mul_assoc, mul_div_cancel₀ _ heps_pos.ne']
      rw [h_eq]; linarith
    rw [div_mul_eq_div_div_swap, div_le_iff₀ heps_pos]; linarith
  · unfold fFun
    have h := (abs_le.mp (abs_cFun_le n x)).1
    have h1 : epsR n / (1 + epsR n) = 1 - 1 / (1 + epsR n) := by field_simp [heps_pos.ne']; ring
    linarith

theorem fFun_pos {n : ℕ} (htail : 2 * ∑' j : ℕ, |rHs (n + j + 1)| ≤ epsR n) (x : ℝ) :
    0 < fFun n x :=
  lt_of_lt_of_le (div_pos (epsR_pos n) (by linarith [epsR_pos n])) (fFun_lower_bounds htail x).2

/-- Eventually `vLoR3 < vFun n < vHiR3` (since `vFun n → IA αR3 / (IA (αR3/2))^2 - 1 ∈ (vLoR3, vHiR3)`). -/
theorem vFun_bounds_eventually : ∀ᶠ n in atTop, vLoR3 < vFun n ∧ vFun n < vHiR3 := by
  have hs : Summable (fun j : ℕ => (rHs (j + 1)) ^ 2) := by
    have hr := ((summable_nat_add_iff 1).mpr (summable_rSeq (b := αR3 / 4) (by unfold αR3; norm_num) (by unfold αR3; norm_num))).abs
    refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun j => ?_) hr
    have hle := abs_rHs_succ_le_one j
    unfold rHs at hle ⊢
    nlinarith [sq_abs (rSeq (αR3 / 4) (j + 1)), abs_nonneg (rSeq (αR3 / 4) (j + 1))]
  have h1 : Tendsto (fun n : ℕ => (1 + epsR n) ^ 2) atTop (𝓝 ((1 + 0 : ℝ) ^ 2)) :=
    (tendsto_const_nhds.add tendsto_epsR).pow 2
  rw [add_zero, one_pow] at h1
  have hcoef : Tendsto (fun n : ℕ => 2 / (1 + epsR n) ^ 2) atTop (𝓝 2) := by
    have h : Tendsto (fun n : ℕ => (2 : ℝ) / (1 + epsR n) ^ 2) atTop (𝓝 (2 / 1)) :=
      tendsto_const_nhds.div h1 (by norm_num)
    simpa only [div_one] using h
  have hv_lim : Tendsto vFun atTop (𝓝 (2 * ∑' j : ℕ, (rHs (j + 1)) ^ 2)) :=
    hcoef.mul hs.hasSum.tendsto_sum_nat
  have hpar := parseval_IA (a := αR3) (by unfold αR3; norm_num) (by unfold αR3; norm_num)
  have hveq : 2 * ∑' j : ℕ, (rHs (j + 1)) ^ 2 = IA αR3 / (IA (αR3 / 2)) ^ 2 - 1 := by
    unfold rHs; linarith
  rw [hveq] at hv_lim
  obtain ⟨hlo, hhi⟩ := cert_vStar_bounds
  exact (tendsto_order.mp hv_lim).1 vLoR3 hlo |>.and ((tendsto_order.mp hv_lim).2 vHiR3 hhi)

/-! ## 3. Exact Shifted `Q`-Grid Moments (`2 * n < Q`) & `M^α` Discrepancy -/

/-- Shifted uniform `Q`-grid average `(1 / Q) * ∑_{q < Q} g(θ + 2π q / Q)`. -/
noncomputable def gridAvg (Q : ℕ) (g : ℝ → ℝ) (θ : ℝ) : ℝ :=
  (1 / (Q : ℝ)) * ∑ q ∈ range Q, g (θ + 2 * π * (q : ℝ) / (Q : ℝ))

private lemma sum_cis1_grid_eq_zero {Q : ℕ} (hQ : 0 < Q) {m : ℤ} (hm0 : m ≠ 0) (hmQ : m.natAbs < Q) :
    ∑ q ∈ range Q, cis1 ((m : ℝ) * (q : ℝ) / (Q : ℝ)) = 0 := by
  set z : ℂ := cis1 ((m : ℝ) / (Q : ℝ))
  have hpow : ∀ q : ℕ, cis1 ((m : ℝ) * (q : ℝ) / (Q : ℝ)) = z ^ q := fun q => by
    induction q with
    | zero => simp [cis1]
    | succ r ih =>
      rw [pow_succ, ← ih]
      dsimp only [z]
      rw [← cis1_add]
      congr 1; push_cast; ring
  simp_rw [hpow]
  have hz_ne : z ≠ 1 := by
    intro h1
    dsimp only [z, cis1] at h1
    rw [Complex.exp_eq_one_iff] at h1
    obtain ⟨k, hk⟩ := h1
    have hpi : (2 * π * Complex.I : ℂ) ≠ 0 := by
      have h1 : (2 * π : ℂ) ≠ 0 := by exact_mod_cast (show (2 * π : ℝ) ≠ 0 by positivity)
      exact mul_ne_zero h1 Complex.I_ne_zero
    have hqC : (Q : ℂ) ≠ 0 := by exact_mod_cast hQ.ne'
    have hmk : (m : ℂ) = (k : ℂ) * (Q : ℂ) := by
      have hmul : 2 * ↑π * Complex.I * ((m : ℂ) / (Q : ℂ)) = 2 * ↑π * Complex.I * (k : ℂ) := by
        calc 2 * ↑π * Complex.I * ((m : ℂ) / (Q : ℂ))
            = 2 * ↑π * Complex.I * ↑((m : ℝ) / (Q : ℝ)) := by push_cast; ring
          _ = (k : ℂ) * (2 * ↑π * Complex.I) := hk
          _ = 2 * ↑π * Complex.I * (k : ℂ) := by ring
      have hdiv := mul_left_cancel₀ hpi hmul
      exact (div_eq_iff hqC).mp hdiv
    have hmZ : m = k * (Q : ℤ) := by exact_mod_cast hmk
    have hdvd : Q ∣ m.natAbs := by
      have : (Q : ℤ) ∣ m := ⟨k, by linarith⟩
      exact Int.natCast_dvd.mp this
    have hpos : 0 < m.natAbs := Int.natAbs_pos.mpr hm0
    have hle := Nat.le_of_dvd hpos hdvd
    omega
  rw [geom_sum_eq hz_ne]
  have hzQ : z ^ Q = 1 := by
    rw [← hpow Q]
    have hQne : (Q : ℝ) ≠ 0 := by exact_mod_cast hQ.ne'
    rw [mul_div_cancel_right₀ _ hQne]
    unfold cis1
    have harg : 2 * ↑π * Complex.I * (m : ℂ) = (m : ℂ) * (2 * ↑π * Complex.I) := by ring
    rw [show ((m : ℝ) : ℂ) = (m : ℂ) by push_cast; rfl, harg, Complex.exp_int_mul_two_pi_mul_I]
  rw [hzQ, sub_self, zero_div]

private lemma sum_cos_grid_eq_zero {Q : ℕ} (hQ : 0 < Q) {m : ℤ} (hm0 : m ≠ 0) (hmQ : m.natAbs < Q) (θ : ℝ) :
    ∑ q ∈ range Q, Real.cos ((m : ℝ) * (θ + 2 * π * (q : ℝ) / (Q : ℝ))) = 0 := by
  have h1 : ∑ q ∈ range Q, Complex.exp (Complex.I * ((m : ℝ) * θ)) * cis1 ((m : ℝ) * (q : ℝ) / (Q : ℝ)) = 0 := by
    rw [← mul_sum, sum_cis1_grid_eq_zero hQ hm0 hmQ, mul_zero]
  have hre : (∑ q ∈ range Q, Complex.exp (Complex.I * ((m : ℝ) * θ)) * cis1 ((m : ℝ) * (q : ℝ) / (Q : ℝ))).re = 0 := by
    rw [h1]; rfl
  rw [Complex.re_sum] at hre
  convert hre using 1
  refine sum_congr rfl fun q _ => ?_
  unfold cis1
  rw [← Complex.exp_add]
  have harg : Complex.I * ((m : ℝ) * θ) + 2 * ↑π * Complex.I * ↑((m : ℝ) * (q : ℝ) / (Q : ℝ)) =
      (((m : ℝ) * (θ + 2 * π * (q : ℝ) / (Q : ℝ)) : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [harg, Complex.exp_mul_I, Complex.add_re, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    Complex.ofReal_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im]; ring

theorem gridAvg_cFun {n Q : ℕ} (hQ : n < Q) (θ : ℝ) : gridAvg Q (cFun n) θ = 0 := by
  have hQ0 : 0 < Q := by omega
  unfold gridAvg cFun
  simp_rw [← mul_sum]
  rw [sum_comm]
  have hzero : ∀ j ∈ range n, ∑ q ∈ range Q, rHs (j + 1) * Real.cos (((j + 1 : ℕ) : ℝ) * (θ + 2 * π * (q : ℝ) / Q)) = 0 := by
    intro j hj
    rw [mem_range] at hj
    rw [← mul_sum]
    have hc := sum_cos_grid_eq_zero hQ0 (m := (j + 1 : ℤ)) (by omega) (by omega) θ
    have heq : (((j + 1 : ℤ) : ℝ)) = ((j + 1 : ℕ) : ℝ) := by push_cast; rfl
    rw [heq] at hc; rw [hc, mul_zero]
  rw [sum_eq_zero hzero, mul_zero, mul_zero]

theorem gridAvg_cFun_sq {n Q : ℕ} (hQ : 2 * n < Q) (θ : ℝ) :
    gridAvg Q (fun x => (cFun n x) ^ 2) θ = vFun n := by
  have hQ0 : 0 < Q := by omega
  have hQR : (Q : ℝ) ≠ 0 := by exact_mod_cast hQ0.ne'
  unfold gridAvg cFun vFun
  have hexp : ∀ x : ℝ, ((2 / (1 + epsR n)) * ∑ j ∈ range n, rHs (j + 1) * Real.cos (((j + 1 : ℕ) : ℝ) * x)) ^ 2 =
      (2 / (1 + epsR n) ^ 2) * ∑ j ∈ range n, ∑ k ∈ range n,
        rHs (j + 1) * rHs (k + 1) * (2 * Real.cos (((j + 1 : ℕ) : ℝ) * x) * Real.cos (((k + 1 : ℕ) : ℝ) * x)) := fun x => by
    rw [mul_pow, sq (∑ j ∈ range n, _), sum_mul]
    simp_rw [mul_sum]
    have hmul : (2 / (1 + epsR n)) ^ 2 = (2 / (1 + epsR n) ^ 2) * 2 := by rw [div_pow]; ring
    rw [hmul]
    refine sum_congr rfl fun j _ => sum_congr rfl fun k _ => by ring
  simp_rw [hexp, ← mul_sum]
  rw [sum_comm]
  have hinner : ∀ j ∈ range n,
      ∑ q ∈ range Q, ∑ k ∈ range n,
        rHs (j + 1) * rHs (k + 1) *
          (2 * Real.cos (((j + 1 : ℕ) : ℝ) * (θ + 2 * π * (q : ℝ) / Q)) *
               Real.cos (((k + 1 : ℕ) : ℝ) * (θ + 2 * π * (q : ℝ) / Q))) =
      (Q : ℝ) * (rHs (j + 1)) ^ 2 := by
    intro j hj
    rw [mem_range] at hj
    rw [sum_comm]
    have hjk : ∀ k ∈ range n,
        ∑ q ∈ range Q, rHs (j + 1) * rHs (k + 1) *
          (2 * Real.cos (((j + 1 : ℕ) : ℝ) * (θ + 2 * π * (q : ℝ) / Q)) *
               Real.cos (((k + 1 : ℕ) : ℝ) * (θ + 2 * π * (q : ℝ) / Q))) =
        if k = j then (Q : ℝ) * (rHs (j + 1)) ^ 2 else 0 := by
      intro k hk
      rw [mem_range] at hk
      rw [← mul_sum]
      have h2c : ∀ q : ℕ, 2 * Real.cos (((j + 1 : ℕ) : ℝ) * (θ + 2 * π * (q : ℝ) / Q)) *
            Real.cos (((k + 1 : ℕ) : ℝ) * (θ + 2 * π * (q : ℝ) / Q)) =
          Real.cos ((((j + 1 : ℤ) + (k + 1 : ℤ) : ℤ) : ℝ) * (θ + 2 * π * (q : ℝ) / Q)) +
          Real.cos ((((j + 1 : ℤ) - (k + 1 : ℤ) : ℤ) : ℝ) * (θ + 2 * π * (q : ℝ) / Q)) := fun q => by
        have h := Real.two_mul_cos_mul_cos (((j + 1 : ℕ) : ℝ) * (θ + 2 * π * (q : ℝ) / Q))
          (((k + 1 : ℕ) : ℝ) * (θ + 2 * π * (q : ℝ) / Q))
        have e1 : ((j + 1 : ℕ) : ℝ) * (θ + 2 * π * (q : ℝ) / Q) + ((k + 1 : ℕ) : ℝ) * (θ + 2 * π * (q : ℝ) / Q) =
            ((((j + 1 : ℤ) + (k + 1 : ℤ) : ℤ) : ℝ)) * (θ + 2 * π * (q : ℝ) / Q) := by push_cast; ring
        have e2 : ((j + 1 : ℕ) : ℝ) * (θ + 2 * π * (q : ℝ) / Q) - ((k + 1 : ℕ) : ℝ) * (θ + 2 * π * (q : ℝ) / Q) =
            ((((j + 1 : ℤ) - (k + 1 : ℤ) : ℤ) : ℝ)) * (θ + 2 * π * (q : ℝ) / Q) := by push_cast; ring
        rw [e1, e2] at h; linarith
      simp_rw [h2c]
      rw [sum_add_distrib]
      have hplus : ∑ q ∈ range Q, Real.cos ((((j + 1 : ℤ) + (k + 1 : ℤ) : ℤ) : ℝ) * (θ + 2 * π * (q : ℝ) / Q)) = 0 :=
        sum_cos_grid_eq_zero hQ0 (by omega) (by omega) θ
      rw [hplus, zero_add]
      by_cases hkj : k = j
      · subst hkj
        simp only [↓reduceIte, sub_self, Int.cast_zero, zero_mul, Real.cos_zero, sum_const,
          card_range, nsmul_eq_mul, mul_one]; ring
      · simp only [hkj, ↓reduceIte]
        have hminus : ∑ q ∈ range Q, Real.cos ((((j + 1 : ℤ) - (k + 1 : ℤ) : ℤ) : ℝ) * (θ + 2 * π * (q : ℝ) / Q)) = 0 :=
          sum_cos_grid_eq_zero hQ0 (by omega) (by omega) θ
        rw [hminus, mul_zero]
    rw [sum_congr rfl hjk, sum_ite_eq' (range n) j, ite_eq_left_iff.mpr fun h => absurd (mem_range.mpr hj) h]
  rw [sum_congr rfl hinner, ← mul_sum]
  field_simp [hQR]

theorem gridAvg_fFun_sq_div_Z {n Q : ℕ} (hQ : 2 * n < Q) (θ : ℝ) :
    gridAvg Q (fun x => (fFun n x) ^ 2 / ZFun n) θ = 1 := by
  have hQ0 : 0 < Q := by omega
  have hQR : (Q : ℝ) ≠ 0 := by exact_mod_cast hQ0.ne'
  have h1 := gridAvg_cFun (by omega : n < Q) θ
  have h2 := gridAvg_cFun_sq hQ θ
  unfold gridAvg at h1 h2 ⊢
  unfold fFun ZFun
  have hexp : ∀ q : ℕ, (1 + cFun n (θ + 2 * π * (q : ℝ) / Q)) ^ 2 / (1 + vFun n) =
      (1 / (1 + vFun n)) * (1 + 2 * cFun n (θ + 2 * π * (q : ℝ) / Q) + (cFun n (θ + 2 * π * (q : ℝ) / Q)) ^ 2) := fun q => by
    ring
  simp_rw [hexp, ← mul_sum, sum_add_distrib, ← mul_sum]
  have hsum1 : ∑ _q ∈ range Q, (1 : ℝ) = (Q : ℝ) := by simp
  rw [hsum1]
  have hsum_c : ∑ q ∈ range Q, cFun n (θ + 2 * π * (q : ℝ) / Q) = 0 := by
    have := mul_eq_zero.mp h1
    exact this.resolve_left (by positivity)
  have hsum_c2 : ∑ q ∈ range Q, (cFun n (θ + 2 * π * (q : ℝ) / Q)) ^ 2 = (Q : ℝ) * vFun n := by
    rw [← h2, ← mul_assoc, mul_one_div_cancel hQR, one_mul]
  rw [hsum_c, hsum_c2]
  have hZ : (1 + vFun n) ≠ 0 := (ZFun_pos n).ne'
  field_simp [hQR, hZ]; ring

/-- Pointwise moment inequality (holds even at zeros `1 + e^{ix} = 0`):
`|1 + e^{ix}|^2 * f_n(x)^{-2γ} * Z_n^γ ≤ (1 + ε_n)^{2γ} * I(α)^γ * |1 + e^{ix}|^α`. -/
theorem M2_mul_f_neg_two_gamma {n : ℕ} (htail : 2 * ∑' j : ℕ, |rHs (n + j + 1)| ≤ epsR n) (x : ℝ) :
    gPow 2 x * (fFun n x) ^ (-(2 * γR3)) * (ZFun n) ^ γR3 ≤
      (1 + epsR n) ^ (2 * γR3) * (IA αR3) ^ γR3 * gPow αR3 x := by
  have hγ : 0 < γR3 := by unfold γR3; norm_num
  have hα : 0 < αR3 := by unfold αR3; norm_num
  have heps : 0 < 1 + epsR n := by linarith [epsR_pos n]
  have hI1 : 0 < IA αR3 := IA_pos hα
  have hI2 : 0 < IA (αR3 / 2) := IA_pos (by linarith)
  set M : ℝ := ‖(1 : ℂ) + Complex.exp (Complex.I * x)‖
  rcases eq_or_lt_of_le (norm_nonneg ((1 : ℂ) + Complex.exp (Complex.I * x))) with hM0 | hMpos
  · have hg2 : gPow 2 x = 0 := by unfold gPow; rw [← hM0]; norm_num
    rw [hg2, zero_mul, zero_mul]
    unfold gPow; positivity
  · have hfl := (fFun_lower_bounds htail x).1
    have hfl_pos : 0 < gPow (αR3 / 2) x / ((1 + epsR n) * IA (αR3 / 2)) := by
      unfold gPow; exact div_pos (Real.rpow_pos_of_pos hMpos _) (mul_pos heps hI2)
    have hf_pow : (fFun n x) ^ (-(2 * γR3)) ≤
        (gPow (αR3 / 2) x / ((1 + epsR n) * IA (αR3 / 2))) ^ (-(2 * γR3)) :=
      Real.rpow_le_rpow_of_nonpos hfl_pos hfl (by linarith)
    have hZ_pow : (ZFun n) ^ γR3 ≤ (IA αR3 / (IA (αR3 / 2)) ^ 2) ^ γR3 :=
      Real.rpow_le_rpow (ZFun_pos n).le (ZFun_le_parseval n) hγ.le
    have hf_simp : (gPow (αR3 / 2) x / ((1 + epsR n) * IA (αR3 / 2))) ^ (-(2 * γR3)) =
        M ^ (-(αR3 * γR3)) * (1 + epsR n) ^ (2 * γR3) * (IA (αR3 / 2)) ^ (2 * γR3) := by
      unfold gPow
      rw [Real.div_rpow (Real.rpow_nonneg hMpos.le _) (mul_pos heps hI2).le,
        Real.mul_rpow heps.le hI2.le, ← Real.rpow_mul hMpos.le,
        Real.rpow_neg heps.le, Real.rpow_neg hI2.le]
      have hexp : αR3 / 2 * -(2 * γR3) = -(αR3 * γR3) := by ring
      rw [hexp, div_mul_eq_div_div, div_inv_eq_mul, div_inv_eq_mul]
    have hZ_simp : (IA αR3 / (IA (αR3 / 2)) ^ 2) ^ γR3 =
        (IA αR3) ^ γR3 / (IA (αR3 / 2)) ^ (2 * γR3) := by
      rw [Real.div_rpow hI1.le (sq_nonneg _), ← Real.rpow_natCast (IA (αR3 / 2)) 2,
        ← Real.rpow_mul hI2.le]; norm_num
    have hM_comb : gPow 2 x * M ^ (-(αR3 * γR3)) = gPow αR3 x := by
      unfold gPow
      rw [← Real.rpow_add hMpos]
      congr 1; unfold αR3 γR3; norm_num
    have hZ_nn : 0 ≤ (ZFun n) ^ γR3 := Real.rpow_nonneg (ZFun_pos n).le _
    calc gPow 2 x * (fFun n x) ^ (-(2 * γR3)) * (ZFun n) ^ γR3
        ≤ gPow 2 x * (gPow (αR3 / 2) x / ((1 + epsR n) * IA (αR3 / 2))) ^ (-(2 * γR3)) *
            (IA αR3 / (IA (αR3 / 2)) ^ 2) ^ γR3 := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left hf_pow (by unfold gPow; positivity)) hZ_pow hZ_nn (by unfold gPow; positivity)
      _ = (gPow 2 x * M ^ (-(αR3 * γR3))) * (1 + epsR n) ^ (2 * γR3) * (IA αR3) ^ γR3 := by
          rw [hf_simp, hZ_simp]
          have hI2p : (IA (αR3 / 2)) ^ (2 * γR3) ≠ 0 := (Real.rpow_pos_of_pos hI2 _).ne'
          field_simp [hI2p]
      _ = (1 + epsR n) ^ (2 * γR3) * (IA αR3) ^ γR3 * gPow αR3 x := by rw [hM_comb]; ring

/-- Elementary subadditivity `|u^a - v^a| ≤ |u - v|^a` for `0 < a ≤ 1`, `0 ≤ u, v`. -/
private lemma abs_rpow_sub_rpow_le {a u v : ℝ} (ha0 : 0 < a) (ha1 : a ≤ 1) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    |u ^ a - v ^ a| ≤ |u - v| ^ a := by
  have hge_self : ∀ {t : ℝ}, 0 ≤ t → t ≤ 1 → t ≤ t ^ a := fun {t} ht0 ht1 => by
    rcases eq_or_lt_of_le ht0 with rfl | ht
    · rw [Real.zero_rpow ha0.ne']
    · simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge ht ht1 ha1
  have hsub : ∀ {x y : ℝ}, 0 ≤ x → x ≤ y → y ^ a - x ^ a ≤ (y - x) ^ a := fun {x y} hx hxy => by
    rcases eq_or_lt_of_le (hx.trans hxy) with rfl | hy
    · have hx0 : x = 0 := le_antisymm hxy hx
      subst hx0; simp [Real.zero_rpow ha0.ne']
    · have h1 : (y - x) / y ≤ ((y - x) / y) ^ a :=
        hge_self (div_nonneg (by linarith) hy.le) (by rw [div_le_one hy]; linarith)
      have h2 : x / y ≤ (x / y) ^ a :=
        hge_self (div_nonneg hx hy.le) (by rw [div_le_one hy]; linarith)
      have hsum : 1 ≤ ((y - x) / y) ^ a + (x / y) ^ a := by
        have : (y - x) / y + x / y = 1 := by field_simp [hy.ne']; ring
        linarith
      rw [Real.div_rpow (by linarith) hy.le, Real.div_rpow hx hy.le, ← add_div,
        le_div_iff₀ (Real.rpow_pos_of_pos hy a)] at hsum
      linarith
  rcases le_total u v with huv | hvu
  · rw [abs_of_nonpos (sub_nonpos.mpr (Real.rpow_le_rpow hu huv ha0.le)),
      abs_of_nonpos (sub_nonpos.mpr huv), neg_sub, neg_sub]
    exact hsub hu huv
  · rw [abs_of_nonneg (sub_nonneg.mpr (Real.rpow_le_rpow hv hvu ha0.le)),
      abs_of_nonneg (sub_nonneg.mpr hvu)]
    exact hsub hv hvu

/-- `α`-Hölder continuity of `gPow αR3`: `|gPow αR3 x - gPow αR3 y| ≤ |x - y| ^ αR3`. -/
theorem gPow_holder (x y : ℝ) : |gPow αR3 x - gPow αR3 y| ≤ |x - y| ^ αR3 := by
  unfold gPow
  have h1 : |‖(1 : ℂ) + Complex.exp (Complex.I * x)‖ - ‖(1 : ℂ) + Complex.exp (Complex.I * y)‖| ≤ |x - y| := by
    calc |‖(1 : ℂ) + Complex.exp (Complex.I * x)‖ - ‖(1 : ℂ) + Complex.exp (Complex.I * y)‖|
        ≤ ‖((1 : ℂ) + Complex.exp (Complex.I * x)) - ((1 : ℂ) + Complex.exp (Complex.I * y))‖ :=
          abs_norm_sub_norm_le _ _
      _ = ‖Complex.exp (Complex.I * x) - Complex.exp (Complex.I * y)‖ := by ring_nf
      _ = ‖Complex.exp (Complex.I * y) * (Complex.exp (Complex.I * ((x - y : ℝ) : ℂ)) - 1)‖ := by
          congr 1; rw [mul_sub, mul_one, ← Complex.exp_add]; congr 2; rw [Complex.ofReal_sub]; ring
      _ = 1 * ‖Complex.exp (Complex.I * ((x - y : ℝ) : ℂ)) - 1‖ := by
          rw [norm_mul, show Complex.I * (y : ℂ) = (y : ℂ) * Complex.I by ring, Complex.norm_exp_ofReal_mul_I]
      _ ≤ |x - y| := by
          rw [one_mul]; simpa [Real.norm_eq_abs] using (norm_exp_I_mul_ofReal_sub_one_le (x := x - y))
  exact (abs_rpow_sub_rpow_le (by unfold αR3; norm_num) (by unfold αR3; norm_num)
    (norm_nonneg _) (norm_nonneg _)).trans
    (Real.rpow_le_rpow (abs_nonneg _) h1 (by unfold αR3; norm_num))

/-- Shifted `Q`-grid discrepancy bound for `gPow αR3`:
`gridAvg Q (gPow αR3) θ ≤ IA αR3 + (2 * π / Q)^αR3`. -/
theorem gridAvg_gPow_le {Q : ℕ} (hQ : 0 < Q) (θ : ℝ) :
    gridAvg Q (gPow αR3) θ ≤ IA αR3 + (2 * π / (Q : ℝ)) ^ αR3 := by
  have hQR : (0 : ℝ) < Q := by exact_mod_cast hQ
  have hstep_pos : 0 < 2 * π / (Q : ℝ) := div_pos (by positivity) hQR
  have hcont : Continuous (gPow αR3) := gPow_continuous (by unfold αR3; norm_num)
  have hper_int : ∫ x in θ..(θ + 2 * π), gPow αR3 x = 2 * π * IA αR3 := by
    have h1 := (gPow_periodic αR3).intervalIntegral_add_eq θ (-π)
    have hlim : -π + 2 * π = π := by ring
    rw [hlim] at h1
    unfold IA; rw [h1]; field_simp [show (2 * π : ℝ) ≠ 0 by positivity]
  let pts : ℕ → ℝ := fun q => θ + 2 * π * (q : ℝ) / (Q : ℝ)
  have hsum_int : ∑ q ∈ range Q, ∫ x in pts q..pts (q + 1), gPow αR3 x = ∫ x in θ..(θ + 2 * π), gPow αR3 x := by
    have h := intervalIntegral.sum_integral_adjacent_intervals (a := pts) (n := Q)
      (fun q _ => hcont.intervalIntegrable (μ := volume) _ _)
    have h0 : pts 0 = θ := by simp [pts]
    have hQeq : pts Q = θ + 2 * π := by dsimp only [pts]; field_simp [hQR.ne']
    rw [h0, hQeq] at h; exact h
  have hcell : ∀ q ∈ range Q,
      (2 * π / (Q : ℝ)) * gPow αR3 (pts q) ≤
        (∫ x in pts q..pts (q + 1), gPow αR3 x) + (2 * π / (Q : ℝ)) * (2 * π / (Q : ℝ)) ^ αR3 := by
    intro q _
    have hdiff : pts (q + 1) - pts q = 2 * π / (Q : ℝ) := by dsimp only [pts]; push_cast; ring
    have hle : pts q ≤ pts (q + 1) := by linarith
    have hint_const : ∫ _x in pts q..pts (q + 1), (gPow αR3 (pts q) - (2 * π / (Q : ℝ)) ^ αR3) =
        (2 * π / (Q : ℝ)) * (gPow αR3 (pts q) - (2 * π / (Q : ℝ)) ^ αR3) := by
      rw [intervalIntegral.integral_const, smul_eq_mul, hdiff]
    have hpt : ∀ x ∈ Set.Icc (pts q) (pts (q + 1)),
        gPow αR3 (pts q) - (2 * π / (Q : ℝ)) ^ αR3 ≤ gPow αR3 x := by
      intro x hx
      have hhold := gPow_holder (pts q) x
      have habs : |pts q - x| ≤ 2 * π / (Q : ℝ) := by
        rw [abs_of_nonpos (by linarith [hx.1])]; linarith [hx.2, hdiff]
      have hpow := Real.rpow_le_rpow (abs_nonneg _) habs (by unfold αR3; norm_num : (0 : ℝ) ≤ αR3)
      linarith [(abs_le.mp hhold).2]
    have hmono := intervalIntegral.integral_mono_on hle
      (intervalIntegrable_const) (hcont.intervalIntegrable (μ := volume) _ _) hpt
    rw [hint_const] at hmono; linarith
  have htot := sum_le_sum hcell
  rw [← mul_sum, sum_add_distrib, hsum_int, hper_int, sum_const, card_range, nsmul_eq_mul] at htot
  unfold gridAvg
  have hpi : (0 : ℝ) < 2 * π := by positivity
  have hmul : (2 * π) * ((1 / (Q : ℝ)) * ∑ q ∈ range Q, gPow αR3 (pts q)) ≤
      (2 * π) * (IA αR3 + (2 * π / (Q : ℝ)) ^ αR3) := by
    have hL : (2 * π / (Q : ℝ)) * ∑ q ∈ range Q, gPow αR3 (pts q) =
        (2 * π) * ((1 / (Q : ℝ)) * ∑ q ∈ range Q, gPow αR3 (pts q)) := by ring
    have hR : 2 * π * IA αR3 + (Q : ℝ) * (2 * π / (Q : ℝ) * (2 * π / (Q : ℝ)) ^ αR3) =
        (2 * π) * (IA αR3 + (2 * π / (Q : ℝ)) ^ αR3) := by field_simp [hQR.ne']
    linarith
  exact le_of_mul_le_mul_left hmul hpi

/-! ## 4. Coordinatewise Factorization over `φ : Fin n → ZMod (Qmod n)` & Liu Eq. (1) -/

/-- Exact angle `x_i(k, φ) = 2π (φ_i / Q + k w_i / P)`. -/
noncomputable def xAngle (n P : ℕ) (w : Fin n → ℤ) (k : ℕ) (φ : Fin n → ZMod (Qmod n)) (i : Fin n) : ℝ :=
  2 * π * (((φ i).val : ℝ) / (Qmod n : ℝ) + ((k : ℝ) * (w i : ℝ)) / (P : ℝ))

/-- Fourier term `J(k, φ) = e(-k t / P) * ∏_i (1 + exp(i x_i(k, φ)))`. -/
noncomputable def Jval (n P : ℕ) (w : Fin n → ℤ) (t : ℤ) (k : ℕ) (φ : Fin n → ZMod (Qmod n)) : ℂ :=
  cis1 (-((k : ℝ) * (t : ℝ)) / (P : ℝ)) * ∏ i : Fin n, ((1 : ℂ) + Complex.exp (Complex.I * xAngle n P w k φ i))

/-- Log-score `λ(k, φ) = ∑_i log_2(f_n(x_i(k, φ))^2 / Z_n)`. -/
noncomputable def lamVal (n P : ℕ) (w : Fin n → ℤ) (k : ℕ) (φ : Fin n → ZMod (Qmod n)) : ℝ :=
  ∑ i : Fin n, Real.logb 2 ((fFun n (xAngle n P w k φ i)) ^ 2 / ZFun n)

/-- Degree-`s` elementary symmetric polynomial `H_s(k, φ) = ∑_{|I|=s} ∏_{i ∈ I} c_n(x_i(k, φ))`. -/
noncomputable def HsVal (n P : ℕ) (w : Fin n → ℤ) (k : ℕ) (φ : Fin n → ZMod (Qmod n)) (s : ℕ) : ℝ :=
  ∑ I ∈ (univ : Finset (Fin n)).powersetCard s, ∏ i ∈ I, cFun n (xAngle n P w k φ i)

/-- Phase sum `S(φ) = ∑_{w(I) ≡ t (mod P)} e(φ(I) / Q)`. -/
noncomputable def SPhi (n P : ℕ) (w : Fin n → ℤ) (t : ℤ) (φ : Fin n → ZMod (Qmod n)) : ℂ :=
  ∑ I ∈ univ.filter (fun I : Finset (Fin n) => (∑ i ∈ I, w i) % P = t % P),
    cis1 ((∑ i ∈ I, ((φ i).val : ℝ)) / (Qmod n : ℝ))

/-- Product-of-averages factorization over independent coordinates `φ : Fin n → ZMod Q`. -/
theorem avg_prod_coord {n Q : ℕ} [NeZero Q] (g : Fin n → ZMod Q → ℝ) :
    (1 / (Q : ℝ) ^ n) * ∑ φ : Fin n → ZMod Q, ∏ i : Fin n, g i (φ i) =
      ∏ i : Fin n, ((1 / (Q : ℝ)) * ∑ q : ZMod Q, g i q) := by
  have hQ : (0 : ℝ) < Q := by exact_mod_cast NeZero.pos Q
  rw [← Fintype.prod_sum, prod_mul_distrib, prod_const, card_univ, Fintype.card_fin]
  rw [one_div_pow]

/-- Converting a `ZMod Q` sum to a `range Q` `gridAvg`. -/
private lemma avg_zmod_eq_gridAvg {Q : ℕ} [NeZero Q] (h : ℝ → ℝ) (θ : ℝ) :
    (1 / (Q : ℝ)) * ∑ q : ZMod Q, h (2 * π * ((q.val : ℝ) / (Q : ℝ) + θ)) =
      gridAvg Q h (2 * π * θ) := by
  unfold gridAvg
  congr 1
  rw [← Fin.sum_univ_eq_sum_range (fun q : ℕ => h (2 * π * θ + 2 * π * (q : ℝ) / (Q : ℝ)))]
  let e : ZMod Q ≃ Fin Q :=
    { toFun := fun q => ⟨q.val, ZMod.val_lt q⟩
      invFun := fun i => (i.val : ZMod Q)
      left_inv := fun q => ZMod.natCast_zmod_val q
      right_inv := fun i => Fin.ext (ZMod.val_natCast_of_lt i.isLt) }
  refine Fintype.sum_equiv e _ _ fun q => ?_
  change h (2 * π * ((q.val : ℝ) / (Q : ℝ) + θ)) = h (2 * π * θ + 2 * π * (q.val : ℝ) / (Q : ℝ))
  congr 1; ring

/-- Unit expectation `E_φ[2^{λ(k, φ)}] = 1` for every `n ≥ 1`, `P > 0`, `k`. -/
theorem avg_two_rpow_lam {n P : ℕ} (hn : 1 ≤ n)
    (htail : 2 * ∑' j : ℕ, |rHs (n + j + 1)| ≤ epsR n) (w : Fin n → ℤ) (k : ℕ) :
    (1 / (Qmod n : ℝ) ^ n) * ∑ φ : Fin n → ZMod (Qmod n), (2 : ℝ) ^ (lamVal n P w k φ) = 1 := by
  have hfactor : ∀ φ : Fin n → ZMod (Qmod n),
      (2 : ℝ) ^ (lamVal n P w k φ) = ∏ i : Fin n, ((fFun n (xAngle n P w k φ i)) ^ 2 / ZFun n) := fun φ => by
    unfold lamVal
    rw [Real.rpow_sum_of_pos (by norm_num)]
    refine prod_congr rfl fun i _ => ?_
    exact Real.rpow_logb (by norm_num) (by norm_num) (div_pos (sq_pos_of_pos (fFun_pos htail _)) (ZFun_pos n))
  simp_rw [hfactor]
  unfold xAngle
  rw [avg_prod_coord (g := fun i q => (fFun n (2 * π * ((q.val : ℝ) / (Qmod n : ℝ) + ((k : ℝ) * (w i : ℝ)) / P))) ^ 2 / ZFun n)]
  refine prod_eq_one fun i _ => ?_
  rw [avg_zmod_eq_gridAvg (fun x => (fFun n x) ^ 2 / ZFun n)]
  exact gridAvg_fFun_sq_div_Z (two_mul_lt_Qmod hn) _

/-- **Liu eq. (1) Moment Bound**:
`E_φ[|J(k, φ)|^2 * 2^{-γ λ(k, φ)}] ≤ ((1 + ε_n)^{2γ} * I(α)^γ * (I(α) + (2π / Qmod n)^α))^n`. -/
theorem avg_J_sq_mul_two_neg_gamma_lam {n P : ℕ}
    (htail : 2 * ∑' j : ℕ, |rHs (n + j + 1)| ≤ epsR n) (w : Fin n → ℤ) (t : ℤ) (k : ℕ) :
    (1 / (Qmod n : ℝ) ^ n) * ∑ φ : Fin n → ZMod (Qmod n),
        ‖Jval n P w t k φ‖ ^ 2 * (2 : ℝ) ^ (-γR3 * lamVal n P w k φ) ≤
      ((1 + epsR n) ^ (2 * γR3) * (IA αR3) ^ γR3 * (IA αR3 + (2 * π / (Qmod n : ℝ)) ^ αR3)) ^ n := by
  have hQ0 : 0 < Qmod n := NeZero.pos _
  have hfactor : ∀ φ : Fin n → ZMod (Qmod n),
      ‖Jval n P w t k φ‖ ^ 2 * (2 : ℝ) ^ (-γR3 * lamVal n P w k φ) =
      ∏ i : Fin n, (gPow 2 (xAngle n P w k φ i) *
        (fFun n (xAngle n P w k φ i)) ^ (-(2 * γR3)) * (ZFun n) ^ γR3) := fun φ => by
    unfold Jval lamVal
    rw [norm_mul, norm_cis1, one_mul, norm_prod, mul_sum, Real.rpow_sum_of_pos (by norm_num),
      ← Finset.prod_pow, ← prod_mul_distrib]
    refine prod_congr rfl fun i _ => ?_
    have hfp : 0 < fFun n (xAngle n P w k φ i) := fFun_pos htail _
    have hZp : 0 < ZFun n := ZFun_pos n
    have h1 : (2 : ℝ) ^ (-γR3 * Real.logb 2 ((fFun n (xAngle n P w k φ i)) ^ 2 / ZFun n)) =
        (fFun n (xAngle n P w k φ i)) ^ (-(2 * γR3)) * (ZFun n) ^ γR3 := by
      rw [mul_comm (-γR3), Real.rpow_mul (by norm_num),
        Real.rpow_logb (by norm_num) (by norm_num) (div_pos (sq_pos_of_pos hfp) hZp),
        Real.div_rpow (sq_nonneg _) hZp.le, Real.rpow_neg hZp.le, div_inv_eq_mul,
        ← Real.rpow_natCast (fFun n _) 2, ← Real.rpow_mul hfp.le]
      congr 2; push_cast; ring
    have h2 : ‖(1 : ℂ) + Complex.exp (Complex.I * xAngle n P w k φ i)‖ ^ 2 = gPow 2 (xAngle n P w k φ i) := by
      unfold gPow; exact (Real.rpow_natCast _ 2).symm
    rw [h1, h2, mul_assoc]
  simp_rw [hfactor]
  unfold xAngle
  rw [avg_prod_coord (g := fun i q =>
    gPow 2 (2 * π * ((q.val : ℝ) / (Qmod n : ℝ) + ((k : ℝ) * (w i : ℝ)) / P)) *
    (fFun n (2 * π * ((q.val : ℝ) / (Qmod n : ℝ) + ((k : ℝ) * (w i : ℝ)) / P))) ^ (-(2 * γR3)) * (ZFun n) ^ γR3)]
  calc ∏ i : Fin n, ((1 / (Qmod n : ℝ)) * ∑ q : ZMod (Qmod n),
          gPow 2 (2 * π * ((q.val : ℝ) / (Qmod n : ℝ) + ((k : ℝ) * (w i : ℝ)) / P)) *
          (fFun n (2 * π * ((q.val : ℝ) / (Qmod n : ℝ) + ((k : ℝ) * (w i : ℝ)) / P))) ^ (-(2 * γR3)) * (ZFun n) ^ γR3)
      ≤ ∏ _i : Fin n, ((1 + epsR n) ^ (2 * γR3) * (IA αR3) ^ γR3 * (IA αR3 + (2 * π / (Qmod n : ℝ)) ^ αR3)) := by
        have hprod_le : ∀ (s : Finset (Fin n)) (f g : Fin n → ℝ),
            (∀ i ∈ s, 0 ≤ f i) → (∀ i ∈ s, f i ≤ g i) → ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := fun s f g hf hfg => by
          classical
          induction s using Finset.induction_on with
          | empty => simp
          | insert a s ha ih =>
            rw [prod_insert ha, prod_insert ha]
            exact mul_le_mul (hfg a (mem_insert_self a s))
              (ih (fun i hi => hf i (mem_insert_of_mem hi)) (fun i hi => hfg i (mem_insert_of_mem hi)))
              (prod_nonneg fun i hi => hf i (mem_insert_of_mem hi))
              ((hf a (mem_insert_self a s)).trans (hfg a (mem_insert_self a s)))
        apply hprod_le
        · intro i _
          refine mul_nonneg (by positivity) (sum_nonneg fun q _ => ?_)
          have := ZFun_pos n
          have := fFun_pos htail (2 * π * ((q.val : ℝ) / (Qmod n : ℝ) + ((k : ℝ) * (w i : ℝ)) / P))
          unfold gPow; positivity
        · intro i _
          rw [avg_zmod_eq_gridAvg (fun x => gPow 2 x * (fFun n x) ^ (-(2 * γR3)) * (ZFun n) ^ γR3)]
          set θi : ℝ := 2 * π * (((k : ℝ) * (w i : ℝ)) / P)
          have hstep : gridAvg (Qmod n) (fun x => gPow 2 x * (fFun n x) ^ (-(2 * γR3)) * (ZFun n) ^ γR3) θi ≤
              (1 + epsR n) ^ (2 * γR3) * (IA αR3) ^ γR3 * gridAvg (Qmod n) (gPow αR3) θi := by
            unfold gridAvg
            rw [mul_left_comm]
            refine mul_le_mul_of_nonneg_left ?_ (div_nonneg zero_le_one (Nat.cast_nonneg _))
            rw [mul_sum]
            exact sum_le_sum fun q _ => M2_mul_f_neg_two_gamma htail _
          exact hstep.trans (mul_le_mul_of_nonneg_left (gridAvg_gPow_le hQ0 θi) (by
            have := IA_pos (a := αR3) (by unfold αR3; norm_num)
            have := epsR_pos n; positivity))
    _ = _ := by rw [prod_const, card_univ, Fintype.card_fin]

/-- Exact second moment `E_φ[H_s(k, φ)^2] = C(n, s) * v_n^s = VsFun n s`. -/
theorem avg_Hs_sq {n P : ℕ} (hn : 1 ≤ n) (w : Fin n → ℤ) (k s : ℕ) :
    (1 / (Qmod n : ℝ) ^ n) * ∑ φ : Fin n → ZMod (Qmod n), (HsVal n P w k φ s) ^ 2 = VsFun n s := by
  set Sset := (univ : Finset (Fin n)).powersetCard s
  have hexp : ∀ φ : Fin n → ZMod (Qmod n),
      (HsVal n P w k φ s) ^ 2 =
      ∑ I ∈ Sset, ∑ J ∈ Sset, ∏ i : Fin n,
        (if i ∈ I then cFun n (xAngle n P w k φ i) else 1) *
        (if i ∈ J then cFun n (xAngle n P w k φ i) else 1) := fun φ => by
    unfold HsVal
    rw [sq, sum_mul]
    refine sum_congr rfl fun I _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun J _ => ?_
    rw [prod_mul_distrib, prod_ite_mem, prod_ite_mem, univ_inter, univ_inter]
  simp_rw [hexp]
  rw [sum_comm]
  simp_rw [sum_comm (s := univ) (t := Sset)]
  rw [mul_sum]
  have hterm : ∀ I ∈ Sset, (1 / (Qmod n : ℝ) ^ n) * ∑ J ∈ Sset, ∑ φ : Fin n → ZMod (Qmod n),
      ∏ i : Fin n, ((if i ∈ I then cFun n (xAngle n P w k φ i) else 1) *
        (if i ∈ J then cFun n (xAngle n P w k φ i) else 1)) = (vFun n) ^ s := by
    intro I hI
    rw [mul_sum]
    have hIJ : ∀ J ∈ Sset, (1 / (Qmod n : ℝ) ^ n) * ∑ φ : Fin n → ZMod (Qmod n),
        ∏ i : Fin n, ((if i ∈ I then cFun n (xAngle n P w k φ i) else 1) *
          (if i ∈ J then cFun n (xAngle n P w k φ i) else 1)) =
        if J = I then (vFun n) ^ s else 0 := by
      intro J hJ
      unfold xAngle
      rw [avg_prod_coord (g := fun i q =>
        (if i ∈ I then cFun n (2 * π * ((q.val : ℝ) / (Qmod n : ℝ) + ((k : ℝ) * (w i : ℝ)) / P)) else 1) *
        (if i ∈ J then cFun n (2 * π * ((q.val : ℝ) / (Qmod n : ℝ) + ((k : ℝ) * (w i : ℝ)) / P)) else 1))]
      by_cases hEq : J = I
      · subst hEq
        simp only [↓reduceIte]
        have hcoord : ∀ i : Fin n,
            (1 / (Qmod n : ℝ)) * ∑ q : ZMod (Qmod n),
              (if i ∈ J then cFun n (2 * π * ((q.val : ℝ) / (Qmod n : ℝ) + ((k : ℝ) * (w i : ℝ)) / P)) else 1) *
              (if i ∈ J then cFun n (2 * π * ((q.val : ℝ) / (Qmod n : ℝ) + ((k : ℝ) * (w i : ℝ)) / P)) else 1) =
            if i ∈ J then vFun n else 1 := fun i => by
          by_cases hi : i ∈ J
          · simp only [hi, ↓reduceIte, ← sq]
            rw [avg_zmod_eq_gridAvg (fun x => (cFun n x) ^ 2)]
            exact gridAvg_cFun_sq (two_mul_lt_Qmod hn) _
          · simp only [hi, ↓reduceIte, mul_one, sum_const, card_univ, ZMod.card, nsmul_eq_mul]
            exact one_div_mul_cancel (by exact_mod_cast (NeZero.pos (Qmod n)).ne')
        simp_rw [hcoord, prod_ite_mem, univ_inter, prod_const, (mem_powersetCard.mp hJ).2]
      · simp only [hEq, ↓reduceIte]
        have hdiff : ∃ i : Fin n, (i ∈ I ∧ i ∉ J) ∨ (i ∉ I ∧ i ∈ J) := by
          by_contra hall; push Not at hall
          apply hEq; ext i; exact ⟨fun h => by_contra fun hni => (hall i).2 hni h, fun h => (hall i).1 h⟩
        obtain ⟨i0, hi0⟩ := hdiff
        refine prod_eq_zero (mem_univ i0) ?_
        rcases hi0 with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · simp only [h1, h2, ↓reduceIte, mul_one]
          rw [avg_zmod_eq_gridAvg (cFun n)]
          exact gridAvg_cFun (by have := two_mul_lt_Qmod hn; omega) _
        · simp only [h1, h2, ↓reduceIte, one_mul]
          rw [avg_zmod_eq_gridAvg (cFun n)]
          exact gridAvg_cFun (by have := two_mul_lt_Qmod hn; omega) _
    rw [sum_congr rfl hIJ, sum_ite_eq' Sset I, ite_eq_left_iff.mpr fun h => absurd hI h]
  rw [sum_congr rfl hterm, sum_const, card_powersetCard, card_univ, Fintype.card_fin, nsmul_eq_mul]
  rfl

/-- Exact character orthogonality identity `S(φ) = (1 / P) * ∑_{k < P} J(k, φ)`. -/
theorem SPhi_eq_avg_J {n P : ℕ} (hP : 0 < P) (w : Fin n → ℤ) (t : ℤ) (φ : Fin n → ZMod (Qmod n)) :
    SPhi n P w t φ = (1 / (P : ℂ)) * ∑ k ∈ range P, Jval n P w t k φ := by
  have hPR : (P : ℝ) ≠ 0 := by exact_mod_cast hP.ne'
  have hPC : (P : ℂ) ≠ 0 := by exact_mod_cast hP.ne'
  have hexp : ∀ k : ℕ, Jval n P w t k φ =
      ∑ I : Finset (Fin n),
        cis1 ((∑ i ∈ I, ((φ i).val : ℝ)) / (Qmod n : ℝ)) *
        cis1 ((((∑ i ∈ I, w i) - t : ℤ) : ℝ) * (k : ℝ) / (P : ℝ)) := fun k => by
    unfold Jval
    have hcomm : (∏ i : Fin n, ((1 : ℂ) + Complex.exp (Complex.I * xAngle n P w k φ i))) =
        ∏ i : Fin n, (Complex.exp (Complex.I * xAngle n P w k φ i) + 1) :=
      prod_congr rfl fun _ _ => add_comm _ _
    rw [hcomm, Fintype.prod_add, mul_sum]
    refine sum_congr rfl fun I _ => ?_
    simp only [prod_const_one, mul_one]
    have hprod : ∏ i ∈ I, Complex.exp (Complex.I * xAngle n P w k φ i) =
        cis1 ((∑ i ∈ I, ((φ i).val : ℝ)) / (Qmod n : ℝ) + ((k : ℝ) * ((∑ i ∈ I, w i : ℤ) : ℝ)) / (P : ℝ)) := by
      rw [← Complex.exp_sum]
      unfold cis1 xAngle
      congr 1
      simp only [Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_div, Complex.ofReal_natCast,
        Complex.ofReal_intCast, Complex.ofReal_ofNat, Int.cast_sum, Complex.ofReal_sum, mul_add,
        sum_add_distrib, ← mul_sum, ← sum_div]
      ring
    rw [hprod, ← cis1_add, ← cis1_add]
    congr 1; push_cast; ring
  simp_rw [hexp]
  rw [sum_comm, mul_sum]
  have horth : ∀ I : Finset (Fin n),
      (1 / (P : ℂ)) * ∑ k ∈ range P,
        cis1 ((∑ i ∈ I, ((φ i).val : ℝ)) / (Qmod n : ℝ)) *
        cis1 ((((∑ i ∈ I, w i) - t : ℤ) : ℝ) * (k : ℝ) / (P : ℝ)) =
      if (∑ i ∈ I, w i) % P = t % P then cis1 ((∑ i ∈ I, ((φ i).val : ℝ)) / (Qmod n : ℝ)) else 0 := fun I => by
    rw [← mul_sum, mul_left_comm]
    set diff : ℤ := (∑ i ∈ I, w i) - t
    by_cases hdvd : (P : ℤ) ∣ diff
    · have hmod : (∑ i ∈ I, w i) % P = t % P := by
        rw [Int.emod_eq_emod_iff_emod_sub_eq_zero, ← Int.dvd_iff_emod_eq_zero]; exact hdvd
      simp only [hmod, ↓reduceIte]
      obtain ⟨c, hc⟩ := hdvd
      have hone : ∀ k ∈ range P, cis1 ((diff : ℝ) * (k : ℝ) / (P : ℝ)) = 1 := fun k _ => by
        have heq : (diff : ℝ) * (k : ℝ) / (P : ℝ) = ((c * k : ℤ) : ℝ) := by
          rw [hc]; push_cast; field_simp [hPR]
        rw [heq]; unfold cis1
        have harg : 2 * ↑π * Complex.I * (((c * k : ℤ) : ℝ) : ℂ) = ((c * k : ℤ) : ℂ) * (2 * ↑π * Complex.I) := by
          push_cast; ring
        rw [harg, Complex.exp_int_mul_two_pi_mul_I]
      rw [sum_congr rfl hone, sum_const, card_range, nsmul_eq_mul, mul_one, one_div_mul_cancel hPC, mul_one]
    · have hmod : (∑ i ∈ I, w i) % P ≠ t % P := by
        intro h; apply hdvd
        rw [Int.dvd_iff_emod_eq_zero]; exact Int.emod_eq_emod_iff_emod_sub_eq_zero.mp h
      simp only [hmod, ↓reduceIte]
      set r : ℤ := diff % P
      have hr0 : r ≠ 0 := fun h => hdvd (Int.dvd_iff_emod_eq_zero.mpr h)
      have hr_nn : 0 ≤ r := Int.emod_nonneg diff (by exact_mod_cast hP.ne')
      have hr_lt : r < P := Int.emod_lt_of_pos diff (by exact_mod_cast hP)
      have hr_abs : r.natAbs < P := by omega
      have hcongr : ∀ k ∈ range P, cis1 ((diff : ℝ) * (k : ℝ) / (P : ℝ)) = cis1 ((r : ℝ) * (k : ℝ) / (P : ℝ)) := fun k _ => by
        have hdiv : diff = (P : ℤ) * (diff / P) + r := by
          have := Int.emod_add_mul_ediv diff P; linarith
        have heq : (diff : ℝ) * (k : ℝ) / (P : ℝ) = ((diff / P * k : ℤ) : ℝ) + (r : ℝ) * (k : ℝ) / (P : ℝ) := by
          conv_lhs => rw [hdiv]
          push_cast; field_simp [hPR]
        rw [heq, cis1_add]
        have hone : cis1 ((diff / P * k : ℤ) : ℝ) = 1 := by
          unfold cis1
          have harg : 2 * ↑π * Complex.I * (((diff / P * k : ℤ) : ℝ) : ℂ) =
              ((diff / P * k : ℤ) : ℂ) * (2 * ↑π * Complex.I) := by push_cast; ring
          rw [harg, Complex.exp_int_mul_two_pi_mul_I]
        rw [hone, one_mul]
      rw [sum_congr rfl hcongr, sum_cis1_grid_eq_zero hP hr0 hr_abs, mul_zero, mul_zero]
  rw [sum_congr rfl (fun I _ => horth I), ← sum_filter]
  rfl

end SS.Fast.Harmonic

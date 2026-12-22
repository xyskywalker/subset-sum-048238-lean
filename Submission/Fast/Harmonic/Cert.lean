import Submission.Fast.Harmonic.FourierCore
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

/-!
# Zero-Gamma Witnessed Integer-Interval Certificate for `LM08-R3` (`24119 / 50000 = 0.48238`)

Uses flat literal `ℕ` witness lists (`LnWit`, `SWit`) verified in $O(1)$-depth kernel reduction
via `decide +kernel` at fixed scale `CS = 10^12`:

1. `LnWit` / `checkLn`: 13-term `artanh` series (`Real.hasSum_log_sub_log_of_abs_lt_one`) enclosing
   `Real.log (p / q)` on `[1, 2]` to `< 2e-11`, giving `logb 2` and `2^x` brackets for all R3
   Pillar A and Pillar B (`cfgR3`) constants (zero legacy `Score.Pow` dependency!).
2. `SWit` / `checkS`: 40-term Fourier recurrence `uSeq` + 3-step alternating midpoint telescoping
   (`FourierCore.S_telescoping_bounds`) enclosing `S(a/2)` and `CA a = a - log_2 S(a/2)` to `< 4e-8`
   (zero Gamma/Beta/Legendre/Euler-`E_j`!).
3. Certified Pillar A and Pillar B (`cfgR3`) inequalities (`cert_moment_neg`, `cert_vStar_bounds`,
   `cert_lem31`, `cert_sketch_sparse`, `cert_TR3_lt_out`, `cert_cfgR3_rates`).
-/

open Finset Real

namespace SS.Fast.Harmonic

/-! ## 1. Fixed Scale `CS = 10^12` & Elementary Division Lemmas -/

/-- Fixed scale `CS = 10^12`. -/
abbrev CS : ℕ := 1000000000000

private lemma nat_div_le_real (a b : ℕ) (hb : 0 < b) : ((a / b : ℕ) : ℝ) ≤ (a : ℝ) / (b : ℝ) := by
  rw [le_div_iff₀ (by exact_mod_cast hb : (0 : ℝ) < b)]
  exact_mod_cast Nat.div_mul_le_self a b

private lemma real_le_nat_cdiv (a b : ℕ) (hb : 0 < b) :
    (a : ℝ) / (b : ℝ) ≤ (((a + b - 1) / b : ℕ) : ℝ) := by
  rw [div_le_iff₀ (by exact_mod_cast hb : (0 : ℝ) < b)]
  have h : a ≤ (a + b - 1) / b * b := by
    have hmod := Nat.div_add_mod (a + b - 1) b
    rw [Nat.mul_comm] at hmod
    have hlt := Nat.mod_lt (a + b - 1) hb
    omega
  exact_mod_cast h

/-! ## 2. Exact `artanh` Series Bounds & Flat Witnessed `checkLn` -/

/-- Exact truncated `artanh` bounds for `Real.log x` (`1 ≤ x ≤ 2`, `y = (x - 1) / (x + 1)`). -/
theorem log_artanh_bounds {x : ℝ} (hx1 : 1 ≤ x) (_hx2 : x ≤ 2) (K : ℕ) :
    let y := (x - 1) / (x + 1)
    (∑ k ∈ range K, 2 * (1 / ((2 * k + 1 : ℕ) : ℝ)) * y ^ (2 * k + 1)) ≤ Real.log x ∧
    Real.log x ≤ (∑ k ∈ range K, 2 * (1 / ((2 * k + 1 : ℕ) : ℝ)) * y ^ (2 * k + 1)) +
      2 * y ^ (2 * K + 1) / (((2 * K + 1 : ℕ) : ℝ) * (1 - y ^ 2)) := by
  intro y
  have hy0 : 0 ≤ y := div_nonneg (by linarith) (by linarith)
  have hy_lt : y < 1 := by dsimp only [y]; rw [div_lt_one (by linarith)]; linarith
  have hy_abs : |y| < 1 := by rwa [abs_of_nonneg hy0]
  have hlog_eq : Real.log (1 + y) - Real.log (1 - y) = Real.log x := by
    have h1p : 1 + y = 2 * x / (x + 1) := by dsimp only [y]; field_simp [show x + 1 ≠ 0 by linarith]; ring
    have h1m : 1 - y = 2 / (x + 1) := by dsimp only [y]; field_simp [show x + 1 ≠ 0 by linarith]; ring
    rw [← Real.log_div (by rw [h1p]; positivity) (by rw [h1m]; positivity), h1p, h1m]
    congr 1; field_simp [show x + 1 ≠ 0 by linarith]
  have hsum := Real.hasSum_log_sub_log_of_abs_lt_one hy_abs
  rw [hlog_eq] at hsum
  have hsum' : HasSum (fun k : ℕ => 2 * (1 / ((2 * k + 1 : ℕ) : ℝ)) * y ^ (2 * k + 1)) (Real.log x) := by
    convert hsum using 1; funext k; push_cast; rfl
  have hsplit := hsum'.summable.sum_add_tsum_nat_add K
  rw [hsum'.tsum_eq] at hsplit
  have hterm_nn : ∀ k : ℕ, 0 ≤ 2 * (1 / ((2 * k + 1 : ℕ) : ℝ)) * y ^ (2 * k + 1) := fun k => by positivity
  constructor
  · have htail_nn : 0 ≤ ∑' k : ℕ, 2 * (1 / ((2 * (k + K) + 1 : ℕ) : ℝ)) * y ^ (2 * (k + K) + 1) :=
      tsum_nonneg fun k => hterm_nn (k + K)
    linarith
  · have hy2_lt : y ^ 2 < 1 := by nlinarith
    have hgeom : Summable (fun k : ℕ => (2 * y ^ (2 * K + 1) / ((2 * K + 1 : ℕ) : ℝ)) * (y ^ 2) ^ k) :=
      (summable_geometric_of_lt_one (sq_nonneg y) hy2_lt).mul_left _
    have htail_le : (∑' k : ℕ, 2 * (1 / ((2 * (k + K) + 1 : ℕ) : ℝ)) * y ^ (2 * (k + K) + 1)) ≤
        ∑' k : ℕ, (2 * y ^ (2 * K + 1) / ((2 * K + 1 : ℕ) : ℝ)) * (y ^ 2) ^ k := by
      refine Summable.tsum_le_tsum (fun k => ?_) ((summable_nat_add_iff K).mpr hsum'.summable) hgeom
      have hpow : y ^ (2 * (k + K) + 1) = y ^ (2 * K + 1) * (y ^ 2) ^ k := by
        rw [← pow_mul, ← pow_add]; congr 1; omega
      have hden : ((2 * K + 1 : ℕ) : ℝ) ≤ ((2 * (k + K) + 1 : ℕ) : ℝ) := by
        exact_mod_cast (show 2 * K + 1 ≤ 2 * (k + K) + 1 by omega)
      rw [hpow]
      have h1 : 1 / ((2 * (k + K) + 1 : ℕ) : ℝ) ≤ 1 / ((2 * K + 1 : ℕ) : ℝ) :=
        one_div_le_one_div_of_le (by positivity) hden
      have hmul := mul_le_mul_of_nonneg_left h1 (by norm_num : (0 : ℝ) ≤ 2)
      have hmul2 := mul_le_mul_of_nonneg_right hmul (by positivity : 0 ≤ y ^ (2 * K + 1) * (y ^ 2) ^ k)
      calc 2 * (1 / ((2 * (k + K) + 1 : ℕ) : ℝ)) * (y ^ (2 * K + 1) * (y ^ 2) ^ k)
          ≤ 2 * (1 / ((2 * K + 1 : ℕ) : ℝ)) * (y ^ (2 * K + 1) * (y ^ 2) ^ k) := hmul2
        _ = 2 * y ^ (2 * K + 1) / ((2 * K + 1 : ℕ) : ℝ) * (y ^ 2) ^ k := by ring
    have hgeom_val : (∑' k : ℕ, (2 * y ^ (2 * K + 1) / ((2 * K + 1 : ℕ) : ℝ)) * (y ^ 2) ^ k) =
        2 * y ^ (2 * K + 1) / (((2 * K + 1 : ℕ) : ℝ) * (1 - y ^ 2)) := by
      rw [tsum_mul_left, tsum_geometric_of_lt_one (sq_nonneg y) hy2_lt]
      field_simp [show ((2 * K + 1 : ℕ) : ℝ) ≠ 0 by positivity, show 1 - y ^ 2 ≠ 0 by linarith]
    linarith

/-- Flat witness record certifying `sLo / CS ≤ Real.log (p / q) ≤ sHi / CS`. -/
structure LnWit where
  p : ℕ
  q : ℕ
  yLo : ℕ
  yHi : ℕ
  y2Lo : ℕ
  y2Hi : ℕ
  sLo : ℕ
  sHi : ℕ
  pws : List (ℕ × ℕ)

def checkPws (y2Lo y2Hi : ℕ) : List (ℕ × ℕ) → Bool
  | [] => false
  | [_] => true
  | (l0, h0) :: (l1, h1) :: rest =>
    decide (l1 * CS ≤ l0 * y2Lo) &&
    decide (h0 * y2Hi ≤ h1 * CS) &&
    checkPws y2Lo y2Hi ((l1, h1) :: rest)

def sumPwsLo (k : ℕ) : List (ℕ × ℕ) → ℕ
  | [] => 0
  | [_] => 0
  | (l, _) :: rest => (2 * l) / (2 * k + 1) + sumPwsLo (k + 1) rest

def sumPwsHi (k : ℕ) : List (ℕ × ℕ) → ℕ
  | [] => 0
  | [_] => 0
  | (_, h) :: rest => (2 * h + 2 * k) / (2 * k + 1) + sumPwsHi (k + 1) rest

def lastHi : List (ℕ × ℕ) → ℕ
  | [] => 0
  | [(_, h)] => h
  | _ :: rest => lastHi rest

def checkLn (w : LnWit) : Bool :=
  match w.pws with
  | [] => false
  | (l0, h0) :: _ =>
    let K := w.pws.length - 1
    let den := (2 * K + 1) * (CS - w.y2Hi)
    decide (0 < w.q) &&
    decide (w.q ≤ w.p) &&
    decide (w.p ≤ 2 * w.q) &&
    decide (w.yLo * (w.p + w.q) ≤ CS * (w.p - w.q)) &&
    decide (CS * (w.p - w.q) ≤ w.yHi * (w.p + w.q)) &&
    decide (w.y2Lo * CS ≤ w.yLo * w.yLo) &&
    decide (w.yHi * w.yHi ≤ w.y2Hi * CS) &&
    decide (w.y2Hi < CS) &&
    decide (l0 ≤ w.yLo) &&
    decide (w.yHi ≤ h0) &&
    checkPws w.y2Lo w.y2Hi w.pws &&
    decide (w.sLo ≤ sumPwsLo 0 w.pws) &&
    decide (sumPwsHi 0 w.pws + (2 * lastHi w.pws * CS + den - 1) / den ≤ w.sHi)

private lemma checkPws_sound {y : ℝ} (hy0 : 0 ≤ y) {y2Lo y2Hi : ℕ}
    (hy2L : (y2Lo : ℝ) / CS ≤ y ^ 2) (hy2H : y ^ 2 ≤ (y2Hi : ℝ) / CS) :
    ∀ (pws : List (ℕ × ℕ)) (k : ℕ),
      checkPws y2Lo y2Hi pws = true →
      (∀ l0 h0, pws.head? = some (l0, h0) →
        (l0 : ℝ) / CS ≤ y ^ (2 * k + 1) ∧ y ^ (2 * k + 1) ≤ (h0 : ℝ) / CS) →
      (sumPwsLo k pws : ℝ) / CS ≤
        (∑ j ∈ range (pws.length - 1), 2 * (1 / ((2 * (k + j) + 1 : ℕ) : ℝ)) * y ^ (2 * (k + j) + 1)) ∧
      (∑ j ∈ range (pws.length - 1), 2 * (1 / ((2 * (k + j) + 1 : ℕ) : ℝ)) * y ^ (2 * (k + j) + 1)) ≤
        (sumPwsHi k pws : ℝ) / CS ∧
      y ^ (2 * (k + (pws.length - 1)) + 1) ≤ (lastHi pws : ℝ) / CS
  | [], _, hchk, _ => by simp [checkPws] at hchk
  | [(l0, h0)], k, _, hhd => by
    have h0 := hhd l0 h0 rfl
    simp only [List.length_singleton, Nat.sub_self, range_zero, sum_empty, sumPwsLo, sumPwsHi,
      lastHi, Nat.cast_zero, zero_div, Nat.add_zero]
    exact ⟨le_rfl, le_rfl, h0.2⟩
  | (l0, h0) :: (l1, h1) :: rest, k, hchk, hhd => by
    have hCS : (0 : ℝ) < CS := by norm_num
    simp only [checkPws, Bool.and_eq_true, decide_eq_true_eq] at hchk
    obtain ⟨⟨hl1_le, hh1_ge⟩, hchk_rest⟩ := hchk
    obtain ⟨hl0, hh0⟩ := hhd l0 h0 rfl
    have hl1 : (l1 : ℝ) / CS ≤ y ^ (2 * (k + 1) + 1) := by
      have hpow : y ^ (2 * (k + 1) + 1) = y ^ (2 * k + 1) * y ^ 2 := by
        rw [← pow_add, show 2 * k + 1 + 2 = 2 * (k + 1) + 1 by omega]
      have hR : (l1 : ℝ) * CS ≤ (l0 : ℝ) * y2Lo := by exact_mod_cast hl1_le
      rw [hpow]
      calc (l1 : ℝ) / CS ≤ ((l0 : ℝ) / CS) * ((y2Lo : ℝ) / CS) := by
            rw [div_mul_div_comm, div_le_div_iff₀ hCS (mul_pos hCS hCS)]; nlinarith
        _ ≤ y ^ (2 * k + 1) * y ^ 2 := mul_le_mul hl0 hy2L (by positivity) (pow_nonneg hy0 _)
    have hh1 : y ^ (2 * (k + 1) + 1) ≤ (h1 : ℝ) / CS := by
      have hpow : y ^ (2 * (k + 1) + 1) = y ^ (2 * k + 1) * y ^ 2 := by
        rw [← pow_add, show 2 * k + 1 + 2 = 2 * (k + 1) + 1 by omega]
      have hR : (h0 : ℝ) * y2Hi ≤ (h1 : ℝ) * CS := by exact_mod_cast hh1_ge
      rw [hpow]
      calc y ^ (2 * k + 1) * y ^ 2 ≤ ((h0 : ℝ) / CS) * ((y2Hi : ℝ) / CS) :=
            mul_le_mul hh0 hy2H (sq_nonneg y) (by positivity)
        _ ≤ (h1 : ℝ) / CS := by
            rw [div_mul_div_comm, div_le_div_iff₀ (mul_pos hCS hCS) hCS]; nlinarith
    have ih := checkPws_sound hy0 hy2L hy2H ((l1, h1) :: rest) (k + 1) hchk_rest fun a b hab => by
      simp only [List.head?_cons, Option.some.injEq, Prod.mk.injEq] at hab
      rcases hab with ⟨rfl, rfl⟩; exact ⟨hl1, hh1⟩
    have hlen : ((l0, h0) :: (l1, h1) :: rest).length - 1 = (((l1, h1) :: rest).length - 1) + 1 := by
      simp
    have hsum_split :
        (∑ j ∈ range (((l1, h1) :: rest).length - 1 + 1),
          2 * (1 / ((2 * (k + j) + 1 : ℕ) : ℝ)) * y ^ (2 * (k + j) + 1)) =
        2 * (1 / ((2 * k + 1 : ℕ) : ℝ)) * y ^ (2 * k + 1) +
        (∑ j ∈ range (((l1, h1) :: rest).length - 1),
          2 * (1 / ((2 * (k + 1 + j) + 1 : ℕ) : ℝ)) * y ^ (2 * (k + 1 + j) + 1)) := by
      rw [sum_range_succ', add_comm]
      simp only [Nat.add_zero]
      congr 1; refine sum_congr rfl fun j _ => ?_
      have heq : k + (j + 1) = k + 1 + j := by omega
      rw [heq]
    have hd : 0 < 2 * k + 1 := by omega
    rw [hlen, hsum_split]
    refine ⟨?_, ?_, ?_⟩
    · have hslo : (sumPwsLo k ((l0, h0) :: (l1, h1) :: rest) : ℝ) / CS =
          (((2 * l0) / (2 * k + 1) : ℕ) : ℝ) / CS + (sumPwsLo (k + 1) ((l1, h1) :: rest) : ℝ) / CS := by
        change (((2 * l0) / (2 * k + 1) + sumPwsLo (k + 1) ((l1, h1) :: rest) : ℕ) : ℝ) / CS = _
        rw [Nat.cast_add, add_div]
      rw [hslo]
      refine add_le_add ?_ ih.1
      have hdiv := nat_div_le_real (2 * l0) (2 * k + 1) hd
      calc (((2 * l0) / (2 * k + 1) : ℕ) : ℝ) / CS
          ≤ (((2 * l0 : ℕ) : ℝ) / ((2 * k + 1 : ℕ) : ℝ)) / CS := div_le_div_of_nonneg_right hdiv hCS.le
        _ = 2 * (1 / ((2 * k + 1 : ℕ) : ℝ)) * ((l0 : ℝ) / CS) := by
            rw [Nat.cast_mul, Nat.cast_ofNat]; ring
        _ ≤ 2 * (1 / ((2 * k + 1 : ℕ) : ℝ)) * y ^ (2 * k + 1) :=
          mul_le_mul_of_nonneg_left hl0 (by positivity)
    · have hshi : (sumPwsHi k ((l0, h0) :: (l1, h1) :: rest) : ℝ) / CS =
          (((2 * h0 + 2 * k) / (2 * k + 1) : ℕ) : ℝ) / CS + (sumPwsHi (k + 1) ((l1, h1) :: rest) : ℝ) / CS := by
        change (((2 * h0 + 2 * k) / (2 * k + 1) + sumPwsHi (k + 1) ((l1, h1) :: rest) : ℕ) : ℝ) / CS = _
        rw [Nat.cast_add, add_div]
      rw [hshi]
      refine add_le_add ?_ ih.2.1
      have hdiv := real_le_nat_cdiv (2 * h0) (2 * k + 1) hd
      have hsub_eq : 2 * h0 + (2 * k + 1) - 1 = 2 * h0 + 2 * k := by omega
      rw [hsub_eq] at hdiv
      calc 2 * (1 / ((2 * k + 1 : ℕ) : ℝ)) * y ^ (2 * k + 1)
          ≤ 2 * (1 / ((2 * k + 1 : ℕ) : ℝ)) * ((h0 : ℝ) / CS) :=
            mul_le_mul_of_nonneg_left hh0 (by positivity)
        _ = (((2 * h0 : ℕ) : ℝ) / ((2 * k + 1 : ℕ) : ℝ)) / CS := by
            rw [Nat.cast_mul, Nat.cast_ofNat]; ring
        _ ≤ (((2 * h0 + 2 * k) / (2 * k + 1) : ℕ) : ℝ) / CS := div_le_div_of_nonneg_right hdiv hCS.le
    · have hexp : k + ((((l1, h1) :: rest).length - 1) + 1) = k + 1 + (((l1, h1) :: rest).length - 1) := by omega
      rw [hexp]; exact ih.2.2

theorem checkLn_sound (w : LnWit) (hchk : checkLn w = true) :
    (w.sLo : ℝ) / CS ≤ Real.log ((w.p : ℝ) / w.q) ∧
    Real.log ((w.p : ℝ) / w.q) ≤ (w.sHi : ℝ) / CS := by
  have hCS : (0 : ℝ) < CS := by norm_num
  cases hpws : w.pws with
  | nil => simp [checkLn, hpws] at hchk
  | cons hd tl =>
    rcases hd with ⟨l0, h0⟩
    simp only [checkLn, hpws, Bool.and_eq_true, decide_eq_true_eq] at hchk
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hq, hlo⟩, hhi⟩, hyLo_le⟩, hyHi_ge⟩, hy2Lo_le⟩, hy2Hi_ge⟩, hy2Hi_lt⟩, hl0_le⟩, hh0_ge⟩, hcp⟩, hsLo_le⟩, hsHi_ge⟩ := hchk
    have hqR : (0 : ℝ) < w.q := by exact_mod_cast hq
    have hx1 : (1 : ℝ) ≤ (w.p : ℝ) / w.q := by rw [one_le_div hqR]; exact_mod_cast hlo
    have hx2 : (w.p : ℝ) / w.q ≤ 2 := by rw [div_le_iff₀ hqR]; exact_mod_cast hhi
    set y : ℝ := ((w.p : ℝ) / w.q - 1) / ((w.p : ℝ) / w.q + 1)
    have hy_eq : y = ((w.p - w.q : ℕ) : ℝ) / ((w.p + w.q : ℕ) : ℝ) := by
      dsimp only [y]; rw [Nat.cast_sub hlo, Nat.cast_add]
      field_simp [hqR.ne', show (w.p : ℝ) + w.q ≠ 0 by positivity]
    have hy0 : 0 ≤ y := by rw [hy_eq]; positivity
    have hpq_pos : (0 : ℝ) < ((w.p + w.q : ℕ) : ℝ) := by exact_mod_cast (show 0 < w.p + w.q by omega)
    have hyL : (w.yLo : ℝ) / CS ≤ y := by
      rw [hy_eq, div_le_div_iff₀ hCS hpq_pos]
      have hR : (w.yLo : ℝ) * ((w.p + w.q : ℕ) : ℝ) ≤ (CS : ℝ) * ((w.p - w.q : ℕ) : ℝ) := by exact_mod_cast hyLo_le
      linarith
    have hyH : y ≤ (w.yHi : ℝ) / CS := by
      rw [hy_eq, div_le_div_iff₀ hpq_pos hCS]
      have hR : (CS : ℝ) * ((w.p - w.q : ℕ) : ℝ) ≤ (w.yHi : ℝ) * ((w.p + w.q : ℕ) : ℝ) := by exact_mod_cast hyHi_ge
      linarith
    have hy2L : (w.y2Lo : ℝ) / CS ≤ y ^ 2 := by
      have hR : (w.y2Lo : ℝ) * CS ≤ (w.yLo : ℝ) * w.yLo := by exact_mod_cast hy2Lo_le
      calc (w.y2Lo : ℝ) / CS ≤ ((w.yLo : ℝ) / CS) * ((w.yLo : ℝ) / CS) := by
            rw [div_mul_div_comm, div_le_div_iff₀ hCS (mul_pos hCS hCS)]; nlinarith
        _ ≤ y * y := mul_le_mul hyL hyL (by positivity) hy0
        _ = y ^ 2 := by ring
    have hy2H : y ^ 2 ≤ (w.y2Hi : ℝ) / CS := by
      have hR : (w.yHi : ℝ) * w.yHi ≤ (w.y2Hi : ℝ) * CS := by exact_mod_cast hy2Hi_ge
      calc y ^ 2 = y * y := by ring
        _ ≤ ((w.yHi : ℝ) / CS) * ((w.yHi : ℝ) / CS) := mul_le_mul hyH hyH hy0 (by positivity)
        _ ≤ (w.y2Hi : ℝ) / CS := by
            rw [div_mul_div_comm, div_le_div_iff₀ (mul_pos hCS hCS) hCS]; nlinarith
    have hp := checkPws_sound hy0 hy2L hy2H ((l0, h0) :: tl) 0 hcp fun a b hab => by
      simp only [List.head?_cons, Option.some.injEq, Prod.mk.injEq] at hab
      rcases hab with ⟨rfl, rfl⟩
      refine ⟨?_, ?_⟩
      · calc (l0 : ℝ) / CS ≤ (w.yLo : ℝ) / CS := div_le_div_of_nonneg_right (by exact_mod_cast hl0_le) hCS.le
          _ ≤ y ^ 1 := by simpa using hyL
      · calc y ^ 1 ≤ (w.yHi : ℝ) / CS := by simpa using hyH
          _ ≤ (h0 : ℝ) / CS := div_le_div_of_nonneg_right (by exact_mod_cast hh0_ge) hCS.le
    set K := ((l0, h0) :: tl).length - 1
    have hart := log_artanh_bounds hx1 hx2 K
    constructor
    · have h1 : (w.sLo : ℝ) / CS ≤ (sumPwsLo 0 ((l0, h0) :: tl) : ℝ) / CS :=
        div_le_div_of_nonneg_right (by exact_mod_cast hsLo_le) hCS.le
      have h2 : (sumPwsLo 0 ((l0, h0) :: tl) : ℝ) / CS ≤
          ∑ k ∈ range K, 2 * (1 / ((2 * k + 1 : ℕ) : ℝ)) * y ^ (2 * k + 1) := by simpa using hp.1
      exact h1.trans (h2.trans (by simpa using hart.1))
    · set den := (2 * K + 1) * (CS - w.y2Hi)
      have hden_pos : 0 < den := Nat.mul_pos (by omega) (by omega)
      have h1my_pos : (0 : ℝ) < ((CS - w.y2Hi : ℕ) : ℝ) / CS := by
        have : 0 < CS - w.y2Hi := by omega
        positivity
      have h1my_le : ((CS - w.y2Hi : ℕ) : ℝ) / CS ≤ 1 - y ^ 2 := by
        rw [Nat.cast_sub hy2Hi_lt.le, sub_div, div_self hCS.ne']; linarith
      have hrem : 2 * y ^ (2 * K + 1) / (((2 * K + 1 : ℕ) : ℝ) * (1 - y ^ 2)) ≤
          (((2 * lastHi ((l0, h0) :: tl) * CS + den - 1) / den : ℕ) : ℝ) / CS := by
        have hdiv := real_le_nat_cdiv (2 * lastHi ((l0, h0) :: tl) * CS) den hden_pos
        have h2K_pos : (0 : ℝ) < ((2 * K + 1 : ℕ) : ℝ) := by positivity
        have hnum_nn : (0 : ℝ) ≤ 2 * ((lastHi ((l0, h0) :: tl) : ℝ) / CS) := by positivity
        calc 2 * y ^ (2 * K + 1) / (((2 * K + 1 : ℕ) : ℝ) * (1 - y ^ 2))
            ≤ 2 * ((lastHi ((l0, h0) :: tl) : ℝ) / CS) / (((2 * K + 1 : ℕ) : ℝ) * (((CS - w.y2Hi : ℕ) : ℝ) / CS)) := by
              refine div_le_div₀ hnum_nn (mul_le_mul_of_nonneg_left (by simpa using hp.2.2) (by norm_num))
                (mul_pos h2K_pos h1my_pos) (mul_le_mul_of_nonneg_left h1my_le h2K_pos.le)
          _ = (((2 * lastHi ((l0, h0) :: tl) * CS : ℕ) : ℝ) / (den : ℝ)) / CS := by
              dsimp only [den]; push_cast
              field_simp [hCS.ne', show ((2 * K + 1 : ℕ) : ℝ) ≠ 0 by positivity,
                show ((CS - w.y2Hi : ℕ) : ℝ) ≠ 0 by exact_mod_cast (show 0 < CS - w.y2Hi by omega).ne']
          _ ≤ (((2 * lastHi ((l0, h0) :: tl) * CS + den - 1) / den : ℕ) : ℝ) / CS :=
              div_le_div_of_nonneg_right hdiv hCS.le
      have hsum_le : ((sumPwsHi 0 ((l0, h0) :: tl) : ℝ) +
            (((2 * lastHi ((l0, h0) :: tl) * CS + den - 1) / den : ℕ) : ℝ)) / CS ≤ (w.sHi : ℝ) / CS := by
        rw [← Nat.cast_add]
        exact div_le_div_of_nonneg_right (by exact_mod_cast hsHi_ge) hCS.le
      rw [add_div] at hsum_le
      exact (hart.2.trans (add_le_add (by simpa using hp.2.1) hrem)).trans hsum_le

/-! ## 3. Flat Witnessed Zero-Gamma Fourier Sum `checkS` (`N = 40`) -/

/-- Flat witness record certifying `sLo / CS ≤ S(bN/bD) ≤ sHi / CS` at `N = 40`. -/
structure SWit where
  bN : ℕ
  bD : ℕ
  d1Lo : ℕ
  d1Hi : ℕ
  d2Lo : ℕ
  d2Hi : ℕ
  d3Hi : ℕ
  sLo : ℕ
  sHi : ℕ
  us : List (ℕ × ℕ)

def checkUs (bN bD : ℕ) : ℕ → List (ℕ × ℕ) → Bool
  | _, [] => false
  | _, [_] => true
  | j, (l0, h0) :: (l1, h1) :: rest =>
    let num := (j + 1) * bD - bN
    let den := (j + 2) * bD + bN
    decide (l1 * den ≤ l0 * num) &&
    decide (h0 * num ≤ h1 * den) &&
    checkUs bN bD (j + 1) ((l1, h1) :: rest)

def sumUsPosLo : ℕ → List (ℕ × ℕ) → ℕ
  | _, [] => 0
  | _, [_] => 0
  | j, (l, _) :: rest => (if j % 2 = 0 then l else 0) + sumUsPosLo (j + 1) rest

def sumUsPosHi : ℕ → List (ℕ × ℕ) → ℕ
  | _, [] => 0
  | _, [_] => 0
  | j, (_, h) :: rest => (if j % 2 = 0 then h else 0) + sumUsPosHi (j + 1) rest

def sumUsNegLo : ℕ → List (ℕ × ℕ) → ℕ
  | _, [] => 0
  | _, [_] => 0
  | j, (l, _) :: rest => (if j % 2 = 0 then 0 else l) + sumUsNegLo (j + 1) rest

def sumUsNegHi : ℕ → List (ℕ × ℕ) → ℕ
  | _, [] => 0
  | _, [_] => 0
  | j, (_, h) :: rest => (if j % 2 = 0 then 0 else h) + sumUsNegHi (j + 1) rest

def lastPair : List (ℕ × ℕ) → ℕ × ℕ
  | [] => (0, 0)
  | [p] => p
  | _ :: rest => lastPair rest

def checkS (w : SWit) : Bool :=
  match w.us with
  | [] => false
  | (u0Lo, u0Hi) :: _ =>
    let (d0Lo, d0Hi) := lastPair w.us
    let posLo := sumUsPosLo 0 w.us
    let posHi := sumUsPosHi 0 w.us
    let negLo := sumUsNegLo 0 w.us
    let negHi := sumUsNegHi 0 w.us
    decide (0 < w.bN) &&
    decide (w.bN < w.bD) &&
    decide (w.us.length = 41) &&
    decide (u0Lo * (w.bN + w.bD) ≤ CS * w.bN) &&
    decide (CS * w.bN ≤ u0Hi * (w.bN + w.bD)) &&
    checkUs w.bN w.bD 0 w.us &&
    decide (w.d1Lo * (42 * w.bD + w.bN) ≤ d0Lo * (w.bD + 2 * w.bN)) &&
    decide (d0Hi * (w.bD + 2 * w.bN) ≤ w.d1Hi * (42 * w.bD + w.bN)) &&
    decide (w.d2Lo * (43 * w.bD + w.bN) ≤ w.d1Lo * (2 * w.bD + 2 * w.bN)) &&
    decide (w.d1Hi * (2 * w.bD + 2 * w.bN) ≤ w.d2Hi * (43 * w.bD + w.bN)) &&
    decide (w.d2Hi * (3 * w.bD + 2 * w.bN) ≤ w.d3Hi * (44 * w.bD + w.bN)) &&
    decide (w.sLo + 2 * negHi ≤ CS + 2 * posLo + d0Lo + w.d1Lo / 2 + w.d2Lo / 4) &&
    decide (CS + 2 * posHi + d0Hi + (w.d1Hi + 1) / 2 + (w.d2Hi + 3) / 4 + (w.d3Hi + 3) / 4 ≤ w.sHi + 2 * negLo)

private lemma checkUs_sound {bN bD : ℕ} (hb0 : 0 < bN) (hb1 : bN < bD) :
    let b : ℝ := (bN : ℝ) / bD
    ∀ (us : List (ℕ × ℕ)) (j : ℕ),
      checkUs bN bD j us = true →
      (∀ l0 h0, us.head? = some (l0, h0) →
        (l0 : ℝ) / CS ≤ uSeq b j ∧ uSeq b j ≤ (h0 : ℝ) / CS) →
      ((sumUsPosLo j us : ℝ) - (sumUsNegHi j us : ℝ)) / CS ≤
        (∑ i ∈ range (us.length - 1), rSeq b (j + i + 1)) ∧
      (∑ i ∈ range (us.length - 1), rSeq b (j + i + 1)) ≤
        ((sumUsPosHi j us : ℝ) - (sumUsNegLo j us : ℝ)) / CS ∧
      ((lastPair us).1 : ℝ) / CS ≤ uSeq b (j + (us.length - 1)) ∧
      uSeq b (j + (us.length - 1)) ≤ ((lastPair us).2 : ℝ) / CS
  | [], _, hchk, _ => by simp [checkUs] at hchk
  | [(l0, h0)], j, _, hhd => by
    have h0 := hhd l0 h0 rfl
    simp only [List.length_singleton, Nat.sub_self, range_zero, sum_empty, sumUsPosLo, sumUsPosHi,
      sumUsNegLo, sumUsNegHi, lastPair, Nat.cast_zero, sub_self, zero_div, Nat.add_zero]
    exact ⟨le_rfl, le_rfl, h0.1, h0.2⟩
  | (l0, h0) :: (l1, h1) :: rest, j, hchk, hhd => by
    let b : ℝ := (bN : ℝ) / bD
    have hCS : (0 : ℝ) < CS := by norm_num
    have hbD : 0 < bD := by omega
    have hbD_R : (0 : ℝ) < bD := by exact_mod_cast hbD
    simp only [checkUs, Bool.and_eq_true, decide_eq_true_eq] at hchk
    obtain ⟨⟨hl1_le, hh1_ge⟩, hchk_rest⟩ := hchk
    obtain ⟨hl0, hh0⟩ := hhd l0 h0 rfl
    have hnum_le : bN ≤ (j + 1) * bD := by nlinarith
    have hden_pos : (0 : ℝ) < (((j + 2) * bD + bN : ℕ) : ℝ) := by positivity
    have hratio : ((j + 1 : ℝ) - b) / ((j + 2 : ℝ) + b) =
        (((j + 1) * bD - bN : ℕ) : ℝ) / (((j + 2) * bD + bN : ℕ) : ℝ) := by
      dsimp only [b]; rw [Nat.cast_sub hnum_le]; push_cast
      field_simp [hbD_R.ne', show ((j : ℝ) + 2) * bD + bN ≠ 0 by positivity]
    have hl1 : (l1 : ℝ) / CS ≤ uSeq b (j + 1) := by
      rw [uSeq, mul_div_assoc, hratio]
      have hR : (l1 : ℝ) * (((j + 2) * bD + bN : ℕ) : ℝ) ≤ (l0 : ℝ) * (((j + 1) * bD - bN : ℕ) : ℝ) := by
        exact_mod_cast hl1_le
      calc (l1 : ℝ) / CS ≤ ((l0 : ℝ) / CS) * ((((j + 1) * bD - bN : ℕ) : ℝ) / (((j + 2) * bD + bN : ℕ) : ℝ)) := by
            rw [div_mul_div_comm, div_le_div_iff₀ hCS (mul_pos hCS hden_pos)]; nlinarith
        _ ≤ uSeq b j * ((((j + 1) * bD - bN : ℕ) : ℝ) / (((j + 2) * bD + bN : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_right hl0 (by positivity)
    have hh1 : uSeq b (j + 1) ≤ (h1 : ℝ) / CS := by
      rw [uSeq, mul_div_assoc, hratio]
      have hR : (h0 : ℝ) * (((j + 1) * bD - bN : ℕ) : ℝ) ≤ (h1 : ℝ) * (((j + 2) * bD + bN : ℕ) : ℝ) := by
        exact_mod_cast hh1_ge
      calc uSeq b j * ((((j + 1) * bD - bN : ℕ) : ℝ) / (((j + 2) * bD + bN : ℕ) : ℝ))
          ≤ ((h0 : ℝ) / CS) * ((((j + 1) * bD - bN : ℕ) : ℝ) / (((j + 2) * bD + bN : ℕ) : ℝ)) :=
            mul_le_mul_of_nonneg_right hh0 (by positivity)
        _ ≤ (h1 : ℝ) / CS := by
            rw [div_mul_div_comm, div_le_div_iff₀ (mul_pos hCS hden_pos) hCS]; nlinarith
    have ih := checkUs_sound hb0 hb1 ((l1, h1) :: rest) (j + 1) hchk_rest fun a c hac => by
      simp only [List.head?_cons, Option.some.injEq, Prod.mk.injEq] at hac
      rcases hac with ⟨rfl, rfl⟩; exact ⟨hl1, hh1⟩
    have hlen : ((l0, h0) :: (l1, h1) :: rest).length - 1 = (((l1, h1) :: rest).length - 1) + 1 := by simp
    have hsum_split :
        (∑ i ∈ range (((l1, h1) :: rest).length - 1 + 1), rSeq b (j + i + 1)) =
        rSeq b (j + 1) + (∑ i ∈ range (((l1, h1) :: rest).length - 1), rSeq b (j + 1 + i + 1)) := by
      rw [sum_range_succ', add_comm]; simp only [Nat.add_zero]
      congr 1; refine sum_congr rfl fun i _ => by congr 1; omega
    have hexp : j + ((((l1, h1) :: rest).length - 1) + 1) = j + 1 + (((l1, h1) :: rest).length - 1) := by omega
    rw [hlen, hsum_split, hexp]
    refine ⟨?_, ?_, ih.2.2.1, ih.2.2.2⟩
    · rw [rSeq_succ_eq_alt j]
      simp only [sumUsPosLo, sumUsNegHi]
      by_cases hj : j % 2 = 0
      · have hev : (-1 : ℝ) ^ j = 1 := (Nat.even_iff.mpr hj).neg_one_pow
        simp only [hj, ↓reduceIte, zero_add, hev, one_mul, Nat.cast_add]
        have hih : ((sumUsPosLo (j + 1) ((l1, h1) :: rest) : ℝ) - (sumUsNegHi (j + 1) ((l1, h1) :: rest) : ℝ)) / CS ≤
            ∑ i ∈ range (((l1, h1) :: rest).length - 1), rSeq b (j + 1 + i + 1) := ih.1
        have h0' : (l0 : ℝ) / CS ≤ uSeq b j := hl0
        linarith [show ((l0 : ℝ) + sumUsPosLo (j + 1) ((l1, h1) :: rest) - sumUsNegHi (j + 1) ((l1, h1) :: rest)) / CS =
          (l0 : ℝ) / CS + ((sumUsPosLo (j + 1) ((l1, h1) :: rest) : ℝ) - sumUsNegHi (j + 1) ((l1, h1) :: rest)) / CS by ring]
      · have hodd : (-1 : ℝ) ^ j = -1 := (Nat.odd_iff.mpr (by omega)).neg_one_pow
        simp only [hj, ↓reduceIte, zero_add, hodd, neg_one_mul, Nat.cast_add]
        have hih : ((sumUsPosLo (j + 1) ((l1, h1) :: rest) : ℝ) - (sumUsNegHi (j + 1) ((l1, h1) :: rest) : ℝ)) / CS ≤
            ∑ i ∈ range (((l1, h1) :: rest).length - 1), rSeq b (j + 1 + i + 1) := ih.1
        have h0' : uSeq b j ≤ (h0 : ℝ) / CS := hh0
        linarith [show ((sumUsPosLo (j + 1) ((l1, h1) :: rest) : ℝ) - (h0 + sumUsNegHi (j + 1) ((l1, h1) :: rest))) / CS =
          -((h0 : ℝ) / CS) + ((sumUsPosLo (j + 1) ((l1, h1) :: rest) : ℝ) - sumUsNegHi (j + 1) ((l1, h1) :: rest)) / CS by ring]
    · rw [rSeq_succ_eq_alt j]
      simp only [sumUsPosHi, sumUsNegLo]
      by_cases hj : j % 2 = 0
      · have hev : (-1 : ℝ) ^ j = 1 := (Nat.even_iff.mpr hj).neg_one_pow
        simp only [hj, ↓reduceIte, zero_add, hev, one_mul, Nat.cast_add]
        have hih : ∑ i ∈ range (((l1, h1) :: rest).length - 1), rSeq b (j + 1 + i + 1) ≤
            ((sumUsPosHi (j + 1) ((l1, h1) :: rest) : ℝ) - (sumUsNegLo (j + 1) ((l1, h1) :: rest) : ℝ)) / CS := ih.2.1
        have h0' : uSeq b j ≤ (h0 : ℝ) / CS := hh0
        linarith [show ((h0 : ℝ) + sumUsPosHi (j + 1) ((l1, h1) :: rest) - sumUsNegLo (j + 1) ((l1, h1) :: rest)) / CS =
          (h0 : ℝ) / CS + ((sumUsPosHi (j + 1) ((l1, h1) :: rest) : ℝ) - sumUsNegLo (j + 1) ((l1, h1) :: rest)) / CS by ring]
      · have hodd : (-1 : ℝ) ^ j = -1 := (Nat.odd_iff.mpr (by omega)).neg_one_pow
        simp only [hj, ↓reduceIte, zero_add, hodd, neg_one_mul, Nat.cast_add]
        have hih : ∑ i ∈ range (((l1, h1) :: rest).length - 1), rSeq b (j + 1 + i + 1) ≤
            ((sumUsPosHi (j + 1) ((l1, h1) :: rest) : ℝ) - (sumUsNegLo (j + 1) ((l1, h1) :: rest) : ℝ)) / CS := ih.2.1
        have h0' : (l0 : ℝ) / CS ≤ uSeq b j := hl0
        linarith [show ((sumUsPosHi (j + 1) ((l1, h1) :: rest) : ℝ) - (l0 + sumUsNegLo (j + 1) ((l1, h1) :: rest))) / CS =
          -((l0 : ℝ) / CS) + ((sumUsPosHi (j + 1) ((l1, h1) :: rest) : ℝ) - sumUsNegLo (j + 1) ((l1, h1) :: rest)) / CS by ring]

theorem checkS_sound (w : SWit) (hchk : checkS w = true) :
    let b : ℝ := (w.bN : ℝ) / w.bD
    (w.sLo : ℝ) / CS ≤ 1 + 2 * ∑' j : ℕ, rSeq b (j + 1) ∧
    1 + 2 * ∑' j : ℕ, rSeq b (j + 1) ≤ (w.sHi : ℝ) / CS := by
  intro b
  have hCS : (0 : ℝ) < CS := by norm_num
  cases hus : w.us with
  | nil => simp [checkS, hus] at hchk
  | cons hd tl =>
    rcases hd with ⟨u0Lo, u0Hi⟩
    simp only [checkS, hus, Bool.and_eq_true, decide_eq_true_eq] at hchk
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hb0, hb1⟩, hlen⟩, hu0L_le⟩, hu0H_ge⟩, hcu⟩, hd1L_le⟩, hd1H_ge⟩, hd2L_le⟩, hd2H_ge⟩, hd3H_ge⟩, hsLo_le⟩, hsHi_ge⟩ := hchk
    have hbD : 0 < w.bD := by omega
    have hbD_R : (0 : ℝ) < w.bD := by exact_mod_cast hbD
    have hb_pos : 0 < b := div_pos (by exact_mod_cast hb0) hbD_R
    have hb_lt1 : b < 1 := by dsimp only [b]; rw [div_lt_one hbD_R]; exact_mod_cast hb1
    have hu0_eq : uSeq b 0 = (w.bN : ℝ) / ((w.bN + w.bD : ℕ) : ℝ) := by
      dsimp only [uSeq, b]; push_cast; field_simp [hbD_R.ne', show (w.bN : ℝ) + w.bD ≠ 0 by positivity]
    have hu0L : (u0Lo : ℝ) / CS ≤ uSeq b 0 := by
      rw [hu0_eq, div_le_div_iff₀ hCS (by exact_mod_cast (show 0 < w.bN + w.bD by omega))]
      have hR : (u0Lo : ℝ) * ((w.bN + w.bD : ℕ) : ℝ) ≤ (CS : ℝ) * w.bN := by exact_mod_cast hu0L_le
      linarith
    have hu0H : uSeq b 0 ≤ (u0Hi : ℝ) / CS := by
      rw [hu0_eq, div_le_div_iff₀ (by exact_mod_cast (show 0 < w.bN + w.bD by omega)) hCS]
      have hR : (CS : ℝ) * w.bN ≤ (u0Hi : ℝ) * ((w.bN + w.bD : ℕ) : ℝ) := by exact_mod_cast hu0H_ge
      linarith
    have hus_s := checkUs_sound hb0 hb1 ((u0Lo, u0Hi) :: tl) 0 hcu fun a c hac => by
      simp only [List.head?_cons, Option.some.injEq, Prod.mk.injEq] at hac
      rcases hac with ⟨rfl, rfl⟩; exact ⟨hu0L, hu0H⟩
    have hlen40 : ((u0Lo, u0Hi) :: tl).length - 1 = 40 := by omega
    rw [hlen40] at hus_s
    simp only [Nat.zero_add] at hus_s
    set d0 := lastPair ((u0Lo, u0Hi) :: tl)
    have hstep_ratio : ∀ m : ℕ, (((m + 1 : ℝ) + 2 * b) / ((40 + m + 2 : ℝ) + b)) =
        (((m + 1) * w.bD + 2 * w.bN : ℕ) : ℝ) / (((42 + m) * w.bD + w.bN : ℕ) : ℝ) := fun m => by
      dsimp only [b]; push_cast
      field_simp [hbD_R.ne', show ((42 : ℝ) + m) * w.bD + w.bN ≠ 0 by positivity]; ring
    have hd0L : (d0.1 : ℝ) / CS ≤ iterDelta 0 (uSeq b) 40 := hus_s.2.2.1
    have hd0H : iterDelta 0 (uSeq b) 40 ≤ (d0.2 : ℝ) / CS := hus_s.2.2.2
    have hd1_eq : iterDelta 1 (uSeq b) 40 = iterDelta 0 (uSeq b) 40 * (((w.bD + 2 * w.bN : ℕ) : ℝ) / ((42 * w.bD + w.bN : ℕ) : ℝ)) := by
      rw [iterDelta_uSeq_eq hb_pos 1 40, iterDelta_uSeq_eq hb_pos 0 40, prod_range_one, prod_range_zero, mul_one]
      congr 1
      have h0 := hstep_ratio 0
      simpa using h0
    have hd2_eq : iterDelta 2 (uSeq b) 40 = iterDelta 1 (uSeq b) 40 * (((2 * w.bD + 2 * w.bN : ℕ) : ℝ) / ((43 * w.bD + w.bN : ℕ) : ℝ)) := by
      rw [iterDelta_uSeq_eq hb_pos 2 40, iterDelta_uSeq_eq hb_pos 1 40, prod_range_succ, ← mul_assoc]
      congr 1
      have h1 := hstep_ratio 1
      have e1 : (((1 : ℕ) : ℝ) + 1 + 2 * b) / (40 + ((1 : ℕ) : ℝ) + 2 + b) = ((2 * w.bD + 2 * w.bN : ℕ) : ℝ) / ((43 * w.bD + w.bN : ℕ) : ℝ) := by
        simpa using h1
      exact e1
    have hd3_eq : iterDelta 3 (uSeq b) 40 = iterDelta 2 (uSeq b) 40 * (((3 * w.bD + 2 * w.bN : ℕ) : ℝ) / ((44 * w.bD + w.bN : ℕ) : ℝ)) := by
      rw [iterDelta_uSeq_eq hb_pos 3 40, iterDelta_uSeq_eq hb_pos 2 40, prod_range_succ, ← mul_assoc]
      congr 1
      have h2 := hstep_ratio 2
      have e2 : (((2 : ℕ) : ℝ) + 1 + 2 * b) / (40 + ((2 : ℕ) : ℝ) + 2 + b) = ((3 * w.bD + 2 * w.bN : ℕ) : ℝ) / ((44 * w.bD + w.bN : ℕ) : ℝ) := by
        simpa using h2
      exact e2
    have hd1_den : (0 : ℝ) < ((42 * w.bD + w.bN : ℕ) : ℝ) := by positivity
    have hd2_den : (0 : ℝ) < ((43 * w.bD + w.bN : ℕ) : ℝ) := by positivity
    have hd3_den : (0 : ℝ) < ((44 * w.bD + w.bN : ℕ) : ℝ) := by positivity
    have hd1L : (w.d1Lo : ℝ) / CS ≤ iterDelta 1 (uSeq b) 40 := by
      rw [hd1_eq]
      have hR : (w.d1Lo : ℝ) * ((42 * w.bD + w.bN : ℕ) : ℝ) ≤ (d0.1 : ℝ) * ((w.bD + 2 * w.bN : ℕ) : ℝ) := by exact_mod_cast hd1L_le
      calc (w.d1Lo : ℝ) / CS ≤ ((d0.1 : ℝ) / CS) * (((w.bD + 2 * w.bN : ℕ) : ℝ) / ((42 * w.bD + w.bN : ℕ) : ℝ)) := by
            rw [div_mul_div_comm, div_le_div_iff₀ hCS (mul_pos hCS hd1_den)]
            have := mul_le_mul_of_nonneg_right hR hCS.le; linarith
        _ ≤ _ := mul_le_mul_of_nonneg_right hd0L (by positivity)
    have hd1H : iterDelta 1 (uSeq b) 40 ≤ (w.d1Hi : ℝ) / CS := by
      rw [hd1_eq]
      have hR : (d0.2 : ℝ) * ((w.bD + 2 * w.bN : ℕ) : ℝ) ≤ (w.d1Hi : ℝ) * ((42 * w.bD + w.bN : ℕ) : ℝ) := by exact_mod_cast hd1H_ge
      calc _ ≤ ((d0.2 : ℝ) / CS) * (((w.bD + 2 * w.bN : ℕ) : ℝ) / ((42 * w.bD + w.bN : ℕ) : ℝ)) :=
            mul_le_mul_of_nonneg_right hd0H (by positivity)
        _ ≤ (w.d1Hi : ℝ) / CS := by
            rw [div_mul_div_comm, div_le_div_iff₀ (mul_pos hCS hd1_den) hCS]
            have := mul_le_mul_of_nonneg_right hR hCS.le; linarith
    have hd2L : (w.d2Lo : ℝ) / CS ≤ iterDelta 2 (uSeq b) 40 := by
      rw [hd2_eq]
      have hR : (w.d2Lo : ℝ) * ((43 * w.bD + w.bN : ℕ) : ℝ) ≤ (w.d1Lo : ℝ) * ((2 * w.bD + 2 * w.bN : ℕ) : ℝ) := by exact_mod_cast hd2L_le
      calc (w.d2Lo : ℝ) / CS ≤ ((w.d1Lo : ℝ) / CS) * (((2 * w.bD + 2 * w.bN : ℕ) : ℝ) / ((43 * w.bD + w.bN : ℕ) : ℝ)) := by
            rw [div_mul_div_comm, div_le_div_iff₀ hCS (mul_pos hCS hd2_den)]
            have := mul_le_mul_of_nonneg_right hR hCS.le; linarith
        _ ≤ _ := mul_le_mul_of_nonneg_right hd1L (by positivity)
    have hd2H : iterDelta 2 (uSeq b) 40 ≤ (w.d2Hi : ℝ) / CS := by
      rw [hd2_eq]
      have hR : (w.d1Hi : ℝ) * ((2 * w.bD + 2 * w.bN : ℕ) : ℝ) ≤ (w.d2Hi : ℝ) * ((43 * w.bD + w.bN : ℕ) : ℝ) := by exact_mod_cast hd2H_ge
      calc _ ≤ ((w.d1Hi : ℝ) / CS) * (((2 * w.bD + 2 * w.bN : ℕ) : ℝ) / ((43 * w.bD + w.bN : ℕ) : ℝ)) :=
            mul_le_mul_of_nonneg_right hd1H (by positivity)
        _ ≤ (w.d2Hi : ℝ) / CS := by
            rw [div_mul_div_comm, div_le_div_iff₀ (mul_pos hCS hd2_den) hCS]
            have := mul_le_mul_of_nonneg_right hR hCS.le; linarith
    have hd3H : iterDelta 3 (uSeq b) 40 ≤ (w.d3Hi : ℝ) / CS := by
      rw [hd3_eq]
      have hR : (w.d2Hi : ℝ) * ((3 * w.bD + 2 * w.bN : ℕ) : ℝ) ≤ (w.d3Hi : ℝ) * ((44 * w.bD + w.bN : ℕ) : ℝ) := by exact_mod_cast hd3H_ge
      calc _ ≤ ((w.d2Hi : ℝ) / CS) * (((3 * w.bD + 2 * w.bN : ℕ) : ℝ) / ((44 * w.bD + w.bN : ℕ) : ℝ)) :=
            mul_le_mul_of_nonneg_right hd2H (by positivity)
        _ ≤ (w.d3Hi : ℝ) / CS := by
            rw [div_mul_div_comm, div_le_div_iff₀ (mul_pos hCS hd3_den) hCS]
            have := mul_le_mul_of_nonneg_right hR hCS.le; linarith
    have htel := S_telescoping_bounds hb_pos hb_lt1 (N := 40) ⟨20, rfl⟩
    have hfl2 : ((w.d1Lo / 2 : ℕ) : ℝ) / CS ≤ (w.d1Lo : ℝ) / CS / 2 := by
      have := nat_div_le_real w.d1Lo 2 (by norm_num); linarith [div_le_div_of_nonneg_right this hCS.le]
    have hfl4 : ((w.d2Lo / 4 : ℕ) : ℝ) / CS ≤ (w.d2Lo : ℝ) / CS / 4 := by
      have := nat_div_le_real w.d2Lo 4 (by norm_num); linarith [div_le_div_of_nonneg_right this hCS.le]
    have hcl2 : (w.d1Hi : ℝ) / CS / 2 ≤ (((w.d1Hi + 1) / 2 : ℕ) : ℝ) / CS := by
      have := real_le_nat_cdiv w.d1Hi 2 (by norm_num); simp only [show w.d1Hi + 2 - 1 = w.d1Hi + 1 by omega] at this
      linarith [div_le_div_of_nonneg_right this hCS.le]
    have hcl4 : (w.d2Hi : ℝ) / CS / 4 ≤ (((w.d2Hi + 3) / 4 : ℕ) : ℝ) / CS := by
      have := real_le_nat_cdiv w.d2Hi 4 (by norm_num); simp only [show w.d2Hi + 4 - 1 = w.d2Hi + 3 by omega] at this
      linarith [div_le_div_of_nonneg_right this hCS.le]
    have hcl4_3 : (w.d3Hi : ℝ) / CS / 4 ≤ (((w.d3Hi + 3) / 4 : ℕ) : ℝ) / CS := by
      have := real_le_nat_cdiv w.d3Hi 4 (by norm_num); simp only [show w.d3Hi + 4 - 1 = w.d3Hi + 3 by omega] at this
      linarith [div_le_div_of_nonneg_right this hCS.le]
    constructor
    · have hR : (w.sLo : ℝ) + 2 * (sumUsNegHi 0 ((u0Lo, u0Hi) :: tl) : ℝ) ≤
          (CS : ℝ) + 2 * (sumUsPosLo 0 ((u0Lo, u0Hi) :: tl) : ℝ) + (d0.1 : ℝ) +
          ((w.d1Lo / 2 : ℕ) : ℝ) + ((w.d2Lo / 4 : ℕ) : ℝ) := by exact_mod_cast hsLo_le
      have hdiv := div_le_div_of_nonneg_right hR hCS.le
      have h_eq : ((CS : ℝ) + 2 * (sumUsPosLo 0 ((u0Lo, u0Hi) :: tl) : ℝ) + (d0.1 : ℝ) +
            ((w.d1Lo / 2 : ℕ) : ℝ) + ((w.d2Lo / 4 : ℕ) : ℝ)) / CS -
            (2 * (sumUsNegHi 0 ((u0Lo, u0Hi) :: tl) : ℝ)) / CS =
          1 + 2 * (((sumUsPosLo 0 ((u0Lo, u0Hi) :: tl) : ℝ) - (sumUsNegHi 0 ((u0Lo, u0Hi) :: tl) : ℝ)) / CS) +
            (d0.1 : ℝ) / CS + ((w.d1Lo / 2 : ℕ) : ℝ) / CS + ((w.d2Lo / 4 : ℕ) : ℝ) / CS := by
        field_simp [hCS.ne']; ring
      linarith [htel.1, hus_s.1, hd0L, hd1L, hd2L, hfl2, hfl4, hdiv, h_eq, add_div (w.sLo : ℝ) (2 * (sumUsNegHi 0 ((u0Lo, u0Hi) :: tl) : ℝ)) (CS : ℝ)]
    · have hR : (CS : ℝ) + 2 * (sumUsPosHi 0 ((u0Lo, u0Hi) :: tl) : ℝ) + (d0.2 : ℝ) +
          (((w.d1Hi + 1) / 2 : ℕ) : ℝ) + (((w.d2Hi + 3) / 4 : ℕ) : ℝ) + (((w.d3Hi + 3) / 4 : ℕ) : ℝ) ≤
          (w.sHi : ℝ) + 2 * (sumUsNegLo 0 ((u0Lo, u0Hi) :: tl) : ℝ) := by exact_mod_cast hsHi_ge
      have hdiv := div_le_div_of_nonneg_right hR hCS.le
      have h_eq : ((CS : ℝ) + 2 * (sumUsPosHi 0 ((u0Lo, u0Hi) :: tl) : ℝ) + (d0.2 : ℝ) +
            (((w.d1Hi + 1) / 2 : ℕ) : ℝ) + (((w.d2Hi + 3) / 4 : ℕ) : ℝ) + (((w.d3Hi + 3) / 4 : ℕ) : ℝ)) / CS -
            (2 * (sumUsNegLo 0 ((u0Lo, u0Hi) :: tl) : ℝ)) / CS =
          1 + 2 * (((sumUsPosHi 0 ((u0Lo, u0Hi) :: tl) : ℝ) - (sumUsNegLo 0 ((u0Lo, u0Hi) :: tl) : ℝ)) / CS) +
            (d0.2 : ℝ) / CS + (((w.d1Hi + 1) / 2 : ℕ) : ℝ) / CS +
            (((w.d2Hi + 3) / 4 : ℕ) : ℝ) / CS + (((w.d3Hi + 3) / 4 : ℕ) : ℝ) / CS := by
        field_simp [hCS.ne']; ring
      linarith [htel.2, hus_s.2.1, hd0H, hd1H, hd2H, hd3H, hcl2, hcl4, hcl4_3, hdiv, h_eq, add_div (w.sHi : ℝ) (2 * (sumUsNegLo 0 ((u0Lo, u0Hi) :: tl) : ℝ)) (CS : ℝ)]

/-! ## 4. Flat Witness Literals & `decide +kernel` Verification -/

private def wS_Sa : SWit := ⟨323, 2000, 30807584, 30807585, 1658098, 1658099, 124767, 1208125886012, 1208125917870, [(139044339216,139044339217), (53938782527,53938782528), (31366899154,31366899155), (21394916075,21394916077), (15910953279,15910953282), (12494546367,12494546370), (10186330931,10186330934), (8535100664,8535100667), (7302558156,7302558160), (6351784703,6351784707), (5598892066,5598892071), (4989811426,4989811431), (4488233299,4488233304), (4068932190,4068932195), (3713875151,3713875157), (3409852824,3409852831), (3146983302,3146983310), (2917736879,2917736887), (2716282614,2716282622), (2538039829,2538039838), (2379363615,2379363624), (2237320068,2237320077), (2109522885,2109522894), (1994012723,1994012732), (1889166873,1889166883), (1793630769,1793630779), (1706265435,1706265445), (1626106737,1626106747), (1552333467,1552333477), (1484242119,1484242130), (1421226785,1421226796), (1362762999,1362763011), (1308394666,1308394679), (1257723409,1257723422), (1210399828,1210399842), (1166116295,1166116309), (1124600967,1124600981), (1085612796,1085612810), (1048937343,1048937358), (1014383252,1014383268), (981779264,981779280)]⟩
private def wS_Sb : SWit := ⟨323, 4000, 27174729, 27174731, 1363443, 1363444, 97788, 1107761101397, 1107761126690, [(74716631968,74716631969), (33008897722,33008897724), (20563929871,20563929874), (14710838026,14710838029), (11347823044,11347823047), (9180245612,9180245616), (7674352129,7674352133), (6571266400,6571266405), (5730749270,5730749275), (5070454621,5070454626), (4538962344,4538962350), (4102565202,4102565209), (3738279554,3738279561), (3429914466,3429914474), (3165746858,3165746866), (2937087437,2937087445), (2737363943,2737363952), (2561516800,2561516810), (2405589922,2405589933), (2266447076,2266447087), (2141571145,2141571156), (2028919406,2028919417), (1926817442,1926817454), (1833880201,1833880213), (1748952443,1748952455), (1671063261,1671063274), (1599390948,1599390961), (1533235571,1533235585), (1471997359,1471997374), (1415159516,1415159531), (1362274441,1362274456), (1312952596,1312952611), (1266853446,1266853461), (1223678038,1223678053), (1183162882,1183162898), (1145074879,1145074896), (1109207091,1109207108), (1075375193,1075375210), (1043414488,1043414506), (1013177380,1013177399), (984531225,984531244)]⟩
private def wLn_ln2 : LnWit := ⟨2, 1, 333333333333, 333333333334, 111111111110, 111111111112, 693147180552, 693147180571, [(333333333333,333333333334), (37037037036,37037037038), (4115226337,4115226338), (457247370,457247371), (50805263,50805264), (5645029,5645030), (627225,627226), (69691,69692), (7743,7744), (860,861), (95,96), (10,11), (1,2), (0,1)]⟩
private def wLn_Sa_lo : LnWit := ⟨1208125886012, 1000000000000, 94254538353, 94254538354, 8883918000, 8883918001, 189070304354, 189070304370, [(94254538353,94254538354), (837349589,837349590), (7438945,7438946), (66086,66087), (587,588), (5,6), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1)]⟩
private def wLn_Sa_hi : LnWit := ⟨1208125917870, 1000000000000, 94254551421, 94254551422, 8883920463, 8883920464, 189070330726, 189070330742, [(94254551421,94254551422), (837349938,837349939), (7438950,7438951), (66087,66088), (587,588), (5,6), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1)]⟩
private def wLn_Sb_lo : LnWit := ⟨1107761101397, 1000000000000, 51125861145, 51125861146, 2613853677, 2613853678, 102340952617, 102340952634, [(51125861145,51125861146), (133635520,133635521), (349303,349304), (913,914), (2,3), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1)]⟩
private def wLn_Sb_hi : LnWit := ⟨1107761126690, 1000000000000, 51125872531, 51125872532, 2613854842, 2613854843, 102340975449, 102340975465, [(51125872531,51125872532), (133635609,133635610), (349304,349305), (913,914), (2,3), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1)]⟩
private def wLn_1vLo : LnWit := ⟨10137, 10000, 6803396732, 6803396733, 46286207, 46286208, 13607003404, 13607003419, [(6803396732,6803396733), (314903,314904), (14,15), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1)]⟩
private def wLn_1vHi : LnWit := ⟨10165, 10000, 8182494421, 8182494422, 66953214, 66953215, 16365354085, 16365354100, [(8182494421,8182494422), (547844,547845), (36,37), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1)]⟩
private def wLn_lem31 : LnWit := ⟨3650000, 3179550, 68884479943, 68884479944, 4745071577, 4745071578, 137987490245, 137987490261, [(68884479943,68884479944), (326861787,326861788), (1550982,1550983), (7359,7360), (34,35), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1)]⟩
private def wLn_dp : LnWit := ⟨11712, 10000, 78850405305, 78850405306, 6217386416, 6217386417, 158028864220, 158028864237, [(78850405305,78850405306), (490243438,490243439), (3048032,3048033), (18950,18951), (117,118), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1)]⟩
private def wLn_1dp : LnWit := ⟨19268, 10000, 316659833264, 316659833265, 100273450002, 100273450004, 655860595765, 655860595784, [(316659833264,316659833265), (31752573958,31752573960), (3183940137,3183940138), (319264662,319264663), (32013769,32013770), (3210131,3210132), (321890,321892), (32277,32278), (3236,3237), (324,325), (32,33), (3,4), (0,1), (0,1)]⟩
private def wLn_vLo : LnWit := ⟨17536, 10000, 273678094131, 273678094132, 74899699207, 74899699208, 561670817765, 561670817781, [(273678094131,273678094132), (20498406929,20498406931), (1535324513,1535324514), (114995344,114995345), (8613116,8613117), (645119,645120), (48319,48320), (3619,3620), (271,272), (20,21), (1,2), (0,1), (0,1), (0,1)]⟩
private def wLn_rho : LnWit := ⟨1130432, 1000000, 61223263638, 61223263639, 3748288010, 3748288011, 122599860548, 122599860563, [(61223263638,61223263639), (229482425,229482426), (860166,860167), (3224,3225), (12,13), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1)]⟩
private def wLn_1rho : LnWit := ⟨1964674, 1000000, 325389570657, 325389570658, 105878372692, 105878372693, 675326328241, 675326328259, [(325389570657,325389570658), (34451718232,34451718233), (3647691862,3647691863), (386211678,386211679), (40891463,40891465), (4329521,4329522), (458402,458403), (48534,48535), (5138,5139), (544,545), (57,58), (6,7), (0,1), (0,1)]⟩
private def wLn_12rho : LnWit := ⟨1929348, 1000000, 317254214931, 317254214932, 100650236891, 100650236893, 657182122002, 657182122019, [(317254214931,317254214932), (31931711887,31931711889), (3213934365,3213934367), (323483255,323483256), (32558666,32558667), (3277037,3277038), (329834,329835), (33197,33198), (3341,3342), (336,337), (33,34), (3,4), (0,1), (0,1)]⟩
private def wLn_r : LnWit := ⟨13593, 10000, 152290933751, 152290933752, 23192528502, 23192528504, 306969861353, 306969861369, [(152290933751,152290933752), (3532011821,3532011822), (81916284,81916285), (1899845,1899846), (44062,44063), (1021,1022), (23,24), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1)]⟩
private def wLn_rmix : LnWit := ⟨284769649, 271860000, 23192528502, 23192528503, 537893378, 537893379, 46393376426, 46393376442, [(23192528502,23192528503), (12475107,12475108), (6710,6711), (3,4), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1)]⟩

private theorem chk_Sa : checkS wS_Sa = true := by decide +kernel
private theorem chk_Sb : checkS wS_Sb = true := by decide +kernel
private theorem chk_ln2 : checkLn wLn_ln2 = true := by decide +kernel
private theorem chk_Sa_lo : checkLn wLn_Sa_lo = true := by decide +kernel
private theorem chk_Sa_hi : checkLn wLn_Sa_hi = true := by decide +kernel
private theorem chk_Sb_lo : checkLn wLn_Sb_lo = true := by decide +kernel
private theorem chk_Sb_hi : checkLn wLn_Sb_hi = true := by decide +kernel
private theorem chk_1vLo : checkLn wLn_1vLo = true := by decide +kernel
private theorem chk_1vHi : checkLn wLn_1vHi = true := by decide +kernel
private theorem chk_lem31 : checkLn wLn_lem31 = true := by decide +kernel
private theorem chk_dp : checkLn wLn_dp = true := by decide +kernel
private theorem chk_1dp : checkLn wLn_1dp = true := by decide +kernel
private theorem chk_vLo : checkLn wLn_vLo = true := by decide +kernel
private theorem chk_rho : checkLn wLn_rho = true := by decide +kernel
private theorem chk_1rho : checkLn wLn_1rho = true := by decide +kernel
private theorem chk_12rho : checkLn wLn_12rho = true := by decide +kernel
private theorem chk_r : checkLn wLn_r = true := by decide +kernel
private theorem chk_rmix : checkLn wLn_rmix = true := by decide +kernel

theorem log2_bounds :
    (693147180552 : ℝ) / CS ≤ Real.log 2 ∧ Real.log 2 ≤ (693147180571 : ℝ) / CS := by
  simpa [wLn_ln2] using checkLn_sound wLn_ln2 chk_ln2

/-- Certified `logb 2 (p / q)` bracket when `p / q ≥ 1`, shifted down by `2^s` (`w.p = p`, `w.q = q * 2^s`). -/
private theorem logb2_of_wit_ge {w : LnWit} (hchk : checkLn w = true) (p q s : ℕ)
    (hp : w.p = p) (hq : w.q = q * 2 ^ s) (hq0 : 0 < q) (hge : w.q ≤ w.p) :
    (s : ℝ) + (w.sLo : ℝ) / 693147180571 ≤ Real.logb 2 ((p : ℝ) / q) ∧
    Real.logb 2 ((p : ℝ) / q) ≤ (s : ℝ) + (w.sHi : ℝ) / 693147180552 := by
  have hln := checkLn_sound w hchk
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hCS : (0 : ℝ) < CS := by norm_num
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq0
  have h2s : (0 : ℝ) < (2 : ℝ) ^ s := by positivity
  have hqs : (0 : ℝ) < w.q := by rw [hq]; positivity
  have hshift : Real.logb 2 ((p : ℝ) / q) = (s : ℝ) + Real.log ((w.p : ℝ) / w.q) / Real.log 2 := by
    rw [Real.logb, hp, hq, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    have hdiv : (p : ℝ) / q = (2 : ℝ) ^ s * ((p : ℝ) / (q * (2 : ℝ) ^ s)) := by field_simp [hqR.ne', h2s.ne']
    have hp_pos : (0 : ℝ) < p := by
      have hwq_pos : 0 < w.q := by rw [hq]; exact Nat.mul_pos hq0 (Nat.two_pow_pos s)
      have : 0 < p := by omega
      exact_mod_cast this
    rw [hdiv, Real.log_mul h2s.ne' (by positivity), Real.log_pow, add_div, mul_div_cancel_right₀ _ hlog2_pos.ne']
  rw [hshift]
  have hln_nn : 0 ≤ Real.log ((w.p : ℝ) / w.q) :=
    Real.log_nonneg (by rw [one_le_div hqs]; exact_mod_cast hge)
  constructor
  · have h1 : ((w.sLo : ℝ) / CS) / ((693147180571 : ℝ) / CS) ≤ Real.log ((w.p : ℝ) / w.q) / Real.log 2 :=
      div_le_div₀ hln_nn hln.1 hlog2_pos log2_bounds.2
    have h2 : ((w.sLo : ℝ) / CS) / ((693147180571 : ℝ) / CS) = (w.sLo : ℝ) / 693147180571 := by field_simp [hCS.ne']
    linarith
  · have h1 : Real.log ((w.p : ℝ) / w.q) / Real.log 2 ≤ ((w.sHi : ℝ) / CS) / ((693147180552 : ℝ) / CS) :=
      div_le_div₀ (by positivity) hln.2 (by positivity) log2_bounds.1
    have h2 : ((w.sHi : ℝ) / CS) / ((693147180552 : ℝ) / CS) = (w.sHi : ℝ) / 693147180552 := by field_simp [hCS.ne']
    linarith

/-- Certified `logb 2 (p / q)` bracket when `p / q < 1`, shifted up by `2^s` (`w.p = p * 2^s`, `w.q = q`). -/
private theorem logb2_of_wit_lt {w : LnWit} (hchk : checkLn w = true) (p q s : ℕ)
    (hp : w.p = p * 2 ^ s) (hq : w.q = q) (hp0 : 0 < p) (hq0 : 0 < q) (hge : w.q ≤ w.p) :
    -(s : ℝ) + (w.sLo : ℝ) / 693147180571 ≤ Real.logb 2 ((p : ℝ) / q) ∧
    Real.logb 2 ((p : ℝ) / q) ≤ -(s : ℝ) + (w.sHi : ℝ) / 693147180552 := by
  have hln := checkLn_sound w hchk
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hCS : (0 : ℝ) < CS := by norm_num
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp0
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq0
  have h2s : (0 : ℝ) < (2 : ℝ) ^ s := by positivity
  have hshift : Real.logb 2 ((p : ℝ) / q) = -(s : ℝ) + Real.log ((w.p : ℝ) / w.q) / Real.log 2 := by
    rw [Real.logb, hp, hq, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    have hdiv : (p : ℝ) / q = ((p * (2 : ℝ) ^ s) / q) / (2 : ℝ) ^ s := by field_simp [hqR.ne', h2s.ne']
    rw [hdiv, Real.log_div (by positivity) h2s.ne', Real.log_pow, sub_div,
      mul_div_cancel_right₀ _ hlog2_pos.ne']; ring
  rw [hshift]
  have hln_nn : 0 ≤ Real.log ((w.p : ℝ) / w.q) :=
    Real.log_nonneg (by rw [one_le_div (by rw [hq]; exact hqR)]; exact_mod_cast hge)
  constructor
  · have h1 : ((w.sLo : ℝ) / CS) / ((693147180571 : ℝ) / CS) ≤ Real.log ((w.p : ℝ) / w.q) / Real.log 2 :=
      div_le_div₀ hln_nn hln.1 hlog2_pos log2_bounds.2
    have h2 : ((w.sLo : ℝ) / CS) / ((693147180571 : ℝ) / CS) = (w.sLo : ℝ) / 693147180571 := by field_simp [hCS.ne']
    linarith
  · have h1 : Real.log ((w.p : ℝ) / w.q) / Real.log 2 ≤ ((w.sHi : ℝ) / CS) / ((693147180552 : ℝ) / CS) :=
      div_le_div₀ (by positivity) hln.2 (by positivity) log2_bounds.1
    have h2 : ((w.sHi : ℝ) / CS) / ((693147180552 : ℝ) / CS) = (w.sHi : ℝ) / 693147180552 := by field_simp [hCS.ne']
    linarith

lemma rpow_le_of_le_logb2 {x c : ℝ} (hx : 0 < x) (h : c ≤ Real.logb 2 x) : (2 : ℝ) ^ c ≤ x := by
  calc (2 : ℝ) ^ c ≤ (2 : ℝ) ^ Real.logb 2 x := rpow_le_rpow_of_exponent_le (by norm_num) h
    _ = x := Real.rpow_logb (by norm_num) (by norm_num) hx

lemma le_rpow_of_logb2_le {x c : ℝ} (hx : 0 < x) (h : Real.logb 2 x ≤ c) : x ≤ (2 : ℝ) ^ c := by
  calc x = (2 : ℝ) ^ Real.logb 2 x := (Real.rpow_logb (by norm_num) (by norm_num) hx).symm
    _ ≤ (2 : ℝ) ^ c := rpow_le_rpow_of_exponent_le (by norm_num) h

/-! ## 5. Locked Exact `LM08-R3` (`24119 / 50000 = 0.48238`) Constants & Certificates -/

def outR3 : ℚ := 24119 / 50000
noncomputable def TR3 : ℝ := 4823794 / 10000000
noncomputable def ηR3 : ℝ := 52325745 / 100000000
noncomputable def αR3 : ℝ := 323 / 1000
noncomputable def γR3 : ℝ := 1677 / 323
noncomputable def vLoR3 : ℝ := 137 / 10000
noncomputable def vHiR3 : ℝ := 165 / 10000
noncomputable def dR3 : ℝ := 365 / 10000
noncomputable def dpR3 : ℝ := 366 / 10000
noncomputable def βR3 : ℝ := 43 / 1000
noncomputable def ℓR3 : ℝ := 2 / 100

noncomputable def μR3 : ℝ := 31909 / 100000
noncomputable def ρR3 : ℝ := 17663 / 1000000
noncomputable def δR3 : ℝ := 18 / 1000
noncomputable def rR3 : ℝ := 13593 / 10000
noncomputable def B0R3 : ℝ := 8543 / 10000

/-- Binary entropy `h(x) = -(x log_2 x + (1 - x) log_2 (1 - x))`. -/
noncomputable def binEnt (x : ℝ) : ℝ := -(x * Real.logb 2 x + (1 - x) * Real.logb 2 (1 - x))

theorem CA_alpha_bounds :
    (50229171 / 1000000000 : ℝ) ≤ CA αR3 ∧ CA αR3 ≤ (50229210 / 1000000000 : ℝ) := by
  have hS := checkS_sound wS_Sa chk_Sa
  dsimp only [wS_Sa] at hS
  push_cast at hS
  have hb_eq : ((323 : ℝ) / 2000) = αR3 / 2 := by unfold αR3; norm_num
  rw [hb_eq] at hS
  have hCA := CA_eq_sub_logb_S (a := αR3) (by unfold αR3; norm_num) (by unfold αR3; norm_num)
  have hlg_lo := logb2_of_wit_ge chk_Sa_lo 1208125886012 CS 0 rfl rfl (by norm_num) (by decide)
  have hlg_hi := logb2_of_wit_ge chk_Sa_hi 1208125917870 CS 0 rfl rfl (by norm_num) (by decide)
  have hSpos : (0 : ℝ) < (1208125886012 : ℝ) / CS := by norm_num
  have hmono_lo := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hSpos hS.1
  have hmono_hi := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (lt_of_lt_of_le hSpos hS.1) hS.2
  dsimp only [wLn_Sa_lo, wLn_Sa_hi] at hlg_lo hlg_hi
  push_cast at hlg_lo hlg_hi hmono_lo hmono_hi
  rw [hCA]
  have hα : αR3 = 323 / 1000 := rfl
  constructor <;> linarith [hlg_lo.1, hlg_hi.2, hmono_lo, hmono_hi, hα]

theorem CA_half_alpha_bounds :
    (13853182 / 1000000000 : ℝ) ≤ CA (αR3 / 2) ∧ CA (αR3 / 2) ≤ (13853216 / 1000000000 : ℝ) := by
  have hS := checkS_sound wS_Sb chk_Sb
  dsimp only [wS_Sb] at hS
  push_cast at hS
  have hb_eq : ((323 : ℝ) / 4000) = (αR3 / 2) / 2 := by unfold αR3; norm_num
  rw [hb_eq] at hS
  have hCA := CA_eq_sub_logb_S (a := αR3 / 2) (by unfold αR3; norm_num) (by unfold αR3; norm_num)
  have hlg_lo := logb2_of_wit_ge chk_Sb_lo 1107761101397 CS 0 rfl rfl (by norm_num) (by decide)
  have hlg_hi := logb2_of_wit_ge chk_Sb_hi 1107761126690 CS 0 rfl rfl (by norm_num) (by decide)
  have hSpos : (0 : ℝ) < (1107761101397 : ℝ) / CS := by norm_num
  have hmono_lo := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hSpos hS.1
  have hmono_hi := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (lt_of_lt_of_le hSpos hS.1) hS.2
  dsimp only [wLn_Sb_lo, wLn_Sb_hi] at hlg_lo hlg_hi
  push_cast at hlg_lo hlg_hi hmono_lo hmono_hi
  rw [hCA]
  have hα : αR3 = 323 / 1000 := rfl
  constructor <;> linarith [hlg_lo.1, hlg_hi.2, hmono_lo, hmono_hi, hα]

/-- **Master Moment Exponent Certificate**:
`(1 + γR3) * CA αR3 - ηR3 + γR3 * (ηR3 - TR3) ≤ -(3 / 1000000) < 0`. -/
theorem cert_moment_neg :
    (1 + γR3) * CA αR3 - ηR3 + γR3 * (ηR3 - TR3) ≤ -(3 / 1000000 : ℝ) := by
  have hca := CA_alpha_bounds.2
  unfold γR3 ηR3 TR3 at *
  linarith

/-- **Variance Certificate (`vLoR3 < v_* < vHiR3`)**:
`v_* = IA αR3 / (IA (αR3 / 2))^2 - 1 = 2 * ∑' j, (rSeq (αR3 / 4) (j + 1))^2 ∈ (0.0137, 0.0165)`. -/
theorem cert_vStar_bounds :
    vLoR3 < IA αR3 / (IA (αR3 / 2)) ^ 2 - 1 ∧ IA αR3 / (IA (αR3 / 2)) ^ 2 - 1 < vHiR3 := by
  have hI1 := IA_pos (a := αR3) (by unfold αR3; norm_num)
  have hI2 := IA_pos (a := αR3 / 2) (by unfold αR3; norm_num)
  have hq_pos : 0 < IA αR3 / (IA (αR3 / 2)) ^ 2 := div_pos hI1 (pow_pos hI2 2)
  have hlog_eq : Real.logb 2 (IA αR3 / (IA (αR3 / 2)) ^ 2) = CA αR3 - 2 * CA (αR3 / 2) := by
    unfold CA
    rw [Real.logb_div hI1.ne' (pow_ne_zero 2 hI2.ne'), Real.logb_pow]; ring
  have hlg_lo := logb2_of_wit_ge chk_1vLo 10137 10000 0 rfl rfl (by norm_num) (by decide)
  have hlg_hi := logb2_of_wit_ge chk_1vHi 10165 10000 0 rfl rfl (by norm_num) (by decide)
  dsimp only [wLn_1vLo, wLn_1vHi] at hlg_lo hlg_hi
  have hca := CA_alpha_bounds
  have hcb := CA_half_alpha_bounds
  have h1 : Real.logb 2 (1 + vLoR3) < Real.logb 2 (IA αR3 / (IA (αR3 / 2)) ^ 2) := by
    rw [hlog_eq, show (1 : ℝ) + vLoR3 = (10137 : ℝ) / 10000 by unfold vLoR3; norm_num]
    linarith [hlg_lo.2, hca.1, hcb.2]
  have h2 : Real.logb 2 (IA αR3 / (IA (αR3 / 2)) ^ 2) < Real.logb 2 (1 + vHiR3) := by
    rw [hlog_eq, show (1 : ℝ) + vHiR3 = (10165 : ℝ) / 10000 by unfold vHiR3; norm_num]
    linarith [hlg_hi.1, hca.2, hcb.1]
  have h1' : 1 + vLoR3 < IA αR3 / (IA (αR3 / 2)) ^ 2 := by
    rw [← Real.rpow_logb (by norm_num : (0 : ℝ) < 2) (by norm_num) (by unfold vLoR3; norm_num : 0 < 1 + vLoR3),
      ← Real.rpow_logb (by norm_num : (0 : ℝ) < 2) (by norm_num) hq_pos]
    exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) h1
  have h2' : IA αR3 / (IA (αR3 / 2)) ^ 2 < 1 + vHiR3 := by
    rw [← Real.rpow_logb (by norm_num : (0 : ℝ) < 2) (by norm_num) hq_pos,
      ← Real.rpow_logb (by norm_num : (0 : ℝ) < 2) (by norm_num) (by unfold vHiR3; norm_num : 0 < 1 + vHiR3)]
    exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) h2
  exact ⟨by linarith, by linarith⟩

/-- **Lemma 3.1 Margin Certificate**: `βR3 + 7 / 10000 ≤ dR3 * logb 2 (dR3 / ((1 - dR3) * vHiR3))`. -/
theorem cert_lem31 :
    βR3 + (7 / 10000 : ℝ) ≤ dR3 * Real.logb 2 (dR3 / ((1 - dR3) * vHiR3)) := by
  have hlg := logb2_of_wit_ge chk_lem31 3650000 1589775 1 rfl (by decide) (by norm_num) (by decide)
  dsimp only [wLn_lem31] at hlg
  have heq : dR3 / ((1 - dR3) * vHiR3) = (3650000 : ℝ) / 1589775 := by unfold dR3 vHiR3; norm_num
  rw [heq]; unfold βR3 dR3
  linarith [hlg.1]

/-- **Harmonic Sketch Sparsity Certificate (`eq:sparse`)**:
`binEnt dpR3 - dpR3 * logb 2 vLoR3 ≤ TR3 - 2 / 100`. -/
theorem cert_sketch_sparse :
    binEnt dpR3 - dpR3 * Real.logb 2 vLoR3 ≤ TR3 - (2 / 100 : ℝ) := by
  have hdp := logb2_of_wit_lt chk_dp 366 10000 5 (by decide) rfl (by norm_num) (by norm_num) (by decide)
  have h1dp := logb2_of_wit_lt chk_1dp 9634 10000 1 (by decide) rfl (by norm_num) (by norm_num) (by decide)
  have hvlo := logb2_of_wit_lt chk_vLo 137 10000 7 (by decide) rfl (by norm_num) (by norm_num) (by decide)
  dsimp only [wLn_dp, wLn_1dp, wLn_vLo] at hdp h1dp hvlo
  push_cast at hdp h1dp hvlo
  unfold binEnt
  have e1 : dpR3 = (366 : ℝ) / 10000 := rfl
  have e2 : 1 - dpR3 = (9634 : ℝ) / 10000 := by unfold dpR3; norm_num
  have e3 : vLoR3 = (137 : ℝ) / 10000 := rfl
  rw [e2]
  have h1 := hdp.1; have h2 := h1dp.1; have h3 := hvlo.1
  rw [← e1] at h1; rw [← e3] at h3
  unfold dpR3 TR3 at *
  linarith

theorem cert_TR3_lt_out : TR3 + (1 : ℝ) / (2 : ℝ) ^ 21 < (outR3 : ℝ) := by
  unfold TR3 outR3; norm_num

/-! ## 6. Certified Pillar B (`cfgR3`) `2^x` & Entropy Brackets (Replaces `Score.Pow` in R3) -/

noncomputable def HloR3 : ℝ := 128109800 / 1000000000
noncomputable def HhiR3 : ℝ := 128109820 / 1000000000
noncomputable def H2hiR3 : ℝ := 220440000 / 1000000000
noncomputable def lgRloR3 : ℝ := 442863890 / 1000000000
noncomputable def lgRmixHiR3 : ℝ := 66931500 / 1000000000

theorem rhoR3_ge_rpow : (2 : ℝ) ^ (-(58231258 / 10000000 : ℝ)) ≤ ρR3 := by
  have h := logb2_of_wit_lt chk_rho 17663 1000000 6 (by decide) rfl (by norm_num) (by norm_num) (by decide)
  dsimp only [wLn_rho] at h
  exact rpow_le_of_le_logb2 (by unfold ρR3; norm_num) (by unfold ρR3; linarith [h.1])

theorem rhoR3_le_rpow : ρR3 ≤ (2 : ℝ) ^ (-(58231257 / 10000000 : ℝ)) := by
  have h := logb2_of_wit_lt chk_rho 17663 1000000 6 (by decide) rfl (by norm_num) (by norm_num) (by decide)
  dsimp only [wLn_rho] at h
  exact le_rpow_of_logb2_le (by unfold ρR3; norm_num) (by unfold ρR3; linarith [h.2])

theorem one_sub_rhoR3_ge_rpow : (2 : ℝ) ^ (-(257101 / 10000000 : ℝ)) ≤ 1 - ρR3 := by
  have h := logb2_of_wit_lt chk_1rho 982337 1000000 1 (by decide) rfl (by norm_num) (by norm_num) (by decide)
  dsimp only [wLn_1rho] at h
  have heq : (1 : ℝ) - ρR3 = (982337 : ℝ) / 1000000 := by unfold ρR3; norm_num
  rw [heq]; exact rpow_le_of_le_logb2 (by norm_num) (by linarith [h.1])

theorem one_sub_rhoR3_le_rpow : 1 - ρR3 ≤ (2 : ℝ) ^ (-(257100 / 10000000 : ℝ)) := by
  have h := logb2_of_wit_lt chk_1rho 982337 1000000 1 (by decide) rfl (by norm_num) (by norm_num) (by decide)
  dsimp only [wLn_1rho] at h
  have heq : (1 : ℝ) - ρR3 = (982337 : ℝ) / 1000000 := by unfold ρR3; norm_num
  rw [heq]; exact le_rpow_of_logb2_le (by norm_num) (by linarith [h.2])

theorem two_rhoR3_ge_rpow : (2 : ℝ) ^ (-(48231258 / 10000000 : ℝ)) ≤ 2 * ρR3 := by
  have h := logb2_of_wit_lt chk_rho 35326 1000000 5 (by decide) rfl (by norm_num) (by norm_num) (by decide)
  dsimp only [wLn_rho] at h
  have heq : 2 * ρR3 = (35326 : ℝ) / 1000000 := by unfold ρR3; norm_num
  rw [heq]; exact rpow_le_of_le_logb2 (by norm_num) (by linarith [h.1])

theorem one_sub_two_rhoR3_ge_rpow : (2 : ℝ) ^ (-(518867 / 10000000 : ℝ)) ≤ 1 - 2 * ρR3 := by
  have h := logb2_of_wit_lt chk_12rho 964674 1000000 1 (by decide) rfl (by norm_num) (by norm_num) (by decide)
  dsimp only [wLn_12rho] at h
  have heq : (1 : ℝ) - 2 * ρR3 = (964674 : ℝ) / 1000000 := by unfold ρR3; norm_num
  rw [heq]; exact rpow_le_of_le_logb2 (by norm_num) (by linarith [h.1])

theorem rR3_ge_rpow : (2 : ℝ) ^ lgRloR3 ≤ rR3 := by
  have h := logb2_of_wit_ge chk_r 13593 10000 0 rfl rfl (by norm_num) (by decide)
  dsimp only [wLn_r] at h
  exact rpow_le_of_le_logb2 (by unfold rR3; norm_num) (by unfold rR3 lgRloR3; linarith [h.1])

theorem rR3_mix_le_rpow : (rR3 + rR3⁻¹) / 2 ≤ (2 : ℝ) ^ lgRmixHiR3 := by
  have h := logb2_of_wit_ge chk_rmix 284769649 271860000 0 rfl rfl (by norm_num) (by decide)
  dsimp only [wLn_rmix] at h
  have heq : (rR3 + rR3⁻¹) / 2 = (284769649 : ℝ) / 271860000 := by unfold rR3; norm_num
  rw [heq]; exact le_rpow_of_logb2_le (by norm_num) (by unfold lgRmixHiR3; linarith [h.2])

/-- All Pillar B (`cfgR3`) rate & feasibility inequalities bundled in one place. -/
theorem cert_cfgR3_rates :
    HhiR3 + ρR3 < 1 ∧
    δR3 < μR3 * (1 - HhiR3) ∧
    μR3 * (H2hiR3 + 2 * ρR3) + ℓR3 < ηR3 ∧
    1 - HloR3 - ρR3 ≤ B0R3 ∧
    B0R3 ≤ 2 * (1 - 2 * ρR3) * lgRloR3 ∧
    μR3 * (3 / 2 + lgRmixHiR3) < 1 / 2 ∧
    (1 / 2 : ℝ) - δR3 < TR3 ∧
    max (1 - 2 * μR3) μR3 + δR3 < TR3 ∧
    (1 - μR3 * (HloR3 - ρR3)) / 2 < TR3 ∧
    1 - ηR3 + μR3 * ρR3 < TR3 := by
  unfold HloR3 HhiR3 H2hiR3 lgRloR3 lgRmixHiR3 μR3 ρR3 δR3 ℓR3 ηR3 B0R3 TR3
  norm_num

end SS.Fast.Harmonic

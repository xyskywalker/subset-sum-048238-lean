import Submission.Fast.Det.OutBase

/-!
# The deterministic checksum output and its error

Per pattern the output is a fixed-point pair:
* outside `Valid ∧ TabOK`: `0` (the true part `Vt` vanishes);
* sampled patterns: `⌊(Σ_t ⌊Mc p̃(k_t) / μ(k_t)⌋) / N⌋` over the sampled matches;
* other patterns: `Σ_m ⌊p̃(k_m) / μ(k_m)⌋` over all matches,
where `p̃(k) = pJ k ≈ 2^F J(k) / 2^n` and `μ` is the multiplicity. The value is `toC F A · 2^n / P`.
`out_err`: when every valid pattern has at most `MM` matches, the value is within
`|Pat| (2^n/P) MM ((n+1) D + 4/2^F)` of the estimate `est`.
-/

open Finset Complex SS.Fast.Checksum

namespace SS.Fast.Det

variable {P : ℕ} [NeZero P] {q d s : ℕ}

theorem dv_approx' (F : ℕ) (z : ℤ × ℤ) (m : ℕ) (hm : 0 < m) (X : ℂ) (ε : ℝ) (h : ‖toC F z - X‖ ≤ ε) :
    ‖toC F (dvZ z m) - X / m‖ ≤ 2 / 2 ^ F + ε / m := by
  have hmr : (0 : ℝ) < m := by exact_mod_cast hm
  have h1 := dvZ_err F z m hm
  have h2 : ‖toC F z / m - X / m‖ ≤ ε / m := by
    rw [← sub_div, norm_div, Complex.norm_natCast]
    exact div_le_div_of_nonneg_right h hmr.le
  calc ‖toC F (dvZ z m) - X / m‖ = ‖(toC F (dvZ z m) - toC F z / m) + (toC F z / m - X / m)‖ := by ring_nf
    _ ≤ _ := norm_add_le _ _
    _ ≤ 2 / 2 ^ F + ε / m := add_le_add h1 h2

theorem dv_approx (F : ℕ) (z : ℤ × ℤ) (m : ℕ) (hm : 0 < m) (X : ℂ) (ε : ℝ) (h : ‖toC F z - X‖ ≤ ε) :
    ‖toC F (dvZ z m) - X / m‖ ≤ 2 / 2 ^ F + ε := by
  have hmr : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hε : 0 ≤ ε := le_trans (norm_nonneg _) h
  have := dv_approx' F z m hm X ε h
  have : ε / m ≤ ε := div_le_self hε hmr
  linarith

section
variable {n : ℕ} (e : Fin n ≃ Co q d s) (F L N MM : ℕ)
variable (b φ : Co q d s → ZMod P) (ω : LI q d → Option (ZMod P)) (ρ : ZMod P)

open Classical in
/-- Value of a match in the direct sum. -/
noncomputable def vD (pt : Pat q d) (m : Mt b φ ω pt) : ℤ × ℤ :=
  match keyM b φ ω pt m with
  | none => 0
  | some k => dvZ (pJ e F L b φ ρ k.val) (mult (keyM b φ ω pt) k)

open Classical in
/-- Value of a sampled match. -/
noncomputable def vS (pt : Pat q d) (m : Mt b φ ω pt) : ℤ × ℤ :=
  match keyM b φ ω pt m with
  | none => 0
  | some k => dvZ (smulZ (Mc b φ ω pt) (pJ e F L b φ ρ k.val)) (mult (keyM b φ ω pt) k)

open Classical in
/-- The output of one pattern. -/
noncomputable def outPt (pt : Pat q d) (u : Fin N → Fin MM) : ℤ × ℤ :=
  if Valid pt ∧ TabOK pt ∧ Samp s pt ∧ 0 < Mc b φ ω pt then
    dvZ (∑ t, if h : (u t).val < Mc b φ ω pt then vS e F L b φ ω ρ pt ((enM b φ ω pt).symm ⟨(u t).val, h⟩)
      else 0) N
  else if Valid pt ∧ TabOK pt then ∑ m, vD e F L b φ ω ρ pt m else 0

/-- The whole output. -/
noncomputable def outSum (idx : Pat q d × Fin N → Fin MM) : ℤ × ℤ :=
  ∑ pt, outPt e F L N MM b φ ω ρ pt (fun t => idx (pt, t))

end

/-- The scale `2^n / P`. -/
noncomputable def scl (n P : ℕ) : ℂ := (2 : ℂ) ^ n / P

theorem norm_scl (n P : ℕ) : ‖scl n P‖ = (2 : ℝ) ^ n / P := by
  unfold scl; rw [norm_div, norm_pow, Complex.norm_natCast]; norm_num

theorem scl_mul (n : ℕ) (X : ℂ) : scl n P * (X / 2 ^ n) = X / P := by
  have hP : (P : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne P)
  unfold scl; field_simp

open Classical in
theorem Vt_eq_sum (b φ : Co q d s → ZMod P) (ω : LI q d → Option (ZMod P)) (ρ : ZMod P) (pt : Pat q d) :
    Vt b φ ω ρ pt = ∑ m : Mt b φ ω pt, (match keyM b φ ω pt m with
      | none => 0
      | some k => Jc b φ ρ k / P / mult (keyM b φ ω pt) k) := by
  rw [sum_by_key (keyM b φ ω pt) (fun o => match o with
      | none => 0
      | some k => Jc b φ ρ k / P / mult (keyM b φ ω pt) k)]
  simp only [mul_zero, add_zero]
  unfold Vt
  refine sum_congr rfl fun k _ => ?_
  by_cases h : mult (keyM b φ ω pt) k = 0
  · have hn : ¬(patOf (xk b φ k) = pt ∧ Cov (s := s) b φ ω k) := by
      rw [← mult_ne_zero_iff]; exact fun h' => h' h
    rw [if_neg hn, h]; simp
  · have hp := (mult_ne_zero_iff b φ ω pt k).1 h
    rw [if_pos hp]
    have : (mult (keyM b φ ω pt) k : ℂ) ≠ 0 := Nat.cast_ne_zero.2 h
    field_simp

section
variable {n : ℕ} (e : Fin n ≃ Co q d s) (F L N MM : ℕ)
variable (b φ : Co q d s → ZMod P) (ω : LI q d → Option (ZMod P)) (ρ : ZMod P)

open Classical in
theorem mult_pos_of_key (pt : Pat q d) (m : Mt b φ ω pt) (k : ZMod P) (hk : keyM b φ ω pt m = some k) :
    0 < mult (keyM b φ ω pt) k := by
  unfold mult
  exact Finset.card_pos.2 ⟨m, by simp [hk]⟩

open Classical in
theorem vD_err (pt : Pat q d) (m : Mt b φ ω pt) (hF : 8 ≤ F) (hL : 30 * L ≤ 2 ^ F)
    (hD : ((n : ℝ) + 1) * Dz' F L ≤ 1) :
    ‖scl n P * toC F (vD e F L b φ ω ρ pt m) - (match keyM b φ ω pt m with
      | none => 0
      | some k => Jc b φ ρ k / P / mult (keyM b φ ω pt) k)‖ ≤
      (2 : ℝ) ^ n / P * (2 / 2 ^ F + ((n : ℝ) + 1) * Dz' F L) := by
  have h0 : (0 : ℝ) ≤ (2 : ℝ) ^ n / P * (2 / 2 ^ F + ((n : ℝ) + 1) * Dz' F L) := by
    have := Dz'_nonneg F L; positivity
  unfold vD
  rcases hk : keyM b φ ω pt m with _ | k
  · simp only [toC_zero, mul_zero, sub_zero, norm_zero]; exact h0
  · simp only
    have hm := mult_pos_of_key b φ ω pt m k hk
    have := dv_approx F (pJ e F L b φ ρ k.val) _ hm (Jc b φ ρ k / 2 ^ n) _ (pJ_err e F L b φ ρ k hF hL hD)
    rw [← norm_scl n P]
    calc ‖scl n P * toC F (dvZ (pJ e F L b φ ρ k.val) (mult (keyM b φ ω pt) k)) -
          Jc b φ ρ k / P / mult (keyM b φ ω pt) k‖
        = ‖scl n P * (toC F (dvZ (pJ e F L b φ ρ k.val) (mult (keyM b φ ω pt) k)) -
          Jc b φ ρ k / 2 ^ n / mult (keyM b φ ω pt) k)‖ := by
          rw [mul_sub, mul_div_assoc', scl_mul]
      _ ≤ ‖scl n P‖ * (2 / 2 ^ F + ((n : ℝ) + 1) * Dz' F L) := by
          rw [norm_mul]; exact mul_le_mul_of_nonneg_left this (norm_nonneg _)

open Classical in
theorem vS_err (pt : Pat q d) (m : Mt b φ ω pt) (hF : 8 ≤ F) (hL : 30 * L ≤ 2 ^ F)
    (hD : ((n : ℝ) + 1) * Dz' F L ≤ 1) (hMc : Mc b φ ω pt ≤ MM) :
    ‖scl n P * toC F (vS e F L b φ ω ρ pt m) - contrib (keyM b φ ω pt) (fun k => Jc b φ ρ k / P) m‖ ≤
      (2 : ℝ) ^ n / P * (2 / 2 ^ F + MM * (((n : ℝ) + 1) * Dz' F L)) := by
  have hD0 := Dz'_nonneg F L
  have h0 : (0 : ℝ) ≤ (2 : ℝ) ^ n / P * (2 / 2 ^ F + MM * (((n : ℝ) + 1) * Dz' F L)) := by positivity
  unfold vS contrib
  rcases hk : keyM b φ ω pt m with _ | k
  · simp only [cval, toC_zero, mul_zero, sub_zero, norm_zero]; exact h0
  · simp only [cval]
    have hm := mult_pos_of_key b φ ω pt m k hk
    have hMcr : (Mc b φ ω pt : ℝ) ≤ MM := by exact_mod_cast hMc
    have he : ‖toC F (smulZ (Mc b φ ω pt) (pJ e F L b φ ρ k.val)) - (Mc b φ ω pt : ℂ) * (Jc b φ ρ k / 2 ^ n)‖ ≤
        MM * (((n : ℝ) + 1) * Dz' F L) := by
      rw [toC_smulZ, ← mul_sub, norm_mul, Complex.norm_natCast]
      exact mul_le_mul hMcr (pJ_err e F L b φ ρ k hF hL hD) (norm_nonneg _) (by positivity)
    have := dv_approx F _ _ hm _ _ he
    rw [← norm_scl n P]
    have hcard : (Fintype.card (Mt b φ ω pt) : ℂ) = (Mc b φ ω pt : ℂ) := rfl
    calc ‖scl n P * toC F (dvZ (smulZ (Mc b φ ω pt) (pJ e F L b φ ρ k.val)) (mult (keyM b φ ω pt) k)) -
          (Fintype.card (Mt b φ ω pt) : ℂ) / mult (keyM b φ ω pt) k * (Jc b φ ρ k / P)‖
        = ‖scl n P * (toC F (dvZ (smulZ (Mc b φ ω pt) (pJ e F L b φ ρ k.val)) (mult (keyM b φ ω pt) k)) -
          (Mc b φ ω pt : ℂ) * (Jc b φ ρ k / 2 ^ n) / mult (keyM b φ ω pt) k)‖ := by
          rw [hcard, mul_sub]
          congr 2
          rw [← scl_mul n (Jc b φ ρ k)]
          ring
      _ ≤ ‖scl n P‖ * (2 / 2 ^ F + MM * (((n : ℝ) + 1) * Dz' F L)) := by
          rw [norm_mul]; exact mul_le_mul_of_nonneg_left this (norm_nonneg _)

open Classical in
/-- The estimate's term for one pattern. -/
noncomputable def estPt (en : ∀ pt, Mt b φ ω pt ≃ Fin (Mc b φ ω pt)) (pt : Pat q d) (u : Fin N → Fin MM) : ℂ :=
  if Valid pt ∧ TabOK pt ∧ Samp s pt ∧ 0 < Mc b φ ω pt then sampVal b φ ω ρ N MM en pt u else Vt b φ ω ρ pt

open Classical in
theorem est_eq (en : ∀ pt, Mt b φ ω pt ≃ Fin (Mc b φ ω pt)) (idx : Pat q d × Fin N → Fin MM) :
    est b φ ω ρ N MM en idx = ∑ pt, estPt N MM b φ ω ρ en pt (fun t => idx (pt, t)) := by
  unfold est estPt
  refine sum_congr rfl fun pt _ => ?_
  exact if_congr Iff.rfl rfl rfl

open Classical in
theorem outPt_err (pt : Pat q d) (u : Fin N → Fin MM) (hN : 0 < N) (hMM1 : 0 < MM)
    (hMM : Valid pt → TabOK pt → Mc1 b φ ω pt ≤ MM) (hF : 8 ≤ F) (hL : 30 * L ≤ 2 ^ F)
    (hD : ((n : ℝ) + 1) * Dz' F L ≤ 1) :
    ‖scl n P * toC F (outPt e F L N MM b φ ω ρ pt u) - estPt N MM b φ ω ρ (enM b φ ω) pt u‖ ≤
      (2 : ℝ) ^ n / P * (MM * (((n : ℝ) + 1) * Dz' F L + 4 / 2 ^ F)) := by
  have hD0 := Dz'_nonneg F L
  have hMMr : (1 : ℝ) ≤ MM := by exact_mod_cast hMM1
  have hK : (0 : ℝ) < 2 ^ F := by positivity
  have hc0 : (0 : ℝ) ≤ (2 : ℝ) ^ n / P := by positivity
  unfold outPt estPt
  by_cases hs : Valid pt ∧ TabOK pt ∧ Samp s pt ∧ 0 < Mc b φ ω pt
  · rw [if_pos hs, if_pos hs]
    have hMc : Mc b φ ω pt ≤ MM := le_trans (le_max_left _ _) (hMM hs.1 hs.2.1)
    set S := ∑ t, if h : (u t).val < Mc b φ ω pt then
      vS e F L b φ ω ρ pt ((enM b φ ω pt).symm ⟨(u t).val, h⟩) else 0
    set T := ∑ t, if h : (u t).val < Mc b φ ω pt then
      contrib (keyM b φ ω pt) (fun k => Jc b φ ρ k / P) ((enM b φ ω pt).symm ⟨(u t).val, h⟩) else 0
    have hT : ‖toC F S - T / scl n P‖ ≤ N * (2 / 2 ^ F + MM * (((n : ℝ) + 1) * Dz' F L)) := by
      have hsc : scl n P ≠ 0 := by
        unfold scl; have : (P : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne P); simp [this]
      rw [Finset.sum_div]
      have := sum_err F univ (fun t => if h : (u t).val < Mc b φ ω pt then
          vS e F L b φ ω ρ pt ((enM b φ ω pt).symm ⟨(u t).val, h⟩) else 0)
        (fun t => (if h : (u t).val < Mc b φ ω pt then
          contrib (keyM b φ ω pt) (fun k => Jc b φ ρ k / P) ((enM b φ ω pt).symm ⟨(u t).val, h⟩) else 0) /
            scl n P) (2 / 2 ^ F + MM * (((n : ℝ) + 1) * Dz' F L)) (fun t _ => ?_)
      · simpa using this
      · split_ifs with h
        · have h1 := vS_err e F L MM b φ ω ρ pt ((enM b φ ω pt).symm ⟨(u t).val, h⟩) hF hL hD hMc
          have hn : 0 < ‖scl n P‖ := norm_pos_iff.2 hsc
          rw [norm_scl] at hn
          have e1 : toC F (vS e F L b φ ω ρ pt ((enM b φ ω pt).symm ⟨(u t).val, h⟩)) -
              contrib (keyM b φ ω pt) (fun k => Jc b φ ρ k / P) ((enM b φ ω pt).symm ⟨(u t).val, h⟩) /
                scl n P =
              (scl n P * toC F (vS e F L b φ ω ρ pt ((enM b φ ω pt).symm ⟨(u t).val, h⟩)) -
              contrib (keyM b φ ω pt) (fun k => Jc b φ ρ k / P) ((enM b φ ω pt).symm ⟨(u t).val, h⟩)) /
                scl n P := by field_simp
          rw [e1, norm_div, norm_scl, div_le_iff₀ hn]
          linarith
        · simp only [toC_zero, zero_div, sub_zero, norm_zero]; positivity
    have hdv := dv_approx' F S N hN (T / scl n P) _ hT
    have hsc : scl n P ≠ 0 := by
      unfold scl; have : (P : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne P); simp [this]
    unfold sampVal
    have e2 : scl n P * toC F (dvZ S N) - T / N = scl n P * (toC F (dvZ S N) - T / scl n P / N) := by
      field_simp
    rw [e2, norm_mul, norm_scl]
    refine mul_le_mul_of_nonneg_left (hdv.trans ?_) hc0
    have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN
    have hNr0 : (0 : ℝ) < N := by linarith
    rw [mul_div_cancel_left₀ _ hNr0.ne']
    have h4 : (0 : ℝ) ≤ (MM - 1) * (4 / 2 ^ F) := mul_nonneg (by linarith) (by positivity)
    have e3 : (MM : ℝ) * (((n : ℝ) + 1) * Dz' F L + 4 / 2 ^ F) - (2 / 2 ^ F + (2 / 2 ^ F + MM * (((n : ℝ) + 1) * Dz' F L))) =
        (MM - 1) * (4 / 2 ^ F) := by ring
    linarith
  · rw [if_neg hs, if_neg hs]
    by_cases hv : Valid pt ∧ TabOK pt
    · rw [if_pos hv, Vt_eq_sum]
      have hMc : Mc b φ ω pt ≤ MM := le_trans (le_max_left _ _) (hMM hv.1 hv.2)
      have hMcr : (Fintype.card (Mt b φ ω pt) : ℝ) ≤ MM := by exact_mod_cast hMc
      rw [toC_sum, Finset.mul_sum, ← sum_sub_distrib]
      refine (norm_sum_le _ _).trans ?_
      calc ∑ m, ‖scl n P * toC F (vD e F L b φ ω ρ pt m) - _‖
          ≤ ∑ _m : Mt b φ ω pt, (2 : ℝ) ^ n / P * (2 / 2 ^ F + ((n : ℝ) + 1) * Dz' F L) :=
            sum_le_sum fun m _ => vD_err e F L b φ ω ρ pt m hF hL hD
        _ = Fintype.card (Mt b φ ω pt) * ((2 : ℝ) ^ n / P * (2 / 2 ^ F + ((n : ℝ) + 1) * Dz' F L)) := by
            rw [sum_const, card_univ, nsmul_eq_mul]
        _ ≤ MM * ((2 : ℝ) ^ n / P * (2 / 2 ^ F + ((n : ℝ) + 1) * Dz' F L)) :=
            mul_le_mul_of_nonneg_right hMcr (by positivity)
        _ ≤ (2 : ℝ) ^ n / P * (MM * (((n : ℝ) + 1) * Dz' F L + 4 / 2 ^ F)) := by
            rw [← sub_nonneg]
            have : (2 : ℝ) ^ n / P * (MM * (((n : ℝ) + 1) * Dz' F L + 4 / 2 ^ F)) -
                MM * ((2 : ℝ) ^ n / P * (2 / 2 ^ F + ((n : ℝ) + 1) * Dz' F L)) =
                (2 : ℝ) ^ n / P * MM * (2 / 2 ^ F) := by ring
            rw [this]; positivity
    · rw [if_neg hv, Vt_zero_of_not b φ ω ρ pt hv, toC_zero, mul_zero, sub_zero, norm_zero]
      positivity

/-- **The output is close to the estimate.** -/
theorem out_err (idx : Pat q d × Fin N → Fin MM) (hN : 0 < N) (hMM1 : 0 < MM)
    (hMM : ∀ pt, Valid pt → TabOK pt → Mc1 b φ ω pt ≤ MM) (hF : 8 ≤ F) (hL : 30 * L ≤ 2 ^ F)
    (hD : ((n : ℝ) + 1) * Dz' F L ≤ 1) :
    ‖scl n P * toC F (outSum e F L N MM b φ ω ρ idx) - est b φ ω ρ N MM (enM b φ ω) idx‖ ≤
      Fintype.card (Pat q d) * ((2 : ℝ) ^ n / P * (MM * (((n : ℝ) + 1) * Dz' F L + 4 / 2 ^ F))) := by
  rw [est_eq, outSum, toC_sum, Finset.mul_sum, ← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ pt, ‖_‖ ≤ ∑ _pt : Pat q d, (2 : ℝ) ^ n / P * (MM * (((n : ℝ) + 1) * Dz' F L + 4 / 2 ^ F)) :=
        sum_le_sum fun pt _ => outPt_err e F L N MM b φ ω ρ pt _ hN hMM1 (hMM pt) hF hL hD
    _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul]

end

end SS.Fast.Det

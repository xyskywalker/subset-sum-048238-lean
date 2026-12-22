import Submission.Fast.Checksum.SampTotal

/-!
# The checksum estimator: exactness, bias and per-pattern error

* `Vt_eq_mean`: enumerating all matches of a pattern gives its covered part exactly;
* `Vc_sub_sum_Vt`: the true count minus the covered parts is the uncovered Fourier mass;
* `bias_bound`: `E_ω |uncovered mass|² ≤ 4^{|Co|} q e^{-2^{ε d}/2}`;
* `samp_err`: on the good event, a sampled pattern's mean squared error is at most its term in `Sbound`.
-/

open Finset Real SS.Fast.Filter SS.Fast.Score

namespace SS.Fast.Checksum

variable {P : ℕ} [NeZero P] {q d s : ℕ}

open Classical in
theorem Vt_eq_mean (b φ : Co q d s → ZMod P) (ω : LI q d → Option (ZMod P)) (ρ : ZMod P) (pt : Pat q d)
    [Nonempty (Mt b φ ω pt)] :
    Vt b φ ω ρ pt = (∑ m, contrib (keyM b φ ω pt) (fun k => Jc b φ ρ k / P) m) /
      Fintype.card (Mt b φ ω pt) := by
  rw [mean_contrib, Vt]
  refine sum_congr rfl fun k _ => ?_
  by_cases h : mult (keyM b φ ω pt) k = 0
  · rw [if_pos h, if_neg]
    rw [← mult_ne_zero_iff]; exact fun h' => h' h
  · rw [if_neg h, if_pos ((mult_ne_zero_iff b φ ω pt k).1 h)]

open Classical in
theorem Vt_empty (b φ : Co q d s → ZMod P) (ω : LI q d → Option (ZMod P)) (ρ : ZMod P) (pt : Pat q d)
    (h : IsEmpty (Mt b φ ω pt)) : Vt b φ ω ρ pt = 0 := by
  unfold Vt
  refine sum_eq_zero fun k _ => ?_
  rw [if_neg]
  rw [← mult_ne_zero_iff]
  intro hm
  apply hm
  unfold mult
  rw [card_eq_zero, filter_eq_empty_iff]
  exact fun m => isEmptyElim m

open Classical in
theorem sum_Vt (b φ : Co q d s → ZMod P) (ω : LI q d → Option (ZMod P)) (ρ : ZMod P) :
    ∑ pt : Pat q d, Vt b φ ω ρ pt = ∑ k : ZMod P, if Cov (s := s) b φ ω k then Jc b φ ρ k / P else 0 := by
  unfold Vt
  rw [sum_comm]
  refine sum_congr rfl fun k _ => ?_
  have : ∀ pt : Pat q d, (if patOf (xk b φ k) = pt ∧ Cov (s := s) b φ ω k then Jc b φ ρ k / P else 0) =
      if patOf (xk b φ k) = pt then (if Cov (s := s) b φ ω k then Jc b φ ρ k / P else 0) else 0 := by
    intro pt; split_ifs <;> simp_all
  simp_rw [this]
  rw [sum_ite_eq]; simp

open Classical in
theorem Vc_sub_sum_Vt (b φ : Co q d s → ZMod P) (ω : LI q d → Option (ZMod P)) (ρ : ZMod P) :
    Vc b φ ρ - ∑ pt : Pat q d, Vt b φ ω ρ pt =
      ∑ k : ZMod P, if Cov (s := s) b φ ω k then 0 else Jc b φ ρ k / P := by
  rw [fourier, sum_Vt, sum_div, ← sum_sub_distrib]
  refine sum_congr rfl fun k _ => ?_
  split_ifs <;> ring

theorem norm_ee (y : ZMod P) : ‖ee y‖ = 1 := by
  have := normSq_ee y
  rw [Complex.normSq_eq_norm_sq] at this
  have h0 : 0 ≤ ‖ee y‖ := norm_nonneg _
  nlinarith [sq_nonneg (‖ee y‖ - 1), sq_nonneg (‖ee y‖ + 1)]

theorem norm_Jc_le {ι : Type*} [Fintype ι] [DecidableEq ι] (b φ : ι → ZMod P) (ρ k : ZMod P) :
    ‖Jc b φ ρ k‖ ≤ 2 ^ Fintype.card ι := by
  rw [Jc, norm_mul, norm_ee, one_mul, norm_prod]
  calc ∏ i, ‖1 + ee (φ i + k * b i)‖ ≤ ∏ _i : ι, (2 : ℝ) :=
        prod_le_prod₀ (fun i _ => norm_nonneg _) fun i _ => by
          refine (norm_add_le _ _).trans ?_; rw [norm_one, norm_ee]; norm_num
    _ = 2 ^ Fintype.card ι := by rw [prod_const, card_univ]

open Classical in
/-- **Bias.** The uncovered mass is small in mean square. -/
theorem bias_bound (hP : 2 ^ 40 ≤ P) (hd0 : 0 < d)
    (hd : 3 * ((Fintype.card (Fin d) : ℝ) * (2 * 32) ^ 2 / ((εq : ℝ) * d) ^ 2) ≤ 1 / 2)
    (b φ : Co q d s → ZMod P) (ρ : ZMod P) :
    PE (labLaw (P := P) (q := q) (d := d) s) (fun ω => Complex.normSq
      (∑ k : ZMod P, if Cov (s := s) b φ ω k then 0 else Jc b φ ρ k / P)) ≤
      4 ^ Fintype.card (Co q d s) * (q * exp (-((2 : ℝ) ^ ((εq : ℝ) * d) / 2))) := by
  have hL := labLaw_law (P := P) (q := q) (d := d) (s := s)
  have hPr := hP0 (P := P)
  set B : ℝ := 2 ^ Fintype.card (Co q d s)
  have hB : 0 ≤ B := by positivity
  set I : (LI q d → Option (ZMod P)) → ZMod P → ℝ := fun ω k => if Cov (s := s) b φ ω k then 0 else 1
  have hI : ∀ ω k, 0 ≤ I ω k ∧ I ω k ≤ 1 := fun ω k => by simp only [I]; split_ifs <;> norm_num
  have pt1 : ∀ ω, Complex.normSq (∑ k : ZMod P, if Cov (s := s) b φ ω k then 0 else Jc b φ ρ k / P) ≤
      B * ∑ k : ZMod P, I ω k * (B / P) := by
    intro ω
    have hn : ‖∑ k : ZMod P, if Cov (s := s) b φ ω k then 0 else Jc b φ ρ k / P‖ ≤
        ∑ k : ZMod P, I ω k * (B / P) := by
      refine (norm_sum_le _ _).trans (sum_le_sum fun k _ => ?_)
      simp only [I]; split_ifs
      · simp
      · rw [one_mul, norm_div, Complex.norm_natCast]
        exact div_le_div_of_nonneg_right (norm_Jc_le b φ ρ k) hPr.le
    have hS : ∑ k : ZMod P, I ω k * (B / P) ≤ B := by
      calc ∑ k : ZMod P, I ω k * (B / P) ≤ ∑ _k : ZMod P, 1 * (B / P) :=
            sum_le_sum fun k _ => mul_le_mul_of_nonneg_right (hI ω k).2 (by positivity)
        _ = B := by rw [sum_const, card_univ, ZMod.card, nsmul_eq_mul]; field_simp
    rw [Complex.normSq_eq_norm_sq, sq]
    have h0 : 0 ≤ ‖∑ k : ZMod P, if Cov (s := s) b φ ω k then 0 else Jc b φ ρ k / P‖ := norm_nonneg _
    calc _ ≤ B * ‖∑ k : ZMod P, if Cov (s := s) b φ ω k then 0 else Jc b φ ρ k / P‖ :=
          mul_le_mul_of_nonneg_right (hn.trans hS) h0
      _ ≤ _ := mul_le_mul_of_nonneg_left hn hB
  calc _ ≤ PE (labLaw (P := P) (q := q) (d := d) s) (fun ω => B * ∑ k : ZMod P, I ω k * (B / P)) :=
        PE_mono hL pt1
    _ = B * ∑ k : ZMod P, (B / P) * PE (labLaw (P := P) (q := q) (d := d) s) (fun ω => I ω k) := by
        rw [PE_smul, PE_sum]; congr 1; refine sum_congr rfl fun k _ => ?_
        rw [← PE_smul]; congr 1; ext ω; ring
    _ ≤ B * ∑ _k : ZMod P, (B / P) * (q * exp (-((2 : ℝ) ^ ((εq : ℝ) * d) / 2))) := by
        refine mul_le_mul_of_nonneg_left (sum_le_sum fun k _ => mul_le_mul_of_nonneg_left ?_ (by positivity)) hB
        exact cover_k hP hd0 hd b φ k
    _ = _ := by
        rw [sum_const, card_univ, ZMod.card, nsmul_eq_mul]
        simp only [B]; rw [show (4 : ℝ) = 2 * 2 by norm_num, mul_pow]; field_simp

open Classical in
/-- **Per-pattern sampling error on the good event.** -/
theorem samp_err (b φ : Co q d s → ZMod P) (ω : LI q d → Option (ZMod P)) (ρ : ZMod P) (pt : Pat q d)
    [Nonempty (Mt b φ ω pt)] (N : ℕ) (hN : 0 < N) (hG : Good b φ ω) (hv : Valid pt) :
    PE (unifL (M := Mt b φ ω pt) N) (fun ω' => Complex.normSq
      ((∑ t, contrib (keyM b φ ω pt) (fun k => Jc b φ ρ k / P) (ω' t)) / N - Vt b φ ω ρ pt)) ≤
      capM P q d s pt / N *
        ∑ k : ZMod P, if patOf (xk b φ k) = pt then Complex.normSq (Jc b φ ρ k) / (P : ℝ) ^ 2 else 0 := by
  refine (mse_pattern b φ ω ρ pt N hN).trans ?_
  have hNr : (0 : ℝ) < N := Nat.cast_pos.2 hN
  refine mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (hG pt hv).2.2 hNr.le)
    (sum_nonneg fun k _ => ?_)
  split_ifs
  · exact div_nonneg (Complex.normSq_nonneg _) (by positivity)
  · exact le_refl _

end SS.Fast.Checksum

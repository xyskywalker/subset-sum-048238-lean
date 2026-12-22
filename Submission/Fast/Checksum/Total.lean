import Submission.Fast.Checksum.Push
import Submission.Fast.Checksum.Estimator

/-!
# The whole checksum estimate and its error (sub-0.49 retune: `TabOK` spread `≤ 620000 * d`)
-/

open Finset Real SS.Fast.Filter SS.Fast.Score

namespace SS.Fast.Checksum

variable {P : ℕ} [NeZero P] {q d s : ℕ}

section
variable (b φ : Co q d s → ZMod P) (ω : LI q d → Option (ZMod P)) (ρ : ZMod P)

open Classical in
noncomputable def Mc (pt : Pat q d) : ℕ := Fintype.card (Mt b φ ω pt)

noncomputable def Mc1 (pt : Pat q d) : ℕ := max (Mc b φ ω pt) 1

end

/-- Patterns whose blocks respect the sub-arc tables' spread `D - A - E ≤ 620000` (all occurring patterns do). -/
def TabOK (pt : Pat q d) : Prop := ∀ j, SD pt j - SA pt j - SE pt j ≤ 620000 * d

section
variable (b φ : Co q d s → ZMod P) (ω : LI q d → Option (ZMod P)) (ρ : ZMod P)

open Classical in
/-- The number of sample indices of a pattern: `min(Mc1, MM)` for patterns that can occur, else `1`. -/
noncomputable def sCnt (MM : ℕ) (pt : Pat q d) : ℕ := if Valid pt ∧ TabOK pt then min (Mc1 b φ ω pt) MM else 1

/-- The law of the sample indices. -/
noncomputable def sLaw (N MM : ℕ) : Pat q d × Fin N → Fin MM → ℝ :=
  fun i x => if x.val < sCnt b φ ω MM i.1 then 1 / (sCnt b φ ω MM i.1 : ℕ) else 0

open Classical in
/-- The sampled value of pattern `pt` from indices `u`. -/
noncomputable def sampVal (N MM : ℕ) (en : ∀ pt, Mt b φ ω pt ≃ Fin (Mc b φ ω pt)) (pt : Pat q d)
    (u : Fin N → Fin MM) : ℂ :=
  (∑ t, if h : (u t).val < Mc b φ ω pt then
    contrib (keyM b φ ω pt) (fun k => Jc b φ ρ k / P) ((en pt).symm ⟨(u t).val, h⟩) else 0) / N

open Classical in
/-- The checksum estimate. -/
noncomputable def est (N MM : ℕ) (en : ∀ pt, Mt b φ ω pt ≃ Fin (Mc b φ ω pt)) (idx : Pat q d × Fin N → Fin MM) : ℂ :=
  ∑ pt : Pat q d, if Valid pt ∧ TabOK pt ∧ Samp s pt ∧ 0 < Mc b φ ω pt then sampVal b φ ω ρ N MM en pt (fun t => idx (pt, t))
    else Vt b φ ω ρ pt

/-- The uncovered Fourier mass. -/
noncomputable def Unc : ℂ := by
  classical exact ∑ k : ZMod P, if Cov (s := s) b φ ω k then 0 else Jc b φ ρ k / P

end

theorem Mc1_pos (b φ : Co q d s → ZMod P) (ω : LI q d → Option (ZMod P)) (pt : Pat q d) :
    0 < Mc1 b φ ω pt := lt_of_lt_of_le Nat.one_pos (le_max_right _ _)

theorem sCnt_pos (b φ : Co q d s → ZMod P) (ω : LI q d → Option (ZMod P)) (MM : ℕ) (hMM1 : 0 < MM)
    (pt : Pat q d) : 0 < sCnt b φ ω MM pt := by
  unfold sCnt; split_ifs
  · exact lt_min (Mc1_pos b φ ω pt) hMM1
  · exact Nat.one_pos

theorem sCnt_le (b φ : Co q d s → ZMod P) (ω : LI q d → Option (ZMod P)) (MM : ℕ) (hMM1 : 0 < MM)
    (pt : Pat q d) : sCnt b φ ω MM pt ≤ MM := by
  unfold sCnt; split_ifs
  · exact min_le_right _ _
  · exact hMM1

theorem sLaw_law (b φ : Co q d s → ZMod P) (ω : LI q d → Option (ZMod P)) (N MM : ℕ)
    (hMM1 : 0 < MM) : IsLaw (sLaw b φ ω N MM) := by
  refine ⟨fun i x => by unfold sLaw; split_ifs <;> positivity, fun i => ?_⟩
  unfold sLaw
  set c := sCnt b φ ω MM i.1
  have hc : 0 < c := sCnt_pos b φ ω MM hMM1 i.1
  rw [Fin.sum_univ_eq_sum_range (fun v => if v < c then 1 / ((c : ℕ) : ℝ) else 0) MM, ← sum_filter]
  have : (range MM).filter (· < c) = range c := by
    ext v; simp only [mem_filter, mem_range]; have : c ≤ MM := sCnt_le b φ ω MM hMM1 i.1; omega
  rw [this, sum_const, card_range, nsmul_eq_mul]
  have : (c : ℝ) ≠ 0 := by exact_mod_cast hc.ne'
  field_simp

open Classical in
/-- The per-pattern sampling error. -/
theorem samp_pattern (b φ : Co q d s → ZMod P) (ω : LI q d → Option (ZMod P)) (ρ : ZMod P) (N MM : ℕ)
    (hN : 0 < N) (hMM1 : 0 < MM) (en : ∀ pt, Mt b φ ω pt ≃ Fin (Mc b φ ω pt))
    (pt : Pat q d) (hv : Valid pt ∧ TabOK pt) (hpt : Mc1 b φ ω pt ≤ MM) (hpos : 0 < Mc b φ ω pt) :
    PE (sLaw b φ ω N MM) (fun idx => Complex.normSq
      (sampVal b φ ω ρ N MM en pt (fun t => idx (pt, t)) - Vt b φ ω ρ pt)) ≤
      (nM b φ ω pt : ℝ) / N *
        ∑ k : ZMod P, if patOf (xk b φ k) = pt then Complex.normSq (Jc b φ ρ k) / (P : ℝ) ^ 2 else 0 := by
  have hlaw := sLaw_law b φ ω N MM hMM1
  have hne : Nonempty (Mt b φ ω pt) := Fintype.card_pos_iff.mp hpos
  have hMcMM : Mc b φ ω pt ≤ MM := le_trans (le_max_left _ _) hpt
  have hMc1 : sCnt b φ ω MM pt = Mc b φ ω pt := by
    unfold sCnt; rw [if_pos hv, min_eq_left hpt]; exact max_eq_left hpos
  have h1 := PE_inj hlaw (fun t : Fin N => (pt, t)) (fun a b h => by simpa using h)
    (fun u => Complex.normSq (sampVal b φ ω ρ N MM en pt u - Vt b φ ω ρ pt))
  rw [h1]
  let e : Mt b φ ω pt → Fin MM := fun m => ⟨(en pt m).val, lt_of_lt_of_le (en pt m).2 hMcMM⟩
  have hpush := PE_push e (unifL (M := Mt b φ ω pt) N) (fun t => sLaw b φ ω N MM (pt, t)) ?_
    (fun u => Complex.normSq (sampVal b φ ω ρ N MM en pt u - Vt b φ ω ρ pt))
  · rw [hpush]
    have hval : ∀ f : Fin N → Mt b φ ω pt, sampVal b φ ω ρ N MM en pt (fun t => e (f t)) =
        (∑ t, contrib (keyM b φ ω pt) (fun k => Jc b φ ρ k / P) (f t)) / N := by
      intro f
      unfold sampVal
      congr 1
      refine sum_congr rfl fun t _ => ?_
      rw [dif_pos (en pt (f t)).2]
      congr 1
      simp [e]
    simp_rw [hval]
    exact mse_pattern b φ ω ρ pt N hN
  · intro t x
    simp only [sLaw, unifL, hMc1]
    by_cases hx : x.val < Mc b φ ω pt
    · rw [if_pos hx]
      have : univ.filter (fun y => e y = x) = {(en pt).symm ⟨x.val, hx⟩} := by
        ext m
        simp only [mem_filter, mem_univ, true_and, mem_singleton, e]
        constructor
        · intro h; rw [Equiv.eq_symm_apply]; ext; simp only; rw [← h]
        · intro h; subst h; ext; simp
      rw [this, sum_singleton]
      unfold Mc; rfl
    · rw [if_neg hx]
      have : univ.filter (fun y => e y = x) = ∅ := by
        ext m
        simp only [mem_filter, mem_univ, true_and, Finset.notMem_empty, iff_false, e]
        intro h; apply hx; rw [← h]; exact (en pt m).2
      rw [this, sum_empty]

theorem normSq_sub_le (A U : ℂ) : Complex.normSq (A - U) ≤ 2 * Complex.normSq A + 2 * Complex.normSq U := by
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im]
  nlinarith [sq_nonneg (A.re + U.re), sq_nonneg (A.im + U.im)]

theorem normSq_sum_le {κ : Type*} [Fintype κ] (D : κ → ℂ) :
    Complex.normSq (∑ k, D k) ≤ Fintype.card κ * ∑ k, Complex.normSq (D k) := by
  rw [Complex.normSq_eq_norm_sq]
  have h1 : ‖∑ k, D k‖ ≤ ∑ k, ‖D k‖ := norm_sum_le _ _
  have h2 := sum_mul_sq_le_sq_mul_sq univ (fun _ => (1 : ℝ)) (fun k => ‖D k‖)
  simp only [one_mul, one_pow, sum_const, card_univ, nsmul_eq_mul, mul_one] at h2
  calc ‖∑ k, D k‖ ^ 2 ≤ (∑ k, ‖D k‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    _ ≤ _ := by
      refine h2.trans (le_of_eq ?_)
      congr 1; refine sum_congr rfl fun k _ => ?_; rw [Complex.normSq_eq_norm_sq]

theorem sum_pat_invalid (b φ : Co q d s → ZMod P) (ρ : ZMod P) (pt : Pat q d) (hv : ¬ Valid pt) :
    ∑ k : ZMod P, (if patOf (xk b φ k) = pt then Complex.normSq (Jc b φ ρ k) / (P : ℝ) ^ 2 else 0) = 0 :=
  sum_eq_zero fun k _ => if_neg fun (h : patOf (xk b φ k) = pt) => hv (h ▸ valid_patOf (xk b φ k))

open Classical in
/-- **The checksum error on the good event.** -/
theorem chk_err (b φ : Co q d s → ZMod P) (ω : LI q d → Option (ZMod P)) (ρ : ZMod P) (N MM : ℕ)
    (hN : 0 < N) (hMM1 : 0 < MM) (hMM : ∀ pt, Valid pt → TabOK pt → Mc1 b φ ω pt ≤ MM)
    (en : ∀ pt, Mt b φ ω pt ≃ Fin (Mc b φ ω pt)) (hG : Good b φ ω) :
    PE (sLaw b φ ω N MM) (fun idx => Complex.normSq (est b φ ω ρ N MM en idx - Vc b φ ρ)) ≤
      2 * (Fintype.card (Pat q d) : ℝ) * Sbound N b φ ρ + 2 * Complex.normSq (Unc b φ ω ρ) := by
  have hlaw := sLaw_law b φ ω N MM hMM1
  set D : Pat q d → (Pat q d × Fin N → Fin MM) → ℂ := fun pt idx =>
    if Valid pt ∧ TabOK pt ∧ Samp s pt ∧ 0 < Mc b φ ω pt then sampVal b φ ω ρ N MM en pt (fun t => idx (pt, t)) - Vt b φ ω ρ pt
    else 0 with hD
  have hdec : ∀ idx, est b φ ω ρ N MM en idx - Vc b φ ρ = (∑ pt, D pt idx) - Unc b φ ω ρ := by
    intro idx
    have hU := Vc_sub_sum_Vt (s := s) b φ ω ρ
    have hUnc : Unc b φ ω ρ = Vc b φ ρ - ∑ pt : Pat q d, Vt b φ ω ρ pt := by rw [hU]; rfl
    rw [hUnc]
    have : est b φ ω ρ N MM en idx = ∑ pt, D pt idx + ∑ pt : Pat q d, Vt b φ ω ρ pt := by
      unfold est; rw [← sum_add_distrib]; refine sum_congr rfl fun pt _ => ?_
      simp only [hD]; split_ifs <;> ring
    rw [this]; ring
  set C : ℝ := (Fintype.card (Pat q d) : ℝ)
  have pw : ∀ idx, Complex.normSq (est b φ ω ρ N MM en idx - Vc b φ ρ) ≤
      2 * C * ∑ pt, Complex.normSq (D pt idx) + 2 * Complex.normSq (Unc b φ ω ρ) := by
    intro idx
    rw [hdec]
    refine (normSq_sub_le _ _).trans ?_
    have := normSq_sum_le (fun pt => D pt idx)
    nlinarith
  have per : ∀ pt, PE (sLaw b φ ω N MM) (fun idx => Complex.normSq (D pt idx)) ≤
      if Valid pt ∧ Samp s pt then capM P q d s pt / N *
        ∑ k : ZMod P, (if patOf (xk b φ k) = pt then Complex.normSq (Jc b φ ρ k) / (P : ℝ) ^ 2 else 0)
      else 0 := by
    intro pt
    have hS0 : 0 ≤ ∑ k : ZMod P, (if patOf (xk b φ k) = pt then Complex.normSq (Jc b φ ρ k) / (P : ℝ) ^ 2 else 0) :=
      sum_nonneg fun k _ => by split_ifs <;> [exact div_nonneg (Complex.normSq_nonneg _) (by positivity); exact le_refl _]
    have hNr : (0 : ℝ) < N := by exact_mod_cast hN
    by_cases hc : Valid pt ∧ TabOK pt ∧ Samp s pt ∧ 0 < Mc b φ ω pt
    · have e1 : (fun idx => Complex.normSq (D pt idx)) = fun idx => Complex.normSq
          (sampVal b φ ω ρ N MM en pt (fun t => idx (pt, t)) - Vt b φ ω ρ pt) := by
        funext idx; simp only [hD, if_pos hc]
      rw [e1]
      refine (samp_pattern b φ ω ρ N MM hN hMM1 en pt ⟨hc.1, hc.2.1⟩ (hMM pt hc.1 hc.2.1) hc.2.2.2).trans ?_
      rw [if_pos ⟨hc.1, hc.2.2.1⟩]
      refine mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right ?_ hNr.le) hS0
      rw [← card_Mt]
      have := (hG pt hc.1).2.2
      rw [← card_Mt] at this
      exact this
    · have e1 : (fun idx => Complex.normSq (D pt idx)) = fun _ => 0 := by
        funext idx; simp only [hD, if_neg hc, map_zero]
      rw [e1, PE_const hlaw]
      split_ifs
      · exact mul_nonneg (div_nonneg (capM_pos pt).le hNr.le) hS0
      · exact le_refl _
  calc _ ≤ PE (sLaw b φ ω N MM) (fun idx => 2 * C * ∑ pt, Complex.normSq (D pt idx) +
        2 * Complex.normSq (Unc b φ ω ρ)) := PE_mono hlaw pw
    _ = 2 * C * ∑ pt, PE (sLaw b φ ω N MM) (fun idx => Complex.normSq (D pt idx)) +
        2 * Complex.normSq (Unc b φ ω ρ) := by
        rw [PE_add, PE_smul, PE_sum, PE_const hlaw]
    _ ≤ _ := by
        have hC : 0 ≤ 2 * C := by positivity
        have := mul_le_mul_of_nonneg_left (sum_le_sum fun pt (_ : pt ∈ univ) => per pt) hC
        unfold Sbound
        linarith

open Classical in
/-- **The checksum fails with small probability** (ideal laws). -/
theorem chk_bad (b : Co q d s → ZMod P) (ρ : ZMod P) (N MM : ℕ) (hN : 0 < N)
    (hMM1 : 0 < MM) (hMM : ∀ φ ω, Good b φ ω → ∀ pt, Valid pt → TabOK pt → Mc1 b φ ω pt ≤ MM)
    (en : ∀ φ ω pt, Mt b φ ω pt ≃ Fin (Mc b φ ω pt)) {δ : ℝ} (hδ : 0 < δ) {GB SB BB : ℝ}
    (hGd : PE (unifP (P := P) (Co q d s)) (fun φ => PE (labLaw (P := P) (q := q) (d := d) s)
      (fun ω => if Good b φ ω then (0 : ℝ) else 1)) ≤ GB)
    (hS : PE (unifP (P := P) (Co q d s)) (fun φ => Sbound N b φ ρ) ≤ SB)
    (hB : ∀ φ, PE (labLaw (P := P) (q := q) (d := d) s) (fun ω => Complex.normSq (Unc b φ ω ρ)) ≤ BB) :
    PE (unifP (P := P) (Co q d s)) (fun φ => PE (labLaw (P := P) (q := q) (d := d) s) (fun ω =>
      PE (sLaw b φ ω N MM) (fun idx =>
        if Good b φ ω ∧ Complex.normSq (est b φ ω ρ N MM (en φ ω) idx - Vc b φ ρ) < δ ^ 2 then (0 : ℝ) else 1)))
      ≤ GB + (2 * (Fintype.card (Pat q d) : ℝ) * SB + 2 * BB) / δ ^ 2 := by
  have hU := unifP_law (P := P) (Co q d s)
  have hL := labLaw_law (P := P) (q := q) (d := d) (s := s)
  set C : ℝ := (Fintype.card (Pat q d) : ℝ)
  have hδ2 : 0 < δ ^ 2 := by positivity
  have hSb0 : ∀ φ, 0 ≤ Sbound N b φ ρ := fun φ => by
    unfold Sbound
    refine sum_nonneg fun pt _ => ?_
    split_ifs
    · refine mul_nonneg (div_nonneg (capM_pos pt).le (Nat.cast_nonneg _)) (sum_nonneg fun k _ => ?_)
      split_ifs
      · exact div_nonneg (Complex.normSq_nonneg _) (by positivity)
      · exact le_refl _
    · exact le_refl _
  have inner : ∀ φ ω, PE (sLaw b φ ω N MM) (fun idx =>
      if Good b φ ω ∧ Complex.normSq (est b φ ω ρ N MM (en φ ω) idx - Vc b φ ρ) < δ ^ 2 then (0 : ℝ) else 1) ≤
      (if Good b φ ω then (0 : ℝ) else 1) +
        (2 * C * Sbound N b φ ρ + 2 * Complex.normSq (Unc b φ ω ρ)) / δ ^ 2 := by
    intro φ ω
    have hl := sLaw_law b φ ω N MM hMM1
    have hrest : 0 ≤ (2 * C * Sbound N b φ ρ + 2 * Complex.normSq (Unc b φ ω ρ)) / δ ^ 2 := by
      have := hSb0 φ; have := Complex.normSq_nonneg (Unc b φ ω ρ); positivity
    by_cases hG : Good b φ ω
    · rw [if_pos hG, zero_add]
      have herr := chk_err b φ ω ρ N MM hN hMM1 (hMM φ ω hG) (en φ ω) hG
      calc _ ≤ PE (sLaw b φ ω N MM) (fun idx =>
            Complex.normSq (est b φ ω ρ N MM (en φ ω) idx - Vc b φ ρ) / δ ^ 2) := by
            refine PE_mono hl fun idx => ?_
            split_ifs with h
            · exact div_nonneg (Complex.normSq_nonneg _) hδ2.le
            · rw [le_div_iff₀ hδ2, one_mul]; push_neg at h; exact h hG
        _ = PE (sLaw b φ ω N MM) (fun idx =>
            Complex.normSq (est b φ ω ρ N MM (en φ ω) idx - Vc b φ ρ)) / δ ^ 2 := by
            rw [div_eq_mul_inv, mul_comm, ← PE_smul]; congr 1; funext idx; ring
        _ ≤ _ := div_le_div_of_nonneg_right herr hδ2.le
    · rw [if_neg hG]
      have : (fun idx : Pat q d × Fin N → Fin MM =>
          if Good b φ ω ∧ Complex.normSq (est b φ ω ρ N MM (en φ ω) idx - Vc b φ ρ) < δ ^ 2 then (0 : ℝ) else 1)
          = fun _ => 1 := by funext idx; rw [if_neg (fun h => hG h.1)]
      rw [this, PE_const hl]; linarith
  have step2 : ∀ φ, PE (labLaw (P := P) (q := q) (d := d) s) (fun ω => PE (sLaw b φ ω N MM) (fun idx =>
      if Good b φ ω ∧ Complex.normSq (est b φ ω ρ N MM (en φ ω) idx - Vc b φ ρ) < δ ^ 2 then (0 : ℝ) else 1)) ≤
      PE (labLaw (P := P) (q := q) (d := d) s) (fun ω => if Good b φ ω then (0 : ℝ) else 1) +
        (2 * C * Sbound N b φ ρ + 2 * BB) / δ ^ 2 := by
    intro φ
    refine (PE_mono hL (inner φ)).trans ?_
    rw [PE_add]
    refine add_le_add_right ?_ _
    have e : (fun ω => (2 * C * Sbound N b φ ρ + 2 * Complex.normSq (Unc b φ ω ρ)) / δ ^ 2) =
        fun ω => (2 * C * Sbound N b φ ρ) / δ ^ 2 + (2 / δ ^ 2) * Complex.normSq (Unc b φ ω ρ) := by
      funext ω; ring
    rw [e, PE_add, PE_const hL, PE_smul]
    have := hB φ
    have h2 : (2 / δ ^ 2) * PE (labLaw (P := P) (q := q) (d := d) s) (fun ω => Complex.normSq (Unc b φ ω ρ)) ≤
        (2 / δ ^ 2) * BB := mul_le_mul_of_nonneg_left this (by positivity)
    have : (2 * C * Sbound N b φ ρ + 2 * BB) / δ ^ 2 = 2 * C * Sbound N b φ ρ / δ ^ 2 + 2 / δ ^ 2 * BB := by ring
    linarith
  refine (PE_mono hU step2).trans ?_
  rw [PE_add]
  have e : (fun φ => (2 * C * Sbound N b φ ρ + 2 * BB) / δ ^ 2) =
      fun φ => (2 * C / δ ^ 2) * Sbound N b φ ρ + 2 * BB / δ ^ 2 := by funext φ; ring
  rw [e, PE_add, PE_smul, PE_const hU]
  have hC : 0 ≤ 2 * C / δ ^ 2 := by positivity
  have := mul_le_mul_of_nonneg_left hS hC
  have : (2 * C * SB + 2 * BB) / δ ^ 2 = 2 * C / δ ^ 2 * SB + 2 * BB / δ ^ 2 := by ring
  linarith

end SS.Fast.Checksum

import Submission.Fast.HL.HsMath

/-!
# Pillar A Word-RAM 16th-Root Phase Recovery (`HL/HsRec.lean`)

Implements `hsPhaseRecC` computing `hrOut := phaseRecF P R (fun r => (aHsURe[r*m+h], aHsUIm[r*m+h]))`
bit-for-bit using `aHsE16Re/Im[0..15]`, zero floating point, and `O(R)` Word-RAM steps (`≤ 900 * R + 1800`).
-/

open Finset SS.Fast SS.Fast.Det SS.Fast.Harmonic

namespace SS.Fast.Impl.HL

/-- Exact integer `hrVal := sqDist16 (aHsE16[hrIdx]) (hrU01, hrU02) (hrUr1, hrUr2)`. -/
def hsSqDist16C : Cm :=
  .seq (.asg hrW1 (.ld aHsE16Re (.r hrIdx)))
  (.seq (.asg hrW2 (.ld aHsE16Im (.r hrIdx)))
  (.seq (.asg hrD1 (.bin .sub (.bin .mul (.k 65536) (.r hrUr1))
          (.bin .sub (.bin .mul (.r hrW1) (.r hrU01)) (.bin .mul (.r hrW2) (.r hrU02)))))
  (.seq (.asg hrD2 (.bin .sub (.bin .mul (.k 65536) (.r hrUr2))
          (.bin .add (.bin .mul (.r hrW1) (.r hrU02)) (.bin .mul (.r hrW2) (.r hrU01)))))
  (.seq (hsZabsC hrD1 hrD1)
  (.seq (hsZabsC hrD2 hrD2)
        (.asg hrVal (.bin .add (.bin .mul (.r hrD1) (.r hrD1)) (.bin .mul (.r hrD2) (.r hrD2)))))))))

theorem hsSqDist16C_wfB : wfcB 2300 hsSqDist16C = true := by decide +kernel

/-- Complete `R`-step 16th-root phase recovery: computes `hrOut := phaseRecF hsP hrR U`
reading `U r` from `(aHsURe[r * hrM + hrH], aHsUIm[r * hrM + hrH])` (`1 ≤ R`). -/
def hsPhaseRecC : Cm :=
  .seq (.asg hrU01 (.ld aHsURe (.r hrH)))
  (.seq (.asg hrU02 (.ld aHsUIm (.r hrH)))
  (.seq (.asg hrUr1 (.ld aHsURe (.bin .add (.r hrM) (.r hrH))))
  (.seq (.asg hrUr2 (.ld aHsUIm (.bin .add (.r hrM) (.r hrH))))
  (.seq (.asg hrBest (.k 0))
  (.seq (.asg hrIdx (.k 0))
  (.seq hsSqDist16C
  (.seq (.asg hrBestV (.r hrVal))
  (.seq (.asg hrLim (.k 15))
  (.seq (.rep hrK hrLim
          (.seq (.asg hrIdx (.bin .add (.r hrK) (.k 1)))
          (.seq hsSqDist16C
                (.ite (.r hrVal) (.r hrBestV)
                  (.seq (.asg hrBestV (.r hrVal)) (.asg hrBest (.r hrIdx))) .skip))))
  (.seq (.asg hrQ (.r hrBest))
  (.seq (.asg hrPow (.k 16))
  (.seq (.asg hrLim (.bin .sub (.r hrR) (.k 1)))
  (.seq (.rep hrStep hrLim
          (.seq (.asg hrPow (.bin .mul (.k 2) (.r hrPow)))
          (.seq (.asg hrT (.bin .add (.bin .mul (.bin .add (.r hrStep) (.k 2)) (.r hrM)) (.r hrH)))
          (.seq (.asg hrUr1 (.ld aHsURe (.r hrT)))
          (.seq (.asg hrUr2 (.ld aHsUIm (.r hrT)))
          (.seq (.asg hrBest (.k 0))
          (.seq (.asg hrIdx (.bin .rem (.bin .add (.bin .mul (.k 2) (.r hrQ)) (.k 12)) (.k 16)))
          (.seq hsSqDist16C
          (.seq (.asg hrBestV (.r hrVal))
          (.seq (.asg hrT (.k 8))
          (.seq (.rep hrJ hrT
                  (.seq (.asg hrIdx (.bin .rem
                          (.bin .add (.bin .add (.bin .mul (.k 2) (.r hrQ)) (.bin .add (.r hrJ) (.k 1))) (.k 12))
                          (.k 16)))
                  (.seq hsSqDist16C
                        (.ite (.r hrVal) (.r hrBestV)
                          (.seq (.asg hrBestV (.r hrVal)) (.asg hrBest (.bin .add (.r hrJ) (.k 1)))) .skip))))
                (.asg hrQ (.bin .rem
                  (.bin .sub (.bin .add (.bin .add (.bin .mul (.k 2) (.r hrQ)) (.r hrBest)) (.r hrPow)) (.k 4))
                  (.r hrPow))))))))))))))
        (.asg hrOut (.bin .rem
          (.bin .div (.bin .add (.bin .mul (.r hsP) (.r hrQ)) (.bin .div (.r hrPow) (.k 2))) (.r hrPow))
          (.r hsP))))))))))))))))

theorem hsPhaseRecC_wfB : wfcB 2300 hsPhaseRecC = true := by decide +kernel

section
variable (E : Env)

/-- Helper: `|(e16Tab k).1| ≤ 131072` and `|(e16Tab k).2| ≤ 131072`. -/
theorem e16Tab_bd (k : ℕ) : |(e16Tab k).1| ≤ 131072 ∧ |(e16Tab k).2| ≤ 131072 := by
  unfold e16Tab
  have h := expA_bd 16 (by norm_num) 4 (k % 16) (by norm_num)
  norm_num at h ⊢; exact h

/-- Helper: `sqDist16` upper bound when `|u0|, |ur| ≤ M`. -/
theorem sqDist16_le (k : ℕ) (u0 ur : ℤ × ℤ) {M : ℤ} (hM : 0 ≤ M)
    (hu01 : |u0.1| ≤ M) (hu02 : |u0.2| ≤ M) (hur1 : |ur.1| ≤ M) (hur2 : |ur.2| ≤ M) :
    (sqDist16 (e16Tab k) u0 ur : ℤ) ≤ 2 * (327680 * M) ^ 2 := by
  obtain ⟨hw1, hw2⟩ := e16Tab_bd k
  set w := e16Tab k
  have hd1 : |65536 * ur.1 - (w.1 * u0.1 - w.2 * u0.2)| ≤ 327680 * M := by
    have h1 : |65536 * ur.1| ≤ 65536 * M := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℤ) < 65536)]; linarith
    have h2 : |w.1 * u0.1| ≤ 131072 * M := by
      rw [abs_mul]; exact mul_le_mul hw1 hu01 (abs_nonneg _) (by norm_num)
    have h3 : |w.2 * u0.2| ≤ 131072 * M := by
      rw [abs_mul]; exact mul_le_mul hw2 hu02 (abs_nonneg _) (by norm_num)
    have h4 := (abs_sub _ _).trans (add_le_add h1 ((abs_sub _ _).trans (add_le_add h2 h3)))
    linarith
  have hd2 : |65536 * ur.2 - (w.1 * u0.2 + w.2 * u0.1)| ≤ 327680 * M := by
    have h1 : |65536 * ur.2| ≤ 65536 * M := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℤ) < 65536)]; linarith
    have h2 : |w.1 * u0.2| ≤ 131072 * M := by
      rw [abs_mul]; exact mul_le_mul hw1 hu02 (abs_nonneg _) (by norm_num)
    have h3 : |w.2 * u0.1| ≤ 131072 * M := by
      rw [abs_mul]; exact mul_le_mul hw2 hu01 (abs_nonneg _) (by norm_num)
    have h4 := (abs_sub _ _).trans (add_le_add h1 ((abs_add_le _ _).trans (add_le_add h2 h3)))
    linarith
  unfold sqDist16
  push_cast
  have hs1 : |65536 * ur.1 - ((e16Tab k).1 * u0.1 - (e16Tab k).2 * u0.2)| ^ 2 ≤ (327680 * M) ^ 2 := by
    rw [sq_abs]
    have := abs_le.mp hd1; dsimp only [w] at this; nlinarith only [this, hM]
  have hs2 : |65536 * ur.2 - ((e16Tab k).1 * u0.2 + (e16Tab k).2 * u0.1)| ^ 2 ≤ (327680 * M) ^ 2 := by
    rw [sq_abs]
    have := abs_le.mp hd2; dsimp only [w] at this; nlinarith only [this, hM]
  linarith only [hs1, hs2]

theorem hsSqDist16C_den (σ : St) (k : ℕ) (u0 ur : ℤ × ℤ) (M : ℤ) (hw : 20 ≤ E.w)
    (hM : 0 ≤ M) (hk : k < 16) (hA16 : E.A * 16 ≤ 2 ^ (E.w - 1))
    (hE16 : ∀ j < 16, σ.arr aHsE16Re j = zenc E.w (e16Tab j).1 ∧ σ.arr aHsE16Im j = zenc E.w (e16Tab j).2)
    (rH : σ.reg fH = 2 ^ (E.w - 1)) (rIdx : σ.reg hrIdx = k)
    (rU01 : σ.reg hrU01 = zenc E.w u0.1) (rU02 : σ.reg hrU02 = zenc E.w u0.2)
    (rUr1 : σ.reg hrUr1 = zenc E.w ur.1) (rUr2 : σ.reg hrUr2 = zenc E.w ur.2)
    (hu01 : |u0.1| ≤ M) (hu02 : |u0.2| ≤ M) (hur1 : |ur.1| ≤ M) (hur2 : |ur.2| ≤ M)
    (hM_bd : 2 * (327680 * M) ^ 2 < 2 ^ (E.w - 1)) :
    ∃ τ c, den E hsSqDist16C σ = (.ok τ, c) ∧ c ≤ 180 ∧
      τ.reg hrVal = sqDist16 (e16Tab k) u0 ur ∧
      (∀ y, y ∉ wr hsSqDist16C → τ.reg y = σ.reg y) ∧ τ.arr = σ.arr ∧ τ.pos = σ.pos := by
  have h2_20 : 2 ^ 20 ≤ 2 ^ E.w := Nat.pow_le_pow_right (by norm_num) hw
  have hkw : k < 2 ^ E.w := by omega
  have h65w : 65536 < 2 ^ E.w := by omega
  have hAk : E.A * (k + 1) ≤ 2 ^ (E.w - 1) := le_trans (Nat.mul_le_mul_left _ (by omega)) hA16
  set w := e16Tab k
  obtain ⟨hw1, hw2⟩ := e16Tab_bd k
  have hD1_bd : |65536 * ur.1 - (w.1 * u0.1 - w.2 * u0.2)| ≤ 327680 * M := by
    have h1 : |65536 * ur.1| ≤ 65536 * M := by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℤ) < 65536)]; linarith
    have h2 : |w.1 * u0.1| ≤ 131072 * M := by rw [abs_mul]; exact mul_le_mul hw1 hu01 (abs_nonneg _) (by norm_num)
    have h3 : |w.2 * u0.2| ≤ 131072 * M := by rw [abs_mul]; exact mul_le_mul hw2 hu02 (abs_nonneg _) (by norm_num)
    linarith [(abs_sub _ _).trans (add_le_add h1 ((abs_sub _ _).trans (add_le_add h2 h3)))]
  have hD2_bd : |65536 * ur.2 - (w.1 * u0.2 + w.2 * u0.1)| ≤ 327680 * M := by
    have h1 : |65536 * ur.2| ≤ 65536 * M := by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℤ) < 65536)]; linarith
    have h2 : |w.1 * u0.2| ≤ 131072 * M := by rw [abs_mul]; exact mul_le_mul hw1 hu02 (abs_nonneg _) (by norm_num)
    have h3 : |w.2 * u0.1| ≤ 131072 * M := by rw [abs_mul]; exact mul_le_mul hw2 hu01 (abs_nonneg _) (by norm_num)
    linarith [(abs_sub _ _).trans (add_le_add h1 ((abs_add_le _ _).trans (add_le_add h2 h3)))]
  have h327_lt : 327680 * M < 2 ^ (E.w - 1) := by
    have h1 : 327680 * M ≤ (327680 * M) ^ 2 + 1 := by nlinarith
    have h2 : 0 ≤ (327680 * M) ^ 2 := sq_nonneg _
    have h3 : (1 : ℤ) < 2 ^ (E.w - 1) := by
      have : (2 : ℤ) ^ 19 ≤ 2 ^ (E.w - 1) := pow_le_pow_right₀ (by norm_num) (by omega)
      linarith
    by_cases h0 : 327680 * M = 0
    · linarith
    · have : 1 ≤ 327680 * M := by omega
      nlinarith
  have d1 := den_asg_eq (E := E) (σ := σ) (x := hrW1) (e := .ld aHsE16Re (.r hrIdx))
    (by simp [sf, ev_r' rIdx hkw, hAk]) (by rw [ev_ld (ev_r' rIdx hkw), (hE16 k hk).1]) (zenc_lt _ _)
  set σ1 := σ.set hrW1 (zenc E.w w.1)
  have d2 := den_asg_eq (E := E) (σ := σ1) (x := hrW2) (e := .ld aHsE16Im (.r hrIdx))
    (by simp [sf, ev_r' (show σ1.reg hrIdx = k by simp [σ1, rIdx]) hkw, hAk])
    (by rw [ev_ld (ev_r' (show σ1.reg hrIdx = k by simp [σ1, rIdx]) hkw)]; exact (hE16 k hk).2) (zenc_lt _ _)
  set σ2 := σ1.set hrW2 (zenc E.w w.2)
  have e65 : ev E σ2 (.k 65536) = zenc E.w (65536 : ℤ) := by
    rw [ev_k h65w]; exact_mod_cast (zenc_natCast E.w 65536 h65w).symm
  set zD1 : ℤ := 65536 * ur.1 - (w.1 * u0.1 - w.2 * u0.2)
  set zD2 : ℤ := 65536 * ur.2 - (w.1 * u0.2 + w.2 * u0.1)
  have eD1 : ev E σ2 (.bin .sub (.bin .mul (.k 65536) (.r hrUr1))
      (.bin .sub (.bin .mul (.r hrW1) (.r hrU01)) (.bin .mul (.r hrW2) (.r hrU02)))) = zenc E.w zD1 :=
    ev_zsub (ev_zmul e65 (ev_zr (by simp [σ2, σ1, rUr1])))
      (ev_zsub (ev_zmul (ev_zr (by simp [σ2, σ1])) (ev_zr (by simp [σ2, σ1, rU01])))
        (ev_zmul (ev_zr (by simp [σ2])) (ev_zr (by simp [σ2, σ1, rU02]))))
  have d3 := den_asg_eq (E := E) (σ := σ2) (x := hrD1) (by simp [sf]) eD1 (zenc_lt _ _)
  set σ3 := σ2.set hrD1 (zenc E.w zD1)
  have e65_3 : ev E σ3 (.k 65536) = zenc E.w (65536 : ℤ) := by
    rw [ev_k h65w]; exact_mod_cast (zenc_natCast E.w 65536 h65w).symm
  have eD2 : ev E σ3 (.bin .sub (.bin .mul (.k 65536) (.r hrUr2))
      (.bin .add (.bin .mul (.r hrW1) (.r hrU02)) (.bin .mul (.r hrW2) (.r hrU01)))) = zenc E.w zD2 :=
    ev_zsub (ev_zmul e65_3 (ev_zr (by simp [σ3, σ2, σ1, rUr2])))
      (ev_zadd (ev_zmul (ev_zr (by simp [σ3, σ2, σ1])) (ev_zr (by simp [σ3, σ2, σ1, rU02])))
        (ev_zmul (ev_zr (by simp [σ3, σ2])) (ev_zr (by simp [σ3, σ2, σ1, rU01]))))
  have d4 := den_asg_eq (E := E) (σ := σ3) (x := hrD2) (by simp [sf]) eD2 (zenc_lt _ _)
  set σ4 := σ3.set hrD2 (zenc E.w zD2)
  obtain ⟨c5, d5, hc5⟩ := hsZabsC_den E σ4 hrD1 hrD1 zD1 (by omega) (by simp [σ4, σ3])
    (by simp [σ4, σ3, σ2, σ1, rH]) (by rw [abs_le] at hD1_bd; linarith) (by rw [abs_le] at hD1_bd; linarith)
  set σ5 := σ4.set hrD1 zD1.natAbs
  obtain ⟨c6, d6, hc6⟩ := hsZabsC_den E σ5 hrD2 hrD2 zD2 (by omega) (by simp [σ5, σ4])
    (by simp [σ5, σ4, σ3, σ2, σ1, rH]) (by rw [abs_le] at hD2_bd; linarith) (by rw [abs_le] at hD2_bd; linarith)
  set σ6 := σ5.set hrD2 zD2.natAbs
  have hsq_lt : zD1.natAbs * zD1.natAbs + zD2.natAbs * zD2.natAbs < 2 ^ E.w := by
    have hle := sqDist16_le k u0 ur hM hu01 hu02 hur1 hur2
    have hpow : (2 : ℤ) ^ (E.w - 1) < 2 ^ E.w := pow_lt_pow_right₀ (by norm_num) (by omega)
    have hcast : ((zD1.natAbs * zD1.natAbs + zD2.natAbs * zD2.natAbs : ℕ) : ℤ) = (sqDist16 w u0 ur : ℤ) := by
      unfold sqDist16; push_cast; ring
    have : ((zD1.natAbs * zD1.natAbs + zD2.natAbs * zD2.natAbs : ℕ) : ℤ) < 2 ^ E.w := by linarith
    exact_mod_cast this
  have hna1_lt : zD1.natAbs < 2 ^ E.w := by
    have : (zD1.natAbs : ℤ) = |zD1| := Int.natCast_natAbs zD1
    have hpow : (2 : ℤ) ^ (E.w - 1) < 2 ^ E.w := pow_lt_pow_right₀ (by norm_num) (by omega)
    exact_mod_cast (by linarith : (zD1.natAbs : ℤ) < 2 ^ E.w)
  have hna2_lt : zD2.natAbs < 2 ^ E.w := by
    have : (zD2.natAbs : ℤ) = |zD2| := Int.natCast_natAbs zD2
    have hpow : (2 : ℤ) ^ (E.w - 1) < 2 ^ E.w := pow_lt_pow_right₀ (by norm_num) (by omega)
    exact_mod_cast (by linarith : (zD2.natAbs : ℤ) < 2 ^ E.w)
  have eVal : ev E σ6 (.bin .add (.bin .mul (.r hrD1) (.r hrD1)) (.bin .mul (.r hrD2) (.r hrD2))) =
      sqDist16 w u0 ur := by
    have h1 := ev_add
      (ev_mul (ev_r' (show σ6.reg hrD1 = zD1.natAbs by simp [σ6, σ5]) hna1_lt)
        (ev_r' (show σ6.reg hrD1 = zD1.natAbs by simp [σ6, σ5]) hna1_lt) (by omega))
      (ev_mul (ev_r' (show σ6.reg hrD2 = zD2.natAbs by simp [σ6]) hna2_lt)
        (ev_r' (show σ6.reg hrD2 = zD2.natAbs by simp [σ6]) hna2_lt) (by omega)) hsq_lt
    simpa [sqDist16, sq] using h1
  have d7 := den_asg_eq (E := E) (σ := σ6) (x := hrVal) (by simp [sf]) eVal (by simpa [sqDist16, sq] using hsq_lt)
  set σ7 := σ6.set hrVal (sqDist16 w u0 ur)
  have hd : den E hsSqDist16C σ = (.ok σ7, _) :=
    den_seq d1 (den_seq d2 (den_seq d3 (den_seq d4 (den_seq d5 (den_seq d6 d7)))))
  refine ⟨σ7, _, hd, ?_, by simp [σ7],
    fun y hy => den_frame hsSqDist16C σ _ (by rw [hd]) y hy,
    by simp [σ7, σ6, σ5, σ4, σ3, σ2, σ1], by simp [σ7, σ6, σ5, σ4, σ3, σ2, σ1]⟩
  · have hcc65 : cc 65536 ≤ 45 := le_trans (hsCc_lt_pow 17 65536 (by norm_num)) (by norm_num)
    simp only [ecost_bin, ecost_ld, ecost_r, ecost_k]; omega

/-- Helper: `argMinNatInt` satisfies step recurrence and achieves `f (argMinNatInt f m)`. -/
private lemma argMinNatInt_step (f : ℕ → ℕ) (k : ℕ) (hk : 1 ≤ k) :
    argMinNatInt f (k + 1) = if f k < f (argMinNatInt f k) then k else argMinNatInt f k := by
  conv_lhs => unfold argMinNatInt
  simp only [show k ≠ 0 by omega, ↓reduceIte]

theorem phaseRecQF_lt (U : ℕ → ℤ × ℤ) : ∀ r ≥ 1, phaseRecQF U r < 2 ^ (r + 3) := by
  intro r hr; induction r with
  | zero => omega
  | succ m _ =>
    cases m with
    | zero =>
      unfold phaseRecQF phaseRecInitF
      have hbd : ∀ (f : ℕ → ℕ) (m : ℕ), 1 ≤ m → argMinNatInt f m < m := by
        intro f m hm; induction m with
        | zero => omega
        | succ t iht =>
          cases t with
          | zero => simp [argMinNatInt]
          | succ s =>
            rw [argMinNatInt_step f (s + 1) (by omega)]
            split_ifs
            · omega
            · exact lt_trans (iht (by omega)) (by omega)
      exact hbd _ 16 (by norm_num)
    | succ k =>
      unfold phaseRecQF phaseRecStepF
      exact Nat.mod_lt _ (by positivity)

set_option maxHeartbeats 500000 in
theorem hsPhaseRecC_den (σ : St) (P R m h : ℕ) (U : ℕ → ℤ × ℤ) (M : ℤ)
    (hw : 20 ≤ E.w) (hP : 2 ≤ P) (hR : 1 ≤ R) (hm : 1 ≤ m) (hh : h < m) (hM : 0 ≤ M)
    (hA16 : E.A * 16 ≤ 2 ^ (E.w - 1)) (hAU : E.A * ((R + 1) * m) ≤ 2 ^ (E.w - 1))
    (hPR_w : P * 2 ^ (R + 3) + 2 ^ (R + 2) < 2 ^ E.w)
    (hRM_w : (R + 2) * m < 2 ^ E.w)
    (hM_bd : 2 * (327680 * M) ^ 2 < 2 ^ (E.w - 1))
    (hU_bd : ∀ r ≤ R, |(U r).1| ≤ M ∧ |(U r).2| ≤ M)
    (hE16 : ∀ j < 16, σ.arr aHsE16Re j = zenc E.w (e16Tab j).1 ∧ σ.arr aHsE16Im j = zenc E.w (e16Tab j).2)
    (hU : ∀ r ≤ R, σ.arr aHsURe (r * m + h) = zenc E.w (U r).1 ∧ σ.arr aHsUIm (r * m + h) = zenc E.w (U r).2)
    (rH : σ.reg fH = 2 ^ (E.w - 1)) (rP : σ.reg hsP = P)
    (rR : σ.reg hrR = R) (rM : σ.reg hrM = m) (rHh : σ.reg hrH = h) :
    ∃ τ c, den E hsPhaseRecC σ = (.ok τ, c) ∧ c ≤ 2600 * R + 4500 ∧
      τ.reg hrOut = phaseRecF P R U ∧
      (∀ y, y ∉ wr hsPhaseRecC → τ.reg y = σ.reg y) ∧ τ.arr = σ.arr ∧ τ.pos = σ.pos := by
  have h2_20 : 2 ^ 20 ≤ 2 ^ E.w := Nat.pow_le_pow_right (by norm_num) hw
  have hPowR_lt : 2 ^ (R + 3) < 2 ^ E.w :=
    lt_of_le_of_lt (Nat.le_mul_of_pos_left _ (by omega)) (lt_of_le_of_lt (Nat.le_add_right _ _) hPR_w)
  have hPw : P < 2 ^ E.w :=
    lt_of_le_of_lt (Nat.le_mul_of_pos_right _ (by positivity)) (lt_of_le_of_lt (Nat.le_add_right _ _) hPR_w)
  have hRw : R < 2 ^ E.w := lt_of_lt_of_le (lt_trans (by omega : R < R + 3) Nat.lt_two_pow_self) hPowR_lt.le
  have hMw : m < 2 ^ E.w := lt_of_le_of_lt (Nat.le_mul_of_pos_left _ (by omega)) hRM_w
  have hhw : h < 2 ^ E.w := by omega
  have hKeepS : ∀ v ∈ [fH, hsP, hrR, hrM, hrH, hrU01, hrU02, hrUr1, hrUr2, hrBest, hrBestV, hrIdx, hrK, hrJ, hrQ, hrPow, hrStep, hrLim, hrT],
      v ∉ wr hsSqDist16C := by simp [wr, hsSqDist16C, hsZabsC]
  -- Load U 0 and U 1
  have hA0 : E.A * (h + 1) ≤ 2 ^ (E.w - 1) := le_trans (Nat.mul_le_mul_left _ (by nlinarith)) hAU
  have hA1 : E.A * (m + h + 1) ≤ 2 ^ (E.w - 1) := le_trans (Nat.mul_le_mul_left _ (by nlinarith)) hAU
  have hU0 := hU 0 (by omega); simp only [zero_mul, zero_add] at hU0
  have hU1 := hU 1 hR; simp only [one_mul] at hU1
  have d0 := den_asg_eq (E := E) (σ := σ) (x := hrU01) (e := .ld aHsURe (.r hrH))
    (by simp [sf, ev_r' rHh hhw, hA0]) (by rw [ev_ld (ev_r' rHh hhw)]; exact hU0.1) (zenc_lt _ _)
  set σ0 := σ.set hrU01 (zenc E.w (U 0).1)
  have d1 := den_asg_eq (E := E) (σ := σ0) (x := hrU02) (e := .ld aHsUIm (.r hrH))
    (by simp [sf, ev_r' (show σ0.reg hrH = h by simp [σ0, rHh]) hhw, hA0])
    (by rw [ev_ld (ev_r' (show σ0.reg hrH = h by simp [σ0, rHh]) hhw)]; exact hU0.2) (zenc_lt _ _)
  set σ1 := σ0.set hrU02 (zenc E.w (U 0).2)
  have emh : ev E σ1 (.bin .add (.r hrM) (.r hrH)) = m + h :=
    ev_add (ev_r' (by simp [σ1, σ0, rM]) hMw) (ev_r' (by simp [σ1, σ0, rHh]) hhw) (by nlinarith)
  have d2 := den_asg_eq (E := E) (σ := σ1) (x := hrUr1) (e := .ld aHsURe (.bin .add (.r hrM) (.r hrH)))
    (by simp [sf, emh, hA1]) (by rw [ev_ld emh]; exact hU1.1) (zenc_lt _ _)
  set σ2 := σ1.set hrUr1 (zenc E.w (U 1).1)
  have emh2 : ev E σ2 (.bin .add (.r hrM) (.r hrH)) = m + h :=
    ev_add (ev_r' (by simp [σ2, σ1, σ0, rM]) hMw) (ev_r' (by simp [σ2, σ1, σ0, rHh]) hhw) (by nlinarith)
  have d3 := den_asg_eq (E := E) (σ := σ2) (x := hrUr2) (e := .ld aHsUIm (.bin .add (.r hrM) (.r hrH)))
    (by simp [sf, emh2, hA1]) (by rw [ev_ld emh2]; exact hU1.2) (zenc_lt _ _)
  set σ3 := σ2.set hrUr2 (zenc E.w (U 1).2)
  -- Initial argMin over k = 0 .. 15
  let f0 : ℕ → ℕ := fun k => sqDist16 (e16Tab k) (U 0) (U 1)
  have hf0_lt : ∀ k, f0 k < 2 ^ E.w := fun k => by
    have h1 := sqDist16_le k (U 0) (U 1) hM (hU_bd 0 (by omega)).1 (hU_bd 0 (by omega)).2 (hU_bd 1 hR).1 (hU_bd 1 hR).2
    have hpow : (2 : ℤ) ^ (E.w - 1) < 2 ^ E.w := pow_lt_pow_right₀ (by norm_num) (by omega)
    exact_mod_cast (by linarith : (f0 k : ℤ) < 2 ^ E.w)
  have d4 := den_asg_eq (E := E) (σ := σ3) (x := hrBest) (e := .k 0) (by simp [sf]) (ev_k (by omega)) (by omega)
  set σ4 := σ3.set hrBest 0
  have d5 := den_asg_eq (E := E) (σ := σ4) (x := hrIdx) (e := .k 0) (by simp [sf]) (ev_k (by omega)) (by omega)
  set σ5 := σ4.set hrIdx 0
  obtain ⟨σ6, c6, d6, hc6, hVal6, hFr6, hArr6, hPos6⟩ :=
    hsSqDist16C_den E σ5 0 (U 0) (U 1) M hw hM (by norm_num) hA16
      (by simpa [σ5, σ4, σ3, σ2, σ1, σ0] using hE16)
      (by simp [σ5, σ4, σ3, σ2, σ1, σ0, rH]) (by simp [σ5])
      (by simp [σ5, σ4, σ3, σ2, σ1, σ0]) (by simp [σ5, σ4, σ3, σ2, σ1])
      (by simp [σ5, σ4, σ3, σ2]) (by simp [σ5, σ4, σ3])
      (hU_bd 0 (by omega)).1 (hU_bd 0 (by omega)).2 (hU_bd 1 hR).1 (hU_bd 1 hR).2 hM_bd
  have f6 : ∀ v ∈ [fH, hsP, hrR, hrM, hrH, hrU01, hrU02, hrUr1, hrUr2, hrBest, hrBestV, hrIdx, hrK, hrJ, hrQ, hrPow, hrStep, hrLim, hrT],
      σ6.reg v = σ5.reg v := fun v hv => hFr6 v (hKeepS v hv)
  have d7 := den_asg_eq (E := E) (σ := σ6) (x := hrBestV) (e := .r hrVal) (by simp [sf]) (ev_r' hVal6 (hf0_lt 0)) (hf0_lt 0)
  set σ7 := σ6.set hrBestV (f0 0)
  have d8 := den_asg_eq (E := E) (σ := σ7) (x := hrLim) (e := .k 15) (by simp [sf]) (ev_k (by omega)) (by omega)
  set σ8 := σ7.set hrLim 15
  let bInit : Cm :=
    .seq (.asg hrIdx (.bin .add (.r hrK) (.k 1)))
    (.seq hsSqDist16C
          (.ite (.r hrVal) (.r hrBestV)
            (.seq (.asg hrBestV (.r hrVal)) (.asg hrBest (.r hrIdx))) .skip))
  let IInit : ℕ → St → Prop := fun k τ =>
    τ.reg hrBest = argMinNatInt f0 (k + 1) ∧ τ.reg hrBestV = f0 (argMinNatInt f0 (k + 1)) ∧
    τ.reg fH = 2 ^ (E.w - 1) ∧ τ.reg hsP = P ∧ τ.reg hrR = R ∧ τ.reg hrM = m ∧ τ.reg hrH = h ∧
    τ.reg hrU01 = zenc E.w (U 0).1 ∧ τ.reg hrU02 = zenc E.w (U 0).2 ∧
    τ.reg hrUr1 = zenc E.w (U 1).1 ∧ τ.reg hrUr2 = zenc E.w (U 1).2 ∧
    τ.arr = σ.arr ∧ τ.pos = σ.pos
  have hIInit0 : IInit 0 σ8 := ⟨by simp [σ8, σ7, f6 hrBest (by simp), σ5, σ4, argMinNatInt],
    by simp [σ8, σ7, argMinNatInt],
    by simp [σ8, σ7, f6 fH (by simp), σ5, σ4, σ3, σ2, σ1, σ0, rH],
    by simp [σ8, σ7, f6 hsP (by simp), σ5, σ4, σ3, σ2, σ1, σ0, rP],
    by simp [σ8, σ7, f6 hrR (by simp), σ5, σ4, σ3, σ2, σ1, σ0, rR],
    by simp [σ8, σ7, f6 hrM (by simp), σ5, σ4, σ3, σ2, σ1, σ0, rM],
    by simp [σ8, σ7, f6 hrH (by simp), σ5, σ4, σ3, σ2, σ1, σ0, rHh],
    by simp [σ8, σ7, f6 hrU01 (by simp), σ5, σ4, σ3, σ2, σ1, σ0],
    by simp [σ8, σ7, f6 hrU02 (by simp), σ5, σ4, σ3, σ2, σ1],
    by simp [σ8, σ7, f6 hrUr1 (by simp), σ5, σ4, σ3, σ2],
    by simp [σ8, σ7, f6 hrUr2 (by simp), σ5, σ4, σ3],
    by simp [σ8, σ7, hArr6, σ5, σ4, σ3, σ2, σ1, σ0],
    by simp [σ8, σ7, hPos6, σ5, σ4, σ3, σ2, σ1, σ0]⟩
  obtain ⟨τ9, c9, d9, hc9, hI9⟩ := rep_inv (E := E) (s := bInit) (c := hrK) (n := hrLim) (σ := σ8)
    (by simp [σ8]; omega) 210 IInit hIInit0 (by
      intro k hk τ ⟨hB, hBV, rHτ, rPτ, rRτ, rMτ, rHhτ, rU01τ, rU02τ, rUr1τ, rUr2τ, hArrτ, hPosτ⟩
      simp only [σ8, St.set_reg, if_true] at hk
      set τ0 := τ.set hrK k
      have s1 := den_asg_eq (E := E) (σ := τ0) (x := hrIdx) (e := .bin .add (.r hrK) (.k 1)) (by simp [sf])
        (ev_add (ev_r' (show τ0.reg hrK = k by simp [τ0]) (by omega)) (ev_k (by omega)) (by omega)) (by omega)
      set τ1 := τ0.set hrIdx (k + 1)
      obtain ⟨τ2, c2, s2, hc2, hVal2, hFr2, hArr2, hPos2⟩ :=
        hsSqDist16C_den E τ1 (k + 1) (U 0) (U 1) M hw hM (by omega) hA16
          (by simpa [τ1, τ0, hArrτ] using hE16) (by simp [τ1, τ0, rHτ]) (by simp [τ1])
          (by simp [τ1, τ0, rU01τ]) (by simp [τ1, τ0, rU02τ]) (by simp [τ1, τ0, rUr1τ]) (by simp [τ1, τ0, rUr2τ])
          (hU_bd 0 (by omega)).1 (hU_bd 0 (by omega)).2 (hU_bd 1 hR).1 (hU_bd 1 hR).2 hM_bd
      have f2 : ∀ v ∈ [fH, hsP, hrR, hrM, hrH, hrU01, hrU02, hrUr1, hrUr2, hrBest, hrBestV, hrIdx, hrK, hrJ, hrQ, hrPow, hrStep, hrLim, hrT],
          τ2.reg v = τ1.reg v := fun v hv => hFr2 v (hKeepS v hv)
      have rBV2 : τ2.reg hrBestV = f0 (argMinNatInt f0 (k + 1)) := by rw [f2 hrBestV (by simp)]; simp [τ1, τ0, hBV]
      have rB2 : τ2.reg hrBest = argMinNatInt f0 (k + 1) := by rw [f2 hrBest (by simp)]; simp [τ1, τ0, hB]
      have rIdx2 : τ2.reg hrIdx = k + 1 := by rw [f2 hrIdx (by simp)]; simp [τ1]
      have hst := argMinNatInt_step f0 (k + 1) (by omega)
      by_cases hlt : f0 (k + 1) < f0 (argMinNatInt f0 (k + 1))
      · have s3a := den_asg_eq (E := E) (σ := τ2) (x := hrBestV) (e := .r hrVal) (by simp [sf])
          (ev_r' hVal2 (hf0_lt _)) (hf0_lt _)
        have s3b := den_asg_eq (E := E) (σ := τ2.set hrBestV (f0 (k + 1))) (x := hrBest) (e := .r hrIdx) (by simp [sf])
          (ev_r' (show (τ2.set hrBestV (f0 (k + 1))).reg hrIdx = k + 1 by simp [rIdx2]) (by omega)) (by omega)
        have s3 : den E (.ite (.r hrVal) (.r hrBestV)
            (.seq (.asg hrBestV (.r hrVal)) (.asg hrBest (.r hrIdx))) .skip) τ2 =
            (.ok ((τ2.set hrBestV (f0 (k + 1))).set hrBest (k + 1)),
              ecost (.r hrVal) + ecost (.r hrBestV) + 1 + (ecost (.r hrVal) + 1 + (ecost (.r hrIdx) + 1))) := by
          rw [den_ite_lt (by simp [sf]) (by simp [sf]) (ev_r' hVal2 (hf0_lt _)) (ev_r' rBV2 (hf0_lt _)) hlt,
            den_seq s3a s3b]
        refine ⟨_, _, den_seq s1 (den_seq s2 s3), by simp [ecost_bin, ecost_r, ecost_k, cc_one]; omega,
          by simp [hst, hlt], by simp [hst, hlt],
          by simp [f2 fH (by simp), τ1, τ0, rHτ], by simp [f2 hsP (by simp), τ1, τ0, rPτ],
          by simp [f2 hrR (by simp), τ1, τ0, rRτ], by simp [f2 hrM (by simp), τ1, τ0, rMτ],
          by simp [f2 hrH (by simp), τ1, τ0, rHhτ], by simp [f2 hrU01 (by simp), τ1, τ0, rU01τ],
          by simp [f2 hrU02 (by simp), τ1, τ0, rU02τ], by simp [f2 hrUr1 (by simp), τ1, τ0, rUr1τ],
          by simp [f2 hrUr2 (by simp), τ1, τ0, rUr2τ], by simp [hArr2, τ1, τ0, hArrτ], by simp [hPos2, τ1, τ0, hPosτ]⟩
      · have s3 : den E (.ite (.r hrVal) (.r hrBestV)
            (.seq (.asg hrBestV (.r hrVal)) (.asg hrBest (.r hrIdx))) .skip) τ2 =
            (.ok τ2, ecost (.r hrVal) + ecost (.r hrBestV) + 2 + 0) := by
          rw [den_ite_ge (by simp [sf]) (by simp [sf]) (ev_r' hVal2 (hf0_lt _)) (ev_r' rBV2 (hf0_lt _)) hlt]; simp [den]
        refine ⟨τ2, _, den_seq s1 (den_seq s2 s3), by simp [ecost_bin, ecost_r, ecost_k, cc_one]; omega,
          by rw [hst, if_neg hlt]; exact rB2, by rw [hst, if_neg hlt]; exact rBV2,
          by simp [f2 fH (by simp), τ1, τ0, rHτ], by simp [f2 hsP (by simp), τ1, τ0, rPτ],
          by simp [f2 hrR (by simp), τ1, τ0, rRτ], by simp [f2 hrM (by simp), τ1, τ0, rMτ],
          by simp [f2 hrH (by simp), τ1, τ0, rHhτ], by simp [f2 hrU01 (by simp), τ1, τ0, rU01τ],
          by simp [f2 hrU02 (by simp), τ1, τ0, rU02τ], by simp [f2 hrUr1 (by simp), τ1, τ0, rUr1τ],
          by simp [f2 hrUr2 (by simp), τ1, τ0, rUr2τ], by simp [hArr2, τ1, τ0, hArrτ], by simp [hPos2, τ1, τ0, hPosτ]⟩)
  rw [show σ8.reg hrLim = 15 by simp [σ8]] at hc9 hI9
  set τ10 := τ9.set hrK 15
  have hQ1_lt : phaseRecQF U 1 < 2 ^ E.w := lt_trans (phaseRecQF_lt U 1 le_rfl) (Nat.pow_lt_pow_right (by norm_num) (by omega))
  have d10 := den_asg_eq (E := E) (σ := τ10) (x := hrQ) (e := .r hrBest) (by simp [sf])
    (ev_r' (show τ10.reg hrBest = phaseRecQF U 1 by simpa [τ10, phaseRecQF, phaseRecInitF, f0] using hI9.1) hQ1_lt) hQ1_lt
  set τ11 := τ10.set hrQ (phaseRecQF U 1)
  have d11 := den_asg_eq (E := E) (σ := τ11) (x := hrPow) (e := .k 16) (by simp [sf]) (ev_k (by omega)) (by omega)
  set τ12 := τ11.set hrPow 16
  have d12 := den_asg_eq (E := E) (σ := τ12) (x := hrLim) (e := .bin .sub (.r hrR) (.k 1)) (by simp [sf])
    (ev_sub (ev_r' (by simp [τ12, τ11, τ10, hI9.2.2.2.2.1]) hRw) (ev_k (by omega)) hR hRw) (by omega)
  set τ13 := τ12.set hrLim (R - 1)
  -- Inductive loop over `s = 0 .. R - 2` (`r = s + 1`, updating `q_r → q_{r+1}`)
  let bStep : Cm :=
    .seq (.asg hrPow (.bin .mul (.k 2) (.r hrPow)))
    (.seq (.asg hrT (.bin .add (.bin .mul (.bin .add (.r hrStep) (.k 2)) (.r hrM)) (.r hrH)))
    (.seq (.asg hrUr1 (.ld aHsURe (.r hrT)))
    (.seq (.asg hrUr2 (.ld aHsUIm (.r hrT)))
    (.seq (.asg hrBest (.k 0))
    (.seq (.asg hrIdx (.bin .rem (.bin .add (.bin .mul (.k 2) (.r hrQ)) (.k 12)) (.k 16)))
    (.seq hsSqDist16C
    (.seq (.asg hrBestV (.r hrVal))
    (.seq (.asg hrT (.k 8))
    (.seq (.rep hrJ hrT
            (.seq (.asg hrIdx (.bin .rem
                    (.bin .add (.bin .add (.bin .mul (.k 2) (.r hrQ)) (.bin .add (.r hrJ) (.k 1))) (.k 12))
                    (.k 16)))
            (.seq hsSqDist16C
                  (.ite (.r hrVal) (.r hrBestV)
                    (.seq (.asg hrBestV (.r hrVal)) (.asg hrBest (.bin .add (.r hrJ) (.k 1)))) .skip))))
          (.asg hrQ (.bin .rem
            (.bin .sub (.bin .add (.bin .add (.bin .mul (.k 2) (.r hrQ)) (.r hrBest)) (.r hrPow)) (.k 4))
            (.r hrPow))))))))))))
  let IStep : ℕ → St → Prop := fun s τ =>
    τ.reg hrQ = phaseRecQF U (s + 1) ∧ τ.reg hrPow = 2 ^ (s + 4) ∧
    τ.reg fH = 2 ^ (E.w - 1) ∧ τ.reg hsP = P ∧ τ.reg hrR = R ∧ τ.reg hrM = m ∧ τ.reg hrH = h ∧
    τ.reg hrU01 = zenc E.w (U 0).1 ∧ τ.reg hrU02 = zenc E.w (U 0).2 ∧
    τ.arr = σ.arr ∧ τ.pos = σ.pos
  have hIStep0 : IStep 0 τ13 := ⟨by simp [τ13, τ12, τ11], by simp [τ13, τ12],
    by simp [τ13, τ12, τ11, τ10, hI9.2.2.1], by simp [τ13, τ12, τ11, τ10, hI9.2.2.2.1],
    by simp [τ13, τ12, τ11, τ10, hI9.2.2.2.2.1], by simp [τ13, τ12, τ11, τ10, hI9.2.2.2.2.2.1],
    by simp [τ13, τ12, τ11, τ10, hI9.2.2.2.2.2.2.1], by simp [τ13, τ12, τ11, τ10, hI9.2.2.2.2.2.2.2.1],
    by simp [τ13, τ12, τ11, τ10, hI9.2.2.2.2.2.2.2.2.1], by simp [τ13, τ12, τ11, τ10, hI9.2.2.2.2.2.2.2.2.2.2.2.1],
    by simp [τ13, τ12, τ11, τ10, hI9.2.2.2.2.2.2.2.2.2.2.2.2]⟩
  obtain ⟨τ14, c14, d14, hc14, hI14⟩ := rep_inv (E := E) (s := bStep) (c := hrStep) (n := hrLim) (σ := τ13)
    (by simp [τ13]; omega) 2450 IStep hIStep0 (by
      intro s hs τ ⟨hQτ, hPowτ, rHτ, rPτ, rRτ, rMτ, rHhτ, rU01τ, rU02τ, hArrτ, hPosτ⟩
      simp only [τ13, St.set_reg, ↓reduceIte] at hs
      set q := phaseRecQF U (s + 1)
      have hq_lt : q < 2 ^ (s + 4) := phaseRecQF_lt U (s + 1) (by omega)
      have hPow1_lt : 2 ^ (s + 5) < 2 ^ E.w := lt_of_le_of_lt (Nat.pow_le_pow_right (by norm_num) (by omega)) hPowR_lt
      have hPow0_lt : 2 ^ (s + 4) < 2 ^ E.w := lt_of_lt_of_le (Nat.pow_lt_pow_right (by norm_num) (by omega)) hPow1_lt.le
      have h2pow : 2 * 2 ^ (s + 4) = 2 ^ (s + 5) := by
        calc 2 * 2 ^ (s + 4) = 2 ^ (s + 4 + 1) := (pow_succ' 2 (s + 4)).symm
          _ = 2 ^ (s + 5) := rfl
      have h2q12 : 2 * q + 20 < 2 ^ E.w := by
        have h1 : 2 * q + 20 ≤ 2 ^ (s + 5) + 20 := by omega
        have h32 : 20 ≤ 2 ^ (s + 5) := le_trans (by norm_num : 20 ≤ 2 ^ 5) (Nat.pow_le_pow_right (by norm_num) (by omega))
        have h2 : 2 * 2 ^ (s + 5) ≤ P * 2 ^ (R + 3) := Nat.mul_le_mul hP (Nat.pow_le_pow_right (by norm_num) (by omega))
        have h3 : P * 2 ^ (R + 3) < 2 ^ E.w := lt_of_le_of_lt (Nat.le_add_right _ _) hPR_w
        omega
      set τ0 := τ.set hrStep s
      have p1 := den_asg_eq (E := E) (σ := τ0) (x := hrPow) (e := .bin .mul (.k 2) (.r hrPow)) (by simp [sf])
        (ev_mul (ev_k (by omega)) (ev_r' (by simp [τ0, hPowτ]) hPow0_lt) (by rw [h2pow]; exact hPow1_lt))
        (by rw [h2pow]; exact hPow1_lt)
      set τ1 := τ0.set hrPow (2 ^ (s + 5))
      have p1' : den E (.asg hrPow (.bin .mul (.k 2) (.r hrPow))) τ0 = (.ok τ1, ecost (.bin .mul (.k 2) (.r hrPow)) + 1) := by
        rw [h2pow] at p1; exact p1
      have hs2m_lt : (s + 2) * m + h < 2 ^ E.w := by
        have h1 : (s + 2) * m ≤ (R + 1) * m := Nat.mul_le_mul_right m (by omega)
        have h2 : (R + 1) * m + m = (R + 2) * m := by ring
        omega
      have eIdxU : ev E τ1 (.bin .add (.bin .mul (.bin .add (.r hrStep) (.k 2)) (.r hrM)) (.r hrH)) = (s + 2) * m + h :=
        ev_add (ev_mul (ev_add (ev_r' (by simp [τ1, τ0]) (by omega)) (ev_k (by omega)) (by omega))
          (ev_r' (by simp [τ1, τ0, rMτ]) hMw) (by omega)) (ev_r' (by simp [τ1, τ0, rHhτ]) hhw) hs2m_lt
      have p2 := den_asg_eq (E := E) (σ := τ1) (x := hrT) (by simp [sf]) eIdxU hs2m_lt
      set τ2 := τ1.set hrT ((s + 2) * m + h)
      have hAs2 : E.A * ((s + 2) * m + h + 1) ≤ 2 ^ (E.w - 1) := by
        have h1 : (s + 2) * m ≤ R * m := Nat.mul_le_mul_right m (by omega)
        have h2 : R * m + m = (R + 1) * m := by ring
        have : (s + 2) * m + h + 1 ≤ (R + 1) * m := by omega
        exact le_trans (Nat.mul_le_mul_left _ this) hAU
      have p3 := den_asg_eq (E := E) (σ := τ2) (x := hrUr1) (e := .ld aHsURe (.r hrT))
        (by simp [sf, ev_r' (show τ2.reg hrT = (s + 2) * m + h by simp [τ2]) hs2m_lt, hAs2])
        (by rw [ev_ld (ev_r' (show τ2.reg hrT = (s + 2) * m + h by simp [τ2]) hs2m_lt),
          show τ2.arr = σ.arr from hArrτ]; exact (hU (s + 2) (by omega)).1) (zenc_lt _ _)
      set τ3 := τ2.set hrUr1 (zenc E.w (U (s + 2)).1)
      have p4 := den_asg_eq (E := E) (σ := τ3) (x := hrUr2) (e := .ld aHsUIm (.r hrT))
        (by simp [sf, ev_r' (show τ3.reg hrT = (s + 2) * m + h by simp [τ3, τ2]) hs2m_lt, hAs2])
        (by rw [ev_ld (ev_r' (show τ3.reg hrT = (s + 2) * m + h by simp [τ3, τ2]) hs2m_lt),
          show τ3.arr = σ.arr from hArrτ]; exact (hU (s + 2) (by omega)).2) (zenc_lt _ _)
      set τ4 := τ3.set hrUr2 (zenc E.w (U (s + 2)).2)
      -- Inner argMin over j = 0 .. 8
      let fj : ℕ → ℕ := fun j => sqDist16 (e16Tab ((2 * q + j + 12) % 16)) (U 0) (U (s + 2))
      have hfj_lt : ∀ j, fj j < 2 ^ E.w := fun j => by
        have h1 := sqDist16_le ((2 * q + j + 12) % 16) (U 0) (U (s + 2)) hM
          (hU_bd 0 (by omega)).1 (hU_bd 0 (by omega)).2 (hU_bd (s + 2) (by omega)).1 (hU_bd (s + 2) (by omega)).2
        have hpow : (2 : ℤ) ^ (E.w - 1) < 2 ^ E.w := pow_lt_pow_right₀ (by norm_num) (by omega)
        exact_mod_cast (by linarith : (fj j : ℤ) < 2 ^ E.w)
      have p5 := den_asg_eq (E := E) (σ := τ4) (x := hrBest) (e := .k 0) (by simp [sf]) (ev_k (by omega)) (by omega)
      set τ5 := τ4.set hrBest 0
      have eIdx0 : ev E τ5 (.bin .rem (.bin .add (.bin .mul (.k 2) (.r hrQ)) (.k 12)) (.k 16)) = (2 * q + 12) % 16 :=
        ev_rem (ev_add (ev_mul (ev_k (by omega)) (ev_r' (by simp [τ5, τ4, τ3, τ2, τ1, τ0, hQτ]) (by omega)) (by omega))
          (ev_k (by omega)) (by omega)) (ev_k (by omega))
      have p6 := den_asg_eq (E := E) (σ := τ5) (x := hrIdx) (by simp [sf]) eIdx0 (lt_trans (Nat.mod_lt _ (by norm_num)) (by omega))
      set τ6 := τ5.set hrIdx ((2 * q + 12) % 16)
      obtain ⟨τ7, c7, p7, hc7, hVal7, hFr7, hArr7, hPos7⟩ :=
        hsSqDist16C_den E τ6 ((2 * q + 12) % 16) (U 0) (U (s + 2)) M hw hM (Nat.mod_lt _ (by norm_num)) hA16
          (by simpa [τ6, τ5, τ4, τ3, τ2, τ1, τ0, hArrτ] using hE16)
          (by simp [τ6, τ5, τ4, τ3, τ2, τ1, τ0, rHτ]) (by simp [τ6])
          (by simp [τ6, τ5, τ4, τ3, τ2, τ1, τ0, rU01τ]) (by simp [τ6, τ5, τ4, τ3, τ2, τ1, τ0, rU02τ])
          (by simp [τ6, τ5, τ4, τ3]) (by simp [τ6, τ5, τ4])
          (hU_bd 0 (by omega)).1 (hU_bd 0 (by omega)).2 (hU_bd (s + 2) (by omega)).1 (hU_bd (s + 2) (by omega)).2 hM_bd
      have f7 : ∀ v ∈ [fH, hsP, hrR, hrM, hrH, hrU01, hrU02, hrUr1, hrUr2, hrBest, hrBestV, hrIdx, hrK, hrJ, hrQ, hrPow, hrStep, hrLim, hrT],
          τ7.reg v = τ6.reg v := fun v hv => hFr7 v (hKeepS v hv)
      have hVal7' : τ7.reg hrVal = fj 0 := by simpa [fj] using hVal7
      have p8 := den_asg_eq (E := E) (σ := τ7) (x := hrBestV) (e := .r hrVal) (by simp [sf])
        (ev_r' hVal7' (hfj_lt 0)) (hfj_lt 0)
      set τ8 := τ7.set hrBestV (fj 0)
      have p9 := den_asg_eq (E := E) (σ := τ8) (x := hrT) (e := .k 8) (by simp [sf]) (ev_k (by omega)) (by omega)
      set τ9s := τ8.set hrT 8
      let bJ : Cm :=
        .seq (.asg hrIdx (.bin .rem
                (.bin .add (.bin .add (.bin .mul (.k 2) (.r hrQ)) (.bin .add (.r hrJ) (.k 1))) (.k 12))
                (.k 16)))
        (.seq hsSqDist16C
              (.ite (.r hrVal) (.r hrBestV)
                (.seq (.asg hrBestV (.r hrVal)) (.asg hrBest (.bin .add (.r hrJ) (.k 1)))) .skip))
      let IJ : ℕ → St → Prop := fun j υ =>
        υ.reg hrBest = argMinNatInt fj (j + 1) ∧ υ.reg hrBestV = fj (argMinNatInt fj (j + 1)) ∧
        υ.reg hrQ = q ∧ υ.reg hrPow = 2 ^ (s + 5) ∧
        υ.reg fH = 2 ^ (E.w - 1) ∧ υ.reg hsP = P ∧ υ.reg hrR = R ∧ υ.reg hrM = m ∧ υ.reg hrH = h ∧
        υ.reg hrU01 = zenc E.w (U 0).1 ∧ υ.reg hrU02 = zenc E.w (U 0).2 ∧
        υ.reg hrUr1 = zenc E.w (U (s + 2)).1 ∧ υ.reg hrUr2 = zenc E.w (U (s + 2)).2 ∧
        υ.arr = σ.arr ∧ υ.pos = σ.pos
      have hIJ0 : IJ 0 τ9s := ⟨by simp [τ9s, τ8, f7 hrBest (by simp), τ6, τ5, argMinNatInt],
        by simp [τ9s, τ8, argMinNatInt],
        by simp [τ9s, τ8, f7 hrQ (by simp), τ6, τ5, τ4, τ3, τ2, τ1, τ0, hQτ],
        by simp [τ9s, τ8, f7 hrPow (by simp), τ6, τ5, τ4, τ3, τ2, τ1],
        by simp [τ9s, τ8, f7 fH (by simp), τ6, τ5, τ4, τ3, τ2, τ1, τ0, rHτ],
        by simp [τ9s, τ8, f7 hsP (by simp), τ6, τ5, τ4, τ3, τ2, τ1, τ0, rPτ],
        by simp [τ9s, τ8, f7 hrR (by simp), τ6, τ5, τ4, τ3, τ2, τ1, τ0, rRτ],
        by simp [τ9s, τ8, f7 hrM (by simp), τ6, τ5, τ4, τ3, τ2, τ1, τ0, rMτ],
        by simp [τ9s, τ8, f7 hrH (by simp), τ6, τ5, τ4, τ3, τ2, τ1, τ0, rHhτ],
        by simp [τ9s, τ8, f7 hrU01 (by simp), τ6, τ5, τ4, τ3, τ2, τ1, τ0, rU01τ],
        by simp [τ9s, τ8, f7 hrU02 (by simp), τ6, τ5, τ4, τ3, τ2, τ1, τ0, rU02τ],
        by simp [τ9s, τ8, f7 hrUr1 (by simp), τ6, τ5, τ4, τ3],
        by simp [τ9s, τ8, f7 hrUr2 (by simp), τ6, τ5, τ4],
        by simp [τ9s, τ8, hArr7, τ6, τ5, τ4, τ3, τ2, τ1, τ0, hArrτ],
        by simp [τ9s, τ8, hPos7, τ6, τ5, τ4, τ3, τ2, τ1, τ0, hPosτ]⟩
      obtain ⟨τ10s, c10s, p10, hc10, hIJ10⟩ := rep_inv (E := E) (s := bJ) (c := hrJ) (n := hrT) (σ := τ9s)
        (by simp [τ9s]; omega) 240 IJ hIJ0 (by
          intro j hj υ ⟨hBυ, hBVυ, hQυ, hPυ, rHυ, rPυ, rRυ, rMυ, rHhυ, rU01υ, rU02υ, rUr1υ, rUr2υ, hArrυ, hPosυ⟩
          simp only [τ9s, St.set_reg, ↓reduceIte] at hj
          set υ0 := υ.set hrJ j
          have eIdxJ : ev E υ0 (.bin .rem
              (.bin .add (.bin .add (.bin .mul (.k 2) (.r hrQ)) (.bin .add (.r hrJ) (.k 1))) (.k 12))
              (.k 16)) = (2 * q + (j + 1) + 12) % 16 :=
            ev_rem (ev_add (ev_add (ev_mul (ev_k (by omega)) (ev_r' (by simp [υ0, hQυ]) (by omega)) (by omega))
              (ev_add (ev_r' (by simp [υ0]) (by omega)) (ev_k (by omega)) (by omega)) (by omega))
              (ev_k (by omega)) (by omega)) (ev_k (by omega))
          have q1 := den_asg_eq (E := E) (σ := υ0) (x := hrIdx) (by simp [sf]) eIdxJ
            (lt_trans (Nat.mod_lt _ (by norm_num)) (by omega))
          set υ1 := υ0.set hrIdx ((2 * q + (j + 1) + 12) % 16)
          obtain ⟨υ2, c2, q2, hc2, hVal2, hFr2, hArr2, hPos2⟩ :=
            hsSqDist16C_den E υ1 ((2 * q + (j + 1) + 12) % 16) (U 0) (U (s + 2)) M hw hM
              (Nat.mod_lt _ (by norm_num)) hA16 (by simpa [υ1, υ0, hArrυ] using hE16)
              (by simp [υ1, υ0, rHυ]) (by simp [υ1]) (by simp [υ1, υ0, rU01υ]) (by simp [υ1, υ0, rU02υ])
              (by simp [υ1, υ0, rUr1υ]) (by simp [υ1, υ0, rUr2υ])
              (hU_bd 0 (by omega)).1 (hU_bd 0 (by omega)).2 (hU_bd (s + 2) (by omega)).1 (hU_bd (s + 2) (by omega)).2 hM_bd
          have f2 : ∀ v ∈ [fH, hsP, hrR, hrM, hrH, hrU01, hrU02, hrUr1, hrUr2, hrBest, hrBestV, hrIdx, hrK, hrJ, hrQ, hrPow, hrStep, hrLim, hrT],
              υ2.reg v = υ1.reg v := fun v hv => hFr2 v (hKeepS v hv)
          have rBV2 : υ2.reg hrBestV = fj (argMinNatInt fj (j + 1)) := by rw [f2 hrBestV (by simp)]; simp [υ1, υ0, hBVυ]
          have rB2 : υ2.reg hrBest = argMinNatInt fj (j + 1) := by rw [f2 hrBest (by simp)]; simp [υ1, υ0, hBυ]
          have rJ2 : υ2.reg hrJ = j := by rw [f2 hrJ (by simp)]; simp [υ1, υ0]
          have hst := argMinNatInt_step fj (j + 1) (by omega)
          by_cases hlt : fj (j + 1) < fj (argMinNatInt fj (j + 1))
          · have q3a := den_asg_eq (E := E) (σ := υ2) (x := hrBestV) (e := .r hrVal) (by simp [sf])
              (ev_r' hVal2 (hfj_lt _)) (hfj_lt _)
            have q3b := den_asg_eq (E := E) (σ := υ2.set hrBestV (fj (j + 1))) (x := hrBest) (e := .bin .add (.r hrJ) (.k 1))
              (by simp [sf]) (ev_add (ev_r' (show (υ2.set hrBestV (fj (j + 1))).reg hrJ = j by simp [rJ2]) (by omega)) (ev_k (by omega)) (by omega)) (by omega)
            have q3 : den E (.ite (.r hrVal) (.r hrBestV)
                (.seq (.asg hrBestV (.r hrVal)) (.asg hrBest (.bin .add (.r hrJ) (.k 1)))) .skip) υ2 =
                (.ok ((υ2.set hrBestV (fj (j + 1))).set hrBest (j + 1)),
                  ecost (.r hrVal) + ecost (.r hrBestV) + 1 +
                    (ecost (.r hrVal) + 1 + (ecost (.bin .add (.r hrJ) (.k 1)) + 1))) := by
              rw [den_ite_lt (by simp [sf]) (by simp [sf]) (ev_r' hVal2 (hfj_lt _)) (ev_r' rBV2 (hfj_lt _)) hlt,
                den_seq q3a q3b]
            refine ⟨_, _, den_seq q1 (den_seq q2 q3), ?_, by simp [hst, hlt], by simp [hst, hlt],
              by simp [f2 hrQ (by simp), υ1, υ0, hQυ], by simp [f2 hrPow (by simp), υ1, υ0, hPυ],
              by simp [f2 fH (by simp), υ1, υ0, rHυ], by simp [f2 hsP (by simp), υ1, υ0, rPυ],
              by simp [f2 hrR (by simp), υ1, υ0, rRυ], by simp [f2 hrM (by simp), υ1, υ0, rMυ],
              by simp [f2 hrH (by simp), υ1, υ0, rHhυ], by simp [f2 hrU01 (by simp), υ1, υ0, rU01υ],
              by simp [f2 hrU02 (by simp), υ1, υ0, rU02υ], by simp [f2 hrUr1 (by simp), υ1, υ0, rUr1υ],
              by simp [f2 hrUr2 (by simp), υ1, υ0, rUr2υ], by simp [hArr2, υ1, υ0, hArrυ], by simp [hPos2, υ1, υ0, hPosυ]⟩
            · have hcc12 : cc 12 ≤ 15 := le_trans (hsCc_lt_pow 4 12 (by norm_num)) (by norm_num)
              have hcc16 : cc 16 ≤ 15 := le_trans (hsCc_lt_pow 5 16 (by norm_num)) (by norm_num)
              simp only [ecost_bin, ecost_r, ecost_k, cc_one, cc_two]; omega
          · have q3 : den E (.ite (.r hrVal) (.r hrBestV)
                (.seq (.asg hrBestV (.r hrVal)) (.asg hrBest (.bin .add (.r hrJ) (.k 1)))) .skip) υ2 =
                (.ok υ2, ecost (.r hrVal) + ecost (.r hrBestV) + 2 + 0) := by
              rw [den_ite_ge (by simp [sf]) (by simp [sf]) (ev_r' hVal2 (hfj_lt _)) (ev_r' rBV2 (hfj_lt _)) hlt]; simp [den]
            refine ⟨υ2, _, den_seq q1 (den_seq q2 q3), ?_, by rw [hst, if_neg hlt]; exact rB2,
              by rw [hst, if_neg hlt]; exact rBV2,
              by simp [f2 hrQ (by simp), υ1, υ0, hQυ], by simp [f2 hrPow (by simp), υ1, υ0, hPυ],
              by simp [f2 fH (by simp), υ1, υ0, rHυ], by simp [f2 hsP (by simp), υ1, υ0, rPυ],
              by simp [f2 hrR (by simp), υ1, υ0, rRυ], by simp [f2 hrM (by simp), υ1, υ0, rMυ],
              by simp [f2 hrH (by simp), υ1, υ0, rHhυ], by simp [f2 hrU01 (by simp), υ1, υ0, rU01υ],
              by simp [f2 hrU02 (by simp), υ1, υ0, rU02υ], by simp [f2 hrUr1 (by simp), υ1, υ0, rUr1υ],
              by simp [f2 hrUr2 (by simp), υ1, υ0, rUr2υ], by simp [hArr2, υ1, υ0, hArrυ], by simp [hPos2, υ1, υ0, hPosυ]⟩
            · have hcc12 : cc 12 ≤ 15 := le_trans (hsCc_lt_pow 4 12 (by norm_num)) (by norm_num)
              have hcc16 : cc 16 ≤ 15 := le_trans (hsCc_lt_pow 5 16 (by norm_num)) (by norm_num)
              simp only [ecost_bin, ecost_r, ecost_k, cc_one, cc_two]; omega)
      -- Update `hrQ := (2 * hrQ + hrBest + hrPow - 4) % hrPow`
      simp only [τ9s, St.set_reg, ↓reduceIte] at p10 hc10 hIJ10
      set τ11s := τ10s.set hrJ 8
      set tBest := argMinNatInt fj 9
      have htBest_lt : tBest < 9 := by
        have hbd : ∀ (f : ℕ → ℕ) (m : ℕ), 1 ≤ m → argMinNatInt f m < m := by
          intro f m hm; induction m with
          | zero => omega
          | succ t iht =>
            cases t with
            | zero => simp [argMinNatInt]
            | succ s =>
              rw [argMinNatInt_step f (s + 1) (by omega)]
              split_ifs
              · omega
              · exact lt_trans (iht (by omega)) (by omega)
        exact hbd fj 9 (by norm_num)
      have hnum_lt : 2 * q + tBest + 2 ^ (s + 5) < 2 ^ E.w := by
        have h1 : 2 * 2 ^ (s + 5) ≤ P * 2 ^ (R + 3) := Nat.mul_le_mul hP (Nat.pow_le_pow_right (by norm_num) (by omega))
        have h2 : 2 * 2 ^ (s + 4) = 2 ^ (s + 5) := by
          calc 2 * 2 ^ (s + 4) = 2 ^ (s + 4 + 1) := (pow_succ' 2 (s + 4)).symm
            _ = 2 ^ (s + 5) := rfl
        have h3 : 2 ^ 3 ≤ 2 ^ (R + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
        omega
      have hge4 : 4 ≤ 2 * q + tBest + 2 ^ (s + 5) := by
        have : 2 ^ 5 ≤ 2 ^ (s + 5) := Nat.pow_le_pow_right (by norm_num) (by omega)
        omega
      have eQnext : ev E τ11s (.bin .rem
          (.bin .sub (.bin .add (.bin .add (.bin .mul (.k 2) (.r hrQ)) (.r hrBest)) (.r hrPow)) (.k 4))
          (.r hrPow)) = phaseRecQF U (s + 2) := by
        have h1 := ev_rem (ev_sub (ev_add (ev_add
          (ev_mul (ev_k (by omega)) (ev_r' (show τ11s.reg hrQ = q by simp [τ11s, hIJ10.2.2.1]) (by omega)) (by omega))
          (ev_r' (show τ11s.reg hrBest = tBest by simp [τ11s, hIJ10.1, tBest]) (by omega)) (by omega))
          (ev_r' (show τ11s.reg hrPow = 2 ^ (s + 5) by simp [τ11s, hIJ10.2.2.2.1]) hPow1_lt) hnum_lt)
          (ev_k (by omega)) hge4 hnum_lt)
          (ev_r' (show τ11s.reg hrPow = 2 ^ (s + 5) by simp [τ11s, hIJ10.2.2.2.1]) hPow1_lt)
        simpa [phaseRecQF, phaseRecStepF, q, tBest, fj, show s + 1 + 4 = s + 5 by omega] using h1
      have hQnext_lt : phaseRecQF U (s + 2) < 2 ^ E.w := lt_trans (phaseRecQF_lt U (s + 2) (by omega)) hPow1_lt
      have p11 := den_asg_eq (E := E) (σ := τ11s) (x := hrQ) (by simp [sf]) eQnext hQnext_lt
      refine ⟨_, _, den_seq p1' (den_seq p2 (den_seq p3 (den_seq p4 (den_seq p5 (den_seq p6
        (den_seq p7 (den_seq p8 (den_seq p9 (den_seq (by simpa [τ9s] using p10) p11))))))))), ?_,
        by simp, by simp [τ11s, hIJ10.2.2.2.1, show s + 1 + 4 = s + 5 by omega],
        by simp [τ11s, hIJ10.2.2.2.2.1], by simp [τ11s, hIJ10.2.2.2.2.2.1],
        by simp [τ11s, hIJ10.2.2.2.2.2.2.1], by simp [τ11s, hIJ10.2.2.2.2.2.2.2.1],
        by simp [τ11s, hIJ10.2.2.2.2.2.2.2.2.1], by simp [τ11s, hIJ10.2.2.2.2.2.2.2.2.2.1],
        by simp [τ11s, hIJ10.2.2.2.2.2.2.2.2.2.2.1], by simp [τ11s, hIJ10.2.2.2.2.2.2.2.2.2.2.2.2.2.1],
        by simp [τ11s, hIJ10.2.2.2.2.2.2.2.2.2.2.2.2.2.2]⟩
      · have hcc4 : cc 4 ≤ 10 := le_trans (hsCc_lt_pow 3 4 (by norm_num)) (by norm_num)
        have hcc8 : cc 8 ≤ 12 := le_trans (hsCc_lt_pow 4 8 (by norm_num)) (by norm_num)
        have hcc12 : cc 12 ≤ 15 := le_trans (hsCc_lt_pow 4 12 (by norm_num)) (by norm_num)
        have hcc16 : cc 16 ≤ 15 := le_trans (hsCc_lt_pow 5 16 (by norm_num)) (by norm_num)
        simp only [ecost_bin, ecost_ld, ecost_r, ecost_k, cc_zero, cc_one, cc_two]; omega)
  -- Final division & mod: `hrOut := ((P * hrQ + hrPow / 2) / hrPow) % P`
  simp only [τ13, St.set_reg, ↓reduceIte] at d14 hc14 hI14
  set τ15 := τ14.set hrStep (R - 1)
  have hQR : τ15.reg hrQ = phaseRecQF U R := by
    have : R - 1 + 1 = R := by omega
    rw [show τ15.reg hrQ = τ14.reg hrQ by simp [τ15], hI14.1, this]
  have hPowR : τ15.reg hrPow = 2 ^ (R + 3) := by
    have : R - 1 + 4 = R + 3 := by omega
    rw [show τ15.reg hrPow = τ14.reg hrPow by simp [τ15], hI14.2.1, this]
  have hPR : τ15.reg hsP = P := by simp [τ15, hI14.2.2.2.1]
  have hQ_lt : phaseRecQF U R < 2 ^ (R + 3) := phaseRecQF_lt U R hR
  have hdiv2 : 2 ^ (R + 3) / 2 = 2 ^ (R + 2) := by
    rw [show R + 3 = (R + 2) + 1 by omega, pow_succ, Nat.mul_div_cancel _ (by norm_num)]
  have hnum_lt : P * phaseRecQF U R + 2 ^ (R + 2) < 2 ^ E.w := by
    have : P * phaseRecQF U R ≤ P * 2 ^ (R + 3) := Nat.mul_le_mul_left P hQ_lt.le
    omega
  have eOut : ev E τ15 (.bin .rem
      (.bin .div (.bin .add (.bin .mul (.r hsP) (.r hrQ)) (.bin .div (.r hrPow) (.k 2))) (.r hrPow))
      (.r hsP)) = phaseRecF P R U := by
    unfold phaseRecF
    refine ev_rem (ev_div (ev_add (ev_mul (ev_r' hPR hPw) (ev_r' hQR (lt_trans hQ_lt hPowR_lt)) (by omega))
      (by rw [ev_div (ev_r' hPowR hPowR_lt) (ev_k (by omega)), hdiv2]) hnum_lt) (ev_r' hPowR hPowR_lt)) (ev_r' hPR hPw)
  have d15 := den_asg_eq (E := E) (σ := τ15) (x := hrOut) (by simp [sf]) eOut
    (lt_trans (Nat.mod_lt _ (by omega)) hPw)
  set τ16 := τ15.set hrOut (phaseRecF P R U)
  have hd : den E hsPhaseRecC σ = (.ok τ16, _) :=
    den_seq d0 (den_seq d1 (den_seq d2 (den_seq d3 (den_seq d4 (den_seq d5 (den_seq d6
      (den_seq d7 (den_seq d8 (den_seq (by simpa [σ8] using d9) (den_seq d10 (den_seq d11
        (den_seq d12 (den_seq (by simpa [τ13] using d14) d15)))))))))))))
  refine ⟨τ16, _, hd, ?_, by simp [τ16],
    fun y hy => den_frame hsPhaseRecC σ _ (by rw [hd]) y hy,
    by simpa [τ16, τ15] using hI14.2.2.2.2.2.2.2.2.2.1,
    by simpa [τ16, τ15] using hI14.2.2.2.2.2.2.2.2.2.2⟩
  · have hcc15 : cc 15 ≤ 15 := le_trans (hsCc_lt_pow 4 15 (by norm_num)) (by norm_num)
    have hcc16 : cc 16 ≤ 15 := le_trans (hsCc_lt_pow 5 16 (by norm_num)) (by norm_num)
    simp only [ecost_bin, ecost_ld, ecost_r, ecost_k, cc_zero, cc_one, cc_two]
    have h14 : c14 ≤ R * 2453 + 3 :=
      le_trans hc14 (Nat.add_le_add_right (Nat.mul_le_mul_right 2453 (Nat.sub_le R 1)) 3)
    linarith only [hc9, h14, hc6, hcc15, hcc16]

end

end SS.Fast.Impl.HL

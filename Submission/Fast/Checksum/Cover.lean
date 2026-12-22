import Submission.Fast.Checksum.Prod
import Submission.Fast.Score.Real

/-!
# One block table on the circle (sub-0.49 retune: 2048 sub-arcs for `x`, 512 arcs for `hiS`/`loS`)
-/

open Finset Real SS.Fast.Filter SS.Fast.Score

namespace SS.Fast.Checksum

variable {P : ℕ} [NeZero P] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The label law of a block table. -/
noncomputable def lab (α : ℝ) (_ : ι) : Option (ZMod P) → ℝ
  | none => 1 - α
  | some _ => α / P

/-- The tilted label law used in the coverage argument (indexed by `arc 2048 (x i)`). -/
noncomputable def tilt (α : ℝ) (x z : ι → ZMod P) (i : ι) : Option (ZMod P) → ℝ
  | none => 1 - α
  | some θ => α * pj (arc 2048 (x i)) (z i - θ) / P

/-- High score of a label (remains on 512-arc tables `kF`). -/
noncomputable def hiS (y : ι → ZMod P) (i : ι) : Option (ZMod P) → ℝ
  | none => 0
  | some θ => sF (arc 512 (y i - θ))

/-- Low score of a label (remains on 512-arc tables `kG`). -/
noncomputable def loS (z : ι → ZMod P) (i : ι) : Option (ZMod P) → ℝ
  | none => 0
  | some θ => sG (arc 512 (z i - θ))

/-- Log-likelihood ratio of the tilted law. -/
noncomputable def llr (x z : ι → ZMod P) (i : ι) : Option (ZMod P) → ℝ
  | none => 0
  | some θ => logb 2 (pj (arc 2048 (x i)) (z i - θ))

theorem sum_option (f : Option (ZMod P) → ℝ) : ∑ o, f o = f none + ∑ θ : ZMod P, f (some θ) :=
  Fintype.sum_option f

theorem sum_sub_left (z : ZMod P) (f : ZMod P → ℝ) : ∑ θ : ZMod P, f (z - θ) = ∑ w : ZMod P, f w :=
  Fintype.sum_equiv (Equiv.subLeft z) _ _ fun _ => rfl

theorem cavg_eq (f : ZMod P → ℝ) : cavg f = (∑ w, f w) / P := rfl

theorem lab_law {α : ℝ} (h0 : 0 ≤ α) (h1 : α ≤ 1) : IsLaw (lab (P := P) (ι := ι) α) := by
  have hP : (0 : ℝ) < P := cast_P_pos
  refine ⟨fun i o => ?_, fun i => ?_⟩
  · cases o <;> simp only [lab] <;> [linarith; positivity]
  · rw [sum_option]; simp only [lab, sum_const, card_univ, ZMod.card, nsmul_eq_mul]
    field_simp; ring

theorem tilt_law {α : ℝ} (h0 : 0 ≤ α) (h1 : α ≤ 1) (x z : ι → ZMod P) : IsLaw (tilt α x z) := by
  have hP : (0 : ℝ) < P := cast_P_pos
  refine ⟨fun i o => ?_, fun i => ?_⟩
  · cases o with
    | none => simp only [tilt]; linarith
    | some θ => simp only [tilt]; exact div_nonneg (mul_nonneg h0 (pj_pos _ _).le) hP.le
  · rw [sum_option]; simp only [tilt]
    rw [← sum_div, ← mul_sum, sum_sub_left (z i) (fun w => pj (arc 2048 (x i)) w)]
    have := cavg_pj (P := P) (arc 2048 (x i))
    rw [cavg_eq] at this
    rw [mul_div_assoc, this, mul_one]; ring

theorem tilt_le (α : ℝ) (h0 : 0 ≤ α) (h1 : α ≤ 1) (x z : ι → ZMod P) (i : ι) (o : Option (ZMod P)) :
    tilt α x z i o ≤ lab α i o * (2 : ℝ) ^ llr x z i o := by
  cases o with
  | none => simp [tilt, lab, llr]
  | some θ =>
    simp only [tilt, lab, llr]
    rw [rpow_logb (by norm_num) (by norm_num) (pj_pos _ _)]
    apply le_of_eq; ring

theorem mean_hi {α : ℝ} (x z : ι → ZMod P) (i : ι) :
    mean (tilt α x z) (hiS (fun i => x i + z i)) i =
      α * cavg (fun w : ZMod P => pj (arc 2048 (x i)) w * sF (arc 512 (x i + w))) := by
  unfold mean; rw [sum_option]; simp only [tilt, hiS, mul_zero, zero_add]
  rw [cavg_eq, mul_div_assoc', mul_sum, sum_div]
  have := sum_sub_left (z i) (fun w => α * (pj (arc 2048 (x i)) w * sF (arc 512 (x i + w))) / P)
  rw [← this]
  refine sum_congr rfl fun θ _ => ?_
  rw [show x i + z i - θ = x i + (z i - θ) by ring]; ring

theorem mean_lo {α : ℝ} (x z : ι → ZMod P) (i : ι) :
    mean (tilt α x z) (loS z) i = α * cavg (fun w : ZMod P => pj (arc 2048 (x i)) w * sG (arc 512 w)) := by
  unfold mean; rw [sum_option]; simp only [tilt, loS, mul_zero, zero_add]
  rw [cavg_eq, mul_div_assoc', mul_sum, sum_div]
  have := sum_sub_left (z i) (fun w => α * (pj (arc 2048 (x i)) w * sG (arc 512 w)) / P)
  rw [← this]
  refine sum_congr rfl fun θ _ => ?_
  ring

theorem mean_llr {α : ℝ} (x z : ι → ZMod P) (i : ι) :
    mean (tilt α x z) (llr x z) i =
      α * cavg (fun w : ZMod P => pj (arc 2048 (x i)) w * logb 2 (pj (arc 2048 (x i)) w)) := by
  unfold mean; rw [sum_option]; simp only [tilt, llr, mul_zero, zero_add]
  rw [cavg_eq, mul_div_assoc', mul_sum, sum_div]
  have := sum_sub_left (z i)
    (fun w => α * (pj (arc 2048 (x i)) w * logb 2 (pj (arc 2048 (x i)) w)) / P)
  rw [← this]
  refine sum_congr rfl fun θ _ => ?_
  ring

theorem arc_lt' (y : ZMod P) : arc 2048 y < 2048 := arc_lt 2048 (by norm_num) y

/-- **Block coverage.** -/
theorem block_cover (hP : 2 ^ 40 ≤ P) {α : ℝ} (h0 : 0 ≤ α) (h1 : α ≤ 1) (x z : ι → ZMod P) {t : ℝ}
    (ht : 0 < t) (hd : 3 * (Fintype.card ι * (2 * 32) ^ 2 / t ^ 2) ≤ 1 / 2) :
    1 / 2 * (2 : ℝ) ^ (-(α * ∑ i, Dt (arc 2048 (x i)) + t)) ≤
      PE (lab α) (fun ω => if α * ∑ i, At (arc 2048 (x i)) - t ≤ ∑ i, hiS (fun i => x i + z i) i (ω i) ∧
        α * ∑ i, Et (arc 2048 (x i)) - t ≤ ∑ i, loS z i (ω i) then 1 else 0) := by
  have hX : ∀ i o, |hiS (fun i => x i + z i) i o| ≤ 32 := by
    intro i o; cases o with
    | none => simp [hiS]
    | some θ => simp only [hiS]; linarith [sF_bd (arc 512 (x i + z i - θ))]
  have hY : ∀ i o, |loS z i o| ≤ 32 := by
    intro i o; cases o with
    | none => simp [loS]
    | some θ => simp only [loS]; linarith [sG_bd (arc 512 (z i - θ))]
  have hL : ∀ i o, |llr x z i o| ≤ 32 := by
    intro i o; cases o <;> simp only [llr, abs_zero] <;> [norm_num; exact logb_pj_bd _ _]
  have hc := cover_ineq (lab_law (P := P) (ι := ι) h0 h1) (tilt_law h0 h1 x z) _ _ _ ht hX hY hL
    (tilt_le α h0 h1 x z)
  have mA : α * ∑ i, At (arc 2048 (x i)) ≤ ∑ i, mean (tilt α x z) (hiS (fun i => x i + z i)) i := by
    rw [mul_sum]; refine sum_le_sum fun i _ => ?_
    rw [mean_hi]
    exact mul_le_mul_of_nonneg_left (A_bound hP _ (arc_lt' _) (x i) rfl) h0
  have mE : α * ∑ i, Et (arc 2048 (x i)) ≤ ∑ i, mean (tilt α x z) (loS z) i := by
    rw [mul_sum]; refine sum_le_sum fun i _ => ?_
    rw [mean_lo]
    exact mul_le_mul_of_nonneg_left (E_bound hP _ (arc_lt' _)) h0
  have mD : ∑ i, mean (tilt α x z) (llr x z) i ≤ α * ∑ i, Dt (arc 2048 (x i)) := by
    rw [mul_sum]; refine sum_le_sum fun i _ => ?_
    rw [mean_llr]
    exact mul_le_mul_of_nonneg_left (D_bound hP _ (arc_lt' _)) h0
  refine le_trans ?_ (hc.trans (PE_mono (lab_law h0 h1) fun ω => ?_))
  · refine mul_le_mul (by linarith) (rpow_le_rpow_of_exponent_le (by norm_num) (by linarith))
      (by positivity) (by linarith)
  · split_ifs with h h' h' <;> try norm_num
    exact h' ⟨by linarith [h.1], by linarith [h.2]⟩

end SS.Fast.Checksum

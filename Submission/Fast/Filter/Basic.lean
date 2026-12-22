import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Field

/-!
# Filter scores on the finite circle `ZMod P`

For positive `F, G` on `ZMod P` (normalised to densities `f, g` with average 1) and a difference `x`,
`Q x = avg_w f(x+w) g(w)`, `K x w = f(x+w) g(w) / Q x`, and the scores
`D = avg K log₂ K`, `A = avg K log₂ f(x+·)`, `E = avg K log₂ g` (the paper's Section 3 with `κ = 1`).
Then `A + E - D = log₂ Q` and `D ≥ A`, `D ≥ E`, `D ≥ 0` (Gibbs).
-/

open Finset Real

namespace SS.Fast.Filter

variable {P : ℕ} [NeZero P]

/-- Average over the finite circle. -/
noncomputable def cavg (h : ZMod P → ℝ) : ℝ := (∑ x, h x) / P

theorem cast_P_pos : (0 : ℝ) < P := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne P)

theorem cavg_shift (h : ZMod P → ℝ) (x : ZMod P) : cavg (fun w => h (x + w)) = cavg h := by
  unfold cavg; congr 1; exact Equiv.sum_comp (Equiv.addLeft x) h

theorem cavg_const (c : ℝ) : cavg (fun _ : ZMod P => c) = c := by
  unfold cavg; rw [sum_const, card_univ, ZMod.card, nsmul_eq_mul]
  field_simp [cast_P_pos.ne']

theorem cavg_add (h k : ZMod P → ℝ) : cavg (fun x => h x + k x) = cavg h + cavg k := by
  unfold cavg; rw [sum_add_distrib, add_div]

theorem cavg_sub (h k : ZMod P → ℝ) : cavg (fun x => h x - k x) = cavg h - cavg k := by
  unfold cavg; rw [sum_sub_distrib, sub_div]

theorem cavg_mul_left (c : ℝ) (h : ZMod P → ℝ) : cavg (fun x => c * h x) = c * cavg h := by
  unfold cavg; rw [← mul_sum, mul_div_assoc]

theorem cavg_div_right (c : ℝ) (h : ZMod P → ℝ) : cavg (fun x => h x / c) = cavg h / c := by
  unfold cavg; rw [← sum_div]; ring

theorem cavg_le (h k : ZMod P → ℝ) (hk : ∀ x, h x ≤ k x) : cavg h ≤ cavg k := by
  unfold cavg; exact div_le_div_of_nonneg_right (sum_le_sum fun x _ => hk x) cast_P_pos.le

theorem cavg_nonneg (h : ZMod P → ℝ) (hh : ∀ x, 0 ≤ h x) : 0 ≤ cavg h := by
  have := cavg_le (fun _ => (0 : ℝ)) h hh; rwa [cavg_const] at this

theorem cavg_pos (h : ZMod P → ℝ) (hh : ∀ x, 0 < h x) : 0 < cavg h := by
  unfold cavg
  exact div_pos (sum_pos (fun x _ => hh x) univ_nonempty) cast_P_pos

variable (F G : ZMod P → ℝ)

/-- Normalised density. -/
noncomputable def dens (y : ZMod P) : ℝ := F y / cavg F

noncomputable def Q (x : ZMod P) : ℝ := cavg fun w => dens F (x + w) * dens G w

noncomputable def K (x w : ZMod P) : ℝ := dens F (x + w) * dens G w / Q F G x

noncomputable def Dsc (x : ZMod P) : ℝ := cavg fun w => K F G x w * logb 2 (K F G x w)
noncomputable def Asc (x : ZMod P) : ℝ := cavg fun w => K F G x w * logb 2 (dens F (x + w))
noncomputable def Esc (x : ZMod P) : ℝ := cavg fun w => K F G x w * logb 2 (dens G w)

variable {F G}

theorem dens_pos (hF : ∀ y, 0 < F y) (y : ZMod P) : 0 < dens F y :=
  div_pos (hF y) (cavg_pos F hF)

theorem cavg_dens (hF : ∀ y, 0 < F y) : cavg (dens F) = 1 := by
  unfold dens; rw [cavg_div_right]; exact div_self (cavg_pos F hF).ne'

theorem Q_pos (hF : ∀ y, 0 < F y) (hG : ∀ y, 0 < G y) (x : ZMod P) : 0 < Q F G x :=
  cavg_pos _ fun w => mul_pos (dens_pos hF _) (dens_pos hG _)

theorem K_pos (hF : ∀ y, 0 < F y) (hG : ∀ y, 0 < G y) (x w : ZMod P) : 0 < K F G x w :=
  div_pos (mul_pos (dens_pos hF _) (dens_pos hG _)) (Q_pos hF hG x)

theorem cavg_K (hF : ∀ y, 0 < F y) (hG : ∀ y, 0 < G y) (x : ZMod P) : cavg (K F G x) = 1 := by
  unfold K; rw [cavg_div_right]; exact div_self (Q_pos hF hG x).ne'

/-- `u = A + E - D = log₂ Q`. -/
theorem u_eq (hF : ∀ y, 0 < F y) (hG : ∀ y, 0 < G y) (x : ZMod P) :
    Asc F G x + Esc F G x - Dsc F G x = logb 2 (Q F G x) := by
  unfold Asc Esc Dsc
  rw [← cavg_add, ← cavg_sub]
  have e : ∀ w, K F G x w * logb 2 (dens F (x + w)) + K F G x w * logb 2 (dens G w) -
      K F G x w * logb 2 (K F G x w) = K F G x w * logb 2 (Q F G x) := fun w => by
    have h1 := dens_pos hF (x + w); have h2 := dens_pos hG w; have h3 := Q_pos hF hG x
    have hK : K F G x w = dens F (x + w) * dens G w / Q F G x := rfl
    rw [← mul_add, ← mul_sub, hK, logb_div (mul_pos h1 h2).ne' h3.ne', logb_mul h1.ne' h2.ne']
    ring
  simp only [e]
  rw [show (fun w => K F G x w * logb 2 (Q F G x)) = fun w => logb 2 (Q F G x) * K F G x w from
    funext fun w => mul_comm _ _, cavg_mul_left, cavg_K hF hG, mul_one]

/-- Gibbs: for positive `p, q` with equal averages, `avg p log₂ (p/q) ≥ 0`. -/
theorem gibbs (p q : ZMod P → ℝ) (hp : ∀ x, 0 < p x) (hq : ∀ x, 0 < q x) (h : cavg p = cavg q) :
    0 ≤ cavg fun x => p x * logb 2 (p x / q x) := by
  have key : ∀ x, (p x - q x) / Real.log 2 ≤ p x * logb 2 (p x / q x) := fun x => by
    have hl : 1 - (p x / q x)⁻¹ ≤ Real.log (p x / q x) :=
      Real.one_sub_inv_le_log_of_pos (div_pos (hp x) (hq x))
    rw [inv_div] at hl
    have h2 : 0 < Real.log 2 := Real.log_pos one_lt_two
    rw [logb, div_le_iff₀ h2]
    have : p x * (1 - q x / p x) = p x - q x := by
      rw [mul_sub, mul_one, mul_div_cancel₀ _ (hp x).ne']
    calc p x - q x = p x * (1 - q x / p x) := this.symm
      _ ≤ p x * Real.log (p x / q x) := mul_le_mul_of_nonneg_left hl (hp x).le
      _ = p x * (Real.log (p x / q x) / Real.log 2) * Real.log 2 := by field_simp
  have := cavg_le _ _ key
  rwa [cavg_div_right, cavg_sub, h, sub_self, zero_div] at this

theorem D_ge_A (hF : ∀ y, 0 < F y) (hG : ∀ y, 0 < G y) (x : ZMod P) : Asc F G x ≤ Dsc F G x := by
  have hg := gibbs (K F G x) (fun w => dens F (x + w)) (K_pos hF hG x) (fun w => dens_pos hF _)
    (by rw [cavg_K hF hG, cavg_shift (dens F) x, cavg_dens hF])
  have e : ∀ w, K F G x w * logb 2 (K F G x w / dens F (x + w)) =
      K F G x w * logb 2 (K F G x w) - K F G x w * logb 2 (dens F (x + w)) := fun w => by
    rw [logb_div (K_pos hF hG x w).ne' (dens_pos hF _).ne']; ring
  simp only [e, cavg_sub] at hg
  unfold Asc Dsc; linarith

theorem D_ge_E (hF : ∀ y, 0 < F y) (hG : ∀ y, 0 < G y) (x : ZMod P) : Esc F G x ≤ Dsc F G x := by
  have hg := gibbs (K F G x) (dens G) (K_pos hF hG x) (dens_pos hG)
    (by rw [cavg_K hF hG, cavg_dens hG])
  have e : ∀ w, K F G x w * logb 2 (K F G x w / dens G w) =
      K F G x w * logb 2 (K F G x w) - K F G x w * logb 2 (dens G w) := fun w => by
    rw [logb_div (K_pos hF hG x w).ne' (dens_pos hG _).ne']; ring
  simp only [e, cavg_sub] at hg
  unfold Esc Dsc; linarith

theorem D_nonneg (hF : ∀ y, 0 < F y) (hG : ∀ y, 0 < G y) (x : ZMod P) : 0 ≤ Dsc F G x := by
  have hg := gibbs (K F G x) (fun _ => 1) (K_pos hF hG x) (fun _ => one_pos)
    (by rw [cavg_K hF hG, cavg_const])
  simpa only [div_one, Dsc] using hg

end SS.Fast.Filter

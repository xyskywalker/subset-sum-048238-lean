import Submission.Fast.Checksum.Sizes

/-!
# Domination and the phase moment (sub-0.49 retune: `p1 = 17/2`, `p2 = 33/4`, `M = 2048`)
-/

open Finset Real SS.Fast.Filter SS.Fast.Score

namespace SS.Fast.Checksum

variable {P : ℕ} [NeZero P] {q d s : ℕ}

theorem normSq_ee (y : ZMod P) : Complex.normSq (ee y) = 1 := by
  rw [ee, ZMod.stdAddChar_apply]; exact Circle.normSq_coe _

theorem normSq_Jc {ι : Type*} [Fintype ι] [DecidableEq ι] (b φ : ι → ZMod P) (ρ k : ZMod P) :
    Complex.normSq (Jc b φ ρ k) = ∏ i, Complex.normSq (1 + ee (φ i + k * b i)) := by
  rw [Jc, map_mul, normSq_ee, one_mul, map_prod]

/-- `|1 + e(x)|² ≤ 4`. -/
theorem normSq_one_add_ee_le (x : ZMod P) : Complex.normSq (1 + ee x) ≤ 4 := by
  rw [normSq_one_add_ee]
  have h1 := Real.cos_le_one (π * x.val / P)
  have h2 := Real.neg_one_le_cos (π * x.val / P)
  nlinarith

/-! ## Domination with independent exponents `p1 = 17/2`, `p2 = 33/4` -/

/-- Per-coordinate `u` and `v` (reals). -/
noncomputable def uR (a : ℕ) : ℝ := At a + Et a - Dt a
noncomputable def vR (a : ℕ) : ℝ := 2 * Dt a - At a - Et a

/-- The two moment weights (`Δ = 2822/100000`, `a = Δ/Γ = 1411/22978`). -/
noncomputable def f1 (a : ℕ) : ℝ := (2 : ℝ) ^ ((17 : ℝ) / 2 * ((2822 : ℝ) / 100000 - uR a))
noncomputable def f2 (a : ℕ) : ℝ := (2 : ℝ) ^ ((33 : ℝ) / 4 * ((1411 : ℝ) / 22978 * vR a - uR a))

/-- The real domination inequality. -/
theorem dom_real (n S0 Su Sv α : ℝ) (hn : n = S0 + s) (hS0 : 0 ≤ S0) (hs : (0 : ℝ) ≤ s)
    (hα : (Sv ≤ 45956 / 100000 * n ∧ α = 1) ∨
      (45956 / 100000 * n < Sv ∧ α = 45956 / 100000 * n / Sv))
    (hsamp : α * Su < 2822 / 100000 * n) :
    -(α * Su) ≤ -(2822 / 100000 * n) + 17 / 2 * (2822 / 100000 * s) + 17 / 2 * (2822 / 100000 * S0 - Su) ∨
      -(α * Su) ≤ -(2822 / 100000 * n) + 33 / 4 * (1411 / 22978 * Sv - Su) := by
  rcases hα with ⟨_, rfl⟩ | ⟨h1, rfl⟩
  · left; rw [hn] at hsamp ⊢; nlinarith
  · right
    have hn0 : 0 ≤ n := by rw [hn]; linarith
    have hSv : 0 < Sv := by
      rcases hn0.lt_or_eq with h | h
      · nlinarith
      · rw [← h] at hsamp; simp at hsamp
    have hn0' : 0 < n := by
      rcases hn0.lt_or_eq with h | h
      · exact h
      · rw [← h] at hsamp; simp at hsamp
    set α := 45956 / 100000 * n / Sv with hα
    have hα0 : 0 < α := by positivity
    have hα1 : α ≤ 1 := by rw [hα, div_le_one hSv]; linarith
    have hX : 1411 / 22978 * Sv = 2822 / 100000 * n / α := by
      rw [hα]; field_simp <;> ring
    rw [hX]
    set X := 2822 / 100000 * n / α - Su with hXd
    have hXα : α * X = 2822 / 100000 * n - α * Su := by rw [hXd]; field_simp <;> ring
    have hX0 : 0 < X := by
      by_contra h; push_neg at h
      have : α * X ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hα0.le h
      linarith
    nlinarith [mul_nonneg (sub_nonneg.2 hα1) hX0.le]

/-- Blocked sums of `u` and `v` at the phases `x`. -/
noncomputable def Su (x : Co q d s → ZMod P) : ℝ := ∑ p : Fin q × Fin d, uR (arc 2048 (x (.inl p)))
noncomputable def Sv (x : Co q d s → ZMod P) : ℝ := ∑ p : Fin q × Fin d, vR (arc 2048 (x (.inl p)))

theorem Uz_patOf (x : Co q d s → ZMod P) : ((Uz (patOf x) : ℤ) : ℝ) / 2 ^ 20 = Su x := by
  unfold Uz TA TE TD Su uR
  simp only [SA_patOf, SE_patOf, SD_patOf, bsum, blk, At_eq, Et_eq, Dt_eq]
  rw [Fintype.sum_prod_type]
  push_cast
  rw [← sum_add_distrib, ← sum_sub_distrib, sum_div]
  refine sum_congr rfl fun j _ => ?_
  rw [← sum_add_distrib, ← sum_sub_distrib, sum_div]
  refine sum_congr rfl fun i _ => ?_
  ring

theorem Wz_patOf (x : Co q d s → ZMod P) : ((Wz (patOf x) : ℤ) : ℝ) / 2 ^ 20 = Sv x := by
  unfold Wz TA TE TD Sv vR
  simp only [SA_patOf, SE_patOf, SD_patOf, bsum, blk, At_eq, Et_eq, Dt_eq]
  rw [Fintype.sum_prod_type]
  push_cast
  rw [mul_sum, ← sum_sub_distrib, ← sum_sub_distrib, sum_div]
  refine sum_congr rfl fun j _ => ?_
  rw [mul_sum, ← sum_sub_distrib, ← sum_sub_distrib, sum_div]
  refine sum_congr rfl fun i _ => ?_
  ring

/-- **Domination.** In the sampling branch the weight `2^{-α U n}` is at most a sum of the two moment
products. -/
theorem dom (x : Co q d s → ZMod P)
    (hsamp : αq s (patOf x) * Uz (patOf x) < Δq * 2 ^ 20 * nn (q := q) (d := d) s) :
    (2 : ℝ) ^ (-((αq s (patOf x) : ℝ) * Su x)) ≤
      (2 : ℝ) ^ (-((2822 : ℝ) / 100000 * nn (q := q) (d := d) s)) *
        ((2 : ℝ) ^ ((17 : ℝ) / 2 * (2822 / 100000 * (s : ℝ))) * ∏ p : Fin q × Fin d, f1 (arc 2048 (x (.inl p))) +
          ∏ p : Fin q × Fin d, f2 (arc 2048 (x (.inl p)))) := by
  set pt := patOf x
  set n : ℝ := ((nn (q := q) (d := d) s : ℕ) : ℝ)
  have hn : n = ((q * d : ℕ) : ℝ) + s := by simp [n, nn]
  have hsampR : (αq s pt : ℝ) * Su x < 2822 / 100000 * n := by
    have : ((αq s pt * Uz pt : ℚ) : ℝ) < ((Δq * 2 ^ 20 * nn (q := q) (d := d) s : ℚ) : ℝ) := by
      exact_mod_cast hsamp
    push_cast at this
    rw [← Uz_patOf x]
    unfold Δq at this
    have h20 : (0 : ℝ) < 2 ^ 20 := by norm_num
    rw [mul_div_assoc', div_lt_iff₀ h20]; linarith
  have hαcase : (Sv x ≤ 45956 / 100000 * n ∧ (αq s pt : ℝ) = 1) ∨
      (45956 / 100000 * n < Sv x ∧ (αq s pt : ℝ) = 45956 / 100000 * n / Sv x) := by
    rw [← Wz_patOf x]
    unfold αq Γq
    split_ifs with h
    · left
      refine ⟨?_, by norm_num⟩
      have : ((Wz pt : ℚ) : ℝ) ≤ ((45956 / 100000 * 2 ^ 20 * nn (q := q) (d := d) s : ℚ) : ℝ) := by
        exact_mod_cast h
      push_cast at this
      rw [div_le_iff₀ (by norm_num)]; linarith
    · right
      push_neg at h
      have : ((45956 / 100000 * 2 ^ 20 * nn (q := q) (d := d) s : ℚ) : ℝ) < ((Wz pt : ℚ) : ℝ) := by
        exact_mod_cast h
      push_cast at this
      refine ⟨by rw [lt_div_iff₀ (by norm_num)]; linarith, ?_⟩
      push_cast
      field_simp
      first | rfl | ring
  have hS0 : (0 : ℝ) ≤ ((q * d : ℕ) : ℝ) := Nat.cast_nonneg _
  have key := dom_real (s := s) n ((q * d : ℕ) : ℝ) (Su x) (Sv x) (αq s pt) hn hS0 (Nat.cast_nonneg _)
    hαcase hsampR
  have hprod1 : (2 : ℝ) ^ ((17 : ℝ) / 2 * (2822 / 100000 * (s : ℝ))) *
        ∏ p : Fin q × Fin d, f1 (arc 2048 (x (.inl p))) =
      (2 : ℝ) ^ ((17 : ℝ) / 2 * (2822 / 100000 * (s : ℝ)) +
        17 / 2 * (2822 / 100000 * ((q * d : ℕ) : ℝ) - Su x)) := by
    unfold f1 Su
    rw [← rpow_sum_of_pos (by norm_num), ← rpow_add (by norm_num)]
    congr 1
    rw [← mul_sum, sum_sub_distrib, sum_const, card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
      nsmul_eq_mul]
    push_cast; ring
  have hprod2 : ∏ p : Fin q × Fin d, f2 (arc 2048 (x (.inl p))) =
      (2 : ℝ) ^ ((33 : ℝ) / 4 * (1411 / 22978 * Sv x - Su x)) := by
    unfold f2 Su Sv
    rw [← rpow_sum_of_pos (by norm_num)]
    congr 1
    rw [← mul_sum, sum_sub_distrib, ← mul_sum]
  rw [hprod1, hprod2, mul_add, ← rpow_add (by norm_num), ← rpow_add (by norm_num)]
  rcases key with k | k
  · have := rpow_le_rpow_of_exponent_le (x := (2 : ℝ)) (by norm_num) k
    rw [add_assoc] at this
    have h0 : (0 : ℝ) ≤ (2 : ℝ) ^ (-(2822 / 100000 * n) + 33 / 4 * (1411 / 22978 * Sv x - Su x)) := by positivity
    linarith
  · have := rpow_le_rpow_of_exponent_le (x := (2 : ℝ)) (by norm_num) k
    have h0 : (0 : ℝ) ≤ (2 : ℝ) ^ (-(2822 / 100000 * n) + (17 / 2 * (2822 / 100000 * (s : ℝ)) +
      17 / 2 * (2822 / 100000 * ((q * d : ℕ) : ℝ) - Su x))) := by positivity
    linarith

/-! ## The phase moment -/

theorem cavg_shift (f : ZMod P → ℝ) (c : ZMod P) : ∑ v : ZMod P, f (v + c) = ∑ v : ZMod P, f v :=
  Fintype.sum_equiv (Equiv.addRight c) _ _ fun _ => rfl

/-- `E_φ ∏_p |1+e(x_p)|² f(arc x_p) ∏_t |1+e(x_t)|² ≤ M^{qd} 4^s`. -/
theorem phase_moment (f : ℕ → ℝ) (hf : ∀ a, 0 ≤ f a) {M : ℝ}
    (hM : cavg (fun x : ZMod P => (2 * cos (π * x.val / P)) ^ 2 * f (arc 2048 x)) ≤ M)
    (b : Co q d s → ZMod P) (k : ZMod P) :
    PE (unifP (P := P) (Co q d s)) (fun φ =>
      (∏ p : Fin q × Fin d, Complex.normSq (1 + ee (φ (.inl p) + k * b (.inl p))) *
        f (arc 2048 (φ (.inl p) + k * b (.inl p)))) *
      ∏ t : Fin s, Complex.normSq (1 + ee (φ (.inr t) + k * b (.inr t)))) ≤
      M ^ (q * d) * 4 ^ s := by
  let F : Co q d s → ZMod P → ℝ := fun i v => match i with
    | .inl p => Complex.normSq (1 + ee (v + k * b (.inl p))) * f (arc 2048 (v + k * b (.inl p)))
    | .inr t => Complex.normSq (1 + ee (v + k * b (.inr t)))
  have e : (fun φ : Co q d s → ZMod P =>
      (∏ p : Fin q × Fin d, Complex.normSq (1 + ee (φ (.inl p) + k * b (.inl p))) *
        f (arc 2048 (φ (.inl p) + k * b (.inl p)))) *
      ∏ t : Fin s, Complex.normSq (1 + ee (φ (.inr t) + k * b (.inr t)))) =
      fun φ => ∏ i, F i (φ i) := by
    funext φ; rw [Fintype.prod_sum_type]
  rw [e, PE_prod, Fintype.prod_sum_type]
  have hP := hP0 (P := P)
  have h1 : ∀ p : Fin q × Fin d, ∑ x, unifP (P := P) (Co q d s) (.inl p) x * F (.inl p) x ≤ M := by
    intro p
    simp only [unifP, F]
    rw [← mul_sum, cavg_shift (fun v => Complex.normSq (1 + ee v) * f (arc 2048 v)) (k * b (.inl p))]
    refine le_trans (le_of_eq ?_) hM
    rw [cavg_eq, one_div_mul_eq_div]
    congr 1
    refine sum_congr rfl fun v _ => ?_
    rw [normSq_one_add_ee]
  have h2 : ∀ t : Fin s, ∑ x, unifP (P := P) (Co q d s) (.inr t) x * F (.inr t) x ≤ 4 := by
    intro t
    simp only [unifP, F]
    rw [← mul_sum]
    have : ∑ x : ZMod P, Complex.normSq (1 + ee (x + k * b (.inr t))) ≤ ∑ _x : ZMod P, (4 : ℝ) :=
      sum_le_sum fun x _ => normSq_one_add_ee_le _
    simp only [sum_const, card_univ, ZMod.card, nsmul_eq_mul] at this
    calc 1 / (P : ℝ) * ∑ x : ZMod P, Complex.normSq (1 + ee (x + k * b (.inr t)))
        ≤ 1 / (P : ℝ) * (P * 4) := mul_le_mul_of_nonneg_left this (by positivity)
      _ = 4 := by field_simp
  have h10 : ∀ p : Fin q × Fin d, 0 ≤ ∑ x, unifP (P := P) (Co q d s) (.inl p) x * F (.inl p) x :=
    fun p => sum_nonneg fun x _ => mul_nonneg (by unfold unifP; positivity)
      (mul_nonneg (Complex.normSq_nonneg _) (hf _))
  have h20 : ∀ t : Fin s, 0 ≤ ∑ x, unifP (P := P) (Co q d s) (.inr t) x * F (.inr t) x :=
    fun t => sum_nonneg fun x _ => mul_nonneg (by unfold unifP; positivity) (Complex.normSq_nonneg _)
  have hA := Finset.prod_le_prod₀ (s := univ) (fun p _ => h10 p) (fun p _ => h1 p)
  have hB := Finset.prod_le_prod₀ (s := univ) (fun t _ => h20 t) (fun t _ => h2 t)
  simp only [prod_const, card_univ, Fintype.card_prod, Fintype.card_fin] at hA hB
  exact mul_le_mul hA hB (prod_nonneg fun t _ => h20 t) (le_trans (prod_nonneg fun p _ => h10 p) hA)

end SS.Fast.Checksum

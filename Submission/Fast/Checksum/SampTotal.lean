import Submission.Fast.Checksum.Good

/-!
# The total sampling error (sub-0.49 retune: `Δ = 2822/100000`, `p1 = 17/2`, `m* = 33793/65536`)
-/

open Finset Real SS.Fast.Filter SS.Fast.Score

namespace SS.Fast.Checksum

variable {P : ℕ} [NeZero P] {q d s : ℕ}

variable (s) in
/-- The sampling branch. -/
def Samp (pt : Pat q d) : Prop := αq s pt * Uz pt < Δq * 2 ^ 20 * nn (q := q) (d := d) s

open Classical in
noncomputable def Sbound (N : ℕ) (b φ : Co q d s → ZMod P) (ρ : ZMod P) : ℝ :=
  ∑ pt : Pat q d, if Valid pt ∧ Samp s pt then capM P q d s pt / N *
    ∑ k : ZMod P, (if patOf (xk b φ k) = pt then Complex.normSq (Jc b φ ρ k) / (P : ℝ) ^ 2 else 0) else 0

/-- The phase-moment integrand. -/
noncomputable def Gm (f : ℕ → ℝ) (b φ : Co q d s → ZMod P) (k : ZMod P) : ℝ :=
  (∏ p : Fin q × Fin d, Complex.normSq (1 + ee (φ (.inl p) + k * b (.inl p))) *
    f (arc 2048 (φ (.inl p) + k * b (.inl p)))) *
  ∏ t : Fin s, Complex.normSq (1 + ee (φ (.inr t) + k * b (.inr t)))

theorem Jc_mul_prod (f : ℕ → ℝ) (b φ : Co q d s → ZMod P) (ρ k : ZMod P) :
    Complex.normSq (Jc b φ ρ k) * ∏ p : Fin q × Fin d, f (arc 2048 (xk b φ k (.inl p))) = Gm f b φ k := by
  rw [normSq_Jc, Fintype.prod_sum_type, Gm, prod_mul_distrib]
  simp only [xk]; ring

theorem Gm_nonneg (f : ℕ → ℝ) (hf : ∀ a, 0 ≤ f a) (b φ : Co q d s → ZMod P) (k : ZMod P) : 0 ≤ Gm f b φ k := by
  unfold Gm
  exact mul_nonneg (prod_nonneg fun p _ => mul_nonneg (Complex.normSq_nonneg _) (hf _))
    (prod_nonneg fun t _ => Complex.normSq_nonneg _)

theorem f1_nonneg (a : ℕ) : 0 ≤ f1 a := by unfold f1; positivity
theorem f2_nonneg (a : ℕ) : 0 ≤ f2 a := by unfold f2; positivity

open Classical in
theorem Sbound_eq (N : ℕ) (b φ : Co q d s → ZMod P) (ρ : ZMod P) :
    Sbound N b φ ρ = ∑ k : ZMod P, if Samp s (patOf (xk b φ k)) then
      capM P q d s (patOf (xk b φ k)) / N * (Complex.normSq (Jc b φ ρ k) / (P : ℝ) ^ 2) else 0 := by
  unfold Sbound
  have e : ∀ pt : Pat q d, (if Valid pt ∧ Samp s pt then capM P q d s pt / N *
      ∑ k : ZMod P, (if patOf (xk b φ k) = pt then Complex.normSq (Jc b φ ρ k) / (P : ℝ) ^ 2 else 0) else 0) =
      ∑ k : ZMod P, if patOf (xk b φ k) = pt then (if Valid pt ∧ Samp s pt then capM P q d s pt / N *
        (Complex.normSq (Jc b φ ρ k) / (P : ℝ) ^ 2) else 0) else 0 := by
    intro pt
    split_ifs with h
    · rw [mul_sum]; refine sum_congr rfl fun k _ => ?_; split_ifs <;> simp
    · refine (sum_eq_zero fun k _ => ?_).symm; split_ifs <;> rfl
  simp_rw [e]
  rw [sum_comm]
  refine sum_congr rfl fun k _ => ?_
  rw [sum_ite_eq]
  simp only [mem_univ, if_true, valid_patOf, true_and]

/-- Pointwise domination of one frequency's term. -/
theorem term_le (N : ℕ) (b φ : Co q d s → ZMod P) (ρ k : ZMod P) (hS : Samp s (patOf (xk b φ k))) :
    capM P q d s (patOf (xk b φ k)) / N * (Complex.normSq (Jc b φ ρ k) / (P : ℝ) ^ 2) ≤
      Fintype.card (Pat q d) * (2 : ℝ) ^ ((εq : ℝ) * nn (q := q) (d := d) s) * 2 *
        (2 : ℝ) ^ (4 * (εq : ℝ) * q * d + q) * (2 : ℝ) ^ (-((2822 : ℝ) / 100000 * nn (q := q) (d := d) s)) / (N * P) *
        ((2 : ℝ) ^ ((17 : ℝ) / 2 * (2822 / 100000 * (s : ℝ))) * Gm f1 b φ k + Gm f2 b φ k) := by
  set x := xk b φ k
  have hP := hP0 (P := P)
  have hd := dom x hS
  have hU := Uz_patOf x
  set c4 : ℝ := 4 * (εq : ℝ) * q * d + q
  have ecap : capM P q d s (patOf x) = Fintype.card (Pat q d) * (2 : ℝ) ^ ((εq : ℝ) * nn (q := q) (d := d) s) *
      (2 * P * ((2 : ℝ) ^ (-((αq s (patOf x) : ℝ) * Su x)) * (2 : ℝ) ^ c4)) := by
    unfold capM
    rw [mul_div_assoc, hU, ← Real.rpow_add (by norm_num), add_assoc]
  rw [ecap]
  have hJ1 := Jc_mul_prod f1 b φ ρ k
  have hJ2 := Jc_mul_prod f2 b φ ρ k
  set J := Complex.normSq (Jc b φ ρ k)
  have hJ0 : 0 ≤ J := Complex.normSq_nonneg _
  have hK : 0 ≤ (Fintype.card (Pat q d) : ℝ) * (2 : ℝ) ^ ((εq : ℝ) * nn (q := q) (d := d) s) := by positivity
  rcases Nat.eq_zero_or_pos N with hN | hN
  · subst hN; simp
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  rw [← hJ1, ← hJ2]
  set A := (2 : ℝ) ^ (-((αq s (patOf x) : ℝ) * Su x))
  set E := (2 : ℝ) ^ (-((2822 : ℝ) / 100000 * nn (q := q) (d := d) s))
  set Q1 := ∏ p : Fin q × Fin d, f1 (arc 2048 (x (.inl p)))
  set Q2 := ∏ p : Fin q × Fin d, f2 (arc 2048 (x (.inl p)))
  set Fs := (2 : ℝ) ^ ((17 : ℝ) / 2 * (2822 / 100000 * (s : ℝ)))
  set K := (Fintype.card (Pat q d) : ℝ) * (2 : ℝ) ^ ((εq : ℝ) * nn (q := q) (d := d) s)
  have hc4 : 0 ≤ (2 : ℝ) ^ c4 := by positivity
  have key : K * (2 * P * (A * (2 : ℝ) ^ c4)) / N * (J / (P : ℝ) ^ 2) =
      K * 2 * (2 : ℝ) ^ c4 / (N * P) * (A * J) := by field_simp
  have key2 : K * 2 * (2 : ℝ) ^ c4 * E / (N * P) * (Fs * (J * Q1) + J * Q2) =
      K * 2 * (2 : ℝ) ^ c4 / (N * P) * ((E * (Fs * Q1 + Q2)) * J) := by ring
  rw [key, key2]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [mul_comm A J, mul_comm _ J]
  exact mul_le_mul_of_nonneg_left hd hJ0

open Classical in
/-- **The total sampling error bound.** -/
theorem samp_total (hP : 2 ^ 40 ≤ P) (N : ℕ) (b : Co q d s → ZMod P) (ρ : ZMod P) :
    PE (unifP (P := P) (Co q d s)) (fun φ => Sbound N b φ ρ) ≤
      Fintype.card (Pat q d) * (2 : ℝ) ^ ((εq : ℝ) * nn (q := q) (d := d) s) * 2 *
        (2 : ℝ) ^ (4 * (εq : ℝ) * q * d + q) * (2 : ℝ) ^ (-((2822 : ℝ) / 100000 * nn (q := q) (d := d) s)) *
        ((2 : ℝ) ^ ((17 : ℝ) / 2 * (2822 / 100000 * (s : ℝ))) + 1) *
        ((2 : ℝ) ^ ((33793 : ℝ) / 65536)) ^ (q * d) * 4 ^ s / N := by
  have hU := unifP_law (P := P) (Co q d s)
  have hPr := hP0 (P := P)
  set C := Fintype.card (Pat q d) * (2 : ℝ) ^ ((εq : ℝ) * nn (q := q) (d := d) s) * 2 *
        (2 : ℝ) ^ (4 * (εq : ℝ) * q * d + q) * (2 : ℝ) ^ (-((2822 : ℝ) / 100000 * nn (q := q) (d := d) s)) / (N * P)
  set Fs := (2 : ℝ) ^ ((17 : ℝ) / 2 * (2822 / 100000 * (s : ℝ)))
  set Mq := ((2 : ℝ) ^ ((33793 : ℝ) / 65536)) ^ (q * d) * 4 ^ s
  have hC : 0 ≤ C := by positivity
  have pw : ∀ φ, Sbound N b φ ρ ≤ ∑ k : ZMod P, C * (Fs * Gm f1 b φ k + Gm f2 b φ k) := by
    intro φ
    rw [Sbound_eq]
    refine sum_le_sum fun k _ => ?_
    split_ifs with hS
    · exact term_le N b φ ρ k hS
    · exact mul_nonneg hC (add_nonneg (mul_nonneg (by positivity) (Gm_nonneg _ f1_nonneg _ _ _))
        (Gm_nonneg _ f2_nonneg _ _ _))
  have m1 : ∀ k, PE (unifP (P := P) (Co q d s)) (fun φ => Gm f1 b φ k) ≤ Mq :=
    fun k => phase_moment f1 f1_nonneg (moment1 hP) b k
  have m2 : ∀ k, PE (unifP (P := P) (Co q d s)) (fun φ => Gm f2 b φ k) ≤ Mq :=
    fun k => phase_moment f2 f2_nonneg (moment2 hP) b k
  calc _ ≤ PE (unifP (P := P) (Co q d s)) (fun φ => ∑ k : ZMod P, C * (Fs * Gm f1 b φ k + Gm f2 b φ k)) :=
        PE_mono hU pw
    _ = ∑ k : ZMod P, C * (Fs * PE (unifP (P := P) (Co q d s)) (fun φ => Gm f1 b φ k) +
          PE (unifP (P := P) (Co q d s)) (fun φ => Gm f2 b φ k)) := by
        rw [PE_sum]; refine sum_congr rfl fun k _ => ?_
        rw [PE_smul, PE_add, PE_smul]
    _ ≤ ∑ _k : ZMod P, C * (Fs * Mq + Mq) := by
        refine sum_le_sum fun k _ => mul_le_mul_of_nonneg_left ?_ hC
        have : 0 ≤ Fs := by positivity
        nlinarith [m1 k, m2 k]
    _ = _ := by
        rw [sum_const, card_univ, ZMod.card, nsmul_eq_mul]
        rcases Nat.eq_zero_or_pos N with hN | hN
        · subst hN; simp [C]
        have hN' : (0 : ℝ) < N := by exact_mod_cast hN
        simp only [C, Mq]; field_simp

end SS.Fast.Checksum

import Submission.Fast.Checksum.Prod
import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.BigOperators.Field

/-!
# Inverse-multiplicity sampling

Matches `m` of a finite nonempty set `M` (`L = |M|`) carry keys `key m : Option K`; key `k` has multiplicity
`μ k = #{m | key m = some k}`. A uniform match `m` with key `k` contributes `L / μ k · v k`. The mean of `N`
independent uniform samples is unbiased for `Σ_{μ k > 0} v k` and has mean square error at most
`(L / N) Σ_{μ k > 0} |v k|²`.
-/

open Finset

namespace SS.Fast.Checksum

variable {M K : Type*} [Fintype M] [DecidableEq M] [Fintype K] [DecidableEq K]

def mult (key : M → Option K) (k : K) : ℕ := (univ.filter fun m => key m = some k).card

noncomputable def cval (key : M → Option K) (v : K → ℂ) : Option K → ℂ
  | none => 0
  | some k => (Fintype.card M : ℂ) / mult key k * v k

noncomputable def contrib (key : M → Option K) (v : K → ℂ) (m : M) : ℂ := cval key v (key m)

/-- The uniform law on `M`, on each of `N` samples. -/
noncomputable def unifL (N : ℕ) (_ : Fin N) (_ : M) : ℝ := 1 / Fintype.card M

omit [DecidableEq M] in
theorem unifL_law [Nonempty M] (N : ℕ) : IsLaw (unifL (M := M) N) := by
  refine ⟨fun _ _ => by unfold unifL; positivity, fun _ => ?_⟩
  simp only [unifL, sum_const, card_univ, nsmul_eq_mul]
  have : (Fintype.card M : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  field_simp

omit [DecidableEq M] in
theorem sum_by_key (key : M → Option K) (f : Option K → ℂ) :
    ∑ m, f (key m) = ∑ k, (mult key k : ℂ) * f (some k) +
      ((univ.filter fun m => key m = none).card : ℂ) * f none := by
  rw [← sum_fiberwise univ key (fun m => f (key m)), Fintype.sum_option]
  rw [add_comm]
  congr 1
  · refine sum_congr rfl fun k _ => ?_
    rw [sum_congr rfl fun m hm => by rw [(mem_filter.1 hm).2], sum_const, nsmul_eq_mul]; rfl
  · rw [sum_congr rfl fun m hm => by rw [(mem_filter.1 hm).2], sum_const, nsmul_eq_mul]

omit [DecidableEq M] in
theorem sum_by_key_real (key : M → Option K) (f : Option K → ℝ) :
    ∑ m, f (key m) = ∑ k, (mult key k : ℝ) * f (some k) +
      ((univ.filter fun m => key m = none).card : ℝ) * f none := by
  rw [← sum_fiberwise univ key (fun m => f (key m)), Fintype.sum_option]
  rw [add_comm]
  congr 1
  · refine sum_congr rfl fun k _ => ?_
    rw [sum_congr rfl fun m hm => by rw [(mem_filter.1 hm).2], sum_const, nsmul_eq_mul]; rfl
  · rw [sum_congr rfl fun m hm => by rw [(mem_filter.1 hm).2], sum_const, nsmul_eq_mul]

/-- The mean contribution is the sum of `v` over the keys that occur. -/
theorem mean_contrib [Nonempty M] (key : M → Option K) (v : K → ℂ) :
    (∑ m, contrib key v m) / Fintype.card M = ∑ k, if mult key k = 0 then 0 else v k := by
  have hL : (Fintype.card M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have := sum_by_key key (cval key v)
  unfold contrib
  rw [this]
  simp only [cval, mul_zero, add_zero]
  rw [sum_div]
  refine sum_congr rfl fun k _ => ?_
  split_ifs with h
  · rw [h]; simp
  · have : (mult key k : ℂ) ≠ 0 := Nat.cast_ne_zero.2 h
    field_simp

/-- The second moment of a contribution. -/
theorem sq_contrib [Nonempty M] (key : M → Option K) (v : K → ℂ) :
    (∑ m, Complex.normSq (contrib key v m)) / Fintype.card M ≤
      Fintype.card M * ∑ k, if mult key k = 0 then 0 else Complex.normSq (v k) := by
  have hL : (0 : ℝ) < Fintype.card M := Nat.cast_pos.2 Fintype.card_pos
  have := sum_by_key_real key (fun o => Complex.normSq (cval key v o))
  unfold contrib
  rw [this]
  simp only [cval, map_zero, mul_zero, add_zero]
  rw [div_le_iff₀ hL, mul_sum, sum_mul]
  refine sum_le_sum fun k _ => ?_
  split_ifs with h
  · rw [h]; simp
  · have hm : (1 : ℝ) ≤ mult key k := Nat.one_le_cast.2 (Nat.pos_of_ne_zero h)
    rw [map_mul, map_div₀, Complex.normSq_natCast, Complex.normSq_natCast]
    have hm0 : (0 : ℝ) < mult key k := by linarith
    have hv := Complex.normSq_nonneg (v k)
    rw [div_mul_eq_mul_div, mul_div_assoc', div_le_iff₀ (by positivity)]
    have hX : (0 : ℝ) ≤ Fintype.card M * Fintype.card M * Complex.normSq (v k) * mult key k := by
      positivity
    nlinarith [mul_le_mul_of_nonneg_left hm hX]

/-- Mean square error of the average of `N` independent samples of a complex variable. -/
theorem mse_mean [Nonempty M] (N : ℕ) (hN : 0 < N) (X : M → ℂ) :
    PE (unifL (M := M) N) (fun ω => Complex.normSq ((∑ s, X (ω s)) / N - (∑ m, X m) / Fintype.card M)) ≤
      (∑ m, Complex.normSq (X m)) / Fintype.card M / N := by
  have hlaw := unifL_law (M := M) N
  have hL : (0 : ℝ) < Fintype.card M := Nat.cast_pos.2 Fintype.card_pos
  have hNr : (0 : ℝ) < N := Nat.cast_pos.2 hN
  set m : ℂ := (∑ m, X m) / Fintype.card M with hm
  -- real and imaginary parts
  have key : ∀ ω : Fin N → M, Complex.normSq ((∑ s, X (ω s)) / N - m) =
      (∑ s, ((X (ω s)).re - m.re) / N) ^ 2 + (∑ s, ((X (ω s)).im - m.im) / N) ^ 2 := by
    intro ω
    rw [Complex.normSq_apply, ← sum_div, ← sum_div, sum_sub_distrib, sum_sub_distrib]
    simp only [Complex.sub_re, Complex.sub_im, Complex.div_re, Complex.div_im, Complex.natCast_re,
      Complex.natCast_im, Complex.re_sum, Complex.im_sum, sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul, Complex.normSq_natCast]
    field_simp
    ring
  simp only [key]
  rw [PE_add]
  have cre : ∀ s : Fin N, ∑ x, unifL (M := M) N s x * (((X x).re - m.re) / N) = 0 := by
    intro s
    simp only [unifL, ← mul_sum, ← sum_div, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul]
    rw [hm]
    simp only [Complex.div_re, Complex.natCast_re, Complex.natCast_im, Complex.re_sum, Complex.normSq_natCast]
    field_simp
    ring
  have cim : ∀ s : Fin N, ∑ x, unifL (M := M) N s x * (((X x).im - m.im) / N) = 0 := by
    intro s
    simp only [unifL, ← mul_sum, ← sum_div, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul]
    rw [hm]
    simp only [Complex.div_im, Complex.natCast_re, Complex.natCast_im, Complex.im_sum, Complex.normSq_natCast]
    field_simp
    ring
  rw [PE_sq_sum hlaw _ cre, PE_sq_sum hlaw _ cim, ← sum_add_distrib]
  simp only [unifL, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hre : ∑ x, (X x).re = m.re * Fintype.card M := by
    rw [hm, Complex.div_re]; simp [Complex.re_sum, Complex.normSq_natCast]; field_simp
  have him : ∑ x, (X x).im = m.im * Fintype.card M := by
    rw [hm, Complex.div_im]; simp [Complex.im_sum, Complex.normSq_natCast]; field_simp
  have vre : ∑ x, ((X x).re - m.re) ^ 2 ≤ ∑ x, (X x).re ^ 2 := by
    have : ∑ x, ((X x).re - m.re) ^ 2 = ∑ x, (X x).re ^ 2 - Fintype.card M * m.re ^ 2 := by
      simp only [sub_sq, sum_add_distrib, sum_sub_distrib, ← sum_mul, ← mul_sum, hre, sum_const,
        card_univ, nsmul_eq_mul]
      ring
    rw [this]; nlinarith [sq_nonneg m.re]
  have vim : ∑ x, ((X x).im - m.im) ^ 2 ≤ ∑ x, (X x).im ^ 2 := by
    have : ∑ x, ((X x).im - m.im) ^ 2 = ∑ x, (X x).im ^ 2 - Fintype.card M * m.im ^ 2 := by
      simp only [sub_sq, sum_add_distrib, sum_sub_distrib, ← sum_mul, ← mul_sum, him, sum_const,
        card_univ, nsmul_eq_mul]
      ring
    rw [this]; nlinarith [sq_nonneg m.im]
  have e1 : (N : ℝ) * ∑ x : M, (1 / (Fintype.card M : ℝ) * (((X x).re - m.re) / N) ^ 2 +
      1 / (Fintype.card M : ℝ) * (((X x).im - m.im) / N) ^ 2) =
      (∑ x, ((X x).re - m.re) ^ 2 + ∑ x, ((X x).im - m.im) ^ 2) / Fintype.card M / N := by
    rw [mul_sum, add_div, add_div, sum_div, sum_div, sum_div, sum_div, ← sum_add_distrib]
    refine sum_congr rfl fun x _ => ?_
    field_simp
    try ring
  have e2 : ∑ m, Complex.normSq (X m) = ∑ x, (X x).re ^ 2 + ∑ x, (X x).im ^ 2 := by
    rw [← sum_add_distrib]; refine sum_congr rfl fun x _ => ?_; rw [Complex.normSq_apply]; ring
  rw [← sum_add_distrib, e1, e2]
  refine div_le_div_of_nonneg_right (div_le_div_of_nonneg_right ?_ hL.le) hNr.le
  linarith

end SS.Fast.Checksum

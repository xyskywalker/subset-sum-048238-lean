import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.NumberTheory.LegendreSymbol.AddCharacter
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# The Fourier identity of the modular checksum

`V_ρ = Σ_{I : Σ_I b = ρ} e(Σ_I φ) = (1/P) Σ_k e(-kρ) ∏_i (1 + e(φ_i + k b_i))`, and `|1 + e(x)|² = (2cos(πx/P))²`.
-/

open Finset Complex

namespace SS.Fast.Checksum

variable {P : ℕ} [NeZero P]

/-- `e(x) = exp(2πi x/P)`. -/
noncomputable def ee (x : ZMod P) : ℂ := ZMod.stdAddChar (N := P) x

theorem ee_add (x y : ZMod P) : ee (x + y) = ee x * ee y := AddChar.map_add_eq_mul _ _ _

theorem ee_zero : ee (0 : ZMod P) = 1 := AddChar.map_zero_eq_one _

theorem ee_sum {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → ZMod P) :
    ee (∑ i ∈ s, f i) = ∏ i ∈ s, ee (f i) := by
  induction s using Finset.induction_on with
  | empty => simp [ee_zero]
  | insert a s ha ih => rw [sum_insert ha, prod_insert ha, ee_add, ih]

theorem sum_ee_mul (c : ZMod P) : ∑ k : ZMod P, ee (k * c) = if c = 0 then (P : ℂ) else 0 := by
  have := AddChar.sum_mulShift (ψ := ZMod.stdAddChar (N := P)) c (ZMod.isPrimitive_stdAddChar P)
  rw [ZMod.card] at this
  simp only [ee]; rw [this]; split_ifs <;> simp

/-- The checksum: the phase sum over the subsets with sum `ρ`. -/
noncomputable def Vc {ι : Type*} [Fintype ι] [DecidableEq ι] (b φ : ι → ZMod P) (ρ : ZMod P) : ℂ :=
  ∑ I : Finset ι, if ∑ i ∈ I, b i = ρ then ee (∑ i ∈ I, φ i) else 0

/-- The Fourier coefficient `J_ρ(k)`. -/
noncomputable def Jc {ι : Type*} [Fintype ι] [DecidableEq ι] (b φ : ι → ZMod P) (ρ k : ZMod P) : ℂ :=
  ee (-(k * ρ)) * ∏ i, (1 + ee (φ i + k * b i))

theorem fourier {ι : Type*} [Fintype ι] [DecidableEq ι] (b φ : ι → ZMod P) (ρ : ZMod P) :
    Vc b φ ρ = (∑ k : ZMod P, Jc b φ ρ k) / P := by
  have hP : (P : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne P)
  have e1 : ∀ k : ZMod P, Jc b φ ρ k =
      ∑ I : Finset ι, ee (∑ i ∈ I, φ i) * ee (k * (∑ i ∈ I, b i - ρ)) := by
    intro k
    rw [Jc, prod_one_add, powerset_univ, mul_sum]
    refine sum_congr rfl fun I _ => ?_
    rw [← ee_sum, ← ee_add, ← ee_add]
    congr 1
    rw [sum_add_distrib, mul_sub, mul_sum]; ring
  simp_rw [e1]
  rw [sum_comm, sum_div, Vc]
  refine sum_congr rfl fun I _ => ?_
  rw [← mul_sum, sum_ee_mul]
  by_cases h : ∑ i ∈ I, b i = ρ
  · rw [if_pos h, if_pos (sub_eq_zero.2 h)]; field_simp
  · rw [if_neg h, if_neg (fun h' => h (sub_eq_zero.1 h'))]; simp

/-- `|1 + e(x)|² = (2 cos(π x/P))²`. -/
theorem normSq_one_add_ee (x : ZMod P) :
    Complex.normSq (1 + ee x) = (2 * Real.cos (Real.pi * x.val / P)) ^ 2 := by
  set θ : ℝ := Real.pi * x.val / P
  have h : ee x = Complex.exp (((2 * θ : ℝ) : ℂ) * I) := by
    rw [ee, ZMod.stdAddChar_apply, ZMod.toCircle_apply]
    congr 1; simp only [θ]; push_cast; ring
  rw [h, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Complex.normSq_apply]
  simp only [Complex.add_re, Complex.one_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
    Complex.ofReal_im, Complex.I_im, Complex.add_im, Complex.one_im, Complex.mul_im]
  rw [Real.cos_two_mul, Real.sin_two_mul]
  have := Real.sin_sq_add_cos_sq θ
  ring_nf
  nlinarith [this]

end SS.Fast.Checksum

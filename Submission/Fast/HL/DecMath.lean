import Submission.Fast.Det.OutBase
import Submission.Fast.Assembly.Logic

/-!
# A concrete decision rule

`decR P φ z A` rounds `z` and each `e(∑_{i∈I} φ i)` (`I ∈ A`) to `F = 2k+12` fractional bits,
with `k = size (|A|+2)` and `L = k+6` angle bits, and compares the squared norm of the difference
with `1/4`. `decR_spec : DecSpec (decR P)`.
-/

open Finset SS.Fast.Det SS.Fast.Checksum

namespace SS.Fast.Impl.HL

variable {n : ℕ}

/-- Precision exponent. -/
def dK (m : ℕ) : ℕ := Nat.log 2 (m + 2) + 1
def dcF (m : ℕ) : ℕ := 2 * dK m + 12
def dL (m : ℕ) : ℕ := dK m + 6

/-- The rounded `2^F z`. -/
noncomputable def zR (F : ℕ) (z : ℂ) : ℤ × ℤ := (⌊z.re * 2 ^ F⌋, ⌊z.im * 2 ^ F⌋)

/-- The rounded sum `2^F ∑ e(..)`. -/
def sR (P F L : ℕ) (φ : Fin n → ZMod P) (A : Finset (Finset (Fin n))) : ℤ × ℤ :=
  ∑ I ∈ A, eeA F L P (∑ i ∈ I, φ i).val

/-- The threshold test on an integer pair. -/
def bigT (F : ℕ) (D : ℤ × ℤ) : Bool := decide ((2 : ℤ) ^ (2 * F) ≤ 4 * (D.1 ^ 2 + D.2 ^ 2))

/-- The decision rule. -/
noncomputable def decR (P : ℕ) (φ : Fin n → ZMod P) (z : ℂ) (A : Finset (Finset (Fin n))) : Bool :=
  bigT (dcF A.card) (zR (dcF A.card) z - sR P (dcF A.card) (dL A.card) φ A)

theorem toC_sub (F : ℕ) (u v : ℤ × ℤ) : toC F (u - v) = toC F u - toC F v := by
  apply Complex.ext <;> simp [toC] <;> ring

theorem toC_norm_sq (F : ℕ) (D : ℤ × ℤ) :
    ‖toC F D‖ ^ 2 = ((D.1 : ℝ) ^ 2 + (D.2 : ℝ) ^ 2) / (2 : ℝ) ^ (2 * F) := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [toC]
  rw [pow_mul']
  field_simp

theorem zR_err (F : ℕ) (z : ℂ) : ‖toC F (zR F z) - z‖ ≤ 2 / 2 ^ F := by
  refine (toC_sub_norm F _ z).trans ?_
  have hp : (0 : ℝ) < 2 ^ F := by positivity
  apply div_le_div_of_nonneg_right _ hp.le
  simp only [zR]
  have h1 : |(⌊z.re * 2 ^ F⌋ : ℝ) - 2 ^ F * z.re| ≤ 1 := by
    rw [abs_le]; constructor
    · have := Int.sub_one_lt_floor (z.re * 2 ^ F); linarith
    · have := Int.floor_le (z.re * 2 ^ F); linarith
  have h2 : |(⌊z.im * 2 ^ F⌋ : ℝ) - 2 ^ F * z.im| ≤ 1 := by
    rw [abs_le]; constructor
    · have := Int.sub_one_lt_floor (z.im * 2 ^ F); linarith
    · have := Int.floor_le (z.im * 2 ^ F); linarith
  linarith

theorem dK_lt (m : ℕ) : m + 2 < 2 ^ dK m := Nat.lt_pow_succ_log_self (by norm_num) _

theorem dL_le (m : ℕ) : 30 * dL m ≤ 2 ^ dcF m := by
  have h1 := dK_lt m
  have h2 : dK m < 2 ^ dK m := Nat.lt_two_pow_self
  have h3 : 2 ^ dcF m = 4096 * (2 ^ dK m) ^ 2 := by
    simp only [dcF]; ring
  rw [h3]; simp only [dL]
  have : 1 ≤ 2 ^ dK m := Nat.one_le_two_pow
  nlinarith

/-- The total rounding error is below `1/5`. -/
theorem err_small (m : ℕ) :
    2 / (2 : ℝ) ^ dcF m + m * (30 * dL m / 2 ^ dcF m + 7 / 2 ^ dL m) ≤ 1 / 5 := by
  set K : ℝ := 2 ^ dK m with hK
  have h1 : (m : ℝ) + 2 < K := by rw [hK]; exact_mod_cast dK_lt m
  have h2 : (dK m : ℝ) < K := by rw [hK]; exact_mod_cast (Nat.lt_two_pow_self (n := dK m))
  have hF : (2 : ℝ) ^ dcF m = 4096 * K ^ 2 := by
    rw [hK]; simp only [dcF]; ring
  have hL : (2 : ℝ) ^ dL m = 64 * K := by
    rw [hK]; simp only [dL]; ring
  have hLc : ((dL m : ℕ) : ℝ) = dK m + 6 := by simp [dL]
  rw [hF, hL, hLc]
  have hK1 : 2 < K := by linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hk0 : (0 : ℝ) ≤ dK m := Nat.cast_nonneg _
  have hKp : 0 < K := by linarith
  rw [div_add_div _ _ (by positivity) (by positivity), mul_div_assoc', div_add_div _ _ (by positivity)
    (by positivity), div_le_div_iff₀ (by positivity) (by norm_num)]
  have e1 : (m : ℝ) * (dK m + 6) ≤ K * (7 * K) := by
    apply mul_le_mul (by linarith) (by linarith) (by positivity) hKp.le
  have e2 : (m : ℝ) ≤ K := by linarith
  nlinarith [mul_pos hKp hKp, mul_pos (mul_pos hKp hKp) hKp, mul_le_mul_of_nonneg_left e1 hKp.le,
    mul_le_mul_of_nonneg_left e2 (by positivity : (0 : ℝ) ≤ K ^ 3 * 64 * 4096)]

theorem sR_err {P : ℕ} [NeZero P] (F L : ℕ) (hF : 8 ≤ F) (hL : 30 * L ≤ 2 ^ F) (φ : Fin n → ZMod P)
    (A : Finset (Finset (Fin n))) :
    ‖toC F (sR P F L φ A) - ∑ I ∈ A, ee (∑ i ∈ I, φ i)‖ ≤ A.card * (30 * L / 2 ^ F + 7 / 2 ^ L) := by
  simp only [sR]
  rw [toC_sum, ← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  rw [← nsmul_eq_mul, ← Finset.sum_const]
  apply Finset.sum_le_sum
  intro I _
  rw [ee_eq_cis1]
  exact eeA_err F L P _ hF hL (Nat.pos_of_ne_zero (NeZero.ne P))

theorem decR_spec (P : ℕ) [NeZero P] : DecSpec (n := n) (decR P) := by
  intro φ z A
  set m := A.card
  set F := dcF m
  set L := dL m
  set S := ∑ I ∈ A, ee (∑ i ∈ I, φ i)
  set D := zR F z - sR P F L φ A
  have hF8 : 8 ≤ F := by simp [F, dcF]
  have herr : ‖toC F D - (z - S)‖ ≤ 1 / 5 := by
    have e : toC F D - (z - S) = (toC F (zR F z) - z) - (toC F (sR P F L φ A) - S) := by
      simp only [D, toC_sub]; ring
    rw [e]
    refine (norm_sub_le _ _).trans ?_
    have := zR_err F z
    have := sR_err F L hF8 (dL_le m) φ A
    have := err_small m
    linarith
  have hT : decR P φ z A = bigT F D := rfl
  have key : bigT F D = true ↔ 1 / 4 ≤ ‖toC F D‖ ^ 2 := by
    rw [toC_norm_sq, le_div_iff₀ (by positivity)]
    simp only [bigT, decide_eq_true_iff]
    constructor
    · intro h
      have : ((2 : ℤ) ^ (2 * F) : ℝ) ≤ ((4 * (D.1 ^ 2 + D.2 ^ 2) : ℤ) : ℝ) := by exact_mod_cast h
      push_cast at this; linarith
    · intro h
      have : ((2 : ℤ) ^ (2 * F) : ℝ) ≤ ((4 * (D.1 ^ 2 + D.2 ^ 2) : ℤ) : ℝ) := by push_cast; linarith
      exact_mod_cast this
  have tri := norm_sub_norm_le (toC F D) (z - S)
  have tri2 := norm_sub_norm_le (z - S) (toC F D)
  rw [norm_sub_rev (z - S)] at tri2
  constructor
  · intro h
    rw [hT, key]
    have : 1 / 2 ≤ ‖toC F D‖ := by linarith
    nlinarith
  · intro h
    rw [hT]
    by_contra hb
    rw [Bool.not_eq_false, key] at hb
    have h0 : 0 ≤ ‖toC F D‖ := norm_nonneg _
    have : ‖toC F D‖ < 1 / 2 := by linarith
    nlinarith

end SS.Fast.Impl.HL

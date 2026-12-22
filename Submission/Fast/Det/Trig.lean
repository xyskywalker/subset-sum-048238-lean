import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Analysis.Real.Sqrt

/-!
# Fixed-point cosine and sine of `π / 2^(j+1)` by half angles

`hv F j` is a pair of integers `(c, s)` with `c ≈ 2^F cos(π/2^(j+1))` and `s ≈ 2^F sin(π/2^(j+1))`, built from
`(0, 2^F)` by the half-angle steps `c' = ⌊√((2^F + c) 2^(F-1))⌋`, `s' = ⌊s 2^(F-1) / c'⌋`. No `π` is computed.
`hv_err`: for `F ≥ 8` the errors are at most `2` and `12` units.
-/

open Real

namespace SS.Fast.Det

/-- One half-angle step on fixed-point integers. -/
def halfC (F : ℕ) (z : ℤ × ℤ) : ℤ × ℤ :=
  let c' : ℤ := (Nat.sqrt ((2 ^ F + z.1) * 2 ^ (F - 1)).toNat : ℕ)
  (c', z.2 * 2 ^ (F - 1) / c')

/-- `hv F j ≈ 2^F (cos, sin)(π / 2^(j+1))`. -/
def hv (F : ℕ) : ℕ → ℤ × ℤ
  | 0 => (0, 2 ^ F)
  | j + 1 => halfC F (hv F j)

theorem floor_div_err (a b : ℤ) (hb : 0 < b) :
    |((a / b : ℤ) : ℝ) - (a : ℝ) / b| ≤ 1 := by
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  have h1 : (a / b) * b ≤ a := Int.ediv_mul_le a hb.ne'
  have h2 : a < (a / b + 1) * b := by
    have := Int.lt_ediv_add_one_mul_self a hb; linarith
  have h1' : ((a / b : ℤ) : ℝ) * b ≤ a := by exact_mod_cast h1
  have h2' : (a : ℝ) < ((a / b : ℤ) + 1) * b := by exact_mod_cast h2
  have e1 : ((a / b : ℤ) : ℝ) ≤ a / b := by rw [le_div_iff₀ hb']; exact h1'
  have e2 : (a : ℝ) / b < (a / b : ℤ) + 1 := by rw [div_lt_iff₀ hb']; exact h2'
  rw [abs_le]; constructor <;> linarith

set_option maxHeartbeats 1000000 in
/-- The half-angle step keeps the error bounds. -/
theorem halfC_err (F : ℕ) (hF : 8 ≤ F) (θ : ℝ) (h0 : 0 ≤ θ) (h1 : θ ≤ π / 2) (z : ℤ × ℤ)
    (hc : |(z.1 : ℝ) - 2 ^ F * cos θ| ≤ 2) (hs : |(z.2 : ℝ) - 2 ^ F * sin θ| ≤ 12) :
    |((halfC F z).1 : ℝ) - 2 ^ F * cos (θ / 2)| ≤ 2 ∧
      |((halfC F z).2 : ℝ) - 2 ^ F * sin (θ / 2)| ≤ 12 := by
  set K : ℝ := 2 ^ F with hK
  have hK256 : (256 : ℝ) ≤ K := by
    rw [hK]; calc (256 : ℝ) = 2 ^ 8 := by norm_num
      _ ≤ 2 ^ F := pow_le_pow_right₀ (by norm_num) hF
  have hcos0 : 0 ≤ cos θ := cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith [pi_pos]) h1
  have hcos1 : cos θ ≤ 1 := cos_le_one θ
  have hsin1 : |sin θ| ≤ 1 := abs_sin_le_one θ
  -- the true values
  have hhalf : cos (θ / 2) = √((1 + cos θ) / 2) := cos_half (by linarith [pi_pos]) (by linarith [pi_pos])
  set Xs : ℝ := (K + K * cos θ) * K / 2 with hXs
  have hCs : K * cos (θ / 2) = √Xs := by
    rw [hhalf, hXs]
    have : (K + K * cos θ) * K / 2 = K ^ 2 * ((1 + cos θ) / 2) := by ring
    rw [this, sqrt_mul (by positivity), sqrt_sq (by positivity)]
  have hXs_lo : 0.49 * K ^ 2 ≤ Xs := by rw [hXs]; nlinarith
  have hsXs : 0.7 * K ≤ √Xs := le_sqrt_of_sq_le (by nlinarith)
  -- the computed value
  have hz1 : -2 ≤ (z.1 : ℝ) := by
    have := (abs_le.mp hc).1; nlinarith
  set X : ℤ := (2 ^ F + z.1) * 2 ^ (F - 1) with hX
  have hK2 : ((2 ^ (F - 1) : ℤ) : ℝ) = K / 2 := by
    rw [hK]; push_cast
    have : F = (F - 1) + 1 := by omega
    conv_rhs => rw [this, pow_succ]
    ring
  have hXr : (X : ℝ) = (K + z.1) * (K / 2) := by
    rw [hX]; push_cast; rw [← hK2]; push_cast; rw [hK]
  have hX0 : 0 ≤ X := by
    have : (0 : ℝ) ≤ X := by rw [hXr]; nlinarith
    exact_mod_cast this
  have hXn : ((X.toNat : ℕ) : ℝ) = X := by
    have : ((X.toNat : ℕ) : ℤ) = X := Int.toNat_of_nonneg hX0
    exact_mod_cast this
  have hXlo : 0.49 * K ^ 2 ≤ (X : ℝ) := by rw [hXr]; nlinarith
  have hsX : 0.7 * K ≤ √(X : ℝ) := le_sqrt_of_sq_le (by nlinarith)
  have hdiff : |(X : ℝ) - Xs| ≤ K := by
    rw [hXr, hXs]
    have : (K + z.1) * (K / 2) - (K + K * cos θ) * K / 2 = (z.1 - K * cos θ) * (K / 2) := by ring
    rw [this, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < K / 2)]
    nlinarith
  have hsq : |√(X : ℝ) - √Xs| ≤ 0.72 := by
    have hp : 0 < √(X : ℝ) + √Xs := by nlinarith
    have hm : (√(X : ℝ) - √Xs) * (√(X : ℝ) + √Xs) = (X : ℝ) - Xs := by
      have h1 := sq_sqrt (show (0 : ℝ) ≤ X by nlinarith)
      have h2 := sq_sqrt (show (0 : ℝ) ≤ Xs by nlinarith)
      nlinarith
    have : |(√(X : ℝ) - √Xs) * (√(X : ℝ) + √Xs)| ≤ K := by rw [hm]; exact hdiff
    rw [abs_mul, abs_of_pos hp] at this
    by_contra hcon
    push_neg at hcon
    nlinarith
  -- the integer square root
  set c' : ℕ := Nat.sqrt X.toNat with hc'
  have hc'1 : (c' : ℝ) ≤ √(X : ℝ) := by rw [← hXn]; exact nat_sqrt_le_real_sqrt
  have hc'2 : √(X : ℝ) ≤ c' + 1 := by rw [← hXn]; exact real_sqrt_le_nat_sqrt_succ
  have hcerr : |(c' : ℝ) - K * cos (θ / 2)| ≤ 2 := by
    rw [hCs, abs_le]; rw [abs_le] at hsq; constructor <;> linarith [hsq.1, hsq.2]
  have hfst : (halfC F z).1 = (c' : ℤ) := rfl
  have hsnd : (halfC F z).2 = z.2 * 2 ^ (F - 1) / (c' : ℤ) := rfl
  refine ⟨by rw [hfst]; push_cast; exact hcerr, ?_⟩
  -- the sine
  have hc'lo : 0.69 * K ≤ (c' : ℝ) := by
    have := (abs_le.mp hcerr).1; rw [hCs] at this; linarith
  have hc'pos : (0 : ℤ) < c' := by
    have : (0 : ℝ) < c' := by linarith
    exact_mod_cast this
  have hC'lo : 0.7 * K ≤ K * cos (θ / 2) := by rw [hCs]; exact hsXs
  have hsin2 : K * sin θ = 2 * (K * sin (θ / 2)) * (K * cos (θ / 2)) / K := by
    have : sin θ = 2 * sin (θ / 2) * cos (θ / 2) := by rw [← sin_two_mul]; ring_nf
    rw [this]; field_simp
  set C' := K * cos (θ / 2) with hC'
  set S := K * sin θ with hS
  have hC'ne : C' ≠ 0 := by linarith
  have hS' : K * sin (θ / 2) = S * (K / 2) / C' := by
    rw [hsin2]; field_simp
  have hSb : |S| ≤ K := by rw [hS, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < K)]; nlinarith
  have hfl := floor_div_err (z.2 * 2 ^ (F - 1)) (c' : ℤ) hc'pos
  rw [hsnd, hS']
  rw [Int.cast_mul, hK2] at hfl
  push_cast at hfl
  have hcpos : (0 : ℝ) < c' := by nlinarith
  have hC'pos : (0 : ℝ) < C' := by nlinarith
  have key : |(z.2 : ℝ) * (K / 2) / c' - S * (K / 2) / C'| ≤ 10.77 := by
    have e : (z.2 : ℝ) * (K / 2) / c' - S * (K / 2) / C' =
        (z.2 - S) * (K / 2) / c' + S * (K / 2) * (C' - c') / (c' * C') := by
      field_simp; ring
    rw [e]
    have t1 : |(z.2 - S) * (K / 2) / c'| ≤ 8.7 := by
      rw [abs_div, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < K / 2), abs_of_pos hcpos,
        div_le_iff₀ hcpos]
      nlinarith [abs_nonneg ((z.2 : ℝ) - S)]
    have t2 : |S * (K / 2) * (C' - c') / (c' * C')| ≤ 2.07 := by
      rw [abs_div, abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < K / 2),
        abs_of_pos (mul_pos hcpos hC'pos), div_le_iff₀ (mul_pos hcpos hC'pos)]
      have hd : |C' - c'| ≤ 2 := by rw [abs_sub_comm]; exact hcerr
      have : |S| * (K / 2) * |C' - c'| ≤ K * (K / 2) * 2 := by
        apply mul_le_mul (mul_le_mul_of_nonneg_right hSb (by positivity)) hd (abs_nonneg _) (by positivity)
      nlinarith
    calc _ ≤ |(z.2 - S) * (K / 2) / c'| + |S * (K / 2) * (C' - c') / (c' * C')| := abs_add_le _ _
      _ ≤ 8.7 + 2.07 := add_le_add t1 t2
      _ = 10.77 := by norm_num
  calc _ = |(((z.2 * 2 ^ (F - 1) / (c' : ℤ) : ℤ) : ℝ) - (z.2 : ℝ) * (K / 2) / c') +
        ((z.2 : ℝ) * (K / 2) / c' - S * (K / 2) / C')| := by ring_nf
    _ ≤ _ := abs_add_le _ _
    _ ≤ 1 + 10.77 := add_le_add hfl key
    _ ≤ 12 := by norm_num

theorem hv_err (F : ℕ) (hF : 8 ≤ F) (j : ℕ) :
    |((hv F j).1 : ℝ) - 2 ^ F * cos (π / 2 ^ (j + 1))| ≤ 2 ∧
      |((hv F j).2 : ℝ) - 2 ^ F * sin (π / 2 ^ (j + 1))| ≤ 12 := by
  induction j with
  | zero => simp [hv]
  | succ j ih =>
    have hθ0 : 0 ≤ π / 2 ^ (j + 1) := by positivity
    have hθ1 : π / 2 ^ (j + 1) ≤ π / 2 := by
      apply div_le_div_of_nonneg_left pi_pos.le (by norm_num)
      calc (2 : ℝ) = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ (j + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
    have := halfC_err F hF _ hθ0 hθ1 (hv F j) ih.1 ih.2
    have e : π / 2 ^ (j + 1) / 2 = π / 2 ^ (j + 1 + 1) := by rw [pow_succ]; ring
    rw [e] at this
    exact this

end SS.Fast.Det

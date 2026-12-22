import Submission.Fast.Det.Cexp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Algebra.Order.Round

/-!
# Pure-mod-P 16th-Root Phase Recovery (`Harmonic/PhaseRec.lean`)

Recovers an exact index `l ∈ {0, ..., P - 1}` from `R + 1` noisy bucket evaluations
- `U 0 = H * e(c₀ l / P) + E 0`,
- `U r = H * e((c₀ + 2^(r - 1)) l / P) + E r` (`1 ≤ r ≤ R`),

where `‖H‖ ≥ B > 0`, `‖E r‖ ≤ B / 20`, and `2^R ≥ P`, using ONLY:
1. A fixed 16-entry table `w16 : Fin 16 → ℂ` approximating `e(k / 16)` to error `≤ 1 / 100`,
2. Squared-norm minimization over 16 candidates at `r = 1` and 9 non-negative candidates
   `t ∈ {0, ..., 8}` (`s = t - 4 ∈ {-4, ..., 4}`) at each step `r = 2, ..., R`,
3. Exact integer rounding `((P * q_R + 2^(R + 2)) / 2^(R + 3)) % P = l`.

Zero `atan2`, zero per-step `expC`, zero negative integers in Word-RAM!
-/

open Real Complex Finset

namespace SS.Fast.Harmonic

open SS.Fast.Det

/-! ## 1. Circle Distance and Elementary Chord Bounds -/

/-- Distance from `x : ℝ` to the nearest integer: `‖x‖_{ℝ/ℤ} = |x - round x| ∈ [0, 1/2]`. -/
noncomputable def cdist (x : ℝ) : ℝ := |x - (round x : ℝ)|

theorem cdist_nonneg (x : ℝ) : 0 ≤ cdist x := abs_nonneg _

theorem cdist_le_half (x : ℝ) : cdist x ≤ 1 / 2 := abs_sub_round x

theorem cdist_le_abs_sub_int (x : ℝ) (k : ℤ) : cdist x ≤ |x - (k : ℝ)| := by
  unfold cdist
  by_cases h : k = round x
  · subst h; exact le_rfl
  · have hge1 : (1 : ℝ) ≤ |(round x : ℝ) - (k : ℝ)| := by
      have h1 : (1 : ℤ) ≤ |round x - k| := by
        rcases lt_or_gt_of_ne h with hlt | hgt
        · rw [abs_of_pos (by omega)]; omega
        · rw [abs_of_neg (by omega)]; omega
      have h2 : (1 : ℝ) ≤ ((|round x - k| : ℤ) : ℝ) := by exact_mod_cast h1
      simpa using h2
    have htri : |(round x : ℝ) - (k : ℝ)| ≤ |x - (round x : ℝ)| + |x - (k : ℝ)| := by
      have : (round x : ℝ) - (k : ℝ) = (x - (k : ℝ)) - (x - (round x : ℝ)) := by ring
      rw [this]; linarith [abs_sub (x - (k : ℝ)) (x - (round x : ℝ))]
    linarith [abs_sub_round x]

theorem cdist_add_int (x : ℝ) (k : ℤ) : cdist (x + (k : ℝ)) = cdist x := by
  unfold cdist
  rw [round_add_intCast, Int.cast_add]; ring_nf

theorem cdist_sub_int (x : ℝ) (k : ℤ) : cdist (x - (k : ℝ)) = cdist x := by
  have := cdist_add_int x (-k); simpa [sub_eq_add_neg] using this

theorem cdist_neg (x : ℝ) : cdist (-x) = cdist x := by
  apply le_antisymm
  · calc cdist (-x) ≤ |-x - ((-round x : ℤ) : ℝ)| := cdist_le_abs_sub_int _ _
      _ = |-(x - (round x : ℝ))| := by push_cast; ring_nf
      _ = cdist x := abs_neg _
  · calc cdist x ≤ |x - ((-round (-x) : ℤ) : ℝ)| := cdist_le_abs_sub_int _ _
      _ = |-(-x - (round (-x) : ℝ))| := by push_cast; ring_nf
      _ = cdist (-x) := abs_neg _

theorem cdist_eq_abs_of_lt_half {x : ℝ} (hx : |x| < 1 / 2) : cdist x = |x| := by
  have hr : round x = 0 := by
    rw [round_eq_zero_iff]
    exact ⟨(abs_lt.mp hx).1.le, (abs_lt.mp hx).2⟩
  unfold cdist; rw [hr]; simp

theorem cis1_int (k : ℤ) : cis1 (k : ℝ) = 1 := by
  rw [cis1_eq, show 2 * π * (k : ℝ) = (k : ℝ) * (2 * π) by ring,
    Real.cos_int_mul_two_pi,
    show (k : ℝ) * (2 * π) = ((2 * k : ℤ) : ℝ) * π by push_cast; ring,
    Real.sin_int_mul_pi]; simp

theorem cis1_add_int (x : ℝ) (k : ℤ) : cis1 (x + (k : ℝ)) = cis1 x := by
  rw [cis1_add, cis1_int, mul_one]

theorem cis1_sub_int (x : ℝ) (k : ℤ) : cis1 (x - (k : ℝ)) = cis1 x := by
  have := cis1_add_int x (-k); simpa [sub_eq_add_neg] using this

theorem norm_cis1_sub_one_eq (u : ℝ) : ‖cis1 u - 1‖ = 2 * |Real.sin (π * u)| := by
  have h1 : cis1 u - 1 = cis1 (u / 2) * (cis1 (u / 2) - cis1 (-(u / 2))) := by
    rw [mul_sub, ← cis1_add, ← cis1_add]
    have ha : u / 2 + u / 2 = u := by ring
    have hb : u / 2 + -(u / 2) = 0 := by ring
    rw [ha, hb, show (0 : ℝ) = ((0 : ℤ) : ℝ) by simp, cis1_int]
  have h2 : cis1 (u / 2) - cis1 (-(u / 2)) = ((2 * Real.sin (π * u) : ℝ) : ℂ) * I := by
    rw [cis1_eq, cis1_eq]
    have hmul : 2 * π * (u / 2) = π * u := by ring
    have hmul' : 2 * π * -(u / 2) = -(π * u) := by ring
    rw [hmul, hmul', Real.cos_neg, Real.sin_neg]
    push_cast; ring
  rw [h1, h2, norm_mul, norm_cis1, one_mul, norm_mul, Complex.norm_I, mul_one,
    Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]

/-- Upper chord bound: `‖cis1 a - cis1 b‖ ≤ 2π · ‖a - b‖_{ℝ/ℤ}`. -/
theorem norm_cis1_sub_le_cdist (a b : ℝ) : ‖cis1 a - cis1 b‖ ≤ 2 * π * cdist (a - b) := by
  have h1 : cis1 a - cis1 b = cis1 b * (cis1 (a - b - (round (a - b) : ℝ)) - 1) := by
    rw [cis1_sub_int, mul_sub, mul_one, ← cis1_add]; congr 2; ring
  rw [h1, norm_mul, norm_cis1, one_mul]
  have h0 : cis1 0 = 1 := by simpa using cis1_int 0
  rw [← h0]
  simpa [cdist, sub_zero] using cis1_sub_le (a - b - (round (a - b) : ℝ)) 0

/-- Elementary linear lower chord bound: `4 · ‖a - b‖_{ℝ/ℤ} ≤ ‖cis1 a - cis1 b‖`. -/
theorem four_mul_cdist_le_norm_cis1_sub (a b : ℝ) : 4 * cdist (a - b) ≤ ‖cis1 a - cis1 b‖ := by
  set u := a - b - (round (a - b) : ℝ)
  have hu_abs : |u| = cdist (a - b) := rfl
  have hu_le : |u| ≤ 1 / 2 := cdist_le_half (a - b)
  have h1 : cis1 a - cis1 b = cis1 b * (cis1 u - 1) := by
    rw [show cis1 u = cis1 (a - b) from cis1_sub_int _ _, mul_sub, mul_one, ← cis1_add]; congr 2; ring
  rw [h1, norm_mul, norm_cis1, one_mul, norm_cis1_sub_one_eq]
  have hsin_abs : |Real.sin (π * u)| = Real.sin (π * |u|) := by
    rcases le_total 0 u with hu | hu
    · rw [abs_of_nonneg hu, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by positivity)
        (by nlinarith [Real.pi_pos, abs_of_nonneg hu]))]
    · have hnn : 0 ≤ Real.sin (π * (-u)) :=
        Real.sin_nonneg_of_nonneg_of_le_pi (by nlinarith [Real.pi_pos])
          (by nlinarith [Real.pi_pos, abs_of_nonpos hu])
      have hneg : Real.sin (π * u) = -Real.sin (π * (-u)) := by
        rw [show π * u = -(π * (-u)) by ring, Real.sin_neg]
      rw [abs_of_nonpos hu, hneg, abs_neg, abs_of_nonneg hnn]
  rw [hsin_abs]
  have hlin := Real.mul_le_sin (by positivity : (0 : ℝ) ≤ π * |u|)
    (by nlinarith [Real.pi_pos])
  have hpi : (π : ℝ) ≠ 0 := Real.pi_pos.ne'
  have h4 : 4 * |u| = 2 * ((2 / π) * (π * |u|)) := by field_simp [hpi]; ring
  rw [← hu_abs, h4]
  linarith

/-! ## 2. Core Single-Step Discrimination Lemma -/

/-- If `U₀ ≈ H`, `U₁ ≈ e(α) H` within `‖H‖ / 20`, and `w₁, w₂` approximate `e(θ₁), e(θ₂)`
within `1 / 100` where `‖α - θ₁‖_{ℝ/ℤ} ≤ 1 / 32` and `‖α - θ₂‖_{ℝ/ℤ} ≥ 1 / 8`, then
`‖U₁ - w₁ U₀‖ < ‖U₁ - w₂ U₀‖` strictly (and hence their squared norms satisfy `<`). -/
theorem phase_step_strict {H U0 U1 w1 w2 : ℂ} {α θ1 θ2 : ℝ}
    (hH : 0 < ‖H‖)
    (hE0 : ‖U0 - H‖ ≤ ‖H‖ / 20) (hE1 : ‖U1 - cis1 α * H‖ ≤ ‖H‖ / 20)
    (hw1 : ‖w1 - cis1 θ1‖ ≤ 1 / 100) (hw2 : ‖w2 - cis1 θ2‖ ≤ 1 / 100)
    (hgood : cdist (α - θ1) ≤ 1 / 32) (hbad : 1 / 8 ≤ cdist (α - θ2)) :
    ‖U1 - w1 * U0‖ ^ 2 < ‖U1 - w2 * U0‖ ^ 2 := by
  set M := ‖H‖
  have hU0_lo : 19 / 20 * M ≤ ‖U0‖ := by
    have := norm_sub_norm_le H U0
    rw [norm_sub_rev] at this
    linarith
  have hU0_hi : ‖U0‖ ≤ 21 / 20 * M := by
    have := norm_add_le (U0 - H) H
    simpa [sub_add_cancel] using this.trans (by linarith)
  have hres : ‖U1 - cis1 α * U0‖ ≤ M / 10 := by
    have heq : U1 - cis1 α * U0 = (U1 - cis1 α * H) - cis1 α * (U0 - H) := by ring
    rw [heq]
    calc ‖(U1 - cis1 α * H) - cis1 α * (U0 - H)‖
        ≤ ‖U1 - cis1 α * H‖ + ‖cis1 α * (U0 - H)‖ := norm_sub_le _ _
      _ = ‖U1 - cis1 α * H‖ + ‖U0 - H‖ := by rw [norm_mul, norm_cis1, one_mul]
      _ ≤ M / 20 + M / 20 := add_le_add hE1 hE0
      _ = M / 10 := by ring
  have hpi : π < 3.15 := Real.pi_lt_d2
  have hgood_bd : ‖U1 - w1 * U0‖ ≤ 32 / 100 * M := by
    have heq : U1 - w1 * U0 = (U1 - cis1 α * U0) + (cis1 α - cis1 θ1) * U0 - (w1 - cis1 θ1) * U0 := by ring
    rw [heq]
    have htri : ‖(U1 - cis1 α * U0) + (cis1 α - cis1 θ1) * U0 - (w1 - cis1 θ1) * U0‖ ≤
        ‖U1 - cis1 α * U0‖ + ‖cis1 α - cis1 θ1‖ * ‖U0‖ + ‖w1 - cis1 θ1‖ * ‖U0‖ := by
      have h1 := norm_sub_le ((U1 - cis1 α * U0) + (cis1 α - cis1 θ1) * U0) ((w1 - cis1 θ1) * U0)
      have h2 := norm_add_le (U1 - cis1 α * U0) ((cis1 α - cis1 θ1) * U0)
      rw [norm_mul] at h1 h2
      linarith
    have hch : ‖cis1 α - cis1 θ1‖ ≤ 2 * π * (1 / 32) :=
      (norm_cis1_sub_le_cdist α θ1).trans (mul_le_mul_of_nonneg_left hgood (by positivity))
    have hch' : ‖cis1 α - cis1 θ1‖ ≤ 63 / 320 := by linarith
    have hm1 : ‖cis1 α - cis1 θ1‖ * ‖U0‖ ≤ (63 / 320) * (21 / 20 * M) :=
      mul_le_mul hch' hU0_hi (norm_nonneg _) (by norm_num)
    have hm2 : ‖w1 - cis1 θ1‖ * ‖U0‖ ≤ (1 / 100) * (21 / 20 * M) :=
      mul_le_mul hw1 hU0_hi (norm_nonneg _) (by norm_num)
    linarith
  have hbad_bd : 36 / 100 * M ≤ ‖U1 - w2 * U0‖ := by
    have heq : (cis1 α - cis1 θ2) * U0 =
        (U1 - w2 * U0) - (U1 - cis1 α * U0) + (w2 - cis1 θ2) * U0 := by ring
    have htri : ‖(cis1 α - cis1 θ2) * U0‖ ≤
        ‖U1 - w2 * U0‖ + ‖U1 - cis1 α * U0‖ + ‖(w2 - cis1 θ2) * U0‖ := by
      rw [heq]
      have h1 := norm_add_le ((U1 - w2 * U0) - (U1 - cis1 α * U0)) ((w2 - cis1 θ2) * U0)
      have h2 := norm_sub_le (U1 - w2 * U0) (U1 - cis1 α * U0)
      linarith
    rw [norm_mul, norm_mul] at htri
    have hch : 1 / 2 ≤ ‖cis1 α - cis1 θ2‖ := by
      have := four_mul_cdist_le_norm_cis1_sub α θ2; linarith
    have hm1 : (1 / 2) * (19 / 20 * M) ≤ ‖cis1 α - cis1 θ2‖ * ‖U0‖ :=
      mul_le_mul hch hU0_lo (by positivity) (by positivity)
    have hm2 : ‖w2 - cis1 θ2‖ * ‖U0‖ ≤ (1 / 100) * (21 / 20 * M) :=
      mul_le_mul hw2 hU0_hi (norm_nonneg _) (by norm_num)
    linarith
  have hlt : ‖U1 - w1 * U0‖ < ‖U1 - w2 * U0‖ := by linarith
  exact pow_lt_pow_left₀ hlt (norm_nonneg _) (by norm_num)

/-! ## 3. Concrete Non-Negative Candidate Minimization & Inductive Recovery -/

/-- Exact argmin over `0, ..., m - 1` of a real-valued score `f : ℕ → ℝ` (returns `0` if `m = 0`,
strictly updates on `<` so ties go to the smaller index). -/
noncomputable def argMinNat (f : ℕ → ℝ) : ℕ → ℕ
  | 0 => 0
  | m + 1 =>
    if m = 0 then 0
    else
      let best := argMinNat f m
      if f m < f best then m else best

theorem argMinNat_lt (f : ℕ → ℝ) {m : ℕ} (hm : 0 < m) : argMinNat f m < m := by
  induction m with
  | zero => omega
  | succ m ih =>
    unfold argMinNat; dsimp only
    by_cases h0 : m = 0
    · simp only [h0, ↓reduceIte]; omega
    · simp only [h0, ↓reduceIte]
      split_ifs
      · omega
      · exact Nat.lt_succ_of_lt (ih (by omega))

theorem argMinNat_le (f : ℕ → ℝ) {m : ℕ} (hm : 0 < m) :
    ∀ k < m, f (argMinNat f m) ≤ f k := by
  induction m with
  | zero => omega
  | succ m ih =>
    intro k hk
    unfold argMinNat; dsimp only
    by_cases h0 : m = 0
    · simp only [h0, ↓reduceIte]
      have : k = 0 := by omega
      subst this; exact le_rfl
    · simp only [h0, ↓reduceIte]
      split_ifs with hlt
      · rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hk) with rfl | hkm
        · exact le_rfl
        · exact hlt.le.trans (ih (by omega) k hkm)
      · rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hk) with rfl | hkm
        · exact le_of_not_gt hlt
        · exact ih (by omega) k hkm

/-- Step 1 (`r = 1`): pick `q₁ ∈ {0, ..., 15}` minimizing `‖U₁ - w16 k * U₀‖²`. -/
noncomputable def phaseRecInit (w16 : Fin 16 → ℂ) (U0 U1 : ℂ) : ℕ :=
  argMinNat (fun k => ‖U1 - w16 ⟨k % 16, Nat.mod_lt _ (by norm_num)⟩ * U0‖ ^ 2) 16

/-- Step `r → r + 1` (`r ≥ 1`): pick `t ∈ {0, ..., 8}` (`s = t - 4 ∈ {-4..4}`) minimizing
`‖U_{r+1} - w16 ((2*q + t + 12) % 16) * U₀‖²`, and return `(2 * q + t + 2^(r + 4) - 4) % 2^(r + 4)`. -/
noncomputable def phaseRecStep (w16 : Fin 16 → ℂ) (U0 Ur1 : ℂ) (r q : ℕ) : ℕ :=
  let t := argMinNat (fun j =>
    ‖Ur1 - w16 ⟨(2 * q + j + 12) % 16, Nat.mod_lt _ (by norm_num)⟩ * U0‖ ^ 2) 9
  (2 * q + t + 2 ^ (r + 4) - 4) % 2 ^ (r + 4)

/-- Full `R`-step recovery returning `q_R ∈ [0, 2^(R + 3))` (`R ≥ 1`). -/
noncomputable def phaseRecQ (w16 : Fin 16 → ℂ) (U : ℕ → ℂ) : ℕ → ℕ
  | 0 => 0
  | 1 => phaseRecInit w16 (U 0) (U 1)
  | r + 2 => phaseRecStep w16 (U 0) (U (r + 2)) (r + 1) (phaseRecQ w16 U (r + 1))

/-- Final integer rounding from `q_R` to `l ∈ {0, ..., P - 1}`. -/
noncomputable def phaseRecIdx (w16 : Fin 16 → ℂ) (P R : ℕ) (U : ℕ → ℂ) : ℕ :=
  ((P * phaseRecQ w16 U R + 2 ^ (R + 2)) / 2 ^ (R + 3)) % P

/-- Base case (`r = 1`): `q₁ < 16` and `‖α - q₁ / 16‖_{ℝ/ℤ} < 1 / 8`. -/
theorem phaseRecInit_spec {w16 : Fin 16 → ℂ} {H U0 U1 : ℂ} {α : ℝ}
    (hH : 0 < ‖H‖)
    (hw16 : ∀ k : Fin 16, ‖w16 k - cis1 ((k.val : ℝ) / 16)‖ ≤ 1 / 100)
    (hE0 : ‖U0 - H‖ ≤ ‖H‖ / 20) (hE1 : ‖U1 - cis1 α * H‖ ≤ ‖H‖ / 20) :
    phaseRecInit w16 U0 U1 < 16 ∧
      cdist (α - (phaseRecInit w16 U0 U1 : ℝ) / 16) < 1 / 8 := by
  refine ⟨argMinNat_lt _ (by norm_num), ?_⟩
  by_contra hge; push Not at hge
  -- Find `k* ∈ {0..15}` with `‖α - k*/16‖_{ℝ/ℤ} ≤ 1/32`
  set m : ℤ := round (16 * α)
  set k : ℕ := (m % 16).toNat
  have hk_lt : k < 16 := by
    have h0 : 0 ≤ m % 16 := Int.emod_nonneg m (by norm_num)
    have h1 : m % 16 < 16 := Int.emod_lt_of_pos m (by norm_num)
    omega
  have hk_good : cdist (α - (k : ℝ) / 16) ≤ 1 / 32 := by
    have hmd : (k : ℤ) = m % 16 := Int.toNat_of_nonneg (Int.emod_nonneg m (by norm_num))
    have hdiv : (m : ℤ) = 16 * (m / 16) + (k : ℤ) := by
      have := Int.mul_ediv_add_emod m 16; omega
    have hcd : cdist (α - (k : ℝ) / 16) = cdist (α - (m : ℝ) / 16) := by
      have heq : α - (k : ℝ) / 16 = (α - (m : ℝ) / 16) + ((m / 16 : ℤ) : ℝ) := by
        have hcast : (m : ℝ) = 16 * ((m / 16 : ℤ) : ℝ) + (k : ℝ) := by exact_mod_cast hdiv
        linarith
      rw [heq, cdist_add_int]
    rw [hcd]
    calc cdist (α - (m : ℝ) / 16)
        ≤ |(α - (m : ℝ) / 16) - ((0 : ℤ) : ℝ)| := cdist_le_abs_sub_int _ 0
      _ = |16 * α - (m : ℝ)| / 16 := by
          simp only [Int.cast_zero, sub_zero]
          rw [show α - (m : ℝ) / 16 = (16 * α - (m : ℝ)) / 16 by ring, abs_div,
            abs_of_pos (by norm_num : (0 : ℝ) < 16)]
      _ ≤ (1 / 2) / 16 := div_le_div_of_nonneg_right (abs_sub_round (16 * α)) (by norm_num)
      _ = 1 / 32 := by norm_num
  set q := phaseRecInit w16 U0 U1
  have hq_lt : q < 16 := argMinNat_lt _ (by norm_num)
  have hmin := argMinNat_le
    (fun j => ‖U1 - w16 ⟨j % 16, Nat.mod_lt _ (by norm_num)⟩ * U0‖ ^ 2)
    (by norm_num : 0 < 16) k hk_lt
  have hstrict := phase_step_strict hH hE0 hE1
    (hw16 ⟨k % 16, Nat.mod_lt _ (by norm_num)⟩)
    (hw16 ⟨q % 16, Nat.mod_lt _ (by norm_num)⟩)
    (by simpa [Nat.mod_eq_of_lt hk_lt] using hk_good)
    (by simpa [Nat.mod_eq_of_lt hq_lt] using hge)
  exact not_lt_of_ge hmin hstrict

/-- Inductive step (`r ≥ 1`): if `‖α - q / 2^(r + 3)‖_{ℝ/ℤ} < 1 / (4 · 2^r)`, then
`q' = phaseRecStep w16 U0 Ur1 r q` satisfies `q' < 2^(r + 4)` and
`‖α - q' / 2^(r + 4)‖_{ℝ/ℤ} < 1 / (4 · 2^(r + 1))`. -/
theorem phaseRecStep_spec {w16 : Fin 16 → ℂ} {H U0 Ur1 : ℂ} {α : ℝ} {r q : ℕ}
    (hr : 1 ≤ r) (hH : 0 < ‖H‖)
    (hw16 : ∀ k : Fin 16, ‖w16 k - cis1 ((k.val : ℝ) / 16)‖ ≤ 1 / 100)
    (hE0 : ‖U0 - H‖ ≤ ‖H‖ / 20)
    (hEr : ‖Ur1 - cis1 ((2 : ℝ) ^ r * α) * H‖ ≤ ‖H‖ / 20)
    (hinv : cdist (α - (q : ℝ) / 2 ^ (r + 3)) < 1 / (4 * (2 : ℝ) ^ r)) :
    phaseRecStep w16 U0 Ur1 r q < 2 ^ (r + 4) ∧
      cdist (α - (phaseRecStep w16 U0 Ur1 r q : ℝ) / 2 ^ (r + 4)) < 1 / (4 * (2 : ℝ) ^ (r + 1)) := by
  have hpow4_ge : 4 ≤ 2 ^ (r + 4) := by
    have : 2 ^ 5 ≤ 2 ^ (r + 4) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  refine ⟨Nat.mod_lt _ (by positivity), ?_⟩
  -- Write `k₀ = round (α - q / 2^(r+3))`, so `|α - q / 2^(r+3) - k₀| < 1 / (4 · 2^r)`
  set k0 : ℤ := round (α - (q : ℝ) / 2 ^ (r + 3))
  have hk0 : |α - (q : ℝ) / 2 ^ (r + 3) - (k0 : ℝ)| < 1 / (4 * (2 : ℝ) ^ r) := hinv
  -- Multiply by `2^r`: `|2^r α - q / 8 - 2^r k₀| < 1 / 4`
  set u : ℝ := (2 : ℝ) ^ r * α - (q : ℝ) / 8 - ((2 ^ r : ℕ) : ℝ) * (k0 : ℝ)
  have hu_lt : |u| < 1 / 4 := by
    have heq : u = (2 : ℝ) ^ r * (α - (q : ℝ) / 2 ^ (r + 3) - (k0 : ℝ)) := by
      dsimp only [u]
      have hpow : (2 : ℝ) ^ (r + 3) = (2 : ℝ) ^ r * 8 := by rw [pow_add]; norm_num
      rw [hpow]; push_cast; field_simp [(show (2 : ℝ) ^ r ≠ 0 by positivity)]
    rw [heq, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ r)]
    have hmul := mul_lt_mul_of_pos_left hk0 (by positivity : (0 : ℝ) < (2 : ℝ) ^ r)
    have hsimp : (2 : ℝ) ^ r * (1 / (4 * (2 : ℝ) ^ r)) = 1 / 4 := by
      field_simp [(show (2 : ℝ) ^ r ≠ 0 by positivity)]
    linarith
  -- Let `s* = round (16 * u) ∈ [-4, 4]`, and `t* = (s* + 4).toNat ∈ {0, ..., 8}`
  set sStar : ℤ := round (16 * u)
  have hsStar_bd : -4 ≤ sStar ∧ sStar ≤ 4 := by
    have hab : |16 * u - (sStar : ℝ)| ≤ 1 / 2 := abs_sub_round (16 * u)
    have h16u : |16 * u| < 4 := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 16)]; linarith
    have hlow : (-4.5 : ℝ) < (sStar : ℝ) := by linarith [(abs_lt.mp h16u).1, (abs_le.mp hab).2]
    have hhi : (sStar : ℝ) < 4.5 := by linarith [(abs_lt.mp h16u).2, (abs_le.mp hab).1]
    constructor
    · by_contra hlt; push Not at hlt
      have : (sStar : ℝ) ≤ -5 := by exact_mod_cast (show sStar ≤ -5 by omega)
      linarith
    · by_contra hgt; push Not at hgt
      have : (5 : ℝ) ≤ (sStar : ℝ) := by exact_mod_cast (show 5 ≤ sStar by omega)
      linarith
  set tStar : ℕ := (sStar + 4).toNat
  have htStar_lt : tStar < 9 := by omega
  have htStar_cast : (tStar : ℝ) = (sStar : ℝ) + 4 := by
    have : (tStar : ℤ) = sStar + 4 := Int.toNat_of_nonneg (by omega)
    exact_mod_cast this
  -- Helper: for any `j : ℕ`, `((2 * q + j + 12) % 16 : ℝ) / 16` differs from `(2 * q + j - 4) / 16` by an integer
  have hmod16 : ∀ j : ℕ, cdist ((2 : ℝ) ^ r * α - (((2 * q + j + 12) % 16 : ℕ) : ℝ) / 16) =
      cdist ((2 : ℝ) ^ r * α - (2 * (q : ℝ) + (j : ℝ) - 4) / 16) := by
    intro j
    set Qj : ℕ := (2 * q + j + 12) / 16
    have hdiv : 2 * q + j + 12 = 16 * Qj + (2 * q + j + 12) % 16 := (Nat.div_add_mod _ 16).symm
    have hcast : 2 * (q : ℝ) + (j : ℝ) + 12 =
        16 * (Qj : ℝ) + (((2 * q + j + 12) % 16 : ℕ) : ℝ) := by
      exact_mod_cast hdiv
    have heq : (2 : ℝ) ^ r * α - (((2 * q + j + 12) % 16 : ℕ) : ℝ) / 16 =
        ((2 : ℝ) ^ r * α - (2 * (q : ℝ) + (j : ℝ) - 4) / 16) + (((Qj : ℤ) - 1 : ℤ) : ℝ) := by
      push_cast; linarith
    rw [heq, cdist_add_int]
  -- Check `tStar` achieves `cdist ≤ 1 / 32`!
  have htStar_good : cdist ((2 : ℝ) ^ r * α - (((2 * q + tStar + 12) % 16 : ℕ) : ℝ) / 16) ≤ 1 / 32 := by
    rw [hmod16 tStar, htStar_cast]
    have heq : (2 : ℝ) ^ r * α - (2 * (q : ℝ) + ((sStar : ℝ) + 4) - 4) / 16 =
        (u - (sStar : ℝ) / 16) + (((2 ^ r : ℤ) * k0 : ℤ) : ℝ) := by
      dsimp only [u]; push_cast; ring
    rw [heq, cdist_add_int]
    calc cdist (u - (sStar : ℝ) / 16)
        ≤ |(u - (sStar : ℝ) / 16) - ((0 : ℤ) : ℝ)| := cdist_le_abs_sub_int _ 0
      _ = |16 * u - (sStar : ℝ)| / 16 := by
          simp only [Int.cast_zero, sub_zero]
          rw [show u - (sStar : ℝ) / 16 = (16 * u - (sStar : ℝ)) / 16 by ring, abs_div,
            abs_of_pos (by norm_num : (0 : ℝ) < 16)]
      _ ≤ (1 / 2) / 16 := div_le_div_of_nonneg_right (abs_sub_round (16 * u)) (by norm_num)
      _ = 1 / 32 := by norm_num
  -- Therefore the argmin `tBest ∈ {0..8}` MUST satisfy `cdist < 1 / 8`!
  set tBest := argMinNat (fun j =>
    ‖Ur1 - w16 ⟨(2 * q + j + 12) % 16, Nat.mod_lt _ (by norm_num)⟩ * U0‖ ^ 2) 9
  have htBest_lt : tBest < 9 := argMinNat_lt _ (by norm_num)
  have htBest_cd : cdist ((2 : ℝ) ^ r * α - (2 * (q : ℝ) + (tBest : ℝ) - 4) / 16) < 1 / 8 := by
    rw [← hmod16 tBest]
    by_contra hge; push Not at hge
    have hmin := argMinNat_le
      (fun j => ‖Ur1 - w16 ⟨(2 * q + j + 12) % 16, Nat.mod_lt _ (by norm_num)⟩ * U0‖ ^ 2)
      (by norm_num : 0 < 9) tStar htStar_lt
    have hstrict := phase_step_strict hH hE0 hEr
      (hw16 ⟨(2 * q + tStar + 12) % 16, Nat.mod_lt _ (by norm_num)⟩)
      (hw16 ⟨(2 * q + tBest + 12) % 16, Nat.mod_lt _ (by norm_num)⟩)
      htStar_good hge
    exact not_lt_of_ge hmin hstrict
  -- Because `|u - (tBest - 4)/16| < 1/4 + 1/4 = 1/2`, no wraparound occurs!
  have hshift : (2 : ℝ) ^ r * α - (2 * (q : ℝ) + (tBest : ℝ) - 4) / 16 =
      (u - ((tBest : ℝ) - 4) / 16) + (((2 ^ r : ℤ) * k0 : ℤ) : ℝ) := by
    dsimp only [u]; push_cast; ring
  rw [hshift, cdist_add_int] at htBest_cd
  have hno_wrap : |u - ((tBest : ℝ) - 4) / 16| < 1 / 2 := by
    have ht4 : |(tBest : ℝ) - 4| ≤ 4 := by
      rw [abs_le]; constructor
      · linarith [show (0 : ℝ) ≤ (tBest : ℝ) by positivity]
      · have : (tBest : ℝ) ≤ 8 := by exact_mod_cast (show tBest ≤ 8 by omega)
        linarith
    calc |u - ((tBest : ℝ) - 4) / 16|
        ≤ |u| + |((tBest : ℝ) - 4) / 16| := abs_sub _ _
      _ = |u| + |(tBest : ℝ) - 4| / 16 := by rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 16)]
      _ < 1 / 4 + 4 / 16 := by linarith
      _ = 1 / 2 := by norm_num
  rw [cdist_eq_abs_of_lt_half hno_wrap] at htBest_cd
  -- Divide by `2^r` and reduce `(2 * q + tBest + 2^(r+4) - 4) % 2^(r+4)`!
  set q' := phaseRecStep w16 U0 Ur1 r q
  set Q' : ℕ := (2 * q + tBest + 2 ^ (r + 4) - 4) / 2 ^ (r + 4)
  have hq'_def : q' = (2 * q + tBest + 2 ^ (r + 4) - 4) % 2 ^ (r + 4) := rfl
  have hdiv' : 2 * q + tBest + 2 ^ (r + 4) - 4 = 2 ^ (r + 4) * Q' + q' := by
    rw [hq'_def]; exact (Nat.div_add_mod _ _).symm
  have hcast' : 2 * (q : ℝ) + (tBest : ℝ) + (2 : ℝ) ^ (r + 4) - 4 =
      (2 : ℝ) ^ (r + 4) * (Q' : ℝ) + (q' : ℝ) := by
    have h4le : 4 ≤ 2 * q + tBest + 2 ^ (r + 4) := by omega
    have h1 : ((2 * q + tBest + 2 ^ (r + 4) - 4 : ℕ) : ℝ) =
        2 * (q : ℝ) + (tBest : ℝ) + (2 : ℝ) ^ (r + 4) - 4 := by
      rw [Nat.cast_sub h4le]; push_cast; ring
    rw [← h1]; exact_mod_cast hdiv'
  have hpow16 : (2 : ℝ) ^ (r + 4) = (2 : ℝ) ^ r * 16 := by rw [pow_add]; norm_num
  have hdiff_eq : α - (q' : ℝ) / 2 ^ (r + 4) =
      (u - ((tBest : ℝ) - 4) / 16) / (2 : ℝ) ^ r + ((k0 + (Q' : ℤ) - 1 : ℤ) : ℝ) := by
    dsimp only [u]
    have h2r : (2 : ℝ) ^ r ≠ 0 := by positivity
    have hq'r : (q' : ℝ) = 2 * (q : ℝ) + (tBest : ℝ) + (2 : ℝ) ^ (r + 4) - 4 -
        (2 : ℝ) ^ (r + 4) * (Q' : ℝ) := by linarith
    rw [hq'r, hpow16]; push_cast; field_simp [h2r]; ring
  rw [hdiff_eq, cdist_add_int]
  calc cdist ((u - ((tBest : ℝ) - 4) / 16) / (2 : ℝ) ^ r)
      ≤ |((u - ((tBest : ℝ) - 4) / 16) / (2 : ℝ) ^ r) - ((0 : ℤ) : ℝ)| := cdist_le_abs_sub_int _ 0
    _ = |u - ((tBest : ℝ) - 4) / 16| / (2 : ℝ) ^ r := by
        simp only [Int.cast_zero, sub_zero, abs_div, abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ r)]
    _ < (1 / 8) / (2 : ℝ) ^ r := div_lt_div_of_pos_right htBest_cd (by positivity)
    _ = 1 / (4 * (2 : ℝ) ^ (r + 1)) := by rw [pow_succ]; ring

/-- Full induction across `r = 1 .. R`: `q_R < 2^(R + 3)` and `‖α - q_R / 2^(R + 3)‖_{ℝ/ℤ} < 1 / (4 · 2^R)`. -/
theorem phaseRecQ_spec {w16 : Fin 16 → ℂ} {H : ℂ} {U : ℕ → ℂ} {α : ℝ}
    (hH : 0 < ‖H‖)
    (hw16 : ∀ k : Fin 16, ‖w16 k - cis1 ((k.val : ℝ) / 16)‖ ≤ 1 / 100)
    (hE0 : ‖U 0 - H‖ ≤ ‖H‖ / 20)
    {R : ℕ} (hR : 1 ≤ R)
    (hEr : ∀ r, 1 ≤ r → r ≤ R → ‖U r - cis1 ((2 : ℝ) ^ (r - 1) * α) * H‖ ≤ ‖H‖ / 20) :
    phaseRecQ w16 U R < 2 ^ (R + 3) ∧
      cdist (α - (phaseRecQ w16 U R : ℝ) / 2 ^ (R + 3)) < 1 / (4 * (2 : ℝ) ^ R) := by
  induction R with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero =>
      have hinit := phaseRecInit_spec hH hw16 hE0 (by simpa using hEr 1 le_rfl le_rfl)
      unfold phaseRecQ
      refine ⟨by norm_num; exact hinit.1, ?_⟩
      have h16 : (2 : ℝ) ^ (1 + 3) = 16 := by norm_num
      have h8 : (1 : ℝ) / (4 * (2 : ℝ) ^ 1) = 1 / 8 := by norm_num
      rw [h16, h8]; exact hinit.2
    | succ k =>
      have hprev := ih (by omega) (fun r hr1 hr2 => hEr r hr1 (by omega))
      have hcur := hEr (k + 2) (by omega) le_rfl
      simp only [show k + 2 - 1 = k + 1 by omega] at hcur
      simpa [phaseRecQ] using phaseRecStep_spec (by omega : 1 ≤ k + 1) hH hw16 hE0 hcur hprev.2

/-! ## 4. Exact Final Rounding to `l ∈ {0, ..., P - 1}` -/

/-- **Master Pure-mod-`P` Phase Recovery Theorem**:
For `P ≥ 2`, `l < P`, `R ≥ 1` with `P ≤ 2^(R + 1)`, if `U 0 ≈ H` and
`U r ≈ e(2^(r-1) l / P) H` within `‖H‖ / 20` for all `1 ≤ r ≤ R`, then `phaseRecIdx`
recovers `l` EXACTLY. -/
theorem phaseRecIdx_eq {w16 : Fin 16 → ℂ} {H : ℂ} {U : ℕ → ℂ} {P R l : ℕ}
    (hP : 2 ≤ P) (hl : l < P) (hR : 1 ≤ R) (hPR : P ≤ 2 ^ (R + 1))
    (hH : 0 < ‖H‖)
    (hw16 : ∀ k : Fin 16, ‖w16 k - cis1 ((k.val : ℝ) / 16)‖ ≤ 1 / 100)
    (hE0 : ‖U 0 - H‖ ≤ ‖H‖ / 20)
    (hEr : ∀ r, 1 ≤ r → r ≤ R →
      ‖U r - cis1 (((2 ^ (r - 1) % P) * l : ℕ) / (P : ℝ)) * H‖ ≤ ‖H‖ / 20) :
    phaseRecIdx w16 P R U = l := by
  have hP_pos : (0 : ℝ) < P := by exact_mod_cast (show 0 < P by omega)
  have hEr' : ∀ r, 1 ≤ r → r ≤ R → ‖U r - cis1 ((2 : ℝ) ^ (r - 1) * ((l : ℝ) / P)) * H‖ ≤ ‖H‖ / 20 := by
    intro r hr1 hr2
    have hdiv : 2 ^ (r - 1) = P * (2 ^ (r - 1) / P) + 2 ^ (r - 1) % P := (Nat.div_add_mod _ P).symm
    have heq : (2 : ℝ) ^ (r - 1) * ((l : ℝ) / P) =
        (((2 ^ (r - 1) % P) * l : ℕ) : ℝ) / P + ((((2 ^ (r - 1) / P) * l : ℕ) : ℤ) : ℝ) := by
      have hcast : (2 : ℝ) ^ (r - 1) = (P : ℝ) * ((2 ^ (r - 1) / P : ℕ) : ℝ) + ((2 ^ (r - 1) % P : ℕ) : ℝ) := by
        exact_mod_cast hdiv
      rw [hcast, Nat.cast_mul, Int.cast_natCast, Nat.cast_mul]
      field_simp [hP_pos.ne']; ring
    rw [heq, cis1_add_int]; exact hEr r hr1 hr2
  obtain ⟨_, hcd⟩ := phaseRecQ_spec hH hw16 hE0 hR hEr'
  set q := phaseRecQ w16 U R
  set k : ℤ := round ((l : ℝ) / P - (q : ℝ) / 2 ^ (R + 3))
  have hk : |(l : ℝ) / P - (q : ℝ) / 2 ^ (R + 3) - (k : ℝ)| < 1 / (4 * (2 : ℝ) ^ R) := hcd
  -- Multiply by `P`: `|l - P * q / 2^(R+3) - P * k| < P / (4 * 2^R) ≤ 1 / 2`!
  have hP_le : (P : ℝ) / (4 * (2 : ℝ) ^ R) ≤ 1 / 2 := by
    have h1 : (P : ℝ) ≤ (2 : ℝ) ^ (R + 1) := by exact_mod_cast hPR
    rw [pow_succ] at h1
    rw [div_le_iff₀ (by positivity)]
    linarith
  have hclose : |(l : ℝ) - (P : ℝ) * (q : ℝ) / 2 ^ (R + 3) - (P : ℝ) * (k : ℝ)| < 1 / 2 := by
    have heq : (l : ℝ) - (P : ℝ) * (q : ℝ) / 2 ^ (R + 3) - (P : ℝ) * (k : ℝ) =
        (P : ℝ) * ((l : ℝ) / P - (q : ℝ) / 2 ^ (R + 3) - (k : ℝ)) := by
      field_simp [hP_pos.ne']
    rw [heq, abs_mul, abs_of_pos hP_pos]
    have hmul := mul_lt_mul_of_pos_left hk hP_pos
    have hsimp : (P : ℝ) * (1 / (4 * (2 : ℝ) ^ R)) = (P : ℝ) / (4 * (2 : ℝ) ^ R) := by ring
    linarith
  -- Conclude `⌊(P * q + 2^(R+2)) / 2^(R+3)⌋ = l - P * k` (as integers), hence `% P = l`!
  set m : ℤ := (l : ℤ) - (P : ℤ) * k
  have hm_lo : (m : ℝ) * (2 : ℝ) ^ (R + 3) < ((P * q + 2 ^ (R + 2) : ℕ) : ℝ) := by
    have h2 : (2 : ℝ) ^ (R + 3) = 2 * (2 : ℝ) ^ (R + 2) := by rw [pow_succ]; ring
    have h1 := (abs_lt.mp hclose).2
    have hmul := mul_lt_mul_of_pos_right h1 (by positivity : (0 : ℝ) < (2 : ℝ) ^ (R + 3))
    have hsimp : ((l : ℝ) - (P : ℝ) * (q : ℝ) / 2 ^ (R + 3) - (P : ℝ) * (k : ℝ)) * (2 : ℝ) ^ (R + 3) =
        (m : ℝ) * (2 : ℝ) ^ (R + 3) - (P : ℝ) * (q : ℝ) := by
      dsimp only [m]; push_cast; field_simp [(show (2 : ℝ) ^ (R + 3) ≠ 0 by positivity)]; ring
    push_cast; linarith
  have hm_hi : ((P * q + 2 ^ (R + 2) : ℕ) : ℝ) < ((m + 1 : ℤ) : ℝ) * (2 : ℝ) ^ (R + 3) := by
    have h2 : (2 : ℝ) ^ (R + 3) = 2 * (2 : ℝ) ^ (R + 2) := by rw [pow_succ]; ring
    have h1 := (abs_lt.mp hclose).1
    have hmul := mul_lt_mul_of_pos_right h1 (by positivity : (0 : ℝ) < (2 : ℝ) ^ (R + 3))
    have hsimp : ((l : ℝ) - (P : ℝ) * (q : ℝ) / 2 ^ (R + 3) - (P : ℝ) * (k : ℝ)) * (2 : ℝ) ^ (R + 3) =
        (m : ℝ) * (2 : ℝ) ^ (R + 3) - (P : ℝ) * (q : ℝ) := by
      dsimp only [m]; push_cast; field_simp [(show (2 : ℝ) ^ (R + 3) ≠ 0 by positivity)]; ring
    push_cast; linarith
  have hm_nonneg : 0 ≤ m := by
    by_contra hneg; push Not at hneg
    have hm1 : (m + 1 : ℤ) ≤ 0 := by omega
    have hm1R : ((m + 1 : ℤ) : ℝ) ≤ 0 := by exact_mod_cast hm1
    have : ((m + 1 : ℤ) : ℝ) * (2 : ℝ) ^ (R + 3) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hm1R (by positivity)
    linarith [show (0 : ℝ) ≤ ((P * q + 2 ^ (R + 2) : ℕ) : ℝ) by positivity]
  set mNat : ℕ := m.toNat
  have hmNat_cast : (mNat : ℤ) = m := Int.toNat_of_nonneg hm_nonneg
  have hdiv_eq : (P * q + 2 ^ (R + 2)) / 2 ^ (R + 3) = mNat := by
    have h1 : mNat * 2 ^ (R + 3) ≤ P * q + 2 ^ (R + 2) := by
      have h1R : (mNat : ℝ) * (2 : ℝ) ^ (R + 3) < ((P * q + 2 ^ (R + 2) : ℕ) : ℝ) := by
        simpa [show (mNat : ℝ) = (m : ℝ) by exact_mod_cast hmNat_cast] using hm_lo
      exact_mod_cast h1R.le
    have h2 : P * q + 2 ^ (R + 2) < (mNat + 1) * 2 ^ (R + 3) := by
      have h2R : ((P * q + 2 ^ (R + 2) : ℕ) : ℝ) < ((mNat + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (R + 3) := by
        simpa [show ((mNat + 1 : ℕ) : ℝ) = ((m + 1 : ℤ) : ℝ) by
          have : ((mNat + 1 : ℕ) : ℤ) = m + 1 := by omega
          exact_mod_cast this] using hm_hi
      exact_mod_cast h2R
    have hdm := Nat.div_add_mod (P * q + 2 ^ (R + 2)) (2 ^ (R + 3))
    have hmlt := Nat.mod_lt (P * q + 2 ^ (R + 2)) (by positivity : 0 < 2 ^ (R + 3))
    set D := (P * q + 2 ^ (R + 2)) / 2 ^ (R + 3)
    have hD1 : D ≤ mNat := by
      by_contra hgt; push Not at hgt
      have hmul : (mNat + 1) * 2 ^ (R + 3) ≤ D * 2 ^ (R + 3) := Nat.mul_le_mul_right _ hgt
      have : 2 ^ (R + 3) * D = D * 2 ^ (R + 3) := Nat.mul_comm _ _
      omega
    have hD2 : mNat ≤ D := by
      by_contra hlt; push Not at hlt
      have hmul : (D + 1) * 2 ^ (R + 3) ≤ mNat * 2 ^ (R + 3) := Nat.mul_le_mul_right _ hlt
      have : (D + 1) * 2 ^ (R + 3) = 2 ^ (R + 3) * D + 2 ^ (R + 3) := by ring
      omega
    omega
  unfold phaseRecIdx
  show (P * q + 2 ^ (R + 2)) / 2 ^ (R + 3) % P = l
  rw [hdiv_eq]
  have hmodZ : ((mNat % P : ℕ) : ℤ) = (l : ℤ) := by
    rw [Int.natCast_emod, hmNat_cast]
    dsimp only [m]
    rw [show (l : ℤ) - (P : ℤ) * k = (l : ℤ) + (P : ℤ) * (-k) by ring,
      Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by omega) (by omega)]
  exact_mod_cast hmodZ

end SS.Fast.Harmonic

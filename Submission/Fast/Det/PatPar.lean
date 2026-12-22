import Submission.Fast.Checksum.SampTotal

/-!
# Integer forms of the per-pattern parameters and tests (sub-0.49 retune: `Γ = 45956/100000`, `Δ = 2822/100000`)
-/

open Finset Real SS.Fast.Filter SS.Fast.Score SS.Fast.Checksum

namespace SS.Fast.Det

variable {q d : ℕ} (s : ℕ)

/-- Numerator and denominator of `αq` (unreduced). -/
def aQ (pt : Pat q d) : ℕ :=
  if 100000 * Wz pt ≤ 45956 * 2 ^ 20 * (nn (q := q) (d := d) s : ℤ) then 1 else 45956 * 2 ^ 20 * nn (q := q) (d := d) s
def bQ (pt : Pat q d) : ℕ :=
  if 100000 * Wz pt ≤ 45956 * 2 ^ 20 * (nn (q := q) (d := d) s : ℤ) then 1 else 100000 * (Wz pt).toNat

theorem bQ_pos (pt : Pat q d) : 0 < bQ s pt := by
  unfold bQ; split_ifs with h
  · norm_num
  · push_neg at h
    have : 0 < Wz pt := by
      have : (0 : ℤ) ≤ 45956 * 2 ^ 20 * (nn (q := q) (d := d) s : ℤ) := by positivity
      omega
    omega

theorem αq_eq (pt : Pat q d) : αq s pt = (aQ s pt : ℚ) / bQ s pt := by
  have hΓ : (Γq : ℚ) * 2 ^ 20 = 45956 * 2 ^ 20 / 100000 := by norm_num [Γq]
  by_cases h : 100000 * Wz pt ≤ 45956 * 2 ^ 20 * (nn (q := q) (d := d) s : ℤ)
  · have ha : aQ s pt = 1 := if_pos h
    have hb : bQ s pt = 1 := if_pos h
    rw [ha, hb]
    unfold αq
    rw [if_pos]
    · norm_num
    · rw [hΓ]
      have : ((100000 * Wz pt : ℤ) : ℚ) ≤ ((45956 * 2 ^ 20 * (nn (q := q) (d := d) s : ℤ) : ℤ) : ℚ) := by
        exact_mod_cast h
      push_cast at this
      rw [div_mul_eq_mul_div, le_div_iff₀ (by norm_num)]; linarith
  · have ha : aQ s pt = 45956 * 2 ^ 20 * nn (q := q) (d := d) s := if_neg h
    have hb : bQ s pt = 100000 * (Wz pt).toNat := if_neg h
    rw [ha, hb]
    push_neg at h
    have hW : 0 < Wz pt := by
      have : (0 : ℤ) ≤ 45956 * 2 ^ 20 * (nn (q := q) (d := d) s : ℤ) := by positivity
      omega
    unfold αq
    rw [if_neg]
    · have : ((Wz pt).toNat : ℚ) = (Wz pt : ℚ) := by exact_mod_cast Int.toNat_of_nonneg hW.le
      push_cast; rw [this, hΓ]
      have : (Wz pt : ℚ) ≠ 0 := by exact_mod_cast hW.ne'
      field_simp; ring
    · rw [hΓ]
      have : ((45956 * 2 ^ 20 * (nn (q := q) (d := d) s : ℤ) : ℤ) : ℚ) < ((100000 * Wz pt : ℤ) : ℚ) := by
        exact_mod_cast h
      push_cast at this
      rw [div_mul_eq_mul_div, le_div_iff₀ (by norm_num)]; linarith

theorem aQ_le_bQ (pt : Pat q d) : aQ s pt ≤ bQ s pt := by
  have h1 := αq_le_one (s := s) pt
  rw [αq_eq, div_le_one (by exact_mod_cast bQ_pos s pt)] at h1
  exact_mod_cast h1

/-- The ceiling of `x / y` for integers, `y > 0`. -/
def cdiv (x : ℤ) (y : ℕ) : ℤ := (x + y - 1) / y

theorem cdiv_eq (x : ℤ) (y : ℕ) (hy : 0 < y) : ⌈(x : ℚ) / y⌉ = cdiv x y := by
  unfold cdiv
  have hy' : (0 : ℚ) < y := by exact_mod_cast hy
  have hyz : (0 : ℤ) < y := by exact_mod_cast hy
  rw [Int.ceil_eq_iff]
  have h1 := Int.ediv_mul_le (x + y - 1) hyz.ne'
  have h2 := Int.lt_ediv_add_one_mul_self (x + y - 1) hyz
  constructor
  · rw [lt_div_iff₀ hy']
    have : (((x + y - 1) / y : ℤ) - 1) * (y : ℤ) < x := by nlinarith
    exact_mod_cast this
  · rw [div_le_iff₀ hy']
    have : x ≤ ((x + y - 1) / y : ℤ) * (y : ℤ) := by nlinarith
    exact_mod_cast this

/-- `eB` as an integer ceiling. -/
def eBz (pt : Pat q d) : ℤ :=
  cdiv (2822 * (nn (q := q) (d := d) s : ℤ) * bQ s pt * 2 ^ 20 + 100000 * aQ s pt * (TD pt - TA pt))
    (100000 * bQ s pt * 2 ^ 20)

theorem eB_eq (pt : Pat q d) : eB s pt = (eBz s pt).toNat := by
  unfold eB eBz
  have hb := bQ_pos s pt
  rw [← cdiv_eq _ _ (by positivity)]
  congr 2
  rw [αq_eq]
  have : (bQ s pt : ℚ) ≠ 0 := by exact_mod_cast hb.ne'
  push_cast
  rw [show ηq - τq = (2822 : ℚ) / 100000 by norm_num [ηq, τq]]
  field_simp; ring

/-- `eR` as an integer ceiling. -/
def eRz (pt : Pat q d) (j : Fin q) : ℤ :=
  cdiv (aQ s pt * SD pt j + 2 * d * bQ s pt) (bQ s pt * 2 ^ 20)

theorem eR_eq (pt : Pat q d) (j : Fin q) : eR s pt j = min (eRz s pt j).toNat (2 * d) := by
  unfold eR eRz
  have hb := bQ_pos s pt
  rw [← cdiv_eq _ _ (by positivity)]
  congr 3
  rw [αq_eq]
  have : (bQ s pt : ℚ) ≠ 0 := by exact_mod_cast hb.ne'
  push_cast
  rw [show (εq : ℚ) = 1 / 2 ^ 20 by norm_num [εq]]
  field_simp; ring

/-! ## The block tests (`hiS`/`loS` remain on `arc 512`, scale `4096`) -/

variable {P : ℕ} [NeZero P]

/-- The integer high score of a block table. -/
def hiSum (y : Fin d → ZMod P) (lab : Fin d → Option (ZMod P)) : ℤ :=
  ∑ i, match lab i with
    | none => 0
    | some θ => kF.getD (arc 512 (y i - θ) % 512) 0

def loSum (z : Fin d → ZMod P) (lab : Fin d → Option (ZMod P)) : ℤ :=
  ∑ i, match lab i with
    | none => 0
    | some θ => kG.getD (arc 512 (z i - θ) % 512) 0

theorem hiS_eq (y : Fin d → ZMod P) (i : Fin d) (o : Option (ZMod P)) :
    hiS y i o = ((match o with | none => 0 | some θ => kF.getD (arc 512 (y i - θ) % 512) 0 : ℤ) : ℝ) / 4096 := by
  cases o <;> simp [hiS, sF]

theorem loS_eq (z : Fin d → ZMod P) (i : Fin d) (o : Option (ZMod P)) :
    loS z i o = ((match o with | none => 0 | some θ => kG.getD (arc 512 (z i - θ) % 512) 0 : ℤ) : ℝ) / 4096 := by
  cases o <;> simp [loS, sG]

theorem thr_iff (a b : ℕ) (hb : 0 < b) (S : ℤ) (σ : ℤ) :
    (((((a : ℚ) / b * S / 2 ^ 20 - εq * d : ℚ)) : ℝ) ≤ (σ : ℝ) / 4096) ↔ a * S - d * b ≤ 256 * b * σ := by
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  rw [show (εq : ℚ) = 1 / 2 ^ 20 by norm_num [εq]]
  push_cast
  have : (a : ℝ) / b * S / 2 ^ 20 - 1 / 2 ^ 20 * d = ((a * S - d * b : ℤ) : ℝ) / (b * 2 ^ 20) := by
    push_cast; field_simp
  rw [this, div_le_div_iff₀ (by positivity) (by norm_num)]
  have e : ((256 * b * σ : ℤ) : ℝ) * 4096 = (σ : ℝ) * (b * 2 ^ 20) := by push_cast; ring
  constructor
  · intro h
    have : ((a * S - d * b : ℤ) : ℝ) * 4096 ≤ ((256 * b * σ : ℤ) : ℝ) * 4096 := by rw [e]; exact h
    exact_mod_cast (le_of_mul_le_mul_right this (by norm_num))
  · intro h
    have : ((a * S - d * b : ℤ) : ℝ) ≤ ((256 * b * σ : ℤ) : ℝ) := by exact_mod_cast h
    rw [← e]; nlinarith

variable {s}

theorem hiPass_iff (b φ : Co q d s → ZMod P) (ω : LI q d → Option (ZMod P)) (pt : Pat q d) (j : Fin q)
    (r : Fin (Rmax d)) (h : ℕ) :
    hiPass b φ ω pt j r h ↔ aQ s pt * SA pt j - d * bQ s pt ≤
      256 * bQ s pt * hiSum (fun i => φ (.inl (j, i)) + ((h * Bz s pt : ℕ) : ZMod P) * b (.inl (j, i)))
        (fun i => ω (pt, r, j, i)) := by
  unfold hiPass hiT
  rw [← thr_iff _ _ (bQ_pos s pt), ← αq_eq]
  unfold hiSum
  simp_rw [hiS_eq]
  rw [← sum_div]; push_cast; rfl

theorem loPass_iff (b : Co q d s → ZMod P) (ω : LI q d → Option (ZMod P)) (pt : Pat q d) (j : Fin q)
    (r : Fin (Rmax d)) (l : ℕ) :
    loPass b ω pt j r l ↔ aQ s pt * SE pt j - d * bQ s pt ≤
      256 * bQ s pt * loSum (fun i => -((l : ℕ) : ZMod P) * b (.inl (j, i))) (fun i => ω (pt, r, j, i)) := by
  unfold loPass loT
  rw [← thr_iff _ _ (bQ_pos s pt), ← αq_eq]
  unfold loSum
  simp_rw [loS_eq]
  rw [← sum_div]; push_cast; rfl

theorem samp_iff (pt : Pat q d) :
    Samp s pt ↔ 100000 * (aQ s pt : ℤ) * Uz pt < 2822 * 2 ^ 20 * nn (q := q) (d := d) s * bQ s pt := by
  unfold Samp
  rw [αq_eq]
  have hb : (0 : ℚ) < bQ s pt := by exact_mod_cast bQ_pos s pt
  rw [show Δq = (2822 : ℚ) / 100000 by norm_num [Δq], div_mul_eq_mul_div, div_lt_iff₀ hb]
  constructor
  · intro h
    have : ((100000 * (aQ s pt : ℤ) * Uz pt : ℤ) : ℚ) < ((2822 * 2 ^ 20 * nn (q := q) (d := d) s * bQ s pt : ℤ) : ℚ) := by
      push_cast; nlinarith
    exact_mod_cast this
  · intro h
    have : ((100000 * (aQ s pt : ℤ) * Uz pt : ℤ) : ℚ) < ((2822 * 2 ^ 20 * nn (q := q) (d := d) s * bQ s pt : ℤ) : ℚ) := by
      exact_mod_cast h
    push_cast at this; nlinarith

end SS.Fast.Det

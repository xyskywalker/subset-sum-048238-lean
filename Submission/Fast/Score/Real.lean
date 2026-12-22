import Submission.Fast.Score.Check
import Submission.Fast.Score.Rows
import Submission.Fast.Score.Pow
import Submission.Fast.Filter.Cos
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# The score tables over the reals (sub-0.49 retune)

`sF b = kF b / 4096`, `sG b = kG b / 4096` (`N = 512`).
Sub-arc `r < 2048` (`j = r / 4`, `t = r % 4`) uses midpoint-centered density weights
`wt r b = 2^{wF_t(b+j) + wG b}` (scale `65536`), normalized over `ZMod P` to `pj r`.
The certificate proves `(D)`, `(A)` (exact `min-outside-sum`), `(E)`, `(O)`, `(N)`, `(B)`,
and `(Mo1)`, `(Mo2)` (exact midpoint cosine pairing bound, `p1 = 17/2`, `p2 = 33/4`,
`m* = 33793 / 65536`) for every `P ≥ 2^40`.
-/

open Finset Real SS.Fast.Filter

namespace SS.Fast.Score

noncomputable def sF (b : ℕ) : ℝ := (kF.getD (b % 512) 0 : ℝ) / 4096
noncomputable def sG (b : ℕ) : ℝ := (kG.getD (b % 512) 0 : ℝ) / 4096
noncomputable def wFr (r b : ℕ) : ℝ := ((wFt (r % 4)).getD ((b + r / 4) % 512) 0 : ℝ) / 65536
noncomputable def wGr (b : ℕ) : ℝ := (wG.getD (b % 512) 0 : ℝ) / 65536
noncomputable def tauR (r b : ℕ) : ℝ := wFr r b + wGr b
noncomputable def wt (r b : ℕ) : ℝ := (2 : ℝ) ^ tauR r b

theorem wt_pos (r b : ℕ) : 0 < wt r b := rpow_pos_of_pos (by norm_num) _

theorem kF_len : kF.length = 512 := lens512_ok.1
theorem kG_len : kG.length = 512 := lens512_ok.2.1
theorem loF_len : loF.length = 512 := lens512_ok.2.2.1
theorem loG_len : loG.length = 512 := lens512_ok.2.2.2.1
theorem wG_len : wG.length = 512 := lens512_ok.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem loWG_len : loWG.length = 512 := lens512_ok.2.2.2.2.2.2.2.2.2.2.2.2.2

theorem wFt_len (t : ℕ) : (wFt t).length = 512 := by
  obtain ⟨-, -, -, -, h0, h1, h2, h3, -⟩ := lens512_ok
  match t with
  | 0 => exact h0
  | 1 => exact h1
  | 2 => exact h2
  | _ + 3 => exact h3

theorem loWFt_len (t : ℕ) : (loWFt t).length = 512 := by
  obtain ⟨-, -, -, -, -, -, -, -, h0, h1, h2, h3, -⟩ := lens512_ok
  match t with
  | 0 => exact h0
  | 1 => exact h1
  | 2 => exact h2
  | _ + 3 => exact h3

theorem nsum_eq (r : ℕ) (g : RowE → ℕ) : nsum (row r) g = ∑ b ∈ range 512, g (entry r b) :=
  nsum_row wFt_len loWFt_len kF_len wG_len loWG_len kG_len r g

theorem length_map_sub24 (l : List ℕ) :
    ((l.flatMap fun (a : ℕ) => [(a : ℤ)]).map fun n : ℤ => n - 2 ^ 24).length = l.length := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [List.flatMap_cons, List.singleton_append, List.map_cons, List.length_cons] at ih ⊢
    rw [ih]

theorem getD_map_sub24 (l : List ℕ) (i : ℕ) (hi : i < l.length) :
    ((l.flatMap fun (a : ℕ) => [(a : ℤ)]).map fun n : ℤ => n - 2 ^ 24).getD i 0 = (l.getD i 0 : ℤ) - 2 ^ 24 := by
  induction l generalizing i with
  | nil => simp at hi
  | cons a t ih =>
    simp only [List.flatMap_cons, List.singleton_append, List.map_cons]
    cases i with
    | zero => rfl
    | succ j => exact ih j (by simpa using hi)

theorem powF (i : ℕ) (hi : i < 512) :
    (loF.getD i 0 : ℝ) / 2 ^ 40 ≤ (2 : ℝ) ^ ((kF.getD i 0 : ℤ) / 4096 : ℝ) ∧
      (2 : ℝ) ^ ((kF.getD i 0 : ℤ) / 4096 : ℝ) ≤ ((loF.getD i 0 + 1 : ℕ) : ℝ) / 2 ^ 40 := by
  have h := pow512At_ok i hi
  simp only [pow512At, Bool.and_eq_true] at h
  rw [kF, getD_map_sub24 kFn i (by have := kF_len; rw [kF, length_map_sub24] at this; omega)]
  exact powOk_k_spec _ _ h.1.1.1.1.1.1

theorem powG (i : ℕ) (hi : i < 512) :
    (loG.getD i 0 : ℝ) / 2 ^ 40 ≤ (2 : ℝ) ^ ((kG.getD i 0 : ℤ) / 4096 : ℝ) ∧
      (2 : ℝ) ^ ((kG.getD i 0 : ℤ) / 4096 : ℝ) ≤ ((loG.getD i 0 + 1 : ℕ) : ℝ) / 2 ^ 40 := by
  have h := pow512At_ok i hi
  simp only [pow512At, Bool.and_eq_true] at h
  rw [kG, getD_map_sub24 kGn i (by have := kG_len; rw [kG, length_map_sub24] at this; omega)]
  exact powOk_k_spec _ _ h.1.1.1.1.1.2

theorem powWFt (t i : ℕ) (hi : i < 512) :
    ((loWFt t).getD i 0 : ℝ) / 2 ^ 40 ≤ (2 : ℝ) ^ (((wFt t).getD i 0 : ℤ) / 65536 : ℝ) ∧
      (2 : ℝ) ^ (((wFt t).getD i 0 : ℤ) / 65536 : ℝ) ≤ (((loWFt t).getD i 0 + 1 : ℕ) : ℝ) / 2 ^ 40 := by
  have h := pow512At_ok i hi
  simp only [pow512At, Bool.and_eq_true] at h
  have hlen : (wFnt t).length = 512 := by have := wFt_len t; rw [wFt_eq_map, length_map_sub24] at this; exact this
  rw [wFt_eq_map, getD_map_sub24 (wFnt t) i (by omega)]
  match t with
  | 0 => exact powOk_spec _ _ h.1.1.1.1.2
  | 1 => exact powOk_spec _ _ h.1.1.1.2
  | 2 => exact powOk_spec _ _ h.1.1.2
  | _ + 3 => exact powOk_spec _ _ h.1.2

theorem powWG (i : ℕ) (hi : i < 512) :
    (loWG.getD i 0 : ℝ) / 2 ^ 40 ≤ (2 : ℝ) ^ ((wG.getD i 0 : ℤ) / 65536 : ℝ) ∧
      (2 : ℝ) ^ ((wG.getD i 0 : ℤ) / 65536 : ℝ) ≤ ((loWG.getD i 0 + 1 : ℕ) : ℝ) / 2 ^ 40 := by
  have h := pow512At_ok i hi
  simp only [pow512At, Bool.and_eq_true] at h
  rw [wG, getD_map_sub24 wGn i (by have := wG_len; rw [wG, length_map_sub24] at this; omega)]
  exact powOk_spec _ _ h.2

theorem sF_entry0 (r b : ℕ) : sF (b + r / 4) = (eKF0 (entry r b) : ℝ) / 4096 := rfl
theorem sF_entry1 (r b : ℕ) : sF (b + (r / 4 + 1)) = (eKF1 (entry r b) : ℝ) / 4096 := rfl
theorem sG_entry (r b : ℕ) (hb : b < 512) : sG b = (eKG (entry r b) : ℝ) / 4096 := by
  rw [sG, Nat.mod_eq_of_lt hb]; rfl

theorem tauR_eq (r b : ℕ) (hb : b < 512) : tauR r b = (tau (entry r b) : ℝ) / 65536 := by
  unfold tauR wFr wGr tau entry
  rw [Nat.mod_eq_of_lt hb]
  push_cast; ring

/-- The weight on 512-arc `b` lies between `wlo/2^80` and `whi/2^80`. -/
theorem wt_bounds (r b : ℕ) (hb : b < 512) :
    (wlo (entry r b) : ℝ) / 2 ^ 80 ≤ wt r b ∧ wt r b ≤ (whi (entry r b) : ℝ) / 2 ^ 80 := by
  have i1 : (b + r / 4) % 512 < 512 := Nat.mod_lt _ (by norm_num)
  obtain ⟨a1, a2⟩ := powWFt (r % 4) _ i1
  obtain ⟨g1, g2⟩ := powWG b hb
  have e : wt r b = (2 : ℝ) ^ (((wFt (r % 4)).getD ((b + r / 4) % 512) 0 : ℤ) / 65536 : ℝ) *
      (2 : ℝ) ^ ((wG.getD b 0 : ℤ) / 65536 : ℝ) := by
    rw [wt, tauR, rpow_add (by norm_num), wFr, wGr, Nat.mod_eq_of_lt hb]
  rw [e]
  simp only [wlo, whi, entry]
  push_cast
  constructor
  · rw [show (((loWFt (r % 4)).getD ((b + r / 4) % 512) 0 : ℝ) * (loWG.getD b 0 : ℝ)) / 2 ^ 80 =
        ((loWFt (r % 4)).getD ((b + r / 4) % 512) 0 : ℝ) / 2 ^ 40 * ((loWG.getD b 0 : ℝ) / 2 ^ 40) by ring]
    exact mul_le_mul a1 g1 (by positivity) (rpow_pos_of_pos (by norm_num) _).le
  · push_cast at a2 g2
    rw [show ((((loWFt (r % 4)).getD ((b + r / 4) % 512) 0 : ℝ) + 1) * ((loWG.getD b 0 : ℝ) + 1)) / 2 ^ 80 =
        (((loWFt (r % 4)).getD ((b + r / 4) % 512) 0 : ℝ) + 1) / 2 ^ 40 * (((loWG.getD b 0 : ℝ) + 1) / 2 ^ 40) by ring]
    exact mul_le_mul a2 g2 (rpow_pos_of_pos (by norm_num) _).le (by positivity)

/-! Sandwich bounds for weighted averages over `ZMod P`. -/

variable {P : ℕ} [NeZero P]

theorem cavg_wg_le (hP : 2 ^ 40 ≤ P) (r : ℕ) (g : RowE → ℕ) :
    cavg (fun w : ZMod P => wt r (arc 512 w) * (g (entry r (arc 512 w)) : ℝ)) ≤
      (1 + ρ) / 512 * ((nsum (row r) fun e => whi e * g e : ℕ) : ℝ) / 2 ^ 80 := by
  have h := cavg_arc_le hP (fun b => wt r b * (g (entry r b) : ℝ))
    (fun b => mul_nonneg (wt_pos r b).le (Nat.cast_nonneg _))
  refine h.trans ?_
  rw [nsum_eq, mul_div_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by unfold ρ; positivity)
  push_cast
  rw [sum_div]
  refine sum_le_sum fun b hb => ?_
  have := (wt_bounds r b (mem_range.mp hb)).2
  exact le_of_le_of_eq (mul_le_mul_of_nonneg_right this (Nat.cast_nonneg _)) (by ring)

theorem le_cavg_wg (hP : 2 ^ 40 ≤ P) (r : ℕ) (g : RowE → ℕ) :
    (1 - ρ) / 512 * ((nsum (row r) fun e => wlo e * g e : ℕ) : ℝ) / 2 ^ 80 ≤
      cavg (fun w : ZMod P => wt r (arc 512 w) * (g (entry r (arc 512 w)) : ℝ)) := by
  have h := le_cavg_arc hP (fun b => wt r b * (g (entry r b) : ℝ))
    (fun b => mul_nonneg (wt_pos r b).le (Nat.cast_nonneg _))
  refine le_trans ?_ h
  rw [nsum_eq, mul_div_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by unfold ρ; norm_num)
  push_cast
  rw [sum_div]
  refine sum_le_sum fun b hb => ?_
  have := (wt_bounds r b (mem_range.mp hb)).1
  exact le_of_eq_of_le (by ring) (mul_le_mul_of_nonneg_right this (Nat.cast_nonneg _))

/-- The normaliser of sub-arc `r`. -/
noncomputable def Z (r : ℕ) : ℝ := cavg fun w : ZMod P => wt r (arc 512 w)

/-- The change-of-law density of sub-arc `r`. -/
noncomputable def pj (r : ℕ) (w : ZMod P) : ℝ := wt r (arc 512 w) / Z (P := P) r

theorem Z_pos (r : ℕ) : 0 < Z (P := P) r := cavg_pos _ fun w => wt_pos r _

theorem pj_pos (r : ℕ) (w : ZMod P) : 0 < pj r w := div_pos (wt_pos r _) (Z_pos r)

theorem cavg_pj (r : ℕ) : cavg (pj (P := P) r) = 1 := by
  unfold pj; rw [cavg_div_right]; exact div_self (Z_pos r).ne'

theorem Z_le (hP : 2 ^ 40 ≤ P) (r : ℕ) :
    Z (P := P) r ≤ (1 + ρ) / 512 * (nsum (row r) whi : ℝ) / 2 ^ 80 := by
  have h := cavg_wg_le hP r fun _ => 1
  simp only [Nat.cast_one, mul_one] at h
  exact h

theorem le_Z (hP : 2 ^ 40 ≤ P) (r : ℕ) :
    (1 - ρ) / 512 * (nsum (row r) wlo : ℝ) / 2 ^ 80 ≤ Z (P := P) r := by
  have h := le_cavg_wg hP r fun _ => 1
  simp only [Nat.cast_one, mul_one] at h
  exact h

theorem ratio_up {Xp Xm Z A B ZL ZH : ℝ} (hXp : 0 ≤ Xp) (hZL : 0 < ZL) (h1 : ZL ≤ Z) (h2 : Z ≤ ZH)
    (hA : Xp ≤ A) (hB : B ≤ Xm) (hB0 : 0 ≤ B) : (Xp - Xm) / Z ≤ A / ZL - B / ZH := by
  have hZ : 0 < Z := hZL.trans_le h1
  rw [sub_div]
  have e1 : Xp / Z ≤ A / ZL := div_le_div₀ (hXp.trans hA) hA hZL h1
  have e2 : B / ZH ≤ Xm / Z := div_le_div₀ (hB0.trans hB) hB hZ h2
  linarith

theorem ratio_lo {Xp Xm Z A B ZL ZH : ℝ} (hXm : 0 ≤ Xm) (hZL : 0 < ZL) (h1 : ZL ≤ Z) (h2 : Z ≤ ZH)
    (hA : A ≤ Xp) (hA0 : 0 ≤ A) (hB : Xm ≤ B) : A / ZH - B / ZL ≤ (Xp - Xm) / Z := by
  have hZ : 0 < Z := hZL.trans_le h1
  rw [sub_div]
  have e1 : A / ZH ≤ Xp / Z := div_le_div₀ (hA0.trans hA) hA hZ h2
  have e2 : Xm / Z ≤ B / ZL := div_le_div₀ (hXm.trans hB) hB hZL h1
  linarith

theorem toNat_split (z : ℤ) : (z : ℝ) = (z.toNat : ℝ) - ((-z).toNat : ℝ) := by
  have := Int.toNat_sub_toNat_neg z
  exact_mod_cast this.symm

noncomputable def cpR : ℝ := (1 + ρ) / (1 - ρ)

theorem cavg_pz_split (r : ℕ) (D : ℝ) (hD : 0 < D) (z : RowE → ℤ) :
    cavg (fun w : ZMod P => pj r w * ((z (entry r (arc 512 w)) : ℝ) / D)) =
      (cavg (fun w : ZMod P => wt r (arc 512 w) * ((z (entry r (arc 512 w))).toNat : ℝ)) -
        cavg (fun w : ZMod P => wt r (arc 512 w) * ((-z (entry r (arc 512 w))).toNat : ℝ))) /
        (D * Z (P := P) r) := by
  rw [← cavg_sub]
  have e : ∀ w : ZMod P, pj r w * ((z (entry r (arc 512 w)) : ℝ) / D) =
      (wt r (arc 512 w) * ((z (entry r (arc 512 w))).toNat : ℝ) -
        wt r (arc 512 w) * ((-z (entry r (arc 512 w))).toNat : ℝ)) / (D * Z (P := P) r) := by
    intro w; rw [pj, toNat_split]; field_simp [hD.ne', (Z_pos r).ne']
  simp_rw [e]
  rw [cavg_div_right]

theorem cavg_pz_le (hP : 2 ^ 40 ≤ P) (r : ℕ) (D : ℝ) (hD : 0 < D) (z : RowE → ℤ)
    (hSL : 0 < nsum (row r) wlo) :
    cavg (fun w : ZMod P => pj r w * ((z (entry r (arc 512 w)) : ℝ) / D)) ≤
      ((nsum (row r) fun e => whi e * (z e).toNat : ℕ) : ℝ) / D * cpR / (nsum (row r) wlo : ℝ) -
      ((nsum (row r) fun e => wlo e * (-z e).toNat : ℕ) : ℝ) / D / cpR / (nsum (row r) whi : ℝ) := by
  rw [cavg_pz_split r D hD]
  have hρ : ρ < 1 := by unfold ρ; norm_num
  have hρ0 : 0 < ρ := by unfold ρ; norm_num
  have hSL' : (0 : ℝ) < nsum (row r) wlo := by exact_mod_cast hSL
  have hZL : 0 < D * ((1 - ρ) / 512 * (nsum (row r) wlo : ℝ) / 2 ^ 80) := by
    have : 0 < 1 - ρ := by linarith
    positivity
  have h := ratio_up (Xp := cavg (fun w : ZMod P => wt r (arc 512 w) * ((z (entry r (arc 512 w))).toNat : ℝ)))
    (Xm := cavg (fun w : ZMod P => wt r (arc 512 w) * ((-z (entry r (arc 512 w))).toNat : ℝ)))
    (cavg_nonneg _ fun w => mul_nonneg (wt_pos r _).le (Nat.cast_nonneg _)) hZL
    (mul_le_mul_of_nonneg_left (le_Z hP r) hD.le)
    (mul_le_mul_of_nonneg_left (Z_le hP r) hD.le)
    (cavg_wg_le hP r fun e => (z e).toNat) (le_cavg_wg hP r fun e => (-z e).toNat)
    (by
      have : 0 < 1 - ρ := by linarith
      positivity)
  refine h.trans (le_of_eq ?_)
  have hSH : (0 : ℝ) < nsum (row r) whi := by
    have := (le_Z hP r).trans (Z_le hP r)
    have h0 : 0 < (1 - ρ) / 512 * (nsum (row r) wlo : ℝ) / 2 ^ 80 := by
      have : 0 < 1 - ρ := by linarith
      positivity
    by_contra hc; push Not at hc
    have : (1 + ρ) / 512 * (nsum (row r) whi : ℝ) / 2 ^ 80 ≤ 0 := by
      have : 0 ≤ (1 + ρ) / 512 := by positivity
      have := mul_nonpos_of_nonneg_of_nonpos this hc
      linarith [div_nonpos_of_nonpos_of_nonneg this (by positivity : (0 : ℝ) ≤ 2 ^ 80)]
    linarith
  have h1 : 1 - ρ ≠ 0 := by linarith
  unfold cpR
  field_simp

theorem le_cavg_pz (hP : 2 ^ 40 ≤ P) (r : ℕ) (D : ℝ) (hD : 0 < D) (z : RowE → ℤ)
    (hSL : 0 < nsum (row r) wlo) :
    ((nsum (row r) fun e => wlo e * (z e).toNat : ℕ) : ℝ) / D / cpR / (nsum (row r) whi : ℝ) -
      ((nsum (row r) fun e => whi e * (-z e).toNat : ℕ) : ℝ) / D * cpR / (nsum (row r) wlo : ℝ) ≤
    cavg (fun w : ZMod P => pj r w * ((z (entry r (arc 512 w)) : ℝ) / D)) := by
  rw [cavg_pz_split r D hD]
  have hρ : ρ < 1 := by unfold ρ; norm_num
  have hρ0 : 0 < ρ := by unfold ρ; norm_num
  have hSL' : (0 : ℝ) < nsum (row r) wlo := by exact_mod_cast hSL
  have hZL : 0 < D * ((1 - ρ) / 512 * (nsum (row r) wlo : ℝ) / 2 ^ 80) := by
    have : 0 < 1 - ρ := by linarith
    positivity
  have h := ratio_lo (Xp := cavg (fun w : ZMod P => wt r (arc 512 w) * ((z (entry r (arc 512 w))).toNat : ℝ)))
    (Xm := cavg (fun w : ZMod P => wt r (arc 512 w) * ((-z (entry r (arc 512 w))).toNat : ℝ)))
    (cavg_nonneg _ fun w => mul_nonneg (wt_pos r _).le (Nat.cast_nonneg _)) hZL
    (mul_le_mul_of_nonneg_left (le_Z hP r) hD.le)
    (mul_le_mul_of_nonneg_left (Z_le hP r) hD.le)
    (le_cavg_wg hP r fun e => (z e).toNat)
    (by
      have : 0 < 1 - ρ := by linarith
      positivity)
    (cavg_wg_le hP r fun e => (-z e).toNat)
  refine le_trans (le_of_eq ?_) h
  have hSH : (0 : ℝ) < nsum (row r) whi := by
    have := (le_Z hP r).trans (Z_le hP r)
    have h0 : 0 < (1 - ρ) / 512 * (nsum (row r) wlo : ℝ) / 2 ^ 80 := by
      have : 0 < 1 - ρ := by linarith
      positivity
    by_contra hc; push Not at hc
    have : (1 + ρ) / 512 * (nsum (row r) whi : ℝ) / 2 ^ 80 ≤ 0 := by
      have : 0 ≤ (1 + ρ) / 512 := by positivity
      have := mul_nonpos_of_nonneg_of_nonpos this hc
      linarith [div_nonpos_of_nonpos_of_nonneg this (by positivity : (0 : ℝ) ≤ 2 ^ 80)]
    linarith
  have h1 : 1 - ρ ≠ 0 := by linarith
  unfold cpR
  field_simp

/-! Boundedness `(B)` of `sF, sG, tauR, logb 2 pj` (needed for `A_bound` and `Cover.lean`). -/

def kBd (l : List ℤ) : Bool := l.all fun k => decide (-32768 ≤ k ∧ k ≤ 32768)
def wBd (l : List ℤ) : Bool := l.all fun k => decide (-524288 ≤ k ∧ k ≤ 524288)
theorem kF_bd : kBd kF = true := by decide +kernel
theorem kG_bd : kBd kG = true := by decide +kernel
theorem wF0_bd : wBd wF0 = true := by decide +kernel
theorem wF1_bd : wBd wF1 = true := by decide +kernel
theorem wF2_bd : wBd wF2 = true := by decide +kernel
theorem wF3_bd : wBd wF3 = true := by decide +kernel
theorem wG_bd : wBd wG = true := by decide +kernel

theorem getD_kBd (l : List ℤ) (h : kBd l = true) (i : ℕ) :
    -32768 ≤ l.getD i 0 ∧ l.getD i 0 ≤ 32768 := by
  rw [List.getD_eq_getElem?_getD]
  rcases hi : l[i]? with _ | k
  · simp
  · have hm := List.mem_of_getElem? hi
    simp only [kBd, List.all_eq_true, decide_eq_true_eq] at h
    simpa using h k hm

theorem getD_wBd (l : List ℤ) (h : wBd l = true) (i : ℕ) :
    -524288 ≤ l.getD i 0 ∧ l.getD i 0 ≤ 524288 := by
  rw [List.getD_eq_getElem?_getD]
  rcases hi : l[i]? with _ | k
  · simp
  · have hm := List.mem_of_getElem? hi
    simp only [wBd, List.all_eq_true, decide_eq_true_eq] at h
    simpa using h k hm

/-- (B) The scores lie in `[-8, 8]`. -/
theorem sF_bd (b : ℕ) : |sF b| ≤ 8 := by
  obtain ⟨h1, h2⟩ := getD_kBd kF kF_bd (b % 512)
  have h1' : (-32768 : ℝ) ≤ kF.getD (b % 512) 0 := by exact_mod_cast h1
  have h2' : (kF.getD (b % 512) 0 : ℝ) ≤ 32768 := by exact_mod_cast h2
  rw [sF, abs_le]; constructor <;> [rw [le_div_iff₀ (by norm_num)]; rw [div_le_iff₀ (by norm_num)]] <;> linarith

theorem sG_bd (b : ℕ) : |sG b| ≤ 8 := by
  obtain ⟨h1, h2⟩ := getD_kBd kG kG_bd (b % 512)
  have h1' : (-32768 : ℝ) ≤ kG.getD (b % 512) 0 := by exact_mod_cast h1
  have h2' : (kG.getD (b % 512) 0 : ℝ) ≤ 32768 := by exact_mod_cast h2
  rw [sG, abs_le]; constructor <;> [rw [le_div_iff₀ (by norm_num)]; rw [div_le_iff₀ (by norm_num)]] <;> linarith

theorem wFr_bd (r b : ℕ) : |wFr r b| ≤ 8 := by
  have hb : wBd (wFt (r % 4)) = true := by
    match r % 4 with
    | 0 => exact wF0_bd
    | 1 => exact wF1_bd
    | 2 => exact wF2_bd
    | _ + 3 => exact wF3_bd
  obtain ⟨h1, h2⟩ := getD_wBd (wFt (r % 4)) hb ((b + r / 4) % 512)
  have h1' : (-524288 : ℝ) ≤ (wFt (r % 4)).getD ((b + r / 4) % 512) 0 := by exact_mod_cast h1
  have h2' : ((wFt (r % 4)).getD ((b + r / 4) % 512) 0 : ℝ) ≤ 524288 := by exact_mod_cast h2
  rw [wFr, abs_le]; constructor <;> [rw [le_div_iff₀ (by norm_num)]; rw [div_le_iff₀ (by norm_num)]] <;> linarith

theorem wGr_bd (b : ℕ) : |wGr b| ≤ 8 := by
  obtain ⟨h1, h2⟩ := getD_wBd wG wG_bd (b % 512)
  have h1' : (-524288 : ℝ) ≤ wG.getD (b % 512) 0 := by exact_mod_cast h1
  have h2' : (wG.getD (b % 512) 0 : ℝ) ≤ 524288 := by exact_mod_cast h2
  rw [wGr, abs_le]; constructor <;> [rw [le_div_iff₀ (by norm_num)]; rw [div_le_iff₀ (by norm_num)]] <;> linarith

theorem tauR_bd (r b : ℕ) : |tauR r b| ≤ 16 := by
  have a := wFr_bd r b; have g := wGr_bd b
  rw [abs_le] at a g ⊢; unfold tauR; constructor <;> linarith

theorem logb_Z_bd (r : ℕ) : |logb 2 (Z (P := P) r)| ≤ 16 := by
  have hlo : (2 : ℝ) ^ (-16 : ℝ) ≤ Z (P := P) r := by
    have := cavg_le (fun _ : ZMod P => (2 : ℝ) ^ (-16 : ℝ)) (fun w => wt r (arc 512 w)) fun w =>
      rpow_le_rpow_of_exponent_le (by norm_num) (abs_le.1 (tauR_bd r _)).1
    rwa [cavg_const] at this
  have hhi : Z (P := P) r ≤ (2 : ℝ) ^ (16 : ℝ) := by
    have := cavg_le (fun w => wt r (arc 512 w)) (fun _ : ZMod P => (2 : ℝ) ^ (16 : ℝ)) fun w =>
      rpow_le_rpow_of_exponent_le (by norm_num) (abs_le.1 (tauR_bd r _)).2
    rwa [cavg_const] at this
  rw [abs_le]; constructor
  · rw [le_logb_iff_rpow_le (by norm_num) (Z_pos r)]; exact hlo
  · rw [logb_le_iff_le_rpow (by norm_num) (Z_pos r)]; exact hhi

theorem logb_pj_bd (r : ℕ) (w : ZMod P) : |logb 2 (pj r w)| ≤ 32 := by
  rw [pj, logb_div (wt_pos r _).ne' (Z_pos r).ne', wt, logb_rpow (by norm_num) (by norm_num)]
  have a := tauR_bd r (arc 512 w); have b := logb_Z_bd (P := P) r
  rw [abs_le] at a b ⊢; constructor <;> linarith

/-! The certificate rows, over the reals. -/

noncomputable def Dt (r : ℕ) : ℝ := (Dtn.getD r 0 : ℝ) / 2 ^ 20
noncomputable def At (r : ℕ) : ℝ := (Atn.getD r 0 : ℝ) / 2 ^ 20
noncomputable def Et (r : ℕ) : ℝ := (Etn.getD r 0 : ℝ) / 2 ^ 20

theorem one_sub_ρ : (1 : ℝ) - ρ = 2147483647 / 2 ^ 31 := by unfold ρ; norm_num
theorem cpR_eq : cpR = 2147483649 / 2147483647 := by unfold cpR ρ; norm_num

noncomputable def A0R (r : ℕ) : ℝ :=
  ((nsum (row r) fun e => wlo e * (eKF0 e).toNat : ℕ) : ℝ) / 4096 / cpR / (nsum (row r) whi : ℝ) -
    ((nsum (row r) fun e => whi e * (-eKF0 e).toNat : ℕ) : ℝ) / 4096 * cpR / (nsum (row r) wlo : ℝ)

noncomputable def A1R (r : ℕ) : ℝ :=
  ((nsum (row r) fun e => wlo e * (eKF1 e).toNat : ℕ) : ℝ) / 4096 / cpR / (nsum (row r) whi : ℝ) -
    ((nsum (row r) fun e => whi e * (-eKF1 e).toNat : ℕ) : ℝ) / 4096 * cpR / (nsum (row r) wlo : ℝ)

theorem row_facts (r : ℕ) (hr : r < 2048) :
    0 < nsum (row r) wlo ∧
    (hiL.getD r 0 : ℝ) / 2 ^ 40 ≤ (1 - ρ) * (nsum (row r) wlo : ℝ) / 2 ^ 80 / 512 ∧
    ((nsum (row r) fun e => whi e * (tau e).toNat : ℕ) : ℝ) / 65536 * cpR / (nsum (row r) wlo : ℝ) -
      ((nsum (row r) fun e => wlo e * (-tau e).toNat : ℕ) : ℝ) / 65536 / cpR / (nsum (row r) whi : ℝ) -
      (lj.getD r 0 : ℝ) / 65536 ≤ Dt r ∧
    At r + 1 / 2 ^ 26 ≤ ((4 - r % 4 : ℕ) : ℝ) / 4 * A0R r + ((r % 4 : ℕ) : ℝ) / 4 * A1R r ∧
    At r + 1 / 2 ^ 26 ≤ ((3 - r % 4 : ℕ) : ℝ) / 4 * A0R r + (((r % 4) + 1 : ℕ) : ℝ) / 4 * A1R r ∧
    Et r ≤ ((nsum (row r) fun e => wlo e * (eKG e).toNat : ℕ) : ℝ) / 4096 / cpR / (nsum (row r) whi : ℝ) -
      ((nsum (row r) fun e => whi e * (-eKG e).toNat : ℕ) : ℝ) / 4096 * cpR / (nsum (row r) wlo : ℝ) ∧
    0 ≤ Dt r ∧ At r ≤ Dt r ∧ Et r ≤ Dt r ∧ powHi (lj.getD r 0) (hiL.getD r 0) = true ∧
    (17 : ℝ) / 2 * ((2822 : ℝ) / 100000 - (At r + Et r - Dt r)) ≤ (R1.getD r 0 : ℝ) / 65536 ∧
    (33 : ℝ) / 4 * ((1411 : ℝ) / 22978 * (2 * Dt r - At r - Et r) - (At r + Et r - Dt r)) ≤
      (R2.getD r 0 : ℝ) / 65536 := by
  have h := rowAt_ok r hr
  obtain ⟨lD, lA, lE, llj, -, lR1, lR2, -⟩ := lens2048_ok
  rw [Dtn, length_map_sub24] at lD
  rw [Atn, length_map_sub24] at lA
  rw [Etn, length_map_sub24] at lE
  rw [lj, length_map_sub24] at llj
  rw [R1, length_map_sub24] at lR1
  rw [R2, length_map_sub24] at lR2
  have eD : (Dtnn.getD r 0 : ℤ) - 2 ^ 24 = Dtn.getD r 0 := (getD_map_sub24 Dtnn r (by omega)).symm
  have eA : (Atnn.getD r 0 : ℤ) - 2 ^ 24 = Atn.getD r 0 := (getD_map_sub24 Atnn r (by omega)).symm
  have eE : (Etnn.getD r 0 : ℤ) - 2 ^ 24 = Etn.getD r 0 := (getD_map_sub24 Etnn r (by omega)).symm
  have eL : (ljn.getD r 0 : ℤ) - 2 ^ 24 = lj.getD r 0 := (getD_map_sub24 ljn r (by omega)).symm
  have eR1 : (R1n.getD r 0 : ℤ) - 2 ^ 24 = R1.getD r 0 := (getD_map_sub24 R1n r (by omega)).symm
  have eR2 : (R2n.getD r 0 : ℤ) - 2 ^ 24 = R2.getD r 0 := (getD_map_sub24 R2n r (by omega)).symm
  simp only [rowAt, eD, eA, eE, eL, eR1, eR2, rowOk_eq, checkRowZ, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h1b⟩, h2⟩, h3⟩, h4a⟩, h4b⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩ := h
  unfold Dt At Et A0R A1R
  generalize h_sL : nsum (row r) wlo = sL at h1 h2 h3 h4a h4b h5 ⊢
  generalize h_sH : nsum (row r) whi = sH at h1b h3 h4a h4b h5 ⊢
  generalize h_pH : (nsum (row r) fun e => whi e * (tau e).toNat) = pH at h3 ⊢
  generalize h_nL : (nsum (row r) fun e => wlo e * (-tau e).toNat) = nL at h3 ⊢
  generalize h_a0L : (nsum (row r) fun e => wlo e * (eKF0 e).toNat) = a0L at h4a h4b ⊢
  generalize h_a0H : (nsum (row r) fun e => whi e * (-eKF0 e).toNat) = a0H at h4a h4b ⊢
  generalize h_a1L : (nsum (row r) fun e => wlo e * (eKF1 e).toNat) = a1L at h4a h4b ⊢
  generalize h_a1H : (nsum (row r) fun e => whi e * (-eKF1 e).toNat) = a1H at h4a h4b ⊢
  generalize h_eL : (nsum (row r) fun e => wlo e * (eKG e).toNat) = eL at h5 ⊢
  generalize h_eH : (nsum (row r) fun e => whi e * (-eKG e).toNat) = eH at h5 ⊢
  have hSL : (0 : ℝ) < (sL : ℝ) := by exact_mod_cast h1
  have hSH : (0 : ℝ) < (sH : ℝ) := by exact_mod_cast h1b
  have htm : r % 4 < 4 := Nat.mod_lt r (by norm_num)
  generalize r % 4 = t at h4a h4b htm ⊢
  have h4sub : ((4 - t : ℕ) : ℝ) = 4 - (t : ℝ) := by
    rw [Nat.cast_sub (by omega)]; norm_num
  have h3sub : ((3 - t : ℕ) : ℝ) = 3 - (t : ℝ) := by
    rw [Nat.cast_sub (by omega)]; norm_num
  have h1add : ((t + 1 : ℕ) : ℝ) = (t : ℝ) + 1 := by push_cast; ring
  have c2 : (hiL.getD r 0 : ℝ) * 2 ^ 80 ≤ 2147483647 * (sL : ℝ) := by exact_mod_cast h2
  have c3 : 16 * (pH : ℝ) * (2147483649 * 2147483649) * (sH : ℝ) -
      16 * (nL : ℝ) * (2147483647 * 2147483647) * (sL : ℝ) ≤
      ((Dtn.getD r 0 : ℝ) + 16 * (lj.getD r 0 : ℝ)) * (2147483647 * 2147483649 * (sL : ℝ) * (sH : ℝ)) := by
    have h' := Int.cast_le (R := ℝ).mpr h3; push_cast at h'; linarith
  have c4a : 4 * (64 * (Atn.getD r 0 : ℝ) + 1) * (2147483647 * 2147483649 * (sL : ℝ) * (sH : ℝ)) ≤
      (4 - (t : ℝ)) * (16384 * ((a0L : ℝ) * (2147483647 * 2147483647) * (sL : ℝ) -
        (a0H : ℝ) * (2147483649 * 2147483649) * (sH : ℝ))) +
      (t : ℝ) * (16384 * ((a1L : ℝ) * (2147483647 * 2147483647) * (sL : ℝ) -
        (a1H : ℝ) * (2147483649 * 2147483649) * (sH : ℝ))) := by
    have h' := Int.cast_le (R := ℝ).mpr h4a
    push_cast at h'
    convert h' using 1 <;> ring
  have c4b : 4 * (64 * (Atn.getD r 0 : ℝ) + 1) * (2147483647 * 2147483649 * (sL : ℝ) * (sH : ℝ)) ≤
      (3 - (t : ℝ)) * (16384 * ((a0L : ℝ) * (2147483647 * 2147483647) * (sL : ℝ) -
        (a0H : ℝ) * (2147483649 * 2147483649) * (sH : ℝ))) +
      ((t : ℝ) + 1) * (16384 * ((a1L : ℝ) * (2147483647 * 2147483647) * (sL : ℝ) -
        (a1H : ℝ) * (2147483649 * 2147483649) * (sH : ℝ))) := by
    have h' := Int.cast_le (R := ℝ).mpr h4b
    push_cast at h'
    convert h' using 1 <;> ring
  have c5 : (Etn.getD r 0 : ℝ) * (2147483647 * 2147483649 * (sL : ℝ) * (sH : ℝ)) ≤
      256 * ((eL : ℝ) * (2147483647 * 2147483647) * (sL : ℝ) -
        (eH : ℝ) * (2147483649 * 2147483649) * (sH : ℝ)) := by
    have h' := Int.cast_le (R := ℝ).mpr h5; push_cast at h'; linarith
  have c10 : 17 * (2822 * (2 : ℝ) ^ 20 - 100000 * ((Atn.getD r 0 : ℝ) + (Etn.getD r 0 : ℝ) - (Dtn.getD r 0 : ℝ))) ≤
      3200000 * (R1.getD r 0 : ℝ) := by exact_mod_cast h10
  have c11 : 33 * (1411 * (2 * (Dtn.getD r 0 : ℝ) - (Atn.getD r 0 : ℝ) - (Etn.getD r 0 : ℝ)) -
      22978 * ((Atn.getD r 0 : ℝ) + (Etn.getD r 0 : ℝ) - (Dtn.getD r 0 : ℝ))) ≤
      4 * 22978 * 16 * (R2.getD r 0 : ℝ) := by exact_mod_cast h11
  refine ⟨h1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, h9, ?_, ?_⟩
  · rw [one_sub_ρ]; linarith
  · rw [cpR_eq, sub_le_iff_le_add]
    have hd : (0 : ℝ) < 2 ^ 20 * (2147483647 * 2147483649 * (sL : ℝ) * (sH : ℝ)) := by positivity
    have hdiv := div_le_div_of_nonneg_right c3 hd.le
    refine le_trans (le_of_eq ?_) (hdiv.trans (le_of_eq ?_)) <;> field_simp <;> ring
  · rw [cpR_eq, h4sub]
    have hd : (0 : ℝ) < 4 * 2 ^ 26 * (2147483647 * 2147483649 * (sL : ℝ) * (sH : ℝ)) := by positivity
    have hdiv := div_le_div_of_nonneg_right c4a hd.le
    refine le_trans (le_of_eq ?_) (hdiv.trans (le_of_eq ?_)) <;> field_simp <;> ring
  · rw [cpR_eq, h3sub, h1add]
    have hd : (0 : ℝ) < 4 * 2 ^ 26 * (2147483647 * 2147483649 * (sL : ℝ) * (sH : ℝ)) := by positivity
    have hdiv := div_le_div_of_nonneg_right c4b hd.le
    refine le_trans (le_of_eq ?_) (hdiv.trans (le_of_eq ?_)) <;> field_simp <;> ring
  · rw [cpR_eq]
    have hd : (0 : ℝ) < 2 ^ 20 * (2147483647 * 2147483649 * (sL : ℝ) * (sH : ℝ)) := by positivity
    have hdiv := div_le_div_of_nonneg_right c5 hd.le
    refine le_trans (le_of_eq ?_) (hdiv.trans (le_of_eq ?_)) <;> field_simp <;> ring
  · have : (0 : ℝ) ≤ Dtn.getD r 0 := by exact_mod_cast h6
    positivity
  · have : (Atn.getD r 0 : ℝ) ≤ Dtn.getD r 0 := by exact_mod_cast h7
    linarith [div_le_div_of_nonneg_right this (by norm_num : (0 : ℝ) ≤ 2 ^ 20)]
  · have : (Etn.getD r 0 : ℝ) ≤ Dtn.getD r 0 := by exact_mod_cast h8
    linarith [div_le_div_of_nonneg_right this (by norm_num : (0 : ℝ) ≤ 2 ^ 20)]
  · linarith
  · linarith

/-! (D), (A), (E): entropy and expected scores of the density of sub-arc `r < 2048`. -/

theorem logb_Z (hP : 2 ^ 40 ≤ P) (r : ℕ) (hr : r < 2048) : (lj.getD r 0 : ℝ) / 65536 ≤ logb 2 (Z (P := P) r) := by
  obtain ⟨_, h2, -, -, -, -, -, -, -, h9, -⟩ := row_facts r hr
  have e1 := powHi_spec _ _ h9
  have e2 := le_Z (P := P) hP r
  have : (2 : ℝ) ^ ((lj.getD r 0 : ℤ) / 65536 : ℝ) ≤ Z (P := P) r := by
    refine e1.trans (h2.trans (le_of_eq_of_le ?_ e2)); ring
  rw [le_logb_iff_rpow_le (by norm_num) (Z_pos r)]
  exact this

theorem logb_pj (r : ℕ) (w : ZMod P) : logb 2 (pj r w) = tauR r (arc 512 w) - logb 2 (Z (P := P) r) := by
  rw [pj, logb_div (wt_pos r _).ne' (Z_pos r).ne', wt, logb_rpow (by norm_num) (by norm_num)]

theorem tauR_arc (r : ℕ) (w : ZMod P) : tauR r (arc 512 w) = (tau (entry r (arc 512 w)) : ℝ) / 65536 :=
  tauR_eq r _ (arc_lt 512 (by norm_num) w)

/-- (D) The entropy of the density of sub-arc `r` is at most `Dt r`. -/
theorem D_bound (hP : 2 ^ 40 ≤ P) (r : ℕ) (hr : r < 2048) :
    cavg (fun w : ZMod P => pj r w * logb 2 (pj r w)) ≤ Dt r := by
  obtain ⟨h1, -, h3, -⟩ := row_facts r hr
  have e : ∀ w : ZMod P, pj r w * logb 2 (pj r w) =
      pj r w * ((tau (entry r (arc 512 w)) : ℝ) / 65536) - logb 2 (Z (P := P) r) * pj r w := by
    intro w; rw [logb_pj, tauR_arc]; ring
  simp_rw [e]
  rw [cavg_sub, cavg_mul_left, cavg_pj, mul_one]
  have := cavg_pz_le (P := P) hP r 65536 (by norm_num) tau h1
  have := logb_Z (P := P) hP r hr
  linarith

/-- Exact split of `arc 512 (x + w)` inside 512-arc `b` given `512 * x.val = j * P + qx`. -/
theorem arc512_add_of_split {x w : ZMod P} {j qx b : ℕ}
    (hx : 512 * x.val = j * P + qx) (hqx : qx < P) (hb : arc 512 w = b) :
    (512 * w.val < (b + 1) * P - qx → arc 512 (x + w) = (b + j) % 512) ∧
    ((b + 1) * P - qx ≤ 512 * w.val → arc 512 (x + w) = (b + j + 1) % 512) := by
  have hP := P_pos (P := P)
  have hbw1 : b * P ≤ 512 * w.val := by
    have := Nat.div_mul_le_self (w.val * 512) P
    unfold arc at hb; rw [hb] at this; linarith
  have hbw2 : 512 * w.val < (b + 1) * P := by
    have := Nat.lt_mul_div_succ (w.val * 512) hP
    unfold arc at hb; rw [hb] at this; nlinarith
  have htot : (x.val + w.val) * 512 = 512 * x.val + 512 * w.val := by ring
  have hltM : ∀ V : ℕ, V < P → V * 512 / P < 512 := fun V hV => by
    rw [Nat.div_lt_iff_lt_mul hP]; nlinarith
  have mod_step : ∀ (k : ℕ), k * P ≤ (x.val + w.val) * 512 → (x.val + w.val) * 512 < (k + 1) * P →
      arc 512 (x + w) = k % 512 := by
    intro k hk1 hk2
    unfold arc; rw [ZMod.val_add]
    have hdiv : (x.val + w.val) * 512 / P = k := by
      apply le_antisymm
      · have := (Nat.div_lt_iff_lt_mul hP).mpr hk2; omega
      · exact (Nat.le_div_iff_mul_le hP).mpr hk1
    by_cases hsum : x.val + w.val < P
    · rw [Nat.mod_eq_of_lt hsum, hdiv]
      have hklt : k < 512 := by rw [← hdiv]; exact hltM _ hsum
      exact (Nat.mod_eq_of_lt hklt).symm
    · have hge : P ≤ x.val + w.val := by omega
      obtain ⟨V, hV⟩ : ∃ V, x.val + w.val = V + P := ⟨x.val + w.val - P, by omega⟩
      have hVlt : V < P := by have := x.val_lt; have := w.val_lt; omega
      have hmod : (x.val + w.val) % P = V := by rw [hV, Nat.add_mod_right, Nat.mod_eq_of_lt hVlt]
      rw [hmod]
      have he : (x.val + w.val) * 512 / P = V * 512 / P + 512 := by
        rw [hV, Nat.add_mul, Nat.mul_comm P 512, Nat.add_mul_div_right _ _ hP]
      rw [hdiv] at he
      have hV512 : V * 512 / P < 512 := hltM V hVlt
      rw [he, Nat.add_mod_right, Nat.mod_eq_of_lt hV512]
  have hqle : qx ≤ (b + 1) * P := le_trans hqx.le (Nat.le_mul_of_pos_left P (Nat.succ_pos b))
  constructor
  · intro hlt
    have hlt' : 512 * w.val + qx < (b + 1) * P := by omega
    exact mod_step (b + j) (by nlinarith) (by nlinarith)
  · intro hge
    have hge' : (b + 1) * P ≤ 512 * w.val + qx := by omega
    exact mod_step (b + j + 1) (by nlinarith) (by nlinarith)

/-- Count of `w` in 512-arc `b` satisfying `512 * w.val < (b + 1) * P - qx`. -/
theorem card_sub_arc_eq (b qx : ℕ) (hb : b < 512) (hqx : qx < P) :
    ((univ.filter fun w : ZMod P => arc 512 w = b).filter fun w : ZMod P => 512 * w.val < (b + 1) * P - qx).card =
      ((b + 1) * P - qx + 511) / 512 - (b * P + 511) / 512 := by
  have hP := P_pos (P := P)
  have hbij : ((univ.filter fun w : ZMod P => arc 512 w = b).filter
        fun w : ZMod P => 512 * w.val < (b + 1) * P - qx).card =
      (Ico ((b * P + 511) / 512) (((b + 1) * P - qx + 511) / 512)).card := by
    refine card_bij (fun w _ => w.val) ?_ (fun a _ b _ h => ZMod.val_injective P h) ?_
    · intro w hw
      simp only [mem_filter, mem_univ, true_and] at hw
      have hmem : w.val ∈ (range P).filter (fun v => v * 512 / P = b) := by
        simp only [mem_filter, mem_range]; exact ⟨w.val_lt, hw.1⟩
      rw [filter_arc_eq 512 (by norm_num) b hb, mem_Ico] at hmem
      rw [mem_Ico]
      refine ⟨by rw [Nat.add_sub_assoc (by norm_num : 1 ≤ 512)] at hmem; exact hmem.1, ?_⟩
      rw [← not_le, Nat.div_le_iff_le_mul_add_pred (by norm_num : 0 < 512)]
      omega
    · intro v hv
      rw [mem_Ico] at hv
      have hmid_le : ((b + 1) * P - qx + 511) / 512 ≤ ((b + 1) * P + 511) / 512 :=
        Nat.div_le_div_right (by omega)
      have hmem : v ∈ Ico ((b * P + 512 - 1) / 512) (((b + 1) * P + 512 - 1) / 512) := by
        rw [mem_Ico]; exact ⟨by omega, by omega⟩
      rw [← filter_arc_eq 512 (by norm_num) b hb, mem_filter, mem_range] at hmem
      refine ⟨(v : ZMod P), ?_, by rw [ZMod.val_natCast, Nat.mod_eq_of_lt hmem.1]⟩
      rw [mem_filter, mem_filter]
      refine ⟨⟨mem_univ _, by simp only [arc, ZMod.val_natCast, Nat.mod_eq_of_lt hmem.1, hmem.2]⟩, ?_⟩
      simp only [ZMod.val_natCast, Nat.mod_eq_of_lt hmem.1]
      have hlt := hv.2
      rw [← not_le, Nat.div_le_iff_le_mul_add_pred (by norm_num : 0 < 512)] at hlt
      omega
  rw [hbij, Nat.card_Ico]

private theorem halg_fib (a W C1 C2 F0 F1 Z0 : ℝ) :
    W / Z0 * (C1 * F0 + (C2 - C1) * F1) =
      (1 - a) * (C2 * (W / Z0 * F0)) + a * (C2 * (W / Z0 * F1)) +
      W * (C1 - (1 - a) * C2) * (F0 - F1) / Z0 := by ring

/-- (A) Exact `min-outside-sum` bound: for `x` on sub-arc `r < 2048`,
the expected `F`-score under `pj r` is at least `At r`. -/
theorem A_bound (hP : 2 ^ 40 ≤ P) (r : ℕ) (hr : r < 2048) (x : ZMod P) (hx : arc 2048 x = r) :
    At r ≤ cavg (fun w : ZMod P => pj r w * sF (arc 512 (x + w))) := by
  obtain ⟨hSL, -, -, h4a, h4b, -⟩ := row_facts r hr
  have hPpos := P_pos (P := P)
  have hPr : (0 : ℝ) < P := cast_P_pos
  set j := r / 4 with hj_def
  set t := r % 4 with ht_def
  have hj512 : j < 512 := by omega
  have ht4 : t < 4 := by omega
  have hr_eq : r = 4 * j + t := by omega
  have hx1 : r * P ≤ 2048 * x.val := by
    have := Nat.div_mul_le_self (x.val * 2048) P
    unfold arc at hx; rw [hx] at this; linarith
  have hx2 : 2048 * x.val < (r + 1) * P := by
    have := Nat.lt_mul_div_succ (x.val * 2048) hPpos
    unfold arc at hx; rw [hx] at this; nlinarith
  have hjP : j * P ≤ 512 * x.val := by nlinarith
  set qx := 512 * x.val - j * P with hqx_def
  have hqx_eq : 512 * x.val = j * P + qx := by omega
  have hqx_lo : t * P ≤ 4 * qx := by nlinarith
  have hqx_hi : 4 * qx < (t + 1) * P := by nlinarith
  have hqx_lt : qx < P := by nlinarith
  set α : ℝ := (qx : ℝ) / P with hα_def
  have hα0 : 0 ≤ α := by positivity
  have hα1 : α ≤ 1 := by rw [div_le_one hPr]; exact_mod_cast hqx_lt.le
  have hα_lo : (t : ℝ) / 4 ≤ α := by
    rw [div_le_div_iff₀ (by norm_num) hPr]
    have h' : (t : ℝ) * P ≤ 4 * qx := by exact_mod_cast hqx_lo
    linarith
  have hα_hi : α ≤ ((t + 1 : ℕ) : ℝ) / 4 := by
    rw [div_le_div_iff₀ hPr (by norm_num)]
    have h' : (4 : ℝ) * qx ≤ ((t + 1 : ℕ) : ℝ) * P := by exact_mod_cast hqx_hi.le
    linarith
  have hαP : α * P = qx := by rw [hα_def]; field_simp [hPr.ne']
  -- Step 1: decompose `cavg (pj r * sF(arc 512 (x + ·)))` fiberwise over 512-arcs `b`
  have hfib : cavg (fun w : ZMod P => pj r w * sF (arc 512 (x + w))) =
      ((1 - α) * cavg (fun w : ZMod P => pj r w * sF (arc 512 w + j)) +
        α * cavg (fun w : ZMod P => pj r w * sF (arc 512 w + (j + 1)))) +
      (1 / (P * Z (P := P) r)) * ∑ b ∈ range 512,
        wt r b * ((((univ.filter fun w : ZMod P => arc 512 w = b).filter
          fun w : ZMod P => 512 * w.val < (b + 1) * P - qx).card : ℝ) -
          (1 - α) * (cnt (P := P) 512 b : ℝ)) * (sF (b + j) - sF (b + (j + 1))) := by
    have hZ0 : Z (P := P) r ≠ 0 := (Z_pos r).ne'
    unfold cavg
    -- Expand all three sums over `ZMod P` fiberwise by `arc 512`
    have hL : ∑ w : ZMod P, pj r w * sF (arc 512 (x + w)) =
        ∑ b ∈ range 512, wt r b / Z (P := P) r *
          ((((univ.filter fun w : ZMod P => arc 512 w = b).filter
              fun w : ZMod P => 512 * w.val < (b + 1) * P - qx).card : ℝ) * sF (b + j) +
           ((cnt (P := P) 512 b : ℝ) -
            (((univ.filter fun w : ZMod P => arc 512 w = b).filter
              fun w : ZMod P => 512 * w.val < (b + 1) * P - qx).card : ℝ)) * sF (b + (j + 1))) := by
      rw [← Finset.sum_fiberwise_of_maps_to (s := univ) (t := range 512) (g := arc 512)
        (fun w _ => mem_range.mpr (arc_lt 512 (by norm_num) w))]
      refine sum_congr rfl fun b hb => ?_
      set Sb := univ.filter fun w : ZMod P => arc 512 w = b
      have hcon : ∑ w ∈ Sb, pj r w * sF (arc 512 (x + w)) =
          wt r b / Z (P := P) r * ∑ w ∈ Sb, sF (arc 512 (x + w)) := by
        rw [mul_sum]; refine sum_congr rfl fun w hw => ?_
        have hwb : arc 512 w = b := (mem_filter.mp hw).2
        simp [pj, hwb]
      rw [hcon]; congr 1
      rw [← sum_filter_add_sum_filter_not Sb (fun w : ZMod P => 512 * w.val < (b + 1) * P - qx)]
      have h0 : ∑ w ∈ Sb.filter (fun w : ZMod P => 512 * w.val < (b + 1) * P - qx), sF (arc 512 (x + w)) =
          ((Sb.filter (fun w : ZMod P => 512 * w.val < (b + 1) * P - qx)).card : ℝ) * sF (b + j) := by
        rw [sum_congr rfl (g := fun _ => sF (b + j)) fun w hw => ?_, sum_const, nsmul_eq_mul]
        simp only [mem_filter, Sb, mem_univ, true_and] at hw
        rw [(arc512_add_of_split hqx_eq hqx_lt hw.1).1 hw.2]; unfold sF; rw [Nat.mod_mod]
      have h1 : ∑ w ∈ Sb.filter (fun w : ZMod P => ¬ 512 * w.val < (b + 1) * P - qx), sF (arc 512 (x + w)) =
          ((Sb.filter (fun w : ZMod P => ¬ 512 * w.val < (b + 1) * P - qx)).card : ℝ) * sF (b + (j + 1)) := by
        rw [sum_congr rfl (g := fun _ => sF (b + (j + 1))) fun w hw => ?_, sum_const, nsmul_eq_mul]
        simp only [mem_filter, Sb, mem_univ, true_and] at hw
        rw [(arc512_add_of_split hqx_eq hqx_lt hw.1).2 (by omega)]
        unfold sF; rw [Nat.mod_mod, add_assoc]
      have hcard : ((Sb.filter (fun w : ZMod P => ¬ 512 * w.val < (b + 1) * P - qx)).card : ℝ) =
          (cnt (P := P) 512 b : ℝ) -
            ((Sb.filter (fun w : ZMod P => 512 * w.val < (b + 1) * P - qx)).card : ℝ) := by
        have h' := Finset.sum_filter_add_sum_filter_not Sb
          (fun w : ZMod P => 512 * w.val < (b + 1) * P - qx) (fun _ => (1 : ℝ))
        simp only [sum_const, nsmul_eq_mul, mul_one] at h'
        have hSb : (Sb.card : ℝ) = (cnt (P := P) 512 b : ℝ) := rfl
        linarith
      rw [h0, h1, hcard]
    have hR0 : ∑ w : ZMod P, pj r w * sF (arc 512 w + j) =
        ∑ b ∈ range 512, (cnt (P := P) 512 b : ℝ) * (wt r b / Z (P := P) r * sF (b + j)) := by
      simpa [pj] using sum_step (P := P) 512 (by norm_num) (fun b => wt r b / Z (P := P) r * sF (b + j))
    have hR1 : ∑ w : ZMod P, pj r w * sF (arc 512 w + (j + 1)) =
        ∑ b ∈ range 512, (cnt (P := P) 512 b : ℝ) * (wt r b / Z (P := P) r * sF (b + (j + 1))) := by
      simpa [pj] using sum_step (P := P) 512 (by norm_num) (fun b => wt r b / Z (P := P) r * sF (b + (j + 1)))
    rw [hL, hR0, hR1]
    have hdiv : ∀ (S1 S2 S3 : ℝ), (1 - α) * (S1 / P) + α * (S2 / P) + 1 / (P * Z (P := P) r) * S3 =
        ((1 - α) * S1 + α * S2 + S3 / Z (P := P) r) / P := fun S1 S2 S3 => by field_simp [hPr.ne', hZ0]
    rw [hdiv]; apply congrArg (· / (P : ℝ))
    rw [mul_sum, mul_sum, sum_div, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun b _ => ?_
    exact halg_fib α _ _ _ _ _ _
  -- Step 2: bound the discrepancy term ≥ -1 / 2^26
  have herr_term : -(1 / 2 ^ 26 : ℝ) ≤
      (1 / (P * Z (P := P) r)) * ∑ b ∈ range 512,
        wt r b * ((((univ.filter fun w : ZMod P => arc 512 w = b).filter
          fun w : ZMod P => 512 * w.val < (b + 1) * P - qx).card : ℝ) -
          (1 - α) * (cnt (P := P) 512 b : ℝ)) * (sF (b + j) - sF (b + (j + 1))) := by
    have hperb : ∀ b ∈ range 512,
        -(16 * wt r b) ≤
          wt r b * ((((univ.filter fun w : ZMod P => arc 512 w = b).filter
            fun w : ZMod P => 512 * w.val < (b + 1) * P - qx).card : ℝ) -
            (1 - α) * (cnt (P := P) 512 b : ℝ)) * (sF (b + j) - sF (b + (j + 1))) := by
      intro b hb
      have hb' : b < 512 := mem_range.mp hb
      have hcard0 := card_sub_arc_eq (P := P) b qx hb' hqx_lt
      have hcnt : cnt (P := P) 512 b = ((b + 1) * P + 511) / 512 - (b * P + 511) / 512 := by
        have h512 : ∀ k : ℕ, k * P + 512 - 1 = k * P + 511 := fun k => by omega
        rw [cnt_eq, filter_arc_eq 512 (by norm_num) b hb', Nat.card_Ico, h512, h512]
      set loB := (b * P + 511) / 512 with hloB_def
      set midB := ((b + 1) * P - qx + 511) / 512 with hmidB_def
      set hiB := ((b + 1) * P + 511) / 512 with hhiB_def
      have hbp_ge_qx : qx ≤ (b + 1) * P := le_trans hqx_lt.le (Nat.le_mul_of_pos_left P (Nat.succ_pos b))
      have hlo_le_mid : loB ≤ midB := Nat.div_le_div_right (by
        have : b * P + qx ≤ (b + 1) * P := by rw [Nat.succ_mul]; omega
        omega)
      have hlo_le_hi : loB ≤ hiB := Nat.div_le_div_right (by
        have : b * P ≤ (b + 1) * P := Nat.mul_le_mul_right P (Nat.le_succ b)
        omega)
      have hl1 : (b : ℝ) * P ≤ 512 * loB := by
        have h1 := Nat.lt_mul_div_succ (b * P + 511) (by norm_num : 0 < 512)
        have h2 : b * P ≤ 512 * loB := by rw [hloB_def]; omega
        exact_mod_cast h2
      have hl2 : 512 * (loB : ℝ) ≤ (b : ℝ) * P + 511 := by
        have h1 : 512 * loB ≤ b * P + 511 := by
          rw [hloB_def, Nat.mul_comm]; exact Nat.div_mul_le_self _ _
        exact_mod_cast h1
      have hm1 : ((b : ℝ) + 1) * P - qx ≤ 512 * midB := by
        have h1 := Nat.lt_mul_div_succ ((b + 1) * P - qx + 511) (by norm_num : 0 < 512)
        have hnat : (b + 1) * P - qx ≤ 512 * midB := by rw [hmidB_def]; omega
        have hnatR : (((b + 1) * P - qx : ℕ) : ℝ) ≤ 512 * midB := by exact_mod_cast hnat
        rw [Nat.cast_sub hbp_ge_qx] at hnatR; push_cast at hnatR; exact hnatR
      have hm2 : 512 * (midB : ℝ) ≤ ((b : ℝ) + 1) * P - qx + 511 := by
        have hnat : 512 * midB ≤ (b + 1) * P - qx + 511 := by
          rw [hmidB_def, Nat.mul_comm]; exact Nat.div_mul_le_self _ _
        have hnatR : 512 * (midB : ℝ) ≤ (((b + 1) * P - qx + 511 : ℕ) : ℝ) := by exact_mod_cast hnat
        rw [Nat.cast_add, Nat.cast_sub hbp_ge_qx] at hnatR; push_cast at hnatR; exact hnatR
      have hh1 : ((b : ℝ) + 1) * P ≤ 512 * hiB := by
        have h1 := Nat.lt_mul_div_succ ((b + 1) * P + 511) (by norm_num : 0 < 512)
        have h2 : (b + 1) * P ≤ 512 * hiB := by rw [hhiB_def]; omega
        have h2R : (((b + 1) * P : ℕ) : ℝ) ≤ 512 * hiB := by exact_mod_cast h2
        push_cast at h2R; exact h2R
      have hh2 : 512 * (hiB : ℝ) ≤ ((b : ℝ) + 1) * P + 511 := by
        have hnat : 512 * hiB ≤ (b + 1) * P + 511 := by
          rw [hhiB_def, Nat.mul_comm]; exact Nat.div_mul_le_self _ _
        have hnatR : 512 * (hiB : ℝ) ≤ (((b + 1) * P + 511 : ℕ) : ℝ) := by exact_mod_cast hnat
        push_cast at hnatR; exact hnatR
      have hdiff_eq : ((((univ.filter fun w : ZMod P => arc 512 w = b).filter
            fun w : ZMod P => 512 * w.val < (b + 1) * P - qx).card : ℝ) -
            (1 - α) * (cnt (P := P) 512 b : ℝ)) =
          (midB : ℝ) - ((1 - α) * hiB + α * loB) := by
        rw [hcard0, hcnt, Nat.cast_sub hlo_le_mid, Nat.cast_sub hlo_le_hi]; ring
      have habs_d : |(midB : ℝ) - ((1 - α) * hiB + α * loB)| ≤ 1 := by
        have hconv1 : ((b : ℝ) + 1) * P - qx ≤ 512 * ((1 - α) * hiB + α * loB) := by
          have c1 := mul_le_mul_of_nonneg_left hh1 (by linarith : 0 ≤ 1 - α)
          have c2 := mul_le_mul_of_nonneg_left hl1 hα0
          have hlin : (1 - α) * (((b : ℝ) + 1) * P) + α * ((b : ℝ) * P) = ((b : ℝ) + 1) * P - α * P := by ring
          linarith only [c1, c2, hlin, hαP]
        have hconv2 : 512 * ((1 - α) * hiB + α * loB) ≤ ((b : ℝ) + 1) * P - qx + 511 := by
          have c1 := mul_le_mul_of_nonneg_left hh2 (by linarith : 0 ≤ 1 - α)
          have c2 := mul_le_mul_of_nonneg_left hl2 hα0
          have hlin : (1 - α) * (((b : ℝ) + 1) * P + 511) + α * ((b : ℝ) * P + 511) =
              ((b : ℝ) + 1) * P - α * P + 511 := by ring
          linarith only [c1, c2, hlin, hαP]
        rw [abs_le]; constructor <;> linarith only [hm1, hm2, hconv1, hconv2]
      have hsF_diff : |sF (b + j) - sF (b + (j + 1))| ≤ 16 := by
        have a1 := sF_bd (b + j); have a2 := sF_bd (b + (j + 1))
        rw [abs_le] at a1 a2 ⊢; constructor <;> linarith only [a1.1, a1.2, a2.1, a2.2]
      rw [hdiff_eq]
      have hprod : |((midB : ℝ) - ((1 - α) * hiB + α * loB)) * (sF (b + j) - sF (b + (j + 1)))| ≤ 16 := by
        rw [abs_mul]
        calc _ ≤ 1 * 16 := mul_le_mul habs_d hsF_diff (abs_nonneg _) (by norm_num)
          _ = 16 := by norm_num
      have hneg := (abs_le.mp hprod).1
      have hw0 := (wt_pos r b).le
      have hmul := mul_le_mul_of_nonneg_left hneg hw0
      linarith only [hmul]
    have hsum_le : -(16 * ∑ b ∈ range 512, wt r b) ≤
        ∑ b ∈ range 512, wt r b * ((((univ.filter fun w : ZMod P => arc 512 w = b).filter
          fun w : ZMod P => 512 * w.val < (b + 1) * P - qx).card : ℝ) -
          (1 - α) * (cnt (P := P) 512 b : ℝ)) * (sF (b + j) - sF (b + (j + 1))) := by
      have := sum_le_sum hperb
      rw [sum_neg_distrib, ← mul_sum] at this; exact this
    have hZlb : (1 - ρ) / 512 * ∑ b ∈ range 512, wt r b ≤ Z (P := P) r :=
      le_cavg_arc hP (fun b => wt r b) (fun b => (wt_pos r b).le)
    have hPZ : 0 < P * Z (P := P) r := mul_pos hPr (Z_pos r)
    have hP40 : (2 : ℝ) ^ 40 ≤ P := by exact_mod_cast hP
    have hwt_sum_le : 16 * ∑ b ∈ range 512, wt r b ≤ (1 / 2 ^ 26 : ℝ) * (P * Z (P := P) r) := by
      have h1 : ∑ b ∈ range 512, wt r b ≤ 512 / (1 - ρ) * Z (P := P) r := by
        have hρ1 : 0 < 1 - ρ := by unfold ρ; norm_num
        rw [div_mul_eq_mul_div, le_div_iff₀ hρ1]
        linarith
      have h16 : 16 * (512 / (1 - ρ)) ≤ (1 / 2 ^ 26 : ℝ) * P := by
        have hρ1 : 0 < 1 - ρ := by unfold ρ; norm_num
        unfold ρ at hρ1 ⊢
        nlinarith [div_le_iff₀ hρ1 |>.2 (show 16 * 512 ≤ (1 / 2 ^ 26 : ℝ) * P * (1 - 1 / 2 ^ 31) by nlinarith)]
      calc 16 * ∑ b ∈ range 512, wt r b ≤ 16 * (512 / (1 - ρ) * Z (P := P) r) := by linarith
        _ = (16 * (512 / (1 - ρ))) * Z (P := P) r := by ring
        _ ≤ ((1 / 2 ^ 26 : ℝ) * P) * Z (P := P) r := mul_le_mul_of_nonneg_right h16 (Z_pos r).le
        _ = (1 / 2 ^ 26 : ℝ) * (P * Z (P := P) r) := by ring
    have hPZ0 : (0 : ℝ) ≤ 1 / (P * Z (P := P) r) := div_nonneg zero_le_one hPZ.le
    calc -(1 / 2 ^ 26 : ℝ) = (1 / (P * Z (P := P) r)) * -((1 / 2 ^ 26 : ℝ) * (P * Z (P := P) r)) := by
          have hZ0 := (Z_pos (P := P) r).ne'
          field_simp [hPr.ne', hZ0]
      _ ≤ (1 / (P * Z (P := P) r)) * -(16 * ∑ b ∈ range 512, wt r b) :=
          mul_le_mul_of_nonneg_left (by linarith only [hwt_sum_le]) hPZ0
      _ ≤ _ := mul_le_mul_of_nonneg_left hsum_le hPZ0
  -- Step 3: bound the convex combination `(1 - α) * avg0 + α * avg1 ≥ At r + 1/2^26`
  have havg0 : A0R r ≤ cavg (fun w : ZMod P => pj r w * sF (arc 512 w + j)) :=
    le_cavg_pz (P := P) hP r 4096 (by norm_num) eKF0 hSL
  have havg1 : A1R r ≤ cavg (fun w : ZMod P => pj r w * sF (arc 512 w + (j + 1))) :=
    le_cavg_pz (P := P) hP r 4096 (by norm_num) eKF1 hSL
  have hconv : At r + 1 / 2 ^ 26 ≤ (1 - α) * A0R r + α * A1R r := by
    set lam : ℝ := 4 * α - t
    have hlam0 : 0 ≤ lam := by linarith
    have hlam1 : lam ≤ 1 := by push_cast at hα_hi; linarith
    have heq : (1 - α) * A0R r + α * A1R r =
        (1 - lam) * (((4 - t : ℕ) : ℝ) / 4 * A0R r + (t : ℝ) / 4 * A1R r) +
        lam * (((3 - t : ℕ) : ℝ) / 4 * A0R r + ((t + 1 : ℕ) : ℝ) / 4 * A1R r) := by
      have h4t : ((4 - t : ℕ) : ℝ) = 4 - (t : ℝ) := by rw [Nat.cast_sub (by omega)]; norm_num
      have h3t : ((3 - t : ℕ) : ℝ) = 3 - (t : ℝ) := by rw [Nat.cast_sub (by omega)]; norm_num
      rw [h4t, h3t]; push_cast; simp only [lam]; ring
    rw [heq]
    have c1 := mul_le_mul_of_nonneg_left h4a (by linarith : 0 ≤ 1 - lam)
    have c2 := mul_le_mul_of_nonneg_left h4b hlam0
    linarith
  have hmain : (1 - α) * A0R r + α * A1R r ≤
      (1 - α) * cavg (fun w : ZMod P => pj r w * sF (arc 512 w + j)) +
        α * cavg (fun w : ZMod P => pj r w * sF (arc 512 w + (j + 1))) := by
    have c1 := mul_le_mul_of_nonneg_left havg0 (by linarith : 0 ≤ 1 - α)
    have c2 := mul_le_mul_of_nonneg_left havg1 hα0
    linarith
  rw [hfib]; linarith

/-- (E) The expected `G`-score under the density of sub-arc `r` is at least `Et r`. -/
theorem E_bound (hP : 2 ^ 40 ≤ P) (r : ℕ) (hr : r < 2048) :
    Et r ≤ cavg (fun w : ZMod P => pj r w * sG (arc 512 w)) := by
  obtain ⟨hSL, -, -, -, -, h5, -⟩ := row_facts r hr
  refine h5.trans ((le_cavg_pz (P := P) hP r 4096 (by norm_num) eKG hSL).trans (le_of_eq ?_))
  congr 1; funext w
  rw [sG_entry r _ (arc_lt 512 (by norm_num) w)]

/-- (O) -/
theorem O_bound (r : ℕ) (hr : r < 2048) : 0 ≤ Dt r ∧ At r ≤ Dt r ∧ Et r ≤ Dt r := by
  obtain ⟨-, -, -, -, -, -, h6, h7, h8, -⟩ := row_facts r hr
  exact ⟨h6, h7, h8⟩

/-! (N) normalisation. -/

theorem sumSucc_eq (l : List ℕ) :
    sumSucc l = ∑ b ∈ range l.length, (l.getD b 0 + 1) := by
  induction l with
  | nil => simp [sumSucc]
  | cons a l ih =>
    rw [sumSucc, List.length_cons, sum_range_succ', ih]
    simp [add_comm]

theorem N_F (hP : 2 ^ 40 ≤ P) : cavg (fun y : ZMod P => (2 : ℝ) ^ sF (arc 512 y)) ≤ 1 := by
  refine (cavg_arc_le hP (fun b => (2 : ℝ) ^ sF b) fun b => (rpow_pos_of_pos (by norm_num) _).le).trans ?_
  have hs : ∑ b ∈ range 512, (2 : ℝ) ^ sF b ≤ ∑ b ∈ range 512, ((loF.getD b 0 + 1 : ℕ) : ℝ) / 2 ^ 40 :=
    sum_le_sum fun b hb => by
      have := (powF b (mem_range.mp hb)).2
      rw [sF, Nat.mod_eq_of_lt (mem_range.mp hb)]; exact this
  have hN : ((2 : ℝ) ^ 31 + 1) * ∑ b ∈ range 512, ((loF.getD b 0 + 1 : ℕ) : ℝ) ≤ 512 * 2 ^ 40 * 2 ^ 31 := by
    have h0 := sumF_ok
    rw [sumSucc_eq, loF_len] at h0
    have hR : (2147483649 : ℝ) * ∑ b ∈ range 512, ((loF.getD b 0 + 1 : ℕ) : ℝ) ≤
        512 * 1099511627776 * 2147483648 := by exact_mod_cast h0
    linarith only [hR]
  rw [← sum_div] at hs
  unfold ρ
  have h0 : (0 : ℝ) ≤ (1 + 1 / 2 ^ 31) / 512 := by positivity
  calc (1 + 1 / 2 ^ 31) / 512 * ∑ b ∈ range 512, (2 : ℝ) ^ sF b
      ≤ (1 + 1 / 2 ^ 31) / 512 * ((∑ b ∈ range 512, ((loF.getD b 0 + 1 : ℕ) : ℝ)) / 2 ^ 40) :=
        mul_le_mul_of_nonneg_left hs h0
    _ ≤ 1 := by
        rw [div_mul_div_comm, div_le_one (by positivity)]
        nlinarith

theorem N_G (hP : 2 ^ 40 ≤ P) : cavg (fun y : ZMod P => (2 : ℝ) ^ sG (arc 512 y)) ≤ 1 := by
  refine (cavg_arc_le hP (fun b => (2 : ℝ) ^ sG b) fun b => (rpow_pos_of_pos (by norm_num) _).le).trans ?_
  have hs : ∑ b ∈ range 512, (2 : ℝ) ^ sG b ≤ ∑ b ∈ range 512, ((loG.getD b 0 + 1 : ℕ) : ℝ) / 2 ^ 40 :=
    sum_le_sum fun b hb => by
      have := (powG b (mem_range.mp hb)).2
      rw [sG, Nat.mod_eq_of_lt (mem_range.mp hb)]; exact this
  have hN : ((2 : ℝ) ^ 31 + 1) * ∑ b ∈ range 512, ((loG.getD b 0 + 1 : ℕ) : ℝ) ≤ 512 * 2 ^ 40 * 2 ^ 31 := by
    have h0 := sumG_ok
    rw [sumSucc_eq, loG_len] at h0
    have hR : (2147483649 : ℝ) * ∑ b ∈ range 512, ((loG.getD b 0 + 1 : ℕ) : ℝ) ≤
        512 * 1099511627776 * 2147483648 := by exact_mod_cast h0
    linarith only [hR]
  rw [← sum_div] at hs
  unfold ρ
  have h0 : (0 : ℝ) ≤ (1 + 1 / 2 ^ 31) / 512 := by positivity
  calc (1 + 1 / 2 ^ 31) / 512 * ∑ b ∈ range 512, (2 : ℝ) ^ sG b
      ≤ (1 + 1 / 2 ^ 31) / 512 * ((∑ b ∈ range 512, ((loG.getD b 0 + 1 : ℕ) : ℝ)) / 2 ^ 40) :=
        mul_le_mul_of_nonneg_left hs h0
    _ ≤ 1 := by
        rw [div_mul_div_comm, div_le_one (by positivity)]
        nlinarith

/-! Exact fixed-point cosine bound `cosUBN` and midpoint pairing bound over `M = 2048`. -/

theorem BC_pos : (0 : ℝ) < (BC : ℝ) := by unfold BC; positivity

theorem cos_le_cosTayN (u d : ℕ) (hd : 0 < d) (hud : u ≤ d) :
    cos ((u : ℝ) / d) ≤ (cosTayN u d : ℝ) / BC := by
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have ht0 : 0 ≤ (u : ℝ) / d := by positivity
  have ht1 : (u : ℝ) / d ≤ 1 := by rw [div_le_one hdR]; exact_mod_cast hud
  have hb := cos_bound (x := (u : ℝ) / d) (by rw [abs_of_nonneg ht0]; exact ht1)
  rw [abs_of_nonneg ht0] at hb
  have hcos := (abs_le.mp hb).2
  set u2 := u * u
  set d2 := d * d
  have hsub_le : BC * u2 / (2 * d2) ≤ BC := by
    have h1 : u2 ≤ d2 := Nat.mul_le_mul hud hud
    have h2 : BC * u2 ≤ BC * (2 * d2) := Nat.mul_le_mul_left BC (by omega)
    exact Nat.div_le_of_le_mul (by linarith only [h2])
  have hsub_R : ((BC * u2 / (2 * d2) : ℕ) : ℝ) ≤ (BC : ℝ) * ((u : ℝ) / d) ^ 2 / 2 := by
    have := Nat.cast_div_le (α := ℝ) (m := BC * u2) (n := 2 * d2)
    push_cast at this
    refine this.trans (le_of_eq ?_)
    simp only [u2, d2]; push_cast; field_simp [hdR.ne']
  have hadd_R : (BC : ℝ) * (5 * ((u : ℝ) / d) ^ 4 / 96) ≤
      (((5 * BC * u2 * u2 + 96 * d2 * d2 - 1) / (96 * d2 * d2) : ℕ) : ℝ) := by
    have hpos : 0 < 96 * d2 * d2 := by positivity
    have := ceil_div_ge (5 * BC * u2 * u2) (96 * d2 * d2) hpos
    push_cast at this
    refine le_trans (le_of_eq ?_) this
    simp only [u2, d2]; push_cast; field_simp [hdR.ne']
  have hB := BC_pos
  unfold cosTayN
  rw [le_div_iff₀ hB]
  rw [Nat.cast_add, Nat.cast_sub hsub_le]
  have hcos' : cos ((u : ℝ) / d) ≤ 1 - ((u : ℝ) / d) ^ 2 / 2 + 5 * ((u : ℝ) / d) ^ 4 / 96 := by
    linarith [show 0 ≤ ((u : ℝ) / d) ^ 4 by positivity]
  have := mul_le_mul_of_nonneg_left hcos' hB.le
  linarith

theorem cos_le_cosDblN (k : ℕ) : ∀ (c : ℕ) (t : ℝ), 0 ≤ t → 2 ^ k * t ≤ π / 2 →
    cos t ≤ (c : ℝ) / BC → cos (2 ^ k * t) ≤ (cosDblN k c : ℝ) / BC := by
  induction k with
  | zero => intro c t _ _ hc; simpa [cosDblN] using hc
  | succ k ih =>
    intro c t ht0 ht2 hc
    have hB := BC_pos
    have h2t : 2 * t ≤ π / 2 := by
      have : (2 : ℝ) ≤ 2 ^ (k + 1) := by
        have : 2 ^ 1 ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
        exact_mod_cast this
      nlinarith
    have hct0 : 0 ≤ cos t := cos_nonneg_of_mem_Icc ⟨by linarith [pi_pos], by linarith⟩
    have hc2t0 : 0 ≤ cos (2 * t) := cos_nonneg_of_mem_Icc ⟨by linarith [pi_pos], h2t⟩
    have hsq : cos t ^ 2 ≤ ((c : ℝ) / BC) ^ 2 := pow_le_pow_left₀ hct0 hc 2
    have hdup : cos (2 * t) ≤ 2 * ((c : ℝ) / BC) ^ 2 - 1 := by rw [cos_two_mul]; linarith
    have hge : BC * BC ≤ 2 * c * c := by
      have hgeR : (BC : ℝ) * BC ≤ 2 * (c : ℝ) * c := by
        have : (0 : ℝ) ≤ 2 * ((c : ℝ) / BC) ^ 2 - 1 := hc2t0.trans hdup
        have : (BC : ℝ) ^ 2 ≤ 2 * (c : ℝ) ^ 2 := by
          have := mul_le_mul_of_nonneg_right this (show (0 : ℝ) ≤ BC ^ 2 by positivity)
          field_simp [hB.ne'] at this; linarith
        nlinarith
      exact_mod_cast hgeR
    have hnext : cos (2 * t) ≤ (((2 * c * c - BC * BC + BC - 1) / BC : ℕ) : ℝ) / BC := by
      have hceil := ceil_div_ge (2 * c * c - BC * BC) BC (by unfold BC; positivity)
      rw [Nat.cast_sub hge] at hceil; push_cast at hceil
      refine hdup.trans ?_
      rw [le_div_iff₀ hB]
      have : (2 * ((c : ℝ) / BC) ^ 2 - 1) * BC = (2 * (c : ℝ) * c - BC * BC) / BC := by
        field_simp [hB.ne']
      linarith
    have hexp : (2 : ℝ) ^ (k + 1) * t = 2 ^ k * (2 * t) := by rw [pow_succ]; ring
    have hstep : cosDblStep c = (2 * c * c - BC * BC + BC - 1) / BC := by
      cases c with
      | zero => unfold cosDblStep BC; norm_num
      | succ _ => rfl
    rw [hexp, cosDblN, hstep]
    exact ih _ (2 * t) (by linarith) (by linarith) hnext

/-- Midpoint angle lower bound for sub-arc `r < M` (half-angle `π(r+1/2)/M`). -/
def yMid (M r : ℕ) : ℚ := piL * ((2 * min r (M - 1 - r) + 1 : ℕ) : ℚ) / (2 * M)

theorem cos_le_cosUBN (r : ℕ) (hr : r < 2048) :
    cos ((yMid 2048 r : ℚ) : ℝ) ≤ (cosUBN r : ℝ) / BC := by
  set k := min r (2047 - r)
  have hk : k ≤ 1023 := by omega
  set u := 3141592 * (2 * k + 1)
  set d := 1000000 * 131072
  have hud : u ≤ d := by omega
  have hy_eq : ((yMid 2048 r : ℚ) : ℝ) = 2 ^ 5 * ((u : ℝ) / d) := by
    unfold yMid piL; push_cast [u, d, k]; ring
  have hy_le : 2 ^ 5 * ((u : ℝ) / d) ≤ π / 2 := by
    have hpi := piL_lt
    unfold piL at hpi; push_cast at hpi
    have hkR : (k : ℝ) ≤ 1023 := by exact_mod_cast hk
    have : 2 ^ 5 * ((u : ℝ) / d) = (3141592 / 1000000 : ℝ) * (2 * k + 1) / 4096 := by
      simp only [u, d]; push_cast; ring
    linarith only [this, hpi, hkR]
  rw [hy_eq]
  exact cos_le_cosDblN 5 _ ((u : ℝ) / d) (by positivity) hy_le (cos_le_cosTayN u d (by positivity) hud)

private theorem sum_Ico_refl {a b : ℕ} (f : ℕ → ℝ) :
    ∑ v ∈ Ico a b, f v = ∑ v ∈ Ico a b, f (a + b - 1 - v) := by
  refine sum_bij (fun v _ => a + b - 1 - v) ?_ ?_ ?_ (fun v hv => by rw [mem_Ico] at hv; congr 1; omega)
  · intro v hv; rw [mem_Ico] at hv ⊢; omega
  · intro x hx y hy h; rw [mem_Ico] at hx hy; omega
  · intro v hv; rw [mem_Ico] at hv; exact ⟨a + b - 1 - v, mem_Ico.mpr (by omega), by omega⟩

/-- Exact midpoint pairing bound for `(2 cos(π x / P))^2` averaged over sub-arc `r < 2048`. -/
theorem sum_cos_sq_arc (hP : 2 ^ 40 ≤ P) (r : ℕ) (hr : r < 2048) :
    ∑ x ∈ univ.filter (fun x : ZMod P => arc 2048 x = r), (2 * cos (π * x.val / P)) ^ 2 ≤
      (cnt (P := P) 2048 r : ℝ) * (4 * ((cosUBN r : ℝ) / BC) ^ 2 + 17 / (2048 * 2048)) := by
  have hPpos := P_pos (P := P)
  have hPr : (0 : ℝ) < P := cast_P_pos
  have hP40 : (2 : ℝ) ^ 40 ≤ P := by exact_mod_cast hP
  have h2048 : ∀ k : ℕ, k * P + 2048 - 1 = k * P + 2047 := fun k => by omega
  set lo := (r * P + 2047) / 2048 with hlo_def
  set hi := ((r + 1) * P + 2047) / 2048 with hhi_def
  have hlo_le : lo ≤ hi := Nat.div_le_div_right (by
    have : r * P ≤ (r + 1) * P := Nat.mul_le_mul_right P (Nat.le_succ r)
    omega)
  have hcnt : cnt (P := P) 2048 r = hi - lo := by
    rw [cnt_eq, filter_arc_eq 2048 (by norm_num) r hr, Nat.card_Ico, h2048, h2048, ← hlo_def, ← hhi_def]
  -- Biject the filter onto `Ico lo hi`
  have hbij : ∑ x ∈ univ.filter (fun x : ZMod P => arc 2048 x = r), (2 * cos (π * x.val / P)) ^ 2 =
      ∑ v ∈ Ico lo hi, (2 * cos (π * (v : ℝ) / P)) ^ 2 := by
    refine sum_bij (fun x _ => x.val) ?_ (fun a _ b _ h => ZMod.val_injective P h) ?_ (fun _ _ => rfl)
    · intro x hx
      simp only [mem_filter, mem_univ, true_and] at hx
      have hm : x.val ∈ (range P).filter (fun v => v * 2048 / P = r) :=
        mem_filter.mpr ⟨mem_range.mpr x.val_lt, hx⟩
      rw [filter_arc_eq 2048 (by norm_num) r hr, h2048, h2048, ← hlo_def, ← hhi_def] at hm
      exact hm
    · intro v hv
      have hv' : v ∈ Ico ((r * P + 2048 - 1) / 2048) (((r + 1) * P + 2048 - 1) / 2048) := by
        rw [h2048, h2048, ← hlo_def, ← hhi_def]
        exact hv
      rw [← filter_arc_eq 2048 (by norm_num) r hr, mem_filter, mem_range] at hv'
      refine ⟨(v : ZMod P), ?_, by rw [ZMod.val_natCast, Nat.mod_eq_of_lt hv'.1]⟩
      rw [mem_filter]
      exact ⟨mem_univ _, by simp only [arc, ZMod.val_natCast, Nat.mod_eq_of_lt hv'.1, hv'.2]⟩
  rw [hbij]
  -- Empty interval trivial
  rcases eq_or_lt_of_le hlo_le with heq | hlt
  · rw [heq, Ico_self, sum_empty, hcnt, heq, Nat.sub_self, Nat.cast_zero, zero_mul]
  -- Reflect `v ↦ lo + hi - 1 - v` on `Ico lo hi`
  have hrefl : ∑ v ∈ Ico lo hi, (2 * cos (π * (v : ℝ) / P)) ^ 2 =
      ∑ v ∈ Ico lo hi, (2 * cos (π * ((lo + hi - 1 - v : ℕ) : ℝ) / P)) ^ 2 :=
    sum_Ico_refl (fun v => (2 * cos (π * (v : ℝ) / P)) ^ 2)
  -- Bounds on `lo`, `hi`
  have hlo1 : (r : ℝ) * P ≤ 2048 * lo := by
    have h1 := Nat.lt_mul_div_succ (r * P + 2047) (by norm_num : 0 < 2048)
    have h2 : r * P ≤ 2048 * lo := by rw [hlo_def]; omega
    exact_mod_cast h2
  have hlo2 : 2048 * (lo : ℝ) ≤ (r : ℝ) * P + 2047 := by
    have h2 : 2048 * lo ≤ r * P + 2047 := by
      rw [hlo_def, Nat.mul_comm]; exact Nat.div_mul_le_self _ _
    exact_mod_cast h2
  have hhi1 : ((r : ℝ) + 1) * P ≤ 2048 * hi := by
    have h1 := Nat.lt_mul_div_succ ((r + 1) * P + 2047) (by norm_num : 0 < 2048)
    have h2 : (r + 1) * P ≤ 2048 * hi := by rw [hhi_def]; omega
    have h2R : (((r + 1) * P : ℕ) : ℝ) ≤ 2048 * hi := by exact_mod_cast h2
    push_cast at h2R; exact h2R
  have hhi2 : 2048 * (hi : ℝ) ≤ ((r : ℝ) + 1) * P + 2047 := by
    have h2 : 2048 * hi ≤ (r + 1) * P + 2047 := by
      rw [hhi_def, Nat.mul_comm]; exact Nat.div_mul_le_self _ _
    have h2R : 2048 * (hi : ℝ) ≤ (((r + 1) * P + 2047 : ℕ) : ℝ) := by exact_mod_cast h2
    push_cast at h2R; exact h2R
  set φmid : ℝ := π * ((lo : ℝ) + hi - 1) / (2 * P)
  set yex : ℝ := π * (2 * (r : ℝ) + 1) / (2 * 2048)
  -- Compare `4 cos^2 φmid` with `4 (cosUBN r / BC)^2 + 1 / 2048^2`
  have hmid_diff : |φmid - yex| ≤ π / (2 * P) := by
    have hsum1 : (2 * (r : ℝ) + 1) * P - 2048 ≤ 2048 * ((lo : ℝ) + hi - 1) := by linarith only [hlo1, hhi1]
    have hsum2 : 2048 * ((lo : ℝ) + hi - 1) ≤ (2 * (r : ℝ) + 1) * P + 2048 := by linarith only [hlo2, hhi2]
    have hdiff_eq : φmid - yex = π * (2048 * ((lo : ℝ) + hi - 1) - (2 * (r : ℝ) + 1) * P) / (2048 * (2 * P)) := by
      simp only [φmid, yex]; field_simp [hPr.ne']
    rw [hdiff_eq, abs_div, abs_mul, abs_of_pos pi_pos, abs_of_pos (by positivity : (0 : ℝ) < 2048 * (2 * P))]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have habs : |2048 * ((lo : ℝ) + hi - 1) - (2 * (r : ℝ) + 1) * P| ≤ 2048 := by
      rw [abs_le]; constructor <;> linarith only [hsum1, hsum2]
    have h1 := mul_le_mul_of_nonneg_left habs pi_pos.le
    have h2 := mul_le_mul_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ 2 * P)
    linarith only [h2]
  have hcos_mid : 4 * cos φmid ^ 2 ≤ 4 * ((cosUBN r : ℝ) / BC) ^ 2 + 1 / (2048 * 2048) := by
    have hlip : |cos φmid ^ 2 - cos yex ^ 2| ≤ 2 * |φmid - yex| := by
      rw [show cos φmid ^ 2 - cos yex ^ 2 = (cos φmid - cos yex) * (cos φmid + cos yex) by ring, abs_mul]
      have h1 := abs_cos_sub_cos_le φmid yex
      have h2 : |cos φmid + cos yex| ≤ 2 := by
        have a := abs_cos_le_one φmid; have b := abs_cos_le_one yex
        exact (abs_add_le _ _).trans (by linarith)
      calc _ ≤ |φmid - yex| * 2 := mul_le_mul h1 h2 (abs_nonneg _) (abs_nonneg _)
        _ = 2 * |φmid - yex| := by ring
    have h16 : 8 * (π / (2 * P)) ≤ 1 / (2048 * 2048 : ℝ) := by
      have hpi4 := pi_le_four
      rw [le_div_iff₀ (by positivity)]
      have : 8 * (π / (2 * P)) * (2048 * 2048) = 4 * π * 2048 * 2048 / P := by field_simp [hPr.ne']; ring
      rw [this, div_le_one hPr]; linarith only [hpi4, hP40]
    -- `cos yex ^ 2 ≤ (cosUBN r / BC)^2`
    set k := min r (2047 - r)
    set ysym : ℝ := min yex (π - yex)
    have hcsym : cos yex ^ 2 = cos ysym ^ 2 := by
      rcases min_choice yex (π - yex) with h | h
      · rw [show ysym = yex from h]
      · rw [show ysym = π - yex from h, cos_pi_sub]; ring
    have hyM_le : ((yMid 2048 r : ℚ) : ℝ) ≤ ysym := by
      have hpiL := piL_lt
      have hk1 : (k : ℝ) ≤ r := by exact_mod_cast min_le_left r (2047 - r)
      have hk2 : (k : ℝ) ≤ 2047 - r := by
        have : k ≤ 2047 - r := min_le_right r (2047 - r)
        have e : ((2047 - r : ℕ) : ℝ) = 2047 - (r : ℝ) := by rw [Nat.cast_sub (by omega)]; norm_num
        rw [← e]; exact_mod_cast this
      have hy0 : ((yMid 2048 r : ℚ) : ℝ) = ((piL : ℚ) : ℝ) * (2 * k + 1) / (2 * 2048) := by
        unfold yMid; push_cast [k]; ring
      rw [hy0]; refine le_min ?_ ?_
      · simp only [yex]; apply div_le_div_of_nonneg_right _ (by norm_num)
        nlinarith [pi_pos]
      · have : π - yex = π * (2 * (2047 - (r : ℝ)) + 1) / (2 * 2048) := by simp only [yex]; ring
        rw [this]; apply div_le_div_of_nonneg_right _ (by norm_num)
        nlinarith [pi_pos]
    have hysym_le : ysym ≤ π / 2 := by
      rcases le_total yex (π - yex) with h | h
      · rw [show ysym = yex from min_eq_left h]; linarith
      · rw [show ysym = π - yex from min_eq_right h]; linarith
    have hyM0 : 0 ≤ ((yMid 2048 r : ℚ) : ℝ) := by unfold yMid piL; positivity
    have hcsym0 : 0 ≤ cos ysym := cos_nonneg_of_mem_Icc ⟨by linarith [pi_pos], hysym_le⟩
    have hcc : cos ysym ≤ cos ((yMid 2048 r : ℚ) : ℝ) :=
      cos_le_cos_of_nonneg_of_le_pi hyM0 (by linarith [pi_pos]) hyM_le
    have hsq : cos yex ^ 2 ≤ ((cosUBN r : ℝ) / BC) ^ 2 := by
      rw [hcsym]
      exact pow_le_pow_left₀ hcsym0 (hcc.trans (cos_le_cosUBN r hr)) 2
    have habs_top := (abs_le.mp hlip).2
    nlinarith
  -- Pairwise bound for each `v ∈ Ico lo hi`
  have hpair : ∀ v ∈ Ico lo hi,
      (2 * cos (π * (v : ℝ) / P)) ^ 2 + (2 * cos (π * ((lo + hi - 1 - v : ℕ) : ℝ) / P)) ^ 2 ≤
        2 * (4 * ((cosUBN r : ℝ) / BC) ^ 2 + 17 / (2048 * 2048)) := by
    intro v hv
    rw [mem_Ico] at hv
    set θ1 : ℝ := π * (v : ℝ) / P
    set θ2 : ℝ := π * ((lo + hi - 1 - v : ℕ) : ℝ) / P
    have hθsum : (2 * θ1 + 2 * θ2) / 2 = 2 * φmid := by
      have hcast : ((lo + hi - 1 - v : ℕ) : ℝ) = (lo : ℝ) + hi - 1 - v := by
        rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_add]; simp
      simp only [θ1, θ2, φmid, hcast]; field_simp [hPr.ne']; ring
    set δ : ℝ := (2 * θ1 - 2 * θ2) / 2
    have htrig : (2 * cos θ1) ^ 2 + (2 * cos θ2) ^ 2 =
        8 * cos φmid ^ 2 - 4 * cos (2 * φmid) * (1 - cos δ) := by
      have h1 : (2 * cos θ1) ^ 2 = 2 + 2 * cos (2 * θ1) := by rw [cos_two_mul]; ring
      have h2 : (2 * cos θ2) ^ 2 = 2 + 2 * cos (2 * θ2) := by rw [cos_two_mul]; ring
      have h3 : cos (2 * θ1) + cos (2 * θ2) = 2 * cos (2 * φmid) * cos δ := by
        rw [cos_add_cos, hθsum]
      have h4 : cos (2 * φmid) = 2 * cos φmid ^ 2 - 1 := cos_two_mul φmid
      linarith
    have hδ_le : |δ| ≤ 4 / 2048 := by
      have hcast : ((lo + hi - 1 - v : ℕ) : ℝ) = (lo : ℝ) + hi - 1 - v := by
        rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_add]; simp
      have hδ_eq : δ = π * (2 * (v : ℝ) - ((lo : ℝ) + hi - 1)) / P := by
        simp only [δ, θ1, θ2, hcast]; field_simp [hPr.ne']; ring
      have hv_lo : (lo : ℝ) ≤ v := by exact_mod_cast hv.1
      have hv_hi : (v : ℝ) ≤ (hi : ℝ) - 1 := by
        have h1 : v + 1 ≤ hi := hv.2
        have h2 : (v : ℝ) + 1 ≤ hi := by exact_mod_cast h1
        linarith only [h2]
      have hspan : (hi : ℝ) - lo ≤ P / 2048 + 1 := by linarith only [hlo1, hhi2]
      have habs_lin : |2 * (v : ℝ) - ((lo : ℝ) + hi - 1)| ≤ P / 2048 + 1 := by
        rw [abs_le]; constructor <;> linarith only [hv_lo, hv_hi, hspan]
      rw [hδ_eq, abs_div, abs_mul, abs_of_pos pi_pos, abs_of_pos hPr, div_le_iff₀ hPr]
      have hpi32 : π ≤ 3.2 := by linarith [pi_lt_d2]
      calc π * |2 * (v : ℝ) - ((lo : ℝ) + hi - 1)| ≤ 3.2 * (P / 2048 + 1) :=
            mul_le_mul hpi32 habs_lin (abs_nonneg _) (by norm_num)
        _ ≤ 4 / 2048 * P := by linarith only [hP40]
    have h1cos : 1 - cos δ ≤ δ ^ 2 / 2 := by
      have := one_sub_sq_div_two_le_cos (x := δ); linarith only [this]
    have h1cos0 : 0 ≤ 1 - cos δ := by linarith only [cos_le_one δ]
    have herr_c : -4 * cos (2 * φmid) * (1 - cos δ) ≤ 2 * δ ^ 2 := by
      have hc1 : -1 ≤ cos (2 * φmid) := neg_one_le_cos _
      nlinarith only [hc1, h1cos, h1cos0]
    have hδsq : δ ^ 2 ≤ 16 / (2048 * 2048 : ℝ) := by
      have : |δ| ^ 2 ≤ (4 / 2048 : ℝ) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hδ_le 2
      rw [sq_abs] at this; linarith only [this]
    linarith only [htrig, hcos_mid, herr_c, hδsq]
  -- Sum the pairwise bound and divide by 2
  have h2sum : 2 * ∑ v ∈ Ico lo hi, (2 * cos (π * (v : ℝ) / P)) ^ 2 ≤
      ∑ _v ∈ Ico lo hi, 2 * (4 * ((cosUBN r : ℝ) / BC) ^ 2 + 17 / (2048 * 2048)) := by
    calc 2 * ∑ v ∈ Ico lo hi, (2 * cos (π * (v : ℝ) / P)) ^ 2
        = (∑ v ∈ Ico lo hi, (2 * cos (π * (v : ℝ) / P)) ^ 2) +
          (∑ v ∈ Ico lo hi, (2 * cos (π * ((lo + hi - 1 - v : ℕ) : ℝ) / P)) ^ 2) := by
          rw [← hrefl]; ring
      _ = ∑ v ∈ Ico lo hi, ((2 * cos (π * (v : ℝ) / P)) ^ 2 +
          (2 * cos (π * ((lo + hi - 1 - v : ℕ) : ℝ) / P)) ^ 2) := by rw [← sum_add_distrib]
      _ ≤ _ := sum_le_sum hpair
  rw [sum_const, Nat.card_Ico, nsmul_eq_mul, ← hcnt] at h2sum
  linarith

/-! (Mo1), (Mo2) the two moments over `M = 2048` (`m* = 33793 / 65536`). -/

private theorem momentSumF_eq (C : ℕ) (f : ℕ → ℕ) :
    ∀ (l : List ℕ) (r : ℕ),
      momentSumF C f r l =
        ∑ k ∈ range l.length, (C + 4 * f (r + k) * f (r + k)) * l.getD k 0 := by
  intro l
  induction l with
  | nil => intro r; simp [momentSumF]
  | cons x xs ih =>
    intro r
    rw [momentSumF, ih (r + 1), List.length_cons, Finset.sum_range_succ']
    have hcongr : ∑ k ∈ range xs.length, (C + 4 * f (r + 1 + k) * f (r + 1 + k)) * xs.getD k 0 =
        ∑ k ∈ range xs.length, (C + 4 * f (r + (k + 1)) * f (r + (k + 1))) * (x :: xs).getD (k + 1) 0 := by
      refine Finset.sum_congr rfl fun k _ => ?_
      have hr : r + 1 + k = r + (k + 1) := by omega
      rw [hr]; rfl
    rw [hcongr]; simp [Nat.add_comm]

private theorem momentSumF_zero (C : ℕ) (f : ℕ → ℕ) (l : List ℕ) (hl : l.length = 2048) :
    momentSumF C f 0 l = ∑ r ∈ range 2048, (C + 4 * f r * f r) * l.getD r 0 := by
  rw [momentSumF_eq C f l 0, hl]
  simp only [Nat.zero_add]

theorem moment_facts :
    (∑ r ∈ range 2048, (4 * ((cosUBN r : ℝ) / BC) ^ 2 + 17 / (2048 * 2048)) * (h1.getD r 0 : ℝ)) * (1 + ρM) ≤
      2048 * lm ∧
    (∑ r ∈ range 2048, (4 * ((cosUBN r : ℝ) / BC) ^ 2 + 17 / (2048 * 2048)) * (h2.getD r 0 : ℝ)) * (1 + ρM) ≤
      2048 * lm ∧
    lm * Bp ≤ 2 ^ ((mStar + Kb * T) / T) * expLo 16 ((mStar + Kb * T) % T) := by
  obtain ⟨-, -, -, -, -, -, -, l1, l2⟩ := lens2048_ok
  obtain ⟨a, b, c⟩ := moment_bounds
  rw [momentSumF_zero _ _ h1 l1] at a
  rw [momentSumF_zero _ _ h2 l2] at b
  have hscale : ∀ (hh : List ℕ),
      536870913 * (∑ r ∈ range 2048, (17 * 288230376151711744 + 4 * cosUBN r * cosUBN r) * hh.getD r 0) ≤
        2048 * 536870912 * BC * BC * lm →
      (∑ r ∈ range 2048, (4 * ((cosUBN r : ℝ) / BC) ^ 2 + 17 / (2048 * 2048)) * (hh.getD r 0 : ℝ)) * (1 + ρM) ≤
        2048 * lm := by
    intro hh hnat
    have hR : (536870913 : ℝ) *
        (∑ r ∈ range 2048, (17 * 288230376151711744 + 4 * (cosUBN r : ℝ) * (cosUBN r : ℝ)) * (hh.getD r 0 : ℝ)) ≤
        2048 * 536870912 * (BC : ℝ) * BC * lm := by exact_mod_cast hnat
    have heq : ∑ r ∈ range 2048, (4 * ((cosUBN r : ℝ) / BC) ^ 2 + 17 / (2048 * 2048)) * (hh.getD r 0 : ℝ) =
        (∑ r ∈ range 2048, (17 * 288230376151711744 + 4 * (cosUBN r : ℝ) * (cosUBN r : ℝ)) * (hh.getD r 0 : ℝ)) /
          ((BC : ℝ) * BC) := by
      rw [sum_div]; refine sum_congr rfl fun r _ => ?_
      unfold BC; push_cast; ring
    rw [heq]; unfold ρM
    generalize ∑ r ∈ range 2048,
      (17 * 288230376151711744 + 4 * (cosUBN r : ℝ) * (cosUBN r : ℝ)) * (hh.getD r 0 : ℝ) = S at hR ⊢
    have hB2 : (0 : ℝ) < (BC : ℝ) * BC := mul_pos BC_pos BC_pos
    have hmul : S / ((BC : ℝ) * BC) * (1 + 1 / 2 ^ 29) =
        ((536870913 : ℝ) * S) / (536870912 * ((BC : ℝ) * BC)) := by
      field_simp [hB2.ne']; ring
    rw [hmul, div_le_iff₀ (mul_pos (by norm_num) hB2)]
    linarith only [hR]
  exact ⟨hscale h1 a, hscale h2 b, c⟩

theorem moment_gen (hP : 2 ^ 40 ≤ P) (hh : List ℕ) (R : List ℤ) (e : ℕ → ℝ)
    (hpow : ∀ r < 2048, powHi (R.getD r 0) (hh.getD r 0) = true)
    (he : ∀ r < 2048, e r ≤ (R.getD r 0 : ℝ) / 65536)
    (hs : (∑ r ∈ range 2048, (4 * ((cosUBN r : ℝ) / BC) ^ 2 + 17 / (2048 * 2048)) * (hh.getD r 0 : ℝ)) *
        (1 + ρM) ≤ 2048 * lm) :
    cavg (fun x : ZMod P => (2 * cos (π * x.val / P)) ^ 2 * (2 : ℝ) ^ e (arc 2048 x)) ≤
      (2 : ℝ) ^ ((33793 : ℝ) / 65536) := by
  have hPr : (0 : ℝ) < P := cast_P_pos
  -- Group by `arc 2048 x = r` and apply `sum_cos_sq_arc` on each sub-arc
  have hsum : ∑ x : ZMod P, (2 * cos (π * x.val / P)) ^ 2 * (2 : ℝ) ^ e (arc 2048 x) ≤
      ∑ r ∈ range 2048, (cnt (P := P) 2048 r : ℝ) *
        ((4 * ((cosUBN r : ℝ) / BC) ^ 2 + 17 / (2048 * 2048)) * ((hh.getD r 0 : ℝ) / 2 ^ 40)) := by
    rw [← Finset.sum_fiberwise_of_maps_to (s := univ) (t := range 2048) (g := arc 2048)
      (fun x _ => mem_range.mpr (arc_lt 2048 (by norm_num) x))]
    refine sum_le_sum fun r hr => ?_
    have hr' := mem_range.mp hr
    have c2 : (2 : ℝ) ^ e r ≤ (hh.getD r 0 : ℝ) / 2 ^ 40 :=
      (rpow_le_rpow_of_exponent_le (by norm_num) (he r hr')).trans (powHi_spec _ _ (hpow r hr'))
    calc ∑ x ∈ univ.filter (fun x : ZMod P => arc 2048 x = r),
            (2 * cos (π * x.val / P)) ^ 2 * (2 : ℝ) ^ e (arc 2048 x)
        = (∑ x ∈ univ.filter (fun x : ZMod P => arc 2048 x = r), (2 * cos (π * x.val / P)) ^ 2) *
            (2 : ℝ) ^ e r := by
          rw [sum_mul]; refine sum_congr rfl fun x hx => by rw [(mem_filter.mp hx).2]
      _ ≤ ((cnt (P := P) 2048 r : ℝ) * (4 * ((cosUBN r : ℝ) / BC) ^ 2 + 17 / (2048 * 2048))) *
            ((hh.getD r 0 : ℝ) / 2 ^ 40) :=
          mul_le_mul (sum_cos_sq_arc hP r hr') c2 (rpow_pos_of_pos (by norm_num) _).le (by positivity)
      _ = _ := by ring
  -- Bound `cnt 2048 r / P ≤ (1 + ρM) / 2048`
  have havg : cavg (fun x : ZMod P => (2 * cos (π * x.val / P)) ^ 2 * (2 : ℝ) ^ e (arc 2048 x)) ≤
      (1 + ρM) / 2048 * ∑ r ∈ range 2048,
        ((4 * ((cosUBN r : ℝ) / BC) ^ 2 + 17 / (2048 * 2048)) * ((hh.getD r 0 : ℝ) / 2 ^ 40)) := by
    unfold cavg
    rw [div_le_iff₀ hPr]
    refine hsum.trans ?_
    rw [mul_comm _ (P : ℝ), ← mul_assoc, mul_sum]
    refine sum_le_sum fun r hr => ?_
    have hcb := (cnt_bounds (P := P) 2048 (by norm_num) r (mem_range.mp hr)).2
    have hcbR : (cnt (P := P) 2048 r : ℝ) * 2048 ≤ P + 2048 := by exact_mod_cast hcb
    have hm := M2048_div_P hP
    have hcnt_le : (cnt (P := P) 2048 r : ℝ) ≤ P * ((1 + ρM) / 2048) := by
      rw [div_le_iff₀ hPr] at hm
      linarith only [hcbR, hm]
    exact mul_le_mul_of_nonneg_right hcnt_le
      (mul_nonneg (add_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (by norm_num))
        (div_nonneg (Nat.cast_nonneg _) (by norm_num)))
  refine havg.trans ?_
  have hlm : (lm : ℝ) / 2 ^ 40 ≤ (2 : ℝ) ^ (((33793 : ℤ) : ℝ) / 65536) := by
    have hc := moment_facts.2.2
    have h0 : (0 : ℤ) < (33793 : ℤ) + Kb * T := by unfold Kb T; norm_num
    have hcast : ((33793 : ℤ) + (Kb : ℤ) * (T : ℤ)).toNat = mStar + Kb * T := by
      have heq : (33793 : ℤ) + (Kb : ℤ) * (T : ℤ) = ((mStar + Kb * T : ℕ) : ℤ) := by
        unfold mStar; push_cast; rfl
      rw [heq, Int.toNat_natCast]
    exact lo_le 33793 lm h0 (by rw [hcast]; exact hc)
  push_cast at hlm
  refine le_trans ?_ hlm
  have e : ∑ r ∈ range 2048, ((4 * ((cosUBN r : ℝ) / BC) ^ 2 + 17 / (2048 * 2048)) * ((hh.getD r 0 : ℝ) / 2 ^ 40)) =
      (∑ r ∈ range 2048, (4 * ((cosUBN r : ℝ) / BC) ^ 2 + 17 / (2048 * 2048)) * (hh.getD r 0 : ℝ)) / 2 ^ 40 := by
    rw [sum_div]; refine sum_congr rfl fun r _ => by ring
  rw [e, show ∀ S : ℝ, (1 + ρM) / 2048 * (S / 2 ^ 40) = S * (1 + ρM) / 2048 / 2 ^ 40 from fun S => by ring]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  rw [div_le_iff₀ (by norm_num)]
  linarith

/-- (Mo1) first moment: `avg_x |1 + e(x/P)|² 2^{17/2 (Δ - u)} ≤ 2^{m*}`, `Δ = 2822/100000`, `m* = 33793/65536`. -/
theorem moment1 (hP : 2 ^ 40 ≤ P) :
    cavg (fun x : ZMod P => (2 * cos (π * x.val / P)) ^ 2 *
      (2 : ℝ) ^ ((17 : ℝ) / 2 * ((2822 : ℝ) / 100000 - (At (arc 2048 x) + Et (arc 2048 x) - Dt (arc 2048 x))))) ≤
      (2 : ℝ) ^ ((33793 : ℝ) / 65536) :=
  moment_gen hP h1 R1 (fun r => (17 : ℝ) / 2 * ((2822 : ℝ) / 100000 - (At r + Et r - Dt r)))
    (fun r hr => by
      have h := pow2048At_ok r hr
      simp only [pow2048At, Bool.and_eq_true] at h
      have lR1 : R1n.length = 2048 := by have := lens2048_ok.2.2.2.2.2.1; rw [R1, length_map_sub24] at this; exact this
      rw [R1, getD_map_sub24 R1n r (by omega)]; exact h.1)
    (fun r hr => (row_facts r hr).2.2.2.2.2.2.2.2.2.2.1) moment_facts.1

/-- (Mo2) second moment: `avg_x |1 + e(x/P)|² 2^{33/4 (a v - u)} ≤ 2^{m*}`, `a = Δ/Γ = 1411/22978`. -/
theorem moment2 (hP : 2 ^ 40 ≤ P) :
    cavg (fun x : ZMod P => (2 * cos (π * x.val / P)) ^ 2 *
      (2 : ℝ) ^ ((33 : ℝ) / 4 * ((1411 : ℝ) / 22978 * (2 * Dt (arc 2048 x) - At (arc 2048 x) - Et (arc 2048 x)) -
        (At (arc 2048 x) + Et (arc 2048 x) - Dt (arc 2048 x))))) ≤ (2 : ℝ) ^ ((33793 : ℝ) / 65536) :=
  moment_gen hP h2 R2 (fun r => (33 : ℝ) / 4 * ((1411 : ℝ) / 22978 * (2 * Dt r - At r - Et r) - (At r + Et r - Dt r)))
    (fun r hr => by
      have h := pow2048At_ok r hr
      simp only [pow2048At, Bool.and_eq_true] at h
      have lR2 : R2n.length = 2048 := by have := lens2048_ok.2.2.2.2.2.2.1; rw [R2, length_map_sub24] at this; exact this
      rw [R2, getD_map_sub24 R2n r (by omega)]; exact h.2)
    (fun r hr => (row_facts r hr).2.2.2.2.2.2.2.2.2.2.2) moment_facts.2.1

end SS.Fast.Score

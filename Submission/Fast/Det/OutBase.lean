import Submission.Fast.Det.Jc
import Submission.Fast.Det.SampK
import Submission.Fast.Checksum.Estimator

/-!
# Building blocks for the deterministic checksum output (sub-0.49 retune: `M = 2048`, spread `≤ 620000`)
-/

open Finset Complex SS.Fast.Checksum SS.Fast.Filter SS.Fast.Score

namespace SS.Fast.Det

/-! ## Occurring patterns satisfy `TabOK` -/

private def tabOk2Go : List ℕ → List ℕ → List ℕ → Bool
  | d :: ds, a :: as, e :: es => decide (d + 16777216 ≤ a + e + 620000) && tabOk2Go ds as es
  | [], [], [] => true
  | _, _, _ => false

set_option maxRecDepth 100000 in
private theorem tabOk2Go_true : tabOk2Go Dtnn Atnn Etnn = true := by decide +kernel

private theorem tabOk2Go_getD : ∀ (ds as es : List ℕ) (i : ℕ),
    tabOk2Go ds as es = true → i < ds.length →
    ds.getD i 0 + 16777216 ≤ as.getD i 0 + es.getD i 0 + 620000 := by
  intro ds
  induction ds with
  | nil => intro as es i _ hi; simp at hi
  | cons d ds ih =>
    intro as es i h hi
    cases as with
    | nil => simp [tabOk2Go] at h
    | cons a as =>
      cases es with
      | nil => simp [tabOk2Go] at h
      | cons e es =>
        simp only [tabOk2Go, Bool.and_eq_true, decide_eq_true_eq] at h
        cases i with
        | zero => simpa using h.1
        | succ i => exact ih as es i h.2 (by simpa using hi)

theorem DAE_le (a : ℕ) (ha : a < 2048) : Dz a - Az a - Ez a ≤ 620000 := by
  obtain ⟨lD, lA, lE, -⟩ := lens2048_ok
  rw [Dtn, length_map_sub24] at lD
  rw [Atn, length_map_sub24] at lA
  rw [Etn, length_map_sub24] at lE
  have hnat := tabOk2Go_getD Dtnn Atnn Etnn a tabOk2Go_true (by omega)
  have eD : Dz a = (Dtnn.getD a 0 : ℤ) - 2 ^ 24 := getD_map_sub24 Dtnn a (by omega)
  have eA : Az a = (Atnn.getD a 0 : ℤ) - 2 ^ 24 := getD_map_sub24 Atnn a (by omega)
  have eE : Ez a = (Etnn.getD a 0 : ℤ) - 2 ^ 24 := getD_map_sub24 Etnn a (by omega)
  omega

variable {P : ℕ} [NeZero P] {q d s : ℕ}

theorem tabOK_patOf (x : Co q d s → ZMod P) : TabOK (patOf x) := by
  intro j
  rw [SD_patOf, SA_patOf, SE_patOf]
  unfold bsum
  rw [← sum_sub_distrib, ← sum_sub_distrib]
  have : ∑ i, (Dz (arc 2048 (blk x j i)) - Az (arc 2048 (blk x j i)) - Ez (arc 2048 (blk x j i))) ≤
      ∑ _i : Fin d, (620000 : ℤ) := sum_le_sum fun i _ => DAE_le _ (arc_lt' _)
  simpa [mul_comm] using this

theorem Vt_zero_of_not (b φ : Co q d s → ZMod P) (ω : LI q d → Option (ZMod P)) (ρ : ZMod P) (pt : Pat q d)
    (h : ¬(Valid pt ∧ TabOK pt)) : Vt b φ ω ρ pt = 0 := by
  classical
  unfold Vt
  refine sum_eq_zero fun k _ => ?_
  rw [if_neg]
  rintro ⟨hp, _⟩
  exact h ⟨hp ▸ valid_patOf _, hp ▸ tabOK_patOf _⟩

/-! ## Fixed-point arithmetic on sums -/

theorem toC_add (F : ℕ) (u v : ℤ × ℤ) : toC F (u + v) = toC F u + toC F v := by
  apply Complex.ext <;> simp [toC] <;> ring

theorem toC_zero (F : ℕ) : toC F 0 = 0 := by
  apply Complex.ext <;> simp [toC]

theorem toC_sum {ι : Type*} (F : ℕ) (s : Finset ι) (a : ι → ℤ × ℤ) :
    toC F (∑ i ∈ s, a i) = ∑ i ∈ s, toC F (a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [toC_zero]
  | insert x s hx ih => rw [sum_insert hx, sum_insert hx, toC_add, ih]

/-- Scaling by a natural number. -/
def smulZ (c : ℕ) (z : ℤ × ℤ) : ℤ × ℤ := ((c : ℤ) * z.1, (c : ℤ) * z.2)

theorem toC_smulZ (F c : ℕ) (z : ℤ × ℤ) : toC F (smulZ c z) = (c : ℂ) * toC F z := by
  apply Complex.ext <;> simp [toC, smulZ] <;> ring

/-- Floor division by a natural number. -/
def dvZ (z : ℤ × ℤ) (m : ℕ) : ℤ × ℤ := (z.1 / (m : ℤ), z.2 / (m : ℤ))

theorem dvZ_err (F : ℕ) (z : ℤ × ℤ) (m : ℕ) (hm : 0 < m) :
    ‖toC F (dvZ z m) - toC F z / m‖ ≤ 2 / 2 ^ F := by
  have hm' : (0 : ℤ) < m := by exact_mod_cast hm
  have hmr : (0 : ℝ) < m := by exact_mod_cast hm
  have hK : (0 : ℝ) < 2 ^ F := by positivity
  refine le_trans (toC_sub_norm F _ _) ?_
  have hre : (toC F z / m).re = (z.1 : ℝ) / 2 ^ F / m := by
    simp [toC, Complex.div_re]; field_simp
  have him : (toC F z / m).im = (z.2 : ℝ) / 2 ^ F / m := by
    simp [toC, Complex.div_im]; field_simp
  rw [hre, him]
  have e1 : (2 : ℝ) ^ F * ((z.1 : ℝ) / 2 ^ F / m) = (z.1 : ℝ) / (m : ℤ) := by push_cast; field_simp
  have e2 : (2 : ℝ) ^ F * ((z.2 : ℝ) / 2 ^ F / m) = (z.2 : ℝ) / (m : ℤ) := by push_cast; field_simp
  simp only [dvZ]
  rw [e1, e2]
  have h1 := floor_div_err z.1 m hm'
  have h2 := floor_div_err z.2 m hm'
  exact div_le_div_of_nonneg_right (by linarith) hK.le

theorem sum_err {ι : Type*} (F : ℕ) (s : Finset ι) (a : ι → ℤ × ℤ) (v : ι → ℂ) (ε : ℝ)
    (h : ∀ i ∈ s, ‖toC F (a i) - v i‖ ≤ ε) :
    ‖toC F (∑ i ∈ s, a i) - ∑ i ∈ s, v i‖ ≤ s.card * ε := by
  rw [toC_sum, ← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ i ∈ s, ‖toC F (a i) - v i‖ ≤ ∑ _i ∈ s, ε := sum_le_sum h
    _ = s.card * ε := by rw [sum_const, nsmul_eq_mul]

/-! ## The fixed-point Fourier coefficient -/

section
variable {n : ℕ} (e : Fin n ≃ Co q d s) (F L : ℕ)

/-- The pairs `(φ_i, b_i)` in the machine's coordinate order. -/
def clist (b φ : Co q d s → ZMod P) : List (ℕ × ℕ) :=
  (List.finRange n).map fun i => ((φ (e i)).val, (b (e i)).val)

/-- `≈ 2^F J(k) / 2^n`. -/
def pJ (b φ : Co q d s → ZMod P) (ρ : ZMod P) (k : ℕ) : ℤ × ℤ := jcA F L P ρ.val k (clist e b φ)

/-- The error bound of one coefficient. -/
noncomputable def Dz' (F L : ℕ) : ℝ := 30 * L / 2 ^ F + 7 / 2 ^ L + 4 / 2 ^ F

theorem Dz'_nonneg (F L : ℕ) : 0 ≤ Dz' F L := by unfold Dz'; positivity

theorem pJ_err (b φ : Co q d s → ZMod P) (ρ k : ZMod P) (hF : 8 ≤ F) (hL : 30 * L ≤ 2 ^ F)
    (hD : ((n : ℝ) + 1) * Dz' F L ≤ 1) :
    ‖toC F (pJ e F L b φ ρ k.val) - Jc b φ ρ k / 2 ^ n‖ ≤ ((n : ℝ) + 1) * Dz' F L := by
  have hlen : (clist e b φ).length = n := by simp [clist]
  have h := jcA_err F L P ρ.val k.val hF hL (clist e b φ) (by rw [hlen]; exact hD)
  rw [hlen] at h
  have hprod : ((clist e b φ).map fun ab => (1 + cis1 ((linM P ab.1 k.val ab.2 : ℝ) / P)) / 2).prod =
      ∏ c, (1 + ee (φ c + k * b c)) / 2 := by
    unfold clist
    rw [List.map_map, ← List.ofFn_eq_map, List.prod_ofFn]
    simp only [Function.comp_apply, linM_val, ← ee_eq_cis1]
    exact Equiv.prod_comp e (fun c => (1 + ee (φ c + k * b c)) / 2)
  rw [hprod, negM_val, ← ee_eq_cis1] at h
  unfold pJ Jc
  convert h using 3
  rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, ← Fintype.card_congr e, Fintype.card_fin,
    mul_div_assoc]
  rfl

end

end SS.Fast.Det

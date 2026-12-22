import Submission.Fast.Checksum.Expo

/-!
# The good event

Caps: `capS = |Pat| 2^{ε n} 2^{τ n + 3 ε q d + q + 2}` for both lists and
`capM π = |Pat| 2^{ε n} 2 P 2^{-α U/2^20 + 4 ε q d + q}` for the matches of pattern `π`.
`Good` says every valid pattern is under its caps; by Markov and a union bound over patterns,
`Pr_{φ,ω}[¬Good] ≤ 3 · 2^{-ε n}`.
-/

open Finset Real SS.Fast.Filter SS.Fast.Score

namespace SS.Fast.Checksum

variable {P : ℕ} [NeZero P] {q d s : ℕ}

section
variable (P q d s)

noncomputable def capS : ℝ :=
  Fintype.card (Pat q d) * (2 : ℝ) ^ ((εq : ℝ) * nn (q := q) (d := d) s) *
    (2 : ℝ) ^ ((τq : ℝ) * nn (q := q) (d := d) s + (3 * εq * q * d + q) + 2)

noncomputable def capM (pt : Pat q d) : ℝ :=
  Fintype.card (Pat q d) * (2 : ℝ) ^ ((εq : ℝ) * nn (q := q) (d := d) s) *
    (2 * P * (2 : ℝ) ^ (-((αq s pt : ℝ) * (Uz pt : ℝ) / 2 ^ 20) + 4 * εq * q * d + q))

end

/-- Every valid pattern is under its caps. -/
def Good (b φ : Co q d s → ZMod P) (ω : LI q d → Option (ZMod P)) : Prop :=
  ∀ pt : Pat q d, Valid pt → (nHi b φ ω pt : ℝ) ≤ capS q d s ∧ (nLo b ω pt : ℝ) ≤ capS q d s ∧
    (nM b φ ω pt : ℝ) ≤ capM P q d s pt

instance : Nonempty (Pat q d) :=
  ⟨fun _ => let z : Fin (Cc d) := ⟨0, by unfold Cc; positivity⟩; (z, z, z)⟩

theorem card_Pat_pos : (0 : ℝ) < Fintype.card (Pat q d) := by
  exact_mod_cast Fintype.card_pos

theorem capS_pos : 0 < capS q d s := by unfold capS; have := card_Pat_pos (q := q) (d := d); positivity
theorem capM_pos (pt : Pat q d) : 0 < capM P q d s pt := by
  unfold capM; have := card_Pat_pos (q := q) (d := d); have := hP0 (P := P); positivity

theorem one_le_div_of_lt {X c : ℝ} (hc : 0 < c) (h : c < X) : 1 ≤ X / c := by
  rw [le_div_iff₀ hc]; linarith

open Classical in
/-- Pointwise union bound. -/
theorem bad_le (b φ : Co q d s → ZMod P) (ω : LI q d → Option (ZMod P)) :
    (if Good b φ ω then (0 : ℝ) else 1) ≤
      ∑ pt : Pat q d, if Valid pt then ((nHi b φ ω pt : ℝ) / capS q d s + (nLo b ω pt : ℝ) / capS q d s +
        (nM b φ ω pt : ℝ) / capM P q d s pt) else 0 := by
  have hS := capS_pos (q := q) (d := d) (s := s)
  have hnn : ∀ pt : Pat q d, 0 ≤ (if Valid pt then ((nHi b φ ω pt : ℝ) / capS q d s + (nLo b ω pt : ℝ) / capS q d s +
        (nM b φ ω pt : ℝ) / capM P q d s pt) else 0) := fun pt => by
    have := capM_pos (P := P) (q := q) (d := d) (s := s) pt
    split_ifs <;> positivity
  split_ifs with hG
  · exact sum_nonneg fun pt _ => hnn pt
  · unfold Good at hG; push_neg at hG
    obtain ⟨pt, hv, hbad⟩ := hG
    refine le_trans ?_ (single_le_sum (fun pt _ => hnn pt) (mem_univ pt))
    rw [if_pos hv]
    have hM := capM_pos (P := P) (q := q) (d := d) (s := s) pt
    have a1 : 0 ≤ (nHi b φ ω pt : ℝ) / capS q d s := by positivity
    have a2 : 0 ≤ (nLo b ω pt : ℝ) / capS q d s := by positivity
    have a3 : 0 ≤ (nM b φ ω pt : ℝ) / capM P q d s pt := by positivity
    by_cases h1 : (nHi b φ ω pt : ℝ) ≤ capS q d s
    · by_cases h2 : (nLo b ω pt : ℝ) ≤ capS q d s
      · have h3 := one_le_div_of_lt hM (hbad h1 h2); linarith
      · have := one_le_div_of_lt hS (lt_of_not_ge h2); linarith
    · have := one_le_div_of_lt hS (lt_of_not_ge h1); linarith

open Classical in
/-- `Pr[¬Good] ≤ 3 · 2^{-ε n}`. -/
theorem bad_prob (hP : 2 ^ 40 ≤ P) (hPlo : (2 : ℝ) ^ ((τq : ℝ) * nn (q := q) (d := d) s + 1) ≤ P)
    (hPup : (P : ℝ) ≤ (2 : ℝ) ^ ((ηq : ℝ) * nn (q := q) (d := d) s + 1)) (b : Co q d s → ZMod P) :
    PE (unifP (P := P) (Co q d s)) (fun φ => PE (labLaw (P := P) (q := q) (d := d) s)
      (fun ω => if Good b φ ω then (0 : ℝ) else 1)) ≤
      3 * (2 : ℝ) ^ (-((εq : ℝ) * nn (q := q) (d := d) s)) := by
  have hL := labLaw_law (P := P) (q := q) (d := d) (s := s)
  have hU := unifP_law (P := P) (Co q d s)
  have hS := capS_pos (q := q) (d := d) (s := s)
  set K : ℝ := (Fintype.card (Pat q d) : ℝ) * (2 : ℝ) ^ ((εq : ℝ) * nn (q := q) (d := d) s) with hK
  have hK0 : 0 < K := by have := card_Pat_pos (q := q) (d := d); positivity
  -- per-pattern bound on the expected ratio sum
  have per : ∀ pt : Pat q d, PE (unifP (P := P) (Co q d s)) (fun φ => PE (labLaw (P := P) (q := q) (d := d) s)
      (fun ω => if Valid pt then ((nHi b φ ω pt : ℝ) / capS q d s + (nLo b ω pt : ℝ) / capS q d s +
        (nM b φ ω pt : ℝ) / capM P q d s pt) else 0)) ≤ 3 / K := by
    intro pt
    by_cases hv : Valid pt
    · simp only [if_pos hv, div_eq_mul_inv]
      have hM := capM_pos (P := P) (q := q) (d := d) (s := s) pt
      -- split the three terms
      have e : ∀ φ, PE (labLaw (P := P) (q := q) (d := d) s) (fun ω => (nHi b φ ω pt : ℝ) * (capS q d s)⁻¹ +
          (nLo b ω pt : ℝ) * (capS q d s)⁻¹ + (nM b φ ω pt : ℝ) * (capM P q d s pt)⁻¹) =
          (capS q d s)⁻¹ * PE (labLaw (P := P) (q := q) (d := d) s) (fun ω => (nHi b φ ω pt : ℝ)) +
          (capS q d s)⁻¹ * PE (labLaw (P := P) (q := q) (d := d) s) (fun ω => (nLo b ω pt : ℝ)) +
          (capM P q d s pt)⁻¹ * PE (labLaw (P := P) (q := q) (d := d) s) (fun ω => (nM b φ ω pt : ℝ)) := by
        intro φ
        rw [← PE_smul, ← PE_smul, ← PE_smul, ← PE_add, ← PE_add]
        congr 1; ext ω; ring
      simp_rw [e]
      rw [PE_add, PE_add, PE_smul, PE_smul]
      have b1 : PE (unifP (P := P) (Co q d s)) (fun φ => (capS q d s)⁻¹ *
          PE (labLaw (P := P) (q := q) (d := d) s) (fun ω => (nHi b φ ω pt : ℝ))) ≤ 1 / K := by
        refine (PE_mono hU fun φ => ?_).trans (PE_const hU _).le
        rw [inv_mul_le_iff₀ hS]
        refine (size_hi hP hPup b φ pt hv).trans (le_of_eq ?_)
        unfold capS; rw [← hK]; field_simp
      have b2 : PE (unifP (P := P) (Co q d s)) (fun φ => (capS q d s)⁻¹ *
          PE (labLaw (P := P) (q := q) (d := d) s) (fun ω => (nLo b ω pt : ℝ))) ≤ 1 / K := by
        refine (PE_mono hU fun φ => ?_).trans (PE_const hU _).le
        rw [inv_mul_le_iff₀ hS]
        refine (size_lo hP b pt hv).trans ?_
        unfold capS; rw [← hK, rpow2_add_one, rpow2_add_two]
        set y := (2 : ℝ) ^ ((τq : ℝ) * nn (q := q) (d := d) s + (3 * εq * q * d + q))
        have : 0 < y := Real.rpow_pos_of_pos two_pos _
        rw [show K * (4 * y) * (1 / K) = 4 * y by field_simp]
        linarith
      have b3 : (capM P q d s pt)⁻¹ * PE (unifP (P := P) (Co q d s)) (fun φ =>
          PE (labLaw (P := P) (q := q) (d := d) s) (fun ω => (nM b φ ω pt : ℝ))) ≤ 1 / K := by
        rw [inv_mul_le_iff₀ hM]
        refine (size_m hP hPlo b pt hv).trans (le_of_eq ?_)
        unfold capM; rw [← hK]; field_simp
      rw [PE_smul] at b1 b2 ⊢
      simp only [one_div] at b1 b2 b3 ⊢
      linarith
    · simp only [if_neg hv]
      rw [PE_const hU, PE_const hL]
      have : 0 < 3 / K := by positivity
      linarith
  calc _ ≤ PE (unifP (P := P) (Co q d s)) (fun φ => PE (labLaw (P := P) (q := q) (d := d) s)
        (fun ω => ∑ pt : Pat q d, if Valid pt then ((nHi b φ ω pt : ℝ) / capS q d s + (nLo b ω pt : ℝ) / capS q d s +
          (nM b φ ω pt : ℝ) / capM P q d s pt) else 0)) :=
        PE_mono hU fun φ => PE_mono hL fun ω => bad_le b φ ω
    _ = ∑ pt : Pat q d, PE (unifP (P := P) (Co q d s)) (fun φ => PE (labLaw (P := P) (q := q) (d := d) s)
        (fun ω => if Valid pt then ((nHi b φ ω pt : ℝ) / capS q d s + (nLo b ω pt : ℝ) / capS q d s +
          (nM b φ ω pt : ℝ) / capM P q d s pt) else 0)) := by
        simp_rw [PE_sum]
    _ ≤ ∑ _pt : Pat q d, 3 / K := sum_le_sum fun pt _ => per pt
    _ = 3 * (2 : ℝ) ^ (-((εq : ℝ) * nn (q := q) (d := d) s)) := by
        rw [sum_const, card_univ, nsmul_eq_mul, hK, Real.rpow_neg (by norm_num)]
        have := card_Pat_pos (q := q) (d := d)
        field_simp

end SS.Fast.Checksum

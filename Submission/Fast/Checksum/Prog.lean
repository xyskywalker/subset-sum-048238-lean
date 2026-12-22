import Submission.Fast.Checksum.Total
import Submission.Fast.Checksum.Draw

/-!
# The checksum stage as a program

The stage draws phases, labels and sample indices with given coordinate samplers, then runs a deterministic
routine `out`. Assumptions: the samplers reach their laws up to a factor `c` (the index sampler only on the good
event, where the routine knows the true match counts), and on the good event the routine's value is within `η` of
the estimate `est`. Then the stage misses `Vc` by `δ + η` or more (or fails) with probability at most
`(1 - c^{#draws})` plus the ideal bad probability bounded in `chk_bad`.
-/

open Finset SS.Prob SS.Prob.Prog SS.Fast.Checksum

namespace SS.Fast

variable {w : ℕ}

theorem E_obind_eq {α β : Type} (p : Prog (BitVec w) (Option α)) (k : α → Prog (BitVec w) (Option β))
    (g : Option β → ℝ) : E (obind p k) g = E p (fun o => o.elim (g none) (fun x => E (k x) g)) := by
  unfold obind; rw [E_bind]; congr 1; funext o; cases o <;> rfl

section
variable {P : ℕ} [NeZero P] {q d s : ℕ}

/-- The checksum stage. -/
def chkProg {nC nL nI N MM : ℕ} (eC : Co q d s ≃ Fin nC) (eL : LI q d ≃ Fin nL)
    (eI : Pat q d × Fin N ≃ Fin nI)
    (pφ : Co q d s → Prog (BitVec w) (Option (ZMod P)))
    (pω : LI q d → Prog (BitVec w) (Option (Option (ZMod P))))
    (pI : (Co q d s → ZMod P) → (LI q d → Option (ZMod P)) → Pat q d × Fin N → Prog (BitVec w) (Option (Fin MM)))
    (out : (Co q d s → ZMod P) → (LI q d → Option (ZMod P)) → (Pat q d × Fin N → Fin MM) → Option ℂ) :
    Prog (BitVec w) (Option ((Co q d s → ZMod P) × ℂ)) :=
  obind (drawFun eC pφ) fun φ => obind (drawFun eL pω) fun ω => obind (drawFun eI (pI φ ω)) fun idx =>
    ret ((out φ ω idx).map fun z => (φ, z))

open Classical in
/-- **The checksum stage misses with small probability.** -/
theorem chkProg_bad {nC nL nI N MM : ℕ} (eC : Co q d s ≃ Fin nC) (eL : LI q d ≃ Fin nL)
    (eI : Pat q d × Fin N ≃ Fin nI)
    (pφ : Co q d s → Prog (BitVec w) (Option (ZMod P)))
    (pω : LI q d → Prog (BitVec w) (Option (Option (ZMod P))))
    (pI : (Co q d s → ZMod P) → (LI q d → Option (ZMod P)) → Pat q d × Fin N → Prog (BitVec w) (Option (Fin MM)))
    (out : (Co q d s → ZMod P) → (LI q d → Option (ZMod P)) → (Pat q d × Fin N → Fin MM) → Option ℂ)
    (b : Co q d s → ZMod P) (ρ : ZMod P) (hN : 0 < N)
    (hMM1 : 0 < MM) (hMM : ∀ φ ω, Good b φ ω → ∀ pt, Valid pt → TabOK pt → Mc1 b φ ω pt ≤ MM) (en : ∀ φ ω pt, Mt b φ ω pt ≃ Fin (Mc b φ ω pt))
    (c : ℝ) (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (hφ : ∀ i (f : Option (ZMod P) → ℝ), (∀ o, 0 ≤ f o) →
      c * ∑ x, unifP (P := P) (Co q d s) i x * f (some x) ≤ E (pφ i) f)
    (hω : ∀ i (f : Option (Option (ZMod P)) → ℝ), (∀ o, 0 ≤ f o) →
      c * ∑ x, labLaw (P := P) (q := q) (d := d) s i x * f (some x) ≤ E (pω i) f)
    (hI : ∀ φ ω, Good b φ ω → ∀ i (f : Option (Fin MM) → ℝ), (∀ o, 0 ≤ f o) →
      c * ∑ x, sLaw b φ ω N MM i x * f (some x) ≤ E (pI φ ω i) f)
    {η : ℝ} (hout : ∀ φ ω idx, Good b φ ω → ∃ z, out φ ω idx = some z ∧ ‖z - est b φ ω ρ N MM (en φ ω) idx‖ ≤ η)
    {δ : ℝ} (hδ : 0 < δ) {GB SB BB : ℝ}
    (hGd : PE (unifP (P := P) (Co q d s)) (fun φ => PE (labLaw (P := P) (q := q) (d := d) s)
      (fun ω => if Good b φ ω then (0 : ℝ) else 1)) ≤ GB)
    (hS : PE (unifP (P := P) (Co q d s)) (fun φ => Sbound N b φ ρ) ≤ SB)
    (hB : ∀ φ, PE (labLaw (P := P) (q := q) (d := d) s) (fun ω => Complex.normSq (Unc b φ ω ρ)) ≤ BB) :
    E (chkProg eC eL eI pφ pω pI out) (fun o => o.elim (1 : ℝ) (fun r => if ‖r.2 - Vc b r.1 ρ‖ < δ + η then 0 else 1))
      ≤ (1 - c ^ (nC + nL + nI)) + (GB + (2 * (Fintype.card (Pat q d) : ℝ) * SB + 2 * BB) / δ ^ 2) := by
  have hU := unifP_law (P := P) (Co q d s)
  have hL := labLaw_law (P := P) (q := q) (d := d) (s := s)
  set Gd : Option ((Co q d s → ZMod P) × ℂ) → ℝ :=
    fun o => o.elim 0 (fun r => if ‖r.2 - Vc b r.1 ρ‖ < δ + η then 1 else 0) with hGdef
  have hG0 : ∀ o, 0 ≤ Gd o := fun o => by cases o <;> simp only [hGdef, Option.elim] <;> (try split_ifs) <;> norm_num
  have heq : (fun o : Option ((Co q d s → ZMod P) × ℂ) =>
      o.elim (1 : ℝ) (fun r => if ‖r.2 - Vc b r.1 ρ‖ < δ + η then 0 else 1)) = fun o => 1 - Gd o := by
    funext o; cases o <;> simp only [hGdef, Option.elim] <;> (try split_ifs) <;> norm_num
  rw [heq, E_sub, E_const]
  -- the ideal good indicator
  set X : (Co q d s → ZMod P) → (LI q d → Option (ZMod P)) → (Pat q d × Fin N → Fin MM) → ℝ :=
    fun φ ω idx => if Good b φ ω ∧ Complex.normSq (est b φ ω ρ N MM (en φ ω) idx - Vc b φ ρ) < δ ^ 2
      then 1 else 0 with hX
  have hX0 : ∀ φ ω idx, 0 ≤ X φ ω idx := fun φ ω idx => by simp only [hX]; split_ifs <;> norm_num
  have hX1 : ∀ φ ω idx, X φ ω idx ≤ 1 := fun φ ω idx => by simp only [hX]; split_ifs <;> norm_num
  -- level 3
  have lev3 : ∀ φ ω, c ^ nI * PE (sLaw b φ ω N MM) (X φ ω) ≤
      E (obind (drawFun eI (pI φ ω)) fun idx => ret ((out φ ω idx).map fun z => (φ, z))) Gd := by
    intro φ ω
    have hl := sLaw_law b φ ω N MM hMM1
    by_cases hG : Good b φ ω
    · rw [E_obind_eq]
      let k : (Pat q d × Fin N → Fin MM) → Prog (BitVec w) (Option ((Co q d s → ZMod P) × ℂ)) :=
        fun idx => ret ((out φ ω idx).map fun z => (φ, z))
      have := E_drawFun_ge eI (pI φ ω) (sLaw b φ ω N MM) hl.nonneg c hc0 (hI φ ω hG)
        (fun o => o.elim (Gd none) (fun idx => E (k idx) Gd))
        (fun o => by cases o <;> simp only [Option.elim, E_ret] <;> exact hG0 _)
      refine le_trans ?_ this
      refine mul_le_mul_of_nonneg_left (PE_mono hl fun idx => ?_) (pow_nonneg hc0 _)
      simp only [Option.elim, k, E_ret]
      simp only [hX]
      split_ifs with h
      · obtain ⟨z, hz, hzη⟩ := hout φ ω idx hG
        rw [hz]
        simp only [Option.map, hGdef, Option.elim]
        rw [if_pos]
        have h1 : ‖est b φ ω ρ N MM (en φ ω) idx - Vc b φ ρ‖ < δ := by
          rw [← sq_lt_sq₀ (norm_nonneg _) hδ.le, ← Complex.normSq_eq_norm_sq]; exact h.2
        calc ‖z - Vc b φ ρ‖ = ‖(z - est b φ ω ρ N MM (en φ ω) idx) +
              (est b φ ω ρ N MM (en φ ω) idx - Vc b φ ρ)‖ := by ring_nf
          _ ≤ ‖z - est b φ ω ρ N MM (en φ ω) idx‖ + ‖est b φ ω ρ N MM (en φ ω) idx - Vc b φ ρ‖ :=
              norm_add_le _ _
          _ < δ + η := by linarith
      · exact hG0 _
    · have : PE (sLaw b φ ω N MM) (X φ ω) = 0 := by
        have e : X φ ω = fun _ => 0 := by funext idx; simp only [hX]; rw [if_neg (fun h => hG h.1)]
        rw [e, PE_const hl]
      rw [this, mul_zero]
      exact E_nonneg _ hG0
  -- level 2
  have lev2 : ∀ φ, c ^ nL * PE (labLaw (P := P) (q := q) (d := d) s) (fun ω => c ^ nI * PE (sLaw b φ ω N MM) (X φ ω)) ≤
      E (obind (drawFun eL pω) fun ω => obind (drawFun eI (pI φ ω)) fun idx =>
        ret ((out φ ω idx).map fun z => (φ, z))) Gd := by
    intro φ
    rw [E_obind_eq]
    have := E_drawFun_ge eL pω (labLaw (P := P) (q := q) (d := d) s) hL.nonneg c hc0 hω
      (fun o => o.elim (Gd none) (fun ω => E (obind (drawFun eI (pI φ ω)) fun idx =>
        ret ((out φ ω idx).map fun z => (φ, z))) Gd))
      (fun o => by cases o <;> simp only [Option.elim] <;> [exact hG0 _; exact E_nonneg _ hG0])
    refine le_trans ?_ this
    exact mul_le_mul_of_nonneg_left (PE_mono hL fun ω => lev3 φ ω) (pow_nonneg hc0 _)
  -- level 1
  have lev1 : c ^ nC * PE (unifP (P := P) (Co q d s)) (fun φ => c ^ nL *
      PE (labLaw (P := P) (q := q) (d := d) s) (fun ω => c ^ nI * PE (sLaw b φ ω N MM) (X φ ω))) ≤
      E (chkProg eC eL eI pφ pω pI out) Gd := by
    unfold chkProg
    rw [E_obind_eq]
    have := E_drawFun_ge eC pφ (unifP (P := P) (Co q d s)) hU.nonneg c hc0 hφ
      (fun o => o.elim (Gd none) (fun φ => E (obind (drawFun eL pω) fun ω => obind (drawFun eI (pI φ ω))
        fun idx => ret ((out φ ω idx).map fun z => (φ, z))) Gd))
      (fun o => by cases o <;> simp only [Option.elim] <;> [exact hG0 _; exact E_nonneg _ hG0])
    refine le_trans ?_ this
    exact mul_le_mul_of_nonneg_left (PE_mono hU fun φ => lev2 φ) (pow_nonneg hc0 _)
  -- factor the constants
  set Q := PE (unifP (P := P) (Co q d s)) (fun φ => PE (labLaw (P := P) (q := q) (d := d) s)
      (fun ω => PE (sLaw b φ ω N MM) (X φ ω))) with hQ
  have hfac : c ^ nC * PE (unifP (P := P) (Co q d s)) (fun φ => c ^ nL *
      PE (labLaw (P := P) (q := q) (d := d) s) (fun ω => c ^ nI * PE (sLaw b φ ω N MM) (X φ ω))) =
      c ^ (nC + nL + nI) * Q := by
    simp only [PE_smul, hQ]; rw [pow_add, pow_add]; ring
  rw [hfac] at lev1
  -- the ideal bad mass
  have hbad := chk_bad b ρ N MM hN hMM1 hMM en hδ hGd hS hB
  have hQbad : 1 - Q = PE (unifP (P := P) (Co q d s)) (fun φ => PE (labLaw (P := P) (q := q) (d := d) s) (fun ω =>
      PE (sLaw b φ ω N MM) (fun idx =>
        if Good b φ ω ∧ Complex.normSq (est b φ ω ρ N MM (en φ ω) idx - Vc b φ ρ) < δ ^ 2 then (0 : ℝ) else 1))) := by
    have e3 : ∀ φ ω, PE (sLaw b φ ω N MM) (fun idx =>
        if Good b φ ω ∧ Complex.normSq (est b φ ω ρ N MM (en φ ω) idx - Vc b φ ρ) < δ ^ 2 then (0 : ℝ) else 1) =
        1 - PE (sLaw b φ ω N MM) (X φ ω) := by
      intro φ ω
      have hl := sLaw_law b φ ω N MM hMM1
      have h3 := PE_sub_eq (sLaw b φ ω N MM) (fun _ => (1 : ℝ)) (X φ ω)
      rw [PE_const hl] at h3
      rw [h3]; congr 1; funext idx; simp only [hX]; split_ifs <;> norm_num
    simp_rw [e3]
    have e2 : ∀ φ, PE (labLaw (P := P) (q := q) (d := d) s) (fun ω => 1 - PE (sLaw b φ ω N MM) (X φ ω)) =
        1 - PE (labLaw (P := P) (q := q) (d := d) s) (fun ω => PE (sLaw b φ ω N MM) (X φ ω)) := by
      intro φ; rw [← PE_sub_eq, PE_const hL]
    simp_rw [e2]
    rw [← PE_sub_eq, PE_const hU]
  have hQ1 : Q ≤ 1 := by
    have : 0 ≤ 1 - Q := by
      rw [hQbad]
      exact PE_nonneg' hU.nonneg fun φ => PE_nonneg' hL.nonneg fun ω =>
        PE_nonneg' (sLaw_law b φ ω N MM hMM1).nonneg fun idx => by split_ifs <;> norm_num
    linarith
  have hct : c ^ (nC + nL + nI) ≤ 1 := pow_le_one₀ hc0 hc1
  have hct0 : 0 ≤ c ^ (nC + nL + nI) := pow_nonneg hc0 _
  rw [← hQbad] at hbad
  nlinarith

end

end SS.Fast

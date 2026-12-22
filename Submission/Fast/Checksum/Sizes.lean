import Submission.Fast.Checksum.Coverage

/-!
# Expected numbers of entries and matches

* `E_ω nHi ≤ Hc ∏_j R_j 2^{-hiT_j}` and `E_ω nLo ≤ B ∏_j R_j 2^{-loT_j}` for every `φ` (Markov with
  `E 2^{score} ≤ 1`);
* `E_φ E_ω nM ≤ Hc B ∏_j R_j 2^{-(hiT_j + loT_j)}` (Markov on the joint score; the phase average decouples it).
-/

open Finset Real SS.Fast.Filter SS.Fast.Score

namespace SS.Fast.Checksum

variable {P : ℕ} [NeZero P] {q d s : ℕ}

theorem hP0 : (0 : ℝ) < P := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne P))

/-- `E 2^{hiS} ≤ 1`. -/
theorem lab_hi (hP : 2 ^ 40 ≤ P) {α : ℝ} (h0 : 0 ≤ α) (h1 : α ≤ 1) {ι : Type*} (y : ι → ZMod P) (i : ι) :
    ∑ o, lawOf (P := P) α o * (2 : ℝ) ^ hiS y i o ≤ 1 := by
  rw [sum_option]
  simp only [lawOf, hiS, rpow_zero, mul_one]
  have e : ∑ θ : ZMod P, α / P * (2 : ℝ) ^ sF (arc 512 (y i - θ)) =
      α * cavg (fun w : ZMod P => (2 : ℝ) ^ sF (arc 512 w)) := by
    rw [← mul_sum, sum_sub_left (y i) (fun w => (2 : ℝ) ^ sF (arc 512 w)), cavg_eq]; ring
  rw [e]
  nlinarith [N_F hP]

/-- `E 2^{loS} ≤ 1`. -/
theorem lab_lo (hP : 2 ^ 40 ≤ P) {α : ℝ} (h0 : 0 ≤ α) (h1 : α ≤ 1) {ι : Type*} (z : ι → ZMod P) (i : ι) :
    ∑ o, lawOf (P := P) α o * (2 : ℝ) ^ loS z i o ≤ 1 := by
  rw [sum_option]
  simp only [lawOf, loS, rpow_zero, mul_one]
  have e : ∑ θ : ZMod P, α / P * (2 : ℝ) ^ sG (arc 512 (z i - θ)) =
      α * cavg (fun w : ZMod P => (2 : ℝ) ^ sG (arc 512 w)) := by
    rw [← mul_sum, sum_sub_left (z i) (fun w => (2 : ℝ) ^ sG (arc 512 w)), cavg_eq]; ring
  rw [e]
  nlinarith [N_G hP]

/-- Phase average of the joint score: `E_φ E 2^{hiS(φ + c) + loS(z)} ≤ 1`. -/
theorem lab_joint (hP : 2 ^ 40 ≤ P) {α : ℝ} (h0 : 0 ≤ α) (h1 : α ≤ 1) (c z : ZMod P) :
    ∑ φ : ZMod P, 1 / (P : ℝ) * ∑ o, lawOf (P := P) α o *
      (2 : ℝ) ^ (hiS (fun _ : Unit => φ + c) () o + loS (fun _ : Unit => z) () o) ≤ 1 := by
  have hPp := hP0 (P := P)
  set cF := cavg (fun w : ZMod P => (2 : ℝ) ^ sF (arc 512 w)) with hcF
  set cG := cavg (fun w : ZMod P => (2 : ℝ) ^ sG (arc 512 w)) with hcG
  have hF := N_F (P := P) hP
  have hG := N_G (P := P) hP
  have hF0 : 0 ≤ cF := by
    rw [hcF, cavg_eq]; exact div_nonneg (sum_nonneg fun _ _ => by positivity) hPp.le
  have hG0 : 0 ≤ cG := by
    rw [hcG, cavg_eq]; exact div_nonneg (sum_nonneg fun _ _ => by positivity) hPp.le
  have hF' : ∀ θ : ZMod P, ∑ φ : ZMod P, (2 : ℝ) ^ sF (arc 512 (φ + c - θ)) = P * cF := by
    intro θ
    have : ∑ φ : ZMod P, (2 : ℝ) ^ sF (arc 512 (φ + c - θ)) = ∑ w : ZMod P, (2 : ℝ) ^ sF (arc 512 w) :=
      Fintype.sum_equiv (Equiv.addRight (c - θ)) _ _ fun φ => by simp [add_sub_assoc]
    rw [this, hcF, cavg_eq]; field_simp
  have hG' : ∑ θ : ZMod P, (2 : ℝ) ^ sG (arc 512 (z - θ)) = P * cG := by
    rw [sum_sub_left z (fun w => (2 : ℝ) ^ sG (arc 512 w)), hcG, cavg_eq]; field_simp
  simp only [sum_option, lawOf, hiS, loS, add_zero, rpow_zero, mul_one]
  simp_rw [rpow_add (show (0 : ℝ) < 2 by norm_num), mul_add, sum_add_distrib, mul_sum]
  rw [sum_comm (f := fun φ θ => 1 / (P : ℝ) * (α / P * ((2 : ℝ) ^ sF (arc 512 (φ + c - θ)) *
    (2 : ℝ) ^ sG (arc 512 (z - θ)))))]
  have e2 : ∀ θ : ZMod P, ∑ φ : ZMod P, 1 / (P : ℝ) * (α / P * ((2 : ℝ) ^ sF (arc 512 (φ + c - θ)) *
      (2 : ℝ) ^ sG (arc 512 (z - θ)))) = α / P * cF * (2 : ℝ) ^ sG (arc 512 (z - θ)) := by
    intro θ
    simp_rw [show ∀ φ : ZMod P, 1 / (P : ℝ) * (α / P * ((2 : ℝ) ^ sF (arc 512 (φ + c - θ)) *
      (2 : ℝ) ^ sG (arc 512 (z - θ)))) = (α / P * (2 : ℝ) ^ sG (arc 512 (z - θ)) / P) *
        (2 : ℝ) ^ sF (arc 512 (φ + c - θ)) from fun φ => by ring]
    rw [← mul_sum, hF' θ]; field_simp
  rw [sum_congr rfl fun θ _ => e2 θ, ← mul_sum _ _ (α / (P : ℝ) * cF), hG']
  simp only [sum_const, card_univ, ZMod.card, nsmul_eq_mul]
  have e3 : (P : ℝ) * (1 / (P : ℝ) * (1 - α)) = 1 - α := by field_simp
  have e4 : α / P * cF * (P * cG) = α * (cF * cG) := by field_simp
  rw [e3, e4]
  have : cF * cG ≤ 1 := by nlinarith
  nlinarith

/-- Expected count of passing tables in a block (Markov). -/
theorem cnt_exp {α : ℝ} (h0 : 0 ≤ α) (h1 : α ≤ 1) {m : ℕ} (R : ℕ) (hR : R ≤ m)
    (S : Fin d → Option (ZMod P) → ℝ) (T : ℝ) :
    PE (fun _ : Fin m × Fin d => lawOf (P := P) α)
      (fun u => (((univ.filter fun r : Fin m => r.val < R ∧ T ≤ ∑ i, S i (u (r, i))).card : ℕ) : ℝ)) ≤
      R * ((2 : ℝ) ^ (-T) * ∏ i, ∑ o, lawOf (P := P) α o * (2 : ℝ) ^ S i o) := by
  classical
  have hlaw : IsLaw (fun _ : Fin m × Fin d => lawOf (P := P) α) :=
    ⟨fun _ o => (lawOf_law h0 h1).1 o, fun _ => (lawOf_law h0 h1).2⟩
  have hlaw1 : IsLaw (fun _ : Fin d => lawOf (P := P) α) :=
    ⟨fun _ o => (lawOf_law h0 h1).1 o, fun _ => (lawOf_law h0 h1).2⟩
  simp_rw [natCast_card_filter]
  rw [PE_sum]
  have e : ∀ r : Fin m, PE (fun _ : Fin m × Fin d => lawOf (P := P) α)
      (fun u => if r.val < R ∧ T ≤ ∑ i, S i (u (r, i)) then (1 : ℝ) else 0) =
      if r.val < R then PE (fun _ : Fin d => lawOf (P := P) α)
        (fun v => if T ≤ ∑ i, S i (v i) then (1 : ℝ) else 0) else 0 := by
    intro r
    split_ifs with hr
    · have := PE_inj hlaw (fun i : Fin d => (r, i)) (fun a b h => (Prod.ext_iff.1 h).2)
        (fun v => if T ≤ ∑ i, S i (v i) then (1 : ℝ) else 0)
      rw [← this]; simp only [hr, true_and]
    · simp only [hr, false_and, if_false]
      unfold PE; simp
  simp_rw [e]
  have hm := markov_exp hlaw1 S T
  calc ∑ r : Fin m, (if r.val < R then PE (fun _ : Fin d => lawOf (P := P) α)
        (fun v => if T ≤ ∑ i, S i (v i) then (1 : ℝ) else 0) else 0)
      ≤ ∑ r : Fin m, (if r.val < R then (2 : ℝ) ^ (-T) * ∏ i, ∑ o, lawOf (P := P) α o * (2 : ℝ) ^ S i o
          else 0) := sum_le_sum fun r _ => by split_ifs <;> [exact hm; exact le_refl _]
    _ = _ := by
      rw [← sum_filter, sum_const, Fin.card_filter_val_lt, min_eq_right hR, nsmul_eq_mul]

/-! ## Uniform phases -/

/-- Uniform phase law. -/
noncomputable def unifP (ι : Type*) : ι → ZMod P → ℝ := fun _ _ => 1 / P

theorem unifP_law (ι : Type*) : IsLaw (unifP (P := P) ι) := by
  refine ⟨fun _ _ => by unfold unifP; positivity, fun _ => ?_⟩
  simp only [unifP, sum_const, card_univ, ZMod.card, nsmul_eq_mul]
  rw [mul_one_div]; exact div_self (hP0 (P := P)).ne'

/-! ## The three size bounds -/

theorem PE_nonneg {ι Ω : Type*} [Fintype ι] [DecidableEq ι] [Fintype Ω] {μ : ι → Ω → ℝ} (hμ : IsLaw μ)
    {f : (ι → Ω) → ℝ} (hf : ∀ ω, 0 ≤ f ω) : 0 ≤ PE μ f :=
  sum_nonneg fun ω _ => mul_nonneg (pw_nonneg hμ ω) (hf ω)

attribute [local irreducible] Rmax in
theorem Rz_le' : True := trivial

theorem Rz_le (pt : Pat q d) (j : Fin q) : Rz s pt j ≤ Rmax d :=
  Nat.pow_le_pow_right (by norm_num) (min_le_right _ _)

theorem αr_nonneg (pt : Pat q d) : (0 : ℝ) ≤ (αq s pt : ℝ) := by exact_mod_cast αq_nonneg pt
theorem αr_le_one (pt : Pat q d) : (αq s pt : ℝ) ≤ 1 := by exact_mod_cast αq_le_one pt

/-- The block coordinates of a pattern's labels. -/
def bc (pt : Pat q d) : Fin q × (Fin (Rmax d) × Fin d) → LI q d := fun c => (pt, c.2.1, c.1, c.2.2)

theorem bc_inj (pt : Pat q d) : Function.Injective (bc pt) := by
  intro a a' h
  simp only [bc, Prod.mk.injEq] at h
  exact Prod.ext h.2.2.1 (Prod.ext h.2.1 h.2.2.2)

open Classical in
theorem E_nHi (hP : 2 ^ 40 ≤ P) (b φ : Co q d s → ZMod P) (pt : Pat q d) :
    PE (labLaw (P := P) (q := q) (d := d) s) (fun ω => (nHi b φ ω pt : ℝ)) ≤
      Hc P (Bz s pt) * ∏ j, ((Rz s pt j : ℝ) * (2 : ℝ) ^ (-((hiT s pt j : ℚ) : ℝ))) := by
  have hlaw := labLaw_law (P := P) (q := q) (d := d) (s := s)
  unfold nHi; push_cast
  rw [PE_sum]
  rw [show (Hc P (Bz s pt) : ℝ) * ∏ j, ((Rz s pt j : ℝ) * (2 : ℝ) ^ (-((hiT s pt j : ℚ) : ℝ))) =
    ∑ _h ∈ range (Hc P (Bz s pt)), ∏ j, ((Rz s pt j : ℝ) * (2 : ℝ) ^ (-((hiT s pt j : ℚ) : ℝ))) by
    rw [sum_const, card_range, nsmul_eq_mul]]
  refine sum_le_sum fun h _ => ?_
  let F : Fin q → (Fin (Rmax d) × Fin d → Option (ZMod P)) → ℝ := fun j u =>
    (((univ.filter fun r : Fin (Rmax d) => r.val < Rz s pt j ∧ ((hiT s pt j : ℚ) : ℝ) ≤
      ∑ i, hiS (fun i => φ (.inl (j, i)) + ((h * Bz s pt : ℕ) : ZMod P) * b (.inl (j, i))) i (u (r, i))).card : ℕ) : ℝ)
  have e : (fun ω : LI q d → Option (ZMod P) => ∏ j, (cntHi b φ ω pt j h : ℝ)) =
      fun ω => ∏ j, F j (fun ri => ω (bc pt (j, ri))) := rfl
  rw [e, PE_blocks hlaw (bc pt) (bc_inj pt) F]
  refine Finset.prod_le_prod₀ (fun j _ => ?_) (fun j _ => ?_)
  · have hb : IsLaw (fun ri : Fin (Rmax d) × Fin d => labLaw (P := P) (q := q) (d := d) s (bc pt (j, ri))) :=
      ⟨fun _ o => hlaw.nonneg _ o, fun _ => hlaw.sum_one _⟩
    exact PE_nonneg hb (fun u => Nat.cast_nonneg _)
  · have := cnt_exp (P := P) (d := d) (αr_nonneg (s := s) pt) (αr_le_one (s := s) pt) (Rz s pt j) (Rz_le pt j)
      (fun i o => hiS (fun i => φ (.inl (j, i)) + ((h * Bz s pt : ℕ) : ZMod P) * b (.inl (j, i))) i o)
      ((hiT s pt j : ℚ) : ℝ)
    refine this.trans ?_
    have hK : ∏ i : Fin d, ∑ o, lawOf (P := P) (αq s pt : ℝ) o * (2 : ℝ) ^ hiS
        (fun i => φ (.inl (j, i)) + ((h * Bz s pt : ℕ) : ZMod P) * b (.inl (j, i))) i o ≤ 1 :=
      Finset.prod_le_one₀ (fun i _ => sum_nonneg fun o _ => mul_nonneg ((lawOf_law (αr_nonneg (s := s) pt)
        (αr_le_one (s := s) pt)).1 o) (by positivity))
        (fun i _ => lab_hi hP (αr_nonneg (s := s) pt) (αr_le_one (s := s) pt) _ i)
    have h2 : (0 : ℝ) ≤ (Rz s pt j : ℝ) * (2 : ℝ) ^ (-((hiT s pt j : ℚ) : ℝ)) := by positivity
    nlinarith

open Classical in
theorem E_nLo (hP : 2 ^ 40 ≤ P) (b : Co q d s → ZMod P) (pt : Pat q d) :
    PE (labLaw (P := P) (q := q) (d := d) s) (fun ω => (nLo b ω pt : ℝ)) ≤
      Bz s pt * ∏ j, ((Rz s pt j : ℝ) * (2 : ℝ) ^ (-((loT s pt j : ℚ) : ℝ))) := by
  have hlaw := labLaw_law (P := P) (q := q) (d := d) (s := s)
  unfold nLo; push_cast
  rw [PE_sum]
  rw [show (Bz s pt : ℝ) * ∏ j, ((Rz s pt j : ℝ) * (2 : ℝ) ^ (-((loT s pt j : ℚ) : ℝ))) =
    ∑ _l ∈ range (Bz s pt), ∏ j, ((Rz s pt j : ℝ) * (2 : ℝ) ^ (-((loT s pt j : ℚ) : ℝ))) by
    rw [sum_const, card_range, nsmul_eq_mul]]
  refine sum_le_sum fun l _ => ?_
  let F : Fin q → (Fin (Rmax d) × Fin d → Option (ZMod P)) → ℝ := fun j u =>
    (((univ.filter fun r : Fin (Rmax d) => r.val < Rz s pt j ∧ ((loT s pt j : ℚ) : ℝ) ≤
      ∑ i, loS (fun i => -((l : ℕ) : ZMod P) * b (.inl (j, i))) i (u (r, i))).card : ℕ) : ℝ)
  have e : (fun ω : LI q d → Option (ZMod P) => ∏ j, (cntLo b ω pt j l : ℝ)) =
      fun ω => ∏ j, F j (fun ri => ω (bc pt (j, ri))) := rfl
  rw [e, PE_blocks hlaw (bc pt) (bc_inj pt) F]
  refine Finset.prod_le_prod₀ (fun j _ => ?_) (fun j _ => ?_)
  · have hb : IsLaw (fun ri : Fin (Rmax d) × Fin d => labLaw (P := P) (q := q) (d := d) s (bc pt (j, ri))) :=
      ⟨fun _ o => hlaw.nonneg _ o, fun _ => hlaw.sum_one _⟩
    exact PE_nonneg hb (fun u => Nat.cast_nonneg _)
  · have := cnt_exp (P := P) (d := d) (αr_nonneg (s := s) pt) (αr_le_one (s := s) pt) (Rz s pt j) (Rz_le pt j)
      (fun i o => loS (fun i => -((l : ℕ) : ZMod P) * b (.inl (j, i))) i o) ((loT s pt j : ℚ) : ℝ)
    refine this.trans ?_
    have hK : ∏ i : Fin d, ∑ o, lawOf (P := P) (αq s pt : ℝ) o * (2 : ℝ) ^ loS
        (fun i => -((l : ℕ) : ZMod P) * b (.inl (j, i))) i o ≤ 1 :=
      Finset.prod_le_one₀ (fun i _ => sum_nonneg fun o _ => mul_nonneg ((lawOf_law (αr_nonneg (s := s) pt)
        (αr_le_one (s := s) pt)).1 o) (by positivity))
        (fun i _ => lab_lo hP (αr_nonneg (s := s) pt) (αr_le_one (s := s) pt) _ i)
    have h2 : (0 : ℝ) ≤ (Rz s pt j : ℝ) * (2 : ℝ) ^ (-((loT s pt j : ℚ) : ℝ)) := by positivity
    nlinarith

/-- Per-coordinate joint factor. -/
noncomputable def kJ (α : ℝ) (c z v : ZMod P) : ℝ :=
  ∑ o, lawOf (P := P) α o * (2 : ℝ) ^ (hiS (fun _ : Unit => v + c) () o + loS (fun _ : Unit => z) () o)

open Classical in
theorem E_nM (hP : 2 ^ 40 ≤ P) (b : Co q d s → ZMod P) (pt : Pat q d) :
    PE (unifP (P := P) (Co q d s)) (fun φ => PE (labLaw (P := P) (q := q) (d := d) s)
      (fun ω => (nM b φ ω pt : ℝ))) ≤
      Hc P (Bz s pt) * Bz s pt *
        ∏ j, ((Rz s pt j : ℝ) * (2 : ℝ) ^ (-(((hiT s pt j : ℚ) : ℝ) + ((loT s pt j : ℚ) : ℝ)))) := by
  have hlaw := labLaw_law (P := P) (q := q) (d := d) (s := s)
  have hα0 := αr_nonneg (s := s) pt
  have hα1 := αr_le_one (s := s) pt
  set α : ℝ := (αq s pt : ℝ)
  set C : ℝ := ∏ j, ((Rz s pt j : ℝ) * (2 : ℝ) ^ (-(((hiT s pt j : ℚ) : ℝ) + ((loT s pt j : ℚ) : ℝ)))) with hC
  set B := Bz s pt
  have hC0 : 0 ≤ C := prod_nonneg fun j _ => by positivity
  -- the pointwise bound in φ
  let G : (Co q d s → ZMod P) → ℝ := fun φ => ∑ h ∈ range (Hc P B), ∑ l ∈ range B,
    C * ∏ p : Fin q × Fin d, kJ (P := P) α (((h * B : ℕ) : ZMod P) * b (.inl p)) (-((l : ℕ) : ZMod P) * b (.inl p))
      (φ (.inl p))
  have hpt : ∀ φ, PE (labLaw (P := P) (q := q) (d := d) s) (fun ω => (nM b φ ω pt : ℝ)) ≤ G φ := by
    intro φ
    unfold nM mu; push_cast
    rw [PE_sum]
    refine sum_le_sum fun h _ => ?_
    rw [PE_sum]
    refine sum_le_sum fun l _ => ?_
    let F : Fin q → (Fin (Rmax d) × Fin d → Option (ZMod P)) → ℝ := fun j u =>
      (((univ.filter fun r : Fin (Rmax d) => r.val < Rz s pt j ∧ ((hiT s pt j : ℚ) : ℝ) ≤
        ∑ i, hiS (fun i => φ (.inl (j, i)) + ((h * Bz s pt : ℕ) : ZMod P) * b (.inl (j, i))) i (u (r, i)) ∧
        ((loT s pt j : ℚ) : ℝ) ≤ ∑ i, loS (fun i => -((l : ℕ) : ZMod P) * b (.inl (j, i))) i (u (r, i))).card : ℕ) : ℝ)
    have e : (fun ω : LI q d → Option (ZMod P) => ∏ j, (cntM b φ ω pt j h l : ℝ)) =
        fun ω => ∏ j, F j (fun ri => ω (bc pt (j, ri))) := rfl
    rw [e, PE_blocks hlaw (bc pt) (bc_inj pt) F]
    rw [hC, Fintype.prod_prod_type, ← prod_mul_distrib]
    refine Finset.prod_le_prod₀ (fun j _ => ?_) (fun j _ => ?_)
    · have hb : IsLaw (fun ri : Fin (Rmax d) × Fin d => labLaw (P := P) (q := q) (d := d) s (bc pt (j, ri))) :=
        ⟨fun _ o => hlaw.nonneg _ o, fun _ => hlaw.sum_one _⟩
      exact PE_nonneg hb (fun u => Nat.cast_nonneg _)
    · have hb : IsLaw (fun ri : Fin (Rmax d) × Fin d => labLaw (P := P) (q := q) (d := d) s (bc pt (j, ri))) :=
        ⟨fun _ o => hlaw.nonneg _ o, fun _ => hlaw.sum_one _⟩
      set S : Fin d → Option (ZMod P) → ℝ := fun i o =>
        hiS (fun i => φ (.inl (j, i)) + ((h * Bz s pt : ℕ) : ZMod P) * b (.inl (j, i))) i o +
          loS (fun i => -((l : ℕ) : ZMod P) * b (.inl (j, i))) i o
      have hmono : ∀ u, F j u ≤ (((univ.filter fun r : Fin (Rmax d) => r.val < Rz s pt j ∧
          ((hiT s pt j : ℚ) : ℝ) + ((loT s pt j : ℚ) : ℝ) ≤ ∑ i, S i (u (r, i))).card : ℕ) : ℝ) := by
        intro u
        refine Nat.cast_le.2 (card_le_card fun r hr => ?_)
        rw [mem_filter] at hr ⊢
        refine ⟨hr.1, hr.2.1, ?_⟩
        simp only [S, sum_add_distrib]; linarith [hr.2.2.1, hr.2.2.2]
      refine (PE_mono hb hmono).trans ?_
      have := cnt_exp (P := P) (d := d) hα0 hα1 (Rz s pt j) (Rz_le pt j) S
        (((hiT s pt j : ℚ) : ℝ) + ((loT s pt j : ℚ) : ℝ))
      refine this.trans (le_of_eq ?_)
      rw [mul_assoc]
      congr 2
  refine (PE_mono (unifP_law (Co q d s)) hpt).trans ?_
  have step : ∀ h l : ℕ, PE (unifP (P := P) (Co q d s)) (fun φ => C * ∏ p : Fin q × Fin d,
      kJ (P := P) α (((h * B : ℕ) : ZMod P) * b (.inl p)) (-((l : ℕ) : ZMod P) * b (.inl p)) (φ (.inl p))) ≤ C := by
    intro h l
    rw [PE_smul, PE_prod_inj (unifP_law (Co q d s)) (Sum.inl : Fin q × Fin d → Co q d s) Sum.inl_injective]
    have : ∏ p : Fin q × Fin d, ∑ x, unifP (P := P) (Co q d s) (.inl p) x *
        kJ (P := P) α (((h * B : ℕ) : ZMod P) * b (.inl p)) (-((l : ℕ) : ZMod P) * b (.inl p)) x ≤ 1 := by
      refine Finset.prod_le_one₀ (fun p _ => sum_nonneg fun x _ => mul_nonneg (by unfold unifP; positivity)
        (sum_nonneg fun o _ => mul_nonneg ((lawOf_law hα0 hα1).1 o) (by positivity))) (fun p _ => ?_)
      have := lab_joint (P := P) hP hα0 hα1 (((h * B : ℕ) : ZMod P) * b (.inl p)) (-((l : ℕ) : ZMod P) * b (.inl p))
      simpa [unifP, kJ] using this
    nlinarith
  calc PE (unifP (P := P) (Co q d s)) G
      = ∑ h ∈ range (Hc P B), ∑ l ∈ range B, PE (unifP (P := P) (Co q d s)) (fun φ => C * ∏ p : Fin q × Fin d,
          kJ (P := P) α (((h * B : ℕ) : ZMod P) * b (.inl p)) (-((l : ℕ) : ZMod P) * b (.inl p)) (φ (.inl p))) := by
        show PE _ (fun φ => ∑ h ∈ range (Hc P B), ∑ l ∈ range B, _) = _
        rw [PE_sum]; exact sum_congr rfl fun h _ => PE_sum _ _ _
    _ ≤ ∑ _h ∈ range (Hc P B), ∑ _l ∈ range B, C := sum_le_sum fun h _ => sum_le_sum fun l _ => step h l
    _ = _ := by simp only [sum_const, card_range, nsmul_eq_mul]; ring

end SS.Fast.Checksum

import Submission.Fast.Checksum.Scheme

/-!
# Coverage of every frequency (`M = 2048` sub-arcs)
-/

open Finset Real SS.Fast.Filter SS.Fast.Score

namespace SS.Fast.Checksum

variable {P : ℕ} [NeZero P] {q d s : ℕ}

theorem Dz_bd' (a : ℕ) : -2 ^ 24 ≤ Dz a ∧ Dz a ≤ 2 ^ 24 := by
  have := Dz_bd a; constructor <;> linarith [this.1, this.2]

theorem SD_patOf (x : Co q d s → ZMod P) (j : Fin q) : SD (patOf x) j = bsum Dz (blk x j) :=
  dec_enc (bsum_bd Dz Dz_bd' _).1 (bsum_bd Dz Dz_bd' _).2

theorem SA_patOf (x : Co q d s → ZMod P) (j : Fin q) : SA (patOf x) j = bsum Az (blk x j) :=
  dec_enc (bsum_bd Az Az_bd _).1 (bsum_bd Az Az_bd _).2

theorem SE_patOf (x : Co q d s → ZMod P) (j : Fin q) : SE (patOf x) j = bsum Ez (blk x j) :=
  dec_enc (bsum_bd Ez Ez_bd _).1 (bsum_bd Ez Ez_bd _).2

theorem valid_patOf (x : Co q d s → ZMod P) : Valid (patOf x) := by
  intro j
  rw [SD_patOf, SA_patOf, SE_patOf]
  unfold bsum
  refine ⟨sum_le_sum fun i _ => AD_le _ (arc_lt' _), sum_le_sum fun i _ => ED_le _ (arc_lt' _),
    sum_nonneg fun i _ => (Dz_bd _).1, ?_⟩
  have : ∑ i, Dz (arc 2048 (blk x j i)) ≤ ∑ _i : Fin d, (2 ^ 20 : ℤ) := sum_le_sum fun i _ => (Dz_bd _).2
  simpa [mul_comm] using this

theorem αq_nonneg (pt : Pat q d) : 0 ≤ αq s pt := by
  unfold αq; split_ifs with h
  · norm_num
  · push_neg at h
    have h0 : (0 : ℚ) ≤ Γq * 2 ^ 20 * nn (q := q) (d := d) s := by unfold Γq; positivity
    exact div_nonneg h0 (by linarith)

theorem αq_le_one (pt : Pat q d) : αq s pt ≤ 1 := by
  unfold αq; split_ifs with h
  · norm_num
  · push_neg at h
    have h0 : (0 : ℚ) ≤ Γq * 2 ^ 20 * nn (q := q) (d := d) s := by unfold Γq; positivity
    exact div_le_one_of_le₀ h.le (by linarith)

theorem lawOf_law {α : ℝ} (h0 : 0 ≤ α) (h1 : α ≤ 1) :
    (∀ o, 0 ≤ lawOf (P := P) α o) ∧ ∑ o, lawOf (P := P) α o = 1 := by
  have hP : (0 : ℝ) < P := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne P))
  refine ⟨fun o => ?_, ?_⟩
  · cases o <;> simp only [lawOf] <;> [linarith; positivity]
  · rw [sum_option]; simp only [lawOf, sum_const, card_univ, ZMod.card, nsmul_eq_mul]
    field_simp; ring

theorem labLaw_law : IsLaw (labLaw (P := P) (q := q) (d := d) s) :=
  ⟨fun l o => (lawOf_law (P := P) (by exact_mod_cast αq_nonneg l.1) (by exact_mod_cast αq_le_one l.1)).1 o,
   fun l => (lawOf_law (P := P) (by exact_mod_cast αq_nonneg l.1) (by exact_mod_cast αq_le_one l.1)).2⟩

/-- For a valid pattern, `R_j ≥ 2^{α SD_j/2^20 + 2 ε d}` exactly (no clipping). -/
theorem eR_ge (pt : Pat q d) (hv : Valid pt) (j : Fin q) :
    αq s pt * SD pt j / 2 ^ 20 + 2 * εq * d ≤ (eR s pt j : ℚ) ∧ eR s pt j ≤ 2 * d := by
  have ha0 := αq_nonneg (s := s) pt
  have ha1 := αq_le_one (s := s) pt
  obtain ⟨_, _, h0, h1⟩ := hv j
  have hSD : (0 : ℚ) ≤ SD pt j := by exact_mod_cast h0
  have hSD' : (SD pt j : ℚ) ≤ 2 ^ 20 * d := by exact_mod_cast h1
  set v : ℚ := αq s pt * SD pt j / 2 ^ 20 + 2 * εq * d with hv'
  have hv0 : 0 ≤ v := by unfold εq at hv'; rw [hv']; positivity
  have hv1 : v ≤ 2 * d := by
    have : αq s pt * SD pt j ≤ 1 * (2 ^ 20 * d) := mul_le_mul ha1 hSD' hSD (by norm_num)
    have hd : (0 : ℚ) ≤ d := by positivity
    rw [hv']; unfold εq
    have : αq s pt * SD pt j / 2 ^ 20 ≤ d := by rw [div_le_iff₀ (by norm_num)]; linarith
    nlinarith
  have hc : ⌈v⌉ ≤ 2 * (d : ℤ) := Int.ceil_le.2 (by push_cast; exact hv1)
  have hc0 : 0 ≤ ⌈v⌉ := Int.ceil_nonneg hv0
  have heq : eR s pt j = ⌈v⌉.toNat := by
    unfold eR; rw [← hv']; apply min_eq_left; omega
  constructor
  · rw [heq]
    have : ((⌈v⌉.toNat : ℕ) : ℚ) = (⌈v⌉ : ℚ) := by exact_mod_cast Int.toNat_of_nonneg hc0
    rw [this]; exact Int.le_ceil v
  · rw [heq]; omega

/-- The digits of a frequency. -/
theorem k_digits (k : ZMod P) (B : ℕ) :
    ((k.val / B * B : ℕ) : ZMod P) = k - ((k.val % B : ℕ) : ZMod P) := by
  have h2 : ((k.val / B * B + k.val % B : ℕ) : ZMod P) = k := by
    rw [Nat.div_add_mod', ZMod.natCast_zmod_val]
  rw [eq_sub_iff_add_eq, ← Nat.cast_add, h2]

open Classical in
/-- **Coverage.** -/
theorem cover_k (hP : 2 ^ 40 ≤ P) (hd0 : 0 < d)
    (hd : 3 * ((Fintype.card (Fin d) : ℝ) * (2 * 32) ^ 2 / ((εq : ℝ) * d) ^ 2) ≤ 1 / 2)
    (b φ : Co q d s → ZMod P) (k : ZMod P) :
    PE (labLaw (P := P) (q := q) (d := d) s) (fun ω => if Cov (s := s) b φ ω k then 0 else 1) ≤
      q * exp (-((2 : ℝ) ^ ((εq : ℝ) * d) / 2)) := by
  set x := xk b φ k with hx
  set pt := patOf x with hpt
  set B := Bz s pt with hB
  set h := k.val / B with hh
  set l := k.val % B with hl
  have hlaw := labLaw_law (P := P) (q := q) (d := d) (s := s)
  have step1 : ∀ ω, (if Cov (s := s) b φ ω k then (0 : ℝ) else 1) ≤
      ∑ j : Fin q, (if cntM (s := s) b φ ω pt j h l = 0 then (1 : ℝ) else 0) := by
    intro ω
    split_ifs with hc
    · exact sum_nonneg fun j _ => by split_ifs <;> norm_num
    · have : mu (s := s) b φ ω pt h l = 0 := by
        unfold Cov at hc; push_neg at hc; exact hc
      unfold mu at this
      obtain ⟨j, _, hj⟩ := prod_eq_zero_iff.1 this
      calc (1 : ℝ) = if cntM (s := s) b φ ω pt j h l = 0 then 1 else 0 := by rw [if_pos hj]
        _ ≤ _ := single_le_sum (f := fun j => if cntM (s := s) b φ ω pt j h l = 0 then (1 : ℝ) else 0)
            (fun j _ => by split_ifs <;> norm_num) (mem_univ j)
  refine (PE_mono hlaw step1).trans ?_
  rw [PE_sum]
  rw [show (q : ℝ) * exp (-((2 : ℝ) ^ ((εq : ℝ) * d) / 2)) =
    ∑ _j : Fin q, exp (-((2 : ℝ) ^ ((εq : ℝ) * d) / 2)) by simp]
  refine sum_le_sum fun j _ => ?_
  set α : ℝ := (αq s pt : ℝ) with hα
  have hα0 : 0 ≤ α := by rw [hα]; exact_mod_cast αq_nonneg (s := s) pt
  have hα1 : α ≤ 1 := by rw [hα]; exact_mod_cast αq_le_one (s := s) pt
  set R := Rz s pt j with hR
  have hv := valid_patOf x
  obtain ⟨heR1, heR2⟩ := eR_ge (s := s) pt hv j
  set x' : Fin d → ZMod P := blk x j with hx'
  set z : Fin d → ZMod P := fun i => -((l : ℕ) : ZMod P) * b (.inl (j, i)) with hz
  set t : ℝ := (εq : ℝ) * d with ht
  have htpos : 0 < t := by rw [ht]; unfold εq; push_cast; positivity
  let pass : Fin (Rmax d) → (Fin d → Option (ZMod P)) → ℝ := fun _ u =>
    if α * ∑ i, At (arc 2048 (x' i)) - t ≤ ∑ i, hiS (fun i => x' i + z i) i (u i) ∧
      α * ∑ i, Et (arc 2048 (x' i)) - t ≤ ∑ i, loS z i (u i) then 1 else 0
  let F : Fin (Rmax d) → (Fin d → Option (ZMod P)) → ℝ := fun r u =>
    if r.val < R then 1 - pass r u else 1
  have hy : (fun i => x' i + z i) =
      fun i => φ (.inl (j, i)) + ((h * Bz s pt : ℕ) : ZMod P) * b (.inl (j, i)) := by
    funext i
    rw [hh, hB, k_digits]
    simp only [hx', blk, hz, hx, xk]; ring
  have hhi : ((hiT s pt j : ℚ) : ℝ) = α * ∑ i, At (arc 2048 (x' i)) - t := by
    rw [hα, ht, hiT, hpt, SA_patOf, ← hx']
    simp only [At_eq, ← sum_div, bsum]; push_cast; ring
  have hlo : ((loT s pt j : ℚ) : ℝ) = α * ∑ i, Et (arc 2048 (x' i)) - t := by
    rw [hα, ht, loT, hpt, SE_patOf, ← hx']
    simp only [Et_eq, ← sum_div, bsum]; push_cast; ring
  have hevent : ∀ ω : LI q d → Option (ZMod P),
      (if cntM (s := s) b φ ω pt j h l = 0 then (1 : ℝ) else 0) =
        ∏ r, F r (fun i => ω (pt, r, j, i)) := by
    intro ω
    have key : ∀ r : Fin (Rmax d), (r.val < R ∧ hiPass b φ ω pt j r h ∧ loPass b ω pt j r l) ↔
        (r.val < R ∧ pass r (fun i => ω (pt, r, j, i)) = 1) := by
      intro r
      simp only [pass, hiPass, loPass, hhi, hlo, hy]
      constructor
      · rintro ⟨h1, h2, h3⟩; exact ⟨h1, by rw [if_pos ⟨h2, h3⟩]⟩
      · rintro ⟨h1, h2⟩
        split_ifs at h2 with h4
        · exact ⟨h1, h4.1, h4.2⟩
        · norm_num at h2
    by_cases hc : cntM (s := s) b φ ω pt j h l = 0
    · rw [if_pos hc]
      symm; refine prod_eq_one fun r _ => ?_
      simp only [F]
      split_ifs with hr
      · have : ¬ (r.val < R ∧ hiPass b φ ω pt j r h ∧ loPass b ω pt j r l) := by
          intro hm
          unfold cntM at hc
          rw [card_eq_zero, filter_eq_empty_iff] at hc
          exact hc (mem_univ r) hm
        rw [key] at this
        have : pass r (fun i => ω (pt, r, j, i)) = 0 := by
          simp only [pass] at this ⊢; split_ifs with h5
          · exact absurd ⟨hr, by rw [if_pos h5]⟩ this
          · rfl
        rw [this]; norm_num
      · rfl
    · rw [if_neg hc]
      symm
      unfold cntM at hc
      obtain ⟨r, hr⟩ := card_ne_zero.1 hc
      rw [mem_filter] at hr
      refine prod_eq_zero (mem_univ r) ?_
      have := (key r).1 hr.2
      show (if r.val < R then 1 - pass r _ else 1) = 0
      rw [if_pos this.1, this.2, sub_self]
  simp_rw [hevent]
  have hc : Function.Injective (fun ri : Fin (Rmax d) × Fin d => ((pt, ri.1, j, ri.2) : LI q d)) := by
    intro a a' h; simp only [Prod.mk.injEq] at h; exact Prod.ext h.2.1 h.2.2.2
  rw [PE_blocks hlaw (fun ri : Fin (Rmax d) × Fin d => ((pt, ri.1, j, ri.2) : LI q d)) hc F]
  have hlawr : ∀ r : Fin (Rmax d), (fun i : Fin d => labLaw (P := P) (q := q) (d := d) s (pt, r, j, i)) =
      lab (P := P) (ι := Fin d) α := fun r => by funext i o; cases o <;> rfl
  have r0 : Fin (Rmax d) := ⟨0, by unfold Rmax; positivity⟩
  have hlabL := lab_law (P := P) (ι := Fin d) hα0 hα1
  set p : ℝ := 1 / 2 * (2 : ℝ) ^ (-(α * ∑ i, Dt (arc 2048 (x' i)) + t)) with hp
  have hpass : ∀ r, p ≤ PE (lab (P := P) (ι := Fin d) α) (pass r) := fun r =>
    block_cover hP hα0 hα1 x' z htpos hd
  have hpass1 : ∀ r, PE (lab (P := P) (ι := Fin d) α) (pass r) ≤ 1 := by
    intro r
    calc _ ≤ PE (lab (P := P) (ι := Fin d) α) (fun _ => 1) :=
          PE_mono hlabL fun u => by simp only [pass]; split_ifs <;> norm_num
      _ = 1 := PE_one hlabL
  have hF : ∀ r, PE (fun i => labLaw (P := P) (q := q) (d := d) s ((fun ri : Fin (Rmax d) × Fin d =>
      ((pt, ri.1, j, ri.2) : LI q d)) (r, i))) (F r) ≤ if r.val < R then 1 - p else 1 := by
    intro r
    show PE (fun i : Fin d => labLaw (P := P) (q := q) (d := d) s (pt, r, j, i)) (F r) ≤ _
    rw [hlawr r]
    simp only [F]
    split_ifs with hr
    · have e : PE (lab (P := P) (ι := Fin d) α) (fun u => 1 - pass r u) =
          1 - PE (lab (P := P) (ι := Fin d) α) (pass r) := by
        rw [show (fun u => 1 - pass r u) = fun u => 1 + (-1) * pass r u by funext u; ring, PE_add,
          PE_smul, PE_one hlabL]; ring
      rw [e]; linarith [hpass r]
    · rw [PE_one hlabL]
  have hF0 : ∀ r, 0 ≤ PE (fun i => labLaw (P := P) (q := q) (d := d) s ((fun ri : Fin (Rmax d) × Fin d =>
      ((pt, ri.1, j, ri.2) : LI q d)) (r, i))) (F r) := by
    intro r
    show 0 ≤ PE (fun i : Fin d => labLaw (P := P) (q := q) (d := d) s (pt, r, j, i)) (F r)
    rw [hlawr r]
    simp only [F]
    split_ifs with hr
    · have e : PE (lab (P := P) (ι := Fin d) α) (fun u => 1 - pass r u) =
          1 - PE (lab (P := P) (ι := Fin d) α) (pass r) := by
        rw [show (fun u => 1 - pass r u) = fun u => 1 + (-1) * pass r u by funext u; ring, PE_add,
          PE_smul, PE_one hlabL]; ring
      rw [e]; linarith [hpass1 r]
    · rw [PE_one hlabL]; norm_num
  have hp1 : p ≤ 1 := (hpass r0).trans (hpass1 r0)
  refine (Finset.prod_le_prod₀ (fun r _ => hF0 r) (fun r _ => hF r)).trans ?_
  rw [prod_ite, prod_const_one, mul_one, prod_const]
  have hcard : (univ.filter fun r : Fin (Rmax d) => r.val < R).card = R := by
    rw [Fin.card_filter_val_lt]
    apply min_eq_right
    rw [hR, Rz, Rmax]; exact Nat.pow_le_pow_right (by norm_num) heR2
  rw [hcard]
  have h1 : (1 - p) ^ R ≤ exp (-p) ^ R :=
    pow_le_pow_left₀ (by linarith) (by linarith [one_sub_le_exp_neg p]) R
  refine h1.trans ?_
  rw [← Real.exp_nat_mul, exp_le_exp]
  have hRr : (R : ℝ) = (2 : ℝ) ^ ((eR s pt j : ℕ) : ℝ) := by
    rw [hR, Rz, rpow_natCast]; push_cast; rfl
  have hSD : ∑ i, Dt (arc 2048 (x' i)) = (SD pt j : ℝ) / 2 ^ 20 := by
    rw [hpt, SD_patOf, ← hx']; simp only [Dt_eq, ← sum_div, bsum]; push_cast; rfl
  have hexp : (εq : ℝ) * d ≤ (eR s pt j : ℝ) - (α * ∑ i, Dt (arc 2048 (x' i)) + t) := by
    rw [hSD, hα, ht]
    have : ((αq s pt * SD pt j / 2 ^ 20 + 2 * εq * d : ℚ) : ℝ) ≤ ((eR s pt j : ℚ) : ℝ) := by
      exact_mod_cast heR1
    push_cast at this; linarith
  have hpR : (2 : ℝ) ^ ((εq : ℝ) * d) / 2 ≤ p * R := by
    rw [hp, hRr]
    have e : 1 / 2 * (2 : ℝ) ^ (-(α * ∑ i, Dt (arc 2048 (x' i)) + t)) * (2 : ℝ) ^ ((eR s pt j : ℕ) : ℝ) =
        1 / 2 * (2 : ℝ) ^ (-(α * ∑ i, Dt (arc 2048 (x' i)) + t) + (eR s pt j : ℝ)) := by
      rw [rpow_add (by norm_num)]; ring
    rw [e]
    have := rpow_le_rpow_of_exponent_le (x := (2 : ℝ)) (by norm_num)
      (show (εq : ℝ) * d ≤ -(α * ∑ i, Dt (arc 2048 (x' i)) + t) + (eR s pt j : ℝ) by linarith)
    linarith
  nlinarith

end SS.Fast.Checksum

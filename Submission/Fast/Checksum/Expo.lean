import Submission.Fast.Checksum.Matches
import Submission.Fast.Checksum.Domin

/-!
# Exponent bounds for the checksum sizes

For a valid pattern: `α (TD - TA) ≤ Γ 2^20 n` and `α W ≤ Γ 2^20 n`, hence `B ≤ 2^{τ n + 1}`,
`R_j ≤ 2^{α SD_j/2^20 + 2 ε d + 1}`, and the size bounds of `Sizes` become
`E nHi ≤ 2^{τ n + 3 ε q d + q + 2}`, `E nLo ≤ 2^{τ n + 3 ε q d + q + 1}`,
`E nM ≤ 2 P 2^{-α U/2^20 + 4 ε q d + q}` (given `2^{τ n + 1} ≤ P ≤ 2^{η n + 1}`).
-/

open Finset Real SS.Fast.Filter SS.Fast.Score

namespace SS.Fast.Checksum

variable {P : ℕ} [NeZero P] {q d s : ℕ}

theorem ceil_toNat_bounds {v : ℚ} (h : 0 ≤ v) : v ≤ (⌈v⌉.toNat : ℚ) ∧ (⌈v⌉.toNat : ℚ) < v + 1 := by
  have h0 : 0 ≤ ⌈v⌉ := Int.ceil_nonneg h
  have : ((⌈v⌉.toNat : ℕ) : ℚ) = (⌈v⌉ : ℚ) := by exact_mod_cast Int.toNat_of_nonneg h0
  rw [this]; exact ⟨Int.le_ceil v, Int.ceil_lt_add_one v⟩

theorem TD_sub_TA (pt : Pat q d) (hv : Valid pt) : (0 : ℚ) ≤ (TD pt : ℚ) - TA pt := by
  have : (0 : ℤ) ≤ TD pt - TA pt := by
    unfold TD TA; rw [← sum_sub_distrib]; exact sum_nonneg fun j _ => by linarith [(hv j).1]
  exact_mod_cast (by exact_mod_cast this : (0 : ℚ) ≤ ((TD pt - TA pt : ℤ) : ℚ))

theorem TD_sub_TE (pt : Pat q d) (hv : Valid pt) : (0 : ℚ) ≤ (TD pt : ℚ) - TE pt := by
  have : (0 : ℤ) ≤ TD pt - TE pt := by
    unfold TD TE; rw [← sum_sub_distrib]; exact sum_nonneg fun j _ => by linarith [(hv j).2.1]
  exact_mod_cast (by exact_mod_cast this : (0 : ℚ) ≤ ((TD pt - TE pt : ℤ) : ℚ))

theorem Wz_cast (pt : Pat q d) : ((Wz pt : ℤ) : ℚ) = 2 * TD pt - TA pt - TE pt := by
  unfold Wz; push_cast; ring

theorem aW_le (pt : Pat q d) : αq s pt * Wz pt ≤ Γq * 2 ^ 20 * nn (q := q) (d := d) s := by
  unfold αq; split_ifs with h
  · simpa using h
  · push_neg at h
    have hW : (0 : ℚ) < Wz pt := lt_of_le_of_lt (by unfold Γq; positivity) h
    rw [div_mul_cancel₀ _ hW.ne']

theorem aDA_le (pt : Pat q d) (hv : Valid pt) :
    αq s pt * ((TD pt : ℚ) - TA pt) ≤ Γq * 2 ^ 20 * nn (q := q) (d := d) s := by
  have h1 := TD_sub_TE pt hv
  calc αq s pt * ((TD pt : ℚ) - TA pt) ≤ αq s pt * Wz pt :=
        mul_le_mul_of_nonneg_left (by rw [Wz_cast]; linarith) (αq_nonneg pt)
    _ ≤ _ := aW_le pt

theorem eB_bounds (pt : Pat q d) (hv : Valid pt) :
    (ηq - τq) * nn (q := q) (d := d) s + αq s pt * ((TD pt : ℚ) - TA pt) / 2 ^ 20 ≤ (eB s pt : ℚ) ∧
      (eB s pt : ℚ) < τq * nn (q := q) (d := d) s + 1 := by
  have h0 : 0 ≤ (ηq - τq) * nn (q := q) (d := d) s + αq s pt * ((TD pt : ℚ) - TA pt) / 2 ^ 20 := by
    have := mul_nonneg (αq_nonneg (s := s) pt) (TD_sub_TA pt hv)
    have : (0 : ℚ) ≤ ηq - τq := by norm_num [ηq, τq]
    positivity
  obtain ⟨h1, h2⟩ := ceil_toNat_bounds h0
  refine ⟨h1, lt_of_lt_of_le h2 ?_⟩
  have := aDA_le (s := s) pt hv
  have hn : (0 : ℚ) ≤ nn (q := q) (d := d) s := by positivity
  have e : τq * nn (q := q) (d := d) s = (ηq - τq) * nn (q := q) (d := d) s + Γq * nn (q := q) (d := d) s := by
    rw [← add_mul]; congr 1; norm_num [ηq, τq, Γq]
  have : αq s pt * ((TD pt : ℚ) - TA pt) / 2 ^ 20 ≤ Γq * nn (q := q) (d := d) s := by
    rw [div_le_iff₀ (by norm_num)]; linarith
  linarith

theorem eR_le (pt : Pat q d) (hv : Valid pt) (j : Fin q) :
    (eR s pt j : ℚ) ≤ αq s pt * SD pt j / 2 ^ 20 + 2 * εq * d + 1 := by
  have h0 : 0 ≤ αq s pt * SD pt j / 2 ^ 20 + 2 * εq * d := by
    have : (0 : ℚ) ≤ SD pt j := by exact_mod_cast (hv j).2.2.1
    have := αq_nonneg (s := s) pt
    unfold εq; positivity
  have := (ceil_toNat_bounds h0).2
  have h1 : eR s pt j ≤ ⌈αq s pt * SD pt j / 2 ^ 20 + 2 * εq * d⌉.toNat := min_le_left _ _
  have : (eR s pt j : ℚ) ≤ (⌈αq s pt * SD pt j / 2 ^ 20 + 2 * εq * d⌉.toNat : ℚ) := by exact_mod_cast h1
  linarith

theorem two_pow_nat (e : ℕ) : ((2 ^ e : ℕ) : ℝ) = (2 : ℝ) ^ (e : ℝ) := by
  rw [Real.rpow_natCast]; push_cast; rfl

theorem Rz_rpow (pt : Pat q d) (hv : Valid pt) (j : Fin q) :
    (Rz s pt j : ℝ) ≤ (2 : ℝ) ^ ((αq s pt : ℝ) * SD pt j / 2 ^ 20 + 2 * εq * d + 1) := by
  unfold Rz; rw [two_pow_nat]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  have := eR_le (s := s) pt hv j
  exact_mod_cast this

theorem Bz_rpow_le (pt : Pat q d) (hv : Valid pt) :
    (Bz s pt : ℝ) ≤ (2 : ℝ) ^ ((τq : ℝ) * nn (q := q) (d := d) s + 1) := by
  unfold Bz; rw [two_pow_nat]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  have := (eB_bounds (s := s) pt hv).2.le
  exact_mod_cast this

theorem Bz_rpow_ge (pt : Pat q d) (hv : Valid pt) :
    (2 : ℝ) ^ (((ηq : ℝ) - τq) * nn (q := q) (d := d) s + (αq s pt : ℝ) * ((TD pt : ℝ) - TA pt) / 2 ^ 20) ≤
      (Bz s pt : ℝ) := by
  unfold Bz; rw [two_pow_nat]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  have := (eB_bounds (s := s) pt hv).1
  exact_mod_cast this

theorem Hc_real (B : ℕ) (hB : 0 < B) : (Hc P B : ℝ) ≤ P / B + 1 := by
  unfold Hc
  have hB' : (0 : ℝ) < B := by exact_mod_cast hB
  have : ((P + B - 1) / B : ℕ) * B ≤ P + B - 1 := Nat.div_mul_le_self _ _
  have h2 : (((P + B - 1) / B : ℕ) : ℝ) * B ≤ P + B := by
    have : ((P + B - 1) / B : ℕ) * B ≤ P + B := by omega
    exact_mod_cast this
  rw [div_add_one hB'.ne', le_div_iff₀ hB']; exact h2

theorem HcB_le (B : ℕ) (hB : 0 < B) : (Hc P B : ℝ) * B ≤ P + B := by
  have := Hc_real (P := P) B hB
  have hB' : (0 : ℝ) < B := by exact_mod_cast hB
  calc (Hc P B : ℝ) * B ≤ (P / B + 1) * B := mul_le_mul_of_nonneg_right this hB'.le
    _ = P + B := by field_simp

/-- Products of per-block factors `R_j 2^{-T_j}`. -/
theorem prod_R (pt : Pat q d) (hv : Valid pt) (c : ℝ) (T : Fin q → ℝ)
    (hT : ∀ j, -T j ≤ -((αq s pt : ℝ) * c * SD pt j) / 2 ^ 20 * 0 + (-T j)) :
    ∏ j, ((Rz s pt j : ℝ) * (2 : ℝ) ^ (-T j)) ≤
      (2 : ℝ) ^ (∑ j, ((αq s pt : ℝ) * SD pt j / 2 ^ 20 + 2 * εq * d + 1 - T j)) := by
  rw [Real.rpow_sum_of_pos (by norm_num)]
  refine Finset.prod_le_prod₀ (fun j _ => by positivity) fun j _ => ?_
  rw [sub_eq_add_neg, Real.rpow_add (by norm_num)]
  exact mul_le_mul_of_nonneg_right (Rz_rpow pt hv j) (by positivity)

theorem sum_SD (pt : Pat q d) : ∑ j, (SD pt j : ℝ) = TD pt := by unfold TD; push_cast; rfl
theorem sum_SA (pt : Pat q d) : ∑ j, (SA pt j : ℝ) = TA pt := by unfold TA; push_cast; rfl
theorem sum_SE (pt : Pat q d) : ∑ j, (SE pt j : ℝ) = TE pt := by unfold TE; push_cast; rfl

theorem prod_hi (pt : Pat q d) (hv : Valid pt) :
    ∏ j, ((Rz s pt j : ℝ) * (2 : ℝ) ^ (-((hiT s pt j : ℚ) : ℝ))) ≤
      (2 : ℝ) ^ ((αq s pt : ℝ) * ((TD pt : ℝ) - TA pt) / 2 ^ 20 + 3 * εq * q * d + q) := by
  refine (prod_R pt hv 0 _ (fun j => by simp)).trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_)
  simp only [hiT]; push_cast
  rw [← sum_SD, ← sum_SA, mul_sub, sub_div, mul_sum, mul_sum, sum_div, sum_div, ← sum_sub_distrib]
  rw [add_assoc, show (3 * (εq : ℝ) * q * d + q) = ∑ _j : Fin q, (3 * (εq : ℝ) * d + 1) by
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; ring]
  rw [← sum_add_distrib]
  exact le_of_eq (sum_congr rfl fun j _ => by ring)

theorem prod_lo (pt : Pat q d) (hv : Valid pt) :
    ∏ j, ((Rz s pt j : ℝ) * (2 : ℝ) ^ (-((loT s pt j : ℚ) : ℝ))) ≤
      (2 : ℝ) ^ ((αq s pt : ℝ) * ((TD pt : ℝ) - TE pt) / 2 ^ 20 + 3 * εq * q * d + q) := by
  refine (prod_R pt hv 0 _ (fun j => by simp)).trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_)
  simp only [loT]; push_cast
  rw [← sum_SD, ← sum_SE, mul_sub, sub_div, mul_sum, mul_sum, sum_div, sum_div, ← sum_sub_distrib]
  rw [add_assoc, show (3 * (εq : ℝ) * q * d + q) = ∑ _j : Fin q, (3 * (εq : ℝ) * d + 1) by
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; ring]
  rw [← sum_add_distrib]
  exact le_of_eq (sum_congr rfl fun j _ => by ring)

theorem prod_m (pt : Pat q d) (hv : Valid pt) :
    ∏ j, ((Rz s pt j : ℝ) * (2 : ℝ) ^ (-(((hiT s pt j : ℚ) : ℝ) + ((loT s pt j : ℚ) : ℝ)))) ≤
      (2 : ℝ) ^ (-((αq s pt : ℝ) * (Uz pt : ℝ) / 2 ^ 20) + 4 * εq * q * d + q) := by
  refine (prod_R pt hv 0 _ (fun j => by simp)).trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_)
  simp only [hiT, loT]; push_cast
  have hU : (Uz pt : ℝ) = ∑ j, ((SA pt j : ℝ) + SE pt j - SD pt j) := by
    unfold Uz; push_cast; rw [sum_sub_distrib, sum_add_distrib, sum_SA, sum_SD, sum_SE]
  rw [hU, mul_sum, sum_div, ← sum_neg_distrib]
  rw [add_assoc, show (4 * (εq : ℝ) * q * d + q) = ∑ _j : Fin q, (4 * (εq : ℝ) * d + 1) by
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; ring]
  rw [← sum_add_distrib]
  exact le_of_eq (sum_congr rfl fun j _ => by push_cast; ring)

theorem eB_lt (pt : Pat q d) (hv : Valid pt) :
    (eB s pt : ℚ) < (ηq - τq) * nn (q := q) (d := d) s + αq s pt * ((TD pt : ℚ) - TA pt) / 2 ^ 20 + 1 := by
  have h0 : 0 ≤ (ηq - τq) * nn (q := q) (d := d) s + αq s pt * ((TD pt : ℚ) - TA pt) / 2 ^ 20 := by
    have := mul_nonneg (αq_nonneg (s := s) pt) (TD_sub_TA pt hv)
    have : (0 : ℚ) ≤ ηq - τq := by norm_num [ηq, τq]
    positivity
  exact (ceil_toNat_bounds h0).2

theorem Bz_rpow_le' (pt : Pat q d) (hv : Valid pt) :
    (Bz s pt : ℝ) ≤
      (2 : ℝ) ^ (((ηq : ℝ) - τq) * nn (q := q) (d := d) s + (αq s pt : ℝ) * ((TD pt : ℝ) - TA pt) / 2 ^ 20 + 1) := by
  unfold Bz; rw [two_pow_nat]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  have := (eB_lt (s := s) pt hv).le
  exact_mod_cast this

theorem aDA_real (pt : Pat q d) (hv : Valid pt) :
    (αq s pt : ℝ) * ((TD pt : ℝ) - TA pt) / 2 ^ 20 ≤ (Γq : ℝ) * nn (q := q) (d := d) s := by
  have := aDA_le (s := s) pt hv
  have h : ((αq s pt * ((TD pt : ℚ) - TA pt) : ℚ) : ℝ) ≤ ((Γq * 2 ^ 20 * nn (q := q) (d := d) s : ℚ) : ℝ) := by
    exact_mod_cast this
  push_cast at h
  rw [div_le_iff₀ (by norm_num)]; linarith

theorem aW_real (pt : Pat q d) :
    (αq s pt : ℝ) * (2 * (TD pt : ℝ) - TA pt - TE pt) / 2 ^ 20 ≤ (Γq : ℝ) * nn (q := q) (d := d) s := by
  have := aW_le (s := s) pt
  rw [Wz_cast] at this
  have h : ((αq s pt * (2 * (TD pt : ℚ) - TA pt - TE pt) : ℚ) : ℝ) ≤
      ((Γq * 2 ^ 20 * nn (q := q) (d := d) s : ℚ) : ℝ) := by exact_mod_cast this
  push_cast at h
  rw [div_le_iff₀ (by norm_num)]; linarith

theorem rpow2_mul (x y : ℝ) : (2 : ℝ) ^ x * (2 : ℝ) ^ y = (2 : ℝ) ^ (x + y) := (Real.rpow_add (by norm_num) x y).symm

theorem rpow2_add_two (x : ℝ) : (2 : ℝ) ^ (x + 2) = 4 * (2 : ℝ) ^ x := by
  rw [Real.rpow_add (by norm_num), Real.rpow_two]; ring

theorem rpow2_add_one (x : ℝ) : (2 : ℝ) ^ (x + 1) = 2 * (2 : ℝ) ^ x := by
  rw [Real.rpow_add (by norm_num), Real.rpow_one]; ring

theorem τΓ : (Γq : ℝ) ≤ τq := by norm_num [Γq, τq]
theorem τΔΓ : (τq : ℝ) = ((ηq : ℝ) - τq) + Γq := by norm_num [Γq, τq, ηq]

/-- Expected high-list size, for every `φ`. -/
theorem size_hi (hP : 2 ^ 40 ≤ P) (hPup : (P : ℝ) ≤ (2 : ℝ) ^ ((ηq : ℝ) * nn (q := q) (d := d) s + 1))
    (b φ : Co q d s → ZMod P) (pt : Pat q d) (hv : Valid pt) :
    PE (labLaw (P := P) (q := q) (d := d) s) (fun ω => (nHi b φ ω pt : ℝ)) ≤
      (2 : ℝ) ^ ((τq : ℝ) * nn (q := q) (d := d) s + (3 * εq * q * d + q) + 2) := by
  set n : ℝ := ((nn (q := q) (d := d) s : ℕ) : ℝ)
  set a : ℝ := (αq s pt : ℝ) * ((TD pt : ℝ) - TA pt) / 2 ^ 20
  set c : ℝ := 3 * εq * q * d + q
  have hB := Bz_pos (s := s) pt
  have hB' : (0 : ℝ) < Bz s pt := by exact_mod_cast hB
  have hprod : ∏ j, ((Rz s pt j : ℝ) * (2 : ℝ) ^ (-((hiT s pt j : ℚ) : ℝ))) ≤ (2 : ℝ) ^ (a + c) := by
    have := prod_hi (s := s) pt hv; rw [add_assoc] at this; exact this
  have h1 : (P : ℝ) / Bz s pt * (2 : ℝ) ^ (a + c) ≤ (2 : ℝ) ^ (τq * n + c + 1) := by
    have hPB : (P : ℝ) / Bz s pt ≤ (2 : ℝ) ^ (ηq * n + 1) / (2 : ℝ) ^ (((ηq : ℝ) - τq) * n + a) :=
      div_le_div₀ (by positivity) hPup (by positivity) (Bz_rpow_ge pt hv)
    rw [← Real.rpow_sub (by norm_num)] at hPB
    calc (P : ℝ) / Bz s pt * (2 : ℝ) ^ (a + c) ≤ (2 : ℝ) ^ (ηq * n + 1 - (((ηq : ℝ) - τq) * n + a)) *
          (2 : ℝ) ^ (a + c) := mul_le_mul_of_nonneg_right hPB (by positivity)
      _ = (2 : ℝ) ^ (τq * n + c + 1) := by rw [rpow2_mul]; congr 1; ring
  have h2 : (2 : ℝ) ^ (a + c) ≤ (2 : ℝ) ^ (τq * n + c) := by
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    have h' : a ≤ (Γq : ℝ) * n := aDA_real (s := s) pt hv
    have hn : 0 ≤ n := by positivity
    nlinarith [τΓ, mul_nonneg (sub_nonneg.2 τΓ) hn]
  calc PE (labLaw (P := P) (q := q) (d := d) s) (fun ω => (nHi b φ ω pt : ℝ))
      ≤ Hc P (Bz s pt) * ∏ j, ((Rz s pt j : ℝ) * (2 : ℝ) ^ (-((hiT s pt j : ℚ) : ℝ))) := E_nHi hP b φ pt
    _ ≤ ((P : ℝ) / Bz s pt + 1) * (2 : ℝ) ^ (a + c) :=
        mul_le_mul (Hc_real _ hB) hprod (prod_nonneg fun j _ => by positivity) (by positivity)
    _ = (P : ℝ) / Bz s pt * (2 : ℝ) ^ (a + c) + (2 : ℝ) ^ (a + c) := by ring
    _ ≤ (2 : ℝ) ^ (τq * n + c + 1) + (2 : ℝ) ^ (τq * n + c) := add_le_add h1 h2
    _ ≤ (2 : ℝ) ^ (τq * n + c + 2) := by
        rw [rpow2_add_two, rpow2_add_one]; have := Real.rpow_pos_of_pos (two_pos) (τq * n + c); linarith

/-- Expected low-list size. -/
theorem size_lo (hP : 2 ^ 40 ≤ P) (b : Co q d s → ZMod P) (pt : Pat q d) (hv : Valid pt) :
    PE (labLaw (P := P) (q := q) (d := d) s) (fun ω => (nLo b ω pt : ℝ)) ≤
      (2 : ℝ) ^ ((τq : ℝ) * nn (q := q) (d := d) s + (3 * εq * q * d + q) + 1) := by
  set n : ℝ := ((nn (q := q) (d := d) s : ℕ) : ℝ)
  set a : ℝ := (αq s pt : ℝ) * ((TD pt : ℝ) - TA pt) / 2 ^ 20
  set c : ℝ := 3 * εq * q * d + q
  have hprod : ∏ j, ((Rz s pt j : ℝ) * (2 : ℝ) ^ (-((loT s pt j : ℚ) : ℝ))) ≤
      (2 : ℝ) ^ ((αq s pt : ℝ) * ((TD pt : ℝ) - TE pt) / 2 ^ 20 + c) := by
    have := prod_lo (s := s) pt hv; rw [add_assoc] at this; exact this
  calc PE (labLaw (P := P) (q := q) (d := d) s) (fun ω => (nLo b ω pt : ℝ))
      ≤ Bz s pt * ∏ j, ((Rz s pt j : ℝ) * (2 : ℝ) ^ (-((loT s pt j : ℚ) : ℝ))) := E_nLo hP b pt
    _ ≤ (2 : ℝ) ^ (((ηq : ℝ) - τq) * n + a + 1) *
          (2 : ℝ) ^ ((αq s pt : ℝ) * ((TD pt : ℝ) - TE pt) / 2 ^ 20 + c) :=
        mul_le_mul (Bz_rpow_le' pt hv) hprod (prod_nonneg fun j _ => by positivity) (by positivity)
    _ ≤ (2 : ℝ) ^ ((τq : ℝ) * n + c + 1) := by
        rw [rpow2_mul]
        apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
        have := aW_real (s := s) pt
        have e : a + (αq s pt : ℝ) * ((TD pt : ℝ) - TE pt) / 2 ^ 20 =
            (αq s pt : ℝ) * (2 * (TD pt : ℝ) - TA pt - TE pt) / 2 ^ 20 := by simp only [a]; ring
        have := τΔΓ
        nlinarith

/-- Expected number of matches (over phases and labels). -/
theorem size_m (hP : 2 ^ 40 ≤ P) (hPlo : (2 : ℝ) ^ ((τq : ℝ) * nn (q := q) (d := d) s + 1) ≤ P)
    (b : Co q d s → ZMod P) (pt : Pat q d) (hv : Valid pt) :
    PE (unifP (P := P) (Co q d s)) (fun φ => PE (labLaw (P := P) (q := q) (d := d) s)
      (fun ω => (nM b φ ω pt : ℝ))) ≤
      2 * P * (2 : ℝ) ^ (-((αq s pt : ℝ) * (Uz pt : ℝ) / 2 ^ 20) + 4 * εq * q * d + q) := by
  have hB := Bz_pos (s := s) pt
  calc _ ≤ Hc P (Bz s pt) * Bz s pt *
        ∏ j, ((Rz s pt j : ℝ) * (2 : ℝ) ^ (-(((hiT s pt j : ℚ) : ℝ) + ((loT s pt j : ℚ) : ℝ)))) := E_nM hP b pt
    _ ≤ 2 * P * (2 : ℝ) ^ (-((αq s pt : ℝ) * (Uz pt : ℝ) / 2 ^ 20) + 4 * εq * q * d + q) := by
        refine mul_le_mul ?_ (prod_m pt hv) (prod_nonneg fun j _ => by positivity) (by positivity)
        have := HcB_le (P := P) _ hB
        have := (Bz_rpow_le (s := s) pt hv).trans hPlo
        linarith

end SS.Fast.Checksum

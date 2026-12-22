import Submission.Fast.Liu5.AffineFilter
import Submission.Fast.Alias.Prime
import Submission.Fast.Alias.Binom

/-!
# Expected retained volumes and colliding nonzero-discrepancy pairs (Liu §5.4)

We prove the four exact quantitative bounds of Liu §5.4:
1. `choose_mul_r_pow_abs_le`: for all `k ≤ m` and `r > 0`,
   `C(m, k) * r^|2k - m| ≤ (r + r⁻¹)^m`.
2. `expected_retained_le`: for any finite record list `Rec` with keys `key : α → ZMod P`,
   averaging over `(a, s) ∈ affDom P` retains at most `2 * |Rec| / K` records (`1 ≤ K ≤ P`).
3. `expected_nonzero_pair_le`: for any fixed pair with nonzero integer discrepancy `D ≠ 0`
   (`|D| < 2^B`), the probability over uniform `P ∈ primeSet L0 k0` and uniform `(a, s) ∈ affDom P`
   that `P ∣ D` AND `affHit a s L (p mod P)` holds is at most `(2 / K) * (B / (L0 * (2^L0 - 2)))`.
4. `expected_nonzero_pairs_sum_le`: summing over any finite set `Pairs` of nonzero-discrepancy pairs
   yields `≤ |Pairs| * (2 / K) * (B / (L0 * (2^L0 - 2)))`.
-/

open Finset

namespace SS.Fast.Liu5

/-- Exact binomial imbalance bound (Liu §5.4): `C(m, k) * r^|2k - m| ≤ (r + r⁻¹)^m` for all `r > 0`. -/
theorem choose_mul_r_pow_abs_le (m k : ℕ) (hk : k ≤ m) {r : ℝ} (hr : 0 < r) :
    (m.choose k : ℝ) * r ^ (Int.natAbs ((2 * (k : ℤ)) - (m : ℤ))) ≤ (r + r⁻¹) ^ m := by
  have hr_inv : 0 < r⁻¹ := inv_pos.mpr hr
  have h1 : ∀ a b : ℝ, 0 < a → 0 < b → (m.choose k : ℝ) * a ^ k * b ^ (m - k) ≤ (a + b) ^ m := by
    intro a b ha hb
    have h := add_pow a b m
    have hterm := single_le_sum (s := range (m + 1))
      (f := fun j => a ^ j * b ^ (m - j) * (m.choose j : ℝ))
      (fun j _ => by positivity) (mem_range.mpr (by omega : k < m + 1))
    linarith [show (m.choose k : ℝ) * a ^ k * b ^ (m - k) = a ^ k * b ^ (m - k) * (m.choose k : ℝ) by ring]
  by_cases hkm : m ≤ 2 * k
  · have habs : Int.natAbs ((2 * (k : ℤ)) - (m : ℤ)) = 2 * k - m := by omega
    rw [habs]
    have hpow : r ^ (2 * k - m) = r ^ k * (r⁻¹) ^ (m - k) := by
      have hk1 : (2 * k - m) + (m - k) = k := by omega
      have hmul : r ^ (2 * k - m) * r ^ (m - k) = r ^ k := by rw [← pow_add, hk1]
      rw [inv_pow]
      have hpos : r ^ (m - k) ≠ 0 := (pow_pos hr _).ne'
      field_simp [hpos]
      exact hmul
    rw [hpow, ← mul_assoc]
    exact h1 r r⁻¹ hr hr_inv
  · have habs : Int.natAbs ((2 * (k : ℤ)) - (m : ℤ)) = m - 2 * k := by omega
    rw [habs]
    have hpow : r ^ (m - 2 * k) = (r⁻¹) ^ k * r ^ (m - k) := by
      have hk1 : k + (m - 2 * k) = m - k := by omega
      have hmul : r ^ k * r ^ (m - 2 * k) = r ^ (m - k) := by rw [← pow_add, hk1]
      rw [inv_pow]
      have hpos : r ^ k ≠ 0 := (pow_pos hr _).ne'
      field_simp [hpos]
      linarith
    rw [hpow, ← mul_assoc, add_comm r r⁻¹]
    exact h1 r⁻¹ r hr_inv hr

/-- Exact expected retained count over `(a, s) ∈ affDom P`: `|Rec| * L / P ≤ 2 * |Rec| / K`. -/
theorem expected_retained_le {α : Type*} {P K : ℕ} [NeZero P] (hP2 : 2 ≤ P)
    (hK : 1 ≤ K) (hKP : K ≤ P) (Rec : Finset α) (key : α → ZMod P) :
    (∑ p ∈ affDom P, ((Rec.filter fun x => affHit p.1 p.2 (intervalLen P K) (key x)).card : ℝ)) /
        ((affDom P).card : ℝ) ≤
      2 * (Rec.card : ℝ) / (K : ℝ) := by
  set L := intervalLen P K
  obtain ⟨hL1, hLP, _, hLK_lt⟩ := intervalLen_bounds hK hKP
  have hsum : ∑ p ∈ affDom P, (Rec.filter fun x => affHit p.1 p.2 L (key x)).card =
      Rec.card * ((P - 1) * L) := by
    have h1 : ∀ p ∈ affDom P, (Rec.filter fun x => affHit p.1 p.2 L (key x)).card =
        ∑ x ∈ Rec, (if affHit p.1 p.2 L (key x) then 1 else 0) := by
      intro p _; rw [card_filter]
    rw [sum_congr rfl h1, sum_comm]
    have h2 : ∀ x ∈ Rec, ∑ p ∈ affDom P, (if affHit p.1 p.2 L (key x) then 1 else 0) = (P - 1) * L :=
      fun x _ => sum_hit_one hLP (key x)
    rw [sum_congr rfl h2, sum_const, smul_eq_mul]
  have hsumR : (∑ p ∈ affDom P, ((Rec.filter fun x => affHit p.1 p.2 L (key x)).card : ℝ)) =
      (Rec.card : ℝ) * (((P - 1) * L : ℕ) : ℝ) := by
    exact_mod_cast hsum
  rw [hsumR, card_affDom]
  have hPm0 : (0 : ℝ) < (P - 1 : ℕ) := by exact_mod_cast (show 0 < P - 1 by omega)
  have hP0 : (0 : ℝ) < P := by exact_mod_cast (show 0 < P by omega)
  have hK0 : (0 : ℝ) < K := by exact_mod_cast (show 0 < K by omega)
  have hLK2 : (L : ℝ) * K ≤ 2 * (P : ℝ) := by
    have hnat : intervalLen P K * K ≤ 2 * P := by omega
    exact_mod_cast hnat
  have hDom : (((P - 1) * P : ℕ) : ℝ) = ((P - 1 : ℕ) : ℝ) * (P : ℝ) := by push_cast; rfl
  rw [hDom, div_le_div_iff₀ (by positivity) hK0]
  push_cast
  have hR0 : (0 : ℝ) ≤ Rec.card := Nat.cast_nonneg _
  have hmul := mul_le_mul_of_nonneg_left hLK2 (mul_nonneg hR0 hPm0.le)
  linarith

/-- For a single fixed nonzero-discrepancy pair (`D ≠ 0`, `|D| < 2^B`) and a fixed key `p0 : ℤ`,
the probability over uniform `P ∈ primeSet L0 k0` and uniform `(a, s) ∈ affDom P` that
`(P : ℤ) ∣ D ∧ affHit a s (intervalLen P K) (p0 : ZMod P)` is at most
`(2 / K) * (B / (L0 * (2^L0 - 2)))` whenever `1 ≤ K ≤ 2^L0`. -/
theorem expected_nonzero_pair_le (L0 k0 B K : ℕ) (hL0 : 2 ≤ L0) (hk0 : 2 * (L0 + k0) ≤ 2 ^ k0)
    (hK : 1 ≤ K) (hKL0 : K ≤ 2 ^ L0) (D p0 : ℤ) (hD : D ≠ 0) (hB : D.natAbs < 2 ^ B) :
    avg (primeSet L0 k0) (fun P =>
        if hP : P = 0 then (0 : ℝ)
        else
          haveI : NeZero P := ⟨hP⟩
          if (P : ℤ) ∣ D then
            (((affDom P).filter fun q => affHit q.1 q.2 (intervalLen P K) (p0 : ZMod P)).card : ℝ) /
              ((affDom P).card : ℝ)
          else 0) ≤
      (2 / (K : ℝ)) * ((B : ℝ) / ((L0 : ℝ) * ((2 : ℝ) ^ L0 - 2))) := by
  have hK0 : (0 : ℝ) < K := by exact_mod_cast (show 0 < K by omega)
  have hpt : ∀ P ∈ primeSet L0 k0,
      (if hP : P = 0 then (0 : ℝ)
       else
         haveI : NeZero P := ⟨hP⟩
         if (P : ℤ) ∣ D then
           (((affDom P).filter fun q => affHit q.1 q.2 (intervalLen P K) (p0 : ZMod P)).card : ℝ) /
             ((affDom P).card : ℝ)
         else 0) ≤
      (2 / (K : ℝ)) * (if (P : ℤ) ∣ D then (1 : ℝ) else 0) := by
    intro P hPm
    obtain ⟨hPrime, hPlo, _⟩ := mem_primeSet hPm
    have hP0 : P ≠ 0 := hPrime.ne_zero
    have hP2 : 2 ≤ P := hPrime.two_le
    have hKP : K ≤ P := le_trans hKL0 hPlo.le
    rw [dif_neg hP0]
    haveI : NeZero P := ⟨hP0⟩
    by_cases hdvd : (P : ℤ) ∣ D
    · rw [if_pos hdvd, if_pos hdvd, mul_one]
      have h1 := expected_retained_le (P := P) hP2 hK hKP ({()} : Finset Unit) (fun _ => (p0 : ZMod P))
      simp only [card_singleton, Nat.cast_one, mul_one] at h1
      have hfilt_eq : ∑ q ∈ affDom P, (({()} : Finset Unit).filter fun _ =>
          affHit q.1 q.2 (intervalLen P K) (p0 : ZMod P)).card =
          ((affDom P).filter fun q => affHit q.1 q.2 (intervalLen P K) (p0 : ZMod P)).card := by
        rw [card_filter]
        refine sum_congr rfl fun q _ => ?_
        by_cases h : affHit q.1 q.2 (intervalLen P K) (p0 : ZMod P) <;> simp [h]
      have hfilt_eqR : (∑ q ∈ affDom P, ((({()} : Finset Unit).filter fun _ =>
          affHit q.1 q.2 (intervalLen P K) (p0 : ZMod P)).card : ℝ)) =
          (((affDom P).filter fun q => affHit q.1 q.2 (intervalLen P K) (p0 : ZMod P)).card : ℝ) := by
        exact_mod_cast hfilt_eq
      rw [hfilt_eqR] at h1
      exact h1
    · rw [if_neg hdvd, if_neg hdvd, mul_zero]
  have havg_le : avg (primeSet L0 k0) (fun P =>
        if hP : P = 0 then (0 : ℝ)
        else
          haveI : NeZero P := ⟨hP⟩
          if (P : ℤ) ∣ D then
            (((affDom P).filter fun q => affHit q.1 q.2 (intervalLen P K) (p0 : ZMod P)).card : ℝ) /
              ((affDom P).card : ℝ)
          else 0) ≤
      (2 / (K : ℝ)) * avg (primeSet L0 k0) (fun P => if (P : ℤ) ∣ D then (1 : ℝ) else 0) := by
    unfold avg
    rw [mul_div_assoc', mul_sum]
    exact div_le_div_of_nonneg_right (sum_le_sum hpt) (Nat.cast_nonneg _)
  exact havg_le.trans (mul_le_mul_of_nonneg_left (prob_dvd_le L0 k0 B hL0 hk0 D hD hB) (by positivity))

/-- Summing `expected_nonzero_pair_le` over any finite collection `Pairs` of nonzero-discrepancy
candidate pairs `(pL, pR)` with `pL ≠ pR` and `|pL - pR| < 2^B`. -/
theorem expected_nonzero_pairs_sum_le {ι : Type*} (L0 k0 B K : ℕ)
    (hL0 : 2 ≤ L0) (hk0 : 2 * (L0 + k0) ≤ 2 ^ k0) (hK : 1 ≤ K) (hKL0 : K ≤ 2 ^ L0)
    (Pairs : Finset ι) (pL pR : ι → ℤ)
    (hne : ∀ x ∈ Pairs, pL x ≠ pR x) (hB : ∀ x ∈ Pairs, (pL x - pR x).natAbs < 2 ^ B) :
    avg (primeSet L0 k0) (fun P =>
        if hP : P = 0 then (0 : ℝ)
        else
          haveI : NeZero P := ⟨hP⟩
          (∑ q ∈ affDom P,
            ((Pairs.filter fun x => (P : ℤ) ∣ (pL x - pR x) ∧
                affHit q.1 q.2 (intervalLen P K) (pL x : ZMod P)).card : ℝ)) /
            ((affDom P).card : ℝ)) ≤
      (Pairs.card : ℝ) * (2 / (K : ℝ)) * ((B : ℝ) / ((L0 : ℝ) * ((2 : ℝ) ^ L0 - 2))) := by
  have hswap : ∀ P ∈ primeSet L0 k0,
      (if hP : P = 0 then (0 : ℝ)
       else
         haveI : NeZero P := ⟨hP⟩
         (∑ q ∈ affDom P,
           ((Pairs.filter fun x => (P : ℤ) ∣ (pL x - pR x) ∧
               affHit q.1 q.2 (intervalLen P K) (pL x : ZMod P)).card : ℝ)) /
           ((affDom P).card : ℝ)) =
      ∑ x ∈ Pairs,
        (if hP : P = 0 then (0 : ℝ)
         else
           haveI : NeZero P := ⟨hP⟩
           if (P : ℤ) ∣ (pL x - pR x) then
             (((affDom P).filter fun q => affHit q.1 q.2 (intervalLen P K) (pL x : ZMod P)).card : ℝ) /
               ((affDom P).card : ℝ)
           else 0) := by
    intro P hPm
    have hP0 : P ≠ 0 := (mem_primeSet hPm).1.ne_zero
    rw [dif_neg hP0]
    haveI : NeZero P := ⟨hP0⟩
    simp_rw [dif_neg hP0]
    have hdiv_in : ∀ x ∈ Pairs,
        (if (P : ℤ) ∣ (pL x - pR x) then
          (((affDom P).filter fun q => affHit q.1 q.2 (intervalLen P K) (pL x : ZMod P)).card : ℝ) /
            ((affDom P).card : ℝ)
        else 0) =
        (if (P : ℤ) ∣ (pL x - pR x) then
          (((affDom P).filter fun q => affHit q.1 q.2 (intervalLen P K) (pL x : ZMod P)).card : ℝ)
        else 0) / ((affDom P).card : ℝ) := by
      intro x _; split_ifs <;> simp
    rw [sum_congr rfl hdiv_in, ← sum_div]
    congr 1
    have hnat : ∑ q ∈ affDom P,
        (Pairs.filter fun x => (P : ℤ) ∣ (pL x - pR x) ∧
            affHit q.1 q.2 (intervalLen P K) (pL x : ZMod P)).card =
        ∑ x ∈ Pairs, if (P : ℤ) ∣ (pL x - pR x) then
          ((affDom P).filter fun q => affHit q.1 q.2 (intervalLen P K) (pL x : ZMod P)).card
        else 0 := by
      simp_rw [card_filter]
      rw [sum_comm]
      refine sum_congr rfl fun x _ => ?_
      by_cases hd : (P : ℤ) ∣ (pL x - pR x)
      · rw [if_pos hd]
        refine sum_congr rfl fun q _ => by simp [hd]
      · rw [if_neg hd]
        refine (sum_eq_zero fun q _ => by simp [hd])
    have hR : (∑ q ∈ affDom P,
        ((Pairs.filter fun x => (P : ℤ) ∣ (pL x - pR x) ∧
            affHit q.1 q.2 (intervalLen P K) (pL x : ZMod P)).card : ℝ)) =
        ∑ x ∈ Pairs, if (P : ℤ) ∣ (pL x - pR x) then
          (((affDom P).filter fun q => affHit q.1 q.2 (intervalLen P K) (pL x : ZMod P)).card : ℝ)
        else 0 := by
      have := congrArg (fun k : ℕ => (k : ℝ)) hnat
      push_cast at this
      convert this using 1
    rw [hR]
  have havg_eq : avg (primeSet L0 k0) (fun P =>
        if hP : P = 0 then (0 : ℝ)
        else
          haveI : NeZero P := ⟨hP⟩
          (∑ q ∈ affDom P,
            ((Pairs.filter fun x => (P : ℤ) ∣ (pL x - pR x) ∧
                affHit q.1 q.2 (intervalLen P K) (pL x : ZMod P)).card : ℝ)) /
            ((affDom P).card : ℝ)) =
      ∑ x ∈ Pairs, avg (primeSet L0 k0) (fun P =>
        if hP : P = 0 then (0 : ℝ)
        else
          haveI : NeZero P := ⟨hP⟩
          if (P : ℤ) ∣ (pL x - pR x) then
            (((affDom P).filter fun q => affHit q.1 q.2 (intervalLen P K) (pL x : ZMod P)).card : ℝ) /
              ((affDom P).card : ℝ)
          else 0) := by
    unfold avg
    rw [sum_congr rfl hswap, sum_comm, sum_div]
  rw [havg_eq]
  calc ∑ x ∈ Pairs, avg (primeSet L0 k0) (fun P => _)
      ≤ ∑ _x ∈ Pairs, (2 / (K : ℝ)) * ((B : ℝ) / ((L0 : ℝ) * ((2 : ℝ) ^ L0 - 2))) :=
        sum_le_sum fun x hx =>
          expected_nonzero_pair_le L0 k0 B K hL0 hk0 hK hKL0 (pL x - pR x) (pL x)
            (sub_ne_zero.mpr (hne x hx)) (hB x hx)
    _ = (Pairs.card : ℝ) * (2 / (K : ℝ)) * ((B : ℝ) / ((L0 : ℝ) * ((2 : ℝ) ^ L0 - 2))) := by
        rw [sum_const, nsmul_eq_mul, mul_assoc]

end SS.Fast.Liu5

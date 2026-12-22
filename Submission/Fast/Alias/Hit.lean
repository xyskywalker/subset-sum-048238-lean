import Submission.Fast.Alias.Dist

/-!
# A random small modulus hits one of many distinct weights

`hit_prob`: if `W` is a nonempty set of integers whose pairwise differences are below `2^Bd`, then for a
uniform prime `p` of the window `(2^L, 2^(L+k)]` and a uniform residue `j < p`,
`Pr[∃ w ∈ W, w mod p = j] ≥ 1 / ((1/|W| + β) 2^(L+k))`, `β = Bd / (L (2^L - 2))`.
-/

open Finset

namespace SS.Fast

theorem sq_sum_le_card_mul {β : Type*} (s : Finset β) (f : β → ℝ) :
    (∑ i ∈ s, f i) ^ 2 ≤ s.card * ∑ i ∈ s, f i ^ 2 := by
  have h : 0 ≤ ∑ i ∈ s, ∑ j ∈ s, (f i - f j) ^ 2 := sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  have e : ∑ i ∈ s, ∑ j ∈ s, (f i - f j) ^ 2 = 2 * (s.card * ∑ i ∈ s, f i ^ 2) - 2 * (∑ i ∈ s, f i) ^ 2 := by
    simp only [sub_sq, sum_add_distrib, sum_sub_distrib, sum_const, nsmul_eq_mul, ← mul_sum, ← sum_mul]
    ring
  linarith

/-- Cauchy–Schwarz on the fibres of `g`. -/
theorem card_sq_le_image {β γ : Type*} [DecidableEq γ] (W : Finset β) (g : β → γ) :
    (W.card : ℝ) ^ 2 ≤ (W.image g).card * ((W ×ˢ W).filter fun xy => g xy.1 = g xy.2).card := by
  set z : γ → ℝ := fun a => ((W.filter fun x => g x = a).card : ℝ)
  have hsum : ∑ a ∈ W.image g, z a = W.card := by
    simp only [z]
    exact_mod_cast (card_eq_sum_card_image g W).symm
  have hsq : ∑ a ∈ W.image g, z a ^ 2 = ((W ×ˢ W).filter fun xy => g xy.1 = g xy.2).card := by
    simp only [z, sq]
    push_cast
    simp only [card_eq_sum_ones, Nat.cast_sum, Nat.cast_one, sum_mul, mul_sum, mul_one, sum_filter]
    rw [sum_product]
    rw [sum_comm]
    refine sum_congr rfl fun x hx => ?_
    rw [sum_comm]
    refine sum_congr rfl fun y _ => ?_
    have e : ∀ a, ((if g y = a then 1 else 0 : ℕ) : ℝ) * ((if g x = a then 1 else 0 : ℕ) : ℝ) =
        if g x = a then ((if g x = g y then 1 else 0 : ℕ) : ℝ) else 0 := by
      intro a; split_ifs <;> simp_all
    rw [sum_congr rfl fun a _ => e a, sum_ite_eq (W.image g) (g x), if_pos (mem_image_of_mem g hx)]
  rw [← hsum, ← hsq]
  exact sq_sum_le_card_mul _ _

/-- `avg (1/X) ≥ 1 / avg X` for positive `X`. -/
theorem avg_inv_ge {β : Type*} (s : Finset β) (hs : s.Nonempty) (X : β → ℝ) (hX : ∀ x ∈ s, 0 < X x) :
    1 / avg s X ≤ avg s (fun x => 1 / X x) := by
  have hc : (0 : ℝ) < s.card := by exact_mod_cast hs.card_pos
  have hA : 0 < avg s X := by
    unfold avg; exact div_pos (sum_pos (fun x hx => hX x hx) hs) hc
  set A := avg s X
  -- tangent line: 1/X ≥ 2/A - X/A²
  have tl : ∀ x ∈ s, 2 / A - X x / A ^ 2 ≤ 1 / X x := by
    intro x hx
    have hx0 := hX x hx
    rw [div_sub_div _ _ hA.ne' (by positivity), div_le_div_iff₀ (by positivity) hx0]
    nlinarith [sq_nonneg (X x - A), mul_pos hA hA]
  have h1 := avg_le_avg s _ _ tl
  have h2 : avg s (fun x => 2 / A - X x / A ^ 2) = 1 / A := by
    unfold avg
    rw [sum_sub_distrib, sum_const, nsmul_eq_mul, ← sum_div]
    have : ∑ x ∈ s, X x = A * s.card := by unfold A avg; field_simp
    rw [this]; field_simp; ring
  linarith

/-- Pairs of distinct elements of `W` whose difference `p` divides. -/
def coll (W : Finset ℤ) (p : ℕ) : ℝ :=
  ∑ xy ∈ W ×ˢ W, if xy.1 ≠ xy.2 ∧ (p : ℤ) ∣ xy.1 - xy.2 then (1 : ℝ) else 0

theorem coll_nonneg (W : Finset ℤ) (p : ℕ) : 0 ≤ coll W p :=
  sum_nonneg fun _ _ => by split_ifs <;> norm_num

theorem avg_range_hit (W : Finset ℤ) (p : ℕ) (hp : 0 < p) :
    avg (range p) (fun j => if ∃ w ∈ W, (w % (p : ℤ)).toNat = j then (1 : ℝ) else 0) =
      (W.image fun w => (w % (p : ℤ)).toNat).card / p := by
  unfold avg
  rw [sum_boole, card_range]
  have e : (range p).filter (fun j => ∃ w ∈ W, (w % (p : ℤ)).toNat = j) = W.image fun w => (w % (p : ℤ)).toNat := by
    ext j
    simp only [mem_filter, mem_range, mem_image]
    constructor
    · rintro ⟨_, w, hw, h⟩; exact ⟨w, hw, h⟩
    · rintro ⟨w, hw, rfl⟩
      refine ⟨?_, w, hw, rfl⟩
      have h0 : 0 ≤ w % (p : ℤ) := Int.emod_nonneg _ (by exact_mod_cast hp.ne')
      have h1 : w % (p : ℤ) < p := Int.emod_lt_of_pos _ (by exact_mod_cast hp)
      omega
  rw [e]

theorem pairs_le (W : Finset ℤ) (p : ℕ) (hp : 0 < p) :
    ((((W ×ˢ W).filter fun xy : ℤ × ℤ => (xy.1 % (p : ℤ)).toNat = (xy.2 % (p : ℤ)).toNat).card : ℕ) : ℝ) ≤
      W.card + coll W p := by
  rw [card_filter]
  push_cast
  have hdiag : ∑ xy ∈ W ×ˢ W, (if xy.1 = xy.2 then (1 : ℝ) else 0) = W.card := by
    rw [sum_product]
    simp only [sum_ite_eq, ite_true]
    rw [sum_boole]; simp
  rw [← hdiag, coll, ← sum_add_distrib]
  refine sum_le_sum fun xy _ => ?_
  split_ifs with h1 h2 h3 h3 <;> try norm_num
  · exfalso
    apply h3
    refine ⟨h2, ?_⟩
    have h0x : 0 ≤ xy.1 % (p : ℤ) := Int.emod_nonneg _ (by exact_mod_cast hp.ne')
    have h0y : 0 ≤ xy.2 % (p : ℤ) := Int.emod_nonneg _ (by exact_mod_cast hp.ne')
    have : xy.1 % (p : ℤ) = xy.2 % (p : ℤ) := by omega
    exact Int.ModEq.dvd (show Int.ModEq p xy.2 xy.1 from this.symm)

theorem hit_one (W : Finset ℤ) (hW : W.Nonempty) (p : ℕ) (hp : 0 < p) (T : ℝ) (hpT : (p : ℝ) ≤ T) :
    (W.card : ℝ) ^ 2 / T * (1 / (W.card + coll W p)) ≤
      avg (range p) (fun j => if ∃ w ∈ W, (w % (p : ℤ)).toNat = j then (1 : ℝ) else 0) := by
  rw [avg_range_hit W p hp]
  have cs := card_sq_le_image W (fun w => (w % (p : ℤ)).toNat)
  have hpr := pairs_le W p hp
  have hWc : (0 : ℝ) < W.card := by exact_mod_cast hW.card_pos
  have hc := coll_nonneg W p
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp
  set I : ℝ := ((W.image fun w => (w % (p : ℤ)).toNat).card : ℝ)
  set Q : ℝ := ((((W ×ˢ W).filter fun xy : ℤ × ℤ => (xy.1 % (p : ℤ)).toNat = (xy.2 % (p : ℤ)).toNat).card : ℕ) : ℝ)
  have hI : 0 ≤ I := Nat.cast_nonneg _
  have hQ : 0 ≤ Q := Nat.cast_nonneg _
  -- |W|^2 ≤ I Q ≤ I (|W| + coll)
  have h1 : (W.card : ℝ) ^ 2 ≤ I * (W.card + coll W p) := cs.trans (mul_le_mul_of_nonneg_left hpr hI)
  have hS : 0 < (W.card : ℝ) + coll W p := by linarith
  have hT : 0 < T := lt_of_lt_of_le hpR hpT
  rw [div_mul_div_comm, mul_one, div_le_div_iff₀ (mul_pos hT hS) hpR]
  calc (W.card : ℝ) ^ 2 * p ≤ I * (W.card + coll W p) * p := mul_le_mul_of_nonneg_right h1 hpR.le
    _ ≤ I * (T * (W.card + coll W p)) := by nlinarith

theorem hit_prob (L k Bd : ℕ) (hL : 2 ≤ L) (hk : 2 * (L + k) ≤ 2 ^ k) (W : Finset ℤ) (hW : W.Nonempty)
    (hB : ∀ x ∈ W, ∀ y ∈ W, (x - y).natAbs < 2 ^ Bd) :
    1 / ((1 / W.card + Bd / (L * ((2 : ℝ) ^ L - 2))) * 2 ^ (L + k)) ≤
      avg (primeSet L k) (fun p => avg (range p)
        (fun j => if ∃ w ∈ W, (w % (p : ℤ)).toNat = j then (1 : ℝ) else 0)) := by
  set β : ℝ := Bd / (L * ((2 : ℝ) ^ L - 2))
  set T : ℝ := 2 ^ (L + k)
  have hne := primeSet_nonempty L k hL hk
  have hWc : (0 : ℝ) < W.card := by exact_mod_cast hW.card_pos
  have hT : 0 < T := by positivity
  have h4 : (4 : ℝ) ≤ 2 ^ L := by
    have : (2 : ℝ) ^ 2 ≤ 2 ^ L := pow_le_pow_right₀ (by norm_num) hL
    linarith
  have hβ : 0 ≤ β := by
    apply div_nonneg (Nat.cast_nonneg _); apply mul_nonneg (Nat.cast_nonneg _); linarith
  -- per prime
  have step1 : avg (primeSet L k) (fun p => (W.card : ℝ) ^ 2 / T * (1 / (W.card + coll W p))) ≤
      avg (primeSet L k) (fun p => avg (range p)
        (fun j => if ∃ w ∈ W, (w % (p : ℤ)).toNat = j then (1 : ℝ) else 0)) := by
    apply avg_le_avg
    intro p hp
    obtain ⟨hpr, hpl, hpu⟩ := mem_primeSet hp
    exact hit_one W hW p hpr.pos T (by simp only [T]; exact_mod_cast hpu)
  -- expected collisions
  have hcoll : avg (primeSet L k) (fun p => coll W p) ≤ (W.card : ℝ) ^ 2 * β := by
    have e : avg (primeSet L k) (fun p => coll W p) =
        ∑ xy ∈ W ×ˢ W, avg (primeSet L k) (fun p => if xy.1 ≠ xy.2 ∧ (p : ℤ) ∣ xy.1 - xy.2 then (1 : ℝ) else 0) := by
      unfold avg coll; rw [← sum_div, sum_comm]
    rw [e]
    calc ∑ xy ∈ W ×ˢ W, avg (primeSet L k) (fun p => if xy.1 ≠ xy.2 ∧ (p : ℤ) ∣ xy.1 - xy.2 then (1 : ℝ) else 0)
        ≤ ∑ xy ∈ W ×ˢ W, β := by
          refine sum_le_sum fun xy hxy => ?_
          obtain ⟨hx, hy⟩ := mem_product.mp hxy
          by_cases hne : xy.1 = xy.2
          · have : avg (primeSet L k) (fun p => if xy.1 ≠ xy.2 ∧ (p : ℤ) ∣ xy.1 - xy.2 then (1 : ℝ) else 0) = 0 := by
              unfold avg; simp [hne]
            rw [this]; exact hβ
          · refine le_trans (avg_le_avg _ _ (fun p : ℕ => if (p : ℤ) ∣ xy.1 - xy.2 then (1 : ℝ) else 0) ?_) ?_
            · intro p _; split_ifs <;> simp_all
            · exact prob_dvd_le L k Bd hL hk _ (sub_ne_zero.mpr hne) (hB _ hx _ hy)
      _ = (W.card : ℝ) ^ 2 * β := by rw [sum_const, card_product, nsmul_eq_mul]; push_cast; ring
  -- Jensen
  have hjen := avg_inv_ge (primeSet L k) hne (fun p => (W.card : ℝ) + coll W p)
    (fun p _ => by have := coll_nonneg W p; linarith)
  have eA : avg (primeSet L k) (fun p => (W.card : ℝ) + coll W p) =
      W.card + avg (primeSet L k) (fun p => coll W p) := by
    unfold avg; rw [sum_add_distrib, sum_const, nsmul_eq_mul, add_div]
    have : (0 : ℝ) < (primeSet L k).card := by exact_mod_cast hne.card_pos
    field_simp
  have esm : avg (primeSet L k) (fun p => (W.card : ℝ) ^ 2 / T * (1 / (W.card + coll W p))) =
      (W.card : ℝ) ^ 2 / T * avg (primeSet L k) (fun p => 1 / ((W.card : ℝ) + coll W p)) := by
    unfold avg; rw [← mul_sum, mul_div_assoc]
  refine le_trans ?_ step1
  rw [esm]
  have hA0 : 0 < (W.card : ℝ) + avg (primeSet L k) (fun p => coll W p) := by
    have : 0 ≤ avg (primeSet L k) (fun p => coll W p) := by
      unfold avg; exact div_nonneg (sum_nonneg fun p _ => coll_nonneg W p) (Nat.cast_nonneg _)
    linarith
  calc 1 / ((1 / W.card + β) * T) = (W.card : ℝ) ^ 2 / T * (1 / (W.card + W.card ^ 2 * β)) := by
        field_simp
    _ ≤ (W.card : ℝ) ^ 2 / T * (1 / (W.card + avg (primeSet L k) (fun p => coll W p))) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply one_div_le_one_div_of_le hA0; linarith
    _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        rw [← eA]; exact hjen

end SS.Fast

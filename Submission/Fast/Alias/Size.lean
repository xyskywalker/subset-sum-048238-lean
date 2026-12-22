import Submission.Fast.Alias.Trial

/-!
# Sizes of the filtered lists and of the visited pairs

For fixed `M, F, k, p'`:
* `avg_left_len`, `avg_right_len`: averaged over the residue `j' < p'`, each filtered list has exactly
  `#raw / p'` records;
* `avg_visited_le`: averaged over `j'` and over the main prime `P` of a window, the number of visited pairs
  (exact reduced sum `T - Σ_F b`, unreduced sum `≠ t - Σ_F c`) is at most `#rawL · #rawR · β / p'`.
-/

open Finset

namespace SS.Fast

variable {α : Type*} [Fintype α] [DecidableEq α]

def recs (G M : Finset α) (k : ℕ) : Finset (Finset α × Finset α) := G.powerset ×ˢ M.powersetCard k

def wt (F : Finset α) (f : α → ℤ) (r : Finset α × Finset α) : ℤ :=
  ∑ i ∈ r.1, sgn F f i + ∑ i ∈ r.2, sgn F f i

theorem card_recs (G M : Finset α) (k : ℕ) : (recs G M k).card = 2 ^ G.card * M.card.choose k := by
  rw [recs, card_product, card_powerset, card_powersetCard]

def leftList (c : α → ℤ) (P : ℤ) (L M F : Finset α) (k p' j' : ℕ) : Finset (Finset α × Finset α) :=
  (recs L M k).filter fun r => wt F (bred c P) r % (p' : ℤ) = (j' : ℤ)

def rightList (c : α → ℤ) (P T : ℤ) (R M F : Finset α) (k p' j' : ℕ) : Finset (Finset α × Finset α) :=
  (recs R M k).filter fun r => wt F (bred c P) r % (p' : ℤ) = (T - ∑ i ∈ F, bred c P i - j') % (p' : ℤ)

def visited (c : α → ℤ) (P t T : ℤ) (L R M F : Finset α) (k k2 p' j' : ℕ) :
    Finset ((Finset α × Finset α) × (Finset α × Finset α)) :=
  (leftList c P L M F k p' j' ×ˢ rightList c P T R M F k2 p' j').filter fun rr =>
    wt F (bred c P) rr.1 + wt F (bred c P) rr.2 = T - ∑ i ∈ F, bred c P i ∧
      wt F c rr.1 + wt F c rr.2 ≠ t - ∑ i ∈ F, c i

/-- Exactly one residue `j' < p'` satisfies `w ≡ j'`. -/
theorem one_residue (w : ℤ) (p' : ℕ) (hp : 0 < p') :
    ∑ j' ∈ range p', (if w % (p' : ℤ) = (j' : ℤ) then (1 : ℝ) else 0) = 1 := by
  have hpZ : (0 : ℤ) < p' := by exact_mod_cast hp
  have h0 : 0 ≤ w % (p' : ℤ) := Int.emod_nonneg _ hpZ.ne'
  have h1 : w % (p' : ℤ) < p' := Int.emod_lt_of_pos _ hpZ
  rw [sum_boole]
  have : (range p').filter (fun j' : ℕ => w % (p' : ℤ) = (j' : ℤ)) = {(w % (p' : ℤ)).toNat} := by
    ext j
    simp only [mem_filter, mem_range, mem_singleton]
    omega
  rw [this, card_singleton]; norm_num

/-- Exactly one residue `j' < p'` satisfies `w ≡ U - j'`. -/
theorem one_residue' (w U : ℤ) (p' : ℕ) (hp : 0 < p') :
    ∑ j' ∈ range p', (if w % (p' : ℤ) = (U - j') % (p' : ℤ) then (1 : ℝ) else 0) = 1 := by
  have hpZ : (0 : ℤ) < p' := by exact_mod_cast hp
  have key : ∀ j' : ℕ, j' < p' → (w % (p' : ℤ) = (U - j') % (p' : ℤ) ↔ (U - w) % (p' : ℤ) = (j' : ℤ)) := by
    intro j' hj
    have hjj : (j' : ℤ) % p' = j' := Int.emod_eq_of_lt (by omega) (by exact_mod_cast hj)
    constructor
    · intro h
      have : Int.ModEq p' w (U - j') := h
      have h2 : Int.ModEq p' (U - w) (U - (U - j')) := this.sub_left U
      rw [sub_sub_cancel] at h2
      unfold Int.ModEq at h2; rw [h2, hjj]
    · intro h
      have : Int.ModEq p' (U - w) j' := by unfold Int.ModEq; rw [h, hjj]
      have h2 : Int.ModEq p' (U - (U - w)) (U - j') := this.sub_left U
      rw [sub_sub_cancel] at h2
      exact h2
  calc ∑ j' ∈ range p', (if w % (p' : ℤ) = (U - j') % (p' : ℤ) then (1 : ℝ) else 0)
      = ∑ j' ∈ range p', (if (U - w) % (p' : ℤ) = (j' : ℤ) then (1 : ℝ) else 0) :=
        sum_congr rfl fun j' hj => if_congr (key j' (mem_range.mp hj)) rfl rfl
    _ = 1 := one_residue (U - w) p' hp

theorem avg_left_len (c : α → ℤ) (P : ℤ) (L M F : Finset α) (k p' : ℕ) (hp : 0 < p') :
    avg (range p') (fun j' => ((leftList c P L M F k p' j').card : ℝ)) = (recs L M k).card / p' := by
  unfold avg leftList
  rw [card_range]
  congr 1
  simp only [card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  rw [sum_comm]
  rw [sum_congr rfl fun r _ => one_residue (wt F (bred c P) r) p' hp]
  simp

theorem avg_right_len (c : α → ℤ) (P T : ℤ) (R M F : Finset α) (k p' : ℕ) (hp : 0 < p') :
    avg (range p') (fun j' => ((rightList c P T R M F k p' j').card : ℝ)) = (recs R M k).card / p' := by
  unfold avg rightList
  rw [card_range]
  congr 1
  simp only [card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  rw [sum_comm]
  rw [sum_congr rfl fun r _ => one_residue' (wt F (bred c P) r) (T - ∑ i ∈ F, bred c P i) p' hp]
  simp

/-- Reduction changes a flipped sum by a multiple of `P`. -/
theorem dvd_sgn_sub (c : α → ℤ) (P : ℤ) (F U : Finset α) :
    P ∣ ∑ i ∈ U, sgn F (bred c P) i - ∑ i ∈ U, sgn F c i := by
  rw [← sum_sub_distrib]
  apply dvd_sum; intro i _
  unfold sgn bred
  split_ifs
  · exact ⟨c i / P, by rw [Int.emod_def]; ring⟩
  · exact ⟨-(c i / P), by rw [Int.emod_def]; ring⟩

theorem dvd_bred_sub (c : α → ℤ) (P : ℤ) (U : Finset α) : P ∣ ∑ i ∈ U, bred c P i - ∑ i ∈ U, c i := by
  rw [← sum_sub_distrib]
  apply dvd_sum; intro i _
  unfold bred
  exact ⟨-(c i / P), by rw [Int.emod_def]; ring⟩

/-- A visited pair forces `P ∣ D` with `D ≠ 0`, `D` independent of `P`. -/
theorem visit_dvd (c : α → ℤ) (P t T : ℤ) (hT : P ∣ T - t) (F : Finset α) (r1 r2 : Finset α × Finset α)
    (h1 : wt F (bred c P) r1 + wt F (bred c P) r2 = T - ∑ i ∈ F, bred c P i)
    (h2 : wt F c r1 + wt F c r2 ≠ t - ∑ i ∈ F, c i) :
    P ∣ (wt F c r1 + wt F c r2 - (t - ∑ i ∈ F, c i)) ∧ wt F c r1 + wt F c r2 - (t - ∑ i ∈ F, c i) ≠ 0 := by
  refine ⟨?_, sub_ne_zero.mpr h2⟩
  have a1 := dvd_sgn_sub c P F r1.1
  have a2 := dvd_sgn_sub c P F r1.2
  have a3 := dvd_sgn_sub c P F r2.1
  have a4 := dvd_sgn_sub c P F r2.2
  have a5 := dvd_bred_sub c P F
  unfold wt at h1 ⊢
  have e : (∑ i ∈ r1.1, sgn F c i + ∑ i ∈ r1.2, sgn F c i + (∑ i ∈ r2.1, sgn F c i + ∑ i ∈ r2.2, sgn F c i) -
      (t - ∑ i ∈ F, c i)) =
      (T - t) - (∑ i ∈ r1.1, sgn F (bred c P) i - ∑ i ∈ r1.1, sgn F c i)
        - (∑ i ∈ r1.2, sgn F (bred c P) i - ∑ i ∈ r1.2, sgn F c i)
        - (∑ i ∈ r2.1, sgn F (bred c P) i - ∑ i ∈ r2.1, sgn F c i)
        - (∑ i ∈ r2.2, sgn F (bred c P) i - ∑ i ∈ r2.2, sgn F c i)
        - (∑ i ∈ F, bred c P i - ∑ i ∈ F, c i) := by linarith
  rw [e]
  exact dvd_sub (dvd_sub (dvd_sub (dvd_sub (dvd_sub hT a1) a2) a3) a4) a5

/-- Visited pairs, averaged over `j'` and over the main prime. -/
theorem avg_visited_le (c : α → ℤ) (t : ℤ) (Tq : ℕ → ℤ) (hT : ∀ P : ℕ, (P : ℤ) ∣ Tq P - t)
    (L R M F : Finset α) (k k2 p' : ℕ) (hp : 0 < p') (L0 k0 B : ℕ) (hL0 : 2 ≤ L0) (hk0 : 2 * (L0 + k0) ≤ 2 ^ k0)
    (hB : ∀ r1 r2 : Finset α × Finset α, (wt F c r1 + wt F c r2 - (t - ∑ i ∈ F, c i)).natAbs < 2 ^ B) :
    avg (primeSet L0 k0) (fun P => avg (range p') (fun j' =>
        ((visited c (P : ℤ) t (Tq P) L R M F k k2 p' j').card : ℝ))) ≤
      (recs L M k).card * (recs R M k2).card * (B / (L0 * ((2 : ℝ) ^ L0 - 2))) / p' := by
  have hpR : (0 : ℝ) < p' := by exact_mod_cast hp
  set D : (Finset α × Finset α) × (Finset α × Finset α) → ℤ :=
    fun rr => wt F c rr.1 + wt F c rr.2 - (t - ∑ i ∈ F, c i)
  -- per prime: Σ_j' |visited| ≤ Σ_{raw pairs} [P ∣ D ∧ D ≠ 0]
  have per : ∀ P : ℕ, avg (range p') (fun j' => ((visited c (P : ℤ) t (Tq P) L R M F k k2 p' j').card : ℝ)) ≤
      (∑ rr ∈ recs L M k ×ˢ recs R M k2, if (P : ℤ) ∣ D rr ∧ D rr ≠ 0 then (1 : ℝ) else 0) / p' := by
    intro P
    have hsub : ∀ j', ((visited c (P : ℤ) t (Tq P) L R M F k k2 p' j').card : ℝ) ≤
        ∑ rr ∈ recs L M k ×ˢ recs R M k2, (if (P : ℤ) ∣ D rr ∧ D rr ≠ 0 then (1 : ℝ) else 0) *
          (if wt F (bred c (P : ℤ)) rr.1 % (p' : ℤ) = (j' : ℤ) then (1 : ℝ) else 0) := by
      intro j'
      have hs : visited c (P : ℤ) t (Tq P) L R M F k k2 p' j' ⊆ (recs L M k ×ˢ recs R M k2).filter
          fun rr => ((P : ℤ) ∣ D rr ∧ D rr ≠ 0) ∧ wt F (bred c (P : ℤ)) rr.1 % (p' : ℤ) = (j' : ℤ) := by
        intro rr hrr
        simp only [visited, leftList, rightList, mem_filter, mem_product] at hrr
        obtain ⟨⟨⟨h1, h2⟩, h3, _⟩, h4, h5⟩ := hrr
        exact mem_filter.mpr ⟨mem_product.mpr ⟨h1, h3⟩, visit_dvd c (P : ℤ) t (Tq P) (hT P) F rr.1 rr.2 h4 h5, h2⟩
      calc ((visited c (P : ℤ) t (Tq P) L R M F k k2 p' j').card : ℝ)
          ≤ (((recs L M k ×ˢ recs R M k2).filter fun rr =>
              ((P : ℤ) ∣ D rr ∧ D rr ≠ 0) ∧ wt F (bred c (P : ℤ)) rr.1 % (p' : ℤ) = (j' : ℤ)).card : ℝ) := by
            exact_mod_cast card_le_card hs
        _ = _ := by
            rw [card_filter]; push_cast
            refine sum_congr rfl fun rr _ => ?_
            split_ifs <;> simp_all
    unfold avg
    rw [card_range]
    apply div_le_div_of_nonneg_right _ hpR.le
    calc ∑ j' ∈ range p', ((visited c (P : ℤ) t (Tq P) L R M F k k2 p' j').card : ℝ)
        ≤ ∑ j' ∈ range p', ∑ rr ∈ recs L M k ×ˢ recs R M k2, (if (P : ℤ) ∣ D rr ∧ D rr ≠ 0 then (1 : ℝ) else 0) *
          (if wt F (bred c (P : ℤ)) rr.1 % (p' : ℤ) = (j' : ℤ) then (1 : ℝ) else 0) := sum_le_sum fun j' _ => hsub j'
      _ = ∑ rr ∈ recs L M k ×ˢ recs R M k2, (if (P : ℤ) ∣ D rr ∧ D rr ≠ 0 then (1 : ℝ) else 0) := by
          rw [sum_comm]
          refine sum_congr rfl fun rr _ => ?_
          rw [← mul_sum, one_residue _ p' hp, mul_one]
  calc avg (primeSet L0 k0) (fun P => avg (range p') (fun j' =>
        ((visited c (P : ℤ) t (Tq P) L R M F k k2 p' j').card : ℝ)))
      ≤ avg (primeSet L0 k0) (fun P =>
          (∑ rr ∈ recs L M k ×ˢ recs R M k2, if (P : ℤ) ∣ D rr ∧ D rr ≠ 0 then (1 : ℝ) else 0) / p') :=
        avg_le_avg _ _ _ fun P _ => per P
    _ = (∑ rr ∈ recs L M k ×ˢ recs R M k2,
          avg (primeSet L0 k0) (fun P => if (P : ℤ) ∣ D rr ∧ D rr ≠ 0 then (1 : ℝ) else 0)) / p' := by
        unfold avg; simp only [← sum_div]; rw [sum_comm]; ring
    _ ≤ (∑ rr ∈ recs L M k ×ˢ recs R M k2, (B / (L0 * ((2 : ℝ) ^ L0 - 2)))) / p' := by
        apply div_le_div_of_nonneg_right _ hpR.le
        refine sum_le_sum fun rr _ => ?_
        by_cases hD0 : D rr = 0
        · have : avg (primeSet L0 k0) (fun P : ℕ => if (P : ℤ) ∣ D rr ∧ D rr ≠ 0 then (1 : ℝ) else 0) = 0 := by
            unfold avg; simp [hD0]
          rw [this]
          have h4 : (4 : ℝ) ≤ 2 ^ L0 := by
            have : (2 : ℝ) ^ 2 ≤ 2 ^ L0 := pow_le_pow_right₀ (by norm_num) hL0
            linarith
          apply div_nonneg (Nat.cast_nonneg _); apply mul_nonneg (Nat.cast_nonneg _); linarith
        · refine le_trans (avg_le_avg _ _ (fun P : ℕ => if (P : ℤ) ∣ D rr then (1 : ℝ) else 0) ?_) ?_
          · intro P _; split_ifs <;> simp_all
          · exact prob_dvd_le L0 k0 B hL0 hk0 (D rr) hD0 (hB rr.1 rr.2)
    _ = _ := by rw [sum_const, card_product, nsmul_eq_mul]; push_cast; ring

end SS.Fast

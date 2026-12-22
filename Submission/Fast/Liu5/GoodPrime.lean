import Submission.Fast.Liu5.Layer
import Submission.Fast.Alias.Prime
import Submission.Fast.Alias.Binom

/-!
# One good prime for all layers, masks, and partitions (Liu §5.2)

For any two compatible masks `c, c' ⊆ M` of the same center `z` and partition `(M₁, M₂)`,
`symmDiff c c' ⊆ symmDiff c z ∪ symmDiff c' z`? Careful: in Liu §5.2, on `M₁` both `c ∩ M₁` and
`c' ∩ M₁` are within distance `j₁` of `z ∩ M₁`, so they differ on at most `2 * j₁` coordinates;
on `M₂`, both `M₂ \ c` and `M₂ \ c'` are within distance `j₂` of `z ∩ M₂`, so `c ∩ M₂` and
`c' ∩ M₂` ALSO differ on at most `2 * j₂` coordinates!
Hence `|symmDiff c c'| ≤ 2 * (j₁ + j₂)` ALWAYS!

Consequently, `w(c) - w(c') = ∑_{i ∈ c \ c'} w i - ∑_{i ∈ c' \ c} w i` is the signed weight of a
disjoint pair `(P_pos, P_neg)` of subsets of `M` with `|P_pos| + |P_neg| ≤ s` (`s = 2 * (j₁ + j₂)`).
The total number of such pairs is `∑_{d ≤ s} C(m, d) * 2^d`.
By `SS.Fast.prob_dvd_any_le`, a uniform prime `P ∈ primeSet L0 k0` divides NONE of the nonzero
signed differences with failure probability at most
`(∑_{d ≤ s} C(m, d) * 2^d) * (B / (L0 * (2^L0 - 2)))`.
For any such good prime `P`, distinct integer sums `w(c) ≠ w(c')` of compatible masks have
DISTINCT keys modulo `P`.
-/

open Finset

namespace SS.Fast.Liu5

section GoodPrime
variable {n : ℕ}

/-- Triangle inequality for `symmDiff` on `Finset`: `symmDiff A C ⊆ symmDiff A B ∪ symmDiff B C`. -/
theorem symmDiff_triangle (A B C : Finset (Fin n)) :
    symmDiff A C ⊆ symmDiff A B ∪ symmDiff B C := by
  intro i hi
  simp only [mem_union, mem_symmDiff] at hi ⊢
  by_cases hiB : i ∈ B <;> tauto

/-- Any two masks `c, c' ⊆ M` compatible with the same `(z, M₁, j₁, j₂)` satisfy
`|symmDiff c c'| ≤ 2 * (j₁ + j₂)` (Liu §5.2). -/
theorem compatible_symmDiff_card_le {M M₁ z c c' : Finset (Fin n)} {j₁ j₂ : ℕ}
    (hM₁ : M₁ ⊆ M) (hc : c ⊆ M) (hc' : c' ⊆ M) (hj₂ : j₂ ≤ (M \ M₁).card)
    (h1 : Compatible M M₁ z c j₁ j₂) (h2 : Compatible M M₁ z c' j₁ j₂) :
    (symmDiff c c').card ≤ 2 * (j₁ + j₂) := by
  set M₂ := M \ M₁
  have hsp : (symmDiff c c').card = (symmDiff c c' ∩ M₁).card + (symmDiff c c' ∩ M₂).card :=
    symmDiff_card_split hM₁ hc' hc
  -- On `M₁`: triangle inequality through `z ∩ M₁` gives `≤ 2 * j₁`.
  have hpart1 : (symmDiff c c' ∩ M₁).card ≤ 2 * j₁ := by
    rw [← symmDiff_inter_eq]
    calc (symmDiff (c ∩ M₁) (c' ∩ M₁)).card
        ≤ (symmDiff (c ∩ M₁) (z ∩ M₁) ∪ symmDiff (z ∩ M₁) (c' ∩ M₁)).card :=
          card_le_card (symmDiff_triangle _ _ _)
      _ ≤ (symmDiff (c ∩ M₁) (z ∩ M₁)).card + (symmDiff (z ∩ M₁) (c' ∩ M₁)).card :=
          card_union_le _ _
      _ = (symmDiff (c ∩ M₁) (z ∩ M₁)).card + (symmDiff (c' ∩ M₁) (z ∩ M₁)).card := by
          rw [symmDiff_comm (z ∩ M₁)]
      _ = j₁ + j₁ := by rw [h1.1, h2.1]
      _ = 2 * j₁ := by ring
  -- On `M₂`: `symmDiff (c ∩ M₂) (c' ∩ M₂) = symmDiff (M₂ \ c) (M₂ \ c')`, triangle through `z ∩ M₂` gives `≤ 2 * j₂`.
  have hcomp_eq : symmDiff (c ∩ M₂) (c' ∩ M₂) = symmDiff (M₂ \ c) (M₂ \ c') := by
    ext i; simp only [mem_symmDiff, mem_inter, mem_sdiff]; tauto
  have hpart2 : (symmDiff c c' ∩ M₂).card ≤ 2 * j₂ := by
    rw [← symmDiff_inter_eq, hcomp_eq]
    have o1 := opposite_symmDiff_card hj₂ h1.2
    have o2 := opposite_symmDiff_card hj₂ h2.2
    calc (symmDiff (M₂ \ c) (M₂ \ c')).card
        ≤ (symmDiff (M₂ \ c) (z ∩ M₂) ∪ symmDiff (z ∩ M₂) (M₂ \ c')).card :=
          card_le_card (symmDiff_triangle _ _ _)
      _ ≤ (symmDiff (M₂ \ c) (z ∩ M₂)).card + (symmDiff (z ∩ M₂) (M₂ \ c')).card :=
          card_union_le _ _
      _ = (symmDiff (M₂ \ c) (z ∩ M₂)).card + (symmDiff (M₂ \ c') (z ∩ M₂)).card := by
          rw [symmDiff_comm (z ∩ M₂)]
      _ = j₂ + j₂ := by rw [o1, o2]
      _ = 2 * j₂ := by ring
  omega

/-- All signed difference patterns `(A, B)` of disjoint subsets of `M` with `|A ∪ B| ≤ s`. -/
def diffPats (M : Finset (Fin n)) (s : ℕ) : Finset (Finset (Fin n) × Finset (Fin n)) :=
  (M.powerset.filter fun D => D.card ≤ s).biUnion fun D =>
    D.powerset.image fun A => (A, D \ A)

/-- Signed integer value of difference pattern `(A, B)`: `w(A) - w(B)`. -/
def diffVal (w : Fin n → ℤ) (ab : Finset (Fin n) × Finset (Fin n)) : ℤ :=
  (∑ i ∈ ab.1, w i) - (∑ i ∈ ab.2, w i)

theorem diffVal_sdiff (w : Fin n → ℤ) (c c' : Finset (Fin n)) :
    (∑ i ∈ c, w i) - (∑ i ∈ c', w i) = diffVal w (c \ c', c' \ c) := by
  unfold diffVal
  have h1 : (∑ i ∈ c \ c', w i) + (∑ i ∈ c ∩ c', w i) = ∑ i ∈ c, w i := by
    rw [← sum_union (disjoint_sdiff_inter c c'), sdiff_union_inter]
  have h2 : (∑ i ∈ c' \ c, w i) + (∑ i ∈ c ∩ c', w i) = ∑ i ∈ c', w i := by
    rw [inter_comm, ← sum_union (disjoint_sdiff_inter c' c), sdiff_union_inter]
  linarith

theorem mem_diffPats_of_symmDiff {M c c' : Finset (Fin n)} {s : ℕ}
    (hc : c ⊆ M) (hc' : c' ⊆ M) (hcard : (symmDiff c c').card ≤ s) :
    (c \ c', c' \ c) ∈ diffPats M s := by
  unfold diffPats
  rw [mem_biUnion]
  refine ⟨symmDiff c c', ?_, ?_⟩
  · rw [mem_filter, mem_powerset]
    refine ⟨?_, hcard⟩
    intro i hi
    rcases mem_symmDiff.mp hi with ⟨h1, _⟩ | ⟨h2, _⟩
    · exact hc h1
    · exact hc' h2
  · rw [mem_image]
    refine ⟨c \ c', mem_powerset.mpr (by intro i hi; exact mem_symmDiff.mpr (Or.inl (mem_sdiff.mp hi))), ?_⟩
    congr 1
    ext i
    simp only [mem_sdiff, mem_symmDiff]
    tauto

/-- Exact cardinality bound `|diffPats M s| ≤ ∑_{d ≤ s} C(|M|, d) * 2^d`. -/
theorem card_diffPats_le (M : Finset (Fin n)) (s : ℕ) :
    (diffPats M s).card ≤ ∑ d ∈ range (s + 1), M.card.choose d * 2 ^ d := by
  unfold diffPats
  calc ((M.powerset.filter fun D => D.card ≤ s).biUnion fun D => D.powerset.image fun A => (A, D \ A)).card
      ≤ ∑ D ∈ M.powerset.filter (fun D => D.card ≤ s), (D.powerset.image fun A => (A, D \ A)).card :=
        card_biUnion_le
    _ ≤ ∑ D ∈ M.powerset.filter (fun D => D.card ≤ s), 2 ^ D.card := by
        refine sum_le_sum fun D _ => ?_
        calc (D.powerset.image fun A => (A, D \ A)).card ≤ D.powerset.card := card_image_le
          _ = 2 ^ D.card := card_powerset D
    _ = ∑ d ∈ range (s + 1), ∑ D ∈ M.powersetCard d, 2 ^ d := by
        have hpart : M.powerset.filter (fun D => D.card ≤ s) =
            (range (s + 1)).biUnion (fun d => M.powersetCard d) := by
          ext D
          simp only [mem_filter, mem_powerset, mem_biUnion, mem_range, mem_powersetCard]
          constructor
          · rintro ⟨hsub, hle⟩; exact ⟨D.card, by omega, hsub, rfl⟩
          · rintro ⟨d, hd, hsub, rfl⟩; exact ⟨hsub, by omega⟩
        rw [hpart, sum_biUnion]
        · refine sum_congr rfl fun d _ => sum_congr rfl fun D hD => by rw [(mem_powersetCard.mp hD).2]
        · intro d1 _ d2 _ hne
          change Disjoint _ _
          rw [disjoint_left]; intro D h1 h2
          exact hne ((mem_powersetCard.mp h1).2.symm.trans (mem_powersetCard.mp h2).2)
    _ = ∑ d ∈ range (s + 1), M.card.choose d * 2 ^ d := by
        refine sum_congr rfl fun d _ => ?_
        rw [sum_const, card_powersetCard, smul_eq_mul]

/-- A prime `P` is *good* for `(w, M, s)` if `P` divides no nonzero signed difference of support `≤ s`. -/
def GoodPrime (w : Fin n → ℤ) (M : Finset (Fin n)) (s P : ℕ) : Prop :=
  ∀ ab ∈ diffPats M s, diffVal w ab ≠ 0 → ¬ ((P : ℤ) ∣ diffVal w ab)

instance (w : Fin n → ℤ) (M : Finset (Fin n)) (s P : ℕ) : Decidable (GoodPrime w M s P) :=
  inferInstanceAs (Decidable (∀ ab ∈ diffPats M s, _))

/-- Under a good prime `P`, any two compatible masks `c, c'` with distinct sums `w(c) ≠ w(c')`
have distinct sums modulo `P` (and therefore distinct left keys modulo `P`). -/
theorem goodPrime_keys_ne_mod {w : Fin n → ℤ} {M M₁ z c c' : Finset (Fin n)} {j₁ j₂ s P : ℕ}
    (hM₁ : M₁ ⊆ M) (hc : c ⊆ M) (hc' : c' ⊆ M) (hj₂ : j₂ ≤ (M \ M₁).card)
    (hs : 2 * (j₁ + j₂) ≤ s) (hP : GoodPrime w M s P)
    (h1 : Compatible M M₁ z c j₁ j₂) (h2 : Compatible M M₁ z c' j₁ j₂)
    (hne : ∑ i ∈ c, w i ≠ ∑ i ∈ c', w i) (shift : ℤ) :
    (((∑ i ∈ c, w i) + shift : ℤ) : ZMod P) ≠ (((∑ i ∈ c', w i) + shift : ℤ) : ZMod P) := by
  intro heq
  have hsub : (((∑ i ∈ c, w i) - (∑ i ∈ c', w i) : ℤ) : ZMod P) = 0 := by
    have : (((∑ i ∈ c, w i) + shift : ℤ) : ZMod P) - (((∑ i ∈ c', w i) + shift : ℤ) : ZMod P) = 0 :=
      sub_eq_zero.mpr heq
    push_cast at this ⊢
    linear_combination this
  have hdvd : (P : ℤ) ∣ (∑ i ∈ c, w i) - (∑ i ∈ c', w i) :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ P).mp hsub
  rw [diffVal_sdiff] at hdvd
  have hmem := mem_diffPats_of_symmDiff hc hc'
    ((compatible_symmDiff_card_le hM₁ hc hc' hj₂ h1 h2).trans hs)
  have hnz : diffVal w (c \ c', c' \ c) ≠ 0 := by
    rw [← diffVal_sdiff]; exact sub_ne_zero.mpr hne
  exact hP _ hmem hnz hdvd

/-- Probability that a uniform prime in `primeSet L0 k0` is NOT good for `(w, M, s)`:
at most `|diffPats M s| * (B / (L0 * (2^L0 - 2)))`. -/
theorem badPrime_prob_le (L0 k0 B : ℕ) (hL0 : 2 ≤ L0) (hk0 : 2 * (L0 + k0) ≤ 2 ^ k0)
    (w : Fin n → ℤ) (M : Finset (Fin n)) (s : ℕ)
    (hB : ∀ ab ∈ diffPats M s, (diffVal w ab).natAbs < 2 ^ B) :
    avg (primeSet L0 k0) (fun P => if GoodPrime w M s P then (0 : ℝ) else 1) ≤
      ((∑ d ∈ range (s + 1), M.card.choose d * 2 ^ d : ℕ) : ℝ) * (B / (L0 * ((2 : ℝ) ^ L0 - 2))) := by
  set nz := (diffPats M s).filter (fun ab => diffVal w ab ≠ 0)
  have heq : ∀ P ∈ primeSet L0 k0,
      (if GoodPrime w M s P then (0 : ℝ) else 1) =
        (if ∃ ab ∈ nz, (P : ℤ) ∣ diffVal w ab then (1 : ℝ) else 0) := by
    intro P _
    by_cases hG : GoodPrime w M s P
    · rw [if_pos hG, if_neg]
      rintro ⟨ab, hab, hdvd⟩
      have hm := mem_filter.mp hab
      exact hG ab hm.1 hm.2 hdvd
    · rw [if_neg hG, if_pos]
      unfold GoodPrime at hG
      push Not at hG
      obtain ⟨ab, hab, hnz, hdvd⟩ := hG
      exact ⟨ab, mem_filter.mpr ⟨hab, hnz⟩, hdvd⟩
  have havg : avg (primeSet L0 k0) (fun P => if GoodPrime w M s P then (0 : ℝ) else 1) =
      avg (primeSet L0 k0) (fun P => if ∃ ab ∈ nz, (P : ℤ) ∣ diffVal w ab then (1 : ℝ) else 0) := by
    unfold avg; rw [sum_congr rfl heq]
  rw [havg]
  have hprob := prob_dvd_any_le L0 k0 B hL0 hk0 nz (diffVal w)
    (fun ab hab => (mem_filter.mp hab).2)
    (fun ab hab => hB ab (mem_filter.mp hab).1)
  refine hprob.trans ?_
  have hcard_le : nz.card ≤ ∑ d ∈ range (s + 1), M.card.choose d * 2 ^ d :=
    (card_filter_le _ _).trans (card_diffPats_le M s)
  have hpos : (0 : ℝ) ≤ B / (L0 * ((2 : ℝ) ^ L0 - 2)) := by
    have h4 : (4 : ℝ) ≤ 2 ^ L0 := by
      have : (2 : ℝ) ^ 2 ≤ 2 ^ L0 := pow_le_pow_right₀ (by norm_num) hL0
      linarith
    exact div_nonneg (Nat.cast_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (by linarith))
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_le) hpos

end GoodPrime

end SS.Fast.Liu5

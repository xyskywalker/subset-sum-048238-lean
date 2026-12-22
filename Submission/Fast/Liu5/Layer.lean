import Mathlib.Data.Finset.SymmDiff
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-!
# Oriented Hamming-layer decomposition (Liu §5.2)

For a block `M : Finset (Fin n)` of size `m`, a layer `k`, and an ordered partition `M = M₁ ⊔ M₂`
with `|M₁| = m₁`, `|M₂| = m₂` and flip counts `j₁, j₂` satisfying `k = j₁ + (m₂ - j₂)`:
- A mask `c ⊆ M` is *compatible* with `(z, M₁)` iff `|symmDiff (c ∩ M₁) (z ∩ M₁)| = j₁` and
  `|symmDiff (c ∩ M₂) (z ∩ M₂)| = m₂ - j₂`.
- Setting `x₁ = c ∩ M₁`, `x₂ = M₂ \ c`, `e₁ = z₁ - x₁`, `e₂ = z₂ - x₂`, we prove:
  1. Every compatible `c` has exact distance `|symmDiff c z| = k`, and the opposite orientation
     has exact flip supports `|symmDiff x₁ z₁| = j₁`, `|symmDiff x₂ z₂| = j₂`.
  2. **Key identity**: `w(x₁) + w(e₂) = w(c) + w(z₂) - w(M₂)`, so distinct values of `w(c)`
     produce distinct integer left keys `p = u + w(b₁) + w(x₁) + w(e₂)`.
  3. **Exact permutation-symmetry counting**: for any fixed `z, c ⊆ M` with `|symmDiff c z| = k`,
     the number of `m₁`-subsets `M₁ ⊆ M` making `c` compatible with `z` is
     `k.choose j₁ * (m - k).choose (m₁ - j₁)`, which satisfies
     `m.choose k * (k.choose j₁ * (m - k).choose (m₁ - j₁)) = m.choose m₁ * (m₁.choose j₁ * m₂.choose j₂)`.
  4. **Pigeonhole witness layer**: for any set `Can ⊆ M.powerset` of canonical masks and any `z ⊆ M`,
     there exists `k ≤ m` with `|(Can.filter (fun c => (symmDiff c z).card = k))| * (m + 1) ≥ Can.card`.
-/

open Finset

namespace SS.Fast.Liu5

section Layer
variable {n : ℕ}

/-- Compatibility of mask `c ⊆ M` with center `z ⊆ M` under split `M₁ ⊆ M` and flip counts `(j₁, j₂)`. -/
def Compatible (M M₁ z c : Finset (Fin n)) (j₁ j₂ : ℕ) : Prop :=
  (symmDiff (c ∩ M₁) (z ∩ M₁)).card = j₁ ∧
  (symmDiff (c ∩ (M \ M₁)) (z ∩ (M \ M₁))).card = (M \ M₁).card - j₂

instance (M M₁ z c : Finset (Fin n)) (j₁ j₂ : ℕ) : Decidable (Compatible M M₁ z c j₁ j₂) :=
  inferInstanceAs (Decidable (_ ∧ _))

theorem symmDiff_inter_eq (A B S : Finset (Fin n)) :
    symmDiff (A ∩ S) (B ∩ S) = symmDiff A B ∩ S := by
  ext i
  simp only [mem_symmDiff, mem_inter]
  tauto

/-- For `c, z ⊆ M` and `M₁ ⊆ M`, `symmDiff c z` partitions into its parts on `M₁` and `M \ M₁`. -/
theorem symmDiff_split {M M₁ z c : Finset (Fin n)} (_hM₁ : M₁ ⊆ M) (hz : z ⊆ M) (hc : c ⊆ M) :
    (symmDiff c z ∩ M₁) ∪ (symmDiff c z ∩ (M \ M₁)) = symmDiff c z := by
  ext i
  simp only [mem_union, mem_inter, mem_sdiff, mem_symmDiff]
  constructor
  · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
  · intro h
    have hiM : i ∈ M := by
      rcases h with ⟨hic, _⟩ | ⟨hiz, _⟩
      · exact hc hic
      · exact hz hiz
    by_cases hi1 : i ∈ M₁
    · exact Or.inl ⟨h, hi1⟩
    · exact Or.inr ⟨h, hiM, hi1⟩

theorem symmDiff_card_split {M M₁ z c : Finset (Fin n)} (hM₁ : M₁ ⊆ M) (hz : z ⊆ M) (hc : c ⊆ M) :
    (symmDiff c z).card = (symmDiff c z ∩ M₁).card + (symmDiff c z ∩ (M \ M₁)).card := by
  rw [← card_union_of_disjoint, symmDiff_split hM₁ hz hc]
  rw [disjoint_left]
  intro i h1 h2
  exact (mem_sdiff.mp (mem_inter.mp h2).2).2 (mem_inter.mp h1).2

/-- Compatibility implies exact Hamming distance `k = j₁ + (m₂ - j₂)` and vice versa when `|symmDiff c z| = k`. -/
theorem compatible_iff_inter_card {M M₁ z c : Finset (Fin n)}
    (hM₁ : M₁ ⊆ M) (hz : z ⊆ M) (hc : c ⊆ M)
    {j₁ j₂ k : ℕ} (hk : (symmDiff c z).card = k) (hrel : k = j₁ + ((M \ M₁).card - j₂)) :
    Compatible M M₁ z c j₁ j₂ ↔ (symmDiff c z ∩ M₁).card = j₁ := by
  unfold Compatible
  rw [symmDiff_inter_eq, symmDiff_inter_eq]
  have hsp := symmDiff_card_split hM₁ hz hc
  rw [hk] at hsp
  constructor
  · exact And.left
  · intro h1
    exact ⟨h1, by omega⟩

/-- Opposite orientation on `M₂ = M \ M₁`: setting `x₂ = M₂ \ c`, the flip support `symmDiff x₂ (z ∩ M₂)`
is the complement in `M₂` of `symmDiff (c ∩ M₂) (z ∩ M₂)`, so its size is `j₂`. -/
theorem opposite_symmDiff_card {M₂ z c : Finset (Fin n)} {j₂ : ℕ} (hj₂ : j₂ ≤ M₂.card)
    (h : (symmDiff (c ∩ M₂) (z ∩ M₂)).card = M₂.card - j₂) :
    (symmDiff (M₂ \ c) (z ∩ M₂)).card = j₂ := by
  have heq : symmDiff (M₂ \ c) (z ∩ M₂) = M₂ \ symmDiff (c ∩ M₂) (z ∩ M₂) := by
    ext i
    simp only [mem_symmDiff, mem_sdiff, mem_inter]
    tauto
  have hsub : symmDiff (c ∩ M₂) (z ∩ M₂) ⊆ M₂ := by
    rw [symmDiff_inter_eq]; exact inter_subset_right
  rw [heq, card_sdiff_of_subset hsub, h]
  omega

/-- Exact signed-sum key identity (Liu §5.2):
for `c, z ⊆ M` and `M₁ ⊆ M`, setting `M₂ = M \ M₁`, `x₁ = c ∩ M₁`, `x₂ = M₂ \ c`, `z₂ = z ∩ M₂`,
the left internal weight `w(x₁) + (w(z₂) - w(x₂))` equals `w(c) + w(z₂) - w(M₂)`. -/
theorem oriented_key_identity {M M₁ z c : Finset (Fin n)} (w : Fin n → ℤ)
    (_hM₁ : M₁ ⊆ M) (hc : c ⊆ M) :
    (∑ i ∈ c ∩ M₁, w i) + ((∑ i ∈ z ∩ (M \ M₁), w i) - (∑ i ∈ (M \ M₁) \ c, w i)) =
      (∑ i ∈ c, w i) + (∑ i ∈ z ∩ (M \ M₁), w i) - (∑ i ∈ M \ M₁, w i) := by
  set M₂ := M \ M₁
  have hc_split : (∑ i ∈ c ∩ M₁, w i) + (∑ i ∈ c ∩ M₂, w i) = ∑ i ∈ c, w i := by
    rw [← sum_union]
    · congr 1; ext i; simp only [M₂, mem_union, mem_inter, mem_sdiff]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro hic
        by_cases hi1 : i ∈ M₁
        · exact Or.inl ⟨hic, hi1⟩
        · exact Or.inr ⟨hic, hc hic, hi1⟩
    · rw [disjoint_left]; intro i h1 h2
      exact (mem_sdiff.mp (mem_inter.mp h2).2).2 (mem_inter.mp h1).2
  have hM₂_split : (∑ i ∈ c ∩ M₂, w i) + (∑ i ∈ M₂ \ c, w i) = ∑ i ∈ M₂, w i := by
    rw [← sum_union]
    · congr 1; ext i; simp only [mem_union, mem_inter, mem_sdiff]; tauto
    · rw [disjoint_left]; intro i h1 h2
      exact (mem_sdiff.mp h2).2 (mem_inter.mp h1).1
  linarith

/-- Number of `m₁`-subsets `M₁ ⊆ M` having `|M₁ ∩ Δ| = j₁` for a fixed `k`-subset `Δ ⊆ M`. -/
theorem card_powersetCard_inter_card {M Δ : Finset (Fin n)} (hΔ : Δ ⊆ M) (m₁ j₁ : ℕ) (hj : j₁ ≤ m₁) :
    ((M.powersetCard m₁).filter fun M₁ => (Δ ∩ M₁).card = j₁).card =
      Δ.card.choose j₁ * (M \ Δ).card.choose (m₁ - j₁) := by
  rw [← card_powersetCard, ← card_powersetCard, ← card_product]
  apply card_bij (fun M₁ _ => (Δ ∩ M₁, (M \ Δ) ∩ M₁))
  · intro M₁ hM₁
    simp only [mem_filter, mem_powersetCard] at hM₁
    obtain ⟨⟨hsub, hcard⟩, hinter⟩ := hM₁
    rw [mem_product, mem_powersetCard, mem_powersetCard]
    refine ⟨⟨inter_subset_left, hinter⟩, ⟨inter_subset_left, ?_⟩⟩
    have hdisj : Disjoint (Δ ∩ M₁) ((M \ Δ) ∩ M₁) := by
      rw [disjoint_left]; intro i h1 h2
      exact (mem_sdiff.mp (mem_inter.mp h2).1).2 (mem_inter.mp h1).1
    have hunion : (Δ ∩ M₁) ∪ ((M \ Δ) ∩ M₁) = M₁ := by
      ext i; simp only [mem_union, mem_inter, mem_sdiff]
      constructor
      · rintro (⟨_, h⟩ | ⟨_, h⟩) <;> exact h
      · intro hi; by_cases hd : i ∈ Δ
        · exact Or.inl ⟨hd, hi⟩
        · exact Or.inr ⟨⟨hsub hi, hd⟩, hi⟩
    have htot := card_union_of_disjoint hdisj
    rw [hunion, hcard, hinter] at htot
    dsimp only
    omega
  · intro A hA B hB heq
    simp only [Prod.mk.injEq] at heq
    have hAs := (mem_powersetCard.mp (mem_filter.mp hA).1).1
    have hBs := (mem_powersetCard.mp (mem_filter.mp hB).1).1
    ext i
    by_cases hd : i ∈ Δ
    · have := congrArg (i ∈ ·) heq.1; simpa [hd] using this
    · have := congrArg (i ∈ ·) heq.2
      simp only [mem_inter, mem_sdiff, hd, not_false_eq_true, and_true] at this
      constructor
      · intro hi; exact (this.mp ⟨hAs hi, hi⟩).2
      · intro hi; exact (this.mpr ⟨hBs hi, hi⟩).2
  · intro AB hAB
    rw [mem_product, mem_powersetCard, mem_powersetCard] at hAB
    obtain ⟨⟨hAΔ, hAc⟩, ⟨hBΔ, hBc⟩⟩ := hAB
    have hdisj : Disjoint AB.1 AB.2 := by
      rw [disjoint_left]; intro i h1 h2
      exact (mem_sdiff.mp (hBΔ h2)).2 (hAΔ h1)
    have hsub : AB.1 ∪ AB.2 ⊆ M := union_subset (hAΔ.trans hΔ) (hBΔ.trans sdiff_subset)
    have h1 : Δ ∩ (AB.1 ∪ AB.2) = AB.1 := by
      ext i; simp only [mem_inter, mem_union]
      constructor
      · rintro ⟨hiΔ, h1 | h2⟩
        · exact h1
        · exact absurd hiΔ (mem_sdiff.mp (hBΔ h2)).2
      · intro h1; exact ⟨hAΔ h1, Or.inl h1⟩
    have h2 : (M \ Δ) ∩ (AB.1 ∪ AB.2) = AB.2 := by
      ext i; simp only [mem_inter, mem_union]
      constructor
      · rintro ⟨hiM, h1 | h2⟩
        · exact absurd (hAΔ h1) (mem_sdiff.mp hiM).2
        · exact h2
      · intro h2; exact ⟨hBΔ h2, Or.inr h2⟩
    refine ⟨AB.1 ∪ AB.2, ?_, Prod.ext h1 h2⟩
    simp only [mem_filter, mem_powersetCard]
    refine ⟨⟨hsub, ?_⟩, by rw [h1, hAc]⟩
    rw [card_union_of_disjoint hdisj, hAc, hBc]; omega

end Layer

/-- Double-counting symmetry identity (exact `ℕ` form):
`C(m, k) * (C(k, j₁) * C(m - k, m₁ - j₁)) = C(m, m₁) * (C(m₁, j₁) * C(m - m₁, k - j₁))`. -/
theorem hypergeom_choose_identity (m m₁ k j₁ : ℕ) (hm₁ : m₁ ≤ m) (hk : k ≤ m)
    (hj₁ : j₁ ≤ m₁) (hjk : j₁ ≤ k) (hrem : m₁ - j₁ ≤ m - k) :
    m.choose k * (k.choose j₁ * (m - k).choose (m₁ - j₁)) =
      m.choose m₁ * (m₁.choose j₁ * (m - m₁).choose (k - j₁)) := by
  -- Prove via factorial identity!
  have h1 : m.choose k * k.factorial * (m - k).factorial = m.factorial := by
    have := Nat.choose_mul_factorial_mul_factorial hk; linarith
  have h2 : k.choose j₁ * j₁.factorial * (k - j₁).factorial = k.factorial := by
    have := Nat.choose_mul_factorial_mul_factorial hjk; linarith
  have h3 : (m - k).choose (m₁ - j₁) * (m₁ - j₁).factorial * ((m - k) - (m₁ - j₁)).factorial =
      (m - k).factorial := by
    have := Nat.choose_mul_factorial_mul_factorial hrem; linarith
  have h4 : m.choose m₁ * m₁.factorial * (m - m₁).factorial = m.factorial := by
    have := Nat.choose_mul_factorial_mul_factorial hm₁; linarith
  have h5 : m₁.choose j₁ * j₁.factorial * (m₁ - j₁).factorial = m₁.factorial := by
    have := Nat.choose_mul_factorial_mul_factorial hj₁; linarith
  have hkj2 : k - j₁ ≤ m - m₁ := by omega
  have h6 : (m - m₁).choose (k - j₁) * (k - j₁).factorial * ((m - m₁) - (k - j₁)).factorial =
      (m - m₁).factorial := by
    have := Nat.choose_mul_factorial_mul_factorial hkj2; linarith
  have heq_rem : (m - k) - (m₁ - j₁) = (m - m₁) - (k - j₁) := by omega
  rw [heq_rem] at h3
  set F := j₁.factorial * (k - j₁).factorial * (m₁ - j₁).factorial * ((m - m₁) - (k - j₁)).factorial
  have hFpos : 0 < F := by
    have := Nat.factorial_pos j₁
    have := Nat.factorial_pos (k - j₁)
    have := Nat.factorial_pos (m₁ - j₁)
    have := Nat.factorial_pos ((m - m₁) - (k - j₁))
    positivity
  have hL : m.choose k * (k.choose j₁ * (m - k).choose (m₁ - j₁)) * F = m.factorial := by
    calc m.choose k * (k.choose j₁ * (m - k).choose (m₁ - j₁)) * F
        = m.choose k * (k.choose j₁ * j₁.factorial * (k - j₁).factorial) *
            ((m - k).choose (m₁ - j₁) * (m₁ - j₁).factorial * ((m - m₁) - (k - j₁)).factorial) := by
          simp only [F]; ring
      _ = m.choose k * k.factorial * (m - k).factorial := by rw [h2, h3]
      _ = m.factorial := h1
  have hR : m.choose m₁ * (m₁.choose j₁ * (m - m₁).choose (k - j₁)) * F = m.factorial := by
    calc m.choose m₁ * (m₁.choose j₁ * (m - m₁).choose (k - j₁)) * F
        = m.choose m₁ * (m₁.choose j₁ * j₁.factorial * (m₁ - j₁).factorial) *
            ((m - m₁).choose (k - j₁) * (k - j₁).factorial * ((m - m₁) - (k - j₁)).factorial) := by
          simp only [F]; ring
      _ = m.choose m₁ * m₁.factorial * (m - m₁).factorial := by rw [h5, h6]
      _ = m.factorial := h4
  exact Nat.eq_of_mul_eq_mul_right hFpos (hL.trans hR.symm)

/-- Pigeonhole witness layer: for any `Can ⊆ M.powerset` and any `z ⊆ M`, some distance `k ≤ M.card`
contains at least `Can.card / (M.card + 1)` masks of `Can`. -/
theorem exists_witness_layer {n : ℕ} {M z : Finset (Fin n)} (Can : Finset (Finset (Fin n)))
    (hCan : ∀ c ∈ Can, c ⊆ M) (hz : z ⊆ M) :
    ∃ k ≤ M.card, Can.card ≤ (M.card + 1) * (Can.filter fun c => (symmDiff c z).card = k).card := by
  have hsum : ∑ k ∈ range (M.card + 1), (Can.filter fun c => (symmDiff c z).card = k).card = Can.card := by
    rw [← card_biUnion]
    · congr 1; ext c; simp only [mem_biUnion, mem_range, mem_filter]
      constructor
      · rintro ⟨_, _, hc, _⟩; exact hc
      · intro hc
        refine ⟨(symmDiff c z).card, ?_, hc, rfl⟩
        have hsub : symmDiff c z ⊆ M := by
          intro i hi
          rcases mem_symmDiff.mp hi with ⟨h1, _⟩ | ⟨h2, _⟩
          · exact hCan c hc h1
          · exact hz h2
        have := card_le_card hsub; omega
    · intro k1 _ k2 _ hne
      change Disjoint _ _
      rw [disjoint_left]; intro c h1 h2
      exact hne ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2)
  by_contra hno
  push Not at hno
  have hlt : ∑ k ∈ range (M.card + 1),
      ((M.card + 1) * (Can.filter fun c => (symmDiff c z).card = k).card) <
      ∑ _k ∈ range (M.card + 1), Can.card := by
    refine sum_lt_sum_of_nonempty ⟨0, mem_range.mpr (Nat.succ_pos _)⟩ fun k hk =>
      hno k (by have := mem_range.mp hk; omega)
  rw [← mul_sum, hsum, sum_const, card_range, smul_eq_mul] at hlt
  omega

end SS.Fast.Liu5

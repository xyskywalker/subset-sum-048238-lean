import Submission.Fast.Liu5.AffineFilter
import Submission.Fast.Liu5.Layer
import Submission.Fast.Liu5.GoodPrime
import Submission.Fast.Liu5.Dict

/-!
# Single-trial and multi-trial simultaneous coverage of all alias classes (Liu §5.3)

Given a good prime `P` (`GoodPrime w bp.M s P`), a set `Can ⊆ bp.M.powerset` of canonical masks
with pairwise distinct sums (`Can.card = N_M`), and any alias class `cl = (u, v, z, b)`:
1. By `exists_witness_layer`, some layer `k ≤ m` satisfies `N_M ≤ (m + 1) * |Can_k|`.
2. For each fixed `m₁`-subset `M₁ ⊆ bp.M`, the compatible masks `Compat(M₁) ⊆ Can_k` have cardinality
   at most `K = C(m₁, j₁) * C(m₂, j₂)` and pairwise distinct left keys modulo `P`.
3. By `affine_cover_prob`, averaging over `(a, s) ∈ affDom P` hits at least one compatible mask
   with probability `≥ |Compat(M₁)| / (2 * K)`.
4. Averaging over uniform `M₁ ∈ bp.M.powersetCard m₁` using `card_powersetCard_inter_card` and
   `hypergeom_choose_identity` cancels `K` identically and yields single-trial hit probability
   `≥ |Can_k| / (2 * C(m, k)) ≥ N_M / (2 * (m + 1) * C(m, k))`.
-/

open Finset

namespace SS.Fast.Liu5

section Coverage
variable {n : ℕ}

/-- Every mask `c ⊆ M` compatible with `(M₁, z, j₁, j₂)` is uniquely determined by its two
flip-support sets `(symmDiff (c ∩ M₁) (z ∩ M₁), symmDiff (c ∩ M₂) (z ∩ M₂))`, so at most
`K = C(m₁, j₁) * C(m₂, j₂)` masks are compatible with `(M₁, z)`. -/
theorem card_compatible_le {M M₁ z : Finset (Fin n)} {j₁ j₂ : ℕ}
    (_hM₁ : M₁ ⊆ M) (_hz : z ⊆ M) (hj₂ : j₂ ≤ (M \ M₁).card)
    (T : Finset (Finset (Fin n))) (hT : ∀ c ∈ T, c ⊆ M) :
    (T.filter fun c => Compatible M M₁ z c j₁ j₂).card ≤
      M₁.card.choose j₁ * (M \ M₁).card.choose j₂ := by
  set M₂ := M \ M₁
  have hcard : (M₁.powersetCard j₁ ×ˢ M₂.powersetCard (M₂.card - j₂)).card =
      M₁.card.choose j₁ * M₂.card.choose j₂ := by
    rw [card_product, card_powersetCard, card_powersetCard, Nat.choose_symm hj₂]
  rw [← hcard]
  apply card_le_card_of_injOn (fun c => (symmDiff (c ∩ M₁) (z ∩ M₁), symmDiff (c ∩ M₂) (z ∩ M₂)))
  · intro c hc
    have hcf := mem_filter.mp hc
    rw [mem_coe, mem_product, mem_powersetCard, mem_powersetCard]
    refine ⟨⟨?_, hcf.2.1⟩, ⟨?_, hcf.2.2⟩⟩
    · dsimp only; rw [symmDiff_inter_eq]; exact inter_subset_right
    · dsimp only; rw [symmDiff_inter_eq]; exact inter_subset_right
  · intro c1 hc1 c2 hc2 heq
    have h1sub := hT c1 (mem_filter.mp hc1).1
    have h2sub := hT c2 (mem_filter.mp hc2).1
    simp only [Prod.mk.injEq] at heq
    -- `symmDiff A z = symmDiff B z → A = B` on both `M₁` and `M₂`!
    have hpart1 : c1 ∩ M₁ = c2 ∩ M₁ := by
      have := congrArg (fun S => symmDiff S (z ∩ M₁)) heq.1
      simpa only [symmDiff_symmDiff_cancel_right] using this
    have hpart2 : c1 ∩ M₂ = c2 ∩ M₂ := by
      have := congrArg (fun S => symmDiff S (z ∩ M₂)) heq.2
      simpa only [symmDiff_symmDiff_cancel_right] using this
    ext i
    by_cases hi1 : i ∈ M₁
    · have := congrArg (i ∈ ·) hpart1; simpa [hi1] using this
    · by_cases hiM : i ∈ M
      · have hi2 : i ∈ M₂ := mem_sdiff.mpr ⟨hiM, hi1⟩
        have := congrArg (i ∈ ·) hpart2; simpa [hi2] using this
      · constructor
        · intro h; exact absurd (h1sub h) hiM
        · intro h; exact absurd (h2sub h) hiM

/-- Exact per-trial hit probability lower bound at layer `k` (Liu §5.3):
for a good prime `P`, canonical mask set `Can ⊆ M.powerset` with pairwise distinct sums,
witness layer `k` (`k = j₁ + (m₂ - j₂)`), and `K = C(m₁, j₁) * C(m₂, j₂) ≤ P`,
averaging over `(M₁, a, s) ∈ M.powersetCard m₁ ×ˢ affDom P` hits at least one compatible
canonical mask with probability at least `|Can_k| / (2 * C(m, k))`. -/
theorem single_trial_hit_prob_ge
    {M z : Finset (Fin n)} (hz : z ⊆ M)
    (w : Fin n → ℤ) (P : ℕ) [Fact P.Prime] (shift : Finset (Fin n) → ℤ)
    (m₁ j₁ j₂ k s : ℕ)
    (hm₁ : m₁ ≤ M.card) (hk : k ≤ M.card)
    (hj₁ : j₁ ≤ m₁) (hjk : j₁ ≤ k) (hj₂ : j₂ ≤ M.card - m₁)
    (hrel : k = j₁ + (M.card - m₁ - j₂))
    (hs : 2 * (j₁ + j₂) ≤ s)
    (hGood : GoodPrime w M s P)
    (hKpos : 1 ≤ m₁.choose j₁ * (M.card - m₁).choose j₂)
    (hKP : m₁.choose j₁ * (M.card - m₁).choose j₂ ≤ P)
    (Can : Finset (Finset (Fin n))) (hCan : ∀ c ∈ Can, c ⊆ M)
    (hCan_inj : ∀ c1 ∈ Can, ∀ c2 ∈ Can, c1 ≠ c2 → ∑ i ∈ c1, w i ≠ ∑ i ∈ c2, w i) :
    let K := m₁.choose j₁ * (M.card - m₁).choose j₂
    let L := intervalLen P K
    let CanK := Can.filter (fun c => (symmDiff c z).card = k)
    (CanK.card : ℝ) / (2 * (M.card.choose k : ℝ)) ≤
      (∑ M₁ ∈ M.powersetCard m₁,
        (((affDom P).filter fun p =>
            ∃ c ∈ CanK, Compatible M M₁ z c j₁ j₂ ∧
              affHit p.1 p.2 L (((∑ i ∈ c, w i) + shift M₁ : ℤ) : ZMod P)).card : ℝ) /
          ((affDom P).card : ℝ)) /
        ((M.powersetCard m₁).card : ℝ) := by
  intro K L CanK
  have hM1_pos : (0 : ℝ) < (M.powersetCard m₁).card := by
    rw [card_powersetCard]
    exact_mod_cast Nat.choose_pos hm₁
  have hCk_pos : (0 : ℝ) < M.card.choose k := by
    exact_mod_cast Nat.choose_pos hk
  have hK0 : (0 : ℝ) < K := by exact_mod_cast (show 0 < K by omega)
  -- Step 1: for each `M₁ ∈ M.powersetCard m₁`, apply `affine_cover_prob` to the image key set `S(M₁)`.
  have hper_M1 : ∀ M₁ ∈ M.powersetCard m₁,
      ((CanK.filter fun c => Compatible M M₁ z c j₁ j₂).card : ℝ) / (2 * (K : ℝ)) ≤
        (((affDom P).filter fun p =>
            ∃ c ∈ CanK, Compatible M M₁ z c j₁ j₂ ∧
              affHit p.1 p.2 L (((∑ i ∈ c, w i) + shift M₁ : ℤ) : ZMod P)).card : ℝ) /
          ((affDom P).card : ℝ) := by
    intro M₁ hM₁
    obtain ⟨hM₁sub, hM₁card⟩ := mem_powersetCard.mp hM₁
    have hM₂card : (M \ M₁).card = M.card - m₁ := by
      rw [card_sdiff_of_subset hM₁sub, hM₁card]
    set compM₁ := CanK.filter (fun c => Compatible M M₁ z c j₁ j₂)
    let keyFn : Finset (Fin n) → ZMod P := fun c => (((∑ i ∈ c, w i) + shift M₁ : ℤ) : ZMod P)
    set S := compM₁.image keyFn
    -- Injectivity of `keyFn` on `compM₁` via `hGood` + `hCan_inj`.
    have hinj : Set.InjOn keyFn compM₁ := by
      intro c1 hc1 c2 hc2 hkey
      by_contra hne
      have hc1f := mem_filter.mp hc1
      have hc2f := mem_filter.mp hc2
      have hc1C := (mem_filter.mp hc1f.1).1
      have hc2C := (mem_filter.mp hc2f.1).1
      exact goodPrime_keys_ne_mod hM₁sub (hCan c1 hc1C) (hCan c2 hc2C) (by omega) hs hGood
        hc1f.2 hc2f.2 (hCan_inj c1 hc1C c2 hc2C hne) (shift M₁) hkey
    have hScard : S.card = compM₁.card := card_image_of_injOn hinj
    have hSK : S.card ≤ K := by
      rw [hScard]
      have hj2' : j₂ ≤ (M \ M₁).card := by omega
      have hle := card_compatible_le (j₁ := j₁) hM₁sub hz hj2' CanK (fun c hc => hCan c (mem_filter.mp hc).1)
      rwa [hM₁card, hM₂card] at hle
    have hcov := affine_cover_prob (P := P) hKpos hKP S hSK
    rw [hScard] at hcov
    -- The hit events `∃ x ∈ S, affHit p.1 p.2 L x` and `∃ c ∈ compM₁, affHit p.1 p.2 L (keyFn c)` coincide!
    have hfilt : (affDom P).filter (fun p => ∃ x ∈ S, affHit p.1 p.2 L x) =
        (affDom P).filter (fun p =>
          ∃ c ∈ CanK, Compatible M M₁ z c j₁ j₂ ∧ affHit p.1 p.2 L (keyFn c)) := by
      ext p
      simp only [mem_filter, S, compM₁, mem_image]
      constructor
      · rintro ⟨hp, x, ⟨c, ⟨hcK, hcComp⟩, rfl⟩, hhit⟩
        exact ⟨hp, c, hcK, hcComp, hhit⟩
      · rintro ⟨hp, c, hcK, hcComp, hhit⟩
        exact ⟨hp, keyFn c, ⟨c, ⟨hcK, hcComp⟩, rfl⟩, hhit⟩
    rw [hfilt] at hcov
    exact hcov
  -- Step 2: sum over `M₁ ∈ M.powersetCard m₁` and swap summation order.
  have hsum_ge : (∑ M₁ ∈ M.powersetCard m₁,
      ((CanK.filter fun c => Compatible M M₁ z c j₁ j₂).card : ℝ) / (2 * (K : ℝ))) ≤
      ∑ M₁ ∈ M.powersetCard m₁,
        (((affDom P).filter fun p =>
            ∃ c ∈ CanK, Compatible M M₁ z c j₁ j₂ ∧
              affHit p.1 p.2 L (((∑ i ∈ c, w i) + shift M₁ : ℤ) : ZMod P)).card : ℝ) /
          ((affDom P).card : ℝ) :=
    sum_le_sum hper_M1
  -- Step 3: exact double-counting evaluation of `∑_{M₁} |compM₁|`.
  have hdouble : ∑ M₁ ∈ M.powersetCard m₁, (CanK.filter fun c => Compatible M M₁ z c j₁ j₂).card =
      CanK.card * (k.choose j₁ * (M.card - k).choose (m₁ - j₁)) := by
    have h1 : ∀ M₁ ∈ M.powersetCard m₁,
        (CanK.filter fun c => Compatible M M₁ z c j₁ j₂).card =
          ∑ c ∈ CanK, (if Compatible M M₁ z c j₁ j₂ then 1 else 0) := by
      intro M₁ _; rw [card_filter]
    rw [sum_congr rfl h1, sum_comm]
    have h2 : ∀ c ∈ CanK,
        ∑ M₁ ∈ M.powersetCard m₁, (if Compatible M M₁ z c j₁ j₂ then (1 : ℕ) else 0) =
          k.choose j₁ * (M.card - k).choose (m₁ - j₁) := by
      intro c hc
      have hcf := mem_filter.mp hc
      have hcsub : c ⊆ M := hCan c hcf.1
      have hΔsub : symmDiff c z ⊆ M := by
        intro i hi
        rcases mem_symmDiff.mp hi with ⟨h1, _⟩ | ⟨h2, _⟩
        · exact hcsub h1
        · exact hz h2
      have hiff : ∀ M₁ ∈ M.powersetCard m₁,
          (if Compatible M M₁ z c j₁ j₂ then (1 : ℕ) else 0) =
            (if (symmDiff c z ∩ M₁).card = j₁ then 1 else 0) := by
        intro M₁ hM₁
        obtain ⟨hM₁sub, hM₁card⟩ := mem_powersetCard.mp hM₁
        have hM₂card : (M \ M₁).card = M.card - m₁ := by rw [card_sdiff_of_subset hM₁sub, hM₁card]
        have hiff' := compatible_iff_inter_card hM₁sub hz hcsub hcf.2 (by omega : k = j₁ + ((M \ M₁).card - j₂))
        simp only [hiff']
      rw [sum_congr rfl hiff, ← card_filter, card_powersetCard_inter_card hΔsub m₁ j₁ hj₁,
          hcf.2, card_sdiff_of_subset hΔsub, hcf.2]
    rw [sum_congr rfl h2, sum_const, smul_eq_mul]
  -- Step 4: combine with `hypergeom_choose_identity` to cancel `K` and `C(m, m₁)`.
  have hrem : m₁ - j₁ ≤ M.card - k := by omega
  have hid := hypergeom_choose_identity M.card m₁ k j₁ hm₁ hk hj₁ hjk hrem
  have hkj : k - j₁ = M.card - m₁ - j₂ := by omega
  rw [hkj, Nat.choose_symm hj₂] at hid
  -- `hid : C(m, k) * (C(k, j₁) * C(m - k, m₁ - j₁)) = C(m, m₁) * K`
  have hdoubleR : (∑ M₁ ∈ M.powersetCard m₁,
      ((CanK.filter fun c => Compatible M M₁ z c j₁ j₂).card : ℝ)) / (2 * (K : ℝ)) /
      ((M.powersetCard m₁).card : ℝ) =
      (CanK.card : ℝ) / (2 * (M.card.choose k : ℝ)) := by
    have hnat : (∑ M₁ ∈ M.powersetCard m₁,
        ((CanK.filter fun c => Compatible M M₁ z c j₁ j₂).card : ℝ)) =
        (CanK.card : ℝ) * ((k.choose j₁ * (M.card - k).choose (m₁ - j₁) : ℕ) : ℝ) := by
      exact_mod_cast hdouble
    have hidR : (M.card.choose k : ℝ) * ((k.choose j₁ * (M.card - k).choose (m₁ - j₁) : ℕ) : ℝ) =
        (M.card.choose m₁ : ℝ) * (K : ℝ) := by
      exact_mod_cast hid
    rw [hnat, card_powersetCard]
    have hM1c : (M.card.choose m₁ : ℝ) ≠ 0 := (by exact_mod_cast Nat.choose_pos hm₁ : (0 : ℝ) < _).ne'
    have hCkc : (M.card.choose k : ℝ) ≠ 0 := hCk_pos.ne'
    have hKc : (K : ℝ) ≠ 0 := hK0.ne'
    field_simp
    linear_combination (CanK.card : ℝ) * hidR
  calc (CanK.card : ℝ) / (2 * (M.card.choose k : ℝ))
      = (∑ M₁ ∈ M.powersetCard m₁,
          ((CanK.filter fun c => Compatible M M₁ z c j₁ j₂).card : ℝ)) / (2 * (K : ℝ)) /
          ((M.powersetCard m₁).card : ℝ) := hdoubleR.symm
    _ = (∑ M₁ ∈ M.powersetCard m₁,
          ((CanK.filter fun c => Compatible M M₁ z c j₁ j₂).card : ℝ) / (2 * (K : ℝ))) /
          ((M.powersetCard m₁).card : ℝ) := by rw [sum_div]
    _ ≤ _ := div_le_div_of_nonneg_right hsum_ge hM1_pos.le

/-- Corollary with pigeonhole witness layer: `N_M / (2 * (m + 1) * C(m, k)) ≤ single-trial hit prob`. -/
theorem witness_layer_hit_prob_ge
    {M z : Finset (Fin n)} (hz : z ⊆ M)
    (w : Fin n → ℤ) (P : ℕ) [Fact P.Prime] (shift : Finset (Fin n) → ℤ)
    (m₁ j₁ j₂ k s : ℕ)
    (hm₁ : m₁ ≤ M.card) (hk : k ≤ M.card)
    (hj₁ : j₁ ≤ m₁) (hjk : j₁ ≤ k) (hj₂ : j₂ ≤ M.card - m₁)
    (hrel : k = j₁ + (M.card - m₁ - j₂))
    (hs : 2 * (j₁ + j₂) ≤ s)
    (hGood : GoodPrime w M s P)
    (hKpos : 1 ≤ m₁.choose j₁ * (M.card - m₁).choose j₂)
    (hKP : m₁.choose j₁ * (M.card - m₁).choose j₂ ≤ P)
    (Can : Finset (Finset (Fin n))) (hCan : ∀ c ∈ Can, c ⊆ M)
    (hCan_inj : ∀ c1 ∈ Can, ∀ c2 ∈ Can, c1 ≠ c2 → ∑ i ∈ c1, w i ≠ ∑ i ∈ c2, w i)
    (hwit : Can.card ≤ (M.card + 1) * (Can.filter fun c => (symmDiff c z).card = k).card) :
    let K := m₁.choose j₁ * (M.card - m₁).choose j₂
    let L := intervalLen P K
    let CanK := Can.filter (fun c => (symmDiff c z).card = k)
    (Can.card : ℝ) / (2 * ((M.card + 1 : ℕ) : ℝ) * (M.card.choose k : ℝ)) ≤
      (∑ M₁ ∈ M.powersetCard m₁,
        (((affDom P).filter fun p =>
            ∃ c ∈ CanK, Compatible M M₁ z c j₁ j₂ ∧
              affHit p.1 p.2 L (((∑ i ∈ c, w i) + shift M₁ : ℤ) : ZMod P)).card : ℝ) /
          ((affDom P).card : ℝ)) /
        ((M.powersetCard m₁).card : ℝ) := by
  intro K L CanK
  have h1 := single_trial_hit_prob_ge hz w P shift m₁ j₁ j₂ k s hm₁ hk hj₁ hjk hj₂ hrel hs
    hGood hKpos hKP Can hCan hCan_inj
  have hCk_pos : (0 : ℝ) < M.card.choose k := by exact_mod_cast Nat.choose_pos hk
  have hm1_pos : (0 : ℝ) < (M.card + 1 : ℕ) := by positivity
  have hwitR : (Can.card : ℝ) ≤ ((M.card + 1 : ℕ) : ℝ) * (CanK.card : ℝ) := by
    exact_mod_cast hwit
  have hle : (Can.card : ℝ) / (2 * ((M.card + 1 : ℕ) : ℝ) * (M.card.choose k : ℝ)) ≤
      (CanK.card : ℝ) / (2 * (M.card.choose k : ℝ)) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  exact hle.trans h1

end Coverage

end SS.Fast.Liu5

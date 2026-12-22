import Submission.Fast.Alias.Sums

/-!
# Per-block distinctions survive a random prime (Fubini)

`distOn_prob`: for a fixed `m`-set `M` and a uniform prime from `(2^L, 2^(L+k)]`, the probability that
some nonzero `{-1,0,1}`-combination supported inside `M` becomes divisible by `p` is at most
`4^|M| · B / (L (2^L - 2))` (eliminating the `C(n, m)²` union-bound factor).
-/

open Finset

namespace SS.Fast

variable {α : Type*} [Fintype α] [DecidableEq α]

def small (m : ℕ) : Finset (Finset α) := (univ : Finset α).powerset.filter fun U => U.card ≤ m

theorem card_small_le (m : ℕ) :
    ((small m : Finset (Finset α)).card : ℝ) ≤ ∑ j ∈ range (m + 1), ((Fintype.card α).choose j : ℝ) := by
  have hsub : (small m : Finset (Finset α)) ⊆ (range (m + 1)).biUnion fun j => (univ : Finset α).powersetCard j := by
    intro U hU
    simp only [small, mem_filter, mem_powerset] at hU
    simp only [mem_biUnion, mem_range, mem_powersetCard]
    exact ⟨U.card, by omega, subset_univ _, rfl⟩
  have := (card_le_card hsub).trans card_biUnion_le
  simp only [card_powersetCard, card_univ] at this
  exact_mod_cast this

theorem avg_le_avg {β : Type*} (s : Finset β) (f g : β → ℝ) (h : ∀ x ∈ s, f x ≤ g x) : avg s f ≤ avg s g := by
  unfold avg
  exact div_le_div_of_nonneg_right (sum_le_sum h) (Nat.cast_nonneg _)

/-- Fubini per-block distinction probability: `Pr_P[¬DistOn c P M] ≤ 4^|M| · B / (L (2^L - 2))`. -/
theorem distOn_prob (L k B : ℕ) (hL : 2 ≤ L) (hk : 2 * (L + k) ≤ 2 ^ k) (c : α → ℤ)
    (hB : ∀ U V : Finset α, (∑ i ∈ U, c i - ∑ i ∈ V, c i).natAbs < 2 ^ B) (M : Finset α) :
    avg (primeSet L k) (fun p => by classical exact if DistOn c (p : ℤ) M then (0 : ℝ) else 1) ≤
      ((4 : ℝ) ^ M.card) * (B / (L * ((2 : ℝ) ^ L - 2))) := by
  classical
  set s := (M.powerset ×ˢ M.powerset).filter fun UV => ∑ i ∈ UV.1, c i - ∑ i ∈ UV.2, c i ≠ 0
  have hs : (s.card : ℝ) ≤ (4 : ℝ) ^ M.card := by
    have h1 : s.card ≤ (M.powerset ×ˢ M.powerset).card := card_filter_le _ _
    rw [card_product, card_powerset] at h1
    have h2 : 2 ^ M.card * 2 ^ M.card = 4 ^ M.card := by
      rw [← mul_pow]; norm_num
    rw [h2] at h1
    exact_mod_cast h1
  have main := prob_dvd_any_le L k B hL hk s (fun UV => ∑ i ∈ UV.1, c i - ∑ i ∈ UV.2, c i)
    (fun UV h => (mem_filter.mp h).2) (fun UV _ => hB UV.1 UV.2)
  have hpos : (0 : ℝ) ≤ B / (L * ((2 : ℝ) ^ L - 2)) := by
    have : (4 : ℝ) ≤ 2 ^ L := by
      have : (2 : ℝ) ^ 2 ≤ 2 ^ L := pow_le_pow_right₀ (by norm_num) hL
      linarith
    apply div_nonneg (Nat.cast_nonneg _)
    apply mul_nonneg (Nat.cast_nonneg _); linarith
  refine le_trans ?_ (main.trans (mul_le_mul_of_nonneg_right hs hpos))
  apply avg_le_avg
  intro p _
  split_ifs with h1 h2 h2
  · norm_num
  · norm_num
  · exact le_refl _
  · exfalso; apply h1
    intro U V _ hsub hne hdvd
    apply h2
    refine ⟨(U, V), mem_filter.mpr ⟨mem_product.mpr ⟨?_, ?_⟩, hne⟩, hdvd⟩
    · exact mem_powerset.mpr (subset_union_left.trans hsub)
    · exact mem_powerset.mpr (subset_union_right.trans hsub)

theorem dist_prob (L k B m : ℕ) (hL : 2 ≤ L) (hk : 2 * (L + k) ≤ 2 ^ k) (c : α → ℤ)
    (hB : ∀ U V : Finset α, (∑ i ∈ U, c i - ∑ i ∈ V, c i).natAbs < 2 ^ B) :
    avg (primeSet L k) (fun p => by classical exact if Dist c (p : ℤ) m then (0 : ℝ) else 1) ≤
      (∑ j ∈ range (m + 1), ((Fintype.card α).choose j : ℝ)) ^ 2 * (B / (L * ((2 : ℝ) ^ L - 2))) := by
  classical
  set s := ((small m : Finset (Finset α)) ×ˢ (small m : Finset (Finset α))).filter
    fun UV => ∑ i ∈ UV.1, c i - ∑ i ∈ UV.2, c i ≠ 0
  have hs : (s.card : ℝ) ≤ (∑ j ∈ range (m + 1), ((Fintype.card α).choose j : ℝ)) ^ 2 := by
    have h1 : s.card ≤ ((small m : Finset (Finset α)) ×ˢ (small m : Finset (Finset α))).card := card_filter_le _ _
    rw [card_product] at h1
    have h2 := card_small_le (α := α) m
    have : (s.card : ℝ) ≤ ((small m : Finset (Finset α)).card : ℝ) * (small m : Finset (Finset α)).card := by
      exact_mod_cast h1
    nlinarith [Nat.cast_nonneg (α := ℝ) (small m : Finset (Finset α)).card]
  have main := prob_dvd_any_le L k B hL hk s (fun UV => ∑ i ∈ UV.1, c i - ∑ i ∈ UV.2, c i)
    (fun UV h => (mem_filter.mp h).2) (fun UV _ => hB UV.1 UV.2)
  have hpos : (0 : ℝ) ≤ B / (L * ((2 : ℝ) ^ L - 2)) := by
    have : (4 : ℝ) ≤ 2 ^ L := by
      have : (2 : ℝ) ^ 2 ≤ 2 ^ L := pow_le_pow_right₀ (by norm_num) hL
      linarith
    apply div_nonneg (Nat.cast_nonneg _)
    apply mul_nonneg (Nat.cast_nonneg _); linarith
  refine le_trans ?_ (main.trans (mul_le_mul_of_nonneg_right hs hpos))
  apply avg_le_avg
  intro p _
  split_ifs with h1 h2 h2
  · norm_num
  · norm_num
  · exact le_refl _
  · exfalso; apply h1
    intro U V hUV hcard hne hdvd
    apply h2
    refine ⟨(U, V), mem_filter.mpr ⟨mem_product.mpr ⟨?_, ?_⟩, hne⟩, hdvd⟩
    · simp only [small, mem_filter, mem_powerset, subset_univ, true_and]
      exact (card_le_card subset_union_left).trans hcard
    · simp only [small, mem_filter, mem_powerset, subset_univ, true_and]
      exact (card_le_card subset_union_right).trans hcard

end SS.Fast

import Submission.Fast.Alias.Avg
import Submission.Fast.Alias.Binom

/-!
# The half block

For a fixed subset `I`, a uniform `m`-set `M` and an independent uniform flip `F`, the set
`S = (I ∆ F) ∩ M` has exactly `h` elements with probability `C(m,h)/2^m`, and given that, `S` is a
uniform `h`-subset.  Counting form: `half_block_count`; probability form: `half_block_prob`.
-/

open Finset

namespace SS.Fast

variable {α : Type*} [Fintype α] [DecidableEq α]

theorem card_inter_eq (M S : Finset α) (hS : S ⊆ M) :
    (univ.powerset.filter fun J : Finset α => J ∩ M = S).card = 2 ^ (Fintype.card α - M.card) := by
  rw [← card_compl, ← card_powerset]
  symm
  refine card_nbij' (fun T => S ∪ T) (fun J => J \ M) ?_ ?_ ?_ ?_
  · intro T hT
    simp only [coe_powerset, Set.mem_preimage, Set.mem_powerset_iff, coe_subset] at hT
    simp only [coe_filter, mem_powerset, subset_univ, true_and, Set.mem_setOf_eq]
    ext x
    have := @hS x; have := @hT x
    simp only [mem_inter, mem_union, mem_compl] at *
    tauto
  · intro J _
    simp only [coe_powerset, Set.mem_preimage, Set.mem_powerset_iff, coe_subset]
    intro x hx; simp only [mem_sdiff, mem_compl] at hx ⊢; exact hx.2
  · intro T hT
    have hT' : T ⊆ Mᶜ := mem_powerset.mp (mem_coe.mp hT)
    ext x
    have := @hS x; have h2 := @hT' x
    simp only [mem_compl] at h2
    simp only [mem_sdiff, mem_union]
    tauto
  · intro J hJ
    simp only [coe_filter, mem_powerset, subset_univ, true_and, Set.mem_setOf_eq] at hJ
    ext x
    rw [← hJ]
    simp only [mem_union, mem_inter, mem_sdiff]
    tauto

theorem sum_symmDiff (I : Finset α) (g : Finset α → ℝ) :
    ∑ F ∈ (univ : Finset α).powerset, g (symmDiff I F) = ∑ J ∈ (univ : Finset α).powerset, g J := by
  refine sum_nbij' (fun F => symmDiff I F) (fun J => symmDiff I J) ?_ ?_ ?_ ?_ ?_
  · intro _ _; simp
  · intro _ _; simp
  · intro F _; simp [symmDiff_symmDiff_cancel_left]
  · intro J _; simp [symmDiff_symmDiff_cancel_left]
  · intro _ _; rfl

theorem half_block_count (I : Finset α) (m h : ℕ) (hhm : h ≤ m) (Q : Finset α → Prop) [DecidablePred Q] :
    ∑ M ∈ (univ : Finset α).powersetCard m, ∑ F ∈ (univ : Finset α).powerset,
        (if (symmDiff I F ∩ M).card = h ∧ Q (symmDiff I F ∩ M) then (1 : ℝ) else 0) =
      (((univ : Finset α).powersetCard h).filter Q).card * ((Fintype.card α - h).choose (m - h) : ℝ) *
        2 ^ (Fintype.card α - m) := by
  -- the indicator as a sum over `S`
  have ind : ∀ M J : Finset α, (if (J ∩ M).card = h ∧ Q (J ∩ M) then (1 : ℝ) else 0) =
      ∑ S ∈ ((univ : Finset α).powersetCard h).filter Q, if J ∩ M = S then (1 : ℝ) else 0 := by
    intro M J
    rw [sum_ite_eq]
    simp only [mem_filter, mem_powersetCard, subset_univ, true_and]
  have inner : ∀ M ∈ (univ : Finset α).powersetCard m, ∀ S : Finset α,
      ∑ J ∈ (univ : Finset α).powerset, (if J ∩ M = S then (1 : ℝ) else 0) =
        if S ⊆ M then (2 : ℝ) ^ (Fintype.card α - m) else 0 := by
    intro M hM S
    rw [sum_boole]
    have hMc := (mem_powersetCard.mp hM).2
    split_ifs with hS
    · rw [card_inter_eq M S hS, hMc]; push_cast; rfl
    · rw [Nat.cast_eq_zero, card_eq_zero, filter_eq_empty_iff]
      intro J _ hJ; exact hS (hJ ▸ inter_subset_right)
  have outer : ∀ S ∈ ((univ : Finset α).powersetCard h).filter Q,
      ∑ M ∈ (univ : Finset α).powersetCard m, (if S ⊆ M then (2 : ℝ) ^ (Fintype.card α - m) else 0) =
        ((Fintype.card α - h).choose (m - h) : ℝ) * 2 ^ (Fintype.card α - m) := by
    intro S hS
    have hSc := (mem_powersetCard.mp (mem_filter.mp hS).1).2
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    congr 1
    have := card_supersets (univ : Finset α) S (subset_univ _) (m - h)
    rw [hSc, show h + (m - h) = m by omega, card_univ] at this
    exact_mod_cast this
  calc ∑ M ∈ (univ : Finset α).powersetCard m, ∑ F ∈ (univ : Finset α).powerset,
        (if (symmDiff I F ∩ M).card = h ∧ Q (symmDiff I F ∩ M) then (1 : ℝ) else 0)
      = ∑ M ∈ (univ : Finset α).powersetCard m, ∑ J ∈ (univ : Finset α).powerset,
        ∑ S ∈ ((univ : Finset α).powersetCard h).filter Q, (if J ∩ M = S then (1 : ℝ) else 0) := by
        refine sum_congr rfl fun M _ => ?_
        rw [sum_symmDiff I (fun J => if (J ∩ M).card = h ∧ Q (J ∩ M) then (1 : ℝ) else 0)]
        exact sum_congr rfl fun J _ => ind M J
    _ = ∑ M ∈ (univ : Finset α).powersetCard m, ∑ S ∈ ((univ : Finset α).powersetCard h).filter Q,
        ∑ J ∈ (univ : Finset α).powerset, (if J ∩ M = S then (1 : ℝ) else 0) :=
        sum_congr rfl fun M _ => sum_comm
    _ = ∑ S ∈ ((univ : Finset α).powersetCard h).filter Q, ∑ M ∈ (univ : Finset α).powersetCard m,
        ∑ J ∈ (univ : Finset α).powerset, (if J ∩ M = S then (1 : ℝ) else 0) := sum_comm
    _ = ∑ S ∈ ((univ : Finset α).powersetCard h).filter Q,
        ((Fintype.card α - h).choose (m - h) : ℝ) * 2 ^ (Fintype.card α - m) := by
        refine sum_congr rfl fun S hS => ?_
        rw [sum_congr rfl fun M hM => inner M hM S]
        exact outer S hS
    _ = _ := by rw [sum_const, nsmul_eq_mul]; ring

theorem half_block_prob (I : Finset α) (m h : ℕ) (hhm : h ≤ m) (hm : m ≤ Fintype.card α)
    (Q : Finset α → Prop) [DecidablePred Q] :
    avg ((univ : Finset α).powersetCard m) (fun M => avg (univ : Finset α).powerset (fun F =>
        if (symmDiff I F ∩ M).card = h ∧ Q (symmDiff I F ∩ M) then (1 : ℝ) else 0)) =
      ((((univ : Finset α).powersetCard h).filter Q).card / ((Fintype.card α).choose h : ℝ)) *
        ((m.choose h : ℝ) / 2 ^ m) := by
  unfold avg
  rw [← sum_div]
  rw [half_block_count I m h hhm Q]
  simp only [card_powersetCard, card_powerset, card_univ]
  generalize Fintype.card α = n at *
  have e := Nat.choose_mul (n := n) (k := m) (s := h) hhm
  have e' : ((n.choose m : ℕ) : ℝ) * (m.choose h : ℕ) = (n.choose h : ℕ) * ((n - h).choose (m - h) : ℕ) := by
    exact_mod_cast e
  have hnm : (0 : ℝ) < (n.choose m : ℕ) := by exact_mod_cast Nat.choose_pos hm
  have hnh : (0 : ℝ) < (n.choose h : ℕ) := by exact_mod_cast Nat.choose_pos (hhm.trans hm)
  have e2 : (2 : ℝ) ^ (n - m) * 2 ^ m = 2 ^ n := by rw [← pow_add]; congr 1; omega
  push_cast at e' hnm hnh ⊢
  field_simp
  rw [← e2]
  linear_combination (-((((univ : Finset α).powersetCard h).filter Q).card : ℝ) * 2 ^ (n - m) * 2 ^ m) * e'

/-- Markov's inequality as a fraction of a finite set. -/
theorem frac_le_ge {β : Type*} (s : Finset β) (hs : s.Nonempty) (f : β → ℝ) (hf : ∀ x ∈ s, 0 ≤ f x)
    (x : ℝ) (hx : 0 < x) :
    1 - avg s f / x ≤ ((s.filter fun b => f b ≤ x).card : ℝ) / s.card := by
  have hc : (0 : ℝ) < s.card := by exact_mod_cast hs.card_pos
  have hsplitR : ((s.filter fun b => f b ≤ x).card : ℝ) + (s.filter fun b => ¬ f b ≤ x).card = s.card := by
    exact_mod_cast card_filter_add_card_filter_not (s := s) (fun b => f b ≤ x)
  have hbig : (((s.filter fun b => ¬ f b ≤ x).card : ℝ)) * x ≤ ∑ b ∈ s, f b := by
    calc (((s.filter fun b => ¬ f b ≤ x).card : ℝ)) * x = ∑ b ∈ s.filter (fun b => ¬ f b ≤ x), x := by
          rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ b ∈ s.filter (fun b => ¬ f b ≤ x), f b :=
          sum_le_sum fun b hb => le_of_lt (not_le.mp (mem_filter.mp hb).2)
      _ ≤ ∑ b ∈ s, f b := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun b hb _ => hf b hb
  unfold avg
  rw [div_div, sub_le_iff_le_add, ← sub_le_iff_le_add']
  rw [show (1 : ℝ) - ((s.filter fun b => f b ≤ x).card : ℝ) / s.card =
      ((s.filter fun b => ¬ f b ≤ x).card : ℝ) / s.card by field_simp; linarith]
  rw [div_le_div_iff₀ hc (by positivity)]
  nlinarith

end SS.Fast

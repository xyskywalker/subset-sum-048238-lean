import Submission.Fast.HL.BfMath

/-!
# The 0/1-knapsack table: the mathematics

`dkF a i s`: some subset of the first `i` items sums to `s`. `dk_yes`: at `i = n` this is the official
`Instance.yes` form.
-/

open Finset

namespace SS.Fast.Impl.HL

/-- Whether some subset of the items `0, …, i - 1` sums to `s`. -/
def dkF (a : ℕ → ℕ) : ℕ → ℕ → Bool
  | 0, s => decide (s = 0)
  | i + 1, s => dkF a i s || (decide (a i ≤ s) && dkF a i (s - a i))

theorem dkF_iff (a : ℕ → ℕ) : ∀ i s, dkF a i s = true ↔ ∃ I ⊆ range i, ∑ j ∈ I, a j = s
  | 0, s => by
    simp only [dkF, decide_eq_true_eq, range_zero, subset_empty]
    constructor
    · rintro rfl; exact ⟨∅, rfl, by simp⟩
    · rintro ⟨I, rfl, h⟩; simpa using h.symm
  | i + 1, s => by
    simp only [dkF, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, dkF_iff a i]
    constructor
    · rintro (⟨I, hI, hs⟩ | ⟨hle, I, hI, hs⟩)
      · exact ⟨I, hI.trans (range_subset_range.mpr (by omega)), hs⟩
      · have hi : i ∉ I := fun h => by have := hI h; simp at this
        refine ⟨insert i I, ?_, ?_⟩
        · intro j hj
          rw [mem_insert] at hj
          rcases hj with rfl | hj
          · simp
          · have := hI hj; simp only [mem_range] at this ⊢; omega
        · rw [sum_insert hi, hs]; omega
    · rintro ⟨I, hI, hs⟩
      by_cases hi : i ∈ I
      · right
        have h1 := add_sum_erase I a hi
        refine ⟨by omega, I.erase i, ?_, by omega⟩
        intro j hj
        have hj1 := hI (mem_of_mem_erase hj)
        have hj2 := ne_of_mem_erase hj
        simp only [mem_range] at hj1 ⊢; omega
      · left
        refine ⟨I, ?_, hs⟩
        intro j hj
        have := hI hj
        have hji : j ≠ i := fun e => hi (e ▸ hj)
        simp only [mem_range] at this ⊢; omega

theorem dk_fin_iff (a : ℕ → ℕ) (n t : ℕ) :
    (∃ I ⊆ range n, ∑ j ∈ I, a j = t) ↔ ∃ J : Finset (Fin n), ∑ i ∈ J, a i = t := by
  constructor
  · rintro ⟨I, hI, hs⟩
    refine ⟨univ.filter (fun i : Fin n => (i : ℕ) ∈ I), ?_⟩
    rw [sum_filter, Fin.sum_univ_eq_sum_range (fun j => if j ∈ I then a j else 0) n, ← sum_filter,
      filter_mem_eq_inter, inter_eq_right.mpr hI, hs]
  · rintro ⟨J, hJ⟩
    refine ⟨J.map Fin.valEmbedding, ?_, by rw [sum_map]; exact hJ⟩
    intro j hj
    rw [mem_map] at hj
    obtain ⟨i, -, rfl⟩ := hj
    simp

theorem dk_yes (a : ℕ → ℕ) (n t : ℕ) :
    dkF a n t = true ↔ ∃ S : Fin n → Bool, (List.ofFn fun i : Fin n => if S i then a i else 0).sum = t := by
  rw [dkF_iff, dk_fin_iff, ← bf_exists_finset, bf_exists_yes]

end SS.Fast.Impl.HL

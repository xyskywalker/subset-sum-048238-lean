import Submission.Fast.HL.AlMath

/-!
# Brute force over masks: the mathematics

`bfSum a x k = Σ_{i < k, bit i of x} a i`. `bf_exists`: some mask below `2^n` hits `t` exactly when some subset
of `Fin n` does, in the `Finset` form and in the official `Instance.yes` form.
-/

open Finset

namespace SS.Fast.Impl.HL

/-- The sum of the `a i` over the set bits `i < k` of `x`. -/
def bfSum (a : ℕ → ℕ) (x k : ℕ) : ℕ := ∑ i ∈ range k, if x.testBit i then a i else 0

theorem bfSum_succ (a : ℕ → ℕ) (x k : ℕ) :
    bfSum a x (k + 1) = bfSum a x k + (if x.testBit k then a k else 0) := by
  unfold bfSum; rw [sum_range_succ]

theorem bfSum_le (a : ℕ → ℕ) (x : ℕ) {k n : ℕ} (hk : k ≤ n) : bfSum a x k ≤ ∑ i ∈ range n, a i := by
  unfold bfSum
  calc ∑ i ∈ range k, (if x.testBit i then a i else 0) ≤ ∑ i ∈ range k, a i :=
        sum_le_sum fun i _ => by split_ifs <;> simp
    _ ≤ ∑ i ∈ range n, a i := sum_le_sum_of_subset (range_subset_range.mpr hk)

theorem bfSum_mask (a : ℕ → ℕ) (n x : ℕ) :
    bfSum a x n = ∑ i ∈ maskToFinset n x, a i := by
  unfold bfSum maskToFinset
  rw [sum_filter, ← Fin.sum_univ_eq_sum_range (fun i => if x.testBit i then a i else 0) n]

theorem bf_exists_finset (a : ℕ → ℕ) (n t : ℕ) :
    (∃ x < 2 ^ n, bfSum a x n = t) ↔ ∃ I : Finset (Fin n), ∑ i ∈ I, a i = t := by
  constructor
  · rintro ⟨x, -, hx⟩; exact ⟨maskToFinset n x, by rw [← bfSum_mask]; exact hx⟩
  · rintro ⟨I, hI⟩
    exact ⟨finsetToMask I, finsetToMask_lt I, by rw [bfSum_mask, maskToFinset_finsetToMask]; exact hI⟩

theorem bf_exists_yes (a : ℕ → ℕ) (n t : ℕ) :
    (∃ x < 2 ^ n, bfSum a x n = t) ↔
      ∃ S : Fin n → Bool, (List.ofFn fun i : Fin n => if S i then a i else 0).sum = t := by
  rw [bf_exists_finset]
  constructor
  · rintro ⟨I, hI⟩
    refine ⟨fun i => decide (i ∈ I), ?_⟩
    rw [List.sum_ofFn, ← hI, ← sum_filter]; simp
  · rintro ⟨S, hS⟩
    refine ⟨univ.filter fun i => S i = true, ?_⟩
    rw [List.sum_ofFn] at hS; rw [sum_filter, ← hS]

end SS.Fast.Impl.HL

import Submission.Fast.Alias.Stage

/-!
# Balancing the two sides of a trial

`firstL s l`: the `l` smallest elements of `s ⊆ Fin n`.  `bal n m h k`: the least `l ≤ n - m` with
`2^(n-m)·C(m,h-k) ≤ 4^l·C(m,k)`.  With `L = firstL Mᶜ (bal …)`, the raw left and right record counts
`A = 2^l C(m,k)` and `B = 2^(n-m-l) C(m,h-k)` satisfy `A² ≤ 4^m + 4·2^(n-m)·C(m,k)·C(m,h-k)` and
`B² ≤ 2^(n-m)·C(m,k)·C(m,h-k)`.
-/

open Finset

namespace SS.Fast

/-- The `l` smallest elements of `s`. -/
def firstL {n : ℕ} (s : Finset (Fin n)) (l : ℕ) : Finset (Fin n) :=
  (((List.finRange n).filter fun i => decide (i ∈ s)).take l).toFinset

theorem firstL_subset {n : ℕ} (s : Finset (Fin n)) (l : ℕ) : firstL s l ⊆ s := by
  intro i hi
  unfold firstL at hi
  rw [List.mem_toFinset] at hi
  have := List.mem_of_mem_take hi
  simpa using this

theorem card_firstL {n : ℕ} (s : Finset (Fin n)) (l : ℕ) (hl : l ≤ s.card) : (firstL s l).card = l := by
  unfold firstL
  have hnd : ((List.finRange n).filter fun i => decide (i ∈ s)).Nodup :=
    (List.nodup_finRange n).filter _
  have hlen : ((List.finRange n).filter fun i => decide (i ∈ s)).length = s.card := by
    rw [← List.toFinset_card_of_nodup hnd]
    congr 1; ext i; simp
  rw [List.toFinset_card_of_nodup (hnd.sublist (List.take_sublist _ _)), List.length_take, hlen]
  omega

/-- The balanced left size. -/
def bal (n m h k : ℕ) : ℕ :=
  Nat.find (⟨n - m, Or.inr rfl⟩ : ∃ l, 2 ^ (n - m) * m.choose (h - k) ≤ 4 ^ l * m.choose k ∨ l = n - m)

theorem bal_le (n m h k : ℕ) : bal n m h k ≤ n - m :=
  Nat.find_min' _ (Or.inr rfl)

theorem bal_spec (n m h k : ℕ) (hk : k ≤ m) (hnm : 2 * m ≤ n) :
    2 ^ (n - m) * m.choose (h - k) ≤ 4 ^ bal n m h k * m.choose k := by
  have hs := Nat.find_spec (⟨n - m, Or.inr rfl⟩ : ∃ l, 2 ^ (n - m) * m.choose (h - k) ≤ 4 ^ l * m.choose k ∨ l = n - m)
  rcases hs with hs | hs
  · exact hs
  · change bal n m h k = n - m at hs
    rw [hs]
    have h1 : m.choose (h - k) ≤ 2 ^ m := (Nat.choose_le_two_pow m (h - k))
    have h2 : 1 ≤ m.choose k := Nat.choose_pos hk
    have h3 : 2 ^ m ≤ 2 ^ (n - m) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h4 : (4 : ℕ) ^ (n - m) = 2 ^ (n - m) * 2 ^ (n - m) := by
      rw [show (4 : ℕ) = 2 * 2 by norm_num, mul_pow]
    rw [h4, mul_assoc]
    apply Nat.mul_le_mul_left
    calc m.choose (h - k) ≤ 2 ^ (n - m) := h1.trans h3
      _ ≤ 2 ^ (n - m) * m.choose k := Nat.le_mul_of_pos_right _ h2

theorem bal_min (n m h k : ℕ) (hb : 1 ≤ bal n m h k) :
    4 ^ (bal n m h k - 1) * m.choose k < 2 ^ (n - m) * m.choose (h - k) := by
  have := Nat.find_min (⟨n - m, Or.inr rfl⟩ : ∃ l, 2 ^ (n - m) * m.choose (h - k) ≤ 4 ^ l * m.choose k ∨ l = n - m)
    (show bal n m h k - 1 < bal n m h k by omega)
  push_neg at this
  exact this.1

theorem left_sq (n m h k : ℕ) :
    (2 ^ bal n m h k * m.choose k) ^ 2 ≤ 4 ^ m + 4 * (2 ^ (n - m) * m.choose k * m.choose (h - k)) := by
  by_cases hb : bal n m h k = 0
  · rw [hb, pow_zero, one_mul]
    have : m.choose k ≤ 2 ^ m := Nat.choose_le_two_pow m k
    have : m.choose k ^ 2 ≤ (2 ^ m) ^ 2 := Nat.pow_le_pow_left this 2
    rw [← pow_mul, mul_comm, pow_mul] at this
    norm_num at this
    omega
  · have hm := bal_min n m h k (by omega)
    set l := bal n m h k
    have e : (2 ^ l * m.choose k) ^ 2 = 4 * (4 ^ (l - 1) * m.choose k) * m.choose k := by
      have : (2 : ℕ) ^ l = 2 * 2 ^ (l - 1) := by rw [← pow_succ']; congr 1; omega
      rw [this, show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul, mul_comm 2 (l - 1), pow_mul]
      ring
    rw [e]
    have := Nat.mul_le_mul_right (m.choose k) hm.le
    calc 4 * (4 ^ (l - 1) * m.choose k) * m.choose k = 4 * (4 ^ (l - 1) * m.choose k * m.choose k) := by ring
      _ ≤ 4 * (2 ^ (n - m) * m.choose (h - k) * m.choose k) := Nat.mul_le_mul_left 4 this
      _ = 4 * (2 ^ (n - m) * m.choose k * m.choose (h - k)) := by ring
      _ ≤ _ := Nat.le_add_left _ _

theorem right_sq (n m h k : ℕ) (hk : k ≤ m) (hnm : 2 * m ≤ n) :
    (2 ^ (n - m - bal n m h k) * m.choose (h - k)) ^ 2 ≤ 2 ^ (n - m) * m.choose k * m.choose (h - k) := by
  have hs := bal_spec n m h k hk hnm
  have hl := bal_le n m h k
  set l := bal n m h k
  have e4 : (4 : ℕ) ^ l = 2 ^ l * 2 ^ l := by rw [show (4 : ℕ) = 2 * 2 by norm_num, mul_pow]
  have key : (2 ^ (n - m - l) * m.choose (h - k)) ^ 2 * 4 ^ l ≤
      2 ^ (n - m) * m.choose k * m.choose (h - k) * 4 ^ l := by
    have e1 : (2 ^ (n - m - l) * m.choose (h - k)) ^ 2 * 4 ^ l =
        (2 ^ (n - m) * m.choose (h - k)) * (2 ^ (n - m) * m.choose (h - k)) := by
      have : (2 : ℕ) ^ (n - m) = 2 ^ (n - m - l) * 2 ^ l := by rw [← pow_add]; congr 1; omega
      rw [this, e4]; ring
    rw [e1]
    calc (2 ^ (n - m) * m.choose (h - k)) * (2 ^ (n - m) * m.choose (h - k))
        ≤ (4 ^ l * m.choose k) * (2 ^ (n - m) * m.choose (h - k)) := Nat.mul_le_mul_right _ hs
      _ = _ := by ring
  exact Nat.le_of_mul_le_mul_right key (by positivity)

end SS.Fast

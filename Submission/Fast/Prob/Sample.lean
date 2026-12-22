import Submission.Fast.Prob.Unif

/-!
# Capped rejection sampling from a decidable set of `L`-bit values

`unifSet A L K` draws the low `L` bits of up to `K` fresh words and returns the first value in `A`.
Exact law (`E_unifSet`): with probability `1 - q^K` a uniform element of `A ∩ [0, 2^L)`, else `none`,
`q = (2^L - a)/2^L`, `a = #(A ∩ [0,2^L))`.
-/

open Finset

namespace SS.Prob
namespace Prog

variable {w : ℕ}

def unifSet (A : ℕ → Bool) (L : ℕ) : ℕ → Prog (BitVec w) (Option ℕ)
  | 0 => ret none
  | K + 1 => bind (lowBits L) fun x => if A x then ret (some x) else unifSet A L K

def accSet (A : ℕ → Bool) (L : ℕ) : Finset ℕ := (range (2 ^ L)).filter fun x => A x

theorem E_unifSet (A : ℕ → Bool) (L : ℕ) (hL : L ≤ w) (ha : 0 < (accSet A L).card) (g : Option ℕ → ℝ) (K : ℕ) :
    E (unifSet (w := w) A L K) g =
      (1 - ((2 ^ L - (accSet A L).card : ℝ) / 2 ^ L) ^ K) * ((∑ i ∈ accSet A L, g (some i)) / (accSet A L).card) +
        ((2 ^ L - (accSet A L).card : ℝ) / 2 ^ L) ^ K * g none := by
  set a := (accSet A L).card
  have haL : a ≤ 2 ^ L := by
    have := card_filter_le (range (2 ^ L)) (fun x => A x = true); rwa [card_range] at this
  induction K with
  | zero => simp [unifSet]
  | succ K ih =>
    simp only [unifSet, E_bind]
    rw [E_lowBits L hL]
    have hsplit : ∑ x ∈ range (2 ^ L), E (if A x then ret (some x) else unifSet (w := w) A L K) g =
        ∑ x ∈ accSet A L, g (some x) + ((2 ^ L - a : ℕ) : ℝ) * E (unifSet (w := w) A L K) g := by
      rw [← sum_filter_add_sum_filter_not (range (2 ^ L)) (fun x => A x = true)]
      congr 1
      · refine sum_congr rfl fun x hx => ?_
        rw [if_pos (mem_filter.mp hx).2]; rfl
      · rw [sum_congr rfl fun x hx => by rw [if_neg (mem_filter.mp hx).2], sum_const, nsmul_eq_mul]
        congr 2
        have := card_filter_add_card_filter_not (s := range (2 ^ L)) (fun x => A x = true)
        rw [card_range] at this
        change a + _ = _ at this
        omega
    rw [hsplit, ih, Nat.cast_sub haL]
    have h2 : (2 : ℝ) ^ L ≠ 0 := by positivity
    have hm' : (a : ℝ) ≠ 0 := by exact_mod_cast ha.ne'
    push_cast
    set S := ∑ x ∈ accSet A L, g (some x)
    set q := ((2 : ℝ) ^ L - a) / 2 ^ L with hq
    have e1 : (S + ((2 : ℝ) ^ L - a) * ((1 - q ^ K) * (S / a) + q ^ K * g none)) / 2 ^ L =
        S / 2 ^ L + q * ((1 - q ^ K) * (S / a) + q ^ K * g none) := by
      rw [hq]; field_simp
    have key : S / 2 ^ L = (1 - q) * (S / a) := by rw [hq]; field_simp; ring
    rw [e1, key]; ring

theorem q_bounds (a L : ℕ) (haL : a ≤ 2 ^ L) :
    0 ≤ ((2 ^ L - a : ℝ) / 2 ^ L) ∧ ((2 ^ L - a : ℝ) / 2 ^ L) ≤ 1 := by
  have : (a : ℝ) ≤ 2 ^ L := by exact_mod_cast haL
  constructor
  · apply div_nonneg (by linarith) (by positivity)
  · rw [div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) a]

/-- Lower bound for a nonnegative test function: the sampler's value is at least `(1-q^K)` times the
uniform average. -/
theorem E_unifSet_ge (A : ℕ → Bool) (L : ℕ) (hL : L ≤ w) (ha : 0 < (accSet A L).card) (g : Option ℕ → ℝ)
    (hg : ∀ o, 0 ≤ g o) (K : ℕ) :
    (1 - ((2 ^ L - (accSet A L).card : ℝ) / 2 ^ L) ^ K) * ((∑ i ∈ accSet A L, g (some i)) / (accSet A L).card) ≤
      E (unifSet (w := w) A L K) g := by
  rw [E_unifSet A L hL ha g K]
  have haL : (accSet A L).card ≤ 2 ^ L := by
    have := card_filter_le (range (2 ^ L)) (fun x => A x = true); rwa [card_range] at this
  have := (q_bounds _ L haL).1
  have : 0 ≤ ((2 ^ L - (accSet A L).card : ℝ) / 2 ^ L) ^ K * g none := mul_nonneg (pow_nonneg this K) (hg _)
  linarith

theorem E_unifSet_le (A : ℕ → Bool) (L : ℕ) (hL : L ≤ w) (ha : 0 < (accSet A L).card) (g : Option ℕ → ℝ)
    (hg : ∀ o, 0 ≤ g o) (K : ℕ) :
    E (unifSet (w := w) A L K) g ≤
      (∑ i ∈ accSet A L, g (some i)) / (accSet A L).card +
        ((2 ^ L - (accSet A L).card : ℝ) / 2 ^ L) ^ K * g none := by
  rw [E_unifSet A L hL ha g K]
  have haL : (accSet A L).card ≤ 2 ^ L := by
    have := card_filter_le (range (2 ^ L)) (fun x => A x = true); rwa [card_range] at this
  have hq := q_bounds _ L haL
  have h0 : 0 ≤ ((2 ^ L - (accSet A L).card : ℝ) / 2 ^ L) ^ K := pow_nonneg hq.1 K
  have hS : 0 ≤ (∑ i ∈ accSet A L, g (some i)) / (accSet A L).card :=
    div_nonneg (sum_nonneg fun i _ => hg _) (Nat.cast_nonneg _)
  nlinarith

end Prog
end SS.Prob

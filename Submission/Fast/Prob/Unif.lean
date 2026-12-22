import Submission.Fast.Prob.Tape
import Mathlib.Algebra.BigOperators.Intervals

/-!
# Uniform draws from `[0, m)` by capped rejection sampling

A try draws a word and keeps its low `L` bits; values `< m` are accepted. After `K` failed tries the
sampler gives up (`none`). The exact law: with probability `1 - q^K` a uniform value, else `none`,
where `q = (2^L - m)/2^L`.
-/

open Finset

namespace SS.Prob

theorem sum_range_mul_divmod (A B : ℕ) (h : ℕ → ℕ → ℝ) (hA : 0 < A) :
    ∑ a ∈ range (A * B), h (a % A) (a / A) = ∑ x ∈ range A, ∑ y ∈ range B, h x y := by
  rw [← sum_product']
  refine sum_nbij' (fun a => (a % A, a / A)) (fun x => x.1 + A * x.2) ?_ ?_ ?_ ?_ ?_
  · intro a ha
    simp only [mem_coe, mem_range, mem_product] at ha ⊢
    exact ⟨Nat.mod_lt _ hA, Nat.div_lt_of_lt_mul ha⟩
  · intro x hx
    simp only [mem_coe, mem_range, mem_product] at hx ⊢
    calc x.1 + A * x.2 < A + A * x.2 := by omega
      _ = A * (x.2 + 1) := by ring
      _ ≤ A * B := Nat.mul_le_mul_left _ hx.2
  · intro a _; simp only; exact Nat.mod_add_div a A
  · intro x hx
    simp only [mem_coe, mem_range, mem_product] at hx
    refine Prod.ext ?_ ?_
    · show (x.1 + A * x.2) % A = x.1
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx.1]
    · show (x.1 + A * x.2) / A = x.2
      rw [Nat.add_mul_div_left _ _ hA, Nat.div_eq_of_lt hx.1, Nat.zero_add]
  · intro a _; rfl

namespace Prog

variable {w : ℕ} {α : Type}

/-- One try: the low `L` bits of a fresh word. -/
def lowBits (L : ℕ) : Prog (BitVec w) ℕ := bind word fun v => ret (v.toNat % 2 ^ L)

theorem E_lowBits (L : ℕ) (hL : L ≤ w) (g : ℕ → ℝ) :
    E (lowBits (w := w) L) g = (∑ x ∈ range (2 ^ L), g x) / 2 ^ L := by
  unfold lowBits word
  simp only [E_bind, E_draw, E_ret, card_bitVec]
  rw [sum_bitVec w (fun v => g (v.toNat % 2 ^ L))]
  have e : 2 ^ w = 2 ^ L * 2 ^ (w - L) := by rw [← pow_add, Nat.add_sub_cancel' hL]
  have h1 : ∑ a ∈ range (2 ^ w), g ((BitVec.ofNat w a).toNat % 2 ^ L) =
      ∑ a ∈ range (2 ^ L * 2 ^ (w - L)), (fun x (_ : ℕ) => g x) (a % 2 ^ L) (a / 2 ^ L) := by
    rw [← e]; refine sum_congr rfl fun a ha => ?_
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (mem_range.mp ha)]
  rw [h1, sum_range_mul_divmod (2 ^ L) (2 ^ (w - L)) (fun x _ => g x) (by positivity)]
  simp only [sum_const, card_range, nsmul_eq_mul]
  rw [← mul_sum]
  have e' : (2 : ℝ) ^ w = 2 ^ L * 2 ^ (w - L) := by exact_mod_cast e
  push_cast
  rw [e']
  have : (2 : ℝ) ^ (w - L) ≠ 0 := by positivity
  field_simp

/-- Capped rejection sampler for `[0, m)`. -/
def unifCapped (m L : ℕ) : ℕ → Prog (BitVec w) (Option ℕ)
  | 0 => ret none
  | K + 1 => bind (lowBits L) fun x => if x < m then ret (some x) else unifCapped m L K

theorem E_unifCapped (m L : ℕ) (hm : 0 < m) (hmL : m ≤ 2 ^ L) (hL : L ≤ w) (g : Option ℕ → ℝ) (K : ℕ) :
    E (unifCapped (w := w) m L K) g =
      (1 - ((2 ^ L - m : ℝ) / 2 ^ L) ^ K) * ((∑ i ∈ range m, g (some i)) / m) +
        ((2 ^ L - m : ℝ) / 2 ^ L) ^ K * g none := by
  induction K with
  | zero => simp [unifCapped]
  | succ K ih =>
    simp only [unifCapped, E_bind]
    rw [E_lowBits L hL]
    have hsplit : ∑ x ∈ range (2 ^ L), E (if x < m then ret (some x) else unifCapped (w := w) m L K) g =
        ∑ x ∈ range m, g (some x) + ((2 ^ L - m : ℕ) : ℝ) * E (unifCapped (w := w) m L K) g := by
      rw [← sum_range_add_sum_Ico _ hmL]
      congr 1
      · refine sum_congr rfl fun x hx => ?_
        rw [ite_cond_eq_true _ _ (eq_true (mem_range.mp hx))]; rfl
      · rw [sum_congr rfl fun x hx => by rw [ite_cond_eq_false _ _ (eq_false (by simp at hx; omega))], sum_const, Nat.card_Ico,
          nsmul_eq_mul]
    rw [hsplit, ih, Nat.cast_sub hmL]
    have h2 : (2 : ℝ) ^ L ≠ 0 := by positivity
    have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
    push_cast
    set S := ∑ x ∈ range m, g (some x)
    set q := ((2 : ℝ) ^ L - m) / 2 ^ L with hq
    have e1 : (S + ((2 : ℝ) ^ L - m) * ((1 - q ^ K) * (S / m) + q ^ K * g none)) / 2 ^ L =
        S / 2 ^ L + q * ((1 - q ^ K) * (S / m) + q ^ K * g none) := by
      rw [hq]; field_simp
    have key : S / 2 ^ L = (1 - q) * (S / m) := by rw [hq]; field_simp; ring
    rw [e1, key]; ring

theorem E_unifCapped_le (m L : ℕ) (hm : 0 < m) (hmL : m ≤ 2 ^ L) (hL : L ≤ w) (g : Option ℕ → ℝ)
    (hg : ∀ o, 0 ≤ g o) (K : ℕ) :
    E (unifCapped (w := w) m L K) g ≤
      (∑ i ∈ range m, g (some i)) / m + ((2 ^ L - m : ℝ) / 2 ^ L) ^ K * g none := by
  rw [E_unifCapped m L hm hmL hL g K]
  have hq0 : 0 ≤ ((2 ^ L - m : ℝ) / 2 ^ L) ^ K := by
    apply pow_nonneg; apply div_nonneg _ (by positivity)
    have : (m : ℝ) ≤ 2 ^ L := by exact_mod_cast hmL
    linarith
  have hS : 0 ≤ (∑ i ∈ range m, g (some i)) / m := div_nonneg (sum_nonneg fun i _ => hg _) (Nat.cast_nonneg _)
  nlinarith

end Prog
end SS.Prob

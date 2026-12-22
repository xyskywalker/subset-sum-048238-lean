import Submission.Statement
import Submission.Fast.Prob.Core
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.Ring

/-!
# From random tapes to expectations

The statement counts tapes `s < 2^(w t)`; the `r`-th random word is `s / 2^(w r) mod 2^w`. A program that
draws at most `t` words, run on the tape, has the right distribution: the number of good tapes is
`2^(w t)` times the probability computed by `Prog.Pr`.
-/

open Finset BigOSpeedrun.SubsetSum

namespace SS.Prob

instance bitVecFintype (w : ℕ) : Fintype (BitVec w) :=
  Fintype.ofEquiv (Fin (2 ^ w)) ⟨BitVec.ofFin, BitVec.toFin, fun _ => rfl, fun _ => rfl⟩

theorem card_bitVec (w : ℕ) : Fintype.card (BitVec w) = 2 ^ w := by
  rw [Fintype.card_congr (⟨BitVec.toFin, BitVec.ofFin, fun _ => rfl, fun _ => rfl⟩ :
    BitVec w ≃ Fin (2 ^ w)), Fintype.card_fin]

theorem sum_bitVec (w : ℕ) (g : BitVec w → ℝ) :
    ∑ v, g v = ∑ a ∈ range (2 ^ w), g (BitVec.ofNat w a) := by
  rw [← Fintype.sum_equiv (⟨BitVec.ofFin, BitVec.toFin, fun _ => rfl, fun _ => rfl⟩ :
    Fin (2 ^ w) ≃ BitVec w) (fun i => g (BitVec.ofFin i)) g (fun _ => rfl)]
  rw [← Fin.sum_univ_eq_sum_range (fun a => g (BitVec.ofNat w a))]
  refine Fintype.sum_congr _ _ fun i => ?_
  congr 1; apply BitVec.eq_of_toNat_eq; simp [Nat.mod_eq_of_lt i.2]

namespace Prog

variable {W α : Type}

/-- Run a program on a tape: the `r`-th draw reads `ρ r`. -/
def runT : Prog W α → (ℕ → W) → α
  | ret a, _ => a
  | draw k, ρ => runT (k (ρ 0)) fun r => ρ (r + 1)

end Prog

theorem count_eq (p : ℕ → Prop) [DecidablePred p] (N : ℕ) :
    count p N = ((range N).filter p).card := by
  induction N with
  | zero => rfl
  | succ N ih =>
    rw [count, ih, range_add_one, filter_insert]
    split_ifs with h
    · rw [card_insert_of_notMem (by simp)]
    · rfl

theorem tape_succ (w s r : ℕ) : tape w s (r + 1) = tape w (s / 2 ^ w) r := by
  unfold tape
  rw [Nat.div_div_eq_div_mul, ← pow_add, Nat.mul_add, Nat.mul_one, Nat.add_comm]

theorem tape_zero (w s : ℕ) : tape w s 0 = BitVec.ofNat w (s % 2 ^ w) := by
  unfold tape; apply BitVec.eq_of_toNat_eq; simp

theorem card_filter_divmod (A B : ℕ) (P : ℕ → ℕ → Prop) [∀ a, DecidablePred (P a)] :
    ((range (A * B)).filter fun s => P (s % A) (s / A)).card =
      ∑ a ∈ range A, ((range B).filter (P a)).card := by
  rcases Nat.eq_zero_or_pos A with rfl | hA
  · simp
  have h1 : ((range (A * B)).filter fun s => P (s % A) (s / A)).card =
      ((range A ×ˢ range B).filter fun x => P x.1 x.2).card := by
    refine card_bij (fun s _ => (s % A, s / A)) ?_ ?_ ?_
    · intro s hs
      simp only [mem_filter, mem_range, mem_product] at hs ⊢
      refine ⟨⟨Nat.mod_lt _ hA, ?_⟩, hs.2⟩
      exact Nat.div_lt_of_lt_mul hs.1
    · intro s _ s' _ h
      simp only [Prod.mk.injEq] at h
      rw [← Nat.mod_add_div s A, ← Nat.mod_add_div s' A, h.1, h.2]
    · intro x hx
      simp only [mem_filter, mem_range, mem_product] at hx
      refine ⟨x.1 + A * x.2, ?_, ?_⟩
      · simp only [mem_filter, mem_range]
        have e1 : (x.1 + A * x.2) % A = x.1 := by
          rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx.1.1]
        have e2 : (x.1 + A * x.2) / A = x.2 := by
          rw [Nat.add_mul_div_left _ _ hA, Nat.div_eq_of_lt hx.1.1, Nat.zero_add]
        rw [e1, e2]
        refine ⟨?_, hx.2⟩
        calc x.1 + A * x.2 < A + A * x.2 := by omega
          _ = A * (x.2 + 1) := by ring
          _ ≤ A * B := Nat.mul_le_mul_left _ hx.1.2
      · refine Prod.ext ?_ ?_
        · show (x.1 + A * x.2) % A = x.1
          rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx.1.1]
        · show (x.1 + A * x.2) / A = x.2
          rw [Nat.add_mul_div_left _ _ hA, Nat.div_eq_of_lt hx.1.1, Nat.zero_add]
  rw [h1, card_filter, sum_product, sum_congr rfl fun a _ => (card_filter _ _).symm]

namespace Prog

variable {α : Type}

theorem depth_draw_le {w : ℕ} (k : BitVec w → Prog (BitVec w) α) (t : ℕ) (h : depth (draw k) ≤ t + 1)
    (v : BitVec w) : depth (k v) ≤ t := by
  unfold depth at h
  have := Finset.le_sup (f := fun v => depth (k v)) (mem_univ v)
  omega

/-- The counting bridge: tapes of length `t` words give exactly the program's probability. -/
theorem count_tape {w : ℕ} (S : α → Prop) [DecidablePred S] :
    ∀ (t : ℕ) (p : Prog (BitVec w) α), depth p ≤ t →
      (count (fun s => S (runT p (tape w s))) (2 ^ (w * t)) : ℝ) = 2 ^ (w * t) * Pr p S
  | t, ret a, _ => by
    rw [count_eq]
    simp only [runT, Pr, E_ret]
    by_cases h : S a
    · simp [h]
    · simp [h]
  | 0, draw k, h => by simp [depth] at h
  | t + 1, draw k, h => by
    have ih := fun v => count_tape S t (k v) (depth_draw_le k t h v)
    simp only [count_eq] at ih ⊢
    simp only [runT, tape_zero] at ih ⊢
    have e : 2 ^ (w * (t + 1)) = 2 ^ w * 2 ^ (w * t) := by rw [← pow_add]; ring_nf
    rw [e]
    have hc : ((range (2 ^ w * 2 ^ (w * t))).filter fun s =>
        S (runT (k (BitVec.ofNat w (s % 2 ^ w))) fun r => tape w s (r + 1))).card =
        ∑ a ∈ range (2 ^ w), ((range (2 ^ (w * t))).filter fun b =>
          S (runT (k (BitVec.ofNat w a)) (tape w b))).card := by
      rw [← card_filter_divmod (2 ^ w) (2 ^ (w * t))
        (fun a b => S (runT (k (BitVec.ofNat w a)) (tape w b)))]
      congr 1; apply filter_congr; intro s _; simp only [tape_succ]
    rw [hc]
    push_cast
    rw [sum_congr rfl fun a _ => ih (BitVec.ofNat w a)]
    simp only [Pr, E_draw, card_bitVec]
    rw [sum_bitVec w (fun v => E (k v) fun a => if S a then 1 else 0), ← mul_sum]
    push_cast
    field_simp
    rw [show w * (t + 1) = w * t + w by ring, pow_add]; ring

end Prog
end SS.Prob

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Randomized programs over uniform words

`Prog W α` is a program that may draw independent uniform values from the finite type `W` before returning
a value. `E p f` is the expectation of `f` over its result. This is the pure model of a randomized RAM
program; `Prob/Tape.lean` connects it to the counting over random tapes in the statement.
-/

open Finset

namespace SS.Prob

inductive Prog (W : Type) (α : Type) : Type where
  | ret : α → Prog W α
  | draw : (W → Prog W α) → Prog W α

namespace Prog

variable {W α β γ : Type}

def bind : Prog W α → (α → Prog W β) → Prog W β
  | ret a, f => f a
  | draw k, f => draw fun v => bind (k v) f

instance : Monad (Prog W) where
  pure := ret
  bind := bind

@[simp] theorem pure_eq (a : α) : (pure a : Prog W α) = ret a := rfl
@[simp] theorem bind_eq (p : Prog W α) (f : α → Prog W β) : p >>= f = bind p f := rfl
@[simp] theorem bind_ret (a : α) (f : α → Prog W β) : bind (ret a) f = f a := rfl
@[simp] theorem bind_draw (k : W → Prog W α) (f : α → Prog W β) :
    bind (draw k) f = draw fun v => bind (k v) f := rfl

theorem bind_assoc (p : Prog W α) (f : α → Prog W β) (g : β → Prog W γ) :
    bind (bind p f) g = bind p fun a => bind (f a) g := by
  induction p with
  | ret a => rfl
  | draw k ih => simp only [bind_draw, ih]

theorem bind_pure (p : Prog W α) : bind p ret = p := by
  induction p with
  | ret a => rfl
  | draw k ih => simp only [bind_draw, ih]

/-- One fresh uniform word. -/
def word : Prog W W := draw ret

/-- Maximal number of draws on any path. -/
noncomputable def depth [Fintype W] : Prog W α → ℕ
  | ret _ => 0
  | draw k => (univ.sup fun v => depth (k v)) + 1

variable [Fintype W]

/-- Expectation of `f` over the result. -/
noncomputable def E : Prog W α → (α → ℝ) → ℝ
  | ret a, f => f a
  | draw k, f => (∑ v, E (k v) f) / Fintype.card W

@[simp] theorem E_ret (a : α) (f : α → ℝ) : E (ret a : Prog W α) f = f a := rfl
@[simp] theorem E_draw (k : W → Prog W α) (f : α → ℝ) :
    E (draw k) f = (∑ v, E (k v) f) / Fintype.card W := rfl

theorem E_bind (p : Prog W α) (g : α → Prog W β) (f : β → ℝ) :
    E (bind p g) f = E p fun a => E (g a) f := by
  induction p with
  | ret a => rfl
  | draw k ih => simp only [bind_draw, E_draw, ih]

theorem E_mono (p : Prog W α) {f g : α → ℝ} (h : ∀ a, f a ≤ g a) : E p f ≤ E p g := by
  induction p with
  | ret a => exact h a
  | draw k ih =>
    simp only [E_draw]
    exact div_le_div_of_nonneg_right (sum_le_sum fun v _ => ih v) (Nat.cast_nonneg _)

theorem E_const [Nonempty W] (p : Prog W α) (c : ℝ) : E p (fun _ => c) = c := by
  induction p with
  | ret a => rfl
  | draw k ih =>
    simp only [E_draw, ih, sum_const, card_univ, nsmul_eq_mul]
    have : (Fintype.card W : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    field_simp

theorem E_add (p : Prog W α) (f g : α → ℝ) : E p (fun a => f a + g a) = E p f + E p g := by
  induction p with
  | ret a => rfl
  | draw k ih => simp only [E_draw, ih, sum_add_distrib, add_div]

theorem E_smul (p : Prog W α) (c : ℝ) (f : α → ℝ) : E p (fun a => c * f a) = c * E p f := by
  induction p with
  | ret a => rfl
  | draw k ih => simp only [E_draw, ih, ← mul_sum, mul_div_assoc]

theorem E_sub (p : Prog W α) (f g : α → ℝ) : E p (fun a => f a - g a) = E p f - E p g := by
  have h := E_add p f (fun a => -1 * g a)
  rw [E_smul] at h
  simp only [neg_one_mul, ← sub_eq_add_neg] at h
  linarith

theorem E_nonneg (p : Prog W α) {f : α → ℝ} (h : ∀ a, 0 ≤ f a) : 0 ≤ E p f := by
  induction p with
  | ret a => exact h a
  | draw k ih => simp only [E_draw]; exact div_nonneg (sum_nonneg fun v _ => ih v) (Nat.cast_nonneg _)

theorem E_zero (p : Prog W α) : E p (fun _ => 0) = 0 := by
  induction p with
  | ret a => rfl
  | draw k ih => simp [ih]

theorem E_sum {ι : Type} (s : Finset ι) (p : Prog W α) (f : ι → α → ℝ) :
    E p (fun a => ∑ i ∈ s, f i a) = ∑ i ∈ s, E p (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [sum_empty]; exact E_zero p
  | insert i s hi ih =>
    simp only [sum_insert hi]
    rw [E_add, ih]

/-- Probability of an event. -/
noncomputable def Pr (p : Prog W α) (S : α → Prop) [DecidablePred S] : ℝ :=
  E p fun a => if S a then 1 else 0

theorem Pr_nonneg (p : Prog W α) (S : α → Prop) [DecidablePred S] : 0 ≤ Pr p S :=
  E_nonneg p fun a => by split_ifs <;> norm_num

theorem Pr_le_one [Nonempty W] (p : Prog W α) (S : α → Prop) [DecidablePred S] : Pr p S ≤ 1 := by
  unfold Pr
  calc E p (fun a => if S a then (1 : ℝ) else 0) ≤ E p (fun _ => 1) :=
        E_mono p fun a => by split_ifs <;> norm_num
    _ = 1 := E_const p 1

theorem Pr_mono (p : Prog W α) (S T : α → Prop) [DecidablePred S] [DecidablePred T]
    (h : ∀ a, S a → T a) : Pr p S ≤ Pr p T :=
  E_mono p fun a => by
    by_cases hs : S a
    · simp [hs, h a hs]
    · simp only [hs, ite_false]; split_ifs <;> norm_num

theorem Pr_union (p : Prog W α) (S T : α → Prop) [DecidablePred S] [DecidablePred T] :
    Pr p (fun a => S a ∨ T a) ≤ Pr p S + Pr p T := by
  unfold Pr; rw [← E_add]
  exact E_mono p fun a => by by_cases hs : S a <;> by_cases ht : T a <;> simp [hs, ht]

theorem Pr_compl [Nonempty W] (p : Prog W α) (S : α → Prop) [DecidablePred S] :
    Pr p (fun a => ¬ S a) = 1 - Pr p S := by
  have h : (fun a => if ¬ S a then (1 : ℝ) else 0) = fun a => 1 - (if S a then 1 else 0) := by
    funext a; by_cases hs : S a <;> simp [hs]
  unfold Pr; rw [h, E_sub, E_const]

/-- Markov's inequality. -/
theorem markov (p : Prog W α) (f : α → ℝ) (hf : ∀ a, 0 ≤ f a) (c : ℝ) (hc : 0 < c) :
    Pr p (fun a => c ≤ f a) ≤ E p f / c := by
  rw [le_div_iff₀ hc, mul_comm, Pr, ← E_smul]
  exact E_mono p fun a => by
    split_ifs with h
    · linarith
    · simp [hf a]

/-- Pointwise domination: an event bounded by a nonnegative function. -/
theorem Pr_le_E (p : Prog W α) (S : α → Prop) [DecidablePred S] (f : α → ℝ) (hf : ∀ a, 0 ≤ f a)
    (h : ∀ a, S a → 1 ≤ f a) : Pr p S ≤ E p f :=
  E_mono p fun a => by
    split_ifs with hs
    · exact h a hs
    · exact hf a

theorem Pr_bind (p : Prog W α) (g : α → Prog W β) (S : β → Prop) [DecidablePred S] :
    Pr (bind p g) S = E p fun a => Pr (g a) S := E_bind p g _

/-- Union bound over a finite family. -/
theorem Pr_exists {ι : Type} (s : Finset ι) (p : Prog W α) (S : ι → α → Prop)
    [∀ i, DecidablePred (S i)] [DecidablePred fun a => ∃ i ∈ s, S i a] :
    Pr p (fun a => ∃ i ∈ s, S i a) ≤ ∑ i ∈ s, Pr p (S i) := by
  unfold Pr; rw [← E_sum]
  refine E_mono p fun a => ?_
  split_ifs with h
  · obtain ⟨i, hi, hS⟩ := h
    calc (1 : ℝ) = if S i a then 1 else 0 := by simp [hS]
      _ ≤ ∑ j ∈ s, if S j a then (1 : ℝ) else 0 :=
        single_le_sum (f := fun j => if S j a then (1 : ℝ) else 0)
          (fun j _ => by split_ifs <;> norm_num) hi
  · exact sum_nonneg fun j _ => by split_ifs <;> norm_num

end Prog
end SS.Prob

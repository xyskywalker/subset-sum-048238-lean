import Submission.Fast.Prob.Pi
import Submission.Fast.Checksum.Estimator

/-!
# Samplers for the checksum

* `unifZ`: a uniform residue mod `P` (capped rejection);
* `labSamp a b`: a label with law `lawOf (a/b)`: draw `v < bP`; `v < aP` gives the residue `v mod P`, else `none`.
Both reach their law up to the capped-rejection factor `1 - 2^{-K}`.
-/

open Finset SS.Prob SS.Prob.Prog SS.Fast.Checksum

namespace SS.Fast

variable {w : ℕ} {P : ℕ} [NeZero P]

theorem sum_range_zmod (F : ZMod P → ℝ) : ∑ v ∈ range P, F (v : ZMod P) = ∑ θ : ZMod P, F θ := by
  refine sum_nbij (fun v => (v : ZMod P)) (fun _ _ => mem_univ _) ?_ ?_ (fun _ _ => rfl)
  · intro a ha b hb hab
    simp only [coe_range, Set.mem_Iio] at ha hb
    have := congrArg ZMod.val hab
    simp only at this
    rwa [ZMod.val_natCast_of_lt ha, ZMod.val_natCast_of_lt hb] at this
  · intro θ _
    exact ⟨θ.val, by simp [ZMod.val_lt], ZMod.natCast_zmod_val θ⟩

theorem sum_range_mul_zmod (F : ZMod P → ℝ) :
    ∀ a : ℕ, ∑ v ∈ range (a * P), F (v : ZMod P) = a * ∑ θ : ZMod P, F θ := by
  intro a
  induction a with
  | zero => simp
  | succ a ih =>
    rw [Nat.succ_mul, sum_range_add, ih]
    have : ∑ x ∈ range P, F ((a * P + x : ℕ) : ZMod P) = ∑ x ∈ range P, F (x : ZMod P) := by
      refine sum_congr rfl fun x _ => ?_
      congr 1; push_cast; simp
    rw [this, sum_range_zmod]; push_cast; ring

/-- A uniform residue mod `P`. -/
def unifZ (P L K : ℕ) : Prog (BitVec w) (Option (ZMod P)) :=
  obind (unifCapped P L K) fun v => ret (some (v : ZMod P))

theorem E_unifZ_ge (L K : ℕ) (hPL : P ≤ 2 ^ L) (hL2 : 2 ^ L ≤ 2 * P) (hL : L ≤ w)
    (f : Option (ZMod P) → ℝ) (hf : ∀ o, 0 ≤ f o) :
    (1 - (1 / 2 : ℝ) ^ K) * ∑ x : ZMod P, (1 / (P : ℝ)) * f (some x) ≤ E (unifZ (w := w) P L K) f := by
  have hP := Nat.pos_of_ne_zero (NeZero.ne P)
  have := E_obind_ge (unifCapped (w := w) P L K) (fun v => ret (some (v : ZMod P))) f hf
    (1 - (1 / 2 : ℝ) ^ K) (range P) (fun g hg => E_unifCapped_ge P L hP hPL hL2 hL g hg K)
  refine le_trans (le_of_eq ?_) this
  congr 1
  unfold avg
  simp only [E_ret, card_range]
  rw [sum_range_zmod (fun θ => f (some θ)), ← mul_sum, one_div, inv_mul_eq_div]

/-- A label with probability `a/b` of a uniform residue. -/
def labSamp (P a b L K : ℕ) : Prog (BitVec w) (Option (Option (ZMod P))) :=
  obind (unifCapped (b * P) L K) fun v => ret (some (if v < a * P then some (v : ZMod P) else none))

theorem E_labSamp_ge (a b L K : ℕ) (hab : a ≤ b) (hb : 0 < b) (hPL : b * P ≤ 2 ^ L) (hL2 : 2 ^ L ≤ 2 * (b * P))
    (hL : L ≤ w) (f : Option (Option (ZMod P)) → ℝ) (hf : ∀ o, 0 ≤ f o) :
    (1 - (1 / 2 : ℝ) ^ K) * ∑ x, lawOf (P := P) ((a : ℝ) / b) x * f (some x) ≤
      E (labSamp (w := w) P a b L K) f := by
  have hP := Nat.pos_of_ne_zero (NeZero.ne P)
  have hbP : 0 < b * P := Nat.mul_pos hb hP
  have := E_obind_ge (unifCapped (w := w) (b * P) L K)
    (fun v => ret (some (if v < a * P then some (v : ZMod P) else none))) f hf
    (1 - (1 / 2 : ℝ) ^ K) (range (b * P)) (fun g hg => E_unifCapped_ge (b * P) L hbP hPL hL2 hL g hg K)
  refine le_trans (le_of_eq ?_) this
  congr 1
  unfold avg
  simp only [E_ret, card_range]
  have haP : a * P ≤ b * P := Nat.mul_le_mul_right _ hab
  rw [← sum_range_add_sum_Ico _ haP]
  have h1 : ∑ v ∈ range (a * P), f (some (if v < a * P then some (v : ZMod P) else none)) =
      a * ∑ θ : ZMod P, f (some (some θ)) := by
    rw [← sum_range_mul_zmod (fun θ => f (some (some θ))) a]
    exact sum_congr rfl fun v hv => by rw [if_pos (mem_range.mp hv)]
  have h2 : ∑ v ∈ Ico (a * P) (b * P), f (some (if v < a * P then some (v : ZMod P) else none)) =
      ((b * P - a * P : ℕ) : ℝ) * f (some none) := by
    rw [sum_congr rfl fun v hv => by rw [if_neg (by simp at hv; omega)], sum_const, Nat.card_Ico, nsmul_eq_mul]
  rw [h1, h2, sum_option]
  simp only [lawOf]
  have hPr : (0 : ℝ) < P := by exact_mod_cast hP
  have hbr : (0 : ℝ) < b := by exact_mod_cast hb
  rw [Nat.cast_sub haP]
  push_cast
  rw [← mul_sum]
  field_simp
  ring

end SS.Fast

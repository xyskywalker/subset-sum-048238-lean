import Submission.Fast.Filter.Arc

/-!
# Step functions on the finite circle

A step function takes the value `V b` on arc `b`. Sums of step functions reduce to weighted sums over arcs,
and the circular convolution of two step functions is bounded below arc by arc.
-/

open Finset

namespace SS.Fast.Filter

variable {P : ℕ} [NeZero P] (M : ℕ)

theorem sum_step (hM : 0 < M) (H : ℕ → ℝ) :
    ∑ y : ZMod P, H (arc M y) = ∑ b ∈ range M, (cnt (P := P) M b : ℝ) * H b := by
  rw [← Finset.sum_fiberwise_of_maps_to (s := univ) (t := range M) (g := arc M)
    (fun y _ => mem_range.mpr (arc_lt M hM y))]
  refine sum_congr rfl fun b _ => ?_
  rw [sum_congr rfl (g := fun _ => H b) (fun y hy => by
    simp only [mem_filter] at hy; rw [hy.2]), sum_const, nsmul_eq_mul]
  rfl

theorem conv_lower (hM : 0 < M) (Fv Gv : ℕ → ℝ) (hG : ∀ b, 0 ≤ Gv b) (x : ZMod P) :
    ∑ b ∈ range M, (cnt (P := P) M b : ℝ) *
        (Gv b * min (Fv ((arc M x + b) % M)) (Fv ((arc M x + b + 1) % M)))
      ≤ ∑ w : ZMod P, Fv (arc M (x + w)) * Gv (arc M w) := by
  rw [← sum_step M hM (fun b => Gv b * min (Fv ((arc M x + b) % M)) (Fv ((arc M x + b + 1) % M)))]
  refine sum_le_sum fun w _ => ?_
  rw [mul_comm (Fv _)]
  refine mul_le_mul_of_nonneg_left ?_ (hG _)
  rcases arc_add M hM x w with h | h <;> rw [h]
  · exact min_le_left _ _
  · exact min_le_right _ _

theorem sum_step_le (hM : 0 < M) (V : ℕ → ℝ) (hV : ∀ b, 0 ≤ V b) :
    (M : ℝ) * ∑ y : ZMod P, V (arc M y) ≤ (P + M) * ∑ b ∈ range M, V b := by
  rw [sum_step M hM, mul_sum, mul_sum]
  refine sum_le_sum fun b hb => ?_
  have := (cnt_bounds (P := P) M hM b (mem_range.mp hb)).2
  have h' : (cnt (P := P) M b : ℝ) * M ≤ P + M := by exact_mod_cast this
  nlinarith [hV b]

theorem le_sum_step (hM : 0 < M) (V : ℕ → ℝ) (hV : ∀ b, 0 ≤ V b) :
    (P - M : ℝ) * ∑ b ∈ range M, V b ≤ (M : ℝ) * ∑ y : ZMod P, V (arc M y) := by
  rw [sum_step M hM, mul_sum, mul_sum]
  refine sum_le_sum fun b hb => ?_
  have := (cnt_bounds (P := P) M hM b (mem_range.mp hb)).1
  have h' : (P : ℝ) ≤ cnt (P := P) M b * M + M := by exact_mod_cast this
  nlinarith [hV b]

end SS.Fast.Filter

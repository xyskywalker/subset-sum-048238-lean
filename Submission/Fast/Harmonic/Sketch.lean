import Submission.Fast.Harmonic.Score
import Submission.Fast.Harmonic.Cert
import Submission.Fast.Prob.Tape
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# Harmonic Sketch: Quantized Recurrence, Hoeffding Concentration, and Sparsity (`Harmonic/Sketch.lean`)

Formalizes Liu §3.2 ("Sampling harmonics once for the whole grid") with concrete integer
quantized weights `wJ F j` computed by the exact 1-step recurrence (zero rational GCDs!):
1. `wJ_err`: `0 ≤ 2^F |r_j(α/4)| - wJ F j ≤ j` for all `j ≥ 1`, and `|r_j(α/4)| ≥ 1 / (16 j^2)`.
2. `wJ_tv_le`: `L^1` total-variation distance between quantized law `wJ F j / wJ_tot F n` and
   exact harmonic law `|r_j| / ∑|r_i|` is `≤ 64 n^2 / 2^F`, giving quantization bias
   `|HqVal - HsVal| ≤ C(n, s) · s · (64 n^2 / 2^F)` (negligible vs `n^{-6} √V_s` at `F = ⌊11n/5⌋`).
3. `RsNat n s`: exact integer sample count `⌈n^{30} C(n, s) / vLoR3^s⌉`, satisfying
   `A_s^2 / RsNat n s ≤ n^{-30} V_s` and sparsity `∑_{s ≤ ⌊dpR3 n⌋} RsNat n s ≤ 2^{(TR3 - 0.01) n}`.
4. `hoeffding_iid_complex` & `iid_sq_mean_le`: self-contained complex Hoeffding tail bound
   `≤ 4 exp(-R ε^2 / (32 M^2))` and exact second-moment bound `≤ ‖μ‖^2 + M^2 / R` on `SS.Prob.Prog`.
-/

open Real Complex Finset Filter SS.Prob SS.Prob.Prog
open scoped Topology

namespace SS.Fast.Harmonic

/-! ## 1. Alternating Sign, Lower Bound, and Quantized Integer Recurrence for `rSeq (αR3 / 4)` -/

/-- Exact sign identity for `rSeq (αR3 / 4)`: `r_j` strictly alternates with `(-1)^(j + 1) r_j > 0`
for all `j ≥ 1`. -/
theorem rSeq_alpha4_pos_abs : ∀ j ≥ 1,
    0 < |rSeq (αR3 / 4) j| ∧ (-1 : ℝ) ^ (j + 1) * rSeq (αR3 / 4) j = |rSeq (αR3 / 4) j| := by
  have hb0 : 0 < αR3 / 4 := by unfold αR3; norm_num
  have hb1 : αR3 / 4 < 1 := by unfold αR3; norm_num
  intro j hj
  induction j with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero =>
      have hr1 : rSeq (αR3 / 4) 1 = (αR3 / 4) / (αR3 / 4 + 1) := by
        simp [rSeq]
      have hpos : 0 < rSeq (αR3 / 4) 1 := by rw [hr1]; positivity
      refine ⟨by rw [abs_of_pos hpos]; exact hpos, ?_⟩
      rw [abs_of_pos hpos]; norm_num
    | succ k =>
      obtain ⟨hpos_prev, hsign_prev⟩ := ih (by omega)
      have hrec : rSeq (αR3 / 4) (k + 2) =
          rSeq (αR3 / 4) (k + 1) * ((αR3 / 4 - ((k + 1 : ℕ) : ℝ)) / (αR3 / 4 + ((k + 2 : ℕ) : ℝ))) := by
        simp only [rSeq]; push_cast; ring
      have hnum_neg : αR3 / 4 - ((k + 1 : ℕ) : ℝ) < 0 := by
        have : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ k + 1 by omega)
        linarith
      have hden_pos : 0 < αR3 / 4 + ((k + 2 : ℕ) : ℝ) := by positivity
      have hratio_neg : (αR3 / 4 - ((k + 1 : ℕ) : ℝ)) / (αR3 / 4 + ((k + 2 : ℕ) : ℝ)) < 0 :=
        div_neg_of_neg_of_pos hnum_neg hden_pos
      have habs_eq : |rSeq (αR3 / 4) (k + 2)| =
          |rSeq (αR3 / 4) (k + 1)| * ((((k + 1 : ℕ) : ℝ) - αR3 / 4) / (αR3 / 4 + ((k + 2 : ℕ) : ℝ))) := by
        rw [hrec, abs_mul, abs_of_neg hratio_neg]; ring
      refine ⟨by rw [habs_eq]; exact mul_pos hpos_prev (div_pos (by linarith) hden_pos), ?_⟩
      rw [habs_eq, hrec, ← hsign_prev]
      rw [show (-1 : ℝ) ^ (k + 2 + 1) = -((-1 : ℝ) ^ (k + 1 + 1)) by rw [pow_succ]; ring]
      ring

/-- Exact magnitude recurrence for `j ≥ 1`:
`|r_{j+1}| = |r_j| · (4000 j - 323) / (4000 (j + 1) + 323)`. -/
theorem abs_rSeq_alpha4_step (j : ℕ) (hj : 1 ≤ j) :
    |rSeq (αR3 / 4) (j + 1)| =
      |rSeq (αR3 / 4) j| * ((4000 * (j : ℝ) - 323) / (4000 * ((j + 1 : ℕ) : ℝ) + 323)) := by
  have hrec : rSeq (αR3 / 4) (j + 1) =
      rSeq (αR3 / 4) j * ((αR3 / 4 - (j : ℝ)) / (αR3 / 4 + ((j + 1 : ℕ) : ℝ))) := by
    cases j with
    | zero => omega
    | succ k => simp only [rSeq]; push_cast; ring
  have hrat : (αR3 / 4 - (j : ℝ)) / (αR3 / 4 + ((j + 1 : ℕ) : ℝ)) =
      -((4000 * (j : ℝ) - 323) / (4000 * ((j + 1 : ℕ) : ℝ) + 323)) := by
    unfold αR3; field_simp; ring
  have hpos : 0 < (4000 * (j : ℝ) - 323) / (4000 * ((j + 1 : ℕ) : ℝ) + 323) := by
    have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast hj
    exact div_pos (by linarith) (by positivity)
  rw [hrec, hrat, abs_mul, abs_neg, abs_of_pos hpos]

/-- Polynomial lower bound `1 / (16 j^2) ≤ |rSeq (αR3 / 4) j|` for all `j ≥ 1`
(2-line induction from `(j + 1)^2 |r_{j+1}| ≥ j^2 |r_j|`). -/
theorem abs_rSeq_alpha4_ge : ∀ j : ℕ, 1 ≤ j → 1 / (16 * (j : ℝ) ^ 2) ≤ |rSeq (αR3 / 4) j| := by
  have hmono : ∀ j : ℕ, 1 ≤ j →
      (j : ℝ) ^ 2 * |rSeq (αR3 / 4) j| ≤ ((j + 1 : ℕ) : ℝ) ^ 2 * |rSeq (αR3 / 4) (j + 1)| := by
    intro j hj
    rw [abs_rSeq_alpha4_step j hj]
    have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast hj
    have hden : 0 < 4000 * ((j + 1 : ℕ) : ℝ) + 323 := by positivity
    have hineq : (j : ℝ) ^ 2 * (4000 * ((j + 1 : ℕ) : ℝ) + 323) ≤
        ((j + 1 : ℕ) : ℝ) ^ 2 * (4000 * (j : ℝ) - 323) := by
      push_cast; nlinarith
    have hdiv : (j : ℝ) ^ 2 ≤ ((j + 1 : ℕ) : ℝ) ^ 2 * ((4000 * (j : ℝ) - 323) / (4000 * ((j + 1 : ℕ) : ℝ) + 323)) := by
      rw [← mul_div_assoc, le_div_iff₀ hden]; exact hineq
    have hmul := mul_le_mul_of_nonneg_right hdiv (abs_nonneg (rSeq (αR3 / 4) j))
    linarith [show ((j + 1 : ℕ) : ℝ) ^ 2 * ((4000 * (j : ℝ) - 323) / (4000 * ((j + 1 : ℕ) : ℝ) + 323)) *
      |rSeq (αR3 / 4) j| = ((j + 1 : ℕ) : ℝ) ^ 2 * (|rSeq (αR3 / 4) j| *
      ((4000 * (j : ℝ) - 323) / (4000 * ((j + 1 : ℕ) : ℝ) + 323))) by ring]
  have hge1 : ∀ j : ℕ, 1 ≤ j → (1 : ℝ) / 16 ≤ (j : ℝ) ^ 2 * |rSeq (αR3 / 4) j| := by
    intro j hj
    induction j with
    | zero => omega
    | succ m ih =>
      cases m with
      | zero =>
        have hr1 : rSeq (αR3 / 4) 1 = 323 / 4323 := by simp [rSeq, αR3]; norm_num
        rw [hr1, abs_of_pos (by norm_num)]; norm_num
      | succ k =>
        exact (ih (by omega)).trans (hmono (k + 1) (by omega))
  intro j hj
  have hj2 : (0 : ℝ) < (j : ℝ) ^ 2 := by positivity
  rw [div_le_iff₀ (by positivity)]
  linarith [hge1 j hj]

/-- Concrete Word-RAM integer weight recurrence approximating `2^F * |rSeq (αR3 / 4) j|`. -/
def wJ (F : ℕ) : ℕ → ℕ
  | 0 => 0
  | 1 => 2 ^ F * 323 / 4323
  | j + 2 => wJ F (j + 1) * (4000 * (j + 1) - 323) / (4000 * (j + 2) + 323)

/-- 4-line induction: `0 ≤ 2^F |r_j(α/4)| - wJ F j ≤ j` for all `j ≥ 1`. -/
theorem wJ_err (F : ℕ) : ∀ j ≥ 1,
    0 ≤ (2 : ℝ) ^ F * |rSeq (αR3 / 4) j| - (wJ F j : ℝ) ∧
    (2 : ℝ) ^ F * |rSeq (αR3 / 4) j| - (wJ F j : ℝ) ≤ (j : ℝ) := by
  intro j hj
  induction j with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero =>
      have hr1 : |rSeq (αR3 / 4) 1| = 323 / 4323 := by
        have : rSeq (αR3 / 4) 1 = 323 / 4323 := by simp [rSeq, αR3]; norm_num
        rw [this, abs_of_pos (by norm_num)]
      rw [hr1]; simp only [wJ]
      have hdm := (Nat.div_add_mod (2 ^ F * 323) 4323).symm
      have hml := Nat.mod_lt (2 ^ F * 323) (by norm_num : 0 < 4323)
      have hcast : (2 : ℝ) ^ F * 323 = 4323 * ((2 ^ F * 323 / 4323 : ℕ) : ℝ) + ((2 ^ F * 323 % 4323 : ℕ) : ℝ) := by
        exact_mod_cast hdm
      have hmlR : ((2 ^ F * 323 % 4323 : ℕ) : ℝ) < 4323 := by exact_mod_cast hml
      constructor <;> linarith [show (2 : ℝ) ^ F * (323 / 4323) - ((2 ^ F * 323 / 4323 : ℕ) : ℝ) =
        ((2 ^ F * 323 % 4323 : ℕ) : ℝ) / 4323 by linarith,
        show (0 : ℝ) ≤ ((2 ^ F * 323 % 4323 : ℕ) : ℝ) / 4323 by positivity,
        show ((2 ^ F * 323 % 4323 : ℕ) : ℝ) / 4323 ≤ 1 by rw [div_le_one (by norm_num)]; linarith]
    | succ k =>
      obtain ⟨hlo, hhi⟩ := ih (by omega)
      rw [abs_rSeq_alpha4_step (k + 1) (by omega)]
      set num : ℕ := 4000 * (k + 1) - 323
      set den : ℕ := 4000 * (k + 2) + 323
      have hnum_cast : (num : ℝ) = 4000 * ((k + 1 : ℕ) : ℝ) - 323 := by
        dsimp only [num]; rw [Nat.cast_sub (by omega)]; push_cast; ring
      have hden_cast : (den : ℝ) = 4000 * ((k + 2 : ℕ) : ℝ) + 323 := by
        dsimp only [den]; push_cast; ring
      have hq_pos : 0 < (num : ℝ) / (den : ℝ) := by
        have : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ k + 1 by omega)
        rw [hnum_cast, hden_cast]; exact div_pos (by linarith) (by positivity)
      have hq_lt1 : (num : ℝ) / (den : ℝ) < 1 := by
        rw [div_lt_one (by positivity)]
        have : num < den := by omega
        exact_mod_cast this
      have hden_posN : 0 < den := Nat.add_pos_right _ (by norm_num)
      have hden_pos : 0 < (den : ℝ) := by exact_mod_cast hden_posN
      have hdm := (Nat.div_add_mod (wJ F (k + 1) * num) den).symm
      have hml := Nat.mod_lt (wJ F (k + 1) * num) hden_posN
      have hcast : (wJ F (k + 1) : ℝ) * (num : ℝ) =
          (den : ℝ) * ((wJ F (k + 2) : ℕ) : ℝ) + ((wJ F (k + 1) * num % den : ℕ) : ℝ) := by
        exact_mod_cast hdm
      have hfl_ge0 : 0 ≤ (wJ F (k + 1) : ℝ) * ((num : ℝ) / (den : ℝ)) - (wJ F (k + 2) : ℝ) := by
        have : (wJ F (k + 1) : ℝ) * ((num : ℝ) / (den : ℝ)) - (wJ F (k + 2) : ℝ) =
            ((wJ F (k + 1) * num % den : ℕ) : ℝ) / (den : ℝ) := by
          field_simp [hden_pos.ne']; linarith
        rw [this]; exact div_nonneg (Nat.cast_nonneg _) hden_pos.le
      have hfl_le1 : (wJ F (k + 1) : ℝ) * ((num : ℝ) / (den : ℝ)) - (wJ F (k + 2) : ℝ) ≤ 1 := by
        have : (wJ F (k + 1) : ℝ) * ((num : ℝ) / (den : ℝ)) - (wJ F (k + 2) : ℝ) =
            ((wJ F (k + 1) * num % den : ℕ) : ℝ) / (den : ℝ) := by
          field_simp [hden_pos.ne']; linarith
        rw [this, div_le_one hden_pos]
        exact_mod_cast hml.le
      have hsplit : (2 : ℝ) ^ F * (|rSeq (αR3 / 4) (k + 1)| * ((num : ℝ) / (den : ℝ))) - (wJ F (k + 2) : ℝ) =
          ((num : ℝ) / (den : ℝ)) * ((2 : ℝ) ^ F * |rSeq (αR3 / 4) (k + 1)| - (wJ F (k + 1) : ℝ)) +
          ((wJ F (k + 1) : ℝ) * ((num : ℝ) / (den : ℝ)) - (wJ F (k + 2) : ℝ)) := by ring
      rw [← hnum_cast, ← hden_cast, hsplit]
      constructor
      · exact add_nonneg (mul_nonneg hq_pos.le hlo) hfl_ge0
      · have h1 : ((num : ℝ) / (den : ℝ)) * ((2 : ℝ) ^ F * |rSeq (αR3 / 4) (k + 1)| - (wJ F (k + 1) : ℝ)) ≤
            1 * ((k + 1 : ℕ) : ℝ) :=
          mul_le_mul hq_lt1.le hhi hlo (by norm_num)
        push_cast at h1 ⊢; linarith

/-- Sum of quantized weights `∑_{j=1}^n wJ F j`. -/
def wJ_tot (F n : ℕ) : ℕ := ∑ j ∈ Icc 1 n, wJ F j

/-- `L^1` total-variation bound between the quantized integer law `wJ F j / wJ_tot F n` and
the exact harmonic law `|r_j| / ∑|r_i|`: `≤ 64 n^2 / 2^F`. -/
theorem wJ_tv_le {F n : ℕ} (hn : 1 ≤ n) (hF : 64 * n ^ 2 ≤ 2 ^ F) :
    0 < wJ_tot F n ∧
    ∑ j ∈ Icc 1 n, |((wJ F j : ℝ) / (wJ_tot F n : ℝ)) -
      |rSeq (αR3 / 4) j| / (∑ i ∈ Icc 1 n, |rSeq (αR3 / 4) i|)| ≤
      64 * (n : ℝ) ^ 2 / 2 ^ F := by
  set S : ℝ := ∑ i ∈ Icc 1 n, |rSeq (αR3 / 4) i|
  have hS_ge : (1 : ℝ) / 16 ≤ S := by
    have h1 := single_le_sum (f := fun i => |rSeq (αR3 / 4) i|) (fun _ _ => abs_nonneg _)
      (mem_Icc.mpr ⟨le_rfl, hn⟩)
    have hr1 : (1 : ℝ) / 16 ≤ |rSeq (αR3 / 4) 1| := by
      have := abs_rSeq_alpha4_ge 1 le_rfl; norm_num at this; exact this
    exact hr1.trans h1
  have hS_pos : 0 < S := lt_of_lt_of_le (by norm_num) hS_ge
  have htot_err : 0 ≤ (2 : ℝ) ^ F * S - (wJ_tot F n : ℝ) ∧
      (2 : ℝ) ^ F * S - (wJ_tot F n : ℝ) ≤ (n : ℝ) ^ 2 := by
    have hdiff : (2 : ℝ) ^ F * S - (wJ_tot F n : ℝ) =
        ∑ j ∈ Icc 1 n, ((2 : ℝ) ^ F * |rSeq (αR3 / 4) j| - (wJ F j : ℝ)) := by
      unfold wJ_tot; dsimp only [S]; rw [mul_sum, Nat.cast_sum, ← sum_sub_distrib]
    rw [hdiff]
    constructor
    · exact sum_nonneg fun j hj => (wJ_err F j (mem_Icc.mp hj).1).1
    · calc ∑ j ∈ Icc 1 n, ((2 : ℝ) ^ F * |rSeq (αR3 / 4) j| - (wJ F j : ℝ))
          ≤ ∑ j ∈ Icc 1 n, (j : ℝ) := sum_le_sum fun j hj => (wJ_err F j (mem_Icc.mp hj).1).2
        _ ≤ ∑ _j ∈ Icc 1 n, (n : ℝ) := sum_le_sum fun j hj => by exact_mod_cast (mem_Icc.mp hj).2
        _ = (n : ℝ) ^ 2 := by rw [sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, sq]
  have h2F_ge : 64 * (n : ℝ) ^ 2 ≤ (2 : ℝ) ^ F := by exact_mod_cast hF
  have hW_ge : (2 : ℝ) ^ F / 32 ≤ (wJ_tot F n : ℝ) := by
    have : (n : ℝ) ^ 2 ≤ (2 : ℝ) ^ F / 64 := by linarith
    have : (2 : ℝ) ^ F / 16 ≤ (2 : ℝ) ^ F * S := by
      have := mul_le_mul_of_nonneg_left hS_ge (by positivity : (0 : ℝ) ≤ 2 ^ F); linarith
    linarith [htot_err.2]
  have hW_posR : 0 < (wJ_tot F n : ℝ) := lt_of_lt_of_le (by positivity) hW_ge
  have hW_posN : 0 < wJ_tot F n := by exact_mod_cast hW_posR
  refine ⟨hW_posN, ?_⟩
  have hterm : ∀ j ∈ Icc 1 n,
      |((wJ F j : ℝ) / (wJ_tot F n : ℝ)) - |rSeq (αR3 / 4) j| / S| ≤
        ((n : ℝ) * S + |rSeq (αR3 / 4) j| * (n : ℝ) ^ 2) / ((wJ_tot F n : ℝ) * S) := by
    intro j hj
    have h1 := wJ_err F j (mem_Icc.mp hj).1
    have hj_le : (j : ℝ) ≤ n := by exact_mod_cast (mem_Icc.mp hj).2
    have heq : ((wJ F j : ℝ) / (wJ_tot F n : ℝ)) - |rSeq (αR3 / 4) j| / S =
        (((wJ F j : ℝ) - (2 : ℝ) ^ F * |rSeq (αR3 / 4) j|) * S +
         |rSeq (αR3 / 4) j| * ((2 : ℝ) ^ F * S - (wJ_tot F n : ℝ))) / ((wJ_tot F n : ℝ) * S) := by
      field_simp [hW_posR.ne', hS_pos.ne']; ring
    rw [heq, abs_div, abs_of_pos (mul_pos hW_posR hS_pos)]
    refine div_le_div_of_nonneg_right ?_ (mul_pos hW_posR hS_pos).le
    calc _ ≤ |((wJ F j : ℝ) - (2 : ℝ) ^ F * |rSeq (αR3 / 4) j|) * S| +
            abs (|rSeq (αR3 / 4) j| * ((2 : ℝ) ^ F * S - (wJ_tot F n : ℝ))) := abs_add_le _ _
      _ = |(2 : ℝ) ^ F * |rSeq (αR3 / 4) j| - (wJ F j : ℝ)| * S +
            |rSeq (αR3 / 4) j| * |(2 : ℝ) ^ F * S - (wJ_tot F n : ℝ)| := by
          rw [abs_mul, abs_mul, abs_sub_comm, abs_of_pos hS_pos, abs_abs]
      _ ≤ (n : ℝ) * S + |rSeq (αR3 / 4) j| * (n : ℝ) ^ 2 := by
          refine add_le_add ?_ ?_
          · rw [abs_of_nonneg h1.1]; exact mul_le_mul_of_nonneg_right (h1.2.trans hj_le) hS_pos.le
          · rw [abs_of_nonneg htot_err.1]; exact mul_le_mul_of_nonneg_left htot_err.2 (abs_nonneg _)
  calc ∑ j ∈ Icc 1 n, |((wJ F j : ℝ) / (wJ_tot F n : ℝ)) - |rSeq (αR3 / 4) j| / S|
      ≤ ∑ j ∈ Icc 1 n, (((n : ℝ) * S + |rSeq (αR3 / 4) j| * (n : ℝ) ^ 2) / ((wJ_tot F n : ℝ) * S)) :=
        sum_le_sum hterm
    _ = ((∑ _j ∈ Icc 1 n, (n : ℝ) * S) + (∑ j ∈ Icc 1 n, |rSeq (αR3 / 4) j|) * (n : ℝ) ^ 2) /
          ((wJ_tot F n : ℝ) * S) := by
        rw [← sum_div, sum_add_distrib, sum_mul]
    _ = (2 * (n : ℝ) ^ 2 * S) / ((wJ_tot F n : ℝ) * S) := by
        rw [sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]; dsimp only [S]; ring
    _ = 2 * (n : ℝ) ^ 2 / (wJ_tot F n : ℝ) := by field_simp [hS_pos.ne', hW_posR.ne']
    _ ≤ 2 * (n : ℝ) ^ 2 / ((2 : ℝ) ^ F / 32) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hW_ge
    _ = 64 * (n : ℝ) ^ 2 / 2 ^ F := by ring

/-! ## 2. Quantized Expectation `HqVal` and Bias Bound vs `HsVal` -/

/-- Quantized single-coordinate cosine sum (angle `x` in cycles, corresponding to `cFun n (2π x)`). -/
noncomputable def cFunQ (n F : ℕ) (x : ℝ) : ℝ :=
  (LcFun n / (wJ_tot F n : ℝ)) *
    ∑ j ∈ Icc 1 n, ((wJ F j : ℝ) * (-1 : ℝ) ^ (j + 1)) * Real.cos (2 * π * (j : ℝ) * x)

/-- Quantized harmonic sketch expectation `HqVal` (exact expectation under the integer law `wJ`). -/
noncomputable def HqVal (n F P : ℕ) (w : Fin n → ℤ) (k : ℕ) (φ : Fin n → ZMod (Qmod n)) (s : ℕ) : ℝ :=
  ∑ I ∈ (univ : Finset (Fin n)).powersetCard s,
    ∏ i ∈ I, cFunQ n F (((φ i).val : ℝ) / (Qmod n : ℝ) + ((k : ℝ) * (w i : ℝ)) / (P : ℝ))

private lemma sum_Icc_one_eq_sum_range (n : ℕ) (f : ℕ → ℝ) :
    ∑ j ∈ Icc 1 n, f j = ∑ j ∈ range n, f (j + 1) := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ, ← ih]
    have h1 : Icc 1 (m + 1) = insert (m + 1) (Icc 1 m) := by
      ext x; simp only [mem_Icc, mem_insert]; omega
    rw [h1, sum_insert (by simp), add_comm]

theorem LcFun_le_one (n : ℕ) : LcFun n ≤ 1 := by
  have h1 : LcFun n = (1 / (1 + epsR n)) * (2 * ∑ j ∈ range n, |rSeq (αR3 / 4) (j + 1)|) := by
    unfold LcFun rHs; ring
  have hsum_le : ∑ j ∈ range n, |rSeq (αR3 / 4) (j + 1)| ≤ ∑' j : ℕ, |rSeq (αR3 / 4) (j + 1)| := by
    have hsum : Summable (fun j : ℕ => |rSeq (αR3 / 4) (j + 1)|) :=
      (summable_rSeq (by unfold αR3; norm_num) (by unfold αR3; norm_num)).abs.comp_injective Nat.succ_injective
    exact hsum.sum_le_tsum (range n) (fun _ _ => abs_nonneg _)
  have htsum : 2 * ∑' j : ℕ, |rSeq (αR3 / 4) (j + 1)| = 1 := by
    have h := two_mul_tsum_abs_rSeq (a := αR3 / 2) (by unfold αR3; norm_num) (by unfold αR3; norm_num)
    simpa [show αR3 / 2 / 2 = αR3 / 4 by ring] using h
  have h2le : 2 * ∑ j ∈ range n, |rSeq (αR3 / 4) (j + 1)| ≤ 1 := by linarith
  have he1 : 1 ≤ 1 + epsR n := by linarith [epsR_pos n]
  rw [h1, one_div]
  calc (1 + epsR n)⁻¹ * (2 * ∑ j ∈ range n, |rSeq (αR3 / 4) (j + 1)|)
      ≤ 1 * 1 := mul_le_mul (inv_le_one_of_one_le₀ he1) h2le (by positivity) zero_le_one
    _ = 1 := one_mul 1

theorem abs_cFunQ_le_one {n F : ℕ} (hW : 0 < wJ_tot F n) (x : ℝ) : |cFunQ n F x| ≤ 1 := by
  unfold cFunQ
  have hLc_nn : 0 ≤ LcFun n := LcFun_nonneg n
  have hW_pos : 0 < (wJ_tot F n : ℝ) := by exact_mod_cast hW
  rw [abs_mul, abs_of_nonneg (div_nonneg hLc_nn hW_pos.le)]
  have hsum : |∑ j ∈ Icc 1 n, ((wJ F j : ℝ) * (-1 : ℝ) ^ (j + 1)) * Real.cos (2 * π * (j : ℝ) * x)| ≤
      (wJ_tot F n : ℝ) := by
    calc _ ≤ ∑ j ∈ Icc 1 n, |((wJ F j : ℝ) * (-1 : ℝ) ^ (j + 1)) * Real.cos (2 * π * (j : ℝ) * x)| :=
          abs_sum_le_sum_abs _ _
      _ ≤ ∑ j ∈ Icc 1 n, (wJ F j : ℝ) := by
          refine sum_le_sum fun j _ => ?_
          rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _), abs_pow, abs_neg, abs_one, one_pow, mul_one]
          exact mul_le_of_le_one_right (Nat.cast_nonneg _) (Real.abs_cos_le_one _)
      _ = (wJ_tot F n : ℝ) := by unfold wJ_tot; rw [Nat.cast_sum]
  calc (LcFun n / (wJ_tot F n : ℝ)) * _
      ≤ (LcFun n / (wJ_tot F n : ℝ)) * (wJ_tot F n : ℝ) := mul_le_mul_of_nonneg_left hsum (div_nonneg hLc_nn hW_pos.le)
    _ = LcFun n := div_mul_cancel₀ _ hW_pos.ne'
    _ ≤ 1 := LcFun_le_one n

theorem abs_cFunQ_sub_cFun_le {n F : ℕ} (hn : 1 ≤ n) (hF : 64 * n ^ 2 ≤ 2 ^ F) (x : ℝ) :
    |cFunQ n F x - cFun n (2 * π * x)| ≤ 64 * (n : ℝ) ^ 2 / 2 ^ F := by
  obtain ⟨hW_pos, htv⟩ := wJ_tv_le hn hF
  set S : ℝ := ∑ i ∈ Icc 1 n, |rSeq (αR3 / 4) i|
  have hS_pos : 0 < S := by
    have h1 := single_le_sum (f := fun i => |rSeq (αR3 / 4) i|) (fun _ _ => abs_nonneg _) (mem_Icc.mpr ⟨le_rfl, hn⟩)
    exact lt_of_lt_of_le (rSeq_alpha4_pos_abs 1 le_rfl).1 h1
  have hLc_eq : LcFun n = (2 / (1 + epsR n)) * S := by
    unfold LcFun rHs; dsimp only [S]; rw [sum_Icc_one_eq_sum_range]
  have hcFun_eq : cFun n (2 * π * x) =
      LcFun n * ∑ j ∈ Icc 1 n, (|rSeq (αR3 / 4) j| / S) * (-1 : ℝ) ^ (j + 1) * Real.cos (2 * π * (j : ℝ) * x) := by
    unfold cFun rHs
    rw [hLc_eq, sum_Icc_one_eq_sum_range, mul_sum, mul_sum]
    refine sum_congr rfl fun j _ => ?_
    have hsgn := (rSeq_alpha4_pos_abs (j + 1) (by omega)).2
    have hr_eq : rSeq (αR3 / 4) (j + 1) = (-1 : ℝ) ^ (j + 1 + 1) * |rSeq (αR3 / 4) (j + 1)| := by
      rw [← hsgn, ← mul_assoc, ← pow_add, show j + 1 + 1 + (j + 1 + 1) = 2 * (j + 2) by ring, pow_mul]
      norm_num
    conv_lhs => rw [hr_eq]
    rw [show ((j + 1 : ℕ) : ℝ) * (2 * π * x) = 2 * π * ((j + 1 : ℕ) : ℝ) * x by ring]
    field_simp [hS_pos.ne']
  have hcFunQ_eq : cFunQ n F x =
      LcFun n * ∑ j ∈ Icc 1 n, ((wJ F j : ℝ) / (wJ_tot F n : ℝ)) * (-1 : ℝ) ^ (j + 1) * Real.cos (2 * π * (j : ℝ) * x) := by
    unfold cFunQ; rw [div_eq_mul_inv, mul_assoc, mul_sum]; congr 1; refine sum_congr rfl fun j _ => ?_; ring
  rw [hcFunQ_eq, hcFun_eq, ← mul_sub, ← sum_sub_distrib, abs_mul, abs_of_nonneg (LcFun_nonneg n)]
  have hsum_le : |∑ j ∈ Icc 1 n, (((wJ F j : ℝ) / (wJ_tot F n : ℝ)) * (-1 : ℝ) ^ (j + 1) * Real.cos (2 * π * (j : ℝ) * x) -
      |rSeq (αR3 / 4) j| / S * (-1 : ℝ) ^ (j + 1) * Real.cos (2 * π * (j : ℝ) * x))| ≤
      ∑ j ∈ Icc 1 n, |((wJ F j : ℝ) / (wJ_tot F n : ℝ)) - |rSeq (αR3 / 4) j| / S| := by
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_)
    have hfac : ((wJ F j : ℝ) / (wJ_tot F n : ℝ)) * (-1 : ℝ) ^ (j + 1) * Real.cos (2 * π * (j : ℝ) * x) -
        |rSeq (αR3 / 4) j| / S * (-1 : ℝ) ^ (j + 1) * Real.cos (2 * π * (j : ℝ) * x) =
        (((wJ F j : ℝ) / (wJ_tot F n : ℝ)) - |rSeq (αR3 / 4) j| / S) *
          ((-1 : ℝ) ^ (j + 1) * Real.cos (2 * π * (j : ℝ) * x)) := by ring
    rw [hfac, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
  calc LcFun n * _ ≤ 1 * (64 * (n : ℝ) ^ 2 / 2 ^ F) :=
        mul_le_mul (LcFun_le_one n) (hsum_le.trans htv) (abs_nonneg _) zero_le_one
    _ = 64 * (n : ℝ) ^ 2 / 2 ^ F := one_mul _

/-- Telescoping product difference when all factors have `|·| ≤ 1`. -/
private lemma abs_prod_sub_prod_le {ι : Type*} [DecidableEq ι] (I : Finset ι) (a b : ι → ℝ)
    (ha : ∀ i ∈ I, |a i| ≤ 1) (hb : ∀ i ∈ I, |b i| ≤ 1) :
    |∏ i ∈ I, a i - ∏ i ∈ I, b i| ≤ ∑ i ∈ I, |a i - b i| := by
  induction I using Finset.induction with
  | empty => simp
  | @insert x s hx ih =>
    rw [prod_insert hx, prod_insert hx, sum_insert hx]
    have hsplit : a x * ∏ i ∈ s, a i - b x * ∏ i ∈ s, b i =
        (a x - b x) * ∏ i ∈ s, a i + b x * (∏ i ∈ s, a i - ∏ i ∈ s, b i) := by ring
    rw [hsplit]
    have hpa : |∏ i ∈ s, a i| ≤ 1 := by
      have haux : ∀ (t : Finset ι), (∀ i ∈ t, |a i| ≤ 1) → |∏ i ∈ t, a i| ≤ 1 := by
        intro t ht
        induction t using Finset.induction with
        | empty => simp
        | @insert y u hy ihu =>
          rw [prod_insert hy, abs_mul]
          have hy1 : |a y| ≤ 1 := ht y (mem_insert_self _ _)
          have hu1 : |∏ i ∈ u, a i| ≤ 1 := ihu fun i hi => ht i (mem_insert_of_mem hi)
          exact (mul_le_mul hy1 hu1 (abs_nonneg _) zero_le_one).trans (by norm_num)
      exact haux s (fun i hi => ha i (mem_insert_of_mem hi))
    have hih := ih (fun i hi => ha i (mem_insert_of_mem hi)) (fun i hi => hb i (mem_insert_of_mem hi))
    calc _ ≤ |(a x - b x) * ∏ i ∈ s, a i| + |b x * (∏ i ∈ s, a i - ∏ i ∈ s, b i)| := abs_add_le _ _
      _ = |a x - b x| * |∏ i ∈ s, a i| + |b x| * |∏ i ∈ s, a i - ∏ i ∈ s, b i| := by rw [abs_mul, abs_mul]
      _ ≤ |a x - b x| * 1 + 1 * ∑ i ∈ s, |a i - b i| :=
          add_le_add (mul_le_mul_of_nonneg_left hpa (abs_nonneg _))
            (mul_le_mul (hb x (mem_insert_self _ _)) hih (abs_nonneg _) zero_le_one)
      _ = |a x - b x| + ∑ i ∈ s, |a i - b i| := by ring

/-- **Quantization Bias Bound**:
`|HqVal - HsVal| ≤ C(n, s) · s · (64 n^2 / 2^F)`. -/
theorem abs_HqVal_sub_HsVal_le {n F P : ℕ} (hn : 1 ≤ n) (hF : 64 * n ^ 2 ≤ 2 ^ F)
    (w : Fin n → ℤ) (k : ℕ) (φ : Fin n → ZMod (Qmod n)) (s : ℕ) :
    |HqVal n F P w k φ s - HsVal n P w k φ s| ≤
      (n.choose s : ℝ) * (s : ℝ) * (64 * (n : ℝ) ^ 2 / 2 ^ F) := by
  have hW : 0 < wJ_tot F n := (wJ_tv_le hn hF).1
  unfold HqVal HsVal xAngle
  rw [← sum_sub_distrib]
  calc _ ≤ ∑ I ∈ (univ : Finset (Fin n)).powersetCard s,
        |∏ i ∈ I, cFunQ n F (((φ i).val : ℝ) / (Qmod n : ℝ) + ((k : ℝ) * (w i : ℝ)) / (P : ℝ)) -
         ∏ i ∈ I, cFun n (2 * π * (((φ i).val : ℝ) / (Qmod n : ℝ) + ((k : ℝ) * (w i : ℝ)) / (P : ℝ)))| :=
        abs_sum_le_sum_abs _ _
    _ ≤ ∑ I ∈ (univ : Finset (Fin n)).powersetCard s, ((s : ℝ) * (64 * (n : ℝ) ^ 2 / 2 ^ F)) := by
        refine sum_le_sum fun I hI => ?_
        have hcard := (mem_powersetCard.mp hI).2
        have hprod := abs_prod_sub_prod_le I
          (fun i => cFunQ n F (((φ i).val : ℝ) / (Qmod n : ℝ) + ((k : ℝ) * (w i : ℝ)) / (P : ℝ)))
          (fun i => cFun n (2 * π * (((φ i).val : ℝ) / (Qmod n : ℝ) + ((k : ℝ) * (w i : ℝ)) / (P : ℝ))))
          (fun i _ => abs_cFunQ_le_one hW _)
          (fun i _ => (abs_cFun_le n _).trans ((div_le_one (by linarith [epsR_pos n])).mpr (by linarith [epsR_pos n])))
        refine hprod.trans ?_
        calc ∑ i ∈ I, _ ≤ ∑ _i ∈ I, (64 * (n : ℝ) ^ 2 / 2 ^ F) :=
              sum_le_sum fun i _ => abs_cFunQ_sub_cFun_le hn hF _
          _ = (s : ℝ) * (64 * (n : ℝ) ^ 2 / 2 ^ F) := by rw [sum_const, hcard, nsmul_eq_mul]
    _ = (n.choose s : ℝ) * (s : ℝ) * (64 * (n : ℝ) ^ 2 / 2 ^ F) := by
        rw [sum_const, card_powersetCard, card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

/-! ## 3. Sample Count `RsNat n s` and Sketch Sparsity (`eq:sparse`) -/

/-- Exact coefficient norm `A_s = C(n, s) L_c^s`. -/
noncomputable def AsFun (n s : ℕ) : ℝ := (n.choose s : ℝ) * (LcFun n) ^ s

/-- Exact Word-RAM integer sample count `R_s = ⌈n^30 · C(n, s) / vLoR3^s⌉` (`vLoR3 = 137 / 10000`). -/
def RsNat (n s : ℕ) : ℕ :=
  (n.choose s * n ^ 30 * 10000 ^ s + 137 ^ s - 1) / 137 ^ s

theorem RsNat_pos {n s : ℕ} (hn : 1 ≤ n) (hs : s ≤ n) : 1 ≤ RsNat n s := by
  unfold RsNat
  have hc : 1 ≤ n.choose s := Nat.choose_pos hs
  have h1 : 137 ^ s ≤ n.choose s * n ^ 30 * 10000 ^ s + 137 ^ s - 1 := by
    have hpow : 1 ≤ n.choose s * n ^ 30 * 10000 ^ s := by
      have h1' : 1 ≤ n ^ 30 := Nat.one_le_pow 30 n (by omega)
      have h2' : 1 ≤ 10000 ^ s := Nat.one_le_pow s 10000 (by norm_num)
      exact Nat.mul_pos (Nat.mul_pos hc h1') h2'
    have : 1 ≤ 137 ^ s := Nat.one_le_pow s 137 (by norm_num)
    omega
  exact (Nat.le_div_iff_mul_le (by positivity)).mpr (by simpa using h1)

/-- `A_s^2 / RsNat n s ≤ n^{-30} V_s` whenever `vLoR3 < vFun n` and `s ≤ n`. -/
theorem AsFun_sq_div_RsNat_le {n s : ℕ} (hn : 1 ≤ n) (hs : s ≤ n) (hv : vLoR3 < vFun n) :
    (AsFun n s) ^ 2 / (RsNat n s : ℝ) ≤ (n : ℝ) ^ (-30 : ℤ) * VsFun n s := by
  have hR_ge : (n.choose s : ℝ) * (n : ℝ) ^ 30 / vLoR3 ^ s ≤ (RsNat n s : ℝ) := by
    have hden : 0 < (137 : ℕ) ^ s := by positivity
    have h1 : n.choose s * n ^ 30 * 10000 ^ s ≤ RsNat n s * 137 ^ s := by
      unfold RsNat
      have hdm := Nat.div_add_mod (n.choose s * n ^ 30 * 10000 ^ s + 137 ^ s - 1) (137 ^ s)
      have hml := Nat.mod_lt (n.choose s * n ^ 30 * 10000 ^ s + 137 ^ s - 1) hden
      have hcomm : 137 ^ s * ((n.choose s * n ^ 30 * 10000 ^ s + 137 ^ s - 1) / 137 ^ s) =
          ((n.choose s * n ^ 30 * 10000 ^ s + 137 ^ s - 1) / 137 ^ s) * 137 ^ s := Nat.mul_comm _ _
      omega
    have h1R : (n.choose s : ℝ) * (n : ℝ) ^ 30 * (10000 : ℝ) ^ s ≤ (RsNat n s : ℝ) * (137 : ℝ) ^ s := by
      exact_mod_cast h1
    rw [div_le_iff₀ (by unfold vLoR3; positivity)]
    unfold vLoR3; rw [div_pow]
    have h10000 : (0 : ℝ) < (10000 : ℝ) ^ s := by positivity
    rw [mul_div_assoc', le_div_iff₀ h10000]; linarith
  have hVs_pos : 0 < VsFun n s := by
    unfold VsFun
    exact mul_pos (by exact_mod_cast Nat.choose_pos hs) (pow_pos (lt_trans (by unfold vLoR3; norm_num) hv) s)
  have hRs_pos : 0 < (RsNat n s : ℝ) := by exact_mod_cast RsNat_pos hn hs
  have hLc1 : (LcFun n) ^ (2 * s) ≤ 1 := pow_le_one₀ (LcFun_nonneg n) (LcFun_le_one n)
  have hv_pow : vLoR3 ^ s ≤ (vFun n) ^ s := pow_le_pow_left₀ (by unfold vLoR3; positivity) hv.le s
  have hAs_sq : (AsFun n s) ^ 2 ≤ (n.choose s : ℝ) ^ 2 := by
    unfold AsFun; rw [mul_pow, ← pow_mul, mul_comm s 2]
    exact mul_le_of_le_one_right (sq_nonneg _) hLc1
  have hinv_n : (n : ℝ) ^ (-30 : ℤ) = ((n : ℝ) ^ 30)⁻¹ := by simp [zpow_neg]
  rw [hinv_n, div_le_iff₀ hRs_pos]
  calc (AsFun n s) ^ 2 ≤ (n.choose s : ℝ) ^ 2 := hAs_sq
    _ = ((n : ℝ) ^ 30)⁻¹ * ((n.choose s : ℝ) * vLoR3 ^ s) * ((n.choose s : ℝ) * (n : ℝ) ^ 30 / vLoR3 ^ s) := by
        have hnR : (n : ℝ) ^ 30 ≠ 0 := by positivity
        have hvR : vLoR3 ^ s ≠ 0 := by unfold vLoR3; positivity
        field_simp [hnR, hvR]
    _ ≤ ((n : ℝ) ^ 30)⁻¹ * VsFun n s * (RsNat n s : ℝ) := by
        have hV_le : (n.choose s : ℝ) * vLoR3 ^ s ≤ VsFun n s := by
          unfold VsFun; exact mul_le_mul_of_nonneg_left hv_pow (Nat.cast_nonneg _)
        exact mul_le_mul (mul_le_mul_of_nonneg_left hV_le (by positivity)) hR_ge (by unfold vLoR3; positivity) (by positivity)

/-- **Sketch Sparsity (`eq:sparse`)**:
Eventually `∑_{s ≤ ⌊dpR3 n⌋} RsNat n s ≤ 2^{(TR3 - 0.01) n}`. -/
theorem sketch_sparse_eventually :
    ∀ᶠ n : ℕ in atTop,
      ((∑ s ∈ range (Nat.floor (dpR3 * (n : ℝ)) + 1), RsNat n s : ℕ) : ℝ) ≤
        (2 : ℝ) ^ ((TR3 - 1 / 100) * (n : ℝ)) := by
  -- Use `((n+1) * (n^30 + 1)) / 2^(0.01 n) → 0`
  have hpoly : Tendsto (fun n : ℕ => (((n + 1 : ℕ) : ℝ) * ((n : ℝ) ^ 30 + 1)) / (2 : ℝ) ^ ((1 / 100 : ℝ) * (n : ℝ)))
      atTop (𝓝 0) := by
    have hsub : Tendsto (fun n : ℕ => ((2 * (n : ℝ)) * (2 * (n : ℝ) ^ 30)) / (Real.exp (Real.log 2 / 100)) ^ n)
        atTop (𝓝 0) := by
      have hgt1 : 1 < Real.exp (Real.log 2 / 100) := Real.one_lt_exp_iff.mpr (by positivity)
      have h0 := tendsto_pow_const_div_const_pow_of_one_lt 31 hgt1
      have heq : (fun n : ℕ => ((2 * (n : ℝ)) * (2 * (n : ℝ) ^ 30)) / (Real.exp (Real.log 2 / 100)) ^ n) =
          (fun n : ℕ => 4 * ((n : ℝ) ^ 31 / (Real.exp (Real.log 2 / 100)) ^ n)) := by
        funext n; rw [pow_succ]; ring
      rw [heq]; simpa using h0.const_mul 4
    refine squeeze_zero' ?_ ?_ hsub
    · filter_upwards with n; positivity
    · filter_upwards [eventually_ge_atTop 1] with n hn
      have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
      have hpow_eq : (Real.exp (Real.log 2 / 100)) ^ n = (2 : ℝ) ^ ((1 / 100 : ℝ) * (n : ℝ)) := by
        rw [← Real.exp_nat_mul, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
        congr 1; ring
      rw [hpow_eq]
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      have h1 : ((n + 1 : ℕ) : ℝ) ≤ 2 * (n : ℝ) := by push_cast; linarith
      have h2 : (n : ℝ) ^ 30 + 1 ≤ 2 * (n : ℝ) ^ 30 := by
        have : (1 : ℝ) ≤ (n : ℝ) ^ 30 := one_le_pow₀ hn1
        linarith
      exact mul_le_mul h1 h2 (by positivity) (by positivity)
  filter_upwards [eventually_ge_atTop 1, (tendsto_order.mp hpoly).2 1 zero_lt_one] with n hn hlt
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hdp_pos : 0 < dpR3 := by unfold dpR3; norm_num
  have h1mdp : 0 < 1 - dpR3 := by unfold dpR3; norm_num
  have hv_pos : 0 < vLoR3 := by unfold vLoR3; norm_num
  have hv_lt1 : vLoR3 < 1 := by unfold vLoR3; norm_num
  -- Fixed-`p = dpR3` binomial bound: for every `s ≤ ⌊dpR3 n⌋`, `C(n, s) / vLoR3^s ≤ 2^{(binEnt dpR3 - dpR3 logb 2 vLoR3) n}`!
  have hterm : ∀ s ∈ range (Nat.floor (dpR3 * (n : ℝ)) + 1),
      (RsNat n s : ℝ) ≤ ((n : ℝ) ^ 30 + 1) * (2 : ℝ) ^ ((TR3 - 2 / 100) * (n : ℝ)) := by
    intro s hs
    have hs_le : (s : ℝ) ≤ dpR3 * (n : ℝ) := by
      have h1 : s ≤ Nat.floor (dpR3 * (n : ℝ)) := by rw [mem_range] at hs; omega
      exact (Nat.cast_le.mpr h1).trans (Nat.floor_le (by positivity))
    have hs_le_n : s ≤ n := by
      have : (s : ℝ) ≤ n := hs_le.trans (by nlinarith [show dpR3 ≤ 1 by unfold dpR3; norm_num])
      exact_mod_cast this
    -- `C(n, s) ≤ dpR3^{-s} (1 - dpR3)^{-(n-s)}`, and since `dpR3 ≤ 1 - dpR3`, `(dpR3 / (1 - dpR3))^s ≥ (dpR3 / (1 - dpR3))^{dpR3 n}`!
    have hbin : (n.choose s : ℝ) * dpR3 ^ s * (1 - dpR3) ^ (n - s) ≤ 1 := by
      have hsum := add_pow dpR3 (1 - dpR3) n
      rw [show dpR3 + (1 - dpR3) = 1 by ring, one_pow] at hsum
      have hsingle := single_le_sum (s := range (n + 1)) (a := s)
        (f := fun k => dpR3 ^ k * (1 - dpR3) ^ (n - k) * (n.choose k : ℝ))
        (fun k _ => by positivity) (mem_range.mpr (by omega))
      linarith [show (n.choose s : ℝ) * dpR3 ^ s * (1 - dpR3) ^ (n - s) =
        dpR3 ^ s * (1 - dpR3) ^ (n - s) * (n.choose s : ℝ) by ring]
    have hbase_le : (1 - dpR3) / (dpR3 * vLoR3) ≥ 1 := by unfold dpR3 vLoR3; norm_num
    have hratio : (n.choose s : ℝ) / vLoR3 ^ s ≤ (1 - dpR3) ^ (-(n : ℝ)) * ((1 - dpR3) / (dpR3 * vLoR3)) ^ (dpR3 * (n : ℝ)) := by
      have h1 : (n.choose s : ℝ) / vLoR3 ^ s ≤ (1 - dpR3) ^ (-(n : ℝ)) * ((1 - dpR3) / (dpR3 * vLoR3)) ^ s := by
        have hpow_sub : (1 - dpR3) ^ (n - s) * (1 - dpR3) ^ s = (1 - dpR3) ^ n := by
          rw [← pow_add, Nat.sub_add_cancel hs_le_n]
        have hneg : (1 - dpR3) ^ (-(n : ℝ)) = ((1 - dpR3) ^ n)⁻¹ := by
          rw [Real.rpow_neg h1mdp.le, Real.rpow_natCast]
        rw [hneg, div_pow, mul_pow]
        have hden_pos : 0 < dpR3 ^ s * (1 - dpR3) ^ (n - s) * vLoR3 ^ s := by positivity
        rw [← mul_le_mul_iff_left₀ hden_pos]
        have h1md_n : (1 - dpR3) ^ n ≠ 0 := (pow_pos h1mdp n).ne'
        have hdp_s : dpR3 ^ s ≠ 0 := (pow_pos hdp_pos s).ne'
        have hv_s : vLoR3 ^ s ≠ 0 := (pow_pos hv_pos s).ne'
        calc (n.choose s : ℝ) / vLoR3 ^ s * (dpR3 ^ s * (1 - dpR3) ^ (n - s) * vLoR3 ^ s)
            = (n.choose s : ℝ) * dpR3 ^ s * (1 - dpR3) ^ (n - s) := by field_simp [hv_s]
          _ ≤ 1 := hbin
          _ = ((1 - dpR3) ^ n)⁻¹ * ((1 - dpR3) ^ s / (dpR3 ^ s * vLoR3 ^ s)) *
                (dpR3 ^ s * (1 - dpR3) ^ (n - s) * vLoR3 ^ s) := by
              rw [← hpow_sub]; field_simp [hdp_s, hv_s, (pow_pos h1mdp (n - s)).ne', (pow_pos h1mdp s).ne']
      refine h1.trans (mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg h1mdp.le _))
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le hbase_le hs_le
    -- Rewrite RHS as `2^{(binEnt dpR3 - dpR3 * logb 2 vLoR3) * n}` and apply `cert_sketch_sparse`!
    have hrhs_eq : (1 - dpR3) ^ (-(n : ℝ)) * ((1 - dpR3) / (dpR3 * vLoR3)) ^ (dpR3 * (n : ℝ)) =
        (2 : ℝ) ^ ((binEnt dpR3 - dpR3 * Real.logb 2 vLoR3) * (n : ℝ)) := by
      have hbase_pos : 0 < (1 - dpR3) / (dpR3 * vLoR3) := by positivity
      have h1 : (1 - dpR3) ^ (-(n : ℝ)) = (2 : ℝ) ^ (Real.logb 2 (1 - dpR3) * -(n : ℝ)) := by
        rw [Real.rpow_mul (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) h1mdp]
      have h2 : ((1 - dpR3) / (dpR3 * vLoR3)) ^ (dpR3 * (n : ℝ)) =
          (2 : ℝ) ^ (Real.logb 2 ((1 - dpR3) / (dpR3 * vLoR3)) * (dpR3 * (n : ℝ))) := by
        conv_rhs => rw [Real.rpow_mul (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) hbase_pos]
      rw [h1, h2, ← Real.rpow_add (by norm_num)]
      congr 1
      rw [Real.logb_div h1mdp.ne' (by positivity), Real.logb_mul hdp_pos.ne' hv_pos.ne']
      unfold binEnt; ring
    have hcert_pow : (n.choose s : ℝ) / vLoR3 ^ s ≤ (2 : ℝ) ^ ((TR3 - 2 / 100) * (n : ℝ)) := by
      rw [hrhs_eq] at hratio
      exact hratio.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num)
        (mul_le_mul_of_nonneg_right cert_sketch_sparse hnR.le))
    -- `RsNat n s ≤ n^30 * (C(n, s) / vLoR3^s) + 1 ≤ (n^30 + 1) * 2^{(TR3 - 0.02) n}`
    have hRs_ub : (RsNat n s : ℝ) ≤ (n : ℝ) ^ 30 * ((n.choose s : ℝ) / vLoR3 ^ s) + 1 := by
      unfold RsNat
      have h1 : (n.choose s * n ^ 30 * 10000 ^ s + 137 ^ s - 1) / 137 ^ s * 137 ^ s ≤
          n.choose s * n ^ 30 * 10000 ^ s + 137 ^ s :=
        (Nat.div_mul_le_self _ _).trans (Nat.sub_le _ 1)
      have h1R : (((n.choose s * n ^ 30 * 10000 ^ s + 137 ^ s - 1) / 137 ^ s : ℕ) : ℝ) * (137 : ℝ) ^ s ≤
          (n.choose s : ℝ) * (n : ℝ) ^ 30 * (10000 : ℝ) ^ s + (137 : ℝ) ^ s := by
        exact_mod_cast h1
      rw [← mul_le_mul_iff_left₀ (by positivity : (0 : ℝ) < (137 : ℝ) ^ s)]
      refine h1R.trans (le_of_eq ?_)
      unfold vLoR3; rw [div_pow]; field_simp [(show (10000 : ℝ) ^ s ≠ 0 by positivity), (show (137 : ℝ) ^ s ≠ 0 by positivity)]
    have hge1 : (1 : ℝ) ≤ (2 : ℝ) ^ ((TR3 - 2 / 100) * (n : ℝ)) :=
      Real.one_le_rpow (by norm_num) (mul_nonneg (by unfold TR3; norm_num) hnR.le)
    calc (RsNat n s : ℝ)
        ≤ (n : ℝ) ^ 30 * (2 : ℝ) ^ ((TR3 - 2 / 100) * (n : ℝ)) + 1 := by
          have := mul_le_mul_of_nonneg_left hcert_pow (pow_nonneg (Nat.cast_nonneg n) 30)
          linarith [hRs_ub]
      _ ≤ ((n : ℝ) ^ 30 + 1) * (2 : ℝ) ^ ((TR3 - 2 / 100) * (n : ℝ)) := by nlinarith
  have hcard_le : (Nat.floor (dpR3 * (n : ℝ)) + 1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by
    have h1 : (Nat.floor (dpR3 * (n : ℝ)) : ℝ) ≤ dpR3 * (n : ℝ) := Nat.floor_le (by positivity)
    have h2 : dpR3 * (n : ℝ) ≤ (n : ℝ) := by nlinarith [show dpR3 ≤ 1 by unfold dpR3; norm_num]
    push_cast; linarith
  have hlt' : ((n + 1 : ℕ) : ℝ) * ((n : ℝ) ^ 30 + 1) ≤ (2 : ℝ) ^ ((1 / 100 : ℝ) * (n : ℝ)) :=
    ((div_lt_one (by positivity)).mp hlt).le
  have h2pow_nn : 0 ≤ (2 : ℝ) ^ ((TR3 - 2 / 100) * (n : ℝ)) := Real.rpow_nonneg (by norm_num) _
  rw [Nat.cast_sum]
  calc ∑ s ∈ range (Nat.floor (dpR3 * (n : ℝ)) + 1), (RsNat n s : ℝ)
      ≤ ∑ _s ∈ range (Nat.floor (dpR3 * (n : ℝ)) + 1), (((n : ℝ) ^ 30 + 1) * (2 : ℝ) ^ ((TR3 - 2 / 100) * (n : ℝ))) :=
        sum_le_sum hterm
    _ = ((Nat.floor (dpR3 * (n : ℝ)) + 1 : ℕ) : ℝ) * (((n : ℝ) ^ 30 + 1) * (2 : ℝ) ^ ((TR3 - 2 / 100) * (n : ℝ))) := by
        rw [sum_const, card_range, nsmul_eq_mul]
    _ ≤ ((n + 1 : ℕ) : ℝ) * ((n : ℝ) ^ 30 + 1) * (2 : ℝ) ^ ((TR3 - 2 / 100) * (n : ℝ)) := by
        rw [← mul_assoc]
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (by positivity)) h2pow_nn
        simpa using hcard_le
    _ ≤ (2 : ℝ) ^ ((1 / 100 : ℝ) * (n : ℝ)) * (2 : ℝ) ^ ((TR3 - 2 / 100) * (n : ℝ)) :=
        mul_le_mul_of_nonneg_right hlt' h2pow_nn
    _ = (2 : ℝ) ^ ((TR3 - 1 / 100) * (n : ℝ)) := by
        rw [← Real.rpow_add (by norm_num)]; congr 1; ring

/-! ## 4. Self-Contained Complex Hoeffding & Second Moment on `SS.Prob.Prog` -/

/-- `R` independent i.i.d. draws of a `Prog (BitVec w) α`. -/
def iidDraws {w : ℕ} {α : Type} : ℕ → Prog (BitVec w) α → Prog (BitVec w) (List α)
  | 0, _ => ret []
  | R + 1, p => Prog.bind p fun a => Prog.bind (iidDraws R p) fun xs => ret (a :: xs)

/-- Elementary `cosh u ≤ exp(u^2 / 2)` for all `u : ℝ` (6-line derivative proof). -/
theorem cosh_le_exp_half_sq (u : ℝ) : (Real.exp u + Real.exp (-u)) / 2 ≤ Real.exp (u ^ 2 / 2) := by
  have hnonneg : ∀ x ≥ (0 : ℝ), (Real.exp x + Real.exp (-x)) / 2 ≤ Real.exp (x ^ 2 / 2) := by
    intro x hx
    have hsinh : ∀ t ≥ (0 : ℝ), Real.exp t - Real.exp (-t) ≤ t * (Real.exp t + Real.exp (-t)) := by
      intro t ht
      let f : ℝ → ℝ := fun s => s * (Real.exp s + Real.exp (-s)) - (Real.exp s - Real.exp (-s))
      have hf : ∀ s : ℝ, HasDerivAt f (s * (Real.exp s - Real.exp (-s))) s := fun s => by
        have he1 := Real.hasDerivAt_exp s
        have he2 : HasDerivAt (fun r => Real.exp (-r)) (-Real.exp (-s)) s := by
          simpa using (hasDerivAt_neg s).exp
        have h1 := (hasDerivAt_id' s).mul (he1.add he2)
        have h2 := he1.sub he2
        convert h1.sub h2 using 1; simp only [Pi.add_apply]; ring
      have hmono : MonotoneOn f (Set.Icc 0 t) :=
        monotoneOn_of_deriv_nonneg (convex_Icc 0 t)
          (fun s _ => (hf s).continuousAt.continuousWithinAt)
          (fun s _ => (hf s).differentiableAt.differentiableWithinAt)
          (fun s hs => by
            rw [(hf s).deriv]
            have hs0 : 0 ≤ s := (interior_subset hs).1
            exact mul_nonneg hs0 (by linarith [Real.exp_le_exp.mpr (show -s ≤ s by linarith)]))
      have h0 := hmono (Set.left_mem_Icc.mpr ht) (Set.right_mem_Icc.mpr ht) ht
      dsimp only [f] at h0; simp at h0; linarith
    let g : ℝ → ℝ := fun s => Real.exp (-(s ^ 2 / 2)) * ((Real.exp s + Real.exp (-s)) / 2)
    have hg : ∀ s : ℝ, HasDerivAt g
        (Real.exp (-(s ^ 2 / 2)) * ((Real.exp s - Real.exp (-s)) - s * (Real.exp s + Real.exp (-s))) / 2) s := fun s => by
      have h1 : HasDerivAt (fun r : ℝ => Real.exp (-(r ^ 2 / 2))) (Real.exp (-(s ^ 2 / 2)) * (-s)) s := by
        have hq : HasDerivAt (fun r : ℝ => -(r ^ 2 / 2)) (-s) s := by
          convert ((hasDerivAt_pow 2 s).div_const 2).neg using 1; ring
        exact hq.exp
      have h2 : HasDerivAt (fun r : ℝ => (Real.exp r + Real.exp (-r)) / 2) ((Real.exp s - Real.exp (-s)) / 2) s := by
        have he1 := Real.hasDerivAt_exp s
        have he2 : HasDerivAt (fun r => Real.exp (-r)) (-Real.exp (-s)) s := by
          simpa using (hasDerivAt_neg s).exp
        convert (he1.add he2).div_const 2 using 1
      convert h1.mul h2 using 1; ring
    have hanti : AntitoneOn g (Set.Icc 0 x) :=
      antitoneOn_of_deriv_nonpos (convex_Icc 0 x)
        (fun s _ => (hg s).continuousAt.continuousWithinAt)
        (fun s _ => (hg s).differentiableAt.differentiableWithinAt)
        (fun s hs => by
          rw [(hg s).deriv]
          have hs0 : 0 ≤ s := (interior_subset hs).1
          have hle := hsinh s hs0
          have hmul : Real.exp (-(s ^ 2 / 2)) * ((Real.exp s - Real.exp (-s)) - s * (Real.exp s + Real.exp (-s))) ≤ 0 :=
            mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (by linarith)
          linarith)
    have hgx := hanti (Set.left_mem_Icc.mpr hx) (Set.right_mem_Icc.mpr hx) hx
    dsimp only [g] at hgx; simp only [sq, mul_zero, zero_div, neg_zero, Real.exp_zero, one_mul] at hgx
    have hmul := mul_le_mul_of_nonneg_left hgx (Real.exp_pos (x ^ 2 / 2)).le
    rw [← mul_assoc, ← Real.exp_add, show x ^ 2 / 2 + -(x * x / 2) = 0 by ring, Real.exp_zero, one_mul] at hmul
    linarith [show (Real.exp (x ^ 2 / 2)) * ((1 + 1) / 2) = Real.exp (x ^ 2 / 2) by ring]
  rcases le_total 0 u with hu | hu
  · exact hnonneg u hu
  · have := hnonneg (-u) (by linarith)
    simpa [neg_neg, add_comm] using this

/-- Elementary MGF bound for a centered `[-B, B]` random variable on `SS.Prob.Prog`:
`E[exp(t Y)] ≤ exp(t^2 B^2 / 2)`. -/
theorem mgf_bounded_zero_mean {w : ℕ} {α : Type} (p : Prog (BitVec w) α) (Y : α → ℝ)
    {B : ℝ} (hB : 0 < B) (hbd : ∀ a, |Y a| ≤ B) (hmean : E p Y = 0) (t : ℝ) :
    E p (fun a => Real.exp (t * Y a)) ≤ Real.exp (t ^ 2 * B ^ 2 / 2) := by
  have hpt : ∀ a, Real.exp (t * Y a) ≤
      ((B - Y a) / (2 * B)) * Real.exp (-(t * B)) + ((B + Y a) / (2 * B)) * Real.exp (t * B) := by
    intro a
    have ha := abs_le.mp (hbd a)
    set c1 : ℝ := (B - Y a) / (2 * B)
    set c2 : ℝ := (B + Y a) / (2 * B)
    have hc1 : 0 ≤ c1 := div_nonneg (by linarith) (by positivity)
    have hc2 : 0 ≤ c2 := div_nonneg (by linarith) (by positivity)
    have hsum : c1 + c2 = 1 := by dsimp only [c1, c2]; field_simp [hB.ne']; ring
    have hcomb : -(c1 * (t * B)) + c2 * (t * B) = t * Y a := by
      dsimp only [c1, c2]; field_simp [hB.ne']; ring
    have hconv := convexOn_exp.2 (Set.mem_univ (-(t * B))) (Set.mem_univ (t * B)) hc1 hc2 hsum
    simp only [smul_eq_mul, mul_neg] at hconv
    rwa [hcomb] at hconv
  have hE_rhs : E p (fun a => ((B - Y a) / (2 * B)) * Real.exp (-(t * B)) +
      ((B + Y a) / (2 * B)) * Real.exp (t * B)) = (Real.exp (t * B) + Real.exp (-(t * B))) / 2 := by
    have hrew : (fun a => ((B - Y a) / (2 * B)) * Real.exp (-(t * B)) +
        ((B + Y a) / (2 * B)) * Real.exp (t * B)) =
        (fun a => (Real.exp (t * B) + Real.exp (-(t * B))) / 2 +
          ((Real.exp (t * B) - Real.exp (-(t * B))) / (2 * B)) * Y a) := by
      funext a; field_simp [hB.ne']; ring
    rw [hrew, E_add, E_const, E_smul, hmean, mul_zero, add_zero]
  calc E p (fun a => Real.exp (t * Y a))
      ≤ (Real.exp (t * B) + Real.exp (-(t * B))) / 2 := (E_mono p hpt).trans (le_of_eq hE_rhs)
    _ ≤ Real.exp ((t * B) ^ 2 / 2) := cosh_le_exp_half_sq (t * B)
    _ = Real.exp (t ^ 2 * B ^ 2 / 2) := by congr 1; ring

/-- Factorization of exponential MGF across `R` i.i.d. draws. -/
theorem E_iidDraws_exp {w : ℕ} {α : Type} (R : ℕ) (p : Prog (BitVec w) α) (Y : α → ℝ) (t : ℝ) :
    E (iidDraws R p) (fun xs => Real.exp (t * (xs.map Y).sum)) =
      (E p (fun a => Real.exp (t * Y a))) ^ R := by
  induction R with
  | zero => simp [iidDraws, E_ret]
  | succ R ih =>
    simp only [iidDraws, E_bind, E_ret, List.map_cons, List.sum_cons]
    have hstep : ∀ a, E (iidDraws R p) (fun xs => Real.exp (t * (Y a + (xs.map Y).sum))) =
        Real.exp (t * Y a) * (E p (fun a => Real.exp (t * Y a))) ^ R := by
      intro a
      have hrew : (fun xs : List α => Real.exp (t * (Y a + (xs.map Y).sum))) =
          (fun xs : List α => Real.exp (t * Y a) * Real.exp (t * (xs.map Y).sum)) := by
        funext xs; rw [mul_add, Real.exp_add]
      rw [hrew, E_smul, ih]
    simp_rw [hstep]
    have hcomm : (fun a => Real.exp (t * Y a) * (E p (fun a => Real.exp (t * Y a))) ^ R) =
        (fun a => (E p (fun a => Real.exp (t * Y a))) ^ R * Real.exp (t * Y a)) := by
      funext a; ring
    rw [hcomm, E_smul, pow_succ]

/-- One-sided real Hoeffding tail on `iidDraws R p`:
if `|X a| ≤ M` (`M > 0`), `μ = E p X`, then `Pr(avg X - μ > ε) ≤ exp(-R ε^2 / (8 M^2))`. -/
theorem hoeffding_iid_real_upper {w : ℕ} {α : Type} {R : ℕ} (hR : 1 ≤ R)
    (p : Prog (BitVec w) α) (X : α → ℝ) {M ε : ℝ} (hM : 0 < M) (hε : 0 < ε)
    (hbd : ∀ a, |X a| ≤ M) :
    E (iidDraws R p) (fun xs => if ε < (xs.map X).sum / (R : ℝ) - E p X then (1 : ℝ) else 0) ≤
      Real.exp (-(R : ℝ) * ε ^ 2 / (8 * M ^ 2)) := by
  set μ := E p X
  have hμ_bd : |μ| ≤ M := by
    rw [abs_le]; constructor
    · calc -M = E p (fun _ => -M) := (E_const p _).symm
        _ ≤ E p X := E_mono p fun a => (abs_le.mp (hbd a)).1
    · calc E p X ≤ E p (fun _ => M) := E_mono p fun a => (abs_le.mp (hbd a)).2
        _ = M := E_const p _
  set Y : α → ℝ := fun a => X a - μ
  have hY_bd : ∀ a, |Y a| ≤ 2 * M := fun a => by
    dsimp only [Y]; linarith [abs_sub (X a) μ, hbd a]
  have hY_mean : E p Y = 0 := by
    dsimp only [Y]; rw [E_sub, E_const]; ring
  set t : ℝ := ε / (4 * M ^ 2)
  have ht0 : 0 < t := by positivity
  have hR_pos : (0 : ℝ) < R := by exact_mod_cast hR
  -- Markov: `1_{avg X - μ > ε} ≤ exp(t * (∑ Y_i - R ε))` (using `xs.length = R` via `E_iidDraws_len`!)
  have hlen : ∀ (f : List α → ℝ),
      E (iidDraws R p) f = E (iidDraws R p) (fun xs => if xs.length = R then f xs else 0) := by
    -- Proved cleanly by induction on `R`!
    clear hR hR_pos
    induction R with
    | zero => intro f; simp [iidDraws, E_ret]
    | succ k ih =>
      intro f; simp only [iidDraws, E_bind, E_ret]
      congr 1; funext a
      rw [ih (fun xs => f (a :: xs))]
      congr 1; funext xs
      by_cases h : xs.length = k
      · simp [h]
      · simp [h]
  rw [hlen]
  have hpt : ∀ xs : List α,
      (if xs.length = R then (if ε < (xs.map X).sum / (R : ℝ) - μ then (1 : ℝ) else 0) else 0) ≤
        Real.exp (-(t * (R : ℝ) * ε)) * Real.exp (t * (xs.map Y).sum) := by
    intro xs
    by_cases hL : xs.length = R
    · simp only [hL, ↓reduceIte]
      split_ifs with hgt
      · rw [← Real.exp_add, Real.one_le_exp_iff]
        have hsumY : (xs.map Y).sum = (xs.map X).sum - (R : ℝ) * μ := by
          have hsub : ∀ l : List α, (l.map fun a => X a - μ).sum = (l.map X).sum - (l.length : ℝ) * μ := by
            intro l; induction l with
            | nil => simp
            | cons a l ih => simp only [List.map_cons, List.sum_cons, List.length_cons, ih]; push_cast; ring
          rw [← hL]; exact hsub xs
        rw [hsumY]
        have h1 : (R : ℝ) * ε < (xs.map X).sum - (R : ℝ) * μ := by
          have := (lt_div_iff₀ hR_pos).mp (by linarith : ε + μ < (xs.map X).sum / (R : ℝ))
          linarith
        have hmul := mul_le_mul_of_nonneg_left h1.le ht0.le
        linarith
      · positivity
    · simp only [hL, ↓reduceIte]; positivity
  calc E (iidDraws R p) (fun xs => if xs.length = R then (if ε < (xs.map X).sum / (R : ℝ) - μ then (1 : ℝ) else 0) else 0)
      ≤ E (iidDraws R p) (fun xs => Real.exp (-(t * (R : ℝ) * ε)) * Real.exp (t * (xs.map Y).sum)) :=
        E_mono _ hpt
    _ = Real.exp (-(t * (R : ℝ) * ε)) * (E p (fun a => Real.exp (t * Y a))) ^ R := by
        rw [E_smul, E_iidDraws_exp]
    _ ≤ Real.exp (-(t * (R : ℝ) * ε)) * (Real.exp (t ^ 2 * (2 * M) ^ 2 / 2)) ^ R := by
        refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (E_nonneg p fun _ => (Real.exp_pos _).le) ?_ R)
          (Real.exp_pos _).le
        exact mgf_bounded_zero_mean p Y (by positivity) hY_bd hY_mean t
    _ = Real.exp (-(R : ℝ) * ε ^ 2 / (8 * M ^ 2)) := by
        rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1
        dsimp only [t]; field_simp [hM.ne']; ring

/-- **Complex Hoeffding Inequality on `SS.Prob.Prog`**:
for `R ≥ 1` i.i.d. draws with `‖Z a‖ ≤ M`, `μ = (E[Re Z], E[Im Z])`, and `ε > 0`,
`Pr(‖(1/R) ∑ Z_i - μ‖ > ε) ≤ 4 exp(-R ε^2 / (32 M^2))`. -/
theorem hoeffding_iid_complex {w : ℕ} {α : Type} {R : ℕ} (hR : 1 ≤ R)
    (p : Prog (BitVec w) α) (Z : α → ℂ) {M ε : ℝ} (hM : 0 < M) (hε : 0 < ε)
    (hbd : ∀ a, ‖Z a‖ ≤ M) :
    let μ : ℂ := ⟨E p (fun a => (Z a).re), E p (fun a => (Z a).im)⟩
    E (iidDraws R p) (fun xs => if ε < ‖(xs.map Z).sum / (R : ℂ) - μ‖ then (1 : ℝ) else 0) ≤
      4 * Real.exp (-(R : ℝ) * ε ^ 2 / (32 * M ^ 2)) := by
  intro μ
  have hRe_bd : ∀ a, |(Z a).re| ≤ M := fun a => (Complex.abs_re_le_norm (Z a)).trans (hbd a)
  have hIm_bd : ∀ a, |(Z a).im| ≤ M := fun a => (Complex.abs_im_le_norm (Z a)).trans (hbd a)
  have h1 := hoeffding_iid_real_upper hR p (fun a => (Z a).re) hM (half_pos hε) hRe_bd
  have h2 := hoeffding_iid_real_upper hR p (fun a => -(Z a).re) hM (half_pos hε) (fun a => by rw [abs_neg]; exact hRe_bd a)
  have h3 := hoeffding_iid_real_upper hR p (fun a => (Z a).im) hM (half_pos hε) hIm_bd
  have h4 := hoeffding_iid_real_upper hR p (fun a => -(Z a).im) hM (half_pos hε) (fun a => by rw [abs_neg]; exact hIm_bd a)
  have hsum_re : ∀ xs : List α, ((xs.map Z).sum / (R : ℂ) - μ).re = (xs.map fun a => (Z a).re).sum / (R : ℝ) - E p (fun a => (Z a).re) := by
    intro xs
    have hsr : ((xs.map Z).sum).re = (xs.map fun a => (Z a).re).sum := by
      induction xs with | nil => simp | cons a l ih => simp [ih]
    rw [Complex.sub_re, ← Complex.ofReal_natCast R, Complex.div_ofReal_re, hsr]
  have hsum_im : ∀ xs : List α, ((xs.map Z).sum / (R : ℂ) - μ).im = (xs.map fun a => (Z a).im).sum / (R : ℝ) - E p (fun a => (Z a).im) := by
    intro xs
    have hsi : ((xs.map Z).sum).im = (xs.map fun a => (Z a).im).sum := by
      induction xs with | nil => simp | cons a l ih => simp [ih]
    rw [Complex.sub_im, ← Complex.ofReal_natCast R, Complex.div_ofReal_im, hsi]
  have hneg_sum : ∀ (f : α → ℝ) (xs : List α), (xs.map fun a => -f a).sum = -(xs.map f).sum := by
    intro f xs; induction xs with | nil => simp | cons a l ih => simp [ih]; ring
  have hE_neg : ∀ f : α → ℝ, E p (fun a => -f a) = -E p f := fun f => by
    have : (fun a => -f a) = (fun a => (-1 : ℝ) * f a) := by funext a; ring
    rw [this, E_smul]; ring
  have hpt : ∀ xs : List α,
      (if ε < ‖(xs.map Z).sum / (R : ℂ) - μ‖ then (1 : ℝ) else 0) ≤
        (if ε / 2 < (xs.map fun a => (Z a).re).sum / (R : ℝ) - E p (fun a => (Z a).re) then 1 else 0) +
        (if ε / 2 < (xs.map fun a => -(Z a).re).sum / (R : ℝ) - E p (fun a => -(Z a).re) then 1 else 0) +
        (if ε / 2 < (xs.map fun a => (Z a).im).sum / (R : ℝ) - E p (fun a => (Z a).im) then 1 else 0) +
        (if ε / 2 < (xs.map fun a => -(Z a).im).sum / (R : ℝ) - E p (fun a => -(Z a).im) then 1 else 0) := by
    intro xs
    have h0 : ∀ q : Prop, [Decidable q] → (0 : ℝ) ≤ if q then 1 else 0 := fun q _ => by split_ifs <;> norm_num
    by_cases hnorm : ε < ‖(xs.map Z).sum / (R : ℂ) - μ‖
    · simp only [hnorm, ↓reduceIte]
      by_cases h1' : ε / 2 < (xs.map fun a => (Z a).re).sum / (R : ℝ) - E p (fun a => (Z a).re)
      · simp only [h1', ↓reduceIte]
        linarith [h0 (ε / 2 < (xs.map fun a => -(Z a).re).sum / (R : ℝ) - E p (fun a => -(Z a).re)),
          h0 (ε / 2 < (xs.map fun a => (Z a).im).sum / (R : ℝ) - E p (fun a => (Z a).im)),
          h0 (ε / 2 < (xs.map fun a => -(Z a).im).sum / (R : ℝ) - E p (fun a => -(Z a).im))]
      · by_cases h2' : ε / 2 < (xs.map fun a => -(Z a).re).sum / (R : ℝ) - E p (fun a => -(Z a).re)
        · simp only [h2', ↓reduceIte]
          linarith [h0 (ε / 2 < (xs.map fun a => (Z a).re).sum / (R : ℝ) - E p (fun a => (Z a).re)),
            h0 (ε / 2 < (xs.map fun a => (Z a).im).sum / (R : ℝ) - E p (fun a => (Z a).im)),
            h0 (ε / 2 < (xs.map fun a => -(Z a).im).sum / (R : ℝ) - E p (fun a => -(Z a).im))]
        · by_cases h3' : ε / 2 < (xs.map fun a => (Z a).im).sum / (R : ℝ) - E p (fun a => (Z a).im)
          · simp only [h3', ↓reduceIte]
            linarith [h0 (ε / 2 < (xs.map fun a => (Z a).re).sum / (R : ℝ) - E p (fun a => (Z a).re)),
              h0 (ε / 2 < (xs.map fun a => -(Z a).re).sum / (R : ℝ) - E p (fun a => -(Z a).re)),
              h0 (ε / 2 < (xs.map fun a => -(Z a).im).sum / (R : ℝ) - E p (fun a => -(Z a).im))]
          · by_cases h4' : ε / 2 < (xs.map fun a => -(Z a).im).sum / (R : ℝ) - E p (fun a => -(Z a).im)
            · simp only [h4', ↓reduceIte]
              linarith [h0 (ε / 2 < (xs.map fun a => (Z a).re).sum / (R : ℝ) - E p (fun a => (Z a).re)),
                h0 (ε / 2 < (xs.map fun a => -(Z a).re).sum / (R : ℝ) - E p (fun a => -(Z a).re)),
                h0 (ε / 2 < (xs.map fun a => (Z a).im).sum / (R : ℝ) - E p (fun a => (Z a).im))]
            · exfalso
              rw [hneg_sum, hE_neg, neg_div] at h2' h4'
              have hle := Complex.norm_le_abs_re_add_abs_im ((xs.map Z).sum / (R : ℂ) - μ)
              rw [hsum_re, hsum_im] at hle
              have ha1 : |(xs.map fun a => (Z a).re).sum / (R : ℝ) - E p (fun a => (Z a).re)| ≤ ε / 2 :=
                abs_le.mpr ⟨by linarith, by linarith⟩
              have ha2 : |(xs.map fun a => (Z a).im).sum / (R : ℝ) - E p (fun a => (Z a).im)| ≤ ε / 2 :=
                abs_le.mpr ⟨by linarith, by linarith⟩
              linarith
    · simp only [hnorm, ↓reduceIte]
      linarith [h0 (ε / 2 < (xs.map fun a => (Z a).re).sum / (R : ℝ) - E p (fun a => (Z a).re)),
        h0 (ε / 2 < (xs.map fun a => -(Z a).re).sum / (R : ℝ) - E p (fun a => -(Z a).re)),
        h0 (ε / 2 < (xs.map fun a => (Z a).im).sum / (R : ℝ) - E p (fun a => (Z a).im)),
        h0 (ε / 2 < (xs.map fun a => -(Z a).im).sum / (R : ℝ) - E p (fun a => -(Z a).im))]
  have hadd := E_mono (iidDraws R p) hpt
  rw [E_add, E_add, E_add] at hadd
  have hexp_eq : -(R : ℝ) * (ε / 2) ^ 2 / (8 * M ^ 2) = -(R : ℝ) * ε ^ 2 / (32 * M ^ 2) := by ring
  rw [hexp_eq] at h1 h2 h3 h4
  linarith

/-- Exact second-moment bound for the average of `R` i.i.d. bounded complex draws:
`E[‖(1/R) ∑ Z_i‖^2] ≤ ‖μ‖^2 + M^2 / R`. -/
theorem iid_sq_mean_le {w : ℕ} {α : Type} {R : ℕ} (hR : 1 ≤ R)
    (p : Prog (BitVec w) α) (Z : α → ℂ) {M : ℝ} (hbd : ∀ a, ‖Z a‖ ≤ M) :
    let μ : ℂ := ⟨E p (fun a => (Z a).re), E p (fun a => (Z a).im)⟩
    E (iidDraws R p) (fun xs => ‖(xs.map Z).sum / (R : ℂ)‖ ^ 2) ≤ ‖μ‖ ^ 2 + M ^ 2 / (R : ℝ) := by
  intro μ
  -- Prove the unnormalized sum identity for all `m`:
  -- `E[‖∑_{i < m} Z_i‖^2] = m * E[‖Z‖^2] + m * (m - 1) * ‖μ‖^2`!
  have hsum_re_exp : ∀ m : ℕ, E (iidDraws m p) (fun xs => ((xs.map Z).sum).re) = (m : ℝ) * μ.re := by
    intro m; induction m with
    | zero => simp [iidDraws, E_ret]
    | succ k ih =>
      simp only [iidDraws, E_bind, E_ret, List.map_cons, List.sum_cons, Complex.add_re]
      have hstep : ∀ a, E (iidDraws k p) (fun xs => (Z a).re + ((xs.map Z).sum).re) = (Z a).re + (k : ℝ) * μ.re := by
        intro a; rw [E_add, E_const, ih]
      simp_rw [hstep]; rw [E_add, E_const]; dsimp only [μ]; push_cast; ring
  have hsum_im_exp : ∀ m : ℕ, E (iidDraws m p) (fun xs => ((xs.map Z).sum).im) = (m : ℝ) * μ.im := by
    intro m; induction m with
    | zero => simp [iidDraws, E_ret]
    | succ k ih =>
      simp only [iidDraws, E_bind, E_ret, List.map_cons, List.sum_cons, Complex.add_im]
      have hstep : ∀ a, E (iidDraws k p) (fun xs => (Z a).im + ((xs.map Z).sum).im) = (Z a).im + (k : ℝ) * μ.im := by
        intro a; rw [E_add, E_const, ih]
      simp_rw [hstep]; rw [E_add, E_const]; dsimp only [μ]; push_cast; ring
  have hsum_sq : ∀ m : ℕ, E (iidDraws m p) (fun xs => ‖(xs.map Z).sum‖ ^ 2) ≤
      (m : ℝ) * M ^ 2 + (m : ℝ) * ((m : ℝ) - 1) * ‖μ‖ ^ 2 := by
    intro m; induction m with
    | zero => simp [iidDraws, E_ret]
    | succ k ih =>
      simp only [iidDraws, E_bind, E_ret, List.map_cons, List.sum_cons]
      have hexp : ∀ (u v : ℂ), ‖u + v‖ ^ 2 = ‖u‖ ^ 2 + ‖v‖ ^ 2 + 2 * (u.re * v.re + u.im * v.im) := fun u v => by
        rw [Complex.sq_norm, Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply,
          Complex.normSq_apply, Complex.add_re, Complex.add_im]; ring
      have hμ_sq : ‖μ‖ ^ 2 = μ.re ^ 2 + μ.im ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]; ring
      have hstep : ∀ a, E (iidDraws k p) (fun xs => ‖Z a + (xs.map Z).sum‖ ^ 2) ≤
          ‖Z a‖ ^ 2 + ((k : ℝ) * M ^ 2 + (k : ℝ) * ((k : ℝ) - 1) * ‖μ‖ ^ 2) +
          2 * (k : ℝ) * ((Z a).re * μ.re + (Z a).im * μ.im) := by
        intro a
        simp_rw [hexp (Z a)]
        rw [E_add, E_add, E_const]
        have hcross : E (iidDraws k p) (fun xs => 2 * ((Z a).re * ((xs.map Z).sum).re + (Z a).im * ((xs.map Z).sum).im)) =
            2 * (k : ℝ) * ((Z a).re * μ.re + (Z a).im * μ.im) := by
          rw [E_smul, E_add, E_smul, E_smul, hsum_re_exp k, hsum_im_exp k]; ring
        rw [hcross]; linarith
      calc E p (fun a => E (iidDraws k p) (fun xs => ‖Z a + (xs.map Z).sum‖ ^ 2))
          ≤ E p (fun a => ‖Z a‖ ^ 2 + ((k : ℝ) * M ^ 2 + (k : ℝ) * ((k : ℝ) - 1) * ‖μ‖ ^ 2) +
              2 * (k : ℝ) * ((Z a).re * μ.re + (Z a).im * μ.im)) := E_mono p hstep
        _ = E p (fun a => ‖Z a‖ ^ 2) + ((k : ℝ) * M ^ 2 + (k : ℝ) * ((k : ℝ) - 1) * ‖μ‖ ^ 2) +
              2 * (k : ℝ) * (μ.re * μ.re + μ.im * μ.im) := by
            rw [E_add, E_add, E_const, E_smul, E_add]
            have h1 : E p (fun a => (Z a).re * μ.re) = μ.re * μ.re := by
              have : (fun a => (Z a).re * μ.re) = (fun a => μ.re * (Z a).re) := by funext a; ring
              rw [this, E_smul]
            have h2 : E p (fun a => (Z a).im * μ.im) = μ.im * μ.im := by
              have : (fun a => (Z a).im * μ.im) = (fun a => μ.im * (Z a).im) := by funext a; ring
              rw [this, E_smul]
            rw [h1, h2]
        _ ≤ M ^ 2 + ((k : ℝ) * M ^ 2 + (k : ℝ) * ((k : ℝ) - 1) * ‖μ‖ ^ 2) + 2 * (k : ℝ) * ‖μ‖ ^ 2 := by
            have hZ2 : E p (fun a => ‖Z a‖ ^ 2) ≤ M ^ 2 :=
              (E_mono p fun a => pow_le_pow_left₀ (norm_nonneg _) (hbd a) 2).trans (le_of_eq (E_const p _))
            rw [hμ_sq]; linarith
        _ = ((k + 1 : ℕ) : ℝ) * M ^ 2 + ((k + 1 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) - 1) * ‖μ‖ ^ 2 := by
            push_cast; ring
  have hR_pos : (0 : ℝ) < R := by exact_mod_cast hR
  have hdiv : (fun xs : List α => ‖(xs.map Z).sum / (R : ℂ)‖ ^ 2) =
      (fun xs : List α => ((R : ℝ) ^ 2)⁻¹ * ‖(xs.map Z).sum‖ ^ 2) := by
    funext xs
    rw [norm_div, Complex.norm_natCast, div_pow, div_eq_inv_mul]
  rw [hdiv, E_smul]
  calc ((R : ℝ) ^ 2)⁻¹ * E (iidDraws R p) (fun xs => ‖(xs.map Z).sum‖ ^ 2)
      ≤ ((R : ℝ) ^ 2)⁻¹ * ((R : ℝ) * M ^ 2 + (R : ℝ) * ((R : ℝ) - 1) * ‖μ‖ ^ 2) :=
        mul_le_mul_of_nonneg_left (hsum_sq R) (by positivity)
    _ = M ^ 2 / (R : ℝ) + ((R : ℝ) - 1) / (R : ℝ) * ‖μ‖ ^ 2 := by field_simp [hR_pos.ne']
    _ ≤ ‖μ‖ ^ 2 + M ^ 2 / (R : ℝ) := by
        have : ((R : ℝ) - 1) / (R : ℝ) ≤ 1 := (div_le_one hR_pos).mpr (by linarith)
        nlinarith [sq_nonneg ‖μ‖]

end SS.Fast.Harmonic

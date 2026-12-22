import Submission.Fast.Deficiency
import Submission.Fast.Restriction
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# Deficiency is exchange-Lipschitz, so its variance under random restriction is at most `k`

`d(V) = |V| - log₂ |Σ(V)|`. Exchanging one element keeps `|V|` and moves `|Σ(V)|` by at most a
factor 2, so `d` moves by at most 1, and `var_restrict` applies.
-/

open Finset

namespace SS.Fast

variable {α : Type*} [DecidableEq α] (c : α → ℤ)

/-- The deficiency `d(V) = |V| - log₂ |Σ(V)|`. -/
noncomputable def defi (V : Finset α) : ℝ := V.card - Real.logb 2 (supp c V).card

theorem card_supp_pos (V : Finset α) : (0 : ℝ) < (supp c V).card := by
  exact_mod_cast card_pos.mpr ⟨0, zero_mem_supp c V⟩

theorem logb_sub_le_one {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (h : a ≤ 2 * b) :
    Real.logb 2 a - Real.logb 2 b ≤ 1 := by
  have := Real.logb_le_logb_of_le (b := 2) (by norm_num) ha h
  rw [Real.logb_mul (by norm_num) hb.ne', Real.logb_self_eq_one (by norm_num)] at this
  linarith

theorem defi_exchLip (G : Finset α) : ExchLip G (defi c) := by
  intro S _ i hi j _ hjS
  set T := S.erase i
  have hiT : i ∉ T := by simp [T]
  have hjT : j ∉ T := fun h => hjS (mem_of_mem_erase h)
  have hS : S = insert i T := (insert_erase hi).symm
  have hcard : (insert j T).card = S.card := by
    rw [card_insert_of_notMem hjT, hS, card_insert_of_notMem hiT]
  have a1 := card_supp_mono_insert c T i hiT
  have a2 := card_supp_insert_le c T i hiT
  have b1 := card_supp_mono_insert c T j hjT
  have b2 := card_supp_insert_le c T j hjT
  rw [← hS] at a1 a2
  have pS := card_supp_pos c S
  have pJ := card_supp_pos c (insert j T)
  have pT := card_supp_pos c T
  have r1 : ((supp c S).card : ℝ) ≤ 2 * (supp c (insert j T)).card := by
    have : ((supp c S).card : ℝ) ≤ 2 * (supp c T).card := by exact_mod_cast a2
    have : ((supp c T).card : ℝ) ≤ (supp c (insert j T)).card := by exact_mod_cast b1
    linarith
  have r2 : ((supp c (insert j T)).card : ℝ) ≤ 2 * (supp c S).card := by
    have : ((supp c (insert j T)).card : ℝ) ≤ 2 * (supp c T).card := by exact_mod_cast b2
    have : ((supp c T).card : ℝ) ≤ (supp c S).card := by exact_mod_cast a1
    linarith
  unfold defi
  rw [hcard, abs_le]
  have := logb_sub_le_one pS pJ r1
  have := logb_sub_le_one pJ pS r2
  constructor <;> linarith

/-- **Lemma 2.3 for deficiency.** Over a uniform `k`-subset `V` of `G`, `Var d(V) ≤ k`. -/
theorem var_defi_le (G : Finset α) (k : ℕ) : var (G.powersetCard k) (defi c) ≤ k :=
  var_restrict k G (defi c) (defi_exchLip c G)

end SS.Fast

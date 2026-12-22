import Submission.Fast.Impl.Tape
import Submission.Machine.Core

/-!
# `Correct` from a probability bound

`br_correct`: if every run of the machine program on `x` with `T` steps gives the result of a randomized
program `p` (read from the tape at position 0), and `p` is wrong with probability at most `1/3`, then
`Correct P x`. The horizon is `max T (depth p)`, so the tape counting of `Prob/Tape` applies.
-/

open BigOSpeedrun.SubsetSum SS.Prob SS.Prob.Prog

namespace SS.Fast.Impl

theorem br_run_mono {n : ℕ} (P : List Instr) (x : Instance n) (ρ : ℕ → BitVec (wordLength n x.bits)) {T T' : ℕ}
    {b : Bool} (h : run P x ρ T = some b) (hT : T ≤ T') : run P x ρ T' = some b := by
  have := ex_mono (P := P) (ρ := ρ) (c := ⟨0, 0, loadWords _ x.input⟩) (t := T) h T' hT
  exact this

open Classical in
theorem br_correct {n : ℕ} (P : List Instr) (x : Instance n) (p : Prog (BitVec (wordLength n x.bits)) Bool)
    (T : ℕ) (hrun : ∀ ρ, run P x ρ T = some (runP p ρ 0).1)
    (herr : E p (fun v => if (v = true ↔ x.yes) then 0 else 1) ≤ 1 / 3) : Correct P x := by
  refine ⟨max T (depth p), fun ρ => ?_, ?_⟩
  · rw [br_run_mono P x ρ (hrun ρ) (le_max_left _ _)]; rfl
  have hr : ∀ ρ, run P x ρ (max T (depth p)) = some (runT p ρ) := fun ρ => by
    rw [br_run_mono P x ρ (hrun ρ) (le_max_left _ _), runT_eq_runP0]
  have hd : depth p ≤ max T (depth p) := le_max_right _ _
  have hN : (0 : ℝ) < 2 ^ (wordLength n x.bits * max T (depth p)) := by positivity
  have hE1 : E p (fun _ => (1 : ℝ)) = 1 := E_const p 1
  by_cases hy : x.yes
  · left
    refine ⟨hy, ?_⟩
    have hc : count (fun s => run P x (tape _ s) (max T (depth p)) = some true) (2 ^ (wordLength n x.bits * max T (depth p))) =
        count (fun s => runT p (tape (wordLength n x.bits) s) = true) (2 ^ (wordLength n x.bits * max T (depth p))) := by
      rw [count_eq, count_eq]; congr 1; apply Finset.filter_congr; intro s _; rw [hr]; simp
    have ht := count_tape (w := wordLength n x.bits) (fun v : Bool => v = true) _ p hd
    have hpr : Pr p (fun v : Bool => v = true) = E p (fun _ => (1 : ℝ)) - E p (fun v => if (v = true ↔ x.yes) then 0 else 1) := by
      unfold Pr; rw [← E_sub]; congr 1; funext v; cases v <;> simp [hy]
    rw [hE1] at hpr
    rw [hc]
    have : (2 : ℝ) * 2 ^ (wordLength n x.bits * max T (depth p)) ≤ 3 * (count (fun s => runT p (tape (wordLength n x.bits) s) = true)
        (2 ^ (wordLength n x.bits * max T (depth p))) : ℝ) := by
      rw [ht, hpr]; nlinarith
    exact_mod_cast this
  · right
    refine ⟨hy, ?_⟩
    have hc : count (fun s => run P x (tape _ s) (max T (depth p)) = some false) (2 ^ (wordLength n x.bits * max T (depth p))) =
        count (fun s => runT p (tape (wordLength n x.bits) s) = false) (2 ^ (wordLength n x.bits * max T (depth p))) := by
      rw [count_eq, count_eq]; congr 1; apply Finset.filter_congr; intro s _; rw [hr]; simp
    have ht := count_tape (w := wordLength n x.bits) (fun v : Bool => v = false) _ p hd
    have hpr : Pr p (fun v : Bool => v = false) = E p (fun _ => (1 : ℝ)) - E p (fun v => if (v = true ↔ x.yes) then 0 else 1) := by
      unfold Pr; rw [← E_sub]; congr 1; funext v; cases v <;> simp [hy]
    rw [hE1] at hpr
    rw [hc]
    have : (2 : ℝ) * 2 ^ (wordLength n x.bits * max T (depth p)) ≤ 3 * (count (fun s => runT p (tape (wordLength n x.bits) s) = false)
        (2 ^ (wordLength n x.bits * max T (depth p))) : ℝ) := by
      rw [ht, hpr]; nlinarith
    exact_mod_cast this

end SS.Fast.Impl

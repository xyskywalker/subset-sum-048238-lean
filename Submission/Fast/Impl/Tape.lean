import Submission.Fast.Prob.Tape
import Submission.Fast.Assembly.Seq

/-!
# Running a randomized program on a tape, from a position

`runP p ρ r`: the result of `p` when its draws read `ρ r, ρ (r+1), …`, and the position after the last draw.
-/

namespace SS.Prob.Prog

variable {W α β : Type}

def runP : Prog W α → (ℕ → W) → ℕ → α × ℕ
  | ret a, _, r => (a, r)
  | draw k, ρ, r => runP (k (ρ r)) ρ (r + 1)

@[simp] theorem runP_ret (a : α) (ρ : ℕ → W) (r : ℕ) : runP (ret a) ρ r = (a, r) := rfl
@[simp] theorem runP_draw (k : W → Prog W α) (ρ : ℕ → W) (r : ℕ) :
    runP (draw k) ρ r = runP (k (ρ r)) ρ (r + 1) := rfl

theorem runP_bind (p : Prog W α) (f : α → Prog W β) (ρ : ℕ → W) (r : ℕ) :
    runP (bind p f) ρ r = runP (f (runP p ρ r).1) ρ (runP p ρ r).2 := by
  induction p generalizing r with
  | ret a => rfl
  | draw k ih => simp only [bind_draw, runP_draw]; exact ih _ _

theorem runP_word (ρ : ℕ → W) (r : ℕ) : runP (word : Prog W W) ρ r = (ρ r, r + 1) := rfl

theorem runT_eq_runP (p : Prog W α) (ρ : ℕ → W) (r : ℕ) : runT p (fun i => ρ (r + i)) = (runP p ρ r).1 := by
  induction p generalizing r with
  | ret a => rfl
  | draw k ih =>
    simp only [runT, runP_draw, Nat.add_zero]
    rw [← ih]
    congr 1; funext i; congr 1; omega

theorem runT_eq_runP0 (p : Prog W α) (ρ : ℕ → W) : runT p ρ = (runP p ρ 0).1 := by
  rw [← runT_eq_runP]; simp

end SS.Prob.Prog

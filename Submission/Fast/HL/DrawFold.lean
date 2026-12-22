import Submission.Fast.Prob.Pi
import Submission.Fast.Impl.Vec

/-!
# Sequential draws as a left fold over tape positions

`dfold ρ g m acc`: the draws `g 0, …, g (m-1)` read one after another from the tape, stopping at the first
`none`; `runP_drawPi_fold`: this is what `drawPi` reads, with the drawn values listed in order.
-/

open SS.Prob SS.Prob.Prog

namespace SS.Fast.Impl.HL

section
variable {W : ℕ} {Ω : Type}

/-- One step of the sequential draws. -/
def dstep (ρ : ℕ → BitVec W) (g : ℕ → Prog (BitVec W) (Option Ω)) (acc : Option (List Ω) × ℕ) (k : ℕ) :
    Option (List Ω) × ℕ :=
  match acc.1 with
  | none => acc
  | some l => ((runP (g k) ρ acc.2).1.map (fun x => l ++ [x]), (runP (g k) ρ acc.2).2)

def dfold (ρ : ℕ → BitVec W) (g : ℕ → Prog (BitVec W) (Option Ω)) (m : ℕ) (acc : Option (List Ω) × ℕ) :
    Option (List Ω) × ℕ :=
  (List.range m).foldl (dstep ρ g) acc

theorem dfold_none (ρ : ℕ → BitVec W) (g : ℕ → Prog (BitVec W) (Option Ω)) (m r : ℕ) :
    dfold ρ g m (none, r) = (none, r) := by
  unfold dfold
  induction m with
  | zero => rfl
  | succ m ih => rw [List.range_succ, List.foldl_append, ih]; rfl

theorem dfold_succ (ρ : ℕ → BitVec W) (g : ℕ → Prog (BitVec W) (Option Ω)) (m : ℕ)
    (acc : Option (List Ω) × ℕ) :
    dfold ρ g (m + 1) acc = dstep ρ g (dfold ρ g m acc) m := by
  unfold dfold; rw [List.range_succ, List.foldl_append]; rfl

theorem dfold_shift (ρ : ℕ → BitVec W) (g : ℕ → Prog (BitVec W) (Option Ω)) (m : ℕ)
    (acc : Option (List Ω) × ℕ) :
    dfold ρ g (m + 1) acc = dfold ρ (fun k => g (k + 1)) m (dstep ρ g acc 0) := by
  unfold dfold
  rw [List.range_succ_eq_map, List.foldl_cons, List.foldl_map]
  rfl

theorem dfold_length (ρ : ℕ → BitVec W) (g : ℕ → Prog (BitVec W) (Option Ω)) (m r : ℕ) (l : List Ω)
    (h : (dfold ρ g m (some [], r)).1 = some l) : l.length = m := by
  induction m generalizing l with
  | zero => simp [dfold] at h; subst h; rfl
  | succ m ih =>
    rw [dfold_succ] at h
    rcases hd : dfold ρ g m (some [], r) with ⟨_ | l', r'⟩
    · rw [hd] at h; simp [dstep] at h
    · rw [hd] at h
      simp only [dstep, Option.map_eq_some_iff] at h
      obtain ⟨x, _, hx⟩ := h
      have := ih l' (by rw [hd])
      subst hx; simp [this]

theorem runP_drawPi_fold (ρ : ℕ → BitVec W) :
    ∀ (m : ℕ) (g : ℕ → Prog (BitVec W) (Option Ω)) (l0 : List Ω) (r : ℕ),
      dfold ρ g m (some l0, r) =
        ((runP (drawPi m (fun i => g i.val)) ρ r).1.map (fun f => l0 ++ List.ofFn f),
          (runP (drawPi m (fun i => g i.val)) ρ r).2)
  | 0, g, l0, r => by simp [dfold, drawPi]
  | m + 1, g, l0, r => by
    rw [dfold_shift]
    simp only [drawPi, runP_obind]
    unfold dstep
    simp only
    rcases h0 : runP (g 0) ρ r with ⟨_ | x, r'⟩
    · simp only [Option.map_none, Fin.val_zero, h0]
      exact dfold_none _ _ _ _
    · simp only [Option.map_some, Fin.val_zero, h0]
      rw [runP_drawPi_fold ρ m (fun k => g (k + 1)) (l0 ++ [x]) r']
      simp only [Fin.val_succ]
      rcases (runP (drawPi m (fun i : Fin m => g (i.val + 1))) ρ r') with ⟨_ | f, r''⟩
      · rfl
      · simp [List.ofFn_succ]

theorem runP_drawFun_fold (ρ : ℕ → BitVec W) {ι : Type} {m : ℕ} (e : ι ≃ Fin m)
    (p : ι → Prog (BitVec W) (Option Ω)) (g : ℕ → Prog (BitVec W) (Option Ω))
    (hg : ∀ j : Fin m, g j.val = p (e.symm j)) (r : ℕ) :
    (runP (Fast.drawFun e p) ρ r).2 = (dfold ρ g m (some [], r)).2 ∧
      (runP (Fast.drawFun e p) ρ r).1.isSome = (dfold ρ g m (some [], r)).1.isSome ∧
      ∀ f l, (runP (Fast.drawFun e p) ρ r).1 = some f → (dfold ρ g m (some [], r)).1 = some l →
        ∀ i, l[(e i).val]? = some (f i) := by
  have hf : (fun i : Fin m => g i.val) = fun j => p (e.symm j) := funext hg
  rw [runP_drawPi_fold ρ m g [] r, hf]
  unfold Fast.drawFun
  rw [runP_obind]
  rcases (runP (drawPi m fun j => p (e.symm j)) ρ r) with ⟨_ | f', r'⟩
  · simp
  · refine ⟨rfl, by simp, ?_⟩
    intro f l hf1 hl i
    simp only [runP_ret, Option.some.injEq] at hf1
    simp only [Option.map_some, List.nil_append, Option.some.injEq] at hl
    subst hf1 hl
    simp [List.getElem?_ofFn]

end

end SS.Fast.Impl.HL

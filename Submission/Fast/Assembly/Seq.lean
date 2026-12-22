import Submission.Fast.Alias.Stage

/-!
# Running a list of stages, and the union bound

`seqL js k` runs `k i` for each `i` of `js` in turn and returns the pairs `(i, result)`. If stage `i` is bad with
probability at most `e i`, some stage is bad with probability at most `Σ e i`.
-/

open Finset SS.Prob SS.Prob.Prog

namespace SS.Fast

variable {w : ℕ}

def seqL {ι β : Type} : List ι → (ι → Prog (BitVec w) β) → Prog (BitVec w) (List (ι × β))
  | [], _ => ret []
  | i :: is, k => Prog.bind (k i) fun b => Prog.bind (seqL is k) fun rest => ret ((i, b) :: rest)

theorem allQ_seqL {ι β : Type} (k : ι → Prog (BitVec w) β) :
    ∀ js : List ι, AllQ (seqL js k) (fun rs => rs.map Prod.fst = js)
  | [] => allQ_ret _ _ rfl
  | i :: is => allQ_bind _ _ _ _ (allQ_true _) fun b _ =>
      allQ_bind _ _ _ _ (allQ_seqL k is) fun rest hr => allQ_ret _ _ (by simp [hr])

/-- Every result of stage `i` satisfies `Q i`: lifted to the list. -/
theorem allQ_seqL_all {ι β : Type} (k : ι → Prog (BitVec w) β) (Q : ι → β → Prop)
    (hk : ∀ i, AllQ (k i) (Q i)) : ∀ js : List ι, AllQ (seqL js k) (fun rs => ∀ r ∈ rs, Q r.1 r.2)
  | [] => allQ_ret _ _ (by simp)
  | i :: is => allQ_bind _ _ _ _ (hk i) fun b hb =>
      allQ_bind _ _ _ _ (allQ_seqL_all k Q hk is) fun rest hr => allQ_ret _ _ (by
        intro r hr'
        rcases List.mem_cons.mp hr' with rfl | hr'
        · exact hb
        · exact hr r hr')

open Classical in
/-- **Union bound over a list of stages.** -/
theorem seqL_union {ι β : Type} (k : ι → Prog (BitVec w) β) (Q : ι → β → Prop) (e : ι → ℝ) :
    ∀ js : List ι, (∀ i ∈ js, E (k i) (fun b => if Q i b then 0 else 1) ≤ e i) →
      E (seqL js k) (fun rs => if ∀ r ∈ rs, Q r.1 r.2 then 0 else 1) ≤ (js.map e).sum
  | [], _ => by simp [seqL]
  | i :: is, h => by
    have ih := seqL_union k Q e is fun j hj => h j (List.mem_cons_of_mem _ hj)
    have hi := h i List.mem_cons_self
    simp only [seqL, E_bind, E_ret, List.map_cons, List.sum_cons]
    calc E (k i) (fun b => E (seqL is k) (fun rest =>
            if ∀ r ∈ (i, b) :: rest, Q r.1 r.2 then (0 : ℝ) else 1))
        ≤ E (k i) (fun b => (if Q i b then (0 : ℝ) else 1) +
            E (seqL is k) (fun rest => if ∀ r ∈ rest, Q r.1 r.2 then (0 : ℝ) else 1)) := by
          refine E_mono _ fun b => ?_
          rw [← E_const (seqL (w := w) is k) (if Q i b then (0 : ℝ) else 1), ← E_add]
          refine E_mono _ fun rest => ?_
          by_cases hb : Q i b
          · by_cases hr : ∀ r ∈ rest, Q r.1 r.2
            · rw [if_pos (by intro r hr'; rcases List.mem_cons.mp hr' with rfl | hr'; exacts [hb, hr r hr'])]
              rw [if_pos hb, if_pos hr]; norm_num
            · rw [if_neg hr]; split_ifs <;> norm_num
          · split_ifs <;> norm_num
      _ = E (k i) (fun b => if Q i b then (0 : ℝ) else 1) +
            E (seqL is k) (fun rest => if ∀ r ∈ rest, Q r.1 r.2 then (0 : ℝ) else 1) := by
          rw [E_add, E_const]
      _ ≤ e i + (is.map e).sum := add_le_add hi ih

end SS.Fast

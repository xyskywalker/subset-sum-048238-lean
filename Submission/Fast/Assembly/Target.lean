import Submission.Fast.Assembly.Logic

/-!
# One target as a program, and all targets for a fixed tie vector and prime

`targetRun`: the checksum stage, then the `n` carry stages, then the verdict. It is right (`TGood`) unless the
checksum is off by `1/4` or more or some carry stage is wrong, so its error is at most the checksum's plus the
carry stages'. `allRun` runs every target; with a unique lightest solution its answer is right unless some target
is wrong.
-/

open Finset SS.Prob SS.Prob.Prog SS.Fast.Checksum

namespace SS.Fast

variable {w : ℕ}

theorem allQ_stage_ne_fail {n : ℕ} (m h L' k' K N : ℕ) (out : Draw n → TOut n) :
    AllQ (stage (w := w) n m h L' k' K N out) (fun o => o ≠ .fail) :=
  allQ_bind _ _ _ _ (allQ_true _) fun os _ => allQ_ret _ _ (combine_ne_fail os)

open Classical in
theorem stage_ok_le {n : ℕ} (c : Fin n → ℤ) (P : ℕ) (t : ℤ) (r m h L' k' K N : ℕ) (out : Draw n → TOut n) :
    E (stage (w := w) n m h L' k' K N out) (fun o => if StageOK c P t r o then 0 else 1) ≤
      E (stage (w := w) n m h L' k' K N out)
        (fun o => if stageWrong c (P : ℤ) t (t % P + r * P) o then 1 else 0) := by
  refine E_mono_allQ _ _ (allQ_stage_ne_fail m h L' k' K N out) fun o ho => ?_
  unfold StageOK
  by_cases hw : stageWrong c (P : ℤ) t (t % P + r * P) o
  · simp only [hw, not_true_eq_false, false_and, if_false, if_true]; norm_num
  · simp [hw, ho]

section
variable {n P : ℕ} [NeZero P] {Φ : Type}

/-- One target: the checksum, the carry stages, the verdict. -/
def targetRun (chk : Prog (BitVec w) (Option (Φ × ℂ))) (st : ℕ → Prog (BitVec w) (TOut n))
    (toφ : Φ → Fin n → ZMod P) (dec : (Fin n → ZMod P) → ℂ → Finset (Finset (Fin n)) → Bool) :
    Prog (BitVec w) Bool :=
  Prog.bind chk fun oc => Prog.bind (seqL (List.range n) st) fun rs =>
    ret (oc.elim false fun r => tVerdict dec rs (toφ r.1) r.2)

/-- A right verdict for the target `t`. -/
def TGood (c : Fin n → ℤ) (t : ℤ) (v : Bool) : Prop :=
  (v = true → ∃ I : Finset (Fin n), ∑ i ∈ I, c i = t) ∧
    ((∃! I : Finset (Fin n), ∑ i ∈ I, c i = t) → v = true)

open Classical in
theorem targetRun_err (hn : 0 < n) (c : Fin n → ℤ) (t : ℤ)
    (dec : (Fin n → ZMod P) → ℂ → Finset (Finset (Fin n)) → Bool) (hdec : DecSpec dec)
    (chk : Prog (BitVec w) (Option (Φ × ℂ))) (st : ℕ → Prog (BitVec w) (TOut n)) (toφ : Φ → Fin n → ZMod P)
    (eC : ℝ) (hC : E chk (fun o => o.elim 1 (fun r =>
        if ‖r.2 - Vc (fun i => ((c i : ℤ) : ZMod P)) (toφ r.1) ((t : ℤ) : ZMod P)‖ < 1 / 4 then 0 else 1)) ≤ eC)
    (eS : ℕ → ℝ) (hS : ∀ r ∈ List.range n, E (st r) (fun o => if StageOK c P t r o then 0 else 1) ≤ eS r) :
    E (targetRun chk st toφ dec) (fun v => if TGood c t v then 0 else 1) ≤ eC + ((List.range n).map eS).sum := by
  set bC : Option (Φ × ℂ) → ℝ := fun o => o.elim 1 (fun r =>
    if ‖r.2 - Vc (fun i => ((c i : ℤ) : ZMod P)) (toφ r.1) ((t : ℤ) : ZMod P)‖ < 1 / 4 then 0 else 1) with hbC
  have hbC0 : ∀ o, 0 ≤ bC o := fun o => by cases o <;> simp only [hbC, Option.elim] <;> (try split_ifs) <;> norm_num
  have step : ∀ oc : Option (Φ × ℂ), E (Prog.bind (seqL (w := w) (List.range n) st) fun rs =>
      (ret (oc.elim false fun r => tVerdict dec rs (toφ r.1) r.2) : Prog (BitVec w) Bool))
      (fun v => if TGood c t v then 0 else 1) ≤ bC oc + ((List.range n).map eS).sum := by
    intro oc
    rw [E_bind]; simp only [E_ret]
    have hU := seqL_union (w := w) st (fun r o => StageOK c P t r o) eS (List.range n) hS
    calc E (seqL (w := w) (List.range n) st)
          (fun rs => if TGood c t (oc.elim false fun r => tVerdict dec rs (toφ r.1) r.2) then (0 : ℝ) else 1)
        ≤ E (seqL (w := w) (List.range n) st)
          (fun rs => bC oc + if ∀ r ∈ rs, StageOK c P t r.1 r.2 then (0 : ℝ) else 1) := by
          refine E_mono_allQ _ _ (allQ_seqL st (List.range n)) fun rs hrs => ?_
          by_cases hall : ∀ r ∈ rs, StageOK c P t r.1 r.2
          · rw [if_pos hall, add_zero]
            cases oc with
            | none =>
              simp only [hbC, Option.elim]
              by_cases hg : TGood c t false <;> simp [hg]
            | some r =>
              by_cases hz : ‖r.2 - Vc (fun i => ((c i : ℤ) : ZMod P)) (toφ r.1) ((t : ℤ) : ZMod P)‖ < 1 / 4
              · have := tVerdict_sound hn c t dec hdec rs hrs hall (toφ r.1) r.2 hz
                have hT : TGood c t (tVerdict dec rs (toφ r.1) r.2) := this
                simp only [Option.elim]
                simp only [hT, if_true]; exact hbC0 _
              · simp only [hbC, Option.elim, if_neg hz]
                by_cases hg : TGood c t (tVerdict dec rs (toφ r.1) r.2) <;> simp [hg]
          · rw [if_neg hall]
            have := hbC0 oc
            have : (if TGood c t (oc.elim false fun r => tVerdict dec rs (toφ r.1) r.2) then (0 : ℝ) else 1) ≤ 1 := by
              by_cases hg : TGood c t (oc.elim false fun r => tVerdict dec rs (toφ r.1) r.2) <;> simp [hg]
            linarith
      _ = bC oc + E (seqL (w := w) (List.range n) st)
          (fun rs => if ∀ r ∈ rs, StageOK c P t r.1 r.2 then (0 : ℝ) else 1) := by
          rw [E_add, E_const]
      _ ≤ bC oc + ((List.range n).map eS).sum := by linarith
  unfold targetRun
  rw [E_bind]
  calc E chk (fun oc => E (Prog.bind (seqL (w := w) (List.range n) st) fun rs =>
          (ret (oc.elim false fun r => tVerdict dec rs (toφ r.1) r.2) : Prog (BitVec w) Bool))
          (fun v => if TGood c t v then 0 else 1))
      ≤ E chk (fun oc => bC oc + ((List.range n).map eS).sum) := E_mono _ step
    _ = E chk bC + ((List.range n).map eS).sum := by rw [E_add, E_const]
    _ ≤ eC + ((List.range n).map eS).sum := by linarith

end

/-! ## All targets -/

section
variable {n : ℕ} (N : ℕ)

/-- Run every target `j ≤ n N` and answer yes if any says yes. -/
def allRun (n : ℕ) (tr : ℕ → Prog (BitVec w) Bool) : Prog (BitVec w) Bool :=
  Prog.bind (seqL (List.range (n * N + 1)) tr) fun vs => ret (vs.any fun r => r.2)

theorem all_targets_list (a : Fin n → ℤ) (u : Fin n → Fin (N + 1)) (s : ℤ) (vs : List (ℕ × Bool))
    (hvs : vs.map Prod.fst = List.range (n * N + 1))
    (hgood : ∀ r ∈ vs, TGood (cOf N a u) (tOf n N s r.1) r.2)
    (hiso : (univ.filter fun I : Finset (Fin n) => ∑ i ∈ I, a i = s).Nonempty →
      ∃ I ∈ univ.filter (fun I : Finset (Fin n) => ∑ i ∈ I, a i = s),
        ∀ J ∈ univ.filter (fun I : Finset (Fin n) => ∑ i ∈ I, a i = s), tw u J ≤ tw u I → J = I) :
    vs.any (fun r => r.2) = true ↔ ∃ I : Finset (Fin n), ∑ i ∈ I, a i = s := by
  constructor
  · intro h
    obtain ⟨r, hr, hv⟩ := List.any_eq_true.mp h
    have hj : r.1 ≤ n * N := by
      have : r.1 ∈ vs.map Prod.fst := List.mem_map.2 ⟨r, hr, rfl⟩
      rw [hvs, List.mem_range] at this; omega
    obtain ⟨I, hI⟩ := (hgood r hr).1 hv
    exact ⟨I, ((exact_iff N a u s r.1 hj I).1 hI).1⟩
  · rintro ⟨I0, hI0⟩
    obtain ⟨I, hIF, hmin⟩ := hiso ⟨I0, by simp [hI0]⟩
    rw [mem_filter] at hIF
    have hj := tw_le N u I
    have : tw u I ∈ vs.map Prod.fst := by rw [hvs, List.mem_range]; omega
    obtain ⟨r, hr, hr1⟩ := List.mem_map.1 this
    refine List.any_eq_true.mpr ⟨r, hr, (hgood r hr).2 ⟨I, ?_, ?_⟩⟩
    · rw [hr1]; exact (exact_iff N a u s _ hj I).2 ⟨hIF.2, rfl⟩
    · intro J hJ
      rw [hr1] at hJ
      have := (exact_iff N a u s _ hj J).1 hJ
      exact hmin J (by simp [this.1]) this.2.le

open Classical in
/-- With a unique lightest solution, all targets together err at most the sum of the targets' errors. -/
theorem allRun_err (a : Fin n → ℤ) (u : Fin n → Fin (N + 1)) (s : ℤ) (tr : ℕ → Prog (BitVec w) Bool)
    (hiso : (univ.filter fun I : Finset (Fin n) => ∑ i ∈ I, a i = s).Nonempty →
      ∃ I ∈ univ.filter (fun I : Finset (Fin n) => ∑ i ∈ I, a i = s),
        ∀ J ∈ univ.filter (fun I : Finset (Fin n) => ∑ i ∈ I, a i = s), tw u J ≤ tw u I → J = I)
    (eT : ℕ → ℝ) (hT : ∀ j ∈ List.range (n * N + 1),
      E (tr j) (fun v => if TGood (cOf N a u) (tOf n N s j) v then 0 else 1) ≤ eT j) :
    E (allRun N n tr) (fun v => if (v = true ↔ ∃ I : Finset (Fin n), ∑ i ∈ I, a i = s) then 0 else 1) ≤
      ((List.range (n * N + 1)).map eT).sum := by
  unfold allRun
  rw [E_bind]; simp only [E_ret]
  have hU := seqL_union (w := w) tr (fun j v => TGood (cOf N a u) (tOf n N s j) v) eT _ hT
  refine le_trans (E_mono_allQ _ _ (allQ_seqL tr _) fun vs hvs => ?_) hU
  by_cases hall : ∀ r ∈ vs, TGood (cOf N a u) (tOf n N s r.1) r.2
  · rw [if_pos (all_targets_list N a u s vs hvs hall hiso)]; split_ifs <;> norm_num
  · rw [if_neg hall]; split_ifs <;> norm_num

end

end SS.Fast

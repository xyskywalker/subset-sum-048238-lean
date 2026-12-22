import Submission.Fast.Impl.Lang

/-!
# The compiler is correct

`compile_ok`: if `BS s σ o c` and memory holds `σ`, the compiled code (placed anywhere in the program) reaches
the end of the code with memory holding the new state in exactly `c` steps, or gives the verdict within `c`
steps.
-/

open BigOSpeedrun.SubsetSum

namespace SS.Fast.Impl

variable (E : Env) (L : Lay E) (P : List Instr) (ρw : ℕ → BitVec E.w) (hρ : ∀ r, (ρw r).toNat = E.ρ r)

/-- What a run of compiled code does. -/
def Sim (s : Stmt) (σ : St) (o : Out) (c : ℕ) : Prop :=
  ∀ pc (m : ℕ → BitVec E.w), Contains P pc (compile s pc) → Rep E σ m →
    (∀ σ', o = .ok σ' → ∃ m', Reach P ρw c ⟨pc, σ.pos, m⟩ ⟨pc + len s, σ'.pos, m'⟩ ∧ Rep E σ' m') ∧
    (∀ b, o = .halt b → ∀ t, c ≤ t → ex P ρw t ⟨pc, σ.pos, m⟩ = some b)

section
variable {E}

theorem reg_val {σ : St} {m : ℕ → BitVec E.w} (h : Rep E σ m) {j : ℕ} (hj : RegR E j) : (m j).toNat = σ.reg j :=
  h.2.1 j hj.1 hj.2

theorem lt_val {σ : St} {m : ℕ → BitVec E.w} (h : Rep E σ m) {i j : ℕ} (hi : RegR E i) (hj : RegR E j) :
    m i < m j ↔ σ.reg i < σ.reg j := by
  rw [BitVec.lt_def, reg_val h hi, reg_val h hj]

theorem zero_lt_one_m (L : Lay E) {σ : St} {m : ℕ → BitVec E.w} (h : Rep E σ m) : m 0 < m 1 := by
  rw [BitVec.lt_def, h.2.1 0 (by have := L.SA; have : bB = 100000 := rfl; omega) (by omega), h.2.1 1 (by have := L.SA; have : bB = 100000 := rfl; omega) (by omega),
    h.1.1, h.1.2.1]; omega

end

include L hρ in
theorem compile_ok {s : Stmt} {σ : St} {o : Out} {c : ℕ} (hbs : BS E s σ o c) (hwf : WF E s) :
    Sim E P ρw s σ o c := by
  induction hbs with
  | op o i j k σ =>
    intro pc m hc hm
    obtain ⟨hi, hj, hk⟩ := hwf
    have hs := step_opI (ρ := ρw) (r := σ.pos) (m := m) (by simpa [compile] using hc.get 0 (by simp [compile]))
    refine ⟨fun σ' ho => ?_, fun b ho => by cases ho⟩
    cases ho
    refine ⟨_, Reach.single hs, ?_⟩
    have := rep_set E L hm hi (bop o (m j) (m k))
    rwa [toNat_bop, reg_val hm hj, reg_val hm hk] at this
  | one i σ =>
    intro pc m hc hm
    have hs := step_one (ρ := ρw) (r := σ.pos) (m := m) (by simpa [compile] using hc.get 0 (by simp [compile]))
    refine ⟨fun σ' ho => ?_, fun b ho => by cases ho⟩
    cases ho
    refine ⟨_, Reach.single hs, ?_⟩
    have := rep_set E L hm hwf 1
    rwa [show (1 : BitVec E.w).toNat = 1 % 2 ^ E.w from BitVec.toNat_ofNat _ _] at this
  | ld i a j σ hb =>
    intro pc m hc hm
    obtain ⟨hi, ha, hj⟩ := hwf
    refine ⟨fun σ' ho => ?_, fun b ho => by cases ho⟩
    cases ho
    have hS := L.Sw; have hSA := L.SA; have hbB : bB = 100000 := rfl; have hw := pow_w E.w L.w1
    have h3 : (m 3).toNat = E.A := by rw [hm.2.1 3 (by omega) (by omega)]; exact hm.1.2.2.1
    have hb' : (m (bB + a)).toNat = 2 ^ (E.w - 1) + a := by
      rw [hm.2.1 (bB + a) (by omega) (by omega)]; exact hm.1.2.2.2 a ha
    have hjv := reg_val hm hj
    set m1 := upd m 2 (m j * m 3) with hm1
    have hs1 := step_mul (ρ := ρw) (r := σ.pos) (m := m) (by simpa [compile] using hc.get 0 (by simp [compile]))
    have v1 : (m1 2).toNat = E.A * σ.reg j := by
      rw [hm1, upd]; simp only [if_true]
      rw [BitVec.toNat_mul, hjv, h3, Nat.mod_eq_of_lt (by nlinarith)]; ring
    set m2 := upd m1 2 (m1 2 + m1 (bB + a)) with hm2
    have hs2 := step_add (ρ := ρw) (r := σ.pos) (m := m1) (pc := pc + 1) (hc.get 1 (by simp [compile]))
    have e4 : m1 (bB + a) = m (bB + a) := by rw [hm1, upd, if_neg (by omega)]
    have v2 : (m2 2).toNat = 2 ^ (E.w - 1) + E.A * σ.reg j + a := by
      rw [hm2, upd]; simp only [if_true]
      rw [BitVec.toNat_add, v1, e4, hb', Nat.mod_eq_of_lt (by nlinarith)]; ring
    set addr := 2 ^ (E.w - 1) + E.A * σ.reg j + a
    have hs3 := step_load (ρ := ρw) (r := σ.pos) (m := m2) (pc := pc + 1 + 1) (i := i) (j := 2)
      (hc.get 2 (by simp [compile]))
    have ea : m2 addr = m addr := by
      rw [hm2, upd, if_neg (by omega), hm1, upd, if_neg (by omega)]
    have hr2 : Rep E σ m2 := rep_scratch E L (rep_scratch E L hm _) _
    refine ⟨_, ⟨_, hs1, _, hs2, _, hs3, rfl⟩, ?_⟩
    have hv : m2 (m2 2).toNat = m addr := by rw [v2, ea]
    have := rep_set E L hr2 hi (m addr)
    rw [hm.2.2.1 a ha (σ.reg j) hb] at this
    rw [hv]; simpa [len, Nat.add_assoc] using this
  | st a j i σ hb =>
    intro pc m hc hm
    obtain ⟨ha, hj, hi⟩ := hwf
    refine ⟨fun σ' ho => ?_, fun b ho => by cases ho⟩
    cases ho
    have hS := L.Sw; have hSA := L.SA; have hbB : bB = 100000 := rfl; have hw := pow_w E.w L.w1
    have h3 : (m 3).toNat = E.A := by rw [hm.2.1 3 (by omega) (by omega)]; exact hm.1.2.2.1
    have hb' : (m (bB + a)).toNat = 2 ^ (E.w - 1) + a := by
      rw [hm.2.1 (bB + a) (by omega) (by omega)]; exact hm.1.2.2.2 a ha
    have hjv := reg_val hm hj
    set m1 := upd m 2 (m j * m 3) with hm1
    have hs1 := step_mul (ρ := ρw) (r := σ.pos) (m := m) (by simpa [compile] using hc.get 0 (by simp [compile]))
    have v1 : (m1 2).toNat = E.A * σ.reg j := by
      rw [hm1, upd]; simp only [if_true]
      rw [BitVec.toNat_mul, hjv, h3, Nat.mod_eq_of_lt (by nlinarith)]; ring
    set m2 := upd m1 2 (m1 2 + m1 (bB + a)) with hm2
    have hs2 := step_add (ρ := ρw) (r := σ.pos) (m := m1) (pc := pc + 1) (hc.get 1 (by simp [compile]))
    have e4 : m1 (bB + a) = m (bB + a) := by rw [hm1, upd, if_neg (by omega)]
    have v2 : (m2 2).toNat = 2 ^ (E.w - 1) + E.A * σ.reg j + a := by
      rw [hm2, upd]; simp only [if_true]
      rw [BitVec.toNat_add, v1, e4, hb', Nat.mod_eq_of_lt (by nlinarith)]; ring
    have hs3 := step_store (ρ := ρw) (r := σ.pos) (m := m2) (pc := pc + 1 + 1) (i := 2) (j := i)
      (hc.get 2 (by simp [compile]))
    have ei : m2 i = m i := by
      rw [hm2, upd, if_neg hi.2, hm1, upd, if_neg hi.2]
    have hr2 : Rep E σ m2 := rep_scratch E L (rep_scratch E L hm _) _
    refine ⟨_, ⟨_, hs1, _, hs2, _, hs3, rfl⟩, ?_⟩
    have := rep_setA E L hr2 ha hb (m2 i)
    rw [show (m2 i).toNat = σ.reg i by rw [ei]; exact reg_val hm hi, ← v2] at this
    simpa [len, Nat.add_assoc] using this
  | ldro i j σ h1 h2 =>
    intro pc m hc hm
    obtain ⟨hi, hj⟩ := hwf
    have hs := step_load (ρ := ρw) (r := σ.pos) (m := m) (i := i) (j := j) (by simpa [compile] using hc.get 0 (by simp [compile]))
    refine ⟨fun σ' ho => ?_, fun b ho => by cases ho⟩
    cases ho
    refine ⟨_, Reach.single hs, ?_⟩
    have := rep_set E L hm hi (m (m j).toNat)
    rw [reg_val hm hj, hm.2.2.2 _ h1 h2] at this
    rw [reg_val hm hj]; exact this
  | rand i σ =>
    intro pc m hc hm
    have hs := step_rand (ρ := ρw) (r := σ.pos) (m := m) (i := i) (by simpa [compile] using hc.get 0 (by simp [compile]))
    refine ⟨fun σ' ho => ?_, fun b ho => by cases ho⟩
    cases ho
    refine ⟨_, Reach.single hs, ?_⟩
    have := rep_set E L hm hwf (ρw σ.pos)
    rw [hρ] at this
    exact this
  | seqOk s t σ σ' o c c' _ _ ih1 ih2 =>
    intro pc m hc hm
    obtain ⟨w1, w2⟩ := hwf
    have hc1 := hc.append_left
    have hc2 := hc.append_right; rw [length_compile] at hc2
    obtain ⟨m', hr1, hm'⟩ := (ih1 w1 pc m hc1 hm).1 σ' rfl
    have ih2' := ih2 w2 (pc + len s) m' hc2 hm'
    refine ⟨fun σ'' ho => ?_, fun b ho f hf => ?_⟩
    · obtain ⟨m'', hr2, hm''⟩ := ih2'.1 σ'' ho
      refine ⟨m'', ?_, hm''⟩
      have := hr1.trans hr2
      simpa [len, Nat.add_assoc] using this
    · obtain ⟨f', rfl⟩ : ∃ f', f = c + f' := ⟨f - c, by omega⟩
      rw [ex_reach hr1]
      exact ih2'.2 b ho f' (by omega)
  | seqHalt s t σ b c _ ih =>
    intro pc m hc hm
    refine ⟨fun σ' ho => (by cases ho), fun b' ho => ?_⟩
    cases ho
    exact (ih hwf.1 pc m hc.append_left hm).2 b rfl
  | iteT i j s t σ o c hlt _ ih =>
    intro pc m hc hm
    obtain ⟨hi, hj, ws, wt⟩ := hwf
    have hs := step_blt (ρ := ρw) (r := σ.pos) (m := m) (by simpa [compile] using hc.get 0 (by simp [compile]))
    rw [if_pos ((lt_val hm hi hj).2 hlt)] at hs
    have hcs : Contains P (pc + 2 + len t) (compile s (pc + 2 + len t)) := by
      have := hc.append_right; simp only [List.length_append, List.length_cons, List.length_nil,
        length_compile] at this
      rw [show pc + (0 + 1 + len t + 1) = pc + 2 + len t by omega] at this
      exact this
    have ih' := ih ws (pc + 2 + len t) m hcs hm
    refine ⟨fun σ' ho => ?_, fun b ho t' ht' => ?_⟩
    · obtain ⟨m', hr, hm'⟩ := ih'.1 σ' ho
      refine ⟨m', ?_, hm'⟩
      have := (Reach.single hs).trans hr
      rw [show 1 + c = c + 1 by omega] at this
      simpa [len, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using this
    · obtain ⟨t'', rfl⟩ : ∃ t'', t' = 1 + t'' := ⟨t' - 1, by omega⟩
      rw [ex_reach (Reach.single hs)]
      exact ih'.2 b ho t'' (by omega)
  | iteF i j s t σ o c hlt _ ih =>
    intro pc m hc hm
    obtain ⟨hi, hj, ws, wt⟩ := hwf
    have hs := step_blt (ρ := ρw) (r := σ.pos) (m := m) (by simpa [compile] using hc.get 0 (by simp [compile]))
    rw [if_neg (fun h => hlt ((lt_val hm hi hj).1 h))] at hs
    have hct : Contains P (pc + 1) (compile t (pc + 1)) := by
      have := hc.append_left.append_left.append_right
      simpa using this
    have ih' := ih wt (pc + 1) m hct hm
    refine ⟨fun σ' ho => ?_, fun b ho t' ht' => ?_⟩
    · obtain ⟨m', hr, hm'⟩ := ih'.1 σ' ho
      have hj2 : P.getD (pc + 1 + len t) .reject = .blt 0 1 (pc + 2 + len t + len s) := by
        have h' : Contains P pc ([Instr.blt i j (pc + 2 + len t)] ++ compile t (pc + 1) ++
            [.blt 0 1 (pc + 2 + len t + len s)]) := hc.append_left
        have := h'.append_right.get 0 (by simp)
        simpa [length_compile, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using this
      have hs2 := step_blt (ρ := ρw) (r := σ'.pos) (m := m') hj2
      rw [if_pos (zero_lt_one_m L hm')] at hs2
      refine ⟨m', ?_, hm'⟩
      have := ((Reach.single hs).trans hr).trans (Reach.single hs2)
      rw [show 1 + c + 1 = c + 2 by omega] at this
      simpa [len, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using this
    · obtain ⟨t'', rfl⟩ : ∃ t'', t' = 1 + t'' := ⟨t' - 1, by omega⟩
      rw [ex_reach (Reach.single hs)]
      exact ih'.2 b ho t'' (by omega)
  | loopF i j s σ hlt =>
    intro pc m hc hm
    obtain ⟨hi, hj, ws⟩ := hwf
    have hs := step_blt (ρ := ρw) (r := σ.pos) (m := m) (by simpa [compile] using hc.get 0 (by simp [compile]))
    rw [if_neg (fun h => hlt ((lt_val hm hi hj).1 h))] at hs
    have hs2 := step_blt (ρ := ρw) (r := σ.pos) (m := m) (pc := pc + 1) (hc.get 1 (by simp [compile]))
    rw [if_pos (zero_lt_one_m L hm)] at hs2
    refine ⟨fun σ' ho => ?_, fun b ho => by cases ho⟩
    cases ho
    refine ⟨m, ?_, hm⟩
    have := (Reach.single hs).trans (Reach.single hs2)
    simpa [len, Nat.add_assoc] using this
  | loopT i j s σ σ' o c c' hlt _ _ ih1 ih2 =>
    intro pc m hc hm
    obtain ⟨hi, hj, ws⟩ := hwf
    have hs := step_blt (ρ := ρw) (r := σ.pos) (m := m) (by simpa [compile] using hc.get 0 (by simp [compile]))
    rw [if_pos ((lt_val hm hi hj).2 hlt)] at hs
    have hcs : Contains P (pc + 2) (compile s (pc + 2)) := by
      have := hc.append_left.append_right
      simpa using this
    obtain ⟨m', hr1, hm'⟩ := (ih1 ws (pc + 2) m hcs hm).1 σ' rfl
    have hj2 : P.getD (pc + 2 + len s) .reject = .blt 0 1 pc := by
      have h' : Contains P pc ([Instr.blt i j (pc + 2), .blt 0 1 (pc + 3 + len s)] ++ compile s (pc + 2) ++
          [.blt 0 1 pc]) := hc
      have := h'.append_right.get 0 (by simp)
      simp only [List.length_append, List.length_cons, List.length_nil, length_compile] at this
      rw [show pc + (0 + 1 + 1 + len s) + 0 = pc + 2 + len s by omega] at this
      exact this
    have hs2 := step_blt (ρ := ρw) (r := σ'.pos) (m := m') hj2
    rw [if_pos (zero_lt_one_m L hm')] at hs2
    have hback := ((Reach.single hs).trans hr1).trans (Reach.single hs2)
    have ih2' := ih2 ⟨hi, hj, ws⟩ pc m' hc hm'
    refine ⟨fun σ'' ho => ?_, fun b ho t' ht' => ?_⟩
    · obtain ⟨m'', hr2, hm''⟩ := ih2'.1 σ'' ho
      refine ⟨m'', ?_, hm''⟩
      have := hback.trans hr2
      rw [show 1 + c + 1 + c' = c + 2 + c' by omega] at this
      exact this
    · obtain ⟨t'', rfl⟩ : ∃ t'', t' = (1 + c + 1) + t'' := ⟨t' - (c + 2), by omega⟩
      rw [ex_reach hback]
      exact ih2'.2 b ho t'' (by omega)
  | loopH i j s σ b c hlt _ ih =>
    intro pc m hc hm
    obtain ⟨hi, hj, ws⟩ := hwf
    have hs := step_blt (ρ := ρw) (r := σ.pos) (m := m) (by simpa [compile] using hc.get 0 (by simp [compile]))
    rw [if_pos ((lt_val hm hi hj).2 hlt)] at hs
    have hcs : Contains P (pc + 2) (compile s (pc + 2)) := by
      have := hc.append_left.append_right
      simpa using this
    have ih' := ih ws (pc + 2) m hcs hm
    refine ⟨fun σ' ho => (by cases ho), fun b' ho t' ht' => ?_⟩
    obtain ⟨t'', rfl⟩ : ∃ t'', t' = 1 + t'' := ⟨t' - 1, by omega⟩
    rw [ex_reach (Reach.single hs)]
    exact ih'.2 b' ho t'' (by omega)
  | halt b σ =>
    intro pc m hc hm
    refine ⟨fun σ' ho => (by cases ho), fun b' ho t ht => ?_⟩
    cases ho
    obtain ⟨t', rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by omega⟩
    have hs := step_halt (ρ := ρw) (r := σ.pos) (m := m) (b := b) (by simpa [compile] using hc.get 0 (by simp [compile]))
    rw [ex_succ, hs]
  | skip σ =>
    intro pc m hc hm
    refine ⟨fun σ' ho => ?_, fun b ho => by cases ho⟩
    cases ho
    exact ⟨m, rfl, hm⟩

end SS.Fast.Impl

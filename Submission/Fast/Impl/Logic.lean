import Submission.Fast.Impl.Compile
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Reasoning about programs of the structured language

`Ok s σ σ' C`: `s` takes `σ` to `σ'` in at most `C` steps. `Hl s σ b C`: `s` gives verdict `b` within `C` steps.
Rules for sequencing, conditionals and loops (a loop is described by the states it passes through).
-/

namespace SS.Fast.Impl

variable {E : Env}

def Ok (E : Env) (s : Stmt) (σ σ' : St) (C : ℕ) : Prop := ∃ c ≤ C, BS E s σ (.ok σ') c
def Hl (E : Env) (s : Stmt) (σ : St) (b : Bool) (C : ℕ) : Prop := ∃ c ≤ C, BS E s σ (.halt b) c

/-- The outcome of a statement: a state, or a verdict. -/
def Res' (E : Env) (s : Stmt) (σ : St) (o : Out) (C : ℕ) : Prop := ∃ c ≤ C, BS E s σ o c

theorem Ok.mono {s : Stmt} {σ σ' : St} {C C' : ℕ} (h : Ok E s σ σ' C) (hC : C ≤ C') : Ok E s σ σ' C' := by
  obtain ⟨c, hc, h⟩ := h; exact ⟨c, by omega, h⟩

theorem Hl.mono {s : Stmt} {σ : St} {b : Bool} {C C' : ℕ} (h : Hl E s σ b C) (hC : C ≤ C') : Hl E s σ b C' := by
  obtain ⟨c, hc, h⟩ := h; exact ⟨c, by omega, h⟩

theorem Ok.seq {s t : Stmt} {σ σ' σ'' : St} {C C' : ℕ} (h1 : Ok E s σ σ' C) (h2 : Ok E t σ' σ'' C') :
    Ok E (.seq s t) σ σ'' (C + C') := by
  obtain ⟨c, hc, h1⟩ := h1; obtain ⟨c', hc', h2⟩ := h2
  exact ⟨c + c', by omega, .seqOk _ _ _ _ _ _ _ h1 h2⟩

theorem Hl.seq_ok {s t : Stmt} {σ σ' : St} {b : Bool} {C C' : ℕ} (h1 : Ok E s σ σ' C) (h2 : Hl E t σ' b C') :
    Hl E (.seq s t) σ b (C + C') := by
  obtain ⟨c, hc, h1⟩ := h1; obtain ⟨c', hc', h2⟩ := h2
  exact ⟨c + c', by omega, .seqOk _ _ _ _ _ _ _ h1 h2⟩

theorem Hl.seq_halt {s t : Stmt} {σ : St} {b : Bool} {C : ℕ} (h1 : Hl E s σ b C) :
    Hl E (.seq s t) σ b C := by
  obtain ⟨c, hc, h1⟩ := h1
  exact ⟨c, hc, .seqHalt _ _ _ _ _ h1⟩

theorem Ok.iteT {i j : ℕ} {s t : Stmt} {σ σ' : St} {C : ℕ} (hc : σ.reg i < σ.reg j) (h : Ok E s σ σ' C) :
    Ok E (.ite i j s t) σ σ' (C + 2) := by
  obtain ⟨c, hc', h⟩ := h; exact ⟨c + 1, by omega, .iteT _ _ _ _ _ _ _ hc h⟩

theorem Ok.iteF {i j : ℕ} {s t : Stmt} {σ σ' : St} {C : ℕ} (hc : ¬ σ.reg i < σ.reg j) (h : Ok E t σ σ' C) :
    Ok E (.ite i j s t) σ σ' (C + 2) := by
  obtain ⟨c, hc', h⟩ := h; exact ⟨c + 2, by omega, .iteF _ _ _ _ _ _ _ hc h⟩

theorem Hl.iteT {i j : ℕ} {s t : Stmt} {σ : St} {b : Bool} {C : ℕ} (hc : σ.reg i < σ.reg j) (h : Hl E s σ b C) :
    Hl E (.ite i j s t) σ b (C + 2) := by
  obtain ⟨c, hc', h⟩ := h; exact ⟨c + 1, by omega, .iteT _ _ _ _ _ _ _ hc h⟩

theorem Hl.iteF {i j : ℕ} {s t : Stmt} {σ : St} {b : Bool} {C : ℕ} (hc : ¬ σ.reg i < σ.reg j) (h : Hl E t σ b C) :
    Hl E (.ite i j s t) σ b (C + 2) := by
  obtain ⟨c, hc', h⟩ := h; exact ⟨c + 2, by omega, .iteF _ _ _ _ _ _ _ hc h⟩

theorem Ok.skip (σ : St) : Ok E .skip σ σ 0 := ⟨0, le_rfl, .skip σ⟩

theorem Hl.halt (σ : St) (b : Bool) : Hl E (.halt b) σ b 1 := ⟨1, le_rfl, .halt b σ⟩

/-- A loop through the states `g 0, …, g N`: the test holds before each pass and fails at the end. -/
theorem Ok.loop {i j : ℕ} {s : Stmt} (g : ℕ → St) (C : ℕ → ℕ) :
    ∀ (N : ℕ) (k : ℕ), (∀ m < N, (g (k + m)).reg i < (g (k + m)).reg j) → ¬ (g (k + N)).reg i < (g (k + N)).reg j →
      (∀ m < N, Ok E s (g (k + m)) (g (k + m + 1)) (C (k + m))) →
      Ok E (.loop i j s) (g k) (g (k + N)) (∑ m ∈ Finset.range N, (C (k + m) + 2) + 2)
  | 0, k, _, hend, _ => ⟨2, by simp, by simpa using BS.loopF i j s (g k) (by simpa using hend)⟩
  | N + 1, k, hlt, hend, hb => by
    have ih := Ok.loop g C N (k + 1) (fun m hm => by
        have := hlt (m + 1) (by omega); rwa [show k + (m + 1) = k + 1 + m by omega] at this)
      (by rwa [show k + 1 + N = k + (N + 1) by omega]) (fun m hm => by
        have := hb (m + 1) (by omega)
        rwa [show k + (m + 1) = k + 1 + m by omega] at this)
    obtain ⟨c1, hc1, h1⟩ := hb 0 (by omega)
    obtain ⟨c2, hc2, h2⟩ := ih
    simp only [Nat.add_zero] at h1 hc1
    rw [show k + 1 + N = k + (N + 1) by omega] at h2
    refine ⟨c1 + 2 + c2, ?_, .loopT i j s _ _ _ _ _ (by simpa using hlt 0 (by omega)) h1 h2⟩
    rw [Finset.sum_range_succ']
    have e : ∑ m ∈ Finset.range N, (C (k + (m + 1)) + 2) = ∑ m ∈ Finset.range N, (C (k + 1 + m) + 2) :=
      Finset.sum_congr rfl fun m _ => by rw [show k + (m + 1) = k + 1 + m by omega]
    rw [e]; simp only [Nat.add_zero]; omega

/-- The loop with a constant cost bound per pass. -/
theorem Ok.loop' {i j : ℕ} {s : Stmt} (g : ℕ → St) (N C : ℕ)
    (hlt : ∀ m < N, (g m).reg i < (g m).reg j) (hend : ¬ (g N).reg i < (g N).reg j)
    (hb : ∀ m < N, Ok E s (g m) (g (m + 1)) C) :
    Ok E (.loop i j s) (g 0) (g N) (N * (C + 2) + 2) := by
  have := Ok.loop (E := E) (i := i) (j := j) (s := s) g (fun _ => C) N 0 (by simpa using hlt) (by simpa using hend)
    (by simpa using hb)
  simp only [Nat.zero_add, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at this
  exact this

/-- A loop whose pass `N` halts. -/
theorem Hl.loop {i j : ℕ} {s : Stmt} (g : ℕ → St) (C : ℕ → ℕ) (b : Bool) (Ch : ℕ) :
    ∀ (N : ℕ) (k : ℕ), (∀ m ≤ N, (g (k + m)).reg i < (g (k + m)).reg j) →
      (∀ m < N, Ok E s (g (k + m)) (g (k + m + 1)) (C (k + m))) → Hl E s (g (k + N)) b Ch →
      Hl E (.loop i j s) (g k) b (∑ m ∈ Finset.range N, (C (k + m) + 2) + Ch + 1)
  | 0, k, hlt, _, hh => by
    obtain ⟨c, hc, h⟩ := hh
    exact ⟨c + 1, by simp; omega, .loopH i j s _ _ _ (by simpa using hlt 0 le_rfl) (by simpa using h)⟩
  | N + 1, k, hlt, hb, hh => by
    have ih := Hl.loop g C b Ch N (k + 1) (fun m hm => by
        have := hlt (m + 1) (by omega); rwa [show k + (m + 1) = k + 1 + m by omega] at this)
      (fun m hm => by
        have := hb (m + 1) (by omega)
        rwa [show k + (m + 1) = k + 1 + m by omega] at this)
      (by rwa [show k + 1 + N = k + (N + 1) by omega])
    obtain ⟨c1, hc1, h1⟩ := hb 0 (by omega)
    obtain ⟨c2, hc2, h2⟩ := ih
    simp only [Nat.add_zero] at h1 hc1
    refine ⟨c1 + 2 + c2, ?_, .loopT i j s _ _ _ _ _ (by simpa using hlt 0 (by omega)) h1 h2⟩
    rw [Finset.sum_range_succ']
    have e : ∑ m ∈ Finset.range N, (C (k + (m + 1)) + 2) = ∑ m ∈ Finset.range N, (C (k + 1 + m) + 2) :=
      Finset.sum_congr rfl fun m _ => by rw [show k + (m + 1) = k + 1 + m by omega]
    rw [e]; simp only [Nat.add_zero]; omega

theorem Ok.loop_exit {i j : ℕ} {s : Stmt} {σ : St} (h : ¬ σ.reg i < σ.reg j) : Ok E (.loop i j s) σ σ 2 :=
  ⟨2, le_rfl, .loopF i j s σ h⟩

theorem Ok.loop_step {i j : ℕ} {s : Stmt} {σ σ₁ σ₂ : St} {C₁ C₂ : ℕ} (h : σ.reg i < σ.reg j)
    (h₁ : Ok E s σ σ₁ C₁) (h₂ : Ok E (.loop i j s) σ₁ σ₂ C₂) : Ok E (.loop i j s) σ σ₂ (C₁ + 2 + C₂) := by
  obtain ⟨c₁, hc₁, h₁⟩ := h₁; obtain ⟨c₂, hc₂, h₂⟩ := h₂
  exact ⟨c₁ + 2 + c₂, by omega, .loopT i j s _ _ _ _ _ h h₁ h₂⟩

theorem Hl.loop_step {i j : ℕ} {s : Stmt} {σ σ₁ : St} {b : Bool} {C₁ C₂ : ℕ} (h : σ.reg i < σ.reg j)
    (h₁ : Ok E s σ σ₁ C₁) (h₂ : Hl E (.loop i j s) σ₁ b C₂) : Hl E (.loop i j s) σ b (C₁ + 2 + C₂) := by
  obtain ⟨c₁, hc₁, h₁⟩ := h₁; obtain ⟨c₂, hc₂, h₂⟩ := h₂
  exact ⟨c₁ + 2 + c₂, by omega, .loopT i j s _ _ _ _ _ h h₁ h₂⟩

theorem Hl.loop_halt {i j : ℕ} {s : Stmt} {σ : St} {b : Bool} {C : ℕ} (h : σ.reg i < σ.reg j)
    (h₁ : Hl E s σ b C) : Hl E (.loop i j s) σ b (C + 1) := by
  obtain ⟨c, hc, h₁⟩ := h₁
  exact ⟨c + 1, by omega, .loopH i j s _ _ _ h h₁⟩

/-! ## Single statements -/

theorem Ok.op (o : Op) (i j k : ℕ) (σ : St) : Ok E (.op o i j k) σ (σ.set i (opv E.w o (σ.reg j) (σ.reg k))) 1 :=
  ⟨1, le_rfl, .op o i j k σ⟩

theorem Ok.one (i : ℕ) (σ : St) : Ok E (.one i) σ (σ.set i (1 % 2 ^ E.w)) 1 := ⟨1, le_rfl, .one i σ⟩

theorem Ok.ld (i a j : ℕ) (σ : St) (h : E.A * (σ.reg j + 1) ≤ 2 ^ (E.w - 1)) :
    Ok E (.ld i a j) σ (σ.set i (σ.arr a (σ.reg j))) 3 := ⟨3, le_rfl, .ld i a j σ h⟩

theorem Ok.st (a j i : ℕ) (σ : St) (h : E.A * (σ.reg j + 1) ≤ 2 ^ (E.w - 1)) :
    Ok E (.st a j i) σ (σ.setA a (σ.reg j) (σ.reg i)) 3 := ⟨3, le_rfl, .st a j i σ h⟩

theorem Ok.ldro (i j : ℕ) (σ : St) (h1 : E.S ≤ σ.reg j) (h2 : σ.reg j < 2 ^ (E.w - 1)) :
    Ok E (.ldro i j) σ (σ.set i (E.ro (σ.reg j))) 1 := ⟨1, le_rfl, .ldro i j σ h1 h2⟩

theorem Ok.rand (i : ℕ) (σ : St) : Ok E (.rand i) σ (σ.set i (E.ρ σ.pos)).adv 1 :=
  ⟨1, le_rfl, .rand i σ⟩

theorem Ok.congr {s : Stmt} {σ σ₁ σ₂ : St} {C : ℕ} (h : Ok E s σ σ₁ C) (e : σ₁ = σ₂) : Ok E s σ σ₂ C := e ▸ h

/-! ## Arithmetic without wrap-around -/

theorem opv_add {w x y : ℕ} (h : x + y < 2 ^ w) : opv w .add x y = x + y := Nat.mod_eq_of_lt h
theorem opv_sub {w x y : ℕ} (hy : y ≤ x) (hx : x < 2 ^ w) : opv w .sub x y = x - y := by
  show (2 ^ w - y + x) % 2 ^ w = _
  rw [show 2 ^ w - y + x = (x - y) + 2 ^ w by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
theorem opv_mul {w x y : ℕ} (h : x * y < 2 ^ w) : opv w .mul x y = x * y := Nat.mod_eq_of_lt h
theorem opv_div {w x y : ℕ} : opv w .div x y = x / y := rfl
theorem opv_rem {w x y : ℕ} : opv w .rem x y = x % y := rfl
theorem opv_shr {w x y : ℕ} : opv w .shr x y = x / 2 ^ y := Nat.shiftRight_eq_div_pow x y

theorem opv_shl {w x y : ℕ} (h : x * 2 ^ y < 2 ^ w) : opv w .shl x y = x * 2 ^ y := by
  show (x <<< y) % 2 ^ w = _
  rw [Nat.shiftLeft_eq]; exact Nat.mod_eq_of_lt h

/-- Composition of a list of statements. -/
def blk : List Stmt → Stmt
  | [] => .skip
  | [s] => s
  | s :: l => .seq s (blk l)

end SS.Fast.Impl

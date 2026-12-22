import Submission.Statement
set_option autoImplicit false

/-! # Small-step view of the statement's `exec`

`step` performs one instruction. `Reach k c c'` says `k` steps lead from `c` to `c'`
without halting. These turn reasoning about `exec` into composable pieces. -/

namespace SS
open BigOSpeedrun.SubsetSum

structure Cfg (w : Nat) where
  pc : Nat
  r : Nat
  m : Nat → BitVec w

def upd {w : Nat} (m : Nat → BitVec w) (i : Nat) (v : BitVec w) : Nat → BitVec w :=
  fun x => if x = i then v else m x

/-- One step: a new configuration, or a verdict. -/
def step {w : Nat} (P : List Instr) (ρ : Nat → BitVec w) (c : Cfg w) : Cfg w ⊕ Bool :=
  let nx (i : Nat) (v : BitVec w) : Cfg w ⊕ Bool := .inl ⟨c.pc + 1, c.r, upd c.m i v⟩
  match P.getD c.pc .reject with
  | .one i => nx i 1
  | .add i j k => nx i (c.m j + c.m k)
  | .sub i j k => nx i (c.m j - c.m k)
  | .mul i j k => nx i (c.m j * c.m k)
  | .div i j k => nx i (c.m j / c.m k)
  | .rem i j k => nx i (c.m j % c.m k)
  | .and i j k => nx i (c.m j &&& c.m k)
  | .or i j k => nx i (c.m j ||| c.m k)
  | .xor i j k => nx i (c.m j ^^^ c.m k)
  | .shl i j k => nx i (c.m j <<< c.m k)
  | .shr i j k => nx i (c.m j >>> c.m k)
  | .load i j => nx i (c.m (c.m j).toNat)
  | .store i j => nx (c.m i).toNat (c.m j)
  | .rand i => .inl ⟨c.pc + 1, c.r + 1, upd c.m i (ρ c.r)⟩
  | .blt i j l => .inl ⟨if c.m i < c.m j then l else c.pc + 1, c.r, c.m⟩
  | .accept => .inr true
  | .reject => .inr false

def ex {w : Nat} (P : List Instr) (ρ : Nat → BitVec w) (t : Nat) (c : Cfg w) : Option Bool :=
  exec P ρ t c.pc c.r c.m

theorem ex_zero {w : Nat} (P : List Instr) (ρ : Nat → BitVec w) (c : Cfg w) : ex P ρ 0 c = none := by
  simp [ex, exec]

theorem ex_succ {w : Nat} (P : List Instr) (ρ : Nat → BitVec w) (t : Nat) (c : Cfg w) :
    ex P ρ (t + 1) c = match step P ρ c with
      | .inl c' => ex P ρ t c'
      | .inr b => some b := by
  obtain ⟨pc, r, m⟩ := c
  unfold ex step
  simp only [exec]
  cases P.getD pc .reject <;> rfl

/-- `k` non-halting steps from `c` reach `c'`. -/
def Reach {w : Nat} (P : List Instr) (ρ : Nat → BitVec w) : Nat → Cfg w → Cfg w → Prop
  | 0, c, c' => c = c'
  | k + 1, c, c' => ∃ c₁, step P ρ c = .inl c₁ ∧ Reach P ρ k c₁ c'

theorem Reach.refl {w : Nat} {P : List Instr} {ρ : Nat → BitVec w} (c : Cfg w) : Reach P ρ 0 c c := rfl

theorem Reach.trans {w : Nat} {P : List Instr} {ρ : Nat → BitVec w} :
    ∀ {k₁ k₂ : Nat} {a b c : Cfg w}, Reach P ρ k₁ a b → Reach P ρ k₂ b c → Reach P ρ (k₁ + k₂) a c
  | 0, k₂, a, b, c, h₁, h₂ => by
    cases h₁; simpa using h₂
  | k₁ + 1, k₂, a, b, c, ⟨a₁, hs, h₁⟩, h₂ => by
    have := Reach.trans h₁ h₂
    rw [show k₁ + 1 + k₂ = (k₁ + k₂) + 1 by omega]
    exact ⟨a₁, hs, this⟩

theorem Reach.single {w : Nat} {P : List Instr} {ρ : Nat → BitVec w} {c c' : Cfg w}
    (h : step P ρ c = .inl c') : Reach P ρ 1 c c' := ⟨c', h, rfl⟩

theorem ex_reach {w : Nat} {P : List Instr} {ρ : Nat → BitVec w} :
    ∀ {k : Nat} {c c' : Cfg w}, Reach P ρ k c c' → ∀ t, ex P ρ (k + t) c = ex P ρ t c'
  | 0, c, c', h, t => by cases h; simp
  | k + 1, c, c', ⟨c₁, hs, h⟩, t => by
    rw [show k + 1 + t = (k + t) + 1 by omega, ex_succ, hs]
    exact ex_reach h t

/-- With more fuel a verdict stays the same. -/
theorem ex_mono {w : Nat} {P : List Instr} {ρ : Nat → BitVec w} :
    ∀ {t : Nat} {c : Cfg w} {b : Bool}, ex P ρ t c = some b → ∀ t', t ≤ t' → ex P ρ t' c = some b
  | 0, c, b, h, _, _ => by simp [ex_zero] at h
  | t + 1, c, b, h, t', ht => by
    obtain ⟨t'', rfl⟩ : ∃ t'', t' = t'' + 1 := ⟨t' - 1, by omega⟩
    rw [ex_succ] at h ⊢
    cases hs : step P ρ c with
    | inl c' => rw [hs] at h; exact ex_mono h t'' (by omega)
    | inr b' => rw [hs] at h; exact h

/-- A verdict instruction reached after `k` steps gives that verdict with fuel `k + 1`. -/
theorem ex_halt {w : Nat} {P : List Instr} {ρ : Nat → BitVec w} {k : Nat} {c c' : Cfg w} {b : Bool}
    (h : Reach P ρ k c c') (hs : step P ρ c' = .inr b) : ex P ρ (k + 1) c = some b := by
  rw [ex_reach h 1, ex_succ, hs]

end SS

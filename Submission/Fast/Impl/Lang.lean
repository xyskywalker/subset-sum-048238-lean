import Submission.Machine.Core
import Mathlib.Tactic.Set
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.SplitIfs

/-!
# A structured language over the word RAM

Registers `0 … S-1` are memory cells; arrays `0 … A-1` live interleaved above `2^(w-1)` (element `i` of
array `a` at `2^(w-1) + A i + a`); cells `S … 2^(w-1)-1` are read-only data (the saved input).
Reserved registers: `0` holds 0, `1` holds 1, `2` is the compiler's scratch, `3` holds `A`, and `bB + a` (`bB = 100000`) holds
the base `2^(w-1) + a` of array `a`. Values are natural numbers below `2^w`; every operation is the
machine's.

`BS s σ o c`: from state `σ`, statement `s` ends with outcome `o` (a new state, or a verdict) after `c` machine
steps. `compile_ok`: the compiled code does the same on the machine.
-/

open BigOSpeedrun.SubsetSum

namespace SS.Fast.Impl

inductive Op where
  | add | sub | mul | div | rem | and | or | xor | shl | shr
  deriving DecidableEq

inductive Stmt where
  | op (o : Op) (i j k : ℕ)
  | one (i : ℕ)
  | ld (i a j : ℕ)
  | st (a j i : ℕ)
  | ldro (i j : ℕ)
  | rand (i : ℕ)
  | seq (s t : Stmt)
  | ite (i j : ℕ) (s t : Stmt)
  | loop (i j : ℕ) (s : Stmt)
  | halt (b : Bool)
  | skip

structure St where
  reg : ℕ → ℕ
  arr : ℕ → ℕ → ℕ
  pos : ℕ

def St.adv (σ : St) : St := { σ with pos := σ.pos + 1 }
def St.set (σ : St) (i v : ℕ) : St := { σ with reg := fun x => if x = i then v else σ.reg x }
def St.setA (σ : St) (a i v : ℕ) : St :=
  { σ with arr := fun b k => if b = a ∧ k = i then v else σ.arr b k }

@[simp] theorem St.adv_reg (σ : St) : σ.adv.reg = σ.reg := rfl
@[simp] theorem St.adv_arr (σ : St) : σ.adv.arr = σ.arr := rfl
@[simp] theorem St.adv_pos (σ : St) : σ.adv.pos = σ.pos + 1 := rfl
@[simp] theorem St.set_reg (σ : St) (i v x : ℕ) : (σ.set i v).reg x = if x = i then v else σ.reg x := rfl
@[simp] theorem St.set_arr (σ : St) (i v : ℕ) : (σ.set i v).arr = σ.arr := rfl
@[simp] theorem St.set_pos (σ : St) (i v : ℕ) : (σ.set i v).pos = σ.pos := rfl
@[simp] theorem St.setA_reg (σ : St) (a i v : ℕ) : (σ.setA a i v).reg = σ.reg := rfl
@[simp] theorem St.setA_arr (σ : St) (a i v b k : ℕ) :
    (σ.setA a i v).arr b k = if b = a ∧ k = i then v else σ.arr b k := rfl
@[simp] theorem St.setA_pos (σ : St) (a i v : ℕ) : (σ.setA a i v).pos = σ.pos := rfl

inductive Out where
  | ok (σ : St)
  | halt (b : Bool)

def opv (w : ℕ) : Op → ℕ → ℕ → ℕ
  | .add, x, y => (x + y) % 2 ^ w
  | .sub, x, y => (2 ^ w - y + x) % 2 ^ w
  | .mul, x, y => (x * y) % 2 ^ w
  | .div, x, y => x / y
  | .rem, x, y => x % y
  | .and, x, y => x &&& y
  | .or, x, y => x ||| y
  | .xor, x, y => x ^^^ y
  | .shl, x, y => (x <<< y) % 2 ^ w
  | .shr, x, y => x >>> y

/-- The fixed data of a run: word length, number of arrays, number of registers, read-only data, random words. -/
structure Env where
  w : ℕ
  A : ℕ
  S : ℕ
  ro : ℕ → ℕ
  ρ : ℕ → ℕ

/-- The first register holding an array base. -/
def bB : ℕ := 100000

section
variable (E : Env)

/-- The big-step semantics with machine step counts. -/
inductive BS : Stmt → St → Out → ℕ → Prop
  | op (o : Op) (i j k : ℕ) (σ : St) : BS (.op o i j k) σ (.ok (σ.set i (opv E.w o (σ.reg j) (σ.reg k)))) 1
  | one (i : ℕ) (σ : St) : BS (.one i) σ (.ok (σ.set i (1 % 2 ^ E.w))) 1
  | ld (i a j : ℕ) (σ : St) (h : E.A * (σ.reg j + 1) ≤ 2 ^ (E.w - 1)) :
      BS (.ld i a j) σ (.ok (σ.set i (σ.arr a (σ.reg j)))) 3
  | st (a j i : ℕ) (σ : St) (h : E.A * (σ.reg j + 1) ≤ 2 ^ (E.w - 1)) :
      BS (.st a j i) σ (.ok (σ.setA a (σ.reg j) (σ.reg i))) 3
  | ldro (i j : ℕ) (σ : St) (h1 : E.S ≤ σ.reg j) (h2 : σ.reg j < 2 ^ (E.w - 1)) :
      BS (.ldro i j) σ (.ok (σ.set i (E.ro (σ.reg j)))) 1
  | rand (i : ℕ) (σ : St) : BS (.rand i) σ (.ok (σ.set i (E.ρ σ.pos)).adv) 1
  | seqOk (s t : Stmt) (σ σ' : St) (o : Out) (c c' : ℕ) :
      BS s σ (.ok σ') c → BS t σ' o c' → BS (.seq s t) σ o (c + c')
  | seqHalt (s t : Stmt) (σ : St) (b : Bool) (c : ℕ) : BS s σ (.halt b) c → BS (.seq s t) σ (.halt b) c
  | iteT (i j : ℕ) (s t : Stmt) (σ : St) (o : Out) (c : ℕ) :
      σ.reg i < σ.reg j → BS s σ o c → BS (.ite i j s t) σ o (c + 1)
  | iteF (i j : ℕ) (s t : Stmt) (σ : St) (o : Out) (c : ℕ) :
      ¬ σ.reg i < σ.reg j → BS t σ o c → BS (.ite i j s t) σ o (c + 2)
  | loopF (i j : ℕ) (s : Stmt) (σ : St) : ¬ σ.reg i < σ.reg j → BS (.loop i j s) σ (.ok σ) 2
  | loopT (i j : ℕ) (s : Stmt) (σ σ' : St) (o : Out) (c c' : ℕ) :
      σ.reg i < σ.reg j → BS s σ (.ok σ') c → BS (.loop i j s) σ' o c' → BS (.loop i j s) σ o (c + 2 + c')
  | loopH (i j : ℕ) (s : Stmt) (σ : St) (b : Bool) (c : ℕ) :
      σ.reg i < σ.reg j → BS s σ (.halt b) c → BS (.loop i j s) σ (.halt b) (c + 1)
  | halt (b : Bool) (σ : St) : BS (.halt b) σ (.halt b) 1
  | skip (σ : St) : BS .skip σ (.ok σ) 0

/-- Written registers are user registers. -/
def RegW (i : ℕ) : Prop := 4 ≤ i ∧ i < bB ∧ i < E.S
/-- Read registers are not the scratch register. -/
def RegR (j : ℕ) : Prop := j < E.S ∧ j ≠ 2

def WF : Stmt → Prop
  | .op _ i j k => RegW E i ∧ RegR E j ∧ RegR E k
  | .one i => RegW E i
  | .ld i a j => RegW E i ∧ a < E.A ∧ RegR E j
  | .st a j i => a < E.A ∧ RegR E j ∧ RegR E i
  | .ldro i j => RegW E i ∧ RegR E j
  | .rand i => RegW E i
  | .seq s t => WF s ∧ WF t
  | .ite i j s t => RegR E i ∧ RegR E j ∧ WF s ∧ WF t
  | .loop i j s => RegR E i ∧ RegR E j ∧ WF s
  | .halt _ => True
  | .skip => True

end

/-! ## Compilation -/

def opI : Op → ℕ → ℕ → ℕ → Instr
  | .add, i, j, k => .add i j k
  | .sub, i, j, k => .sub i j k
  | .mul, i, j, k => .mul i j k
  | .div, i, j, k => .div i j k
  | .rem, i, j, k => .rem i j k
  | .and, i, j, k => .and i j k
  | .or, i, j, k => .or i j k
  | .xor, i, j, k => .xor i j k
  | .shl, i, j, k => .shl i j k
  | .shr, i, j, k => .shr i j k

def len : Stmt → ℕ
  | .op .. => 1
  | .one _ => 1
  | .ld .. => 3
  | .st .. => 3
  | .ldro .. => 1
  | .rand _ => 1
  | .seq s t => len s + len t
  | .ite _ _ s t => 2 + len t + len s
  | .loop _ _ s => 3 + len s
  | .halt _ => 1
  | .skip => 0

def compile : Stmt → ℕ → List Instr
  | .op o i j k, _ => [opI o i j k]
  | .one i, _ => [.one i]
  | .ld i a j, _ => [.mul 2 j 3, .add 2 2 (bB + a), .load i 2]
  | .st a j i, _ => [.mul 2 j 3, .add 2 2 (bB + a), .store 2 i]
  | .ldro i j, _ => [.load i j]
  | .rand i, _ => [.rand i]
  | .seq s t, pc => compile s pc ++ compile t (pc + len s)
  | .ite i j s t, pc =>
    [.blt i j (pc + 2 + len t)] ++ compile t (pc + 1) ++ [.blt 0 1 (pc + 2 + len t + len s)] ++
      compile s (pc + 2 + len t)
  | .loop i j s, pc => [.blt i j (pc + 2), .blt 0 1 (pc + 3 + len s)] ++ compile s (pc + 2) ++ [.blt 0 1 pc]
  | .halt b, _ => [if b then .accept else .reject]
  | .skip, _ => []

theorem length_compile : ∀ (s : Stmt) (pc : ℕ), (compile s pc).length = len s
  | .op .., _ => rfl
  | .one _, _ => rfl
  | .ld .., _ => rfl
  | .st .., _ => rfl
  | .ldro .., _ => rfl
  | .rand _, _ => rfl
  | .seq s t, pc => by simp [compile, len, length_compile s, length_compile t]
  | .ite _ _ s t, pc => by simp [compile, len, length_compile s, length_compile t]; omega
  | .loop _ _ s, pc => by simp [compile, len, length_compile s]; omega
  | .halt _, _ => rfl
  | .skip, _ => rfl

/-- `P` holds `code` from position `pc`. -/
def Contains (P : List Instr) (pc : ℕ) (code : List Instr) : Prop :=
  ∀ k (h : k < code.length), P.getD (pc + k) .reject = code[k]

theorem Contains.append_left {P : List Instr} {pc : ℕ} {c₁ c₂ : List Instr} (h : Contains P pc (c₁ ++ c₂)) :
    Contains P pc c₁ := fun k hk => by
  have := h k (by simp; omega)
  rw [this, List.getElem_append_left hk]

theorem Contains.append_right {P : List Instr} {pc : ℕ} {c₁ c₂ : List Instr} (h : Contains P pc (c₁ ++ c₂)) :
    Contains P (pc + c₁.length) c₂ := fun k hk => by
  have := h (c₁.length + k) (by simp; omega)
  rw [← Nat.add_assoc] at this
  rw [this, List.getElem_append_right (by omega)]
  congr 1; omega

theorem Contains.get {P : List Instr} {pc : ℕ} {c : List Instr} (h : Contains P pc c) (k : ℕ) (hk : k < c.length) :
    P.getD (pc + k) .reject = c[k] := h k hk

/-! ## Representation of a state in memory -/

section Rep
variable (E : Env)

/-- Reserved register values. -/
def Res (σ : St) : Prop :=
  σ.reg 0 = 0 ∧ σ.reg 1 = 1 ∧ σ.reg 3 = E.A ∧ ∀ a < E.A, σ.reg (bB + a) = 2 ^ (E.w - 1) + a

/-- Memory `m` holds state `σ`. -/
def Rep (σ : St) (m : ℕ → BitVec E.w) : Prop :=
  Res E σ ∧ (∀ x < E.S, x ≠ 2 → (m x).toNat = σ.reg x) ∧
    (∀ a < E.A, ∀ i, E.A * (i + 1) ≤ 2 ^ (E.w - 1) → (m (2 ^ (E.w - 1) + E.A * i + a)).toNat = σ.arr a i) ∧
    (∀ x, E.S ≤ x → x < 2 ^ (E.w - 1) → (m x).toNat = E.ro x)

/-- The layout makes sense: registers below `2^(w-1)`, at least one array slot, reserved registers fit. -/
structure Lay : Prop where
  w1 : 1 ≤ E.w
  SA : bB + E.A ≤ E.S
  Sw : E.S ≤ 2 ^ (E.w - 1)
  A0 : 0 < E.A

end Rep

theorem pow_w (w : ℕ) (hw : 1 ≤ w) : 2 ^ w = 2 * 2 ^ (w - 1) := by
  obtain ⟨v, rfl⟩ : ∃ v, w = v + 1 := ⟨w - 1, by omega⟩
  rw [Nat.pow_succ]; simp; omega

section Correct
variable (E : Env) (L : Lay E)
include L

theorem rep_set {σ : St} {m : ℕ → BitVec E.w} (h : Rep E σ m) {i : ℕ} (hi : RegW E i) (v : BitVec E.w) :
    Rep E (σ.set i v.toNat) (upd m i v) := by
  obtain ⟨⟨r0, r1, r3, rb⟩, hr, ha, hro⟩ := h
  obtain ⟨hi1, hi0, hi2⟩ := hi
  have hbB : bB = 100000 := rfl
  refine ⟨⟨?_, ?_, ?_, fun a ha' => ?_⟩, fun x hx hx2 => ?_, fun a ha' k hk => ?_, fun x hx1 hx2 => ?_⟩
  · simp [St.set]; rw [if_neg (by omega)]; exact r0
  · simp [St.set]; rw [if_neg (by omega)]; exact r1
  · simp [St.set]; rw [if_neg (by omega)]; exact r3
  · simp [St.set]; rw [if_neg (by omega)]; exact rb a ha'
  · simp only [St.set_reg, upd]
    split_ifs with h1
    · rfl
    · exact hr x hx hx2
  · simp only [St.set_arr, upd]
    rw [if_neg (by have := L.Sw; omega)]
    exact ha a ha' k hk
  · simp only [upd]
    rw [if_neg (by omega)]
    exact hro x hx1 hx2


theorem rep_scratch {σ : St} {m : ℕ → BitVec E.w} (h : Rep E σ m) (v : BitVec E.w) : Rep E σ (upd m 2 v) := by
  obtain ⟨hres, hr, ha, hro⟩ := h
  refine ⟨hres, fun x hx hx2 => ?_, fun a ha' k hk => ?_, fun x hx1 hx2 => ?_⟩
  · simp only [upd]; rw [if_neg hx2]; exact hr x hx hx2
  · simp only [upd]; rw [if_neg (by have := L.Sw; have := L.SA; have : bB = 100000 := rfl; omega)]; exact ha a ha' k hk
  · simp only [upd]; rw [if_neg (by have := L.SA; have : bB = 100000 := rfl; omega)]; exact hro x hx1 hx2

omit L in
theorem addr_inj {A a a' k k' : ℕ} (ha : a < A) (ha' : a' < A) (h : A * k + a = A * k' + a') : k = k' ∧ a = a' := by
  have h1 : (A * k + a) / A = k := by
    rw [Nat.add_comm, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt ha, Nat.zero_add]
  have h2 : (A * k' + a') / A = k' := by
    rw [Nat.add_comm, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt ha', Nat.zero_add]
  have hk : k = k' := by rw [← h1, ← h2, h]
  subst hk
  exact ⟨rfl, by omega⟩

theorem rep_setA {σ : St} {m : ℕ → BitVec E.w} (h : Rep E σ m) {a k : ℕ} (ha : a < E.A)
    (hk : E.A * (k + 1) ≤ 2 ^ (E.w - 1)) (v : BitVec E.w) :
    Rep E (σ.setA a k v.toNat) (upd m (2 ^ (E.w - 1) + E.A * k + a) v) := by
  obtain ⟨hres, hr, har, hro⟩ := h
  refine ⟨hres, fun x hx hx2 => ?_, fun b hb k' hk' => ?_, fun x hx1 hx2 => ?_⟩
  · simp only [upd]; rw [if_neg (by have := L.Sw; omega)]; exact hr x hx hx2
  · simp only [upd, St.setA_arr]
    by_cases e : b = a ∧ k' = k
    · obtain ⟨rfl, rfl⟩ := e; simp
    · rw [if_neg e, if_neg]
      · exact har b hb k' hk'
      · intro h'
        have := addr_inj (A := E.A) hb ha (by omega : E.A * k' + b = E.A * k + a)
        exact e ⟨this.2, this.1⟩
  · simp only [upd]; rw [if_neg (by omega)]; exact hro x hx1 hx2

end Correct

/-! ## Machine steps of single instructions -/

def bop {w : ℕ} : Op → BitVec w → BitVec w → BitVec w
  | .add, x, y => x + y
  | .sub, x, y => x - y
  | .mul, x, y => x * y
  | .div, x, y => x / y
  | .rem, x, y => x % y
  | .and, x, y => x &&& y
  | .or, x, y => x ||| y
  | .xor, x, y => x ^^^ y
  | .shl, x, y => x <<< y
  | .shr, x, y => x >>> y

theorem toNat_bop {w : ℕ} (o : Op) (x y : BitVec w) : (bop o x y).toNat = opv w o x.toNat y.toNat := by
  cases o <;> simp only [bop, opv]
  · exact BitVec.toNat_add x y
  · exact BitVec.toNat_sub x y
  · exact BitVec.toNat_mul x y
  · exact BitVec.toNat_udiv
  · exact BitVec.toNat_umod
  · exact BitVec.toNat_and x y
  · exact BitVec.toNat_or x y
  · exact BitVec.toNat_xor x y
  · show (x <<< y.toNat).toNat = _; exact BitVec.toNat_shiftLeft
  · show (x >>> y.toNat).toNat = _; exact BitVec.toNat_ushiftRight x y.toNat

section Steps
variable {w : ℕ} {P : List Instr} {ρ : ℕ → BitVec w} {pc r : ℕ} {m : ℕ → BitVec w}

theorem step_opI {o : Op} {i j k : ℕ} (h : P.getD pc .reject = opI o i j k) :
    step P ρ ⟨pc, r, m⟩ = .inl ⟨pc + 1, r, upd m i (bop o (m j) (m k))⟩ := by
  cases o <;> (unfold step; rw [h]; rfl)

theorem step_one {i : ℕ} (h : P.getD pc .reject = .one i) :
    step P ρ ⟨pc, r, m⟩ = .inl ⟨pc + 1, r, upd m i 1⟩ := by unfold step; rw [h]

theorem step_mul {i j k : ℕ} (h : P.getD pc .reject = .mul i j k) :
    step P ρ ⟨pc, r, m⟩ = .inl ⟨pc + 1, r, upd m i (m j * m k)⟩ := by unfold step; rw [h]

theorem step_add {i j k : ℕ} (h : P.getD pc .reject = .add i j k) :
    step P ρ ⟨pc, r, m⟩ = .inl ⟨pc + 1, r, upd m i (m j + m k)⟩ := by unfold step; rw [h]

theorem step_load {i j : ℕ} (h : P.getD pc .reject = .load i j) :
    step P ρ ⟨pc, r, m⟩ = .inl ⟨pc + 1, r, upd m i (m (m j).toNat)⟩ := by unfold step; rw [h]

theorem step_store {i j : ℕ} (h : P.getD pc .reject = .store i j) :
    step P ρ ⟨pc, r, m⟩ = .inl ⟨pc + 1, r, upd m (m i).toNat (m j)⟩ := by unfold step; rw [h]

theorem step_rand {i : ℕ} (h : P.getD pc .reject = .rand i) :
    step P ρ ⟨pc, r, m⟩ = .inl ⟨pc + 1, r + 1, upd m i (ρ r)⟩ := by unfold step; rw [h]

theorem step_blt {i j l : ℕ} (h : P.getD pc .reject = .blt i j l) :
    step P ρ ⟨pc, r, m⟩ = .inl ⟨if m i < m j then l else pc + 1, r, m⟩ := by unfold step; rw [h]

theorem step_halt {b : Bool} (h : P.getD pc .reject = if b then .accept else .reject) :
    step P ρ ⟨pc, r, m⟩ = .inr b := by
  unfold step; rw [h]; cases b <;> rfl

end Steps

end SS.Fast.Impl

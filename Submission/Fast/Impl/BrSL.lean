import Submission.Fast.Impl.Lang

/-!
# Straight-line machine code

`brMs l m`: the memory after running the instruction list `l` (only data instructions: `one`, arithmetic,
`load`, `store`) from memory `m`. `br_reach`: placed at `pc` in a program, the list runs in `l.length`
steps to `pc + l.length` with that memory.
-/

open BigOSpeedrun.SubsetSum

namespace SS.Fast.Impl

/-- Data instructions (no jumps, no randomness, no verdict). -/
def brSL : Instr → Bool
  | .one _ => true
  | .add .. => true
  | .sub .. => true
  | .mul .. => true
  | .div .. => true
  | .rem .. => true
  | .and .. => true
  | .or .. => true
  | .xor .. => true
  | .shl .. => true
  | .shr .. => true
  | .load .. => true
  | .store .. => true
  | _ => false

/-- The memory effect of a data instruction. -/
def brM {w : ℕ} (I : Instr) (m : ℕ → BitVec w) : ℕ → BitVec w :=
  match I with
  | .one i => upd m i 1
  | .add i j k => upd m i (m j + m k)
  | .sub i j k => upd m i (m j - m k)
  | .mul i j k => upd m i (m j * m k)
  | .div i j k => upd m i (m j / m k)
  | .rem i j k => upd m i (m j % m k)
  | .and i j k => upd m i (m j &&& m k)
  | .or i j k => upd m i (m j ||| m k)
  | .xor i j k => upd m i (m j ^^^ m k)
  | .shl i j k => upd m i (m j <<< m k)
  | .shr i j k => upd m i (m j >>> m k)
  | .load i j => upd m i (m (m j).toNat)
  | .store i j => upd m (m i).toNat (m j)
  | _ => m

def brMs {w : ℕ} : List Instr → (ℕ → BitVec w) → ℕ → BitVec w
  | [], m => m
  | I :: l, m => brMs l (brM I m)

theorem brMs_append {w : ℕ} : ∀ (l₁ l₂ : List Instr) (m : ℕ → BitVec w),
    brMs (l₁ ++ l₂) m = brMs l₂ (brMs l₁ m)
  | [], _, _ => rfl
  | I :: l, l₂, m => brMs_append l l₂ (brM I m)

@[simp] theorem brMs_nil {w : ℕ} (m : ℕ → BitVec w) : brMs [] m = m := rfl
@[simp] theorem brMs_cons {w : ℕ} (I : Instr) (l : List Instr) (m : ℕ → BitVec w) :
    brMs (I :: l) m = brMs l (brM I m) := rfl

theorem br_step {w : ℕ} {P : List Instr} {ρ : ℕ → BitVec w} {pc r : ℕ} {m : ℕ → BitVec w} {I : Instr}
    (h : P.getD pc .reject = I) (hI : brSL I = true) : step P ρ ⟨pc, r, m⟩ = .inl ⟨pc + 1, r, brM I m⟩ := by
  cases I <;> simp_all [step, brM, brSL]

theorem br_reach {w : ℕ} {P : List Instr} {ρ : ℕ → BitVec w} : ∀ (l : List Instr) (pc r : ℕ) (m : ℕ → BitVec w),
    Contains P pc l → (∀ I ∈ l, brSL I = true) →
    Reach P ρ l.length ⟨pc, r, m⟩ ⟨pc + l.length, r, brMs l m⟩
  | [], pc, r, m, _, _ => by simp; rfl
  | I :: l, pc, r, m, hc, hs => by
    have h0 : P.getD pc .reject = I := by have := hc 0 (by simp); rw [Nat.add_zero] at this; exact this
    have hc' : Contains P (pc + 1) l := fun k hk => by
      have := hc (k + 1) (by simp; omega)
      rw [show pc + 1 + k = pc + (k + 1) by omega, this]; simp
    have := br_reach (ρ := ρ) l (pc + 1) r (brM I m) hc' (fun J hJ => hs J (by simp [hJ]))
    show Reach P ρ (l.length + 1) _ _
    refine ⟨_, br_step h0 (hs I (by simp)), ?_⟩
    simpa [Nat.add_assoc, Nat.add_comm 1] using this

theorem br_upd_upd {w : ℕ} (m : ℕ → BitVec w) (i : ℕ) (a b : BitVec w) : upd (upd m i a) i b = upd m i b := by
  funext x; simp only [upd]; split_ifs <;> rfl

@[simp] theorem br_upd_same {w : ℕ} (m : ℕ → BitVec w) (i : ℕ) (a : BitVec w) : upd m i a i = a := by
  simp [upd]

theorem br_upd_ne {w : ℕ} (m : ℕ → BitVec w) {i x : ℕ} (a : BitVec w) (h : x ≠ i) : upd m i a x = m x := by
  simp [upd, h]

theorem br_one (w : ℕ) (hw : 1 ≤ w) : (1 : BitVec w).toNat = 1 := by
  show (BitVec.ofNat w 1).toNat = 1
  rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (Nat.one_lt_two_pow (by omega))

/-- `k` doublings of cell `0`. -/
theorem br_dbl {w : ℕ} : ∀ (k : ℕ) (m : ℕ → BitVec w), (m 0).toNat * 2 ^ k < 2 ^ w →
    brMs (List.replicate k (.add 0 0 0)) m = upd m 0 (BitVec.ofNat w ((m 0).toNat * 2 ^ k))
  | 0, m, _ => by
    funext x; simp only [List.replicate, brMs_nil, upd, pow_zero, mul_one]
    split_ifs with h
    · subst h; simp
    · rfl
  | k + 1, m, h => by
    rw [List.replicate_succ, brMs_cons]
    have h2 : (m 0).toNat * 2 < 2 ^ w := lt_of_le_of_lt (Nat.mul_le_mul_left _ (by
      calc 2 = 2 ^ 1 := rfl
        _ ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by norm_num) (by omega))) h
    have e : (brM (.add 0 0 0) m 0).toNat = (m 0).toNat * 2 := by
      simp only [brM, br_upd_same, BitVec.toNat_add]; rw [Nat.mod_eq_of_lt (by omega)]; ring
    rw [br_dbl k _ (by rw [e, Nat.mul_assoc, ← pow_succ']; exact h), e]
    simp only [brM]; rw [br_upd_upd]; congr 2; ring

/-- `c` additions of cell `1` (holding `1`) to cell `t`. -/
theorem br_cnt {w : ℕ} (hw : 1 ≤ w) (t : ℕ) (ht : t ≠ 1) : ∀ (c : ℕ) (m : ℕ → BitVec w), m 1 = 1 →
    (m t).toNat + c < 2 ^ w →
    brMs (List.replicate c (.add t t 1)) m = upd m t (BitVec.ofNat w ((m t).toNat + c))
  | 0, m, _, _ => by
    funext x; simp only [List.replicate, brMs_nil, upd, Nat.add_zero]
    split_ifs with h
    · subst h; simp
    · rfl
  | c + 1, m, h1, h => by
    rw [List.replicate_succ, brMs_cons]
    have e : (brM (.add t t 1) m t).toNat = (m t).toNat + 1 := by
      simp only [brM, br_upd_same, BitVec.toNat_add, h1, br_one w hw]; rw [Nat.mod_eq_of_lt (by omega)]
    have e1 : brM (.add t t 1) m 1 = 1 := by simp only [brM]; rw [br_upd_ne _ _ (Ne.symm ht)]; exact h1
    rw [br_cnt hw t ht c _ e1 (by rw [e]; omega), e]
    simp only [brM]; rw [br_upd_upd]; congr 2; omega

/-- Build the constant `c` in cell `t` (cell `1` holds `1`). -/
def brK (t c : ℕ) : List Instr := .sub t t t :: List.replicate c (.add t t 1)

theorem brK_eff {w : ℕ} (hw : 1 ≤ w) (t c : ℕ) (ht : t ≠ 1) (m : ℕ → BitVec w) (h1 : m 1 = 1) (hc : c < 2 ^ w) :
    brMs (brK t c) m = upd m t (BitVec.ofNat w c) := by
  rw [brK, brMs_cons]
  have e0 : (brM (.sub t t t) m t).toNat = 0 := by simp [brM]
  have e1 : brM (.sub t t t) m 1 = 1 := by simp only [brM]; rw [br_upd_ne _ _ (Ne.symm ht)]; exact h1
  rw [br_cnt hw t ht c _ e1 (by rw [e0]; omega), e0]
  simp only [brM]; rw [br_upd_upd, Nat.zero_add]

theorem brK_sl (t c : ℕ) : ∀ I ∈ brK t c, brSL I = true := by
  intro I hI; simp only [brK, List.mem_cons, List.mem_replicate] at hI
  rcases hI with rfl | ⟨-, rfl⟩ <;> rfl

theorem brK_len (t c : ℕ) : (brK t c).length = c + 1 := by simp [brK]

end SS.Fast.Impl

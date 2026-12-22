import Submission.Fast.HL.AlSub
import Submission.Fast.Alias.TrialProg
import Submission.Fast.Impl.Tape

/-!
# `flipSub` on the machine

`flipC`: with `afN = n`, draws `n` words and sets `afF` to the mask `∑_{i ∈ S} 2^i` of the set `S` that
`flipSub n` returns on the tape from the current position.  Registers 1315–1318.
-/

open Finset SS.Prob SS.Prob.Prog

namespace SS.Fast

/-- The set `flipSub n` draws from position `p` of the tape `f`. -/
def flipSet (f : ℕ → ℕ) (p n : ℕ) : Finset ℕ := (range n).filter fun j => f (p + (n - 1 - j)) % 2 = 1

theorem runP_flipSub {w : ℕ} (ρ : ℕ → BitVec w) : ∀ n p,
    runP (flipSub (w := w) n) ρ p = (flipSet (fun r => (ρ r).toNat) p n, p + n)
  | 0, p => by simp [flipSub, flipSet]
  | i + 1, p => by
    have ih := runP_flipSub ρ i (p + 1)
    simp only [flipSub, lowBits, runP_bind, runP_word, runP_ret, ih]
    simp only [Prod.mk.injEq]
    refine ⟨?_, by omega⟩
    ext j
    simp only [flipSet, mem_filter, mem_range, pow_one]
    split_ifs with hb
    · rw [mem_insert, mem_filter, mem_range]
      constructor
      · rintro (rfl | ⟨h1, h2⟩)
        · exact ⟨by omega, by simpa using hb⟩
        · refine ⟨by omega, ?_⟩
          have : p + (i + 1 - 1 - j) = p + 1 + (i - 1 - j) := by omega
          rw [this]; exact h2
      · rintro ⟨h1, h2⟩
        rcases Nat.lt_or_ge j i with h | h
        · right; refine ⟨h, ?_⟩
          have : p + (i + 1 - 1 - j) = p + 1 + (i - 1 - j) := by omega
          rw [← this]; exact h2
        · left; omega
    · rw [mem_filter, mem_range]
      constructor
      · rintro ⟨h1, h2⟩
        refine ⟨by omega, ?_⟩
        have : p + (i + 1 - 1 - j) = p + 1 + (i - 1 - j) := by omega
        rw [this]; exact h2
      · rintro ⟨h1, h2⟩
        rcases Nat.lt_or_ge j i with h | h
        · refine ⟨h, ?_⟩
          have : p + (i + 1 - 1 - j) = p + 1 + (i - 1 - j) := by omega
          rw [← this]; exact h2
        · have : j = i := by omega
          subst this
          simp at h2; exact absurd h2 hb

theorem flipSet_sub (f : ℕ → ℕ) (p n : ℕ) : flipSet f p n ⊆ range n := filter_subset _ _

/-- The machine's mask after `b` draws. -/
def flM (f : ℕ → ℕ) (p n : ℕ) : ℕ → ℕ
  | 0 => 0
  | b + 1 => if f (p + b) % 2 = 1 then flM f p n b ||| 2 ^ (n - 1 - b) else flM f p n b

theorem testBit_flM (f : ℕ → ℕ) (p n j : ℕ) : ∀ b, b ≤ n →
    ((flM f p n b).testBit j = true ↔ j < n ∧ n - 1 - j < b ∧ f (p + (n - 1 - j)) % 2 = 1)
  | 0, _ => by simp [flM]
  | b + 1, hb => by
    have ih := testBit_flM f p n j b (by omega)
    simp only [flM]
    split_ifs with hf
    · rw [Nat.testBit_or, Bool.or_eq_true, ih, Nat.testBit_two_pow]
      constructor
      · rintro (⟨h1, h2, h3⟩ | h)
        · exact ⟨h1, by omega, h3⟩
        · simp at h
          refine ⟨by omega, by omega, ?_⟩
          have : n - 1 - j = b := by omega
          rw [this]; exact hf
      · rintro ⟨h1, h2, h3⟩
        rcases Nat.lt_or_ge (n - 1 - j) b with h | h
        · exact Or.inl ⟨h1, h, h3⟩
        · right; simp; omega
    · rw [ih]
      constructor
      · rintro ⟨h1, h2, h3⟩; exact ⟨h1, by omega, h3⟩
      · rintro ⟨h1, h2, h3⟩
        refine ⟨h1, ?_, h3⟩
        by_contra hc
        have : n - 1 - j = b := by omega
        rw [this] at h3; exact hf h3

theorem flM_eq (f : ℕ → ℕ) (p n : ℕ) : flM f p n n = ∑ i ∈ flipSet f p n, 2 ^ i := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [testBit_sum_two_pow, Bool.eq_iff_iff, testBit_flM f p n j n le_rfl]
  simp only [flipSet, mem_filter, mem_range, decide_eq_true_eq]
  constructor
  · rintro ⟨h1, _, h3⟩; exact ⟨h1, h3⟩
  · rintro ⟨h1, h3⟩; exact ⟨h1, by omega, h3⟩

theorem flM_lt (f : ℕ → ℕ) (p n : ℕ) : ∀ b, b ≤ n → flM f p n b < 2 ^ n
  | 0, _ => by simp [flM]
  | b + 1, hb => by
    simp only [flM]
    split_ifs
    · exact Nat.or_lt_two_pow (flM_lt f p n b (by omega)) (Nat.pow_lt_pow_right (by norm_num) (by omega))
    · exact flM_lt f p n b (by omega)

theorem finsetToMask_toFin (n : ℕ) (S : Finset ℕ) (hS : S ⊆ range n) :
    finsetToMask (toFin n S) = ∑ i ∈ S, 2 ^ i := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [testBit_sum_two_pow, Bool.eq_iff_iff, testBit_finsetToMask]
  simp only [mem_map, toFin, mem_filter, mem_univ, true_and, Fin.valEmbedding_apply, decide_eq_true_eq]
  constructor
  · rintro ⟨i, hi, rfl⟩; exact hi
  · intro hj; exact ⟨⟨j, mem_range.mp (hS hj)⟩, hj, rfl⟩

end SS.Fast

namespace SS.Fast.Impl.HL

open SS.Fast

scoped notation "afN" => (1315 : ℕ)
scoped notation "afB" => (1316 : ℕ)
scoped notation "afX" => (1317 : ℕ)
scoped notation "afF" => (1318 : ℕ)

def flBody : Cm :=
  .seq (.rnd afX) (.ite (.k 0) (.bin .and (.r afX) (.k 1))
    (.asg afF (.bin .or (.r afF) (.bin .shl (.k 1) (.bin .sub (.bin .sub (.r afN) (.k 1)) (.r afB))))) .skip)

def flipC : Cm := .seq (.asg afF (.k 0)) (.rep afB afN flBody)

section
variable {E : Env} (ρw : ℕ → BitVec E.w) (hρ : ∀ r, (ρw r).toNat = E.ρ r)

include hρ in
theorem flipC_den (σ : St) (n : ℕ) (hw : 1 ≤ E.w) (hnw : n < E.w) (hN : σ.reg afN = n)
    (hρw : ∀ p, E.ρ p < 2 ^ E.w) :
    ∃ τ c, den E flipC σ = (.ok τ, c) ∧ c ≤ 30 * n + 5 ∧
      τ.reg afF = ∑ i ∈ (runP (flipSub (w := E.w) n) ρw σ.pos).1, 2 ^ i ∧
      τ.pos = (runP (flipSub (w := E.w) n) ρw σ.pos).2 ∧
      (∀ y, y ≠ afF → y ≠ afB → y ≠ afX → τ.reg y = σ.reg y) ∧ τ.arr = σ.arr := by
  have hd1 : den E (.asg afF (.k 0)) σ = (.ok (σ.set afF 0), 2) := by simp [den, ev, sf]
  have hN' : (σ.set afF 0).reg afN = n := by simp [hN]
  have m1 : 1 % 2 ^ E.w = 1 := Nat.mod_eq_of_lt (Nat.one_lt_two_pow (by omega))
  have hnw' : n < 2 ^ E.w := lt_trans hnw (Nat.lt_two_pow_self)
  obtain ⟨τ, c', hr, hc, hI⟩ := rep_inv (E := E) (s := flBody) (c := afB) (n := afN) (σ := σ.set afF 0)
    (by rw [hN']; exact hnw') 25
    (fun b τ => τ.reg afF = flM E.ρ σ.pos n b ∧ τ.pos = σ.pos + b ∧
      (∀ y, y ≠ afF → y ≠ afB → y ≠ afX → τ.reg y = σ.reg y) ∧ τ.arr = σ.arr)
    ⟨by simp [flM], by simp, by intro y h1 _ _; simp [h1], by simp⟩
    (by
      intro b hb τ ⟨hF, hpos, hreg, harr⟩
      rw [hN'] at hb
      set τ1 := (τ.set afB b).set afX (E.ρ (τ.set afB b).pos) |>.adv
      have r0 : τ1.reg afX = E.ρ (σ.pos + b) := by simp [τ1, hpos]
      have r1 : τ1.reg afB = b := by simp [τ1]
      have r2 : τ1.reg afN = n := by simp [τ1, hreg afN (by decide) (by decide) (by decide), hN]
      have r3 : τ1.reg afF = flM E.ρ σ.pos n b := by simp [τ1, hF]
      have hd0 : den E (.rnd afX) (τ.set afB b) = (.ok τ1, 1) := by simp [den, τ1]
      have hxl := flM_lt E.ρ σ.pos n b (by omega)
      have hxw : flM E.ρ σ.pos n b < 2 ^ E.w := lt_of_lt_of_le hxl (Nat.pow_le_pow_right (by norm_num) hnw.le)
      have hρ' : E.ρ (σ.pos + b) % 2 ^ E.w = E.ρ (σ.pos + b) := Nat.mod_eq_of_lt (hρw _)
      have hand : E.ρ (σ.pos + b) &&& 1 = E.ρ (σ.pos + b) % 2 := Nat.and_one_is_mod _
      have hsub : ev E τ1 (.bin .sub (.bin .sub (.r afN) (.k 1)) (.r afB)) = n - 1 - b := by
        have e1 : ev E τ1 (.bin .sub (.r afN) (.k 1)) = n - 1 := by
          simp only [ev, opv, r2, Nat.mod_eq_of_lt hnw', m1]
          rw [show 2 ^ E.w - 1 + n = (n - 1) + 2 ^ E.w by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [show ev E τ1 (.bin .sub (.bin .sub (.r afN) (.k 1)) (.r afB)) =
          opv E.w .sub (ev E τ1 (.bin .sub (.r afN) (.k 1))) (ev E τ1 (.r afB)) from rfl, e1]
        simp only [ev, opv, r1, Nat.mod_eq_of_lt (by omega : b < 2 ^ E.w)]
        rw [show 2 ^ E.w - b + (n - 1) = (n - 1 - b) + 2 ^ E.w by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega)]
      have hsub2 : (2 ^ E.w - τ1.reg 1316 % 2 ^ E.w + (2 ^ E.w - 1 + τ1.reg 1315)) % 2 ^ E.w = n - 1 - b := by
        rw [r1, r2, Nat.mod_eq_of_lt (by omega : b < 2 ^ E.w),
          show 2 ^ E.w - b + (2 ^ E.w - 1 + n) = (n - 1 - b) + 2 ^ E.w * 2 by omega, Nat.add_mul_mod_self_left,
          Nat.mod_eq_of_lt (by omega)]
      have hsh : (1 <<< (n - 1 - b)) % 2 ^ E.w = 2 ^ (n - 1 - b) := by
        rw [Nat.shiftLeft_eq, one_mul]; exact Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by norm_num) (by omega))
      have h2 : E.ρ (σ.pos + b) % 2 < 2 := Nat.mod_lt _ (by norm_num)
      have h2w : E.ρ (σ.pos + b) % 2 % 2 ^ E.w = E.ρ (σ.pos + b) % 2 :=
        Nat.mod_eq_of_lt (lt_of_lt_of_le h2 (by
          calc 2 = 2 ^ 1 := by norm_num
            _ ≤ 2 ^ E.w := Nat.pow_le_pow_right (by norm_num) hw))
      by_cases hz : E.ρ (σ.pos + b) % 2 = 1
      · have hor : flM E.ρ σ.pos n b ||| 2 ^ (n - 1 - b) < 2 ^ E.w :=
          Nat.or_lt_two_pow hxw (Nat.pow_lt_pow_right (by norm_num) (by omega))
        have q1 : (den E (.ite (.k 0) (.bin .and (.r afX) (.k 1))
            (.asg afF (.bin .or (.r afF) (.bin .shl (.k 1) (.bin .sub (.bin .sub (.r afN) (.k 1)) (.r afB))))) .skip)
            τ1).1 = .ok (τ1.set afF (flM E.ρ σ.pos n (b + 1))) := by
          simp only [den, hsub]
          simp [sf, ev, opv, r0, r3, hρ', m1, hand, hz, hsub2, hsh, Nat.mod_eq_of_lt hxw,
            Nat.mod_eq_of_lt hor, flM]
        have q2 : (den E (.ite (.k 0) (.bin .and (.r afX) (.k 1))
            (.asg afF (.bin .or (.r afF) (.bin .shl (.k 1) (.bin .sub (.bin .sub (.r afN) (.k 1)) (.r afB))))) .skip)
            τ1).2 ≤ 24 := by
          simp [den, sf, ev, opv, r0, r1, r2, r3, hρ', m1, hand, hz]
        refine ⟨_, _, by rw [flBody, den_seq_ok hd0, al_fst q1], by rw [al_fst q1] at q2 ⊢; simp at q2 ⊢; omega,
          by simp, by simp [τ1, hpos]; omega, ?_, by simp [τ1, harr]⟩
        intro y h1 h2 h3; simp [τ1, h1, h2, h3]; exact hreg y h1 h2 h3
      · have hz0 : E.ρ (σ.pos + b) % 2 = 0 := by omega
        have q1 : (den E (.ite (.k 0) (.bin .and (.r afX) (.k 1))
            (.asg afF (.bin .or (.r afF) (.bin .shl (.k 1) (.bin .sub (.bin .sub (.r afN) (.k 1)) (.r afB))))) .skip)
            τ1).1 = .ok τ1 := by
          simp [den, sf, ev, opv, r0, hρ', m1, hand, hz0]
        have q2 : (den E (.ite (.k 0) (.bin .and (.r afX) (.k 1))
            (.asg afF (.bin .or (.r afF) (.bin .shl (.k 1) (.bin .sub (.bin .sub (.r afN) (.k 1)) (.r afB))))) .skip)
            τ1).2 ≤ 24 := by
          simp [den, sf, ev, opv, r0, hρ', m1, hand, hz0]
        refine ⟨_, _, by rw [flBody, den_seq_ok hd0, al_fst q1], by rw [al_fst q1] at q2 ⊢; simp at q2 ⊢; omega,
          by simp [r3, flM, hz], by simp [τ1, hpos]; omega, ?_, by simp [τ1, harr]⟩
        intro y h1 h2 h3; simp [τ1, h2, h3]; exact hreg y h1 h2 h3)
  rw [hN'] at hr hc hI
  obtain ⟨hF, hpos, hreg, harr⟩ := hI
  have hrun := runP_flipSub ρw n σ.pos
  have hf : (fun r => (ρw r).toNat) = E.ρ := funext hρ
  rw [hf] at hrun
  refine ⟨τ.set afB n, 2 + c', by rw [flipC, den_seq_ok hd1, hr], by omega, ?_, ?_, ?_, by simp [harr]⟩
  · rw [hrun]; simp [hF, flM_eq]
  · rw [hrun]; simp [hpos]
  · intro y h1 h2 h3; simp [h2]; exact hreg y h1 h2 h3

end

end SS.Fast.Impl.HL

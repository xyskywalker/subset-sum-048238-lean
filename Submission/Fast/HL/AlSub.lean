import Submission.Fast.HL.AlWt

/-!
# The subset mask `mz G z` on the machine

`mzC aG`: with `z` in `amZ`, the list `G` in `aG[amO .. amO + amL)`, computes `amX = mz G z`.
Registers 1310–1314.
-/

open Finset

namespace SS.Fast

/-- The mask of the bits of `z` below `b`, over `G`. -/
def mzP (G : List ℕ) (z : ℕ) : ℕ → ℕ
  | 0 => 0
  | b + 1 => if z.testBit b then mzP G z b ||| 2 ^ G.getD b 0 else mzP G z b

theorem testBit_mzP (G : List ℕ) (z j : ℕ) : ∀ b, b ≤ G.length →
    ((mzP G z b).testBit j = true ↔ ∃ b', ∃ _ : b' < b, G.getD b' 0 = j ∧ z.testBit b' = true)
  | 0, _ => by simp [mzP]
  | b + 1, hb => by
    have ih := testBit_mzP G z j b (by omega)
    simp only [mzP]
    split_ifs with hz
    · rw [Nat.testBit_or, Bool.or_eq_true, ih, Nat.testBit_two_pow]
      constructor
      · rintro (⟨b', hb', e, h⟩ | h)
        · exact ⟨b', by omega, e, h⟩
        · exact ⟨b, by omega, by simpa using h, hz⟩
      · rintro ⟨b', hb', e, h⟩
        rcases Nat.lt_or_ge b' b with h' | h'
        · exact Or.inl ⟨b', h', e, h⟩
        · have : b' = b := by omega
          subst this; right; simpa using e
    · rw [ih]
      constructor
      · rintro ⟨b', hb', e, h⟩; exact ⟨b', by omega, e, h⟩
      · rintro ⟨b', hb', e, h⟩
        rcases Nat.lt_or_ge b' b with h' | h'
        · exact ⟨b', h', e, h⟩
        · have : b' = b := by omega
          subst this; exact absurd h hz

theorem mzP_eq (G : List ℕ) (z : ℕ) : mzP G z G.length = mz G z := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Bool.eq_iff_iff, testBit_mzP G z j G.length le_rfl, testBit_mz]
  constructor
  · rintro ⟨b, hb, e, h⟩; exact ⟨b, hb, by rwa [List.getD_eq_getElem _ _ hb] at e, h⟩
  · rintro ⟨b, hb, e, h⟩; exact ⟨b, hb, by rwa [List.getD_eq_getElem _ _ hb], h⟩

theorem mzP_lt (G : List ℕ) (z n : ℕ) (hG : ∀ g ∈ G, g < n) : ∀ b, b ≤ G.length → mzP G z b < 2 ^ n
  | 0, _ => by simp [mzP]
  | b + 1, hb => by
    simp only [mzP]
    have ih := mzP_lt G z n hG b (by omega)
    split_ifs
    · apply Nat.or_lt_two_pow ih
      rw [List.getD_eq_getElem _ _ (by omega)]
      exact Nat.pow_lt_pow_right (by norm_num) (hG _ (List.getElem_mem _))
    · exact ih

end SS.Fast

namespace SS.Fast.Impl.HL

open SS.Fast

scoped notation "amZ" => (1310 : ℕ)
scoped notation "amB" => (1311 : ℕ)
scoped notation "amL" => (1312 : ℕ)
scoped notation "amX" => (1313 : ℕ)
scoped notation "amO" => (1314 : ℕ)

def mzBody (aG : ℕ) : Cm :=
  .ite (.k 0) (bitE (.r amZ) (.r amB))
    (.asg amX (.bin .or (.r amX) (.bin .shl (.k 1) (.ld aG (.bin .add (.r amO) (.r amB)))))) .skip

def mzC (aG : ℕ) : Cm := .seq (.asg amX (.k 0)) (.rep amB amL (mzBody aG))

section
variable {E : Env}

theorem mzC_den (aG : ℕ) (G : List ℕ) (z o n : ℕ) (σ : St) (hw : 1 ≤ E.w) (hnw : n ≤ E.w)
    (hZ : σ.reg amZ = z) (hz : z < 2 ^ E.w) (hO : σ.reg amO = o) (hL : σ.reg amL = G.length)
    (hlw : o + G.length < 2 ^ E.w) (hA : E.A * (o + G.length + 1) ≤ 2 ^ (E.w - 1))
    (hG : ∀ b (h : b < G.length), σ.arr aG (o + b) = G[b]) (hGn : ∀ g ∈ G, g < n) :
    ∃ τ c, den E (mzC aG) σ = (.ok τ, c) ∧ c ≤ 30 * G.length + 5 ∧ τ.reg amX = mz G z ∧
      (∀ y, y ≠ amX → y ≠ amB → τ.reg y = σ.reg y) ∧ τ.arr = σ.arr ∧ τ.pos = σ.pos := by
  have hd1 : den E (.asg amX (.k 0)) σ = (.ok (σ.set amX 0), 2) := by simp [den, ev, sf]
  have hN : (σ.set amX 0).reg amL = G.length := by simp [hL]
  have m1 : 1 % 2 ^ E.w = 1 := Nat.mod_eq_of_lt (Nat.one_lt_two_pow (by omega))
  obtain ⟨τ, c', hr, hc, hI⟩ := rep_inv (E := E) (s := mzBody aG) (c := amB) (n := amL) (σ := σ.set amX 0)
    (by rw [hN]; omega) 25
    (fun b τ => τ.reg amX = mzP G z b ∧ (∀ y, y ≠ amX → y ≠ amB → τ.reg y = σ.reg y) ∧ τ.arr = σ.arr ∧
      τ.pos = σ.pos)
    ⟨by simp [mzP], by intro y h1 _; simp [h1], by simp, by simp⟩
    (by
      intro b hb τ ⟨hX, hreg, harr, hpos⟩
      rw [hN] at hb
      set τ1 := τ.set amB b
      have r1 : τ1.reg amZ = z := by simp [τ1, hreg amZ (by decide) (by decide), hZ]
      have r2 : τ1.reg amB = b := by simp [τ1]
      have r3 : τ1.reg amO = o := by simp [τ1, hreg amO (by decide) (by decide), hO]
      have r4 : τ1.reg amX = mzP G z b := by simp [τ1, hX]
      have hbw : b < 2 ^ E.w := by omega
      have bz := ev_bitE (E := E) τ1 amZ amB (by rw [r1]; exact hz) (by rw [r2]; exact hbw) hw
      rw [r1, r2] at bz
      have sfz : sf E τ1 (bitE (.r amZ) (.r amB)) = true := by simp [bitE, sf]
      have hxl := mzP_lt G z n hGn b (by omega)
      have hxw : mzP G z b < 2 ^ E.w := lt_of_lt_of_le hxl (Nat.pow_le_pow_right (by norm_num) hnw)
      have hg : G[b] < n := hGn _ (List.getElem_mem _)
      have hobA : E.A * (o + b + 1) ≤ 2 ^ (E.w - 1) := le_trans (Nat.mul_le_mul_left _ (by omega)) hA
      have hob : (o % 2 ^ E.w + b % 2 ^ E.w) % 2 ^ E.w = o + b := by
        rw [Nat.mod_eq_of_lt (by omega : o < 2 ^ E.w), Nat.mod_eq_of_lt hbw, Nat.mod_eq_of_lt (by omega)]
      have ag : τ1.arr aG (o + b) = G[b] := by simp [τ1, harr, hG b hb]
      have hsh : (1 <<< G[b]) % 2 ^ E.w = 2 ^ G[b] := by
        rw [Nat.shiftLeft_eq, one_mul]; exact Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by norm_num) (by omega))
      have hgd : G.getD b 0 = G[b] := List.getD_eq_getElem _ _ hb
      by_cases hzb : z.testBit b = true
      · have hor : mzP G z b ||| 2 ^ G[b] < 2 ^ E.w :=
          Nat.or_lt_two_pow hxw (Nat.pow_lt_pow_right (by norm_num) (by omega))
        have q1 : (den E (mzBody aG) τ1).1 = .ok (τ1.set amX (mzP G z (b + 1))) := by
          simp only [mzBody, den, bz, hzb, sfz]
          simp [sf, ev, opv, r2, r3, r4, hob, ag, hobA, m1, hsh, Nat.mod_eq_of_lt hxw, Nat.mod_eq_of_lt hor, mzP,
            hzb, List.getElem?_eq_getElem hb]
        have q2 : (den E (mzBody aG) τ1).2 ≤ 25 := by
          simp only [mzBody, den, bz, hzb, sfz]
          simp [sf, ev, opv, r2, r3, r4, hob, ag, hobA, m1, bitE]
        refine ⟨_, _, al_fst q1, q2, by simp, ?_, by simp [τ1, harr], by simp [τ1, hpos]⟩
        intro y h1 h2; simp [τ1, h1, h2]; exact hreg y h1 h2
      · have q1 : (den E (mzBody aG) τ1).1 = .ok τ1 := by
          simp only [mzBody, den, bz, hzb, sfz]; simp [sf, ev]
        have q2 : (den E (mzBody aG) τ1).2 ≤ 25 := by
          simp only [mzBody, den, bz, hzb, sfz]; simp [sf, ev, bitE]
        refine ⟨_, _, al_fst q1, q2, by simp [r4, mzP, hzb], ?_, by simp [τ1, harr], by simp [τ1, hpos]⟩
        intro y h1 h2; simp [τ1, h2]; exact hreg y h1 h2)
  rw [hN] at hr hc hI
  obtain ⟨hX, hreg, harr, hpos⟩ := hI
  refine ⟨τ.set amB G.length, 2 + c', by rw [mzC, den_seq_ok hd1, hr], by omega, by simp [hX, mzP_eq], ?_,
    by simp [harr], by simp [hpos]⟩
  intro y h1 h2; simp [h2]; exact hreg y h1 h2

end

end SS.Fast.Impl.HL

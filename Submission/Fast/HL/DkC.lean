import Submission.Fast.HL.DkMath
import Submission.Fast.HL.Fold
import Submission.Fast.HL.WfB

/-!
# The 0/1-knapsack table on the machine (the exact routine for small numbers)

Inputs: `n` in register 2000, `t` in register 2005, `a i` in array 2200 for `i < n`. `dpkC`: zero `R[0..t]`
(array `dkR` = 2150), set `R[0] := 1`, then for each item `i` and each `s` from `t` down to `0`, set `R[s] := 1`
when `a i ≤ s` and `R[s - a i] = 1`; halt with `R[t]`. Registers 2150–2155, array 2150.
-/

open Finset

namespace SS.Fast.Impl.HL

scoped notation "dkT1" => (2150 : ℕ)
scoped notation "dkI" => (2151 : ℕ)
scoped notation "dkK" => (2152 : ℕ)
scoped notation "dkS" => (2153 : ℕ)
scoped notation "dkZ" => (2154 : ℕ)
scoped notation "dkA" => (2155 : ℕ)
scoped notation "dkR" => (2150 : ℕ)

/-- Zero `R[0..t]`. -/
def dkZero : Cm := .rep dkZ dkT1 (.sto dkR (.r dkZ) (.k 0))

/-- `R[s] := 1` when `a ≤ s` and `R[s - a] = 1`. -/
def dkUpd : Cm := .ite (.r dkS) (.r dkA) .skip
  (.ite (.ld dkR (.bin .sub (.r dkS) (.r dkA))) (.k 1) .skip (.sto dkR (.r dkS) (.k 1)))

/-- Pass `k` of the inner loop: `s := t - k`. -/
def dkIn : Cm := .seq (.asg dkS (.bin .sub (.r 2005) (.r dkK))) dkUpd

/-- One item. -/
def dkItem : Cm := .seq (.asg dkA (.ld 2200 (.r dkI))) (.rep dkK dkT1 dkIn)

/-- The whole table. -/
def dpkC : Cm :=
  .seq (.asg dkT1 (.bin .add (.r 2005) (.k 1))) (.seq dkZero (.seq (.sto dkR (.k 0) (.k 1))
    (.seq (.rep dkI 2000 dkItem) (.ite (.ld dkR (.r 2005)) (.k 1) (.halt false) (.halt true)))))

theorem dpkC_wfB : wfcB 2300 dpkC = true := by decide +kernel

theorem dk_sub (w x y : ℕ) (h : y ≤ x) (hx : x < 2 ^ w) : opv w .sub x y = x - y := by
  simp only [opv]
  rw [show 2 ^ w - y + x = (x - y) + 2 ^ w by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

section
variable {E : Env}

theorem dkZero_den (σ : St) (t : ℕ) (htw : t + 1 < 2 ^ E.w) (hAt : E.A * (t + 1) ≤ 2 ^ (E.w - 1))
    (hT : σ.reg dkT1 = t + 1) :
    ∃ τ c, den E dkZero σ = (.ok τ, c) ∧ c ≤ (t + 1) * 8 + 3 ∧ (∀ y, y ≠ dkZ → τ.reg y = σ.reg y) ∧
      τ.pos = σ.pos ∧ (∀ b, b ≠ dkR → τ.arr b = σ.arr b) ∧ ∀ s < t + 1, τ.arr dkR s = 0 := by
  obtain ⟨τ, c', hd, hc, i1, i2, i3, i4⟩ := rep_inv (E := E) (s := .sto dkR (.r dkZ) (.k 0)) (c := dkZ) (n := dkT1)
    (σ := σ) (by rw [hT]; exact htw) 5
    (fun k τ => (∀ y, y ≠ dkZ → τ.reg y = σ.reg y) ∧ τ.pos = σ.pos ∧ (∀ b, b ≠ dkR → τ.arr b = σ.arr b) ∧
      ∀ s < k, τ.arr dkR s = 0)
    ⟨fun _ _ => rfl, rfl, fun _ _ => rfl, fun _ h => absurd h (by omega)⟩
    (by
      rw [hT]
      intro k hk τ ⟨j1, j2, j3, j4⟩
      have hkw : k < 2 ^ E.w := by omega
      have hAk : E.A * (k + 1) ≤ 2 ^ (E.w - 1) := le_trans (Nat.mul_le_mul_left _ (by omega)) hAt
      refine ⟨(τ.set dkZ k).setA dkR k 0, 5, ?_, le_rfl, fun y hy => ?_, j2, fun b hb => ?_, fun s hs => ?_⟩
      · simp [den, sf, ev, Nat.mod_eq_of_lt hkw, hAk]
      · simp [hy, j1 y hy]
      · funext j; simp [hb, ← j3 b hb]
      · simp only [St.setA_arr, St.set_arr, true_and]
        by_cases e : s = k
        · simp [e]
        · rw [if_neg e]; exact j4 s (by omega))
  rw [hT] at hd hc i4
  refine ⟨τ.set dkZ (t + 1), c', hd, by omega, fun y hy => by simp [hy, i1 y hy], i2, fun b hb => i3 b hb, i4⟩

/-- One pass of the inner loop, at `s = t - k`. -/
theorem dkIn_den (τ : St) (t a k : ℕ) (htw : t + 1 < 2 ^ E.w) (hAt : E.A * (t + 1) ≤ 2 ^ (E.w - 1))
    (ha1 : 1 ≤ a) (haw : a < 2 ^ E.w) (hk : k ≤ t) (hT : τ.reg 2005 = t) (hA : τ.reg dkA = a) :
    ∃ τ' c, den E dkIn (τ.set dkK k) = (.ok τ', c) ∧ c ≤ 26 ∧
      (∀ y, y ≠ dkK → y ≠ dkS → τ'.reg y = τ.reg y) ∧ τ'.pos = τ.pos ∧
      (∀ b, b ≠ dkR → τ'.arr b = τ.arr b) ∧
      ∀ j, τ'.arr dkR j = if j = t - k ∧ a ≤ t - k ∧ 1 ≤ τ.arr dkR (t - k - a) then 1 else τ.arr dkR j := by
  have hkw : k < 2 ^ E.w := by omega
  have htw' : t < 2 ^ E.w := by omega
  have h1 : 1 % 2 ^ E.w = 1 := Nat.mod_eq_of_lt (by omega)
  have hsw : t - k < 2 ^ E.w := by omega
  set ν1 := (τ.set dkK k).set dkS (t - k) with hν1
  have d1 : den E (.asg dkS (.bin .sub (.r 2005) (.r dkK))) (τ.set dkK k) = (.ok ν1, 4) := by
    simp [den, sf, ev, hT, Nat.mod_eq_of_lt hkw, Nat.mod_eq_of_lt htw', dk_sub E.w t k hk htw', Nat.mod_eq_of_lt hsw,
      hν1]
  have eS : ν1.reg dkS = t - k := by simp [hν1]
  have eA : ν1.reg dkA = a := by simp [hν1, hA]
  have eR : ν1.arr = τ.arr := by simp [hν1]
  rw [dkIn, den_seq_ok d1]
  by_cases hlt : t - k < a
  · refine ⟨ν1, 4 + 3, ?_, by norm_num, fun y h1 h2 => by simp [hν1, h1, h2], rfl, fun b _ => rfl, fun j => ?_⟩
    · simp [dkUpd, den, sf, ev, eS, eA, Nat.mod_eq_of_lt hsw, Nat.mod_eq_of_lt haw, hlt]
    · rw [if_neg (by omega)]; rfl
  · have hle : a ≤ t - k := by omega
    have hAs : E.A * (t - k - a + 1) ≤ 2 ^ (E.w - 1) := le_trans (Nat.mul_le_mul_left _ (by omega)) hAt
    have hAs' : E.A * (t - k + 1) ≤ 2 ^ (E.w - 1) := le_trans (Nat.mul_le_mul_left _ (by omega)) hAt
    have esub := dk_sub E.w (t - k) a hle hsw
    by_cases h0 : τ.arr dkR (t - k - a) < 1
    · refine ⟨ν1, 4 + 14, ?_, by norm_num, fun y h1 h2 => by simp [hν1, h1, h2], rfl, fun b _ => rfl, fun j => ?_⟩
      · simp [dkUpd, den, sf, ev, eS, eA, Nat.mod_eq_of_lt hsw, Nat.mod_eq_of_lt haw, hlt, esub, hAs, h1, eR, Nat.lt_one_iff.mp h0]
      · rw [if_neg (by omega)]; rfl
    · have hne : τ.arr dkR (t - k - a) ≠ 0 := by omega
      refine ⟨ν1.setA dkR (t - k) 1, 4 + 22, ?_, by norm_num, fun y h1 h2 => by simp [hν1, h1, h2], rfl,
        fun b hb => by funext j; simp [hb, eR], fun j => ?_⟩
      · simp [dkUpd, den, sf, ev, eS, eA, Nat.mod_eq_of_lt hsw, Nat.mod_eq_of_lt haw, hlt, esub, hAs, hAs', h1, eR, hne]
      · simp only [St.setA_arr, true_and, eR]
        by_cases e : j = t - k
        · rw [if_pos e, if_pos ⟨e, hle, by omega⟩]
        · rw [if_neg e, if_neg (fun h => e h.1)]

/-- One item `i`: the table moves from the first `i` items to the first `i + 1`. -/
theorem dkItem_den (τ : St) (a : ℕ → ℕ) (t i : ℕ) (htw : t + 1 < 2 ^ E.w) (hAt : E.A * (t + 1) ≤ 2 ^ (E.w - 1))
    (hAi : E.A * (i + 1) ≤ 2 ^ (E.w - 1)) (hiw : i < 2 ^ E.w) (ha1 : 1 ≤ a i) (haw : a i < 2 ^ E.w)
    (hT : τ.reg 2005 = t) (hT1 : τ.reg dkT1 = t + 1) (ha : τ.arr 2200 i = a i)
    (hR : ∀ s ≤ t, τ.arr dkR s = if dkF a i s then 1 else 0) :
    ∃ τ' c, den E dkItem (τ.set dkI i) = (.ok τ', c) ∧ c ≤ (t + 1) * 29 + 8 ∧
      (∀ y, y ≠ dkI → y ≠ dkA → y ≠ dkK → y ≠ dkS → τ'.reg y = τ.reg y) ∧ τ'.pos = τ.pos ∧
      (∀ b, b ≠ dkR → τ'.arr b = τ.arr b) ∧ ∀ s ≤ t, τ'.arr dkR s = if dkF a (i + 1) s then 1 else 0 := by
  set ν0 := (τ.set dkI i).set dkA (a i) with hν0
  have d1 : den E (.asg dkA (.ld 2200 (.r dkI))) (τ.set dkI i) = (.ok ν0, 5) := by
    simp [den, sf, ev, Nat.mod_eq_of_lt hiw, hAi, ha, Nat.mod_eq_of_lt haw, hν0]
  have eT1 : ν0.reg dkT1 = t + 1 := by simp [hν0, hT1]
  obtain ⟨ρ, c', hd, hc, i1, i2, i3, i4, i5, i6⟩ := rep_inv (E := E) (s := dkIn) (c := dkK) (n := dkT1) (σ := ν0)
    (by rw [eT1]; exact htw) 26
    (fun k ρ => (∀ y, y ≠ dkI → y ≠ dkA → y ≠ dkK → y ≠ dkS → ρ.reg y = τ.reg y) ∧ ρ.reg 2005 = t ∧
      ρ.reg dkA = a i ∧ ρ.pos = τ.pos ∧ (∀ b, b ≠ dkR → ρ.arr b = τ.arr b) ∧
      ∀ s ≤ t, ρ.arr dkR s = if (if t < s + k then dkF a (i + 1) s else dkF a i s) then 1 else 0)
    ⟨fun y h1 h2 _ _ => by simp [hν0, h1, h2], by simp [hν0, hT], by simp [hν0], rfl, fun _ _ => rfl,
      fun s hs => by rw [if_neg (show ¬ t < s + 0 by omega)]; exact hR s hs⟩
    (by
      rw [eT1]
      intro k hk ρ ⟨j1, j2, j3, j4, j5, j6⟩
      obtain ⟨ρ', c, hd, hc, r1, p1, a1, a2⟩ := dkIn_den (E := E) ρ t (a i) k htw hAt ha1 haw (by omega) j2 j3
      refine ⟨ρ', c, hd, hc, fun y h1 h2 h3 h4 => by rw [r1 y h3 h4, j1 y h1 h2 h3 h4],
        by rw [r1 _ (by decide) (by decide), j2], by rw [r1 _ (by decide) (by decide), j3], by rw [p1, j4],
        fun b hb => by rw [a1 b hb, j5 b hb], fun s hs => ?_⟩
      rw [a2 s]
      by_cases hsk : s = t - k
      · rw [if_pos (show t < s + (k + 1) by omega), ← hsk]
        have hold := j6 s hs
        rw [if_neg (show ¬ t < s + k by omega)] at hold
        by_cases hle : a i ≤ s
        · have hold2 := j6 (s - a i) (by omega)
          rw [if_neg (show ¬ t < s - a i + k by omega)] at hold2
          rw [hold2, hold]
          simp only [dkF, hle, decide_true, Bool.true_and]
          cases dkF a i s <;> cases dkF a i (s - a i) <;> simp
        · rw [hold]
          simp only [dkF, hle, decide_false, Bool.false_and, Bool.or_false]
          simp
      · rw [if_neg (fun h => hsk h.1), j6 s hs]
        have e : (t < s + k) ↔ (t < s + (k + 1)) := by omega
        by_cases h : t < s + k
        · rw [if_pos h, if_pos (e.mp h)]
        · rw [if_neg h, if_neg (fun h' => h (e.mpr h'))])
  rw [eT1] at hd hc i6
  refine ⟨ρ.set dkK (t + 1), 5 + c', by rw [dkItem, den_seq_ok d1, hd], by omega,
    fun y h1 h2 h3 h4 => by simp [h3, i1 y h1 h2 h3 h4], i4, fun b hb => i5 b hb, fun s hs => ?_⟩
  simp only [St.set_arr]; rw [i6 s hs, if_pos (show t < s + (t + 1) by omega)]

/-- **The table on the machine**: the verdict is `dkF a n t`. -/
theorem dpkC_den (m : St) (a : ℕ → ℕ) (n t : ℕ) (htw : t + 1 < 2 ^ E.w) (hAt : E.A * (t + 1) ≤ 2 ^ (E.w - 1))
    (hAn : E.A * n ≤ 2 ^ (E.w - 1)) (hnw : n < 2 ^ E.w) (ha1 : ∀ i < n, 1 ≤ a i) (haw : ∀ i < n, a i < 2 ^ E.w)
    (hN : m.reg 2000 = n) (hT : m.reg 2005 = t) (ha : ∀ i < n, m.arr 2200 i = a i) :
    ∃ c, den E dpkC m = (.halt (dkF a n t), c) ∧ c ≤ n * ((t + 1) * 29 + 8 + 3) + (t + 1) * 8 + 40 := by
  have htw' : t < 2 ^ E.w := by omega
  have h1 : 1 % 2 ^ E.w = 1 := Nat.mod_eq_of_lt (by omega)
  have hA1 : E.A * (0 + 1) ≤ 2 ^ (E.w - 1) := le_trans (Nat.mul_le_mul_left _ (by omega)) hAt
  set σ1 := m.set dkT1 (t + 1) with hσ1
  have d1 : den E (.asg dkT1 (.bin .add (.r 2005) (.k 1))) m = (.ok σ1, 6) := by
    simp [den, sf, ev, opv, hT, Nat.mod_eq_of_lt htw', h1, Nat.mod_eq_of_lt htw, hσ1]
  obtain ⟨τz, cz, dz, hcz, z1, -, z3, z4⟩ := dkZero_den (E := E) σ1 t htw hAt (by simp [hσ1])
  set σ3 := τz.setA dkR 0 1 with hσ3
  have d3 : den E (.sto dkR (.k 0) (.k 1)) τz = (.ok σ3, 7) := by
    simp [den, sf, ev, h1, hσ3]; simpa using hA1
  have e3 : σ3.reg 2000 = n := by
    simp only [hσ3, St.setA_reg]; rw [z1 _ (by decide)]; simp [hσ1, hN]
  obtain ⟨τo, co, dO, hco, o1, o2, o3, o4, o5⟩ := rep_inv (E := E) (s := dkItem) (c := dkI) (n := 2000) (σ := σ3)
    (by rw [e3]; exact hnw) ((t + 1) * 29 + 8)
    (fun i τ => τ.reg 2000 = n ∧ τ.reg 2005 = t ∧ τ.reg dkT1 = t + 1 ∧ (∀ j < n, τ.arr 2200 j = a j) ∧
      ∀ s ≤ t, τ.arr dkR s = if dkF a i s then 1 else 0)
    ⟨e3, by simp only [hσ3, St.setA_reg]; rw [z1 _ (by decide)]; simp [hσ1, hT],
      by simp only [hσ3, St.setA_reg]; rw [z1 _ (by decide)]; simp [hσ1],
      fun j hj => by
        simp only [hσ3, St.setA_arr, show (2200 : ℕ) ≠ 2150 by decide, false_and, if_false]
        rw [z3 _ (by decide)]; simp [hσ1, ha j hj],
      fun s hs => by
        simp only [hσ3, St.setA_arr, true_and, dkF]
        by_cases h0 : s = 0
        · simp [h0]
        · rw [if_neg h0, z4 s (by omega)]; simp [h0]⟩
    (by
      rw [e3]
      intro i hi τ ⟨j1, j2, j3, j4, j5⟩
      obtain ⟨τ', c, hd, hc, r1, -, a1, a2⟩ := dkItem_den (E := E) τ a t i htw hAt
        (le_trans (Nat.mul_le_mul_left _ (by omega)) hAn) (by omega) (ha1 i hi) (haw i hi) j2 j3 (j4 i hi) j5
      exact ⟨τ', c, hd, hc, by rw [r1 _ (by decide) (by decide) (by decide) (by decide), j1],
        by rw [r1 _ (by decide) (by decide) (by decide) (by decide), j2],
        by rw [r1 _ (by decide) (by decide) (by decide) (by decide), j3],
        fun j hj => by rw [a1 _ (by decide), j4 j hj], a2⟩)
  rw [e3] at dO hco o5
  have eR : (τo.set dkI n).arr dkR t = if dkF a n t then 1 else 0 := by simp only [St.set_arr]; exact o5 t le_rfl
  have eT : (τo.set dkI n).reg 2005 = t := by simp [o2]
  have hpre : den E dpkC m = ((den E (.ite (.ld dkR (.r 2005)) (.k 1) (.halt false) (.halt true)) (τo.set dkI n)).1,
      6 + (cz + (7 + (co + (den E (.ite (.ld dkR (.r 2005)) (.k 1) (.halt false) (.halt true))
        (τo.set dkI n)).2)))) := by
    rw [dpkC, den_seq_ok d1, den_seq_ok dz, den_seq_ok d3, den_seq_ok dO]
  rcases hv : dkF a n t with _ | _
  · rw [hv] at eR
    refine ⟨6 + (cz + (7 + (co + 9))), ?_, by omega⟩
    rw [hpre]
    simp [den, sf, ev, o2, Nat.mod_eq_of_lt htw', o5 t le_rfl, hv, hAt, h1]
  · rw [hv] at eR
    refine ⟨6 + (cz + (7 + (co + 10))), ?_, by omega⟩
    rw [hpre]
    simp [den, sf, ev, o2, Nat.mod_eq_of_lt htw', o5 t le_rfl, hv, hAt, h1]

end

end SS.Fast.Impl.HL

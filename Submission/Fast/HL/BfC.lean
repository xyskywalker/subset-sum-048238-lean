import Submission.Fast.HL.BfMath
import Submission.Fast.HL.Fold

/-!
# Brute force over masks on the machine (the small-`n` fallback)

Inputs: `n` in register `bfN` (2100), `t` in `bfT` (2101), `a i` in array `bfA` (2100) for `i < n`.
`bfC`: for every mask `x < 2^n` sum the `a i` over the set bits and halt `true` on a hit; halt `false` after the
loop. `bf_den`: the verdict is whether some subset hits `t`, after at most `2^n (23 n + 16) + 10` steps.
Registers 2100–2105, array 2100.
-/

open Finset

namespace SS.Fast.Impl.HL

scoped notation "bfN" => (2100 : ℕ)
scoped notation "bfT" => (2101 : ℕ)
scoped notation "bfX" => (2102 : ℕ)
scoped notation "bfM" => (2103 : ℕ)
scoped notation "bfI" => (2104 : ℕ)
scoped notation "bfS" => (2105 : ℕ)
scoped notation "bfA" => (2100 : ℕ)

/-- Add `a i` when bit `i` of `x` is set. -/
def bfAdd : Cm :=
  .ite (.k 0) (.bin .and (.bin .shr (.r bfX) (.r bfI)) (.k 1))
    (.asg bfS (.bin .add (.r bfS) (.ld bfA (.r bfI)))) .skip

/-- One mask: sum, then halt `true` if the sum is `t`. -/
def bfBody : Cm :=
  .seq (.asg bfS (.k 0)) (.seq (.rep bfI bfN bfAdd)
    (.ite (.r bfS) (.r bfT) .skip (.ite (.r bfT) (.r bfS) .skip (.halt true))))

/-- The brute-force search. -/
def bfC : Cm := .seq (.asg bfM (.bin .shl (.k 1) (.r bfN))) (.seq (.rep bfX bfM bfBody) (.halt false))

section
variable {E : Env}

theorem bf_bit (x i : ℕ) : (x >>> i &&& 1 = 0 ↔ x.testBit i = false) ∧ (x >>> i &&& 1 ≠ 0 → x >>> i &&& 1 = 1) := by
  rw [Nat.and_one_is_mod, Nat.shiftRight_eq_div_pow, Nat.testBit_eq_decide_div_mod_eq]
  constructor
  · simp
  · intro h; omega

/-- One inner step. -/
theorem bfAdd_den (a : ℕ → ℕ) (x n k : ℕ) (τ : St) (hw : 1 ≤ E.w) (hk : k < n)
    (hA : E.A * n ≤ 2 ^ (E.w - 1)) (hxw : x < 2 ^ E.w) (hkw : k < 2 ^ E.w)
    (hX : τ.reg bfX = x) (hS : τ.reg bfS = bfSum a x k) (ha : τ.arr bfA k = a k)
    (hsum : bfSum a x (k + 1) < 2 ^ E.w) :
    ∃ τ' c, den E bfAdd (τ.set bfI k) = (.ok τ', c) ∧ c ≤ 20 ∧ τ'.reg bfS = bfSum a x (k + 1) ∧
      (∀ y, y ≠ bfS → y ≠ bfI → τ'.reg y = τ.reg y) ∧ τ'.arr = τ.arr ∧ τ'.pos = τ.pos := by
  have h1 : 1 % 2 ^ E.w = 1 := Nat.mod_eq_of_lt (Nat.one_lt_two_pow (by omega))
  have hS' : bfSum a x k < 2 ^ E.w := lt_of_le_of_lt (by rw [bfSum_succ]; omega) hsum
  have hAk : E.A * (k + 1) ≤ 2 ^ (E.w - 1) := le_trans (Nat.mul_le_mul_left _ hk) hA
  rcases hb : x.testBit k with _ | _
  · have hz : x >>> k &&& 1 = 0 := (bf_bit x k).1.mpr hb
    refine ⟨τ.set bfI k, 10, ?_, by norm_num, ?_, ?_, rfl, rfl⟩
    · simp [bfAdd, den, sf, ev, opv, hX, Nat.mod_eq_of_lt hxw, Nat.mod_eq_of_lt hkw, h1, hz]
    · rw [bfSum_succ, hb]; simp [hS]
    · intro y h1 h2; simp [h2]
  · have hnz : x >>> k &&& 1 ≠ 0 := fun h => by rw [(bf_bit x k).1.mp h] at hb; exact absurd hb (by simp)
    have ho := (bf_bit x k).2 hnz
    rw [bfSum_succ, hb] at hsum
    simp only [if_true] at hsum
    refine ⟨(τ.set bfI k).set bfS (bfSum a x k + a k), 16, ?_, by norm_num, ?_, ?_, rfl, rfl⟩
    · simp [bfAdd, den, sf, ev, opv, hX, hS, Nat.mod_eq_of_lt hxw, Nat.mod_eq_of_lt hkw, h1, ho, ha, hAk,
        Nat.mod_eq_of_lt hS', Nat.mod_eq_of_lt hsum]
    · rw [bfSum_succ, hb]; simp
    · intro y h1 h2; simp [h1, h2]

/-- The final comparison of one mask. -/
theorem bfCmp_den (ρ : St) (S t : ℕ) (hS : ρ.reg bfS = S) (hT : ρ.reg bfT = t) (hSw : S < 2 ^ E.w)
    (htw : t < 2 ^ E.w) :
    (S = t → ∃ c, den E (.ite (.r bfS) (.r bfT) .skip (.ite (.r bfT) (.r bfS) .skip (.halt true))) ρ =
      (.halt true, c) ∧ c ≤ 9) ∧
    (S ≠ t → ∃ c, den E (.ite (.r bfS) (.r bfT) .skip (.ite (.r bfT) (.r bfS) .skip (.halt true))) ρ =
      (.ok ρ, c) ∧ c ≤ 9) := by
  constructor
  · intro h; subst h
    exact ⟨9, by simp [den, sf, ev, hS, hT, Nat.mod_eq_of_lt hSw], le_refl _⟩
  · intro h
    rcases Nat.lt_or_gt_of_ne h with h' | h'
    · exact ⟨3, by simp [den, sf, ev, hS, hT, Nat.mod_eq_of_lt hSw, Nat.mod_eq_of_lt htw, h'], by norm_num⟩
    · exact ⟨7, by simp [den, sf, ev, hS, hT, Nat.mod_eq_of_lt hSw, Nat.mod_eq_of_lt htw, h',
        Nat.not_lt.mpr h'.le], by norm_num⟩

/-- One mask. -/
theorem bfBody_den (a : ℕ → ℕ) (x n t : ℕ) (ν : St) (hw : 1 ≤ E.w)
    (hA : E.A * n ≤ 2 ^ (E.w - 1)) (hxw : x < 2 ^ E.w) (hnw : n < 2 ^ E.w) (htw : t < 2 ^ E.w)
    (hsw : ∑ i ∈ range n, a i < 2 ^ E.w)
    (hX : ν.reg bfX = x) (hN : ν.reg bfN = n) (hT : ν.reg bfT = t) (ha : ∀ i < n, ν.arr bfA i = a i) :
    (bfSum a x n = t → ∃ c, den E bfBody ν = (.halt true, c) ∧ c ≤ 23 * n + 14) ∧
    (bfSum a x n ≠ t → ∃ ν' c, den E bfBody ν = (.ok ν', c) ∧ c ≤ 23 * n + 14 ∧ ν'.reg bfN = n ∧
      ν'.reg bfT = t ∧ ν'.arr = ν.arr ∧ ν'.pos = ν.pos) := by
  have h0 : 0 % 2 ^ E.w % 2 ^ E.w = 0 := by simp
  set ν1 := ν.set bfS 0 with hν1
  have d1 : den E (.asg bfS (.k 0)) ν = (.ok ν1, 2) := by simp [den, sf, ev, hν1]
  have hN1 : ν1.reg bfN = n := by simp [hν1, hN]
  obtain ⟨τ, c2, d2, hc2, I1, I2, I3, I4, I5, I6⟩ := rep_inv (E := E) (s := bfAdd) (c := bfI) (n := bfN) (σ := ν1)
    (by rw [hN1]; exact hnw) 20
    (fun k τ => τ.reg bfS = bfSum a x k ∧ τ.reg bfX = x ∧ τ.reg bfN = n ∧ τ.reg bfT = t ∧ τ.arr = ν.arr ∧
      τ.pos = ν.pos)
    ⟨by simp [hν1, bfSum], by simp [hν1, hX], hN1, by simp [hν1, hT], rfl, rfl⟩
    (by
      rw [hN1]
      intro k hk τ ⟨i1, i2, i3, i4, i5, i6⟩
      obtain ⟨τ', c, hd, hc, j1, j2, j3, j4⟩ := bfAdd_den (E := E) a x n k τ hw hk hA hxw (by omega) i2 i1
        (by rw [i5]; exact ha k hk) (lt_of_le_of_lt (bfSum_le a x (by omega)) hsw)
      exact ⟨τ', c, hd, hc, j1, by rw [j2 _ (by decide) (by decide), i2], by rw [j2 _ (by decide) (by decide), i3],
        by rw [j2 _ (by decide) (by decide), i4], by rw [j3, i5], by rw [j4, i6]⟩)
  try rw [hN1] at d2
  try rw [hN1] at hc2
  try rw [hN1] at I1
  have hSw : bfSum a x n < 2 ^ E.w := lt_of_le_of_lt (bfSum_le a x le_rfl) hsw
  have eB : den E bfBody ν = ((den E (.ite (.r bfS) (.r bfT) .skip (.ite (.r bfT) (.r bfS) .skip (.halt true)))
      (τ.set bfI n)).1, 2 + (c2 + (den E (.ite (.r bfS) (.r bfT) .skip (.ite (.r bfT) (.r bfS) .skip (.halt true)))
      (τ.set bfI n)).2)) := by
    rw [bfBody, den_seq_ok d1, den_seq_ok d2]
  have cS : (τ.set bfI n).reg bfS = bfSum a x n := by simp [I1]
  have cT : (τ.set bfI n).reg bfT = t := by simp [I4]
  obtain ⟨hy, hno⟩ := bfCmp_den (E := E) (τ.set bfI n) _ t cS cT hSw htw
  constructor
  · intro h
    obtain ⟨c, hd, hc⟩ := hy h
    refine ⟨_, by rw [eB, hd], ?_⟩
    simp only; omega
  · intro h
    obtain ⟨c, hd, hc⟩ := hno h
    refine ⟨τ.set bfI n, _, by rw [eB, hd], by simp only; omega, by simp [I3], cT, I5, I6⟩

/-- A counted loop whose body halts `true` exactly at the passes `k` with `Q k`. -/
theorem bf_repH (f : St → R × ℕ) (c N C : ℕ) (Q : ℕ → Prop) (I : ℕ → St → Prop)
    (hstep : ∀ k < N, ∀ τ, I k τ → (Q k → ∃ c1, f (τ.set c k) = (.halt true, c1) ∧ c1 ≤ C) ∧
      (¬ Q k → ∃ τ' c1, f (τ.set c k) = (.ok τ', c1) ∧ c1 ≤ C ∧ I (k + 1) τ')) :
    ∀ r k τ, k + r = N → I k τ →
      ((∃ j, k ≤ j ∧ j < N ∧ Q j) → ∃ c', repD f c r k τ = (.halt true, c') ∧ c' ≤ r * (C + 3) + 2) ∧
      ((∀ j, k ≤ j → j < N → ¬ Q j) → ∃ τ' c', repD f c r k τ = (.ok τ', c') ∧ c' ≤ r * (C + 3) + 2)
  | 0, k, τ, hk, _ => ⟨fun ⟨j, h1, h2, _⟩ => absurd h2 (by omega), fun _ => ⟨τ.set c k, 2, by simp only [repD], by omega⟩⟩
  | r + 1, k, τ, hk, hI => by
    have hr : (r + 1) * (C + 3) = r * (C + 3) + (C + 3) := by ring
    obtain ⟨hy, hn⟩ := hstep k (by omega) τ hI
    by_cases hq : Q k
    · obtain ⟨c1, hf, hc1⟩ := hy hq
      exact ⟨fun _ => ⟨c1 + 1, by simp only [repD, hf], by omega⟩, fun h => absurd hq (h k le_rfl (by omega))⟩
    · obtain ⟨τ1, c1, hf, hc1, hI1⟩ := hn hq
      obtain ⟨ih1, ih2⟩ := bf_repH f c N C Q I hstep r (k + 1) τ1 (by omega) hI1
      constructor
      · rintro ⟨j, h1, h2, h3⟩
        have hkj : k ≠ j := fun e => hq (e ▸ h3)
        obtain ⟨c', hd, hc'⟩ := ih1 ⟨j, by omega, h2, h3⟩
        exact ⟨c1 + 3 + c', by simp only [repD, hf, hd], by omega⟩
      · intro h
        obtain ⟨τ', c', hd, hc'⟩ := ih2 fun j h1 h2 => h j (by omega) h2
        exact ⟨τ', c1 + 3 + c', by simp only [repD, hf, hd], by omega⟩

/-- The brute-force search on the machine. -/
theorem bf_den (a : ℕ → ℕ) (n t : ℕ) (σ : St) (hw : 1 ≤ E.w) (hnw : n < E.w)
    (hA : E.A * n ≤ 2 ^ (E.w - 1)) (htw : t < 2 ^ E.w) (hsw : ∑ i ∈ range n, a i < 2 ^ E.w)
    (hN : σ.reg bfN = n) (hT : σ.reg bfT = t) (ha : ∀ i < n, σ.arr bfA i = a i) :
    ∃ c, den E bfC σ = (.halt (decide (∃ x < 2 ^ n, bfSum a x n = t)), c) ∧ c ≤ 2 ^ n * (23 * n + 17) + 10 := by
  have h2n : 2 ^ n < 2 ^ E.w := Nat.pow_lt_pow_right (by norm_num) hnw
  have hn2 : n < 2 ^ E.w := lt_trans (Nat.lt_two_pow_self) h2n
  have h1 : 1 % 2 ^ E.w = 1 := Nat.mod_eq_of_lt (Nat.one_lt_two_pow (by omega))
  set σ1 := σ.set bfM (2 ^ n) with hσ1
  have d1 : den E (.asg bfM (.bin .shl (.k 1) (.r bfN))) σ = (.ok σ1, 6) := by
    simp [den, sf, ev, opv, hσ1, hN, h1, Nat.mod_eq_of_lt hn2, Nat.shiftLeft_eq, Nat.mod_eq_of_lt h2n]
  have hM1 : σ1.reg bfM = 2 ^ n := by simp [hσ1]
  have key := bf_repH (den E bfBody) bfX (2 ^ n) (23 * n + 14) (fun x => bfSum a x n = t)
    (fun _ τ => τ.reg bfN = n ∧ τ.reg bfT = t ∧ τ.arr = σ.arr)
    (by
      intro k hk τ ⟨i1, i2, i3⟩
      obtain ⟨hy, hno⟩ := bfBody_den (E := E) a k n t (τ.set bfX k) hw hA (by omega) hn2 htw hsw (by simp)
        (by simp [i1]) (by simp [i2]) (by intro i hi; simp only [St.set_arr]; rw [i3]; exact ha i hi)
      refine ⟨hy, fun hq => ?_⟩
      obtain ⟨ν', c, hd, hc, j1, j2, j3, -⟩ := hno hq
      exact ⟨ν', c, hd, hc, j1, j2, by rw [j3]; simp [i3]⟩)
    (2 ^ n) 0 σ1 (by omega) ⟨by simp [hσ1, hN], by simp [hσ1, hT], rfl⟩
  have eR : den E (.rep bfX bfM bfBody) σ1 = ((repD (den E bfBody) bfX (2 ^ n) 0 σ1).1,
      1 + (repD (den E bfBody) bfX (2 ^ n) 0 σ1).2) := by
    simp only [den, hM1, if_pos h2n]
  have hcost : 1 + ((2 ^ n) * (23 * n + 14 + 3) + 2) + 6 + 1 ≤ 2 ^ n * (23 * n + 17) + 10 := by
    have : (23 * n + 14 + 3) = 23 * n + 17 := by ring
    rw [this]; omega
  by_cases hex : ∃ x < 2 ^ n, bfSum a x n = t
  · obtain ⟨c', hd, hc'⟩ := key.1 (by obtain ⟨x, hx, h⟩ := hex; exact ⟨x, by omega, hx, h⟩)
    have dR : den E (.rep bfX bfM bfBody) σ1 = (.halt true, 1 + c') := by rw [eR, hd]
    refine ⟨6 + (1 + c'), ?_, by omega⟩
    rw [bfC, den_seq_ok d1, den_seq_halt dR, decide_eq_true hex]
  · obtain ⟨τ', c', hd, hc'⟩ := key.2 (fun j _ hj h => hex ⟨j, hj, h⟩)
    have dR : den E (.rep bfX bfM bfBody) σ1 = (.ok τ', 1 + c') := by rw [eR, hd]
    refine ⟨6 + (1 + c' + 1), ?_, by omega⟩
    rw [bfC, den_seq_ok d1, den_seq_ok dR, decide_eq_false hex]
    simp [den]

/-- The verdict in the official form. -/
theorem bf_den_yes (a : ℕ → ℕ) (n t : ℕ) (σ : St) (hw : 1 ≤ E.w) (hnw : n < E.w)
    (hA : E.A * n ≤ 2 ^ (E.w - 1)) (htw : t < 2 ^ E.w) (hsw : ∑ i ∈ range n, a i < 2 ^ E.w)
    (hN : σ.reg bfN = n) (hT : σ.reg bfT = t) (ha : ∀ i < n, σ.arr bfA i = a i) :
    ∃ v c, den E bfC σ = (.halt v, c) ∧ c ≤ 2 ^ n * (23 * n + 17) + 10 ∧
      (v = true ↔ ∃ S : Fin n → Bool, (List.ofFn fun i : Fin n => if S i then a i else 0).sum = t) ∧
      (v = true ↔ ∃ I : Finset (Fin n), ∑ i ∈ I, a i = t) := by
  obtain ⟨c, hd, hc⟩ := bf_den a n t σ hw hnw hA htw hsw hN hT ha
  exact ⟨_, c, hd, hc, by rw [decide_eq_true_iff, bf_exists_yes], by rw [decide_eq_true_iff, bf_exists_finset]⟩

/-- The search is well formed for any layout with more than 2100 arrays. -/
theorem bfC_wf (hA : 2100 < E.A) (hS : 2106 ≤ E.S) : WFc E bfC := by
  simp [bfC, bfBody, bfAdd, WFc, WFe, RegW, RegR, isT, need, wr, bB, nT, tB]
  omega

end

end SS.Fast.Impl.HL

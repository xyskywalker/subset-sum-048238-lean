import Submission.Fast.HL.Core

/-!
# Reading the input

After the prologue, register `2000` holds `n` and register `2001` the base `B` of the saved cells: input cell `j`
sits at `B + j - 1` when `j < S0` and in place otherwise (`brAd`). `brInC aIn S0` puts `a_1, …, a_n` into array
`aIn` (index `k` for `a_{k+1}`) and `t` (cell `n+1`) into register `2005`; it writes registers `2004`–`2006`.
-/

namespace SS.Fast.Impl.HL

/-- Where input cell `j` sits after the prologue. -/
def brAd (B S0 j : ℕ) : ℕ := if j < S0 then B + j - 1 else j

/-- The loop body: `aIn[k] := cell (k+1)`. -/
def brInB (aIn : ℕ) : Cm :=
  .ite (.bin .add (.r 2004) (.k 1)) (.r 2006)
    (.sto aIn (.r 2004) (.ro (.bin .add (.r 2001) (.r 2004))))
    (.sto aIn (.r 2004) (.ro (.bin .add (.r 2004) (.k 1))))

/-- `t := cell (n+1)`. -/
def brInT : Cm :=
  .ite (.bin .add (.r 2000) (.k 1)) (.r 2006)
    (.asg 2005 (.ro (.bin .add (.r 2001) (.r 2000))))
    (.asg 2005 (.ro (.bin .add (.r 2000) (.k 1))))

/-- The input routine. -/
def brInC (aIn S0 : ℕ) : Cm := .seq (.asg 2006 (.k S0)) (.seq (.rep 2004 2000 (brInB aIn)) brInT)

theorem brInC_wr (aIn S0 : ℕ) : wr (brInC aIn S0) = [2006, 2004, 2005, 2005] := by
  simp [brInC, brInB, brInT, wr]

section
variable {E : Env}

theorem brInC_wf (aIn S0 : ℕ) (hA : aIn < E.A) (hS : 2100 ≤ E.S) : WFc E (brInC aIn S0) := by
  have h3 : ∀ y, 2000 ≤ y → y < 2100 → RegR E y ∧ ¬ isT y := fun y h1 h2 =>
    ⟨⟨by omega, by omega⟩, by unfold isT tB; omega⟩
  have hb : bB = 100000 := rfl
  refine ⟨⟨⟨by omega, by omega, by omega⟩, by unfold isT tB; omega, trivial, by unfold need nT; omega⟩,
    ⟨⟨by omega, by omega, by omega⟩, by unfold isT tB; omega, (h3 2000 le_rfl (by omega)).1,
      (h3 2000 le_rfl (by omega)).2, by omega, by simp [brInB, wr], by simp [brInB, wr], ?_⟩, ?_⟩
  · refine ⟨⟨h3 2004 (by omega) (by omega), trivial⟩, h3 2006 (by omega) (by omega),
      by simp [need, nT], by simp [need, nT], ⟨hA, h3 2004 (by omega) (by omega),
      ⟨h3 2001 (by omega) (by omega), h3 2004 (by omega) (by omega)⟩, by simp [need, nT], by simp [need, nT]⟩,
      ⟨hA, h3 2004 (by omega) (by omega), ⟨h3 2004 (by omega) (by omega), trivial⟩, by simp [need, nT],
        by simp [need, nT]⟩⟩
  · refine ⟨⟨h3 2000 (by omega) (by omega), trivial⟩, h3 2006 (by omega) (by omega),
      by simp [need, nT], by simp [need, nT], ⟨⟨⟨by omega, by omega, by omega⟩, by unfold isT tB; omega,
      ⟨h3 2001 (by omega) (by omega), h3 2000 (by omega) (by omega)⟩, by simp [need, nT]⟩,
      ⟨⟨by omega, by omega, by omega⟩, by unfold isT tB; omega, ⟨h3 2000 (by omega) (by omega), trivial⟩,
        by simp [need, nT]⟩⟩⟩

/-- Size conditions for reading the input. -/
structure BrInH (E : Env) (aIn S0 n B : ℕ) : Prop where
  w1 : 1 ≤ E.w
  A : aIn < E.A
  S : E.S ≤ S0
  SB : S0 ≤ B
  nB : n + 1 < B
  BH : B + S0 < 2 ^ (E.w - 1)
  nA : E.A * (n + 1) ≤ 2 ^ (E.w - 1)

theorem BrInH.pw {aIn S0 n B : ℕ} (h : BrInH E aIn S0 n B) : 2 ^ (E.w - 1) < 2 ^ E.w := by
  have := pow_w E.w h.w1; have : 1 ≤ 2 ^ (E.w - 1) := Nat.one_le_two_pow; omega

/-- One pass of the body. -/
theorem brInB_den {aIn S0 n B k : ℕ} (h : BrInH E aIn S0 n B) (hk : k < n) (τ : St)
    (h1 : τ.reg 2001 = B) (h6 : τ.reg 2006 = S0) :
    ∃ c, den E (brInB aIn) (τ.set 2004 k) = (.ok ((τ.set 2004 k).setA aIn k (E.ro (brAd B S0 (k + 1)))), c) ∧
      c ≤ 20 := by
  have hp := h.pw; have := h.BH; have := h.nB; have := h.SB; have := h.S; have hnA := h.nA
  have hA1 : E.A * (k + 1) ≤ 2 ^ (E.w - 1) :=
    le_trans (Nat.mul_le_mul_left _ (by omega)) hnA
  have m1 : 1 % 2 ^ E.w = 1 := Nat.mod_eq_of_lt (by omega)
  have mk : k % 2 ^ E.w = k := Nat.mod_eq_of_lt (by omega)
  have mk1 : (k + 1) % 2 ^ E.w = k + 1 := Nat.mod_eq_of_lt (by omega)
  have mS : S0 % 2 ^ E.w = S0 := Nat.mod_eq_of_lt (by omega)
  have mB : B % 2 ^ E.w = B := Nat.mod_eq_of_lt (by omega)
  by_cases hc : k + 1 < S0
  · have mBk : (B + k) % 2 ^ E.w = B + k := Nat.mod_eq_of_lt (by omega)
    have c1 : E.S ≤ B + k := by omega
    have c2 : B + k < 2 ^ (E.w - 1) := by omega
    have hadr : brAd B S0 (k + 1) = B + k := by rw [brAd, if_pos hc]; omega
    have e : den E (brInB aIn) (τ.set 2004 k) = (.ok ((τ.set 2004 k).setA aIn k (E.ro (brAd B S0 (k + 1)))),
        ecost (.bin .add (.r 2004) (.k 1)) + ecost (.r 2006) + 1 +
          (ecost (.r 2004) + ecost (.ro (.bin .add (.r 2001) (.r 2004))) + 3)) := by
      simp [brInB, den, sf, ev, opv, h1, h6, m1, mk, mk1, mS, mB, mBk, hc, c1, c2, hA1, hadr]
    exact ⟨_, e, by simp⟩
  · have c1 : E.S ≤ k + 1 := by omega
    have c2 : k + 1 < 2 ^ (E.w - 1) := by omega
    have hadr : brAd B S0 (k + 1) = k + 1 := by rw [brAd, if_neg hc]
    have e : den E (brInB aIn) (τ.set 2004 k) = (.ok ((τ.set 2004 k).setA aIn k (E.ro (brAd B S0 (k + 1)))),
        ecost (.bin .add (.r 2004) (.k 1)) + ecost (.r 2006) + 2 +
          (ecost (.r 2004) + ecost (.ro (.bin .add (.r 2004) (.k 1))) + 3)) := by
      simp [brInB, den, sf, ev, opv, h6, m1, mk, mk1, mS, hc, c1, c2, hA1, hadr]
    exact ⟨_, e, by simp⟩

/-- The last step: `t := cell (n+1)`. -/
theorem brInT_den {aIn S0 n B : ℕ} (h : BrInH E aIn S0 n B) (τ : St)
    (h0 : τ.reg 2000 = n) (h1 : τ.reg 2001 = B) (h6 : τ.reg 2006 = S0) :
    ∃ c, den E brInT τ = (.ok (τ.set 2005 (E.ro (brAd B S0 (n + 1)) % 2 ^ E.w)), c) ∧ c ≤ 20 := by
  have hp := h.pw; have := h.BH; have := h.nB; have := h.SB; have := h.S
  have m1 : 1 % 2 ^ E.w = 1 := Nat.mod_eq_of_lt (by omega)
  have mk : n % 2 ^ E.w = n := Nat.mod_eq_of_lt (by omega)
  have mk1 : (n + 1) % 2 ^ E.w = n + 1 := Nat.mod_eq_of_lt (by omega)
  have mS : S0 % 2 ^ E.w = S0 := Nat.mod_eq_of_lt (by omega)
  have mB : B % 2 ^ E.w = B := Nat.mod_eq_of_lt (by omega)
  by_cases hc : n + 1 < S0
  · have mBk : (B + n) % 2 ^ E.w = B + n := Nat.mod_eq_of_lt (by omega)
    have c1 : E.S ≤ B + n := by omega
    have c2 : B + n < 2 ^ (E.w - 1) := by omega
    have hadr : brAd B S0 (n + 1) = B + n := by rw [brAd, if_pos hc]; omega
    have e : den E brInT τ = (.ok (τ.set 2005 (E.ro (brAd B S0 (n + 1)) % 2 ^ E.w)),
        ecost (.bin .add (.r 2000) (.k 1)) + ecost (.r 2006) + 1 +
          (ecost (.ro (.bin .add (.r 2001) (.r 2000))) + 1)) := by
      simp [brInT, den, sf, ev, opv, h0, h1, h6, m1, mk, mk1, mS, mB, mBk, hc, c1, c2, hadr]
    exact ⟨_, e, by simp⟩
  · have c1 : E.S ≤ n + 1 := by omega
    have c2 : n + 1 < 2 ^ (E.w - 1) := by omega
    have hadr : brAd B S0 (n + 1) = n + 1 := by rw [brAd, if_neg hc]
    have e : den E brInT τ = (.ok (τ.set 2005 (E.ro (brAd B S0 (n + 1)) % 2 ^ E.w)),
        ecost (.bin .add (.r 2000) (.k 1)) + ecost (.r 2006) + 2 +
          (ecost (.ro (.bin .add (.r 2000) (.k 1))) + 1)) := by
      simp [brInT, den, sf, ev, opv, h0, h6, m1, mk, mk1, mS, hc, c1, c2, hadr]
    exact ⟨_, e, by simp⟩

/-- **The input routine.** -/
theorem brInC_den {aIn S0 n B : ℕ} (h : BrInH E aIn S0 n B) (σ : St) (hn : σ.reg 2000 = n)
    (hB : σ.reg 2001 = B) :
    ∃ τ c, den E (brInC aIn S0) σ = (.ok τ, c) ∧ c ≤ cc S0 + 23 * n + 30 ∧ τ.pos = σ.pos ∧
      (∀ k < n, τ.arr aIn k = E.ro (brAd B S0 (k + 1))) ∧ τ.reg 2005 = E.ro (brAd B S0 (n + 1)) % 2 ^ E.w ∧
      (∀ y, y ≠ 2004 → y ≠ 2005 → y ≠ 2006 → τ.reg y = σ.reg y) ∧ (∀ b, b ≠ aIn → τ.arr b = σ.arr b) := by
  have hp := h.pw; have := h.BH; have := h.nB; have := h.SB
  have mS : S0 % 2 ^ E.w % 2 ^ E.w = S0 := by rw [Nat.mod_mod, Nat.mod_eq_of_lt (by omega)]
  set σ1 := σ.set 2006 (S0 % 2 ^ E.w % 2 ^ E.w) with hσ1
  have e1 : den E (.asg 2006 (.k S0)) σ = (.ok σ1, cc S0 + 1) := by simp [den, sf, ev, hσ1]
  have hN : σ1.reg 2000 < 2 ^ E.w := by simp [hσ1, hn]; omega
  obtain ⟨τ, c2, e2, hc2, hI⟩ := rep_inv (s := brInB aIn) (c := 2004) (n := 2000) hN 20
    (fun k τ => (∀ y, y ≠ 2004 → τ.reg y = σ1.reg y) ∧ τ.pos = σ.pos ∧
      (∀ j < k, τ.arr aIn j = E.ro (brAd B S0 (j + 1))) ∧ (∀ b, b ≠ aIn → τ.arr b = σ.arr b))
    ⟨fun _ _ => rfl, rfl, fun _ h => absurd h (Nat.not_lt_zero _), fun _ _ => rfl⟩
    (by
      intro k hk τ ⟨hr, hpos, ha, hb⟩
      have hk' : k < n := by simpa [hσ1, hn] using hk
      obtain ⟨c, e, hc⟩ := brInB_den h hk' τ (by rw [hr 2001 (by omega)]; simp [hσ1, hB])
        (by rw [hr 2006 (by omega)]; simp [hσ1, mS])
      refine ⟨_, c, e, hc, fun y hy => ?_, ?_, fun j hj => ?_, fun b hb' => ?_⟩
      · simp only [St.setA_reg, St.set_reg, if_neg hy]; exact hr y hy
      · simp [hpos]
      · simp only [St.setA_arr, St.set_arr, true_and]
        by_cases hjk : j = k
        · rw [if_pos hjk, hjk]
        · rw [if_neg hjk]; exact ha j (by omega)
      · funext i; simp only [St.setA_arr, St.set_arr]; rw [if_neg (by tauto)]; exact congrFun (hb b hb') i)
  have hσn : σ1.reg 2000 = n := by simp [hσ1, hn]
  rw [hσn] at e2 hc2 hI
  obtain ⟨hr, hpos, ha, hb⟩ := hI
  set σ2 := τ.set 2004 n
  obtain ⟨c3, e3, hc3⟩ := brInT_den h σ2 (by simp [σ2]; rw [hr 2000 (by omega)]; exact hσn)
    (by simp [σ2]; rw [hr 2001 (by omega)]; simp [hσ1, hB]) (by simp [σ2]; rw [hr 2006 (by omega)]; simp [hσ1, mS])
  refine ⟨σ2.set 2005 (E.ro (brAd B S0 (n + 1)) % 2 ^ E.w), cc S0 + 1 + (c2 + c3), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [brInC, den_seq_ok e1, den_seq_ok e2, e3]
  · omega
  · simp [σ2, hpos]
  · intro k hk; simp only [St.set_arr, σ2]; exact ha k hk
  · simp
  · intro y h4 h5 h6; simp only [St.set_reg, σ2, if_neg h5, if_neg h4]; rw [hr y h4]; simp [hσ1, h6]
  · intro b hb'; simp only [St.set_arr, σ2]; exact hb b hb'

end

end SS.Fast.Impl.HL

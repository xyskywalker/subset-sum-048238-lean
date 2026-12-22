import Submission.Fast.HL.DpC

/-!
# Splitting the main case by the size of the numbers (`LM08-R3`)

`dpSplit s1 s2` recomputes `M = max(t, a)` and runs `s1` when `2^(⌈12n/25⌉-1) ≤ M` (for `n ≥ 1` and
positive inputs: `12 * n ≤ 25 * bits`, guaranteeing `wordLength n bits ≥ 5.92 * n + 7`), and `s2`
(exact 0/1-knapsack DP at rate `12/25 = 0.48 < 0.48238`) otherwise. Registers 1950, 1951, 1954.
-/

open Finset

namespace SS.Fast.Impl.HL

scoped notation "dpG" => (1954 : ℕ)

/-- `⌈12n/25⌉ - 1 = (12n + 24)/25 - 1`. -/
def eE : Ex := .bin .sub (.bin .div (.bin .add (.bin .mul (.k 12) (.r 2000)) (.k 24)) (.k 25)) (.k 1)
def dpT2 : Cm := .seq (.asg dpG (.k 0)) (.ite (.k 0) (.bin .shr (.r dpM) eE) (.asg dpG (.k 1)) .skip)
def dpBig : Cm := .seq dpMx dpT2
/-- Run `s1` on large numbers, `s2` on small ones. -/
def dpSplit (s1 s2 : Stmt) : Stmt := .seq (comp dpBig) (.ite 0 dpG s1 s2)

theorem dpBig_wfB : wfcB 2300 dpBig = true := by decide +kernel

section
variable {E : Env}

theorem dpSplit_wf (hT : TLay E) (hA : 2300 ≤ E.A) (hS : bB ≤ E.S) {s1 s2 : Stmt} (h1 : WF E s1)
    (h2 : WF E s2) : WF E (dpSplit s1 s2) := by
  have hS' : 100000 ≤ E.S := hS
  exact ⟨comp_wf hT _ (wfcB_ok hA hS _ dpBig_wfB), ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, h1, h2⟩

theorem dp_big_den (σ : St) (n t : ℕ) (aN : ℕ → ℕ) (hn : σ.reg 2000 = n) (ht : σ.reg 2005 = t)
    (ha : ∀ j < n, σ.arr 2200 j = aN j) (hw7 : 7 ≤ E.w) (hnw : 12 * n + 24 < 2 ^ E.w) (hnw0 : n < E.w)
    (hn1 : 1 ≤ n) (hA : E.A * n ≤ 2 ^ (E.w - 1)) (htw : t < 2 ^ E.w) (haw : ∀ j < n, aN j < 2 ^ E.w) :
    ∃ τ c, den E dpBig σ = (.ok τ, c) ∧ c ≤ 14 * n + 200 ∧
      τ.reg dpG = (if 2 ^ ((12 * n + 24) / 25 - 1) ≤ mxL aN t n then 1 else 0) ∧
      τ.arr = σ.arr ∧ τ.pos = σ.pos ∧ ∀ y, y ≠ dpM → y ≠ dpI → y ≠ dpG → τ.reg y = σ.reg y := by
  obtain ⟨τ2, c2, d2, hc2, rM, j2, j3, j4⟩ := dp_mx_den σ n t aN hn ht ha hw7 hnw0 hA htw haw
  have h7 : 2 ^ 7 ≤ 2 ^ E.w := Nat.pow_le_pow_right (by norm_num) hw7
  have hnw' : n < 2 ^ E.w := by omega
  set M := mxL aN t n with hM
  have hMw : M < 2 ^ E.w := mxL_lt htw haw n le_rfl
  set τ3 := τ2.set dpG 0 with hτ3
  have d3 : den E (.asg dpG (.k 0)) τ2 = (.ok τ3, 2) := by simp [den, sf, ev, hτ3]
  have t2000 : τ3.reg 2000 = n := by rw [hτ3]; simp only [St.set_reg]; rw [if_neg (by norm_num), j4 _ (by norm_num) (by norm_num), hn]
  have tM : τ3.reg dpM = M := by rw [hτ3]; simp only [St.set_reg]; rw [if_neg (by norm_num), rM]
  set e := (12 * n + 24) / 25 - 1 with he
  have hev : ev E τ3 (.bin .shr (.r dpM) eE) = M / 2 ^ e := by
    have k1 : (1 : ℕ) ≤ (12 * n + 24) / 25 := by omega
    have k2 : (12 * n + 24) / 25 < 2 ^ E.w := by omega
    simp only [eE, ev, tM, t2000, Nat.mod_eq_of_lt hMw, Nat.mod_eq_of_lt hnw', opv_shr,
      Nat.mod_eq_of_lt (show (12 : ℕ) < 2 ^ E.w by omega), Nat.mod_eq_of_lt (show (24 : ℕ) < 2 ^ E.w by omega),
      Nat.mod_eq_of_lt (show (25 : ℕ) < 2 ^ E.w by omega), Nat.mod_eq_of_lt (show (1 : ℕ) < 2 ^ E.w by omega),
      opv_mul (show 12 * n < 2 ^ E.w by omega), opv_add (show 12 * n + 24 < 2 ^ E.w by omega), opv_div,
      opv_sub k1 k2]
    rw [he]
  have hsf0 : sf E τ3 (.k 0) = true := rfl
  have hev0 : ev E τ3 (.k 0) = 0 := Nat.zero_mod _
  have hsf : sf E τ3 (.bin .shr (.r dpM) eE) = true := rfl
  have pK : 0 < M / 2 ^ e ↔ 2 ^ e ≤ M := Nat.div_pos_iff.trans (by simp)
  have hce : ecost (.bin .shr (.r dpM) eE) ≤ 160 := by
    have := cc_le 12; have := cc_le 24; have := cc_le 25
    simp only [eE, ecost_bin, ecost_r, ecost_k, cc_one]; omega
  obtain ⟨τ4, c4, d4, hc4, f4, k4⟩ : ∃ τ4 c4,
      den E (.ite (.k 0) (.bin .shr (.r dpM) eE) (.asg dpG (.k 1)) .skip) τ3 = (.ok τ4, c4) ∧ c4 ≤ 180 ∧
      τ4.reg dpG = (if 2 ^ e ≤ M then 1 else 0) ∧ (τ4 = τ3 ∨ τ4 = τ3.set dpG 1) := by
    by_cases hb : 2 ^ e ≤ M
    · refine ⟨τ3.set dpG 1, ecost (.k 0) + ecost (.bin .shr (.r dpM) eE) + 1 + (ecost (.k 1) + 1), ?_, ?_, ?_,
        Or.inr rfl⟩
      · simp only [den, hsf0, hsf, Bool.and_self, hev0, hev, pK.mpr hb, if_true]
        simp [sf, ev, Nat.mod_eq_of_lt (show (1 : ℕ) < 2 ^ E.w by omega)]
      · simp only [ecost_k, cc_zero, cc_one]; omega
      · rw [if_pos hb]; simp
    · refine ⟨τ3, ecost (.k 0) + ecost (.bin .shr (.r dpM) eE) + 2 + 0, ?_, ?_, ?_, Or.inl rfl⟩
      · simp only [den, hsf0, hsf, Bool.and_self, hev0, hev,
          show ¬ (0 < M / 2 ^ e) from fun h => hb (pK.mp h), if_false, if_true]
      · simp only [ecost_k, cc_zero]; omega
      · rw [if_neg hb]; simp [hτ3]
  refine ⟨τ4, c2 + (2 + c4), ?_, by omega, f4, ?_, ?_, ?_⟩
  · rw [dpBig, den_seq_ok d2, dpT2, den_seq_ok d3, d4]
  · rcases k4 with h | h <;> rw [h] <;> simp [hτ3, j2]
  · rcases k4 with h | h <;> rw [h] <;> simp [hτ3, j3]
  · intro y h1 h2 h3
    rcases k4 with h | h <;> rw [h] <;> simp [hτ3, h3, j4 y h1 h2]

/-- **The split on the machine.** -/
theorem dp_split (hT : TLay E) (hA : 2300 ≤ E.A) (hS : bB ≤ E.S) (m : St) (n t : ℕ) (aN : ℕ → ℕ)
    (m0 : m.reg 0 = 0) (m1 : m.reg 1 = 1) (hn : m.reg 2000 = n) (ht : m.reg 2005 = t)
    (ha : ∀ j < n, m.arr 2200 j = aN j) (hw7 : 7 ≤ E.w) (hnw : 12 * n + 24 < 2 ^ E.w) (hnw0 : n < E.w)
    (hn1 : 1 ≤ n) (hAn : E.A * n ≤ 2 ^ (E.w - 1)) (htw : t < 2 ^ E.w) (haw : ∀ j < n, aN j < 2 ^ E.w)
    (s1 s2 : Stmt) (v1 v2 : Bool) (C1 C2 : ℕ)
    (hs1 : 2 ^ ((12 * n + 24) / 25 - 1) ≤ mxL aN t n → ∀ m' : St, m'.reg 0 = 0 → m'.reg 1 = 1 →
      m'.reg 2000 = n → m'.reg 2005 = t → (∀ j < n, m'.arr 2200 j = aN j) → m'.pos = m.pos → Hl E s1 m' v1 C1)
    (hs2 : ¬ 2 ^ ((12 * n + 24) / 25 - 1) ≤ mxL aN t n → ∀ m' : St, m'.reg 0 = 0 → m'.reg 1 = 1 →
      m'.reg 2000 = n → m'.reg 2005 = t → (∀ j < n, m'.arr 2200 j = aN j) → m'.pos = m.pos → Hl E s2 m' v2 C2) :
    Hl E (dpSplit s1 s2) m (if 2 ^ ((12 * n + 24) / 25 - 1) ≤ mxL aN t n then v1 else v2)
      (14 * n + 200 + (C1 + C2 + 2)) := by
  obtain ⟨τ, c, d, hc, hF, harr, hpos, hreg⟩ := dp_big_den m n t aN hn ht ha hw7 hnw hnw0 hn1 hAn htw haw
  have hw : WFc E dpBig := wfcB_ok hA hS _ dpBig_wfB
  obtain ⟨m', hok, hag⟩ := den_Ok hT hw m0 m1 d
  have R : ∀ y, y < 3000 → m'.reg y = τ.reg y := fun y hy => hag.2.2 y (by unfold isT tB; omega)
  have r0 : m'.reg 0 = 0 := by rw [R _ (by norm_num), hreg _ (by norm_num) (by norm_num) (by norm_num), m0]
  have r1 : m'.reg 1 = 1 := by rw [R _ (by norm_num), hreg _ (by norm_num) (by norm_num) (by norm_num), m1]
  have rn : m'.reg 2000 = n := by rw [R _ (by norm_num), hreg _ (by norm_num) (by norm_num) (by norm_num), hn]
  have rt : m'.reg 2005 = t := by rw [R _ (by norm_num), hreg _ (by norm_num) (by norm_num) (by norm_num), ht]
  have ra : ∀ j < n, m'.arr 2200 j = aN j := fun j hj => by rw [hag.1, harr]; exact ha j hj
  have rp : m'.pos = m.pos := by rw [hag.2.1, hpos]
  have rG : m'.reg dpG = τ.reg dpG := R _ (by norm_num)
  by_cases hb : 2 ^ ((12 * n + 24) / 25 - 1) ≤ mxL aN t n
  · rw [if_pos hb] at hF ⊢
    exact Hl.mono (Hl.seq_ok (hok.mono hc) (Hl.iteT (by rw [r0, rG, hF]; norm_num)
      (hs1 hb m' r0 r1 rn rt ra rp))) (by omega)
  · rw [if_neg hb] at hF ⊢
    exact Hl.mono (Hl.seq_ok (hok.mono hc) (Hl.iteF (by rw [r0, rG, hF]; norm_num)
      (hs2 hb m' r0 r1 rn rt ra rp))) (by omega)

end

end SS.Fast.Impl.HL

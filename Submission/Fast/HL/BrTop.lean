import Submission.Fast.Impl.BrRun
import Submission.Fast.Impl.BrCor
import Submission.Fast.HL.BrIn

/-!
# The bridge: prologue, input, then any statement

`brProg aIn s := brPro ++ compile (.seq (comp (brInC aIn brS)) s) brPL`.
`br_main`: if `s` halts with `v` within `C` from every machine state that agrees with `BrPost` (the input read into
array `aIn` and register `2005`, `n` in `2000`), then `run (brProg aIn s) x ρ T = some v` for `T ≥ brT n + C`.
`br_main_correct`: with `v = (runP p ρ 0).1` and error at most `1/3`, `Correct (brProg aIn s) x`.
-/

open BigOSpeedrun.SubsetSum

namespace SS.Fast.Impl.HL

open SS.Fast.Impl

/-- The whole program. -/
def brProg (aIn : ℕ) (s : Stmt) : List Instr := brPro ++ compile (.seq (comp (brInC aIn brS)) s) brPL

/-- Steps before `s` starts. -/
def brT (n : ℕ) : ℕ := brPL + (cc brS + 23 * n + 30)

theorem br_foldl_max : ∀ (l : List ℕ) (t : ℕ), t ≤ l.foldl max t ∧ ∀ y ∈ l, y ≤ l.foldl max t
  | [], t => ⟨le_rfl, fun _ h => absurd h (List.not_mem_nil)⟩
  | a :: l, t => by
    obtain ⟨h1, h2⟩ := br_foldl_max l (max t a)
    refine ⟨le_trans (le_max_left _ _) h1, fun y hy => ?_⟩
    rcases List.mem_cons.mp hy with rfl | hy
    · exact le_trans (le_max_right _ _) h1
    · exact h2 y hy

theorem br_val_lt {n : ℕ} (x : Instance n) (v : ℕ) (hv : v ≤ x.maxValue) : v < 2 ^ wordLength n x.bits := by
  have h1 : x.maxValue < 2 ^ x.bits := Nat.lt_log2_self
  have h2 : 2 ^ x.bits ≤ 2 ^ wordLength n x.bits := Nat.pow_le_pow_right (by norm_num) (by unfold wordLength; omega)
  omega

theorem br_in_a {n : ℕ} (x : Instance n) (k : ℕ) (hk : k < n) :
    (loadWords (wordLength n x.bits) x.input (k + 1)).toNat = x.a ⟨k, hk⟩ := by
  have hle : x.a ⟨k, hk⟩ ≤ x.maxValue :=
    (br_foldl_max _ _).2 _ (List.mem_ofFn.mpr ⟨⟨k, hk⟩, rfl⟩)
  have e : x.input.getD (k + 1) 0 = x.a ⟨k, hk⟩ := by
    simp only [Instance.input, List.getD_eq_getElem?_getD, List.getElem?_cons_succ]
    rw [List.getElem?_append_left (by simp; exact hk)]; simp [hk]
  simp only [loadWords, BitVec.toNat_ofNat, e]
  exact Nat.mod_eq_of_lt (br_val_lt x _ hle)

theorem br_in_t {n : ℕ} (x : Instance n) :
    (loadWords (wordLength n x.bits) x.input (n + 1)).toNat = x.t := by
  have hle : x.t ≤ x.maxValue := (br_foldl_max _ _).1
  have e : x.input.getD (n + 1) 0 = x.t := by
    simp only [Instance.input, List.getD_eq_getElem?_getD, List.getElem?_cons_succ]
    rw [List.getElem?_append_right (by simp)]; simp
  simp only [loadWords, BitVec.toNat_ofNat, e]
  exact Nat.mod_eq_of_lt (br_val_lt x _ hle)

/-- The initial memory. -/
abbrev brMi {n : ℕ} (x : Instance n) : ℕ → BitVec (wordLength n x.bits) := loadWords _ x.input

/-- What holds once the input is read. -/
structure BrPost {n : ℕ} (x : Instance n) (aIn : ℕ) (σ0 τ : St) : Prop where
  pos : τ.pos = 0
  arr : ∀ k (hk : k < n), τ.arr aIn k = x.a ⟨k, hk⟩
  t : τ.reg 2005 = x.t
  reg : ∀ y, y ≠ 2004 → y ≠ 2005 → y ≠ 2006 → τ.reg y = σ0.reg y
  oth : ∀ b, b ≠ aIn → τ.arr b = σ0.arr b

section
variable {n : ℕ} (x : Instance n) (hn : 2 ≤ n) (ρ : ℕ → BitVec (wordLength n x.bits))
include hn

/-- The input routine from the state the prologue leaves. -/
theorem br_input (aIn : ℕ) (haIn : aIn < brA) :
    ∃ τ c, den (brE (wordLength n x.bits) (brMi x) ρ) (brInC aIn brS) (brσ (brMi x)) = (.ok τ, c) ∧
      c ≤ cc brS + 23 * n + 30 ∧ BrPost x aIn (brσ (brMi x)) τ := by
  have h := br_sz x hn
  have o := br_out h
  have hbig := h.big; have hBg := h.Bge; have hn1 := h.n1
  have hDS : brS ≤ brD := by rw [brS_eq, brD_eq]; omega
  have hD2 : 2 ≤ brD := by rw [brD_eq]; omega
  have hnB : n + 1 < n * brD := by have := Nat.mul_le_mul_left n hD2; omega
  have hnA : brA * (n + 1) ≤ 2 ^ (wordLength n x.bits - 1) := by
    have : brA * (n + 1) ≤ n * brD := by rw [brA_eq, brD_eq]; norm_num; nlinarith
    omega
  have hH : BrInH (brE (wordLength n x.bits) (brMi x) ρ) aIn brS n (n * brD) :=
    ⟨h.w1, haIn, le_rfl, by omega, hnB, by show n * brD + brS < 2 ^ (wordLength n x.bits - 1); omega, hnA⟩
  obtain ⟨τ, c, e, hc, hpos, ha, ht, hr, hb⟩ := brInC_den hH (brσ (brMi x)) o.rn o.rb
  -- where the input cells are
  have hro : ∀ j, 1 ≤ j → j ≤ n + 1 →
      (brE (wordLength n x.bits) (brMi x) ρ).ro (brAd (n * brD) brS j) = (brMi x j).toNat := by
    intro j hj1 hj2
    show (brMf (brMi x) (brAd (n * brD) brS j)).toNat = _
    unfold brAd; split_ifs with hj
    · rw [o.sv j hj1 hj]
    · rw [o.hi j (by omega) (Or.inl (by omega))]
  refine ⟨τ, c, e, hc, ⟨hpos, fun k hk => ?_, ?_, hr, hb⟩⟩
  · rw [ha k hk, hro (k + 1) (by omega) (by omega), br_in_a x k hk]
  · rw [ht, hro (n + 1) (by omega) le_rfl, br_in_t x]
    exact Nat.mod_eq_of_lt (br_val_lt x _ (br_foldl_max _ _).1)

/-- **The bridge.** -/
theorem br_main (aIn : ℕ) (haIn : aIn < brA) (s : Stmt) (hwf : WF (brE (wordLength n x.bits) (brMi x) ρ) s)
    (v : Bool) (C : ℕ)
    (hs : ∀ τ m, BrPost x aIn (brσ (brMi x)) τ → Agree m τ →
      m.reg 0 = 0 → m.reg 1 = 1 → Hl (brE (wordLength n x.bits) (brMi x) ρ) s m v C) :
    ∀ T, brT n + C ≤ T → run (brProg aIn s) x ρ T = some v := by
  have h := br_sz x hn
  obtain ⟨τ, c, e, hc, hp⟩ := br_input x hn ρ aIn haIn
  have hw : WFc (brE (wordLength n x.bits) (brMi x) ρ) (brInC aIn brS) := brInC_wf aIn brS haIn
    (by show 2100 ≤ brS; rw [brS_eq]; omega)
  obtain ⟨m, hok, hag⟩ := den_Ok br_tlay hw (br_reg0 h) (br_reg1 h) e
  have hr01 := den_r01 (E := brE (wordLength n x.bits) (brMi x) ρ) (brInC aIn brS) hw (σ' := τ) (by rw [e])
    (br_reg0 h) (br_reg1 h)
  have m0 : m.reg 0 = 0 := by rw [hag.2.2 0 (by unfold isT tB; omega)]; exact hr01.1
  have m1 : m.reg 1 = 1 := by rw [hag.2.2 1 (by unfold isT tB; omega)]; exact hr01.2
  have hl := Hl.seq_ok hok (hs τ m hp hag m0 m1)
  intro T hT
  exact br_exec_Hl h (.seq (comp (brInC aIn brS)) s) ⟨comp_wf br_tlay _ hw, hwf⟩ hl T
    (by unfold brT at hT; omega)

end

open Classical in
/-- **Correct from the bridge**: if `s` computes `(runP p ρ 0).1` for every tape and `p` errs with probability at
most `1/3`, the program is correct on `x`. -/
theorem br_main_correct {n : ℕ} (x : Instance n) (hn : 2 ≤ n) (aIn : ℕ) (haIn : aIn < brA) (s : Stmt)
    (p : SS.Prob.Prog (BitVec (wordLength n x.bits)) Bool) (C : ℕ)
    (hwf : ∀ ρ, WF (brE (wordLength n x.bits) (brMi x) ρ) s)
    (hs : ∀ ρ τ m, BrPost x aIn (brσ (brMi x)) τ → Agree m τ →
      m.reg 0 = 0 → m.reg 1 = 1 → Hl (brE (wordLength n x.bits) (brMi x) ρ) s m (SS.Prob.Prog.runP p ρ 0).1 C)
    (herr : SS.Prob.Prog.E p (fun v => if (v = true ↔ x.yes) then 0 else 1) ≤ 1 / 3) :
    Correct (brProg aIn s) x := br_correct (brProg aIn s) x p (brT n + C)
    (fun ρ => br_main x hn ρ aIn haIn s (hwf ρ) _ C (hs ρ) _ le_rfl) herr

end SS.Fast.Impl.HL

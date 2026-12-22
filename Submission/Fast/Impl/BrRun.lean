import Submission.Fast.Impl.BrPro
import Submission.Fast.HL.Core

/-!
# Prologue + compiled program

`brE w mi ρ` is the environment the prologue sets up from the initial memory `mi` and the tape `ρ`; `brσ mi` the
state it leaves. `br_rep`: the memory after the prologue holds `brσ mi`. `br_exec`: if `s` halts with `v` from
`brσ mi`, then `brPro ++ compile s brPL` gives `v` from `pc = 0` with fuel `brPL + c`.
-/

open BigOSpeedrun.SubsetSum

namespace SS.Fast.Impl

/-- The environment the prologue sets up. -/
def brE (w : ℕ) (mi ρ : ℕ → BitVec w) : Env where
  w := w
  A := brA
  S := brS
  ro := fun x => (brMf mi x).toNat
  ρ := fun r => (ρ r).toNat

/-- The state the prologue leaves. -/
def brσ {w : ℕ} (mi : ℕ → BitVec w) : St where
  reg := fun x => (brMf mi x).toNat
  arr := fun a i => (brMf mi (2 ^ (w - 1) + brA * i + a)).toNat
  pos := 0

section
variable {w : ℕ} {mi ρ : ℕ → BitVec w} {n : ℕ}

theorem br_lay (h : BrSz mi n) : Lay (brE w mi ρ) where
  w1 := h.w1
  SA := by show bB + brA ≤ brS; rw [brS_eq, brA_eq, bB_eq]
  Sw := by show brS ≤ 2 ^ (w - 1); have := h.big; omega
  A0 := by show 0 < brA; rw [brA_eq]; omega

theorem br_tlay : HL.TLay (brE w mi ρ) where
  lo := by unfold HL.tB; omega
  hi := by show HL.tB + HL.nT ≤ brS; unfold HL.tB HL.nT; rw [brS_eq]; omega

theorem br_rep (h : BrSz mi n) : Rep (brE w mi ρ) (brσ mi) (brMf mi) := by
  have o := br_out h
  refine ⟨⟨?_, ?_, ?_, ?_⟩, fun x _ _ => rfl, fun a _ i _ => rfl, fun x _ _ => rfl⟩
  · show (brMf mi 0).toNat = 0; rw [o.z]; simp
  · show (brMf mi 1).toNat = 1; rw [o.o]; exact br_one w h.w1
  · exact o.a3
  · intro a ha; exact o.base a ha

theorem br_reg0 (h : BrSz mi n) : (brσ mi).reg 0 = 0 := by
  show (brMf mi 0).toNat = 0; rw [(br_out h).z]; simp
theorem br_reg1 (h : BrSz mi n) : (brσ mi).reg 1 = 1 := by
  show (brMf mi 1).toNat = 1; rw [(br_out h).o]; exact br_one w h.w1

theorem br_contains_self (P : List Instr) : Contains P 0 P := fun k hk => by
  rw [Nat.zero_add]; simp [hk]

/-- Prologue then `s`: a halting run of `s` from `brσ mi` is a halting run of the machine from `pc = 0`. -/
theorem br_exec (h : BrSz mi n) (s : Stmt) (hwf : WF (brE w mi ρ) s) {v : Bool} {c : ℕ}
    (hbs : BS (brE w mi ρ) s (brσ mi) (.halt v) c) :
    ∀ T, brPL + c ≤ T → exec (brPro ++ compile s brPL) ρ T 0 0 mi = some v := by
  intro T hT
  set P := brPro ++ compile s brPL
  have hc : Contains P 0 P := br_contains_self P
  have hr := br_pro_reach (ρ := ρ) P hc.append_left 0 mi
  have hcs : Contains P brPL (compile s brPL) := by
    have := hc.append_right; rw [Nat.zero_add] at this; exact this
  have hsim := compile_ok (brE w mi ρ) (br_lay h) P ρ (fun _ => rfl) hbs hwf brPL (brMf mi) hcs (br_rep h)
  have := hsim.2 v rfl (T - brPL) (by omega)
  have e := ex_reach hr (T - brPL)
  rw [show brPL + (T - brPL) = T by omega] at e
  show ex P ρ T ⟨0, 0, mi⟩ = some v
  rw [e]; exact this

/-- The same with a cost bound. -/
theorem br_exec_Hl (h : BrSz mi n) (s : Stmt) (hwf : WF (brE w mi ρ) s) {v : Bool} {C : ℕ}
    (hl : Hl (brE w mi ρ) s (brσ mi) v C) :
    ∀ T, brPL + C ≤ T → exec (brPro ++ compile s brPL) ρ T 0 0 mi = some v := by
  obtain ⟨c, hc, hbs⟩ := hl
  intro T hT; exact br_exec h s hwf hbs T (by omega)

/-- The same for a high-level command, from its denotation. -/
theorem br_exec_den (h : BrSz mi n) (s : HL.Cm) (hwf : HL.WFc (brE w mi ρ) s) {v : Bool} {C : ℕ}
    (hd : HL.den (brE w mi ρ) s (brσ mi) = (.halt v, C)) :
    ∀ T, brPL + C ≤ T → exec (brPro ++ compile (HL.comp s) brPL) ρ T 0 0 mi = some v :=
  br_exec_Hl h _ (HL.comp_wf br_tlay s hwf)
    (HL.den_Hl br_tlay hwf (br_reg0 h) (br_reg1 h) hd)

end

/-! ## The size conditions hold for `n ≥ 2` -/

theorem br_w_ge {n : ℕ} (x : Instance n) (hn : 2 ≤ n) : 4 * n + 11 ≤ wordLength n x.bits - 1 := by
  have h7 : 7 ≤ Nat.log2 ((n + 2) ^ 4 - 1) := by
    have h4 : 256 ≤ (n + 2) ^ 4 := by
      calc 256 = 4 ^ 4 := by norm_num
        _ ≤ (n + 2) ^ 4 := Nat.pow_le_pow_left (by omega) 4
    rw [Nat.le_log2 (by omega)]; omega
  have hb : 1 ≤ x.bits := by unfold Instance.bits; omega
  unfold wordLength; omega

theorem br_sz {n : ℕ} (x : Instance n) (hn : 2 ≤ n) :
    BrSz (loadWords (wordLength n x.bits) x.input) n := by
  have hw := br_w_ge x hn
  generalize hK : wordLength n x.bits = w at *
  have hpow : 2 ^ (4 * n + 11) ≤ 2 ^ (w - 1) := Nat.pow_le_pow_right (by norm_num) hw
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  have h16 : m < 16 ^ m := Nat.lt_pow_self (by norm_num)
  have e : 2 ^ (4 * (m + 2) + 11) = 2 ^ 19 * 16 ^ m := by
    rw [show 4 * (m + 2) + 11 = 19 + 4 * m by ring, pow_add, pow_mul]; norm_num
  have hbig : (m + 2) * brD + brS < 2 ^ (w - 1) := by
    rw [brD_eq, brS_eq]
    have : (m + 2) * 2 ^ 17 + 102300 < 2 ^ 19 * 16 ^ m := by
      have : (m + 1 : ℕ) ≤ 16 ^ m := h16
      nlinarith
    omega
  have hnw : m + 2 < 2 ^ w := by
    have : m + 2 < 2 ^ (m + 2) := Nat.lt_two_pow_self
    have : 2 ^ (m + 2) ≤ 2 ^ w := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  refine ⟨by omega, by omega, ?_, hbig⟩
  simp only [loadWords, Instance.input, List.getD_cons_zero, BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt hnw

end SS.Fast.Impl

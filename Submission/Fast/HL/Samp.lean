import Submission.Fast.HL.Core
import Submission.Fast.Impl.Tape
import Submission.Fast.Checksum.Samplers

/-!
# The capped uniform sampler in the higher-level language

`unifC`: up to `K` tries (`sK`), each reading a word, keeping its residue mod `2^L` (`sP`), accepting it if below
`m` (`sM`). `unifC_den`: it ends with `sF = 1` and `sV = v` when `unifCapped m L K` gives `some v`, and `sF = 0`
when it gives `none`, at the tape position `runP` gives.
-/

namespace SS.Fast.Impl.HL

open SS.Prob SS.Prob.Prog

scoped notation "sF" => (400 : ℕ)
scoped notation "sI" => (401 : ℕ)
scoped notation "sX" => (402 : ℕ)
scoped notation "sV" => (403 : ℕ)
scoped notation "sM" => (404 : ℕ)
scoped notation "sP" => (405 : ℕ)
scoped notation "sK" => (406 : ℕ)

def unifB : Cm :=
  .ite (.r sF) (.k 1)
    (.seq (.rnd sX) (.seq (.asg sX (.bin .rem (.r sX) (.r sP)))
      (.ite (.r sX) (.r sM) (.seq (.asg sV (.r sX)) (.asg sF (.k 1))) .skip)))
    .skip

def unifC : Cm := .seq (.asg sF (.k 0)) (.rep sI sK unifB)

section
variable (E : Env) (ρw : ℕ → BitVec E.w) (hρ : ∀ r, (ρw r).toNat = E.ρ r)

theorem runP_unifCapped (m L K : ℕ) (p : ℕ) :
    runP (unifCapped (w := E.w) m L (K + 1)) ρw p =
      if (ρw p).toNat % 2 ^ L < m then (some ((ρw p).toNat % 2 ^ L), p + 1)
      else runP (unifCapped (w := E.w) m L K) ρw (p + 1) := by
  simp only [unifCapped, lowBits, word, bind_draw, bind_ret, runP_draw]
  split_ifs <;> rfl


theorem unifB_done (τ : St) (hF : τ.reg sF = 1) (hw : 1 ≤ E.w) :
    ∃ c, den E unifB τ = (.ok τ, c) ∧ c ≤ 10 := by
  have h1 : 1 % 2 ^ E.w = 1 := Nat.mod_eq_of_lt (Nat.one_lt_two_pow (by omega))
  refine ⟨6, ?_, by norm_num⟩
  simp [unifB, den, ev, sf, hF, h1]


theorem unifB_try (τ : St) (L : ℕ) (hF : τ.reg sF = 0) (hP : τ.reg sP = 2 ^ L) (hL : L < E.w)
    (hM : τ.reg sM < 2 ^ E.w) (hρw : E.ρ τ.pos < 2 ^ E.w) :
    ∃ τ' c, den E unifB τ = (.ok τ', c) ∧ c ≤ 20 ∧ τ'.pos = τ.pos + 1 ∧ τ'.reg sP = τ.reg sP ∧
      τ'.reg sM = τ.reg sM ∧
      (if E.ρ τ.pos % 2 ^ L < τ.reg sM then τ'.reg sF = 1 ∧ τ'.reg sV = E.ρ τ.pos % 2 ^ L
        else τ'.reg sF = 0) := by
  have hw : 1 ≤ E.w := by omega
  have h1 : 1 % 2 ^ E.w = 1 := Nat.mod_eq_of_lt (Nat.one_lt_two_pow (by omega))
  have hPw : 2 ^ L < 2 ^ E.w := Nat.pow_lt_pow_right (by norm_num) hL
  have hx : E.ρ τ.pos % 2 ^ L < 2 ^ E.w := lt_trans (Nat.mod_lt _ (by positivity)) hPw
  have hρ' : E.ρ τ.pos % 2 ^ E.w = E.ρ τ.pos := Nat.mod_eq_of_lt hρw
  have hP' : 2 ^ L % 2 ^ E.w = 2 ^ L := Nat.mod_eq_of_lt hPw
  have hx' : E.ρ τ.pos % 2 ^ L % 2 ^ E.w = E.ρ τ.pos % 2 ^ L := Nat.mod_eq_of_lt hx
  have hM' : τ.reg sM % 2 ^ E.w = τ.reg sM := Nat.mod_eq_of_lt hM
  have h0 : (0:ℕ) < 1 := by norm_num
  by_cases hlt : E.ρ τ.pos % 2 ^ L < τ.reg sM
  · refine ⟨(((τ.set sX (E.ρ τ.pos)).adv.set sX (E.ρ τ.pos % 2 ^ L)).set sV (E.ρ τ.pos % 2 ^ L)).set sF 1, 19,
      ?_, by norm_num, by simp, by simp, by simp, by simp [hlt]⟩
    simp [unifB, den, ev, sf, opv, hF, h1, hP, hρ', hP', hx', hM', hlt]
  · refine ⟨(τ.set sX (E.ρ τ.pos)).adv.set sX (E.ρ τ.pos % 2 ^ L), 14,
      ?_, by norm_num, by simp, by simp, by simp, by simp [hlt, hF]⟩
    simp [unifB, den, ev, sf, opv, hF, h1, hP, hρ', hP', hx', hM', hlt]

include hρ in
/-- The capped sampler as a whole: its result and tape position are those of `unifCapped`. -/
theorem unifC_den (σ : St) (m L K : ℕ) (hP : σ.reg sP = 2 ^ L) (hL : L < E.w) (hM : σ.reg sM = m)
    (hMw : m < 2 ^ E.w) (hK : σ.reg sK = K) (hKw : K < 2 ^ E.w) (hρw : ∀ p, E.ρ p < 2 ^ E.w) :
    ∃ τ c, den E unifC σ = (.ok τ, c) ∧ c ≤ K * 23 + 5 ∧
      τ.pos = (runP (unifCapped (w := E.w) m L K) ρw σ.pos).2 ∧
      τ.reg sF = (if (runP (unifCapped (w := E.w) m L K) ρw σ.pos).1.isSome then 1 else 0) ∧
      ∀ v, (runP (unifCapped (w := E.w) m L K) ρw σ.pos).1 = some v → τ.reg sV = v := by
  have hw : 1 ≤ E.w := by omega
  have h0 : (0 : ℕ) % 2 ^ E.w % 2 ^ E.w = 0 := by simp
  have ha : den E (.asg sF (.k 0)) σ = (.ok (σ.set sF 0), 2) := by simp [den, ev, sf]
  set uc := fun k => runP (unifCapped (w := E.w) m L k) ρw with huc
  let I : ℕ → St → Prop := fun k τ => τ.reg sP = 2 ^ L ∧ τ.reg sM = m ∧
    ((τ.reg sF = 0 ∧ uc K σ.pos = uc (K - k) τ.pos) ∨ (τ.reg sF = 1 ∧ uc K σ.pos = (some (τ.reg sV), τ.pos)))
  have hN : (σ.set sF 0).reg sK < 2 ^ E.w := by simp [hK, hKw]
  obtain ⟨τ, c', hr, hc, hI⟩ := rep_inv (s := unifB) (c := sI) (n := sK) hN 20 I
    (by refine ⟨by simp [hP], by simp [hM], Or.inl ⟨by simp, by simp⟩⟩)
    (by
      intro k hk τ ⟨hτP, hτM, hτ⟩
      simp only [St.set_reg, hK, show sK ≠ sF from by decide, if_false] at hk
      rcases hτ with ⟨hF, hu⟩ | ⟨hF, hu⟩
      · obtain ⟨τ', c1, hd, hc1, hpos, hP', hM', hres⟩ := unifB_try E (τ.set sI k) L (by simp [hF]) (by simp [hτP]) hL
          (by simp [hτM, hMw]) (hρw _)
        refine ⟨τ', c1, hd, hc1, by rw [hP']; simp [hτP], by rw [hM']; simp [hτM], ?_⟩
        simp only [St.set_reg, St.set_pos, show sM ≠ sI from by decide, if_false, hτM] at hres hpos
        have hKk : K - k = (K - (k + 1)) + 1 := by omega
        have hstep := runP_unifCapped E ρw m L (K - (k + 1)) τ.pos
        rw [← hKk, hρ] at hstep
        split_ifs at hres with hlt
        · right; refine ⟨hres.1, ?_⟩
          rw [hu, huc]; simp only; rw [hstep, if_pos hlt, hres.2, hpos]
        · left; refine ⟨hres, ?_⟩
          rw [hu, huc]; simp only; rw [hstep, if_neg hlt, hpos]
      · obtain ⟨c1, hd, hc1⟩ := unifB_done E (τ.set sI k) (by simp [hF]) hw
        refine ⟨τ.set sI k, c1, hd, by omega, by simp [hτP], by simp [hτM], Or.inr ⟨by simp [hF], ?_⟩⟩
        simp [hu])
  refine ⟨τ.set sI ((σ.set sF 0).reg sK), 2 + c', ?_, ?_, ?_⟩
  · rw [unifC, den_seq_ok ha, hr]
  · have : (σ.set sF 0).reg sK = K := by simp [hK]
    rw [this] at hc; nlinarith
  · obtain ⟨_, _, hτ⟩ := hI
    simp only [St.set_reg, hK, show sK ≠ sF from by decide, if_false, Nat.sub_self] at hτ
    rcases hτ with ⟨hF, hu⟩ | ⟨hF, hu⟩
    · have hu0 : uc 0 τ.pos = (none, τ.pos) := by simp [huc, unifCapped]
      rw [hu0] at hu
      simp only [huc] at hu
      rw [hu]; simp [hF]
    · simp only [huc] at hu
      rw [hu]; simp [hF]

end

end SS.Fast.Impl.HL

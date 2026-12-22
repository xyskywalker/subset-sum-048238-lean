import Submission.Fast.Impl.Logic
import Submission.Fast.Impl.Tape
import Submission.Fast.Prob.Unif

/-!
# The capped rejection sampler on the machine

`unifCode`: with `m`, `L`, `K` in registers `uM`, `uL`, `uK`, draw up to `K` words, keep the low `L` bits, stop at
the first value below `m`. It reads exactly the words `unifCapped m L K` reads and gives its result.
-/

open SS.Prob SS.Prob.Prog

namespace SS.Fast.Impl

def mov (i j : ℕ) : Stmt := .op .add i j 0
def clr (i : ℕ) : Stmt := .op .add i 0 0
def inc (i : ℕ) : Stmt := .op .add i i 1

scoped notation "uM" => (70 : ℕ)
scoped notation "uL" => (71 : ℕ)
scoped notation "uK" => (72 : ℕ)
scoped notation "uP" => (73 : ℕ)
scoped notation "uT" => (74 : ℕ)
scoped notation "uX" => (75 : ℕ)
scoped notation "uOK" => (76 : ℕ)
scoped notation "uV" => (77 : ℕ)

def unifBody : Stmt :=
  .seq (.rand uX) (.seq (.op .rem uX uX uP)
    (.ite uX uM (.seq (.op .add uOK 0 1) (.seq (mov uV uX) (mov uT uK))) (inc uT)))

def unifCode : Stmt :=
  .seq (.op .shl uP 1 uL) (.seq (clr uT) (.seq (clr uOK) (.loop uT uK unifBody)))

/-- An optional value in a flag register and a value register. -/
def OptOut (f v : ℕ) (o : Option ℕ) (σ : St) : Prop :=
  match o with
  | none => σ.reg f = 0
  | some x => σ.reg f = 1 ∧ σ.reg v = x

/-- Only the listed registers changed; arrays unchanged. -/
def Frame (R : List ℕ) (σ σ' : St) : Prop := σ'.arr = σ.arr ∧ ∀ x, x ∉ R → σ'.reg x = σ.reg x

theorem Frame.refl (R : List ℕ) (σ : St) : Frame R σ σ := ⟨rfl, fun _ _ => rfl⟩

theorem Frame.trans {R : List ℕ} {σ₁ σ₂ σ₃ : St} (h₁ : Frame R σ₁ σ₂) (h₂ : Frame R σ₂ σ₃) : Frame R σ₁ σ₃ :=
  ⟨h₂.1.trans h₁.1, fun x hx => (h₂.2 x hx).trans (h₁.2 x hx)⟩

theorem Frame.set {R : List ℕ} {σ : St} {i : ℕ} (hi : i ∈ R) (v : ℕ) : Frame R σ (σ.set i v) :=
  ⟨rfl, fun x hx => by simp only [St.set_reg]; rw [if_neg (fun h => hx (by rw [h]; exact hi))]⟩

section
variable (E : Env) (ρw : ℕ → BitVec E.w) (hρ : ∀ r, (ρw r).toNat = E.ρ r)

theorem runP_lowBits (L : ℕ) (r : ℕ) :
    runP (lowBits (w := E.w) L) ρw r = ((ρw r).toNat % 2 ^ L, r + 1) := rfl

theorem runP_unifCapped_succ (m L K r : ℕ) :
    runP (unifCapped (w := E.w) m L (K + 1)) ρw r =
      if (ρw r).toNat % 2 ^ L < m then (some ((ρw r).toNat % 2 ^ L), r + 1)
      else runP (unifCapped (w := E.w) m L K) ρw (r + 1) := by
  simp only [unifCapped, runP_bind, runP_lowBits]
  by_cases h : (ρw r).toNat % 2 ^ L < m <;> simp [h]

include hρ in
theorem unif_loop (m L K : ℕ) (hK : K < 2 ^ E.w) (hw : 1 < 2 ^ E.w) (hm : m < 2 ^ E.w) :
    ∀ (j : ℕ) (σ : St), σ.reg 0 = 0 → σ.reg 1 = 1 → σ.reg uP = 2 ^ L → σ.reg uM = m → σ.reg uK = K →
      σ.reg uOK = 0 → σ.reg uT + j = K →
      ∃ σ', Ok E (.loop uT uK unifBody) σ σ' (10 * j + 2) ∧
        σ'.pos = (runP (unifCapped (w := E.w) m L j) ρw σ.pos).2 ∧
        OptOut uOK uV (runP (unifCapped (w := E.w) m L j) ρw σ.pos).1 σ' ∧ Frame [uT, uX, uOK, uV] σ σ'
  | 0, σ, _, _, _, _, hK', hOK, hT =>
    ⟨σ, Ok.loop_exit (by rw [hK']; omega), by simp [unifCapped], by simpa [unifCapped, OptOut] using hOK,
      Frame.refl _ _⟩
  | j + 1, σ, h0, h1, hP, hM, hK', hOK, hT => by
    have hlt : σ.reg uT < σ.reg uK := by rw [hK']; omega
    have hrun := runP_unifCapped_succ E ρw m L j σ.pos
    rw [hρ] at hrun
    have hxL : E.ρ σ.pos % 2 ^ L < 2 ^ L := Nat.mod_lt _ (by positivity)
    by_cases hxm : E.ρ σ.pos % 2 ^ L < m
    · -- found: stop
      rw [if_pos hxm] at hrun
      have hc : ((σ.set uX (E.ρ σ.pos)).adv.set uX (opv E.w .rem ((σ.set uX (E.ρ σ.pos)).adv.reg uX)
          ((σ.set uX (E.ρ σ.pos)).adv.reg uP))).reg uX <
          ((σ.set uX (E.ρ σ.pos)).adv.set uX (opv E.w .rem ((σ.set uX (E.ρ σ.pos)).adv.reg uX)
          ((σ.set uX (E.ρ σ.pos)).adv.reg uP))).reg uM := by
        simp [hP, hM, opv_rem, hxm]
      have hB := Ok.seq (Ok.rand (E := E) uX σ) (Ok.seq (Ok.op .rem uX uX uP _)
        (Ok.iteT (t := inc uT) hc (Ok.seq (Ok.op .add uOK 0 1 _)
          (Ok.seq (Ok.op .add uV uX 0 _) (Ok.op .add uT uK 0 _)))))
      refine ⟨_, Ok.mono (Ok.loop_step hlt hB (Ok.loop_exit ?_)) (by omega), ?_, ?_, ?_⟩
      · simp [hK', h0, opv_add (show K + 0 < 2 ^ E.w by omega)]
      · rw [hrun]; simp
      · rw [hrun]
        simp [OptOut, h0, h1, hP, opv_rem, opv_add (show 0 + 1 < 2 ^ E.w by omega),
          opv_add (show E.ρ σ.pos % 2 ^ L + 0 < 2 ^ E.w by omega)]
      · refine ⟨rfl, fun x hx => ?_⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hx
        simp [St.set_reg, hx.1, hx.2.1, hx.2.2.1, hx.2.2.2]
    · -- not found: one more try
      rw [if_neg hxm] at hrun
      set σ3 := ((σ.set uX (E.ρ σ.pos)).adv.set uX (opv E.w .rem ((σ.set uX (E.ρ σ.pos)).adv.reg uX)
        ((σ.set uX (E.ρ σ.pos)).adv.reg uP))).set uT (opv E.w .add
          (((σ.set uX (E.ρ σ.pos)).adv.set uX (opv E.w .rem ((σ.set uX (E.ρ σ.pos)).adv.reg uX)
            ((σ.set uX (E.ρ σ.pos)).adv.reg uP))).reg uT)
          (((σ.set uX (E.ρ σ.pos)).adv.set uX (opv E.w .rem ((σ.set uX (E.ρ σ.pos)).adv.reg uX)
            ((σ.set uX (E.ρ σ.pos)).adv.reg uP))).reg 1)) with hσ3
      have hB : Ok E unifBody σ σ3 7 := by
        refine Ok.mono (Ok.seq (Ok.rand (E := E) uX σ) (Ok.seq (Ok.op .rem uX uX uP _)
          (Ok.iteF ?_ (Ok.op .add uT uT 1 _)))) (by norm_num)
        simp [hP, hM, opv_rem, hxm]
      have hT3 : σ3.reg uT = σ.reg uT + 1 := by
        simp [hσ3, h1]; exact Nat.mod_eq_of_lt (by omega)
      obtain ⟨σ', h', hp', ho', hf'⟩ := unif_loop m L K hK hw hm j σ3
        (by simp [hσ3, h0]) (by simp [hσ3, h1])
        (by simp [hσ3, hP]) (by simp [hσ3, hM]) (by simp [hσ3, hK'])
        (by simp [hσ3, hOK]) (by rw [hT3]; omega)
      have hpos : σ3.pos = σ.pos + 1 := by simp [hσ3]
      refine ⟨σ', Ok.mono (Ok.loop_step hlt hB h') (by omega), ?_, ?_, ?_⟩
      · rw [hrun, hp', hpos]
      · rw [hrun, ← hpos]; exact ho'
      · refine Frame.trans ⟨by simp [hσ3], fun x hx => ?_⟩ hf'
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hx
        simp [hσ3, St.set_reg, hx.1, hx.2.1]

include hρ in
/-- The sampler block: `unifCapped m L K`, cost `10 K + 5`. -/
theorem unif_code (m L K : ℕ) (hK : K < 2 ^ E.w) (hm : m < 2 ^ E.w) (hL : 2 ^ L < 2 ^ E.w) (σ : St)
    (h0 : σ.reg 0 = 0) (h1 : σ.reg 1 = 1) (hM : σ.reg uM = m) (hL' : σ.reg uL = L) (hK' : σ.reg uK = K) :
    ∃ σ', Ok E unifCode σ σ' (10 * K + 5) ∧
      σ'.pos = (runP (unifCapped (w := E.w) m L K) ρw σ.pos).2 ∧
      OptOut uOK uV (runP (unifCapped (w := E.w) m L K) ρw σ.pos).1 σ' ∧
      Frame [uP, uT, uX, uOK, uV] σ σ' := by
  have hw : 1 < 2 ^ E.w := lt_of_le_of_lt (Nat.one_le_two_pow) hL
  set σ1 := σ.set uP (opv E.w .shl (σ.reg 1) (σ.reg uL)) with hσ1
  set σ2 := σ1.set uT (opv E.w .add (σ1.reg 0) (σ1.reg 0)) with hσ2
  set σ3 := σ2.set uOK (opv E.w .add (σ2.reg 0) (σ2.reg 0)) with hσ3
  have hP : σ3.reg uP = 2 ^ L := by
    simp [hσ3, hσ2, hσ1, h1, hL', opv_shl (show 1 * 2 ^ L < 2 ^ E.w by omega)]
  have hz : opv E.w .add 0 0 = 0 := opv_add (by omega)
  obtain ⟨σ', h', hp', ho', hf'⟩ := unif_loop E ρw hρ m L K hK hw hm K σ3
    (by simp [hσ3, hσ2, hσ1, h0]) (by simp [hσ3, hσ2, hσ1, h1]) hP
    (by simp [hσ3, hσ2, hσ1, hM]) (by simp [hσ3, hσ2, hσ1, hK'])
    (by simp [hσ3, hσ2, hσ1, h0, hz]) (by simp [hσ3, hσ2, hσ1, h0, hz])
  have hpos : σ3.pos = σ.pos := by simp [hσ3, hσ2, hσ1]
  refine ⟨σ', Ok.mono (Ok.seq (Ok.op .shl uP 1 uL σ) (Ok.seq (Ok.op .add uT 0 0 σ1)
    (Ok.seq (Ok.op .add uOK 0 0 σ2) h'))) (by omega), by rw [hp', hpos], by rw [← hpos]; exact ho', ?_⟩
  refine ⟨by rw [hf'.1]; simp [hσ3, hσ2, hσ1], fun x hx => ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hx
  rw [hf'.2 x (by simp [hx.2.1, hx.2.2.1, hx.2.2.2.1, hx.2.2.2.2])]
  simp [hσ3, hσ2, hσ1, St.set_reg, hx.1, hx.2.1, hx.2.2.2.1]
end

end SS.Fast.Impl

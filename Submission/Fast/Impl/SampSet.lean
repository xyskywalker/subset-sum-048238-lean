import Submission.Fast.Impl.Prime

/-!
# Rejection sampling from a set, on the machine

`setCode tst`: draw up to `K` words (count in `uK`), keep the low `L` bits (`2^L` set up from `uL`), run the
membership test `tst` (which leaves `[A x]` in `uA`), stop at the first member. Reads exactly the words
`unifSet A L K` reads, with its result in `uOK`/`uV`.
-/

open SS.Prob SS.Prob.Prog

namespace SS.Fast.Impl

def setBody (tst : Stmt) : Stmt :=
  .seq (.rand uX) (.seq (.op .rem uX uX uP)
    (.seq tst (.ite 0 uA (.seq (.op .add uOK 0 1) (.seq (mov uV uX) (mov uT uK))) (inc uT))))

def setCode (tst : Stmt) : Stmt :=
  .seq (.op .shl uP 1 uL) (.seq (clr uT) (.seq (clr uOK) (.loop uT uK (setBody tst))))

/-- A membership test: from any state meeting `Pre`, it sets `uA` to `[A (reg uX)]`, changes only `R`, no draws. -/
def TestOK (E : Env) (tst : Stmt) (A : ℕ → Bool) (C : ℕ) (Pre : St → Prop) (R : List ℕ) : Prop :=
  ∀ σ, Pre σ → σ.reg 0 = 0 → σ.reg 1 = 1 →
    ∃ σ', Ok E tst σ σ' C ∧ σ'.pos = σ.pos ∧ σ'.reg uA = (if A (σ.reg uX) then 1 else 0) ∧ Frame R σ σ'

/-- `R` avoids the sampler's own registers. -/
def Avoid (R : List ℕ) : Prop := ∀ x ∈ R, x ≠ 0 ∧ x ≠ 1 ∧ x ≠ uL ∧ x ≠ uP ∧ x ≠ uK ∧ x ≠ uT ∧ x ≠ uX ∧ x ≠ uOK ∧ x ≠ uV

theorem Frame.mono {R R' : List ℕ} {σ σ' : St} (h : Frame R σ σ') (hR : ∀ x ∈ R, x ∈ R') : Frame R' σ σ' :=
  ⟨h.1, fun x hx => h.2 x (fun h' => hx (hR x h'))⟩

section
variable (E : Env) (ρw : ℕ → BitVec E.w) (hρ : ∀ r, (ρw r).toNat = E.ρ r)

theorem runP_unifSet_succ (A : ℕ → Bool) (L K r : ℕ) :
    runP (unifSet (w := E.w) A L (K + 1)) ρw r =
      if A ((ρw r).toNat % 2 ^ L) then (some ((ρw r).toNat % 2 ^ L), r + 1)
      else runP (unifSet (w := E.w) A L K) ρw (r + 1) := by
  simp only [unifSet, runP_bind, runP_lowBits]
  by_cases h : A ((ρw r).toNat % 2 ^ L) <;> simp [h]

include hρ in
theorem set_loop (tst : Stmt) (A : ℕ → Bool) (C : ℕ) (Pre : St → Prop) (R : List ℕ) (hR : Avoid R)
    (hT : TestOK E tst A C Pre R) (hPre : ∀ σ σ', Frame (uT :: uX :: uOK :: uV :: R) σ σ' → Pre σ → Pre σ')
    (L K : ℕ) (hK : K < 2 ^ E.w) (hw : 1 < 2 ^ E.w) (hL : 2 ^ L < 2 ^ E.w) :
    ∀ (j : ℕ) (σ : St), Pre σ → σ.reg 0 = 0 → σ.reg 1 = 1 → σ.reg uP = 2 ^ L → σ.reg uK = K →
      σ.reg uOK = 0 → σ.reg uT + j = K →
      ∃ σ', Ok E (.loop uT uK (setBody tst)) σ σ' ((C + 9) * j + 2) ∧
        σ'.pos = (runP (unifSet (w := E.w) A L j) ρw σ.pos).2 ∧
        OptOut uOK uV (runP (unifSet (w := E.w) A L j) ρw σ.pos).1 σ' ∧
        Frame (uT :: uX :: uOK :: uV :: R) σ σ'
  | 0, σ, _, _, _, _, hK', hOK, hT' =>
    ⟨σ, Ok.loop_exit (by rw [hK']; omega), by simp [unifSet], by simpa [unifSet, OptOut] using hOK,
      Frame.refl _ _⟩
  | j + 1, σ, hP0, h0, h1, hP, hK', hOK, hT' => by
    have hlt : σ.reg uT < σ.reg uK := by rw [hK']; omega
    have hrun := runP_unifSet_succ E ρw A L j σ.pos
    rw [hρ] at hrun
    set x := E.ρ σ.pos % 2 ^ L with hx
    have hxL : x < 2 ^ L := Nat.mod_lt _ (by positivity)
    set σ2 := (σ.set uX (E.ρ σ.pos)).adv.set uX x with hσ2
    have h2 : Ok E (.seq (.rand uX) (.op .rem uX uX uP)) σ σ2 2 :=
      Ok.seq (Ok.rand (E := E) uX σ) (Ok.op' E (by simp [hσ2, hx, hP, opv_rem]))
    have hF2 : Frame (uT :: uX :: uOK :: uV :: R) σ σ2 :=
      ⟨by simp [hσ2], fun y hy => by
        simp only [List.mem_cons, not_or] at hy; simp [hσ2, hy.2.1]⟩
    obtain ⟨σ3, ht, hp3, ha3, hf3⟩ := hT σ2 (hPre _ _ hF2 hP0) (by simp [hσ2, h0]) (by simp [hσ2, h1])
    have hσ3 : ∀ y, y ∉ R → σ3.reg y = σ2.reg y := hf3.2
    have r0 : σ3.reg 0 = 0 := by rw [hσ3 0 (fun h => (hR 0 h).1 rfl)]; simp [hσ2, h0]
    have r1 : σ3.reg 1 = 1 := by rw [hσ3 1 (fun h => (hR 1 h).2.1 rfl)]; simp [hσ2, h1]
    have rP : σ3.reg uP = 2 ^ L := by rw [hσ3 uP (fun h => (hR uP h).2.2.2.1 rfl)]; simp [hσ2, hP]
    have rK : σ3.reg uK = K := by rw [hσ3 uK (fun h => (hR uK h).2.2.2.2.1 rfl)]; simp [hσ2, hK']
    have rT : σ3.reg uT = σ.reg uT := by rw [hσ3 uT (fun h => (hR uT h).2.2.2.2.2.1 rfl)]; simp [hσ2]
    have rX : σ3.reg uX = x := by rw [hσ3 uX (fun h => (hR uX h).2.2.2.2.2.2.1 rfl)]; simp [hσ2]
    have rOK : σ3.reg uOK = 0 := by rw [hσ3 uOK (fun h => (hR uOK h).2.2.2.2.2.2.2.1 rfl)]; simp [hσ2, hOK]
    have hx2 : σ2.reg uX = x := by simp [hσ2]
    rw [hx2] at ha3
    have hp3' : σ3.pos = σ.pos + 1 := by rw [hp3]; simp [hσ2]
    have hF3 : Frame (uT :: uX :: uOK :: uV :: R) σ σ3 :=
      Frame.trans hF2 (Frame.mono hf3 (fun y hy => by simp [hy]))
    by_cases hA : A x = true
    · rw [if_pos hA] at hrun
      rw [if_pos hA] at ha3
      set σ4 := ((σ3.set uOK 1).set uV x).set uT K with hσ4
      have hB : Ok E (setBody tst) σ σ4 (C + 7) := by
        unfold setBody
        refine Ok.mono (Ok.seq (Ok.rand uX σ) (Ok.seq (Ok.op' E ?_) (Ok.seq ht (Ok.iteT ?_
          (Ok.seq (Ok.op' E rfl) (Ok.seq (Ok.op' E rfl) (Ok.op' E ?_))))))) (by omega)
        · simp [hσ2, hx, hP, opv_rem]
        · rw [ha3, r0]; omega
        · simp [hσ4, rK, rX, r0, r1, opv_add (show 0 + 1 < 2 ^ E.w by omega),
            opv_add (show x + 0 < 2 ^ E.w by omega), opv_add (show K + 0 < 2 ^ E.w by omega)]
      have hCj : C + 9 ≤ (C + 9) * (j + 1) := Nat.le_mul_of_pos_right _ (by omega)
      refine ⟨σ4, Ok.mono (Ok.loop_step hlt hB (Ok.loop_exit (by simp [hσ4, rK]))) (by omega),
        by rw [hrun]; simp [hσ4, hp3'], by rw [hrun]; simp [OptOut, hσ4], ?_⟩
      refine Frame.trans hF3 ⟨by simp [hσ4], fun y hy => ?_⟩
      simp only [List.mem_cons, not_or] at hy
      simp [hσ4, hy.1, hy.2.2.1, hy.2.2.2.1]
    · rw [if_neg hA] at hrun
      rw [if_neg hA] at ha3
      set σ4 := σ3.set uT (σ.reg uT + 1) with hσ4
      have hB : Ok E (setBody tst) σ σ4 (C + 5) := by
        unfold setBody
        refine Ok.mono (Ok.seq (Ok.rand uX σ) (Ok.seq (Ok.op' E ?_) (Ok.seq ht (Ok.iteF ?_
          (Ok.op' E ?_))))) (by omega)
        · simp [hσ2, hx, hP, opv_rem]
        · rw [ha3, r0]; omega
        · simp [hσ4, rT, r1, opv_add (show σ.reg uT + 1 < 2 ^ E.w by omega)]
      obtain ⟨σ', h', hp', ho', hf'⟩ := set_loop tst A C Pre R hR hT hPre L K hK hw hL j σ4
        (hPre _ _ (Frame.trans hF3 (Frame.set (by simp) _)) hP0)
        (by simp [hσ4, r0]) (by simp [hσ4, r1]) (by simp [hσ4, rP]) (by simp [hσ4, rK])
        (by simp [hσ4, rOK]) (by simp [hσ4]; omega)
      have hpos : σ4.pos = σ.pos + 1 := by simp [hσ4, hp3']
      refine ⟨σ', Ok.mono (Ok.loop_step hlt hB h') (by rw [Nat.mul_succ]; omega), ?_, ?_,
        Frame.trans (Frame.trans hF3 (Frame.set (by simp) _)) hf'⟩
      · rw [hrun, hp', hpos]
      · rw [hrun, ← hpos]; exact ho'

include hρ in
/-- The set sampler block: `unifSet A L K`, cost `(C + 9) K + 5`. -/
theorem set_code (tst : Stmt) (A : ℕ → Bool) (C : ℕ) (Pre : St → Prop) (R : List ℕ) (hR : Avoid R)
    (hT : TestOK E tst A C Pre R)
    (hPre : ∀ σ σ', Frame (uP :: uT :: uX :: uOK :: uV :: R) σ σ' → Pre σ → Pre σ')
    (L K : ℕ) (hK : K < 2 ^ E.w) (hL : 2 ^ L < 2 ^ E.w) (σ : St) (hP0 : Pre σ)
    (h0 : σ.reg 0 = 0) (h1 : σ.reg 1 = 1) (hL' : σ.reg uL = L) (hK' : σ.reg uK = K) :
    ∃ σ', Ok E (setCode tst) σ σ' ((C + 9) * K + 5) ∧
      σ'.pos = (runP (unifSet (w := E.w) A L K) ρw σ.pos).2 ∧
      OptOut uOK uV (runP (unifSet (w := E.w) A L K) ρw σ.pos).1 σ' ∧
      Frame (uP :: uT :: uX :: uOK :: uV :: R) σ σ' := by
  have hw : 1 < 2 ^ E.w := lt_of_le_of_lt Nat.one_le_two_pow hL
  have hz : opv E.w .add 0 0 = 0 := opv_add (by omega)
  set σ3 := ((σ.set uP (2 ^ L)).set uT 0).set uOK 0 with hσ3
  have hF : Frame (uP :: uT :: uX :: uOK :: uV :: R) σ σ3 :=
    ⟨by simp [hσ3], fun y hy => by simp only [List.mem_cons, not_or] at hy; simp [hσ3, hy.1, hy.2.1, hy.2.2.2.1]⟩
  obtain ⟨σ', h', hp', ho', hf'⟩ := set_loop E ρw hρ tst A C Pre R hR hT
    (fun a b hab => hPre a b (Frame.mono hab (fun y hy => by simp at hy ⊢; tauto))) L K hK hw hL K σ3
    (hPre _ _ hF hP0) (by simp [hσ3, h0]) (by simp [hσ3, h1]) (by simp [hσ3]) (by simp [hσ3, hK'])
    (by simp [hσ3]) (by simp [hσ3])
  have hpos : σ3.pos = σ.pos := by simp [hσ3]
  refine ⟨σ', Ok.mono (Ok.seq (Ok.op' E (σ' := σ.set uP (2 ^ L)) ?_) (Ok.seq (Ok.op' E (σ' := (σ.set uP (2 ^ L)).set uT 0) ?_)
    (Ok.seq (Ok.op' E (σ' := σ3) ?_) h'))) (by omega), by rw [hp', hpos], by rw [← hpos]; exact ho',
    Frame.trans hF (Frame.mono hf' (fun y hy => by simp at hy ⊢; tauto))⟩
  · simp [h1, hL', opv_shl (show 1 * 2 ^ L < 2 ^ E.w by omega)]
  · simp [h0, hz]
  · simp [hσ3, h0, hz]

end

/-! ### The prime window test and sampler -/

scoped notation "pB" => (85 : ℕ)
scoped notation "pW" => (86 : ℕ)

def primeTest : Stmt := .ite uX pW (.seq (.op .add pC pB uX) trialCode) (clr uA)

def primeCode : Stmt := .seq (setCode primeTest) (.op .add uV uV pB)

def PrimePre (L k : ℕ) (σ : St) : Prop := σ.reg pB = 2 ^ L + 1 ∧ σ.reg pW = 2 ^ (L + k) - 2 ^ L

def primeR : List ℕ := [pC, pD, pS, pR, pG, uA]

theorem avoid_primeR : Avoid primeR := by
  intro x hx; simp only [primeR, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with h | h | h | h | h | h <;> subst h <;> decide

section
variable (E : Env)

theorem primeTest_ok (L k : ℕ) (hw : 2 ^ (L + k + 2) < 2 ^ E.w) :
    TestOK E primeTest (Fast.primeAcc L k) (12 * Nat.sqrt (2 ^ (L + k)) + 20) (PrimePre L k) primeR := by
  intro σ hP h0 h1
  have hLk : 2 ^ L ≤ 2 ^ (L + k) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h4 : 4 * 2 ^ (L + k) = 2 ^ (L + k + 2) := by rw [pow_add]; ring
  by_cases hx : σ.reg uX < 2 ^ (L + k) - 2 ^ L
  · set c := 2 ^ L + 1 + σ.reg uX with hc
    have hcle : c ≤ 2 ^ (L + k) := by omega
    set σ1 := σ.set pC c with hσ1
    obtain ⟨σ', h', hp', ha', hf'⟩ := trial_code E c (by have := Nat.one_le_two_pow (n := L); omega) (by omega) σ1
      (by simp [hσ1, h0]) (by simp [hσ1, h1]) (by simp [hσ1])
    refine ⟨σ', Ok.mono (Ok.iteT (by rw [hP.2]; exact hx) (Ok.seq (Ok.op' E (σ' := σ1) ?_) h')) ?_, ?_, ?_, ?_⟩
    · simp [hσ1, hP.1, opv_add (show 2 ^ L + 1 + σ.reg uX < 2 ^ E.w by omega)]; rfl
    · have := Nat.sqrt_le_sqrt hcle; omega
    · rw [hp']; simp [hσ1]
    · rw [ha']; simp [Fast.primeAcc, hx, hc]
    · refine Frame.trans (Frame.set (by simp [primeR]) _) (Frame.mono hf' (fun y hy => by
        simp [primeR] at hy ⊢; tauto))
  · refine ⟨σ.set uA 0, Ok.mono (Ok.iteF (by rw [hP.2]; exact hx) (Ok.op' E ?_)) (by omega), by simp, ?_,
      Frame.set (by simp [primeR]) _⟩
    · simp [h0, opv_add (show 0 + 0 < 2 ^ E.w by omega)]
    · simp [Fast.primeAcc, hx]

variable (ρw : ℕ → BitVec E.w) (hρ : ∀ r, (ρw r).toNat = E.ρ r)

theorem unifSet_mem (A : ℕ → Bool) (L K r : ℕ) (x : ℕ)
    (h : (runP (unifSet (w := E.w) A L K) ρw r).1 = some x) : A x = true ∧ x < 2 ^ L := by
  induction K generalizing r with
  | zero => simp [unifSet] at h
  | succ K ih =>
    rw [runP_unifSet_succ] at h
    split_ifs at h with hA
    · simp at h; subst h; exact ⟨hA, Nat.mod_lt _ (by positivity)⟩
    · exact ih _ h

include hρ in
/-- The prime sampler block: `primeDraw L k K`. -/
theorem prime_code (L k K : ℕ) (hK : K < 2 ^ E.w) (hw : 2 ^ (L + k + 2) < 2 ^ E.w) (σ : St)
    (hP0 : PrimePre L k σ) (h0 : σ.reg 0 = 0) (h1 : σ.reg 1 = 1) (hL' : σ.reg uL = L + k) (hK' : σ.reg uK = K) :
    ∃ σ', Ok E primeCode σ σ' ((12 * Nat.sqrt (2 ^ (L + k)) + 29) * K + 6) ∧
      σ'.pos = (runP (Fast.primeDraw (w := E.w) L k K) ρw σ.pos).2 ∧
      OptOut uOK uV (runP (Fast.primeDraw (w := E.w) L k K) ρw σ.pos).1 σ' ∧
      Frame (uP :: uT :: uX :: uOK :: uV :: primeR) σ σ' := by
  have hLk : 2 ^ (L + k) < 2 ^ (L + k + 2) := Nat.pow_lt_pow_right (by norm_num) (by omega)
  have h4 : 2 ^ (L + k + 2) = 4 * 2 ^ (L + k) := by rw [pow_add]; ring
  obtain ⟨σ', h', hp', ho', hf'⟩ := set_code E ρw hρ primeTest (Fast.primeAcc L k) _ (PrimePre L k) primeR
    avoid_primeR (primeTest_ok E L k hw)
    (fun a b hab hp => ⟨by rw [hab.2 pB (by simp [primeR])]; exact hp.1,
      by rw [hab.2 pW (by simp [primeR])]; exact hp.2⟩) (L + k) K hK (by omega) σ hP0 h0 h1 hL' hK'
  have hB : σ'.reg pB = 2 ^ L + 1 := by rw [hf'.2 pB (by simp [primeR])]; exact hP0.1
  have hlo : 2 ^ L ≤ 2 ^ (L + k) := Nat.pow_le_pow_right (by norm_num) (by omega)
  refine ⟨σ'.set uV (opv E.w .add (σ'.reg uV) (σ'.reg pB)), Ok.mono (Ok.seq h' (Ok.op .add uV uV pB σ')) (le_of_eq (by ring)),
    by simp [hp', Fast.primeDraw, runP_bind], ?_, Frame.trans hf' (Frame.set (by simp) _)⟩
  simp only [Fast.primeDraw, runP_bind, runP_ret]
  revert ho'
  rcases hr : (runP (unifSet (w := E.w) (Fast.primeAcc L k) (L + k) K) ρw σ.pos).1 with _ | x
  · simp [OptOut]
  · have hm := unifSet_mem E ρw _ _ _ _ x hr
    intro ho'
    simp only [OptOut, Option.map_some] at ho' ⊢
    refine ⟨by simpa using ho'.1, ?_⟩
    simp [ho'.2, hB, opv_add (show x + (2 ^ L + 1) < 2 ^ E.w by omega)]
    omega

end

end SS.Fast.Impl

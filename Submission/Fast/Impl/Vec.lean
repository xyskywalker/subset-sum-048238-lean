import Submission.Fast.Impl.SampSet
import Submission.Fast.Prob.Vec

/-!
# A vector of capped draws, on the machine

`vecCode au`: `n` (in `vN`) capped draws from `[0, N]` (with `N+1` in `uM`, `L` in `uL`, `K` in `uK`), stored in
array `au` at `0, …, n-1`; stops at the first failure. Reads exactly the words `drawVec N L K n` reads.
-/

open SS.Prob SS.Prob.Prog

namespace SS.Prob.Prog
theorem runP_obind {W : ℕ} {α β : Type} (p : Prog (BitVec W) (Option α)) (k : α → Prog (BitVec W) (Option β))
    (ρ : ℕ → BitVec W) (r : ℕ) :
    runP (Fast.obind p k) ρ r = match (runP p ρ r).1 with
      | none => (none, (runP p ρ r).2)
      | some x => runP (k x) ρ (runP p ρ r).2 := by
  unfold Fast.obind; rw [runP_bind]
  rcases (runP p ρ r).1 with _ | x <;> rfl
end SS.Prob.Prog

namespace SS.Fast.Impl

scoped notation "vI" => (90 : ℕ)
scoped notation "vE" => (91 : ℕ)
scoped notation "vN" => (92 : ℕ)

/-- Registers and arrays a block may change. -/
def FrameA (R As : List ℕ) (σ σ' : St) : Prop :=
  (∀ a, a ∉ As → σ'.arr a = σ.arr a) ∧ ∀ x, x ∉ R → σ'.reg x = σ.reg x

theorem FrameA.refl (R As : List ℕ) (σ : St) : FrameA R As σ σ := ⟨fun _ _ => rfl, fun _ _ => rfl⟩

theorem FrameA.trans {R As : List ℕ} {σ₁ σ₂ σ₃ : St} (h₁ : FrameA R As σ₁ σ₂) (h₂ : FrameA R As σ₂ σ₃) :
    FrameA R As σ₁ σ₃ :=
  ⟨fun a ha => (h₂.1 a ha).trans (h₁.1 a ha), fun x hx => (h₂.2 x hx).trans (h₁.2 x hx)⟩

theorem FrameA.mono {R R' As As' : List ℕ} {σ σ' : St} (h : FrameA R As σ σ') (hR : ∀ x ∈ R, x ∈ R')
    (hA : ∀ a ∈ As, a ∈ As') : FrameA R' As' σ σ' :=
  ⟨fun a ha => h.1 a (fun h' => ha (hA a h')), fun x hx => h.2 x (fun h' => hx (hR x h'))⟩

theorem Frame.toA {R As : List ℕ} {σ σ' : St} (h : Frame R σ σ') : FrameA R As σ σ' :=
  ⟨fun a _ => by rw [h.1], h.2⟩

theorem FrameA.set {R As : List ℕ} {σ : St} {i : ℕ} (hi : i ∈ R) (v : ℕ) : FrameA R As σ (σ.set i v) :=
  (Frame.set hi v).toA

theorem FrameA.setA {R As : List ℕ} {σ : St} {a : ℕ} (ha : a ∈ As) (k v : ℕ) : FrameA R As σ (σ.setA a k v) :=
  ⟨fun b hb => by
    funext k'; simp only [St.setA_arr]
    rw [if_neg (fun (h : b = a ∧ k' = k) => hb (h.1 ▸ ha))], fun _ _ => rfl⟩

/-- An optional vector: failure flag in `uOK`, entries in array `au` from offset `off`. -/
def OptVec (au off n : ℕ) {N : ℕ} (o : Option (Fin n → Fin (N + 1))) (σ : St) : Prop :=
  match o with
  | none => σ.reg uOK = 0
  | some f => σ.reg uOK = 1 ∧ ∀ t : Fin n, σ.arr au (off + t) = (f t).val

def vecBody (au : ℕ) : Stmt :=
  .seq unifCode (.ite 0 uOK (.seq (.st au vI uV) (inc vI)) (clr vE))

def vecCode (au : ℕ) : Stmt :=
  .seq (mov vE vN) (.seq (clr vI) (.seq (.op .add uOK 1 0) (.loop vI vE (vecBody au))))

def vecR : List ℕ := [uP, uT, uX, uOK, uV, vI, vE]

section
variable (E : Env) (ρw : ℕ → BitVec E.w) (hρ : ∀ r, (ρw r).toNat = E.ρ r)

theorem runP_drawVec_succ (N L K n r : ℕ) :
    runP (Fast.drawVec (w := E.w) N L K (n + 1)) ρw r =
      match (runP (unifCapped (w := E.w) (N + 1) L K) ρw r).1 with
      | none => (none, (runP (unifCapped (w := E.w) (N + 1) L K) ρw r).2)
      | some v => ((runP (Fast.drawVec (w := E.w) N L K n) ρw (runP (unifCapped (w := E.w) (N + 1) L K) ρw r).2).1.map
            (fun f => Fin.cons (⟨v % (N + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩ : Fin (N + 1)) f),
          (runP (Fast.drawVec (w := E.w) N L K n) ρw (runP (unifCapped (w := E.w) (N + 1) L K) ρw r).2).2) := by
  simp only [Fast.drawVec, runP_obind]
  rcases (runP (unifCapped (w := E.w) (N + 1) L K) ρw r).1 with _ | v
  · rfl
  · simp only [runP_obind]
    rcases (runP (Fast.drawVec (w := E.w) N L K n) ρw _).1 with _ | f <;> rfl

theorem unifCapped_lt (m L K r x : ℕ) (h : (runP (unifCapped (w := E.w) m L K) ρw r).1 = some x) : x < m := by
  induction K generalizing r with
  | zero => simp [unifCapped] at h
  | succ K ih =>
    rw [runP_unifCapped_succ] at h
    split_ifs at h with hA
    · simp at h; subst h; exact hA
    · exact ih _ h

include hρ in
theorem vec_loop (au N L K n : ℕ) (hK : K < 2 ^ E.w) (hm : N + 1 < 2 ^ E.w) (hL : 2 ^ L < 2 ^ E.w)
    (hn : n < 2 ^ E.w) (hA : E.A * (n + 1) ≤ 2 ^ (E.w - 1))
 :
    ∀ (j : ℕ) (σ : St), σ.reg 0 = 0 → σ.reg 1 = 1 → σ.reg uM = N + 1 → σ.reg uL = L → σ.reg uK = K →
      σ.reg vE = n → σ.reg uOK = 1 → σ.reg vI + j = n →
      ∃ σ', Ok E (.loop vI vE (vecBody au)) σ σ' ((10 * K + 13) * j + 2) ∧
        σ'.pos = (runP (Fast.drawVec (w := E.w) N L K j) ρw σ.pos).2 ∧
        OptVec au (σ.reg vI) j (runP (Fast.drawVec (w := E.w) N L K j) ρw σ.pos).1 σ' ∧
        FrameA vecR [au] σ σ' ∧ ∀ t < σ.reg vI, σ'.arr au t = σ.arr au t
  | 0, σ, _, _, _, _, _, hE, hOK, hI =>
    ⟨σ, Ok.loop_exit (by rw [hE]; omega), by simp [Fast.drawVec], by simp [Fast.drawVec, OptVec, hOK],
      FrameA.refl _ _ _, fun _ _ => rfl⟩
  | j + 1, σ, h0, h1, hM, hL', hK', hE, hOK, hI => by
    have hlt : σ.reg vI < σ.reg vE := by rw [hE]; omega
    obtain ⟨σ1, hu, hp1, ho1, hf1⟩ := unif_code E ρw hρ (N + 1) L K hK hm hL σ h0 h1 hM hL' hK'
    have r0 : σ1.reg 0 = 0 := by rw [hf1.2 0 (by decide)]; exact h0
    have r1 : σ1.reg 1 = 1 := by rw [hf1.2 1 (by decide)]; exact h1
    have rI : σ1.reg vI = σ.reg vI := hf1.2 vI (by decide)
    have rE : σ1.reg vE = n := by rw [hf1.2 vE (by decide)]; exact hE
    have hF1 : FrameA vecR [au] σ σ1 := (Frame.mono hf1 (fun y hy => by simp [vecR] at hy ⊢; tauto)).toA
    rw [runP_drawVec_succ]
    revert ho1
    rcases hr : (runP (unifCapped (w := E.w) (N + 1) L K) ρw σ.pos).1 with _ | v
    · intro ho1
      simp only [OptOut] at ho1
      have hB : Ok E (vecBody au) σ (σ1.set vE 0) (10 * K + 8) := by
        unfold vecBody
        refine Ok.mono (Ok.seq hu (Ok.iteF ?_ (Ok.op' E ?_))) (by omega)
        · rw [ho1, r0]; omega
        · simp [r0, opv_add (show 0 + 0 < 2 ^ E.w by omega)]
      refine ⟨σ1.set vE 0, Ok.mono (Ok.loop_step hlt hB (Ok.loop_exit (by simp))) ?_, by simp [hp1], ?_,
        FrameA.trans hF1 (FrameA.set (by simp [vecR]) _), fun t _ => by simp [hf1.1]⟩
      · have : 10 * K + 13 ≤ (10 * K + 13) * (j + 1) := Nat.le_mul_of_pos_right _ (by omega)
        omega
      · simp [OptVec, ho1]
    · intro ho1
      simp only [OptOut] at ho1
      have hv : v < N + 1 := unifCapped_lt E ρw _ _ _ _ _ hr
      have hAi : E.A * (σ1.reg vI + 1) ≤ 2 ^ (E.w - 1) :=
        le_trans (Nat.mul_le_mul_left _ (by rw [rI]; omega)) hA
      set σ3 := (σ1.setA au (σ.reg vI) v).set vI (σ.reg vI + 1) with hσ3
      have hB : Ok E (vecBody au) σ σ3 (10 * K + 11) := by
        unfold vecBody
        refine Ok.mono (Ok.seq hu (Ok.iteT ?_ (Ok.seq (Ok.congr (σ₂ := σ1.setA au (σ.reg vI) v) (Ok.st au vI uV σ1 hAi)
          (by rw [rI, ho1.2])) (Ok.op' E ?_))))
          (by omega)
        · rw [ho1.1, r0]; omega
        · simp [hσ3, rI, r1, opv_add (show σ.reg vI + 1 < 2 ^ E.w by omega)]
      have g : ∀ y, y ≠ vI → σ3.reg y = σ1.reg y := fun y hy => by simp [hσ3, hy]
      obtain ⟨σ', h', hp', ho', hf', hpre'⟩ := vec_loop au N L K n hK hm hL hn hA j σ3
        (by rw [g 0 (by decide), r0]) (by rw [g 1 (by decide), r1])
        (by rw [g uM (by decide), hf1.2 uM (by decide), hM]) (by rw [g uL (by decide), hf1.2 uL (by decide), hL'])
        (by rw [g uK (by decide), hf1.2 uK (by decide), hK']) (by rw [g vE (by decide), rE])
        (by rw [g uOK (by decide), ho1.1]) (by simp [hσ3]; omega)
      have hI3 : σ3.reg vI = σ.reg vI + 1 := by simp [hσ3]
      have hpos : σ3.pos = (runP (unifCapped (w := E.w) (N + 1) L K) ρw σ.pos).2 := by simp [hσ3, hp1]
      have hat : σ'.arr au (σ.reg vI) = v := by
        rw [hpre' _ (by omega)]; simp [hσ3]
      refine ⟨σ', Ok.mono (Ok.loop_step hlt hB h') (by rw [Nat.mul_succ]; omega), ?_, ?_, ?_, ?_⟩
      · dsimp only; rw [hp', hpos]
      · dsimp only
        rw [hpos, hI3] at ho'
        revert ho'
        rcases (runP (Fast.drawVec (w := E.w) N L K j) ρw _).1 with _ | f
        · simp [OptVec]
        · intro ho'
          simp only [OptVec, Option.map_some] at ho' ⊢
          refine ⟨ho'.1, fun t => ?_⟩
          refine Fin.cases ?_ (fun s => ?_) t
          · simp [hat, Nat.mod_eq_of_lt hv]
          · simp only [Fin.cons_succ, Fin.val_succ]
            rw [← ho'.2 s]; congr 1; omega
      · exact FrameA.trans hF1 (FrameA.trans (FrameA.trans (FrameA.setA (by simp) _ _)
          (FrameA.set (by simp [vecR]) _)) hf')
      · intro t ht
        rw [hpre' t (by omega)]
        simp [hσ3, hf1.1, show t ≠ σ.reg vI by omega]

include hρ in
/-- The vector block: `drawVec N L K n` into array `au`, cost `(10 K + 13) n + 5`. -/
theorem vec_code (au N L K n : ℕ) (hK : K < 2 ^ E.w) (hm : N + 1 < 2 ^ E.w) (hL : 2 ^ L < 2 ^ E.w)
    (hn : n < 2 ^ E.w) (hA : E.A * (n + 1) ≤ 2 ^ (E.w - 1)) (σ : St)
    (h0 : σ.reg 0 = 0) (h1 : σ.reg 1 = 1) (hM : σ.reg uM = N + 1) (hL' : σ.reg uL = L) (hK' : σ.reg uK = K)
    (hN : σ.reg vN = n) :
    ∃ σ', Ok E (vecCode au) σ σ' ((10 * K + 13) * n + 5) ∧
      σ'.pos = (runP (Fast.drawVec (w := E.w) N L K n) ρw σ.pos).2 ∧
      OptVec au 0 n (runP (Fast.drawVec (w := E.w) N L K n) ρw σ.pos).1 σ' ∧ FrameA vecR [au] σ σ' := by
  have hw : 1 < 2 ^ E.w := lt_of_le_of_lt Nat.one_le_two_pow hL
  set σ3 := ((σ.set vE n).set vI 0).set uOK 1 with hσ3
  obtain ⟨σ', h', hp', ho', hf', -⟩ := vec_loop E ρw hρ au N L K n hK hm hL hn hA n σ3
    (by simp [hσ3, h0]) (by simp [hσ3, h1]) (by simp [hσ3, hM]) (by simp [hσ3, hL']) (by simp [hσ3, hK'])
    (by simp [hσ3]) (by simp [hσ3]) (by simp [hσ3])
  have hpos : σ3.pos = σ.pos := by simp [hσ3]
  have hI : σ3.reg vI = 0 := by simp [hσ3]
  refine ⟨σ', Ok.mono (Ok.seq (Ok.op' E (σ' := σ.set vE n) ?_) (Ok.seq (Ok.op' E (σ' := (σ.set vE n).set vI 0) ?_)
    (Ok.seq (Ok.op' E (σ' := σ3) ?_) h'))) (by omega), by rw [hp', hpos], by rw [← hpos, ← hI]; exact ho',
    FrameA.trans ?_ hf'⟩
  · simp [hN, h0, opv_add (show n + 0 < 2 ^ E.w by omega)]
  · simp [h0, opv_add (show 0 + 0 < 2 ^ E.w by omega)]
  · simp [hσ3, h0, h1, opv_add (show 1 + 0 < 2 ^ E.w by omega)]
  · exact FrameA.trans (FrameA.set (by simp [vecR]) _) (FrameA.trans (FrameA.set (by simp [vecR]) _)
      (FrameA.set (by simp [vecR]) _))

end

end SS.Fast.Impl

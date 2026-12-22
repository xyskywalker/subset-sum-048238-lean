import Submission.Fast.HL.PatTab
import Submission.Fast.HL.PatEv
import Submission.Fast.Det.PatPar
import Submission.Fast.Checksum.Total

/-!
# Pattern decode and per-pattern parameters on the machine

Registers 700–739. Caller sets `rQ = q`, `rD = d`, `rNn = nn = q d + s`, `rPat = (ePat pt).val`. Everything is
computed with natural numbers (offsets cancel), for every pattern index.
-/

open Finset SS.Fast.Checksum

namespace SS.Fast.Impl.HL

scoped notation "rQ" => (700 : ℕ)
scoped notation "rD" => (701 : ℕ)
scoped notation "rNn" => (702 : ℕ)
scoped notation "rPat" => (703 : ℕ)
scoped notation "rCc" => (704 : ℕ)
scoped notation "rC2" => (705 : ℕ)
scoped notation "rM3" => (706 : ℕ)
scoped notation "rOff" => (707 : ℕ)
scoped notation "rTop" => (708 : ℕ)
scoped notation "rK5" => (709 : ℕ)
scoped notation "rCur" => (710 : ℕ)
scoped notation "rJ" => (711 : ℕ)
scoped notation "rDig" => (712 : ℕ)
scoped notation "rDv" => (713 : ℕ)
scoped notation "rAv" => (714 : ℕ)
scoped notation "rEv" => (715 : ℕ)
scoped notation "rSD" => (716 : ℕ)
scoped notation "rSA" => (717 : ℕ)
scoped notation "rSE" => (718 : ℕ)
scoped notation "rVal" => (719 : ℕ)
scoped notation "rTab" => (720 : ℕ)
scoped notation "rT" => (721 : ℕ)
scoped notation "rT2" => (722 : ℕ)
scoped notation "rT3" => (723 : ℕ)
scoped notation "rAQ" => (725 : ℕ)
scoped notation "rBQ" => (726 : ℕ)
scoped notation "rSmp" => (727 : ℕ)
scoped notation "rEB" => (728 : ℕ)
scoped notation "rK" => (730 : ℕ)
scoped notation "rBz" => (732 : ℕ)
scoped notation "rHc" => (733 : ℕ)

/-! ## Digits as functions of `ℕ` -/

section Digits
variable {q d : ℕ}

def Dn (pt : Pat q d) (j : ℕ) : ℕ := if h : j < q then (pt ⟨j, h⟩).1.val else 0
def An (pt : Pat q d) (j : ℕ) : ℕ := if h : j < q then (pt ⟨j, h⟩).2.1.val else 0
def En (pt : Pat q d) (j : ℕ) : ℕ := if h : j < q then (pt ⟨j, h⟩).2.2.val else 0

theorem Dn_lt (pt : Pat q d) (j : ℕ) : Dn pt j < Cc d := by
  unfold Dn; split_ifs; exacts [Fin.isLt _, Cc_pos d]
theorem An_lt (pt : Pat q d) (j : ℕ) : An pt j < Cc d := by
  unfold An; split_ifs; exacts [Fin.isLt _, Cc_pos d]
theorem En_lt (pt : Pat q d) (j : ℕ) : En pt j < Cc d := by
  unfold En; split_ifs; exacts [Fin.isLt _, Cc_pos d]

theorem sum_lt_Cc (f : ℕ → ℕ) (hf : ∀ j, f j < Cc d) (k : ℕ) : ∑ j ∈ range k, f j ≤ k * Cc d := by
  have := sum_le_sum (s := range k) fun j _ => (hf j).le
  simpa using this

/-- The block test of `Valid`. -/
def VD (pt : Pat q d) (j : ℕ) : Prop :=
  An pt j ≤ Dn pt j ∧ En pt j ≤ Dn pt j ∧ 2 ^ 25 * d ≤ Dn pt j ∧ Dn pt j ≤ 2 ^ 25 * d + 2 ^ 20 * d
/-- The block test of `TabOK`. -/
def VT (pt : Pat q d) (j : ℕ) : Prop := Dn pt j + 2 ^ 25 * d ≤ 620000 * d + An pt j + En pt j

instance (pt : Pat q d) : DecidablePred (VD pt) := fun j => by unfold VD; infer_instance
instance (pt : Pat q d) : DecidablePred (VT pt) := fun j => by unfold VT; infer_instance

theorem Dn_fin (pt : Pat q d) (j : Fin q) : Dn pt j.val = (pt j).1.val := by simp [Dn]
theorem An_fin (pt : Pat q d) (j : Fin q) : An pt j.val = (pt j).2.1.val := by simp [An]
theorem En_fin (pt : Pat q d) (j : Fin q) : En pt j.val = (pt j).2.2.val := by simp [En]

theorem SD_eq (pt : Pat q d) (j : Fin q) : SD pt j = (Dn pt j : ℤ) - 2 ^ 25 * d := by
  rw [Dn_fin]; rfl
theorem SA_eq (pt : Pat q d) (j : Fin q) : SA pt j = (An pt j : ℤ) - 2 ^ 25 * d := by
  rw [An_fin]; rfl
theorem SE_eq (pt : Pat q d) (j : Fin q) : SE pt j = (En pt j : ℤ) - 2 ^ 25 * d := by
  rw [En_fin]; rfl

theorem valid_iff (pt : Pat q d) : Valid pt ↔ ∀ j < q, VD pt j := by
  constructor
  · intro h j hj
    obtain ⟨h1, h2, h3, h4⟩ := h ⟨j, hj⟩
    rw [SD_eq, SA_eq] at h1; rw [SD_eq, SE_eq] at h2; rw [SD_eq] at h3 h4
    simp only [Fin.val_mk] at h1 h2 h3 h4
    have e1 : (An pt j : ℤ) ≤ Dn pt j := by linarith
    have e2 : (En pt j : ℤ) ≤ Dn pt j := by linarith
    have e3 : ((2 ^ 25 * d : ℕ) : ℤ) ≤ Dn pt j := by push_cast; linarith
    have e4 : (Dn pt j : ℤ) ≤ ((2 ^ 25 * d + 2 ^ 20 * d : ℕ) : ℤ) := by push_cast; linarith
    exact ⟨by exact_mod_cast e1, by exact_mod_cast e2, by exact_mod_cast e3, by exact_mod_cast e4⟩
  · intro h j
    obtain ⟨h1, h2, h3, h4⟩ := h j.val j.isLt
    have h1' : (An pt j : ℤ) ≤ Dn pt j := by exact_mod_cast h1
    have h2' : (En pt j : ℤ) ≤ Dn pt j := by exact_mod_cast h2
    have h3' : ((2 ^ 25 * d : ℕ) : ℤ) ≤ Dn pt j := by exact_mod_cast h3
    have h4' : (Dn pt j : ℤ) ≤ ((2 ^ 25 * d + 2 ^ 20 * d : ℕ) : ℤ) := by exact_mod_cast h4
    push_cast at h3' h4'
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [SD_eq, SA_eq, SE_eq] <;> linarith

theorem tabok_iff (pt : Pat q d) : TabOK pt ↔ ∀ j < q, VT pt j := by
  constructor
  · intro h j hj
    have h1 := h ⟨j, hj⟩
    simp only [SD_eq, SA_eq, SE_eq, Fin.val_mk] at h1
    have : ((Dn pt j + 2 ^ 25 * d : ℕ) : ℤ) ≤ ((620000 * d + An pt j + En pt j : ℕ) : ℤ) := by push_cast; linarith
    exact_mod_cast this
  · intro h j
    have h1 : ((Dn pt j + 2 ^ 25 * d : ℕ) : ℤ) ≤ ((620000 * d + An pt j + En pt j : ℕ) : ℤ) := by
      exact_mod_cast h j.val j.isLt
    push_cast at h1
    show SD pt j - SA pt j - SE pt j ≤ 620000 * d
    simp only [SD_eq, SA_eq, SE_eq]; linarith

instance (pt : Pat q d) : Decidable (Valid pt) := decidable_of_iff _ (valid_iff pt).symm
instance (pt : Pat q d) : Decidable (TabOK pt) := decidable_of_iff _ (tabok_iff pt).symm

end Digits

/-! ## The decode loop -/

/-- Digit extraction and block accumulation. -/
def decB (aPD aPA aPE : ℕ) : Cm :=
  .seq (.asg rDig (.bin .rem (.r rCur) (.r rM3))) (.seq (.asg rCur (.bin .div (.r rCur) (.r rM3)))
  (.seq (.asg rDv (.bin .div (.r rDig) (.r rC2))) (.seq (.asg rAv (.bin .rem (.bin .div (.r rDig) (.r rCc)) (.r rCc)))
  (.seq (.asg rEv (.bin .rem (.r rDig) (.r rCc)))
  (.seq (.sto aPD (.r rJ) (.r rDv)) (.seq (.sto aPA (.r rJ) (.r rAv)) (.seq (.sto aPE (.r rJ) (.r rEv))
  (.seq (.asg rSD (.bin .add (.r rSD) (.r rDv))) (.seq (.asg rSA (.bin .add (.r rSA) (.r rAv)))
  (.seq (.asg rSE (.bin .add (.r rSE) (.r rEv)))
  (.seq (.ite (.r rDv) (.r rAv) (.asg rVal (.k 0)) .skip)
  (.seq (.ite (.r rDv) (.r rEv) (.asg rVal (.k 0)) .skip)
  (.seq (.ite (.r rDv) (.r rOff) (.asg rVal (.k 0)) .skip)
  (.seq (.ite (.r rTop) (.r rDv) (.asg rVal (.k 0)) .skip)
  (.seq (.ite (.bin .add (.bin .add (.r rK5) (.r rAv)) (.r rEv)) (.bin .add (.r rDv) (.r rOff)) (.asg rTab (.k 0)) .skip)
    .skip)))))))))))))))

def decW : List ℕ := [rJ, rDig, rCur, rDv, rAv, rEv, rSD, rSA, rSE, rVal, rTab]

section Dec
variable {E : Env} {q d : ℕ} (aPD aPA aPE : ℕ) (pt : Pat q d) (σ0 : St)

/-- The decode invariant after `k` blocks. -/
def DecI (k : ℕ) (τ : St) : Prop :=
  τ.reg rCur = (Det.ePat q d pt).val / M3 d ^ k ∧
  τ.reg rSD = ∑ j ∈ range k, Dn pt j ∧ τ.reg rSA = ∑ j ∈ range k, An pt j ∧
  τ.reg rSE = ∑ j ∈ range k, En pt j ∧
  τ.reg rVal = (if ∀ j < k, VD pt j then 1 else 0) ∧ τ.reg rTab = (if ∀ j < k, VT pt j then 1 else 0) ∧
  (∀ j < k, τ.arr aPD j = Dn pt j ∧ τ.arr aPA j = An pt j ∧ τ.arr aPE j = En pt j) ∧
  (∀ y, y ∉ decW → τ.reg y = σ0.reg y) ∧
  (∀ b i, b ≠ aPD → b ≠ aPA → b ≠ aPE → τ.arr b i = σ0.arr b i) ∧ τ.pos = σ0.pos

end Dec

syntax "okt" "[" Lean.Parser.Tactic.simpLemma,* "]" : tactic
macro_rules
  | `(tactic| okt [$ts,*]) => `(tactic| (simp only [okE_r, okE_k, okE_add, okE_sub, okE_mul, okE_div, okE_rem,
      okE_shl, okE_ld, evn_r, evn_k, evn_add, evn_sub, evn_mul, evn_div, evn_rem, evn_shl, evn_ld, St.set_reg,
      St.setA_reg, St.setA_arr, St.set_arr, reduceIte, Nat.reduceEqDiff, true_and, and_true, $ts,*]))

theorem flag4 {P c1 c2 c3 c4 Q : Prop} [Decidable P] [Decidable c1] [Decidable c2] [Decidable c3] [Decidable c4]
    [Decidable Q] (hQ : Q ↔ P ∧ ¬ c4 ∧ ¬ c3 ∧ ¬ c2 ∧ ¬ c1) :
    (if c4 then 0 else if c3 then 0 else if c2 then 0 else if c1 then 0 else if P then 1 else 0) =
      (if Q then 1 else 0 : ℕ) := by
  by_cases h4 : c4 <;> by_cases h3 : c3 <;> by_cases h2 : c2 <;> by_cases h1 : c1 <;> by_cases hp : P <;>
    simp [h1, h2, h3, h4, hp, hQ]

theorem flag1 {P c1 Q : Prop} [Decidable P] [Decidable c1] [Decidable Q] (hQ : Q ↔ P ∧ ¬ c1) :
    (if c1 then 0 else if P then 1 else 0) = (if Q then 1 else 0 : ℕ) := by
  by_cases h1 : c1 <;> by_cases hp : P <;> simp [h1, hp, hQ]

theorem forall_lt_succ' {R : ℕ → Prop} (k : ℕ) : (∀ j < k + 1, R j) ↔ (∀ j < k, R j) ∧ R k :=
  ⟨fun h => ⟨fun j hj => h j (by omega), h k (by omega)⟩, fun ⟨h1, h2⟩ j hj => by
    rcases Nat.lt_succ_iff_lt_or_eq.1 hj with h | h
    exacts [h1 j h, h ▸ h2]⟩

set_option maxHeartbeats 2000000 in
theorem decB_step {E : Env} {q d : ℕ} (aPD aPA aPE : ℕ) (pt : Pat q d) (σ0 : St)
    (h12 : aPD ≠ aPA) (h13 : aPD ≠ aPE) (h23 : aPA ≠ aPE)
    (hCc : σ0.reg rCc = Cc d) (hC2 : σ0.reg rC2 = Cc d * Cc d) (hM3 : σ0.reg rM3 = M3 d)
    (hOff : σ0.reg rOff = 2 ^ 25 * d) (hTop : σ0.reg rTop = 2 ^ 25 * d + 2 ^ 20 * d) (hK5 : σ0.reg rK5 = 620000 * d)
    (hMw : M3 d < 2 ^ E.w) (hpw : (Det.ePat q d pt).val < 2 ^ E.w)
    (hSw : q * Cc d + 2 ^ 25 * d + 2 ^ 20 * d + 620000 * d + 2 * Cc d < 2 ^ E.w) (hA : E.A * q ≤ 2 ^ (E.w - 1))
    (k : ℕ) (hk : k < q) (τ : St) (hI : DecI aPD aPA aPE pt σ0 k τ) :
    Runs E (decB aPD aPA aPE) (τ.set rJ k) fun τ' c => c ≤ 200 ∧ DecI aPD aPA aPE pt σ0 (k + 1) τ' := by
  obtain ⟨hcur, hsd, hsa, hse, hval, htab, harr, hfr, hoth, hpos⟩ := hI
  have fr : ∀ y, y ∉ decW → τ.reg y = σ0.reg y := hfr
  have eCc := fr rCc (by simp [decW]); have eC2 := fr rC2 (by simp [decW]); have eM3 := fr rM3 (by simp [decW])
  have eOff := fr rOff (by simp [decW]); have eTop := fr rTop (by simp [decW]); have eK5 := fr rK5 (by simp [decW])
  rw [hCc] at eCc; rw [hC2] at eC2; rw [hM3] at eM3; rw [hOff] at eOff; rw [hTop] at eTop; rw [hK5] at eK5
  -- the digits
  set x := pt ⟨k, hk⟩ with hx
  set p := (Det.ePat q d pt).val
  have hdig : p / M3 d ^ k % M3 d = (Det.tripE d x).val := (ePat_digit q d pt ⟨k, hk⟩).symm
  have hD : (Det.tripE d x).val / (Cc d * Cc d) = Dn pt k := by rw [digit_D]; simp [Dn, hk, hx]
  have hAv : (Det.tripE d x).val / Cc d % Cc d = An pt k := by rw [digit_A]; simp [An, hk, hx]
  have hEv : (Det.tripE d x).val % Cc d = En pt k := by rw [digit_E]; simp [En, hk, hx]
  have hyw : (Det.tripE d x).val < 2 ^ E.w := lt_trans (Det.tripE d x).isLt hMw
  have hcw : p / M3 d ^ k < 2 ^ E.w := lt_of_le_of_lt (Nat.div_le_self _ _) hpw
  have hC2w : Cc d * Cc d < 2 ^ E.w := lt_of_le_of_lt (Nat.le_mul_of_pos_left _ (Cc_pos d)) hMw
  have hCw : Cc d < 2 ^ E.w := lt_of_le_of_lt (Nat.le_mul_of_pos_left _ (Cc_pos d)) hC2w
  have hsD := sum_lt_Cc (Dn pt) (Dn_lt pt) k; have hsA := sum_lt_Cc (An pt) (An_lt pt) k
  have hsE := sum_lt_Cc (En pt) (En_lt pt) k
  have hkq : k * Cc d + Cc d ≤ q * Cc d := by
    rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hk
  have hqw : q < 2 ^ E.w := lt_of_le_of_lt (Nat.le_mul_of_pos_right _ (Cc_pos d)) (by omega)
  have hDl := Dn_lt pt k; have hAl := An_lt pt k; have hEl := En_lt pt k
  unfold decB
  refine runs_asg_seq (by okt [hcur, eM3, eC2, eCc, eOff, eTop, eK5, hsd, hsa, hse, hdig, hD, hAv, hEv, hval, htab]; omega) ?_
  okt [hcur, eM3, eC2, eCc, eOff, eTop, eK5, hsd, hsa, hse, hdig, hD, hAv, hEv, hval, htab]
  refine runs_asg_seq (by okt [hcur, eM3, eC2, eCc, eOff, eTop, eK5, hsd, hsa, hse, hdig, hD, hAv, hEv, hval, htab]; omega) ?_
  okt [hcur, eM3, eC2, eCc, eOff, eTop, eK5, hsd, hsa, hse, hdig, hD, hAv, hEv, hval, htab]
  refine runs_asg_seq (by okt [hcur, eM3, eC2, eCc, eOff, eTop, eK5, hsd, hsa, hse, hdig, hD, hAv, hEv, hval, htab]; omega) ?_
  okt [hcur, eM3, eC2, eCc, eOff, eTop, eK5, hsd, hsa, hse, hdig, hD, hAv, hEv, hval, htab]
  refine runs_asg_seq (by okt [hcur, eM3, eC2, eCc, eOff, eTop, eK5, hsd, hsa, hse, hdig, hD, hAv, hEv, hval, htab]; omega) ?_
  okt [hcur, eM3, eC2, eCc, eOff, eTop, eK5, hsd, hsa, hse, hdig, hD, hAv, hEv, hval, htab]
  refine runs_asg_seq (by okt [hcur, eM3, eC2, eCc, eOff, eTop, eK5, hsd, hsa, hse, hdig, hD, hAv, hEv, hval, htab]; omega) ?_
  okt [hcur, eM3, eC2, eCc, eOff, eTop, eK5, hsd, hsa, hse, hdig, hD, hAv, hEv, hval, htab]
  refine runs_sto_seq (by okt [hcur, eM3, eC2, eCc, eOff, eTop, eK5, hsd, hsa, hse, hdig, hD, hAv, hEv, hval, htab]; omega) (by okt [hcur, eM3, eC2, eCc, eOff, eTop, eK5, hsd, hsa, hse, hdig, hD, hAv, hEv, hval, htab]; omega)
    (by okt [hcur, eM3, eC2, eCc, eOff, eTop, eK5, hsd, hsa, hse, hdig, hD, hAv, hEv, hval, htab]; nlinarith) ?_
  okt [hcur, eM3, eC2, eCc, eOff, eTop, eK5, hsd, hsa, hse, hdig, hD, hAv, hEv, hval, htab]
  refine runs_sto_seq (by okt [hcur, eM3, eC2, eCc, eOff, eTop, eK5, hsd, hsa, hse, hdig, hD, hAv, hEv, hval, htab]; omega) (by okt [hcur, eM3, eC2, eCc, eOff, eTop, eK5, hsd, hsa, hse, hdig, hD, hAv, hEv, hval, htab]; omega)
    (by okt [hcur, eM3, eC2, eCc, eOff, eTop, eK5, hsd, hsa, hse, hdig, hD, hAv, hEv, hval, htab]; nlinarith) ?_
  okt [hcur, eM3, eC2, eCc, eOff, eTop, eK5, hsd, hsa, hse, hdig, hD, hAv, hEv, hval, htab]
  refine runs_sto_seq (by okt [hcur, eM3, eC2, eCc, eOff, eTop, eK5, hsd, hsa, hse, hdig, hD, hAv, hEv, hval, htab]; omega) (by okt [hcur, eM3, eC2, eCc, eOff, eTop, eK5, hsd, hsa, hse, hdig, hD, hAv, hEv, hval, htab]; omega)
    (by okt [hcur, eM3, eC2, eCc, eOff, eTop, eK5, hsd, hsa, hse, hdig, hD, hAv, hEv, hval, htab]; nlinarith) ?_
  okt [hcur, eM3, eC2, eCc, eOff, eTop, eK5, hsd, hsa, hse, hdig, hD, hAv, hEv, hval, htab]
  refine runs_asg_seq (by okt [hcur, eM3, eC2, eCc, eOff, eTop, eK5, hsd, hsa, hse, hdig, hD, hAv, hEv, hval, htab]; omega) ?_
  okt [hcur, eM3, eC2, eCc, eOff, eTop, eK5, hsd, hsa, hse, hdig, hD, hAv, hEv, hval, htab]
  refine runs_asg_seq (by okt [hcur, eM3, eC2, eCc, eOff, eTop, eK5, hsd, hsa, hse, hdig, hD, hAv, hEv, hval, htab]; omega) ?_
  okt [hcur, eM3, eC2, eCc, eOff, eTop, eK5, hsd, hsa, hse, hdig, hD, hAv, hEv, hval, htab]
  refine runs_asg_seq (by okt [hcur, eM3, eC2, eCc, eOff, eTop, eK5, hsd, hsa, hse, hdig, hD, hAv, hEv, hval, htab]; omega) ?_
  okt [hcur, eM3, eC2, eCc, eOff, eTop, eK5, hsd, hsa, hse, hdig, hD, hAv, hEv, hval, htab]
  refine runs_iteA_seq (by okt [hcur, eM3, eC2, eCc, eOff, eTop, eK5, hsd, hsa, hse, hdig, hD, hAv, hEv, hval, htab]; omega)
    (by okt [hcur, eM3, eC2, eCc, eOff, eTop, eK5, hsd, hsa, hse, hdig, hD, hAv, hEv, hval, htab]; omega) (fun _ => by okt [hcur, eM3, eC2, eCc, eOff, eTop, eK5, hsd, hsa, hse, hdig, hD, hAv, hEv, hval, htab]; omega) ?_
  okt [hcur, eM3, eC2, eCc, eOff, eTop, eK5, hsd, hsa, hse, hdig, hD, hAv, hEv, hval, htab]
  refine runs_iteA_seq (by okt [hcur, eM3, eC2, eCc, eOff, eTop, eK5, hsd, hsa, hse, hdig, hD, hAv, hEv, hval, htab]; omega)
    (by okt [hcur, eM3, eC2, eCc, eOff, eTop, eK5, hsd, hsa, hse, hdig, hD, hAv, hEv, hval, htab]; omega) (fun _ => (by okt [hcur, eM3, eC2, eCc, eOff, eTop, eK5, hsd, hsa, hse, hdig, hD, hAv, hEv, hval, htab]; omega)) ?_
  okt [hcur, eM3, eC2, eCc, eOff, eTop, eK5, hsd, hsa, hse, hdig, hD, hAv, hEv, hval, htab]
  refine runs_iteA_seq (by okt [hcur, eM3, eC2, eCc, eOff, eTop, eK5, hsd, hsa, hse, hdig, hD, hAv, hEv, hval, htab]; omega)
    (by okt [hcur, eM3, eC2, eCc, eOff, eTop, eK5, hsd, hsa, hse, hdig, hD, hAv, hEv, hval, htab]; omega) (fun _ => (by okt [hcur, eM3, eC2, eCc, eOff, eTop, eK5, hsd, hsa, hse, hdig, hD, hAv, hEv, hval, htab]; omega)) ?_
  okt [hcur, eM3, eC2, eCc, eOff, eTop, eK5, hsd, hsa, hse, hdig, hD, hAv, hEv, hval, htab]
  refine runs_iteA_seq (by okt [hcur, eM3, eC2, eCc, eOff, eTop, eK5, hsd, hsa, hse, hdig, hD, hAv, hEv, hval, htab]; omega)
    (by okt [hcur, eM3, eC2, eCc, eOff, eTop, eK5, hsd, hsa, hse, hdig, hD, hAv, hEv, hval, htab]; omega) (fun _ => (by okt [hcur, eM3, eC2, eCc, eOff, eTop, eK5, hsd, hsa, hse, hdig, hD, hAv, hEv, hval, htab]; omega)) ?_
  okt [hcur, eM3, eC2, eCc, eOff, eTop, eK5, hsd, hsa, hse, hdig, hD, hAv, hEv, hval, htab]
  refine runs_iteA_seq (by okt [hcur, eM3, eC2, eCc, eOff, eTop, eK5, hsd, hsa, hse, hdig, hD, hAv, hEv, hval, htab]; omega)
    (by okt [hcur, eM3, eC2, eCc, eOff, eTop, eK5, hsd, hsa, hse, hdig, hD, hAv, hEv, hval, htab]; omega) (fun _ => (by okt [hcur, eM3, eC2, eCc, eOff, eTop, eK5, hsd, hsa, hse, hdig, hD, hAv, hEv, hval, htab]; omega)) ?_
  okt [hcur, eM3, eC2, eCc, eOff, eTop, eK5, hsd, hsa, hse, hdig, hD, hAv, hEv, hval, htab]
  refine runs_skip ?_
  intro c0 hc0 c1 hc1 c2 hc2 c3 hc3 c4 hc4
  simp only [ecost_r, ecost_k, ecost_bin, cc_zero] at hc0 hc1 hc2 hc3 hc4
  refine ⟨by simp only [ecost_r, ecost_k, ecost_bin, cc_zero]; omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [St.set_reg, St.setA_reg, reduceIte, Nat.reduceEqDiff]
    rw [Nat.div_div_eq_div_mul, ← pow_succ]
  · simp [sum_range_succ]
  · simp [sum_range_succ]
  · simp [sum_range_succ]
  · simp only [St.set_reg, St.setA_reg, reduceIte, Nat.reduceEqDiff]
    refine flag4 ?_
    rw [forall_lt_succ']; exact and_congr_right fun _ => by unfold VD; omega
  · simp only [St.set_reg, St.setA_reg, reduceIte, Nat.reduceEqDiff]
    refine flag1 ?_
    rw [forall_lt_succ']; exact and_congr_right fun _ => by unfold VT; omega
  · intro j hj
    simp only [St.set_arr, St.setA_arr]
    by_cases hjk : j = k
    · subst hjk; simp [h12, h13, h23, Ne.symm h12, Ne.symm h13, Ne.symm h23]
    · obtain ⟨a1, a2, a3⟩ := harr j (by omega)
      simp [hjk, a1, a2, a3]
  · intro y hy
    rw [← hfr y hy]
    simp only [decW, List.mem_cons, List.not_mem_nil, or_false, not_or] at hy
    simp [St.set_reg, hy]
  · intro b i hb1 hb2 hb3
    simp [St.setA_arr, hb1, hb2, hb3, hoth b i hb1 hb2 hb3]
  · simp [hpos]

end SS.Fast.Impl.HL

namespace SS.Fast.Impl.HL

theorem DecI.setJ {q d aPD aPA aPE : ℕ} {pt : Pat q d} {σ0 τ : St} {k : ℕ} (h : DecI aPD aPA aPE pt σ0 k τ) (v : ℕ) :
    DecI aPD aPA aPE pt σ0 k (τ.set rJ v) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := h
  refine ⟨by simp [h1], by simp [h2], by simp [h3], by simp [h4], by simp [h5], by simp [h6], h7, ?_, h9, h10⟩
  intro y hy
  have : y ≠ rJ := fun e => hy (by simp [e, decW])
  simp [this, h8 y hy]

theorem decLoop_run {E : Env} {q d : ℕ} (aPD aPA aPE : ℕ) (pt : Pat q d) (σ1 : St)
    (h12 : aPD ≠ aPA) (h13 : aPD ≠ aPE) (h23 : aPA ≠ aPE)
    (hQ : σ1.reg rQ = q) (hCc : σ1.reg rCc = Cc d) (hC2 : σ1.reg rC2 = Cc d * Cc d) (hM3 : σ1.reg rM3 = M3 d)
    (hOff : σ1.reg rOff = 2 ^ 25 * d) (hTop : σ1.reg rTop = 2 ^ 25 * d + 2 ^ 20 * d) (hK5 : σ1.reg rK5 = 620000 * d)
    (hCur : σ1.reg rCur = (Det.ePat q d pt).val) (hSD : σ1.reg rSD = 0) (hSA : σ1.reg rSA = 0) (hSE : σ1.reg rSE = 0)
    (hV : σ1.reg rVal = 1) (hT : σ1.reg rTab = 1)
    (hMw : M3 d < 2 ^ E.w) (hpw : (Det.ePat q d pt).val < 2 ^ E.w)
    (hSw : q * Cc d + 2 ^ 25 * d + 2 ^ 20 * d + 620000 * d + 2 * Cc d < 2 ^ E.w) (hA : E.A * q ≤ 2 ^ (E.w - 1)) :
    Runs E (.rep rJ rQ (decB aPD aPA aPE)) σ1 fun τ c => c ≤ q * 203 + 3 ∧ DecI aPD aPA aPE pt σ1 q τ := by
  have hqw : q < 2 ^ E.w := lt_of_le_of_lt (Nat.le_mul_of_pos_right _ (Cc_pos d)) (by omega)
  refine runs_rep (by rw [hQ]; exact hqw) 200 (DecI aPD aPA aPE pt σ1) ?_ ?_ ?_
  · refine ⟨by simp [hCur], by simp [hSD], by simp [hSA], by simp [hSE], by simp [hV], by simp [hT],
      fun j hj => absurd hj (Nat.not_lt_zero _), fun y _ => rfl, fun _ _ _ _ _ => rfl, rfl⟩
  · intro k hk τ hI
    rw [hQ] at hk
    exact decB_step aPD aPA aPE pt σ1 h12 h13 h23 hCc hC2 hM3 hOff hTop hK5 hMw hpw hSw hA k hk τ hI
  · intro τ c hc hI
    rw [hQ] at hc hI ⊢
    exact ⟨by omega, hI.setJ q⟩

/-- Constants and accumulators before the decode loop. -/
def setupC : Cm :=
  .seq (.asg rCc (.bin .add (.bin .mul (.k (2 ^ 26)) (.r rD)) (.k 1)))
  (.seq (.asg rC2 (.bin .mul (.r rCc) (.r rCc))) (.seq (.asg rM3 (.bin .mul (.r rCc) (.r rC2)))
  (.seq (.asg rOff (.bin .mul (.k (2 ^ 25)) (.r rD)))
  (.seq (.asg rTop (.bin .add (.r rOff) (.bin .mul (.k (2 ^ 20)) (.r rD))))
  (.seq (.asg rK5 (.bin .mul (.k 620000) (.r rD))) (.seq (.asg rCur (.r rPat))
  (.seq (.asg rSD (.k 0)) (.seq (.asg rSA (.k 0)) (.seq (.asg rSE (.k 0))
  (.seq (.asg rVal (.k 1)) (.asg rTab (.k 1))))))))))))

/-- Decode a pattern index into its digit arrays, digit sums and the `Valid` and `TabOK` bits. -/
def decC (aPD aPA aPE : ℕ) : Cm := .seq setupC (.rep rJ rQ (decB aPD aPA aPE))

/-- The result of the decode. -/
structure DecOut {q d : ℕ} (aPD aPA aPE : ℕ) (pt : Pat q d) (σ τ : St) : Prop where
  sd : τ.reg rSD = ∑ j : Fin q, (pt j).1.val
  sa : τ.reg rSA = ∑ j : Fin q, (pt j).2.1.val
  se : τ.reg rSE = ∑ j : Fin q, (pt j).2.2.val
  val : τ.reg rVal = if Valid pt then 1 else 0
  tab : τ.reg rTab = if TabOK pt then 1 else 0
  arr : ∀ j : Fin q, τ.arr aPD j = (pt j).1.val ∧ τ.arr aPA j = (pt j).2.1.val ∧ τ.arr aPE j = (pt j).2.2.val
  cc : τ.reg rCc = Cc d
  c2 : τ.reg rC2 = Cc d * Cc d
  m3 : τ.reg rM3 = M3 d
  off : τ.reg rOff = 2 ^ 25 * d
  top : τ.reg rTop = 2 ^ 25 * d + 2 ^ 20 * d
  k5 : τ.reg rK5 = 620000 * d
  frame : ∀ y, (y < 704 ∨ 720 < y) → τ.reg y = σ.reg y
  oth : ∀ b i, b ≠ aPD → b ≠ aPA → b ≠ aPE → τ.arr b i = σ.arr b i
  pos : τ.pos = σ.pos

theorem sum_Fin_eq {q : ℕ} (f : ℕ → ℕ) (g : Fin q → ℕ) (h : ∀ j : Fin q, f j.val = g j) :
    ∑ j ∈ range q, f j = ∑ j : Fin q, g j := by
  rw [Finset.sum_range]; exact sum_congr rfl fun j _ => h j

set_option maxHeartbeats 2000000 in
theorem decC_run {E : Env} {q d : ℕ} (aPD aPA aPE : ℕ) (pt : Pat q d) (σ : St)
    (h12 : aPD ≠ aPA) (h13 : aPD ≠ aPE) (h23 : aPA ≠ aPE)
    (hQ : σ.reg rQ = q) (hD : σ.reg rD = d) (hP : σ.reg rPat = (Det.ePat q d pt).val)
    (hMw : M3 d < 2 ^ E.w) (hpw : (Det.ePat q d pt).val < 2 ^ E.w)
    (hSw : q * Cc d + 2 ^ 25 * d + 2 ^ 20 * d + 620000 * d + 2 * Cc d < 2 ^ E.w) (hA : E.A * q ≤ 2 ^ (E.w - 1))
    (hw : 30 ≤ E.w) :
    Runs E (decC aPD aPA aPE) σ fun τ c => c ≤ q * 203 + 400 ∧ DecOut aPD aPA aPE pt σ τ := by
  have h30 : (2 : ℕ) ^ 30 ≤ 2 ^ E.w := Nat.pow_le_pow_right (by norm_num) hw
  have hC2w : Cc d * Cc d < 2 ^ E.w := lt_of_le_of_lt (Nat.le_mul_of_pos_left _ (Cc_pos d)) hMw
  have hCw : Cc d < 2 ^ E.w := lt_of_le_of_lt (Nat.le_mul_of_pos_left _ (Cc_pos d)) hC2w
  have hqw : q < 2 ^ E.w := lt_of_le_of_lt (Nat.le_mul_of_pos_right _ (Cc_pos d)) (by omega)
  have hdw : d < 2 ^ E.w := lt_of_le_of_lt (by unfold Cc; omega) hCw
  have eCc : 2 ^ 26 * d + 1 = Cc d := rfl
  unfold decC setupC
  refine runs_seq ?_
  refine runs_asg_seq (by okt [hD]; omega) ?_
  okt [hD, eCc]
  refine runs_asg_seq (by okt [hD, eCc]; omega) ?_
  okt [hD, eCc]
  refine runs_asg_seq (by okt [hD, eCc]; exact ⟨hCw, hC2w, hMw⟩) ?_
  okt [hD, eCc]
  refine runs_asg_seq (by okt [hD, eCc]; omega) ?_
  okt [hD, eCc]
  refine runs_asg_seq (by okt [hD, eCc]; omega) ?_
  okt [hD, eCc]
  refine runs_asg_seq (by okt [hD, eCc]; omega) ?_
  okt [hD, eCc]
  refine runs_asg_seq (by okt [hP]; omega) ?_
  okt [hD, eCc, hP]
  refine runs_asg_seq (by okt []; omega) ?_
  refine runs_asg_seq (by okt []; omega) ?_
  refine runs_asg_seq (by okt []; omega) ?_
  refine runs_asg_seq (by okt []; omega) ?_
  refine runs_asg (by okt []; omega) ?_
  okt [hD, eCc, hP]
  refine (decLoop_run aPD aPA aPE pt _ h12 h13 h23 (by simp [hQ]) (by simp) (by simp) (by simp [M3]) (by simp)
    (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) hMw hpw hSw hA).mono ?_
  intro τ c ⟨hc, hI⟩
  have k1 := cc_lt_pow 27 (2 ^ 26) (by norm_num); have k2 := cc_lt_pow 26 (2 ^ 25) (by norm_num)
  have k3 := cc_lt_pow 21 (2 ^ 20) (by norm_num); have k4 := cc_lt_pow 20 620000 (by norm_num)
  obtain ⟨_, hsd, hsa, hse, hval, htab, harr, hfr, hoth, hpos⟩ := hI
  refine ⟨by simp only [ecost_r, ecost_k, ecost_bin, cc_zero, cc_one]; omega, ?_⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hsd]; exact sum_Fin_eq _ _ (Dn_fin pt)
  · rw [hsa]; exact sum_Fin_eq _ _ (An_fin pt)
  · rw [hse]; exact sum_Fin_eq _ _ (En_fin pt)
  · rw [hval]; exact if_congr (valid_iff pt).symm rfl rfl
  · rw [htab]; exact if_congr (tabok_iff pt).symm rfl rfl
  · intro j
    obtain ⟨a1, a2, a3⟩ := harr j.val j.isLt
    exact ⟨by rw [a1, Dn_fin], by rw [a2, An_fin], by rw [a3, En_fin]⟩
  · rw [hfr _ (by simp [decW])]; simp
  · rw [hfr _ (by simp [decW])]; simp
  · rw [hfr _ (by simp [decW])]; simp [M3]
  · rw [hfr _ (by simp [decW])]; simp
  · rw [hfr _ (by simp [decW])]; simp
  · rw [hfr _ (by simp [decW])]; simp
  · intro y hy
    rw [hfr y (by simp only [decW, List.mem_cons, List.not_mem_nil, or_false]; omega)]
    simp only [St.set_reg]
    split_ifs <;> omega
  · intro b i h1 h2 h3; rw [hoth b i h1 h2 h3]; simp
  · rw [hpos]; simp

end SS.Fast.Impl.HL

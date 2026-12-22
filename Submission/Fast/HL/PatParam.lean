import Submission.Fast.HL.PatPar

/-!
# Per-pattern parameters on the machine

`parB` computes `aQ`, `bQ`, the `Samp` bit and `eB` from the digit sums; `bzC` computes `Bz = 2^eB` and
`Hc P Bz`; `rzC` computes `eR` and `Rz` per block. All in natural numbers (registers 721–733).
-/
open Finset SS.Fast.Checksum SS.Fast.Det
namespace SS.Fast.Impl.HL
section ParMath
variable {q d : ℕ} (s : ℕ) (pt : Pat q d)

def sDn : ℕ := ∑ j : Fin q, (pt j).1.val
def sAn : ℕ := ∑ j : Fin q, (pt j).2.1.val
def sEn : ℕ := ∑ j : Fin q, (pt j).2.2.val

theorem TD_eq : TD pt = (sDn pt : ℤ) - q * (2 ^ 25 * d) := by
  unfold TD SD dec off sDn; rw [sum_sub_distrib]; simp
theorem TA_eq : TA pt = (sAn pt : ℤ) - q * (2 ^ 25 * d) := by
  unfold TA SA dec off sAn; rw [sum_sub_distrib]; simp
theorem TE_eq : TE pt = (sEn pt : ℤ) - q * (2 ^ 25 * d) := by
  unfold TE SE dec off sEn; rw [sum_sub_distrib]; simp

theorem Wz_eq : Wz pt = 2 * (sDn pt : ℤ) - sAn pt - sEn pt := by
  unfold Wz; rw [TD_eq, TA_eq, TE_eq]; ring
theorem Uz_eq : Uz pt = (sAn pt : ℤ) + sEn pt - sDn pt - q * (2 ^ 25 * d) := by
  unfold Uz; rw [TD_eq, TA_eq, TE_eq]; ring

theorem aQ_cond : 100000 * Wz pt ≤ 45956 * 2 ^ 20 * (nn (q := q) (d := d) s : ℤ) ↔
    200000 * sDn pt ≤ 45956 * 2 ^ 20 * nn (q := q) (d := d) s + 100000 * (sAn pt + sEn pt) := by
  rw [Wz_eq]; omega

theorem aQ_eq : aQ s pt = if 200000 * sDn pt ≤ 45956 * 2 ^ 20 * nn (q := q) (d := d) s + 100000 * (sAn pt + sEn pt)
    then 1 else 45956 * 2 ^ 20 * nn (q := q) (d := d) s := by
  unfold aQ; exact if_congr (aQ_cond s pt) rfl rfl

theorem bQ_eq : bQ s pt = if 200000 * sDn pt ≤ 45956 * 2 ^ 20 * nn (q := q) (d := d) s + 100000 * (sAn pt + sEn pt)
    then 1 else 100000 * (2 * sDn pt - (sAn pt + sEn pt)) := by
  unfold bQ
  refine if_congr (aQ_cond s pt) rfl ?_
  rw [Wz_eq]; congr 1; omega

theorem samp_nat : Samp s pt ↔ 100000 * aQ s pt * (sAn pt + sEn pt) <
    2822 * 2 ^ 20 * nn (q := q) (d := d) s * bQ s pt + 100000 * aQ s pt * (sDn pt + q * (2 ^ 25 * d)) := by
  rw [samp_iff, Uz_eq]
  constructor
  · intro h
    have : ((100000 * aQ s pt * (sAn pt + sEn pt) : ℕ) : ℤ) < ((2822 * 2 ^ 20 * nn (q := q) (d := d) s * bQ s pt +
      100000 * aQ s pt * (sDn pt + q * (2 ^ 25 * d)) : ℕ) : ℤ) := by push_cast; linarith
    exact_mod_cast this
  · intro h
    have : ((100000 * aQ s pt * (sAn pt + sEn pt) : ℕ) : ℤ) < ((2822 * 2 ^ 20 * nn (q := q) (d := d) s * bQ s pt +
      100000 * aQ s pt * (sDn pt + q * (2 ^ 25 * d)) : ℕ) : ℤ) := by exact_mod_cast h
    push_cast at this; linarith

theorem cdiv_toNat (x1 x2 y : ℕ) (hy : 0 < y) :
    (cdiv ((x1 : ℤ) - x2) y).toNat = if x2 < x1 then (x1 - x2 + y - 1) / y else 0 := by
  unfold cdiv
  split_ifs with h
  · have e : ((x1 : ℤ) - x2 + y - 1) = ((x1 - x2 + y - 1 : ℕ) : ℤ) := by omega
    rw [e, ← Int.natCast_div, Int.toNat_natCast]
  · have : ((x1 : ℤ) - x2 + y - 1) / y < 1 := by
      rw [Int.ediv_lt_iff_lt_mul (by omega)]; omega
    omega

theorem eB_nat : eB s pt =
    if 100000 * aQ s pt * sAn pt < 2822 * nn (q := q) (d := d) s * bQ s pt * 2 ^ 20 + 100000 * aQ s pt * sDn pt then
      (2822 * nn (q := q) (d := d) s * bQ s pt * 2 ^ 20 + 100000 * aQ s pt * sDn pt - 100000 * aQ s pt * sAn pt +
        100000 * bQ s pt * 2 ^ 20 - 1) / (100000 * bQ s pt * 2 ^ 20) else 0 := by
  rw [eB_eq]; unfold eBz
  have hb := bQ_pos s pt
  have e : 2822 * (nn (q := q) (d := d) s : ℤ) * bQ s pt * 2 ^ 20 + 100000 * aQ s pt * (TD pt - TA pt) =
      ((2822 * nn (q := q) (d := d) s * bQ s pt * 2 ^ 20 + 100000 * aQ s pt * sDn pt : ℕ) : ℤ) -
        ((100000 * aQ s pt * sAn pt : ℕ) : ℤ) := by
    rw [TD_eq, TA_eq]; push_cast; ring
  rw [e, cdiv_toNat _ _ _ (by positivity)]

theorem eR_nat (j : Fin q) : eR s pt j =
    min (if aQ s pt * (2 ^ 25 * d) < aQ s pt * (pt j).1.val + 2 * d * bQ s pt then
      (aQ s pt * (pt j).1.val + 2 * d * bQ s pt - aQ s pt * (2 ^ 25 * d) + bQ s pt * 2 ^ 20 - 1) / (bQ s pt * 2 ^ 20)
      else 0) (2 * d) := by
  rw [eR_eq]; unfold eRz
  have hb := bQ_pos s pt
  have e : (aQ s pt : ℤ) * SD pt j + 2 * d * bQ s pt =
      ((aQ s pt * (pt j).1.val + 2 * d * bQ s pt : ℕ) : ℤ) - ((aQ s pt * (2 ^ 25 * d) : ℕ) : ℤ) := by
    unfold SD dec off; push_cast; ring
  rw [e, cdiv_toNat _ _ _ (by positivity)]


instance : Decidable (Samp s pt) := decidable_of_iff _ (samp_nat s pt).symm

theorem sum_fin_le {q : ℕ} (f : Fin q → ℕ) (M : ℕ) (h : ∀ j, f j < M) : ∑ j, f j ≤ q * M := by
  have := sum_le_sum (s := univ) fun j _ => (h j).le
  simpa using this

theorem sDn_le : sDn pt ≤ q * Cc d := sum_fin_le _ _ fun j => (pt j).1.isLt
theorem sAn_le : sAn pt ≤ q * Cc d := sum_fin_le _ _ fun j => (pt j).2.1.isLt
theorem sEn_le : sEn pt ≤ q * Cc d := sum_fin_le _ _ fun j => (pt j).2.2.isLt

theorem aQ_le : aQ s pt ≤ 2 ^ 36 * nn (q := q) (d := d) s + 1 := by
  rw [aQ_eq]; split_ifs <;> omega

theorem bQ_le : bQ s pt ≤ 2 ^ 18 * (q * Cc d) + 1 := by
  rw [bQ_eq]; have := sDn_le pt; split_ifs <;> omega

end ParMath

/-! ## The parameter program -/

def parB : Cm :=
  .seq (.asg rT (.bin .mul (.k 200000) (.r rSD)))
  (.seq (.asg rT2 (.bin .add (.bin .mul (.k (45956 * 2 ^ 20)) (.r rNn)) (.bin .mul (.k 100000) (.bin .add (.r rSA) (.r rSE)))))
  (.seq (.ite (.r rT2) (.r rT) (.asg rAQ (.bin .mul (.k (45956 * 2 ^ 20)) (.r rNn))) (.asg rAQ (.k 1)))
  (.seq (.ite (.r rT2) (.r rT) (.asg rBQ (.bin .mul (.k 100000) (.bin .sub (.bin .mul (.k 2) (.r rSD))
      (.bin .add (.r rSA) (.r rSE))))) (.asg rBQ (.k 1)))
  (.seq (.asg rSmp (.k 0))
  (.seq (.ite (.bin .mul (.bin .mul (.k 100000) (.r rAQ)) (.bin .add (.r rSA) (.r rSE)))
      (.bin .add (.bin .mul (.bin .mul (.k (2822 * 2 ^ 20)) (.r rNn)) (.r rBQ))
        (.bin .mul (.bin .mul (.k 100000) (.r rAQ)) (.bin .add (.r rSD) (.bin .mul (.r rQ) (.r rOff)))))
      (.asg rSmp (.k 1)) .skip)
  (.seq (.asg rT (.bin .add (.bin .mul (.bin .mul (.k (2822 * 2 ^ 20)) (.r rNn)) (.r rBQ))
      (.bin .mul (.bin .mul (.k 100000) (.r rAQ)) (.r rSD))))
  (.seq (.asg rT2 (.bin .mul (.bin .mul (.k 100000) (.r rAQ)) (.r rSA)))
  (.seq (.asg rT3 (.bin .mul (.bin .mul (.k 100000) (.r rBQ)) (.k (2 ^ 20))))
  (.seq (.asg rEB (.k 0))
  (.seq (.ite (.r rT2) (.r rT) (.asg rEB (.bin .div (.bin .sub (.bin .add (.bin .sub (.r rT) (.r rT2)) (.r rT3)) (.k 1))
      (.r rT3))) .skip)
    .skip))))))))))

syntax "okth" "[" Lean.Parser.Tactic.simpLemma,* "]" ident : tactic
macro_rules
  | `(tactic| okth [$ts,*] $h:ident) => `(tactic| (simp only [okE_r, okE_k, okE_add, okE_sub, okE_mul, okE_div, okE_rem,
      okE_shl, okE_ld, evn_r, evn_k, evn_add, evn_sub, evn_mul, evn_div, evn_rem, evn_shl, evn_ld, St.set_reg,
      St.setA_reg, St.setA_arr, St.set_arr, reduceIte, Nat.reduceEqDiff, true_and, and_true, $ts,*] at $h:ident ⊢))

theorem bQ_pos {q d : ℕ} (s : ℕ) (pt : Pat q d) : 1 ≤ bQ s pt := by
  rw [bQ_eq]; split_ifs with h <;> omega

macro "bnd" : tactic => `(tactic| first | omega | ((try constructorm* _ ∧ _) <;> (first | omega | linarith)))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
theorem parB_run {E : Env} {q d : ℕ} (s : ℕ) (pt : Pat q d) (σ : St)
    (hQ : σ.reg rQ = q) (hNn : σ.reg rNn = nn (q := q) (d := d) s) (hOff : σ.reg rOff = 2 ^ 25 * d)
    (hSD : σ.reg rSD = sDn pt) (hSA : σ.reg rSA = sAn pt) (hSE : σ.reg rSE = sEn pt)
    (hB : 2 ^ 60 * ((nn (q := q) (d := d) s + 1) * (q * Cc d + 1)) < 2 ^ E.w) (hdw : 2 ^ 25 * d < 2 ^ E.w)
    (hw : 37 ≤ E.w) :
    Runs E parB σ fun τ c => c ≤ 1000 ∧ τ.reg rAQ = aQ s pt ∧ τ.reg rBQ = bQ s pt ∧
      τ.reg rSmp = (if Samp s pt then 1 else 0) ∧ τ.reg rEB = eB s pt := by
  have h37 : (2 : ℕ) ^ 37 ≤ 2 ^ E.w := Nat.pow_le_pow_right (by norm_num) hw
  have hsD := sDn_le pt; have hsA := sAn_le pt; have hsE := sEn_le pt
  have hAQ := aQ_le s pt; have hBQ := bQ_le s pt; have hBQ1 := bQ_pos s pt
  have hqo' : q * (2 ^ 25 * d) ≤ q * Cc d := Nat.mul_le_mul_left _ (by unfold Cc; omega)
  have hqG' : q ≤ q * Cc d := Nat.le_mul_of_pos_right _ (Cc_pos d)
  have hAQv' := aQ_eq s pt; have hBQv' := bQ_eq s pt
  generalize hN : nn (q := q) (d := d) s = N at hNn hB hAQ hAQv' hBQv'
  generalize hG : q * Cc d = G at hB hsD hsA hsE hBQ hqo' hqG'
  have hNG : N + 1 ≤ (N + 1) * (G + 1) := Nat.le_mul_of_pos_right _ (by omega)
  have hGN : G + 1 ≤ (N + 1) * (G + 1) := Nat.le_mul_of_pos_left _ (by omega)
  have hqo := hqo'; have hqG := hqG'
  have hAQv : (if 45956 * 2 ^ 20 * N + 100000 * (sAn pt + sEn pt) < 200000 * sDn pt then 45956 * 2 ^ 20 * N else 1) =
      aQ s pt := by rw [hAQv']; split_ifs <;> first | rfl | omega
  have hBQv : (if 45956 * 2 ^ 20 * N + 100000 * (sAn pt + sEn pt) < 200000 * sDn pt then
      100000 * (2 * sDn pt - (sAn pt + sEn pt)) else 1) = bQ s pt := by rw [hBQv']; split_ifs <;> first | rfl | omega
  clear hAQv' hBQv' hqo' hqG'
  have m1 := Nat.mul_le_mul hAQ (add_le_add hsA hsE)
  have m2 := Nat.mul_le_mul (le_refl N) hBQ
  have m3 := Nat.mul_le_mul hAQ (add_le_add hsD hqo)
  have m4 := Nat.mul_le_mul hAQ hsD
  have m5 := Nat.mul_le_mul hAQ hsA
  have hNG2 : N * G ≤ (N + 1) * (G + 1) := Nat.mul_le_mul (by omega) (by omega)
  generalize hX : (N + 1) * (G + 1) = X at hB hNG hGN hNG2
  unfold parB
  refine runs_asg_seq (by okt [hSD]; bnd) ?_
  okt [hSD]
  refine runs_asg_seq (by okt [hNn, hSA, hSE]; bnd) ?_
  okt [hNn, hSA, hSE]
  refine runs_ite2A_seq (by okt []; bnd) (by okt []; bnd) (fun _ => by okt [hNn]; bnd) (fun _ => by okt []; bnd) ?_
  okt [hNn, hSD, hSA, hSE, hQ, hOff, hAQv, hBQv]
  refine runs_ite2A_seq (by okt [hNn, hSD, hSA, hSE, hQ, hOff, hAQv, hBQv]; bnd) (by okt [hNn, hSD, hSA, hSE, hQ, hOff, hAQv, hBQv]; bnd) (fun h => by okth [hNn, hSD, hSA, hSE, hQ, hOff, hAQv, hBQv] h; bnd)
    (fun _ => by okt []; bnd) ?_
  okt [hNn, hSD, hSA, hSE, hQ, hOff, hAQv, hBQv]
  refine runs_asg_seq (by okt []; bnd) ?_
  refine runs_iteA_seq (by okt [hNn, hSD, hSA, hSE, hQ, hOff, hAQv, hBQv]; bnd) (by okt [hNn, hSD, hSA, hSE, hQ, hOff, hAQv, hBQv]; bnd) (fun _ => by okt []; bnd) ?_
  okt [hNn, hSD, hSA, hSE, hQ, hOff, hAQv, hBQv]
  refine runs_asg_seq (by okt [hNn, hSD, hSA, hSE, hQ, hOff, hAQv, hBQv]; bnd) ?_
  okt [hNn, hSD, hSA, hSE, hQ, hOff, hAQv, hBQv]
  refine runs_asg_seq (by okt [hNn, hSD, hSA, hSE, hQ, hOff, hAQv, hBQv]; bnd) ?_
  okt [hNn, hSD, hSA, hSE, hQ, hOff, hAQv, hBQv]
  refine runs_asg_seq (by okt [hNn, hSD, hSA, hSE, hQ, hOff, hAQv, hBQv]; bnd) ?_
  okt [hNn, hSD, hSA, hSE, hQ, hOff, hAQv, hBQv]
  refine runs_asg_seq (by okt []; bnd) ?_
  refine runs_iteA_seq (by okt [hNn, hSD, hSA, hSE, hQ, hOff, hAQv, hBQv]; bnd) (by okt [hNn, hSD, hSA, hSE, hQ, hOff, hAQv, hBQv]; bnd) (fun h => by
    okth [hNn, hSD, hSA, hSE, hQ, hOff, hAQv, hBQv] h
    have := Nat.sub_le (2822 * 2 ^ 20 * N * bQ s pt + 100000 * aQ s pt * sDn pt) (100000 * aQ s pt * sAn pt)
    bnd) ?_
  okt [hNn, hSD, hSA, hSE, hQ, hOff, hAQv, hBQv]
  refine runs_skip ?_
  have k1 := cc_lt_pow 18 200000 (by norm_num)
  have k2 := cc_lt_pow 36 (45956 * 2 ^ 20) (by norm_num)
  have k3 := cc_lt_pow 17 100000 (by norm_num)
  have k4 := cc_lt_pow 32 (2822 * 2 ^ 20) (by norm_num)
  have k5 := cc_lt_pow 21 (2 ^ 20) (by norm_num)
  have k6 := cc_lt_pow 2 2 (by norm_num)
  have k7 := cc_lt_pow 0 0 (by norm_num)
  have k8 := cc_lt_pow 1 1 (by norm_num)
  intro c0 hc0 c1 hc1 c2 hc2 c3 hc3
  simp only [ecost] at hc0 hc1 hc2 hc3 ⊢
  refine ⟨by omega, ?_⟩
  simp only [St.set_reg, reduceIte, Nat.reduceEqDiff]
  refine ⟨trivial, trivial, ?_, ?_⟩
  · have hs := samp_nat s pt
    rw [hN] at hs
    by_cases hc : Samp s pt
    · rw [if_pos hc, if_pos (hs.1 hc)]
    · rw [if_neg hc, if_neg (fun h => hc (hs.2 h))]
  · have e1 : 2822 * N * bQ s pt * 2 ^ 20 = 2822 * 2 ^ 20 * N * bQ s pt := by ring
    rw [eB_nat, hN, e1]

/-! ## `Bz` and `Hc` -/

/-- `Bz = 2^eB` into `rBz`, `Hc P Bz = ⌈P / Bz⌉` into `rHc`; `P` is in register 514 (`fP`). -/
def bzC : Cm :=
  .seq (.asg rBz (.bin .shl (.k 1) (.r rEB)))
    (.asg rHc (.bin .div (.bin .sub (.bin .add (.r 514) (.r rBz)) (.k 1)) (.r rBz)))

theorem bzC_run {E : Env} {q d : ℕ} (s : ℕ) (pt : Pat q d) (P : ℕ) (σ : St)
    (hE : σ.reg rEB = eB s pt) (hP : σ.reg 514 = P) (hBw : P + 2 ^ eB s pt < 2 ^ E.w) :
    Runs E bzC σ fun τ c => c ≤ 20 ∧ τ.reg rBz = Bz s pt ∧ τ.reg rHc = Hc P (Bz s pt) ∧
      (∀ y, y ≠ rBz → y ≠ rHc → τ.reg y = σ.reg y) ∧ τ.arr = σ.arr ∧ τ.pos = σ.pos := by
  have h1 : 1 ≤ 2 ^ eB s pt := Nat.one_le_two_pow
  have h2 : eB s pt < 2 ^ eB s pt := Nat.lt_two_pow_self
  unfold bzC
  refine runs_asg_seq (by okt [hE]; omega) ?_
  refine runs_asg (by okt [hE, hP]; omega) ?_
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [ecost_r, ecost_k, ecost_bin]
    have : cc 1 ≤ 3 := cc_lt_pow 1 1 (by norm_num)
    omega
  · simp [Bz, hE]
  · simp [Bz, Hc, hE, hP]
  · intro y h1 h2; simp [St.set_reg, h1, h2]
  · simp
  · simp

/-! ## `eR` and `Rz` per block -/

/-- Block `rJ`: `eR` into `aER[j]` and `Rz = 2^eR` into `aRZ[j]`, from the digit `D_j` in `aPD[j]`. -/
def rzB (aPD aER aRZ : ℕ) : Cm :=
  .seq (.asg rDv (.ld aPD (.r rJ)))
  (.seq (.asg rT (.bin .add (.bin .mul (.r rAQ) (.r rDv)) (.bin .mul (.bin .mul (.k 2) (.r rD)) (.r rBQ))))
  (.seq (.asg rT2 (.bin .mul (.r rAQ) (.r rOff)))
  (.seq (.asg rT3 (.bin .mul (.r rBQ) (.k (2 ^ 20))))
  (.seq (.asg rK (.k 0))
  (.seq (.ite (.r rT2) (.r rT) (.asg rK (.bin .div (.bin .sub (.bin .add (.bin .sub (.r rT) (.r rT2)) (.r rT3)) (.k 1))
      (.r rT3))) .skip)
  (.seq (.ite (.bin .mul (.k 2) (.r rD)) (.r rK) (.asg rK (.bin .mul (.k 2) (.r rD))) .skip)
  (.seq (.sto aER (.r rJ) (.r rK))
  (.seq (.sto aRZ (.r rJ) (.bin .shl (.k 1) (.r rK)))
    .skip))))))))

def rzC (aPD aER aRZ : ℕ) : Cm := .rep rJ rQ (rzB aPD aER aRZ)

def rzW : List ℕ := [rJ, rDv, rT, rT2, rT3, rK]

def RzI {q d : ℕ} (aER aRZ s : ℕ) (pt : Pat q d) (σ0 : St) (k : ℕ) (τ : St) : Prop :=
  (∀ j : Fin q, j.val < k → τ.arr aER j = eR s pt j ∧ τ.arr aRZ j = Rz s pt j) ∧
  (∀ y, y ∉ rzW → τ.reg y = σ0.reg y) ∧
  (∀ b i, b ≠ aER → b ≠ aRZ → τ.arr b i = σ0.arr b i) ∧ τ.pos = σ0.pos

theorem cdiv_lt (x y z W : ℕ) (h : x + z < W) : (x - y + z - 1) / z < W := by
  have := Nat.div_le_self (x - y + z - 1) z; omega

theorem eR_le {q d : ℕ} (s : ℕ) (pt : Pat q d) (j : Fin q) : eR s pt j ≤ 2 * d := by
  rw [eR_nat]; exact min_le_right _ _

theorem min_ite (a V : ℕ) : (if a < V then a else V) = min V a := by
  split_ifs with h <;> omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
theorem rzB_step {E : Env} {q d : ℕ} (aPD aER aRZ s : ℕ) (pt : Pat q d) (σ0 : St)
    (h12 : aPD ≠ aER) (h13 : aPD ≠ aRZ) (h23 : aER ≠ aRZ)
    (hD : σ0.reg rD = d) (hOff : σ0.reg rOff = 2 ^ 25 * d) (hAQ0 : σ0.reg rAQ = aQ s pt)
    (hBQ0 : σ0.reg rBQ = bQ s pt) (hPD : ∀ j : Fin q, σ0.arr aPD j = (pt j).1.val)
    (hB : 2 ^ 60 * ((nn (q := q) (d := d) s + 1) * (q * Cc d + 1)) < 2 ^ E.w) (h2d : 2 * d < E.w)
    (hA : E.A * q ≤ 2 ^ (E.w - 1)) (hw : 37 ≤ E.w)
    (k : ℕ) (hk : k < q) (τ : St) (hI : RzI aER aRZ s pt σ0 k τ) :
    Runs E (rzB aPD aER aRZ) (τ.set rJ k) fun τ' c => c ≤ 400 ∧ RzI aER aRZ s pt σ0 (k + 1) τ' := by
  obtain ⟨harr, hfr, hoth, hpos⟩ := hI
  have eD : τ.reg rD = d := by rw [hfr rD (by simp [rzW])]; exact hD
  have eOff : τ.reg rOff = 2 ^ 25 * d := by rw [hfr rOff (by simp [rzW])]; exact hOff
  have eAQ : τ.reg rAQ = aQ s pt := by rw [hfr rAQ (by simp [rzW])]; exact hAQ0
  have eBQ : τ.reg rBQ = bQ s pt := by rw [hfr rBQ (by simp [rzW])]; exact hBQ0
  have eDig : τ.arr aPD k = (pt ⟨k, hk⟩).1.val := by rw [hoth aPD k h12 h13]; exact hPD ⟨k, hk⟩
  have h37 : (2 : ℕ) ^ 37 ≤ 2 ^ E.w := Nat.pow_le_pow_right (by norm_num) hw
  have h2dw : 2 ^ (2 * d) < 2 ^ E.w := Nat.pow_lt_pow_right (by norm_num) h2d
  have hdl : 2 * d < 2 ^ (2 * d) := Nat.lt_two_pow_self
  have hAQ := aQ_le s pt; have hBQ := bQ_le s pt; have hBQ1 := bQ_pos s pt
  have hDl : (pt ⟨k, hk⟩).1.val < Cc d := (pt ⟨k, hk⟩).1.isLt
  have hCG : Cc d ≤ q * Cc d := Nat.le_mul_of_pos_left _ (by omega)
  have hqG : q ≤ q * Cc d := Nat.le_mul_of_pos_right _ (Cc_pos d)
  have hdN : d ≤ nn (q := q) (d := d) s := by
    unfold nn; have : d ≤ q * d := Nat.le_mul_of_pos_left _ (by omega); omega
  have hdC : 2 ^ 25 * d ≤ Cc d := by unfold Cc; omega
  have hkq : E.A * (k + 1) ≤ 2 ^ (E.w - 1) := le_trans (Nat.mul_le_mul_left _ (by omega)) hA
  generalize hN : nn (q := q) (d := d) s = N at hB hAQ hdN
  generalize hG : q * Cc d = G at hB hBQ hCG hqG
  generalize hDv : (pt ⟨k, hk⟩).1.val = Dv at eDig hDl
  have hNG : N + 1 ≤ (N + 1) * (G + 1) := Nat.le_mul_of_pos_right _ (by omega)
  have hGN : G + 1 ≤ (N + 1) * (G + 1) := Nat.le_mul_of_pos_left _ (by omega)
  have hNG2 : N * G ≤ (N + 1) * (G + 1) := Nat.mul_le_mul (by omega) (by omega)
  have m1 := Nat.mul_le_mul hAQ (show Dv ≤ G by omega)
  have m2 := Nat.mul_le_mul hdN hBQ
  have m3 := Nat.mul_le_mul hAQ (show 2 ^ 25 * d ≤ G by omega)
  generalize hX : (N + 1) * (G + 1) = X at hB hNG hGN hNG2
  have hkw : k < 2 ^ E.w := by bnd
  have hT : aQ s pt * Dv + 2 * d * bQ s pt + bQ s pt * 2 ^ 20 < 2 ^ E.w := by bnd
  unfold rzB
  refine runs_asg_seq (by okt [eDig, eD, eOff, eAQ, eBQ]; bnd) ?_
  okt [eDig, eD, eOff, eAQ, eBQ]
  refine runs_asg_seq (by okt [eDig, eD, eOff, eAQ, eBQ]; bnd) ?_
  okt [eDig, eD, eOff, eAQ, eBQ]
  refine runs_asg_seq (by okt [eDig, eD, eOff, eAQ, eBQ]; bnd) ?_
  okt [eDig, eD, eOff, eAQ, eBQ]
  refine runs_asg_seq (by okt [eDig, eD, eOff, eAQ, eBQ]; bnd) ?_
  okt [eDig, eD, eOff, eAQ, eBQ]
  refine runs_asg_seq (by okt []; bnd) ?_
  refine runs_iteA_seq (by okt [eDig, eD, eOff, eAQ, eBQ]; bnd) (by okt [eDig, eD, eOff, eAQ, eBQ]; bnd)
    (fun h => by
      okth [eDig, eD, eOff, eAQ, eBQ] h
      have := Nat.sub_le (aQ s pt * Dv + 2 * d * bQ s pt) (aQ s pt * (2 ^ 25 * d))
      bnd) ?_
  okt [eDig, eD, eOff, eAQ, eBQ]
  refine runs_iteA_seq (by okt [eDig, eD, eOff, eAQ, eBQ]; bnd)
    (by
      okt [eDig, eD, eOff, eAQ, eBQ]
      split_ifs
      · exact cdiv_lt _ _ _ _ hT
      · omega)
    (fun _ => by okt [eD]; omega) ?_
  okt [eDig, eD, eOff, eAQ, eBQ]
  have hKv := (eR_nat s pt ⟨k, hk⟩).symm
  rw [hDv, ← min_ite] at hKv
  rw [hKv]
  have hKl := eR_le s pt ⟨k, hk⟩
  have hKw : 2 ^ eR s pt ⟨k, hk⟩ ≤ 2 ^ (2 * d) := Nat.pow_le_pow_right (by norm_num) hKl
  refine runs_sto_seq (by okt []; omega) (by okt []; omega) (by okt []; omega) ?_
  okt []
  refine runs_sto_seq (by okt []; omega) (by okt []; omega) (by okt []; omega) ?_
  okt []
  refine runs_skip ?_
  have k2 := cc_lt_pow 2 2 (by norm_num); have k5 := cc_lt_pow 21 (2 ^ 20) (by norm_num)
  have k0 := cc_lt_pow 1 1 (by norm_num)
  intro c0 hc0 c1 hc1
  simp only [ecost, cc_zero] at hc0 hc1 ⊢
  refine ⟨by omega, ?_, ?_, ?_, ?_⟩
  · intro j hj
    by_cases hjk : j.val = k
    · have : j = ⟨k, hk⟩ := Fin.ext hjk
      subst this
      simp [St.setA_arr, St.set_arr, h23, Ne.symm h23, Rz]
    · obtain ⟨a1, a2⟩ := harr j (by omega)
      simp [St.setA_arr, St.set_arr, hjk, a1, a2]
  · intro y hy
    rw [← hfr y hy]
    simp only [rzW, List.mem_cons, List.not_mem_nil, or_false, not_or] at hy
    simp [St.set_reg, St.setA_reg, hy]
  · intro b i hb1 hb2
    simp [St.setA_arr, St.set_arr, hb1, hb2, hoth b i hb1 hb2]
  · simp [hpos]

theorem RzI.setJ {q d aER aRZ s : ℕ} {pt : Pat q d} {σ0 τ : St} {k : ℕ} (h : RzI aER aRZ s pt σ0 k τ) (v : ℕ) :
    RzI aER aRZ s pt σ0 k (τ.set rJ v) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨by simpa using h1, ?_, by simpa using h3, by simpa using h4⟩
  intro y hy
  have : y ≠ rJ := fun e => hy (by simp [e, rzW])
  simp [this, h2 y hy]

/-- The `eR`/`Rz` loop over the `q` blocks. -/
theorem rzC_run {E : Env} {q d : ℕ} (aPD aER aRZ s : ℕ) (pt : Pat q d) (σ : St)
    (h12 : aPD ≠ aER) (h13 : aPD ≠ aRZ) (h23 : aER ≠ aRZ)
    (hQ : σ.reg rQ = q) (hD : σ.reg rD = d) (hOff : σ.reg rOff = 2 ^ 25 * d) (hAQ : σ.reg rAQ = aQ s pt)
    (hBQ : σ.reg rBQ = bQ s pt) (hPD : ∀ j : Fin q, σ.arr aPD j = (pt j).1.val)
    (hB : 2 ^ 60 * ((nn (q := q) (d := d) s + 1) * (q * Cc d + 1)) < 2 ^ E.w) (h2d : 2 * d < E.w)
    (hA : E.A * q ≤ 2 ^ (E.w - 1)) (hw : 37 ≤ E.w) :
    Runs E (rzC aPD aER aRZ) σ fun τ c => c ≤ q * 403 + 3 ∧
      (∀ j : Fin q, τ.arr aER j = eR s pt j ∧ τ.arr aRZ j = Rz s pt j) ∧
      (∀ y, y ∉ rzW → τ.reg y = σ.reg y) ∧
      (∀ b i, b ≠ aER → b ≠ aRZ → τ.arr b i = σ.arr b i) ∧ τ.pos = σ.pos := by
  have hqw : q < 2 ^ E.w := by
    have h1 : q ≤ q * Cc d + 1 := by have := Nat.le_mul_of_pos_right q (Cc_pos d); omega
    have h2 : q * Cc d + 1 ≤ (nn (q := q) (d := d) s + 1) * (q * Cc d + 1) := Nat.le_mul_of_pos_left _ (by omega)
    omega
  refine runs_rep (by rw [hQ]; exact hqw) 400 (RzI aER aRZ s pt σ) ?_ ?_ ?_
  · exact ⟨fun j hj => absurd hj (Nat.not_lt_zero _), fun y _ => rfl, fun _ _ _ _ => rfl, rfl⟩
  · intro k hk τ hI
    rw [hQ] at hk
    exact rzB_step aPD aER aRZ s pt σ h12 h13 h23 hD hOff hAQ hBQ hPD hB h2d hA hw k hk τ hI
  · intro τ c hc hI
    rw [hQ] at hc hI ⊢
    obtain ⟨h1, h2, h3, h4⟩ := hI.setJ q
    exact ⟨by omega, fun j => h1 j j.isLt, h2, h3, h4⟩

end SS.Fast.Impl.HL

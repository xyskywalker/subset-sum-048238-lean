import Submission.Fast.HL.PatParam

/-!
# The block tests on the machine

`passC` scans the `d` coordinates of block `rPj` in table `rPr` of the pattern in `rPat`, sums the score
table over the labelled coordinates and sets `rPs` to the pass bit. `hiPassC` and `loPassC` instantiate it
for `hiPass` and `loPass` (via `hiPass_iff`, `loPass_iff`). Registers 740–769.
-/

open Finset SS.Fast.Checksum SS.Fast.Det SS.Fast.Filter SS.Fast.Score

namespace SS.Fast.Impl.HL

scoped notation "rI" => (740 : ℕ)
scoped notation "rPj" => (743 : ℕ)
scoped notation "rPr" => (744 : ℕ)
scoped notation "rM" => (745 : ℕ)
scoped notation "rJD" => (746 : ℕ)
scoped notation "rL0" => (747 : ℕ)
scoped notation "rQD" => (748 : ℕ)
scoped notation "rRmx" => (749 : ℕ)
scoped notation "rIx" => (750 : ℕ)
scoped notation "rCo" => (751 : ℕ)
scoped notation "rY" => (752 : ℕ)
scoped notation "rAr" => (753 : ℕ)
scoped notation "rNs" => (754 : ℕ)
scoped notation "rCn" => (755 : ℕ)
scoped notation "rLs" => (756 : ℕ)
scoped notation "rRs" => (757 : ℕ)
scoped notation "rPs" => (758 : ℕ)
scoped notation "rDg" => (759 : ℕ)
scoped notation "rH" => (760 : ℕ)
scoped notation "rLl" => (761 : ℕ)
scoped notation "rG" => (762 : ℕ)
scoped notation "rTh" => (763 : ℕ)

/-! ## Label codes and the natural block sums -/

section PM
variable {P : ℕ} [NeZero P]

/-- The code of a label in the label array: `0` for none, `θ.val + 1` for `some θ`. -/
def ocode : Option (ZMod P) → ℕ
  | none => 0
  | some θ => θ.val + 1

def gT (Tn : List ℕ) (N : ℕ) : Option (ZMod P) → ℕ
  | none => 0
  | some θ => Tn.getD ((N + (P - θ.val)) % P * 512 / P) 0

def gC : Option (ZMod P) → ℕ
  | none => 0
  | some _ => 1

theorem ocode_le (o : Option (ZMod P)) : ocode o ≤ P := by
  cases o with
  | none => simp [ocode]
  | some θ => have := θ.val_lt; simp [ocode]; omega

theorem gC_eq (o : Option (ZMod P)) : (if 0 < ocode o then 1 else 0) = gC o := by
  cases o <;> simp [ocode, gC]

theorem gT_eq (Tn : List ℕ) (N : ℕ) (o : Option (ZMod P)) :
    (if 0 < ocode o then 1 else 0) * Tn.getD ((N + (P - (ocode o - (if 0 < ocode o then 1 else 0)))) % P * 512 / P) 0
      = gT Tn N o := by
  cases o <;> simp [ocode, gT]

theorem gC_le (o : Option (ZMod P)) : gC o ≤ 1 := by cases o <;> simp [gC]

theorem gT_le (Tn : List ℕ) (hT : ∀ v ∈ Tn, v < 2 ^ 26) (N : ℕ) (o : Option (ZMod P)) : gT Tn N o ≤ 2 ^ 26 := by
  cases o with
  | none => simp [gT]
  | some θ =>
    simp only [gT, List.getD_eq_getElem?_getD]
    cases h : Tn[(N + (P - θ.val)) % P * 512 / P]? with
    | none => simp
    | some v => have := hT v (List.mem_of_getElem? h); simp; omega

theorem term_eq (Tn : List ℕ) (T : List ℤ) (hT : ∀ a < 512, T.getD a 0 = (Tn.getD a 0 : ℤ) - 2 ^ 24) (N : ℕ)
    (θ : ZMod P) : T.getD (arc 512 ((N : ZMod P) - θ) % 512) 0 = (gT Tn N (some θ) : ℤ) - 2 ^ 24 := by
  rw [Nat.mod_eq_of_lt (arc_lt 512 (by norm_num) _), hT _ (arc_lt 512 (by norm_num) _)]
  simp only [gT, arc, zsub_val]

theorem kF_eq' (a : ℕ) (h : a < 512) : kF.getD a 0 = (kFn.getD a 0 : ℤ) - 2 ^ 24 := by
  rw [kF_eq a h, List.getD_eq_getElem _ _ (by rw [kFn_len]; exact h)]

theorem kG_eq' (a : ℕ) (h : a < 512) : kG.getD a 0 = (kGn.getD a 0 : ℤ) - 2 ^ 24 := by
  rw [kG_eq a h, List.getD_eq_getElem _ _ (by rw [kGn_len]; exact h)]

theorem hiSum_nat {d : ℕ} (Nf : Fin d → ℕ) (y : Fin d → ZMod P) (hy : ∀ i, y i = (Nf i : ZMod P))
    (lab : Fin d → Option (ZMod P)) :
    hiSum y lab = ((∑ i, gT kFn (Nf i) (lab i) : ℕ) : ℤ) - 2 ^ 24 * ((∑ i, gC (lab i) : ℕ) : ℤ) := by
  unfold hiSum
  push_cast
  rw [mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [hy i]
  generalize lab i = o
  cases o with
  | none => simp [gT, gC]
  | some θ => dsimp only; rw [term_eq kFn kF kF_eq']; simp [gC]

theorem loSum_nat {d : ℕ} (Nf : Fin d → ℕ) (y : Fin d → ZMod P) (hy : ∀ i, y i = (Nf i : ZMod P))
    (lab : Fin d → Option (ZMod P)) :
    loSum y lab = ((∑ i, gT kGn (Nf i) (lab i) : ℕ) : ℤ) - 2 ^ 24 * ((∑ i, gC (lab i) : ℕ) : ℤ) := by
  unfold loSum
  push_cast
  rw [mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [hy i]
  generalize lab i = o
  cases o with
  | none => simp [gT, gC]
  | some θ => dsimp only; rw [term_eq kGn kG kG_eq']; simp [gC]

theorem pass_nat (a b dd D Ns Cn : ℕ) (S : ℤ) (hS : S = (D : ℤ) - 2 ^ 25 * dd) :
    (a * S - dd * b ≤ 256 * b * ((Ns : ℤ) - 2 ^ 24 * Cn)) ↔
      a * D + 2 ^ 32 * b * Cn ≤ 256 * b * Ns + a * (2 ^ 25 * dd) + dd * b := by
  subst hS
  constructor
  · intro h
    have : ((a * D + 2 ^ 32 * b * Cn : ℕ) : ℤ) ≤ ((256 * b * Ns + a * (2 ^ 25 * dd) + dd * b : ℕ) : ℤ) := by
      push_cast; linarith
    exact_mod_cast this
  · intro h
    have : ((a * D + 2 ^ 32 * b * Cn : ℕ) : ℤ) ≤ ((256 * b * Ns + a * (2 ^ 25 * dd) + dd * b : ℕ) : ℤ) := by
      exact_mod_cast h
    push_cast at this; linarith

/-- `hiPass` in natural numbers. -/
theorem hiPass_nat {q d s : ℕ} (b φ : Co q d s → ZMod P) (ω : LI q d → Option (ZMod P)) (pt : Pat q d)
    (j : Fin q) (r : Fin (Rmax d)) (h : ℕ) :
    hiPass b φ ω pt j r h ↔ aQ s pt * (pt j).2.1.val + 2 ^ 32 * bQ s pt * (∑ i, gC (ω (pt, r, j, i))) ≤
      256 * bQ s pt * (∑ i, gT kFn ((φ (.inl (j, i))).val + (h * Bz s pt) % P * (b (.inl (j, i))).val)
        (ω (pt, r, j, i))) + aQ s pt * (2 ^ 25 * d) + d * bQ s pt := by
  rw [hiPass_iff, hiSum_nat _ _ (fun i => hiArg _ _ _)]
  exact pass_nat _ _ _ _ _ _ _ (by simp [SA, dec, off])

/-- `loPass` in natural numbers. -/
theorem loPass_nat {q d s : ℕ} (b : Co q d s → ZMod P) (ω : LI q d → Option (ZMod P)) (pt : Pat q d)
    (j : Fin q) (r : Fin (Rmax d)) (l : ℕ) :
    loPass b ω pt j r l ↔ aQ s pt * (pt j).2.2.val + 2 ^ 32 * bQ s pt * (∑ i, gC (ω (pt, r, j, i))) ≤
      256 * bQ s pt * (∑ i, gT kGn ((P - l % P) * (b (.inl (j, i))).val) (ω (pt, r, j, i))) +
        aQ s pt * (2 ^ 25 * d) + d * bQ s pt := by
  rw [loPass_iff, loSum_nat _ _ (fun i => loArg _ _)]
  exact pass_nat _ _ _ _ _ _ _ (by simp [SE, dec, off])

end PM

/-! ## The coordinate loop -/

theorem runs_gen {E : Env} {s : Cm} {σ : St} {Q : St → ℕ → Prop} (h : ∀ σ', σ = σ' → Runs E s σ' Q) :
    Runs E s σ Q := h σ rfl

/-- Coordinate `rI` of the block: the label code, the table entry at the arc of `nE - θ`. -/
def passB (aOm aTab : ℕ) (nE : Ex) : Cm :=
  .seq (.asg rIx (.bin .add (.r rJD) (.r rI)))
  (.seq (.asg rCo (.ld aOm (.bin .add (.r rL0) (.r rI))))
  (.seq (.asg rG (.k 0))
  (.seq (.ite (.k 0) (.r rCo) (.asg rG (.k 1)) .skip)
  (.seq (.asg rTh (.bin .sub (.r rCo) (.r rG)))
  (.seq (.asg rY (.bin .rem (.bin .add nE (.bin .sub (.r 514) (.r rTh))) (.r 514)))
  (.seq (.asg rAr (.bin .div (.bin .mul (.r rY) (.k 512)) (.r 514)))
  (.seq (.asg rNs (.bin .add (.r rNs) (.bin .mul (.r rG) (.ld aTab (.r rAr)))))
  (.seq (.asg rCn (.bin .add (.r rCn) (.r rG)))
    .skip))))))))

def psW : List ℕ := [rI, rIx, rCo, rG, rTh, rY, rAr, rNs, rCn]

def PsI {P d : ℕ} (Tn : List ℕ) (Nf : Fin d → ℕ) (lab : Fin d → Option (ZMod P)) (σ0 : St) (k : ℕ)
    (τ : St) : Prop :=
  τ.reg rNs = (∑ i : Fin d, if i.val < k then gT Tn (Nf i) (lab i) else 0) ∧
  τ.reg rCn = (∑ i : Fin d, if i.val < k then gC (lab i) else 0) ∧
  (∀ y, y ∉ psW → τ.reg y = σ0.reg y) ∧ τ.arr = σ0.arr ∧ τ.pos = σ0.pos

theorem sum_lt_succ {d : ℕ} (f : Fin d → ℕ) (k : ℕ) (hk : k < d) :
    (∑ i : Fin d, if i.val < k + 1 then f i else 0) = (∑ i : Fin d, if i.val < k then f i else 0) + f ⟨k, hk⟩ := by
  have e : ∀ i : Fin d, (if i.val < k + 1 then f i else 0) =
      (if i.val < k then f i else 0) + (if i = ⟨k, hk⟩ then f i else 0) := by
    intro i
    by_cases h1 : i.val < k
    · have : i ≠ ⟨k, hk⟩ := fun e => by rw [e] at h1; exact lt_irrefl _ h1
      simp [h1, this, show i.val < k + 1 by omega]
    · by_cases h2 : i = ⟨k, hk⟩
      · subst h2; simp
      · have : i.val ≠ k := fun e => h2 (Fin.ext e)
        simp [h1, h2, show ¬ i.val < k + 1 by omega]
  rw [sum_congr rfl fun i _ => e i, sum_add_distrib, sum_ite_eq']; simp

theorem sum_lt_all {d : ℕ} (f : Fin d → ℕ) : (∑ i : Fin d, if i.val < d then f i else 0) = ∑ i, f i :=
  sum_congr rfl fun i _ => by simp [i.isLt]

theorem sum_lt_le {d : ℕ} (f : Fin d → ℕ) (B k : ℕ) (hf : ∀ i, f i ≤ B) (hk : k ≤ d) :
    (∑ i : Fin d, if i.val < k then f i else 0) ≤ k * B := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_lt_succ f k (by omega), Nat.succ_mul]
    have := ih (by omega); have := hf ⟨k, by omega⟩; omega

variable {P : ℕ} [NeZero P]

set_option maxHeartbeats 4000000 in
theorem passB_step {E : Env} {d : ℕ} (aOm aTab : ℕ) (nE : Ex) (Tn : List ℕ) (Nf : Fin d → ℕ)
    (lab : Fin d → Option (ZMod P)) (σ0 : St) (j L0 : ℕ)
    (hJD : σ0.reg rJD = j * d) (hL0 : σ0.reg rL0 = L0) (hPr : σ0.reg 514 = P)
    (hOm : ∀ i : Fin d, σ0.arr aOm (L0 + i.val) = ocode (lab i))
    (hLA : ∀ i : Fin d, L0 + i.val < 2 ^ E.w ∧ E.A * (L0 + i.val + 1) ≤ 2 ^ (E.w - 1))
    (hTab : ArrL aTab Tn σ0) (hTl : Tn.length = 512) (hTb : ∀ v ∈ Tn, v < 2 ^ 26)
    (hA512 : E.A * 512 ≤ 2 ^ (E.w - 1))
    (hNE : ∀ τ : St, τ.arr = σ0.arr → (∀ y, y ∉ psW → τ.reg y = σ0.reg y) → ∀ i : Fin d,
      τ.reg rIx = j * d + i.val → okE E τ nE ∧ evn τ nE = Nf i)
    (hNEc : ecost nE ≤ 40) (hNf : ∀ i, Nf i + P < 2 ^ E.w) (hPw : 1024 * P < 2 ^ E.w)
    (hjd : j * d + d < 2 ^ E.w) (hdw : 2 ^ 26 * d + 2 ^ 26 < 2 ^ E.w)
    (k : ℕ) (hk : k < d) (τ : St) (hI : PsI Tn Nf lab σ0 k τ) :
    Runs E (passB aOm aTab nE) (τ.set rI k) fun τ' c => c ≤ 250 ∧ PsI Tn Nf lab σ0 (k + 1) τ' := by
  have hP0 : 0 < P := Nat.pos_of_ne_zero (NeZero.ne P)
  obtain ⟨hns, hcn, hfr, harr, hpos⟩ := hI
  have e514 : τ.reg 514 = P := by rw [hfr 514 (by simp [psW])]; exact hPr
  have eJD : τ.reg rJD = j * d := by rw [hfr rJD (by simp [psW])]; exact hJD
  have eL0 : τ.reg rL0 = L0 := by rw [hfr rL0 (by simp [psW])]; exact hL0
  have eOm : τ.arr aOm (L0 + k) = ocode (lab ⟨k, hk⟩) := by rw [harr]; exact hOm ⟨k, hk⟩
  have hcP := ocode_le (lab ⟨k, hk⟩)
  obtain ⟨hLw, hLA'⟩ := hLA ⟨k, hk⟩
  simp only [Fin.val_mk] at hLw hLA'
  have hNk := hNf ⟨k, hk⟩
  have hsN := sum_lt_le (fun i => gT Tn (Nf i) (lab i)) (2 ^ 26) k (fun i => gT_le Tn hTb _ _) hk.le
  have hsC := sum_lt_le (fun i => gC (lab i)) 1 k (fun i => gC_le _) hk.le
  have hkd : k * 2 ^ 26 + 2 ^ 26 ≤ 2 ^ 26 * d + 2 ^ 26 := by
    have := Nat.mul_le_mul_right (2 ^ 26) hk.le; linarith
  generalize hc : ocode (lab ⟨k, hk⟩) = c at eOm hcP
  unfold passB
  refine runs_asg_seq (by okt [eJD]; omega) ?_
  okt [eJD]
  refine runs_asg_seq (by okt [eL0, eOm]; omega) ?_
  okt [eL0, eOm]
  refine runs_asg_seq (by okt []; omega) ?_
  refine runs_iteA_seq (by okt []; omega) (by okt []; omega) (fun _ => by okt []; omega) ?_
  okt []
  refine runs_asg_seq (by okt []; split_ifs <;> omega) ?_
  okt []
  refine runs_gen fun σ1 hσ1 => ?_
  have hn := hNE σ1 (by rw [← hσ1]; simp [harr])
    (fun y hy => by
      rw [← hσ1, ← hfr y hy]
      simp only [psW, List.mem_cons, List.not_mem_nil, or_false, not_or] at hy
      simp [St.set_reg, hy]) ⟨k, hk⟩ (by rw [← hσ1]; simp [eJD])
  have s514 : σ1.reg 514 = P := by rw [← hσ1]; simp [e514]
  have sTh : σ1.reg rTh = c - (if 0 < c then 1 else 0) := by
    rw [← hσ1]; simp only [St.set_reg, reduceIte, Nat.reduceEqDiff]
  have sG : σ1.reg rG = (if 0 < c then 1 else 0) := by
    rw [← hσ1]; simp only [St.set_reg, reduceIte, Nat.reduceEqDiff]
  have sNs : σ1.reg rNs = τ.reg rNs := by rw [← hσ1]; simp
  have sCn : σ1.reg rCn = τ.reg rCn := by rw [← hσ1]; simp
  have sArr : σ1.arr = σ0.arr := by rw [← hσ1]; simp [harr]
  have sPos : σ1.pos = σ0.pos := by rw [← hσ1]; simp [hpos]
  have sfr : ∀ y, y ∉ psW → σ1.reg y = σ0.reg y := fun y hy => by
    rw [← hσ1, ← hfr y hy]
    simp only [psW, List.mem_cons, List.not_mem_nil, or_false, not_or] at hy
    simp [St.set_reg, hy]
  rw [hns] at sNs; rw [hcn] at sCn
  have hg : (if 0 < c then 1 else 0) ≤ 1 := by split_ifs <;> omega
  have hgc : (if 0 < c then 1 else 0) ≤ c := by split_ifs <;> omega
  clear hσ1
  refine runs_asg_seq (by okt [s514, sTh, hn.1, hn.2]; omega) ?_
  okt [s514, sTh, hn.1, hn.2]
  have hY := Nat.mod_lt (Nf ⟨k, hk⟩ + (P - (c - if 0 < c then 1 else 0))) hP0
  generalize hYd : (Nf ⟨k, hk⟩ + (P - (c - if 0 < c then 1 else 0))) % P = Y at hY
  have ha : Y * 512 / P < 512 := by rw [Nat.div_lt_iff_lt_mul hP0]; nlinarith
  refine runs_asg_seq (by okt [s514]; omega) ?_
  okt [s514]
  generalize hAd : Y * 512 / P = a at ha
  have eT : σ1.arr aTab a = Tn.getD a 0 := by
    rw [sArr, hTab a (by rw [hTl]; exact ha), List.getD_eq_getElem]
  have hTa : Tn.getD a 0 < 2 ^ 26 := by
    rw [List.getD_eq_getElem _ _ (by rw [hTl]; exact ha)]; exact hTb _ (List.getElem_mem _)
  have hgT : (if 0 < c then 1 else 0) * Tn.getD a 0 ≤ 2 ^ 26 := by
    split_ifs <;> omega
  have hAa : E.A * (a + 1) ≤ 2 ^ (E.w - 1) := le_trans (Nat.mul_le_mul_left _ (by omega)) hA512
  refine runs_asg_seq (by okt [sNs, sG, eT]; omega) ?_
  okt [sNs, sG, eT]
  refine runs_asg_seq (by okt [sCn, sG]; omega) ?_
  okt [sCn, sG]
  refine runs_skip ?_
  have k1 := cc_lt_pow 1 1 (by norm_num); have k2 := cc_lt_pow 10 512 (by norm_num)
  intro c0 hc0
  simp only [ecost, cc_zero] at hc0 ⊢
  refine ⟨by omega, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [St.set_reg, reduceIte, Nat.reduceEqDiff]
    rw [sum_lt_succ (fun i => gT Tn (Nf i) (lab i)) k hk, ← hAd, ← hYd, ← hc, gT_eq]
  · simp only [St.set_reg, reduceIte, Nat.reduceEqDiff]
    rw [sum_lt_succ (fun i => gC (lab i)) k hk, ← hc, gC_eq]
  · intro y hy
    rw [← sfr y hy]
    simp only [psW, List.mem_cons, List.not_mem_nil, or_false, not_or] at hy
    simp [St.set_reg, hy]
  · simp [sArr]
  · simp [sPos]

omit [NeZero P] in
theorem PsI.setI {d : ℕ} {Tn : List ℕ} {Nf : Fin d → ℕ} {lab : Fin d → Option (ZMod P)} {σ0 τ : St} {k : ℕ}
    (h : PsI Tn Nf lab σ0 k τ) (v : ℕ) : PsI Tn Nf lab σ0 k (τ.set rI v) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  refine ⟨by simp [h1], by simp [h2], ?_, by simp [h4], by simp [h5]⟩
  intro y hy
  have : y ≠ rI := fun e => hy (by simp [e, psW])
  simp [this, h3 y hy]

/-! ## One block test -/

/-- Constants and accumulators: `rQD = q d`, `rRmx = Rmax d`, `rJD = j d`, the label base `rL0`. -/
def pSet : Cm :=
  .seq (.asg rQD (.bin .mul (.r rQ) (.r rD)))
  (.seq (.asg rRmx (.bin .shl (.k 1) (.bin .mul (.k 2) (.r rD))))
  (.seq (.asg rJD (.bin .mul (.r rPj) (.r rD)))
  (.seq (.asg rL0 (.bin .add (.bin .add (.bin .mul (.r rQD) (.r rPr))
      (.bin .mul (.bin .mul (.r rRmx) (.r rQD)) (.r rPat))) (.r rJD)))
  (.seq (.asg rNs (.k 0)) (.asg rCn (.k 0))))))

/-- The threshold test: `rPs = 1` iff `aQ D + 2^32 bQ cnt ≤ 256 bQ Σ + aQ off + d bQ`. -/
def pFin (aDig : ℕ) : Cm :=
  .seq (.asg rDg (.ld aDig (.r rPj)))
  (.seq (.asg rLs (.bin .add (.bin .mul (.r rAQ) (.r rDg)) (.bin .mul (.bin .mul (.k (2 ^ 32)) (.r rBQ)) (.r rCn))))
  (.seq (.asg rRs (.bin .add (.bin .add (.bin .mul (.bin .mul (.k 256) (.r rBQ)) (.r rNs))
      (.bin .mul (.r rAQ) (.r rOff))) (.bin .mul (.r rD) (.r rBQ))))
  (.seq (.asg rPs (.k 1))
  (.seq (.ite (.r rRs) (.r rLs) (.asg rPs (.k 0)) .skip) .skip))))

def passC (aOm aTab aDig : ℕ) (nE : Ex) : Cm := .seq pSet (.seq (.rep rI rD (passB aOm aTab nE)) (pFin aDig))

def pcW : List ℕ := [rI, rIx, rCo, rG, rTh, rY, rAr, rNs, rCn, rQD, rRmx, rJD, rL0, rDg, rLs, rRs, rPs]

theorem not_pcW {y : ℕ} (h : y ∉ pcW) : y ∉ psW := by
  simp only [pcW, psW, List.mem_cons, List.not_mem_nil, or_false, not_or] at h ⊢; tauto

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 20000 in
theorem passC_run {E : Env} {q d : ℕ} (s : ℕ) (pt : Pat q d) (aOm aTab aDig : ℕ) (nE : Ex) (Tn : List ℕ)
    (Nf : Fin d → ℕ) (lab : Fin d → Option (ZMod P)) (σ : St) (j r Dg : ℕ) (hjq : j < q)
    (hQ : σ.reg rQ = q) (hD : σ.reg rD = d) (hOff : σ.reg rOff = 2 ^ 25 * d) (hAQ : σ.reg rAQ = aQ s pt)
    (hBQ : σ.reg rBQ = bQ s pt) (hPat : σ.reg rPat = (Det.ePat q d pt).val) (hPj : σ.reg rPj = j)
    (hPr : σ.reg rPr = r) (hP : σ.reg 514 = P)
    (hOm : ∀ i : Fin d, σ.arr aOm ((q * d) * r + (Rmax d * (q * d)) * (Det.ePat q d pt).val + j * d + i.val) =
      ocode (lab i))
    (hL0w : (q * d) * r + (Rmax d * (q * d)) * (Det.ePat q d pt).val + j * d < 2 ^ E.w)
    (hrw : r < 2 ^ E.w) (hpw : (Det.ePat q d pt).val < 2 ^ E.w) (hRw : Rmax d * (q * d) < 2 ^ E.w)
    (hLA : ∀ i : Fin d, (q * d) * r + (Rmax d * (q * d)) * (Det.ePat q d pt).val + j * d + i.val < 2 ^ E.w ∧
      E.A * ((q * d) * r + (Rmax d * (q * d)) * (Det.ePat q d pt).val + j * d + i.val + 1) ≤ 2 ^ (E.w - 1))
    (hTab : ArrL aTab Tn σ) (hTl : Tn.length = 512) (hTb : ∀ v ∈ Tn, v < 2 ^ 26)
    (hA512 : E.A * 512 ≤ 2 ^ (E.w - 1)) (hAq : E.A * q ≤ 2 ^ (E.w - 1))
    (hDig : σ.arr aDig j = Dg) (hDgl : Dg < Cc d)
    (hNE : ∀ τ : St, τ.arr = σ.arr → (∀ y, y ∉ pcW → τ.reg y = σ.reg y) → ∀ i : Fin d,
      τ.reg rIx = j * d + i.val → okE E τ nE ∧ evn τ nE = Nf i)
    (hNEc : ecost nE ≤ 40) (hNf : ∀ i, Nf i + P < 2 ^ E.w) (hPw : 1024 * P < 2 ^ E.w)
    (hB : 2 ^ 60 * ((nn (q := q) (d := d) s + 1) * (q * Cc d + 1)) < 2 ^ E.w) (h2d : 2 * d < E.w)
    (hw : 34 ≤ E.w) :
    Runs E (passC aOm aTab aDig nE) σ fun τ c => c ≤ d * 253 + 300 ∧
      τ.reg rPs = (if aQ s pt * Dg + 2 ^ 32 * bQ s pt * (∑ i, gC (lab i)) ≤
        256 * bQ s pt * (∑ i, gT Tn (Nf i) (lab i)) + aQ s pt * (2 ^ 25 * d) + d * bQ s pt then 1 else 0) ∧
      (∀ y, y ∉ pcW → τ.reg y = σ.reg y) ∧ τ.arr = σ.arr ∧ τ.pos = σ.pos := by
  have h34 : (2 : ℕ) ^ 34 ≤ 2 ^ E.w := Nat.pow_le_pow_right (by norm_num) hw
  have h2dw : 2 ^ (2 * d) < 2 ^ E.w := Nat.pow_lt_pow_right (by norm_num) h2d
  have hdl : 2 * d < 2 ^ (2 * d) := Nat.lt_two_pow_self
  have hAQl := aQ_le s pt; have hBQl := bQ_le s pt
  have hCG : Cc d ≤ q * Cc d := Nat.le_mul_of_pos_left _ (by omega)
  have hqG : q ≤ q * Cc d := Nat.le_mul_of_pos_right _ (Cc_pos d)
  have hdN : d ≤ nn (q := q) (d := d) s := by
    unfold nn; have : d ≤ q * d := Nat.le_mul_of_pos_left _ (by omega); omega
  have hqdN : q * d ≤ nn (q := q) (d := d) s := by unfold nn; omega
  have hjd' : j * d + d ≤ q * d := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hjq
  have hdC : 2 ^ 25 * d ≤ Cc d := by unfold Cc; omega
  have hjA : E.A * (j + 1) ≤ 2 ^ (E.w - 1) := le_trans (Nat.mul_le_mul_left _ (by omega)) hAq
  have hRm : 1 * 2 ^ (2 * d) = Rmax d := by simp [Rmax]
  -- products below the label base
  have hp1 : (q * d) * r ≤ (q * d) * r + (Rmax d * (q * d)) * (Det.ePat q d pt).val + j * d := by omega
  have hp2 : (Rmax d * (q * d)) * (Det.ePat q d pt).val ≤
      (q * d) * r + (Rmax d * (q * d)) * (Det.ePat q d pt).val + j * d := by omega
  generalize hLd : (q * d) * r + (Rmax d * (q * d)) * (Det.ePat q d pt).val + j * d = L0 at hOm hL0w hLA hp1 hp2
  have hsN := sum_lt_le (fun i => gT Tn (Nf i) (lab i)) (2 ^ 26) d (fun i => gT_le Tn hTb _ _) le_rfl
  have hsC := sum_lt_le (fun i => gC (lab i)) 1 d (fun i => gC_le _) le_rfl
  rw [sum_lt_all] at hsN hsC
  generalize hSN : (∑ i, gT Tn (Nf i) (lab i)) = SN at hsN
  generalize hSC : (∑ i, gC (lab i)) = SC at hsC
  generalize hN : nn (q := q) (d := d) s = N at hB hAQl hdN hqdN
  generalize hG : q * Cc d = G at hB hBQl hCG hqG
  have hNG : N + 1 ≤ (N + 1) * (G + 1) := Nat.le_mul_of_pos_right _ (by omega)
  have hGN : G + 1 ≤ (N + 1) * (G + 1) := Nat.le_mul_of_pos_left _ (by omega)
  have hNG2 : N * G ≤ (N + 1) * (G + 1) := Nat.mul_le_mul (by omega) (by omega)
  have m1 := Nat.mul_le_mul hAQl (show Dg ≤ G by omega)
  have m2 := Nat.mul_le_mul hdN hBQl
  have m3 := Nat.mul_le_mul hAQl (show 2 ^ 25 * d ≤ G by omega)
  have m4 := Nat.mul_le_mul hBQl (show SN ≤ d * 2 ^ 26 by omega)
  have m5 := Nat.mul_le_mul hBQl (show SC ≤ d by omega)
  have m6 := Nat.mul_le_mul (show d ≤ N from hdN) (le_refl G)
  generalize hX : (N + 1) * (G + 1) = X at hB hNG hGN hNG2
  have hqd : q * d < 2 ^ E.w := by bnd
  unfold passC pSet
  refine runs_seq ?_
  refine runs_asg_seq (by okt [hQ, hD]; bnd) ?_
  okt [hQ, hD]
  refine runs_asg_seq (by okt [hD]; omega) ?_
  okt [hD, hRm]
  refine runs_asg_seq (by okt [hPj, hD]; bnd) ?_
  okt [hPj, hD]
  refine runs_asg_seq (by okt [hPr, hPat]; bnd) ?_
  okt [hPr, hPat, hLd]
  refine runs_asg_seq (by okt []; omega) ?_
  refine runs_asg (by okt []; omega) ?_
  refine runs_gen fun σ0 hσ0 => ?_
  have e0 : ∀ y, y ∉ pcW → σ0.reg y = σ.reg y := fun y hy => by
    rw [← hσ0]
    simp only [pcW, List.mem_cons, List.not_mem_nil, or_false, not_or] at hy
    simp [St.set_reg, hy]
  have a0 : σ0.arr = σ.arr := by rw [← hσ0]; simp
  have p0 : σ0.pos = σ.pos := by rw [← hσ0]; simp
  have sJD : σ0.reg rJD = j * d := by rw [← hσ0]; simp
  have sL0 : σ0.reg rL0 = L0 := by rw [← hσ0]; simp
  have sP : σ0.reg 514 = P := by rw [e0 514 (by simp [pcW])]; exact hP
  have sD : σ0.reg rD = d := by rw [e0 rD (by simp [pcW])]; exact hD
  have sNs : σ0.reg rNs = 0 := by rw [← hσ0]; simp
  have sCn : σ0.reg rCn = 0 := by rw [← hσ0]; simp
  clear hσ0
  refine runs_rep_seq (by rw [sD]; omega) 250 (PsI Tn Nf lab σ0) ?_ ?_ ?_
  · refine ⟨by simp [sNs], by simp [sCn], fun y _ => rfl, rfl, rfl⟩
  · intro k hk τ hI
    rw [sD] at hk
    refine passB_step aOm aTab nE Tn Nf lab σ0 j L0 sJD sL0 sP (fun i => by rw [a0]; exact hOm i) hLA
      (fun i hi => by rw [a0]; exact hTab i hi) hTl hTb hA512
      (fun τ hτa hτf i hix => hNE τ (by rw [hτa, a0]) (fun y hy => by rw [hτf y (not_pcW hy), e0 y hy]) i hix)
      hNEc hNf hPw (by omega) (by bnd) k hk τ hI
  intro τ hI
  rw [sD] at hI ⊢
  obtain ⟨hns, hcn, hfr, harr, hpos⟩ := hI.setI d
  rw [sum_lt_all, hSN] at hns; rw [sum_lt_all, hSC] at hcn
  have fr : ∀ y, y ∉ pcW → (τ.set rI d).reg y = σ.reg y := fun y hy => by rw [hfr y (not_pcW hy), e0 y hy]
  have tA : (τ.set rI d).arr = σ.arr := by rw [harr, a0]
  have tAQ := fr rAQ (by simp [pcW]); have tBQ := fr rBQ (by simp [pcW]); have tD := fr rD (by simp [pcW])
  have tOff := fr rOff (by simp [pcW]); have tPj := fr rPj (by simp [pcW])
  rw [hAQ] at tAQ; rw [hBQ] at tBQ; rw [hD] at tD; rw [hOff] at tOff; rw [hPj] at tPj
  have tDg : (τ.set rI d).arr aDig j = Dg := by rw [tA]; exact hDig
  generalize τ.set rI d = τ1 at fr tA tAQ tBQ tD tOff tPj tDg hns hcn hpos
  unfold pFin
  refine runs_asg_seq (by okt [tPj, tDg]; bnd) ?_
  okt [tPj, tDg]
  refine runs_asg_seq (by okt [tAQ, tBQ, hcn]; bnd) ?_
  okt [tAQ, tBQ, hcn]
  refine runs_asg_seq (by okt [tAQ, tBQ, hns, tOff, tD]; bnd) ?_
  okt [tAQ, tBQ, hns, tOff, tD]
  refine runs_asg_seq (by okt []; omega) ?_
  refine runs_iteA_seq (by okt []; bnd) (by okt []; bnd) (fun _ => by okt []; omega) ?_
  okt []
  refine runs_skip ?_
  have k1 := cc_lt_pow 1 1 (by norm_num); have k2 := cc_lt_pow 2 2 (by norm_num)
  have k3 := cc_lt_pow 33 (2 ^ 32) (by norm_num); have k4 := cc_lt_pow 9 256 (by norm_num)
  intro c0 hc0 c1 hc1
  simp only [ecost, cc_zero] at hc0 hc1 ⊢
  refine ⟨by omega, ?_, ?_, ?_, ?_⟩
  · simp only [St.set_reg, reduceIte, Nat.reduceEqDiff]
    split_ifs <;> omega
  · intro y hy
    rw [← fr y hy]
    simp only [pcW, List.mem_cons, List.not_mem_nil, or_false, not_or] at hy
    simp [St.set_reg, hy]
  · simp [tA]
  · simp [hpos, p0]

/-! ## The high and low tests -/

theorem eLI_eq {q d : ℕ} (pt : Pat q d) (r : Fin (Rmax d)) (j : Fin q) (i : Fin d) :
    (Det.eLI q d (pt, r, j, i)).val =
      (q * d) * r.val + (Rmax d * (q * d)) * (Det.ePat q d pt).val + j.val * d + i.val := by
  rw [eLI_val]; ring

theorem lbl_bounds {E : Env} {q d : ℕ} (pt : Pat q d) (r : Fin (Rmax d)) (j : Fin q)
    (hLIw : nLI q d < 2 ^ E.w) (hLIA : E.A * nLI q d ≤ 2 ^ (E.w - 1)) (h2d : 2 * d < E.w) :
    (q * d) * r.val + (Rmax d * (q * d)) * (Det.ePat q d pt).val + j.val * d < 2 ^ E.w ∧
    (∀ i : Fin d, (q * d) * r.val + (Rmax d * (q * d)) * (Det.ePat q d pt).val + j.val * d + i.val < 2 ^ E.w ∧
      E.A * ((q * d) * r.val + (Rmax d * (q * d)) * (Det.ePat q d pt).val + j.val * d + i.val + 1) ≤
        2 ^ (E.w - 1)) ∧
    r.val < 2 ^ E.w ∧ Rmax d * (q * d) < 2 ^ E.w := by
  have hb : ∀ i : Fin d, (q * d) * r.val + (Rmax d * (q * d)) * (Det.ePat q d pt).val + j.val * d + i.val + 1
      ≤ nLI q d := fun i => by rw [← eLI_eq]; exact (Det.eLI q d (pt, r, j, i)).isLt
  have hP1 : 1 ≤ nPat q d := lt_of_le_of_lt (Nat.zero_le _) (Det.ePat q d pt).isLt
  have hR : Rmax d * (q * d) ≤ nLI q d := by unfold nLI; exact Nat.le_mul_of_pos_left _ hP1
  have hr : r.val < 2 ^ E.w :=
    lt_trans r.isLt (by unfold Rmax; exact Nat.pow_lt_pow_right (by norm_num) h2d)
  refine ⟨?_, fun i => ⟨by have := hb i; omega, le_trans (Nat.mul_le_mul_left _ (hb i)) hLIA⟩, hr,
    by omega⟩
  rcases Nat.eq_zero_or_pos d with h0 | h0
  · subst h0; simp
  · have := hb ⟨0, h0⟩; simp at this; omega

/-- The high test of block `rPj`, table `rPr`, digit `rH`: multiplier `rM = (h Bz) mod P`. -/
def hiE (aPhi aB : ℕ) : Ex := .bin .add (.ld aPhi (.r rIx)) (.bin .mul (.r rM) (.ld aB (.r rIx)))

def hiPassC (aPhi aB aOm aF aPA : ℕ) : Cm :=
  .seq (.asg rM (.bin .rem (.bin .mul (.r rH) (.r rBz)) (.r 514))) (passC aOm aF aPA (hiE aPhi aB))

/-- The low test of block `rPj`, table `rPr`, digit `rLl`: multiplier `rM = P - l mod P`. -/
def loE (aB : ℕ) : Ex := .bin .mul (.r rM) (.ld aB (.r rIx))

def loPassC (aB aOm aG aPE : ℕ) : Cm :=
  .seq (.asg rM (.bin .sub (.r 514) (.bin .rem (.r rLl) (.r 514)))) (passC aOm aG aPE (loE aB))

/-- The hypotheses shared by the two block tests. -/
structure PassH (E : Env) {q d : ℕ} (s : ℕ) (pt : Pat q d) (P : ℕ) (aOm : ℕ) (ω : LI q d → Option (ZMod P))
    (σ : St) : Prop where
  hq : σ.reg rQ = q
  hd : σ.reg rD = d
  hoff : σ.reg rOff = 2 ^ 25 * d
  haq : σ.reg rAQ = aQ s pt
  hbq : σ.reg rBQ = bQ s pt
  hpat : σ.reg rPat = (Det.ePat q d pt).val
  hp : σ.reg 514 = P
  hom : ∀ l : LI q d, σ.arr aOm (Det.eLI q d l).val = ocode (ω l)
  hliw : nLI q d < 2 ^ E.w
  hlia : E.A * nLI q d ≤ 2 ^ (E.w - 1)
  ha512 : E.A * 2048 ≤ 2 ^ (E.w - 1)
  haqd : E.A * (q * d) ≤ 2 ^ (E.w - 1)
  haq' : E.A * q ≤ 2 ^ (E.w - 1)
  hpP : 2 ^ 10 * (P * P + P) < 2 ^ E.w
  hbB : 2 ^ 60 * ((nn (q := q) (d := d) s + 1) * (q * Cc d + 1)) < 2 ^ E.w
  hd2 : 2 * d < E.w
  hw34 : 37 ≤ E.w

open Classical in
set_option maxHeartbeats 4000000 in
theorem hiPassC_run {E : Env} {q d : ℕ} (s : ℕ) (pt : Pat q d) (aPhi aB aOm aF aPA : ℕ)
    (b φ : Co q d s → ZMod P) (ω : LI q d → Option (ZMod P)) (σ : St) (j : Fin q) (r : Fin (Rmax d)) (h : ℕ)
    (H : PassH E s pt P aOm ω σ) (hPj : σ.reg rPj = j.val) (hPr : σ.reg rPr = r.val) (hH : σ.reg rH = h)
    (hBz : σ.reg rBz = Bz s pt) (hHw : h * Bz s pt < 2 ^ E.w) (hBzw : Bz s pt < 2 ^ E.w)
    (hPhi : ∀ i : Fin d, σ.arr aPhi (j.val * d + i.val) = (φ (.inl (j, i))).val)
    (hBa : ∀ i : Fin d, σ.arr aB (j.val * d + i.val) = (b (.inl (j, i))).val)
    (hTab : ArrL aF kFn σ) (hDig : σ.arr aPA j.val = (pt j).2.1.val) :
    Runs E (hiPassC aPhi aB aOm aF aPA) σ fun τ c => c ≤ d * 253 + 340 ∧
      τ.reg rPs = (if hiPass b φ ω pt j r h then 1 else 0) ∧
      (∀ y, y ∉ pcW → y ≠ rM → τ.reg y = σ.reg y) ∧ τ.arr = σ.arr ∧ τ.pos = σ.pos := by
  have hP0 : 0 < P := Nat.pos_of_ne_zero (NeZero.ne P)
  obtain ⟨hL0w, hLA, hrw, hRw⟩ := lbl_bounds pt r j H.hliw H.hlia H.hd2
  have hpw : (Det.ePat q d pt).val < 2 ^ E.w := lt_of_lt_of_le (Det.ePat q d pt).isLt (by
    have : nPat q d ≤ nLI q d ∨ q * d = 0 := by
      rcases Nat.eq_zero_or_pos (q * d) with h0 | h0
      · exact Or.inr h0
      · left; unfold nLI; exact Nat.le_mul_of_pos_right _ (Nat.mul_pos (Nat.two_pow_pos _) h0)
    rcases this with h1 | h1
    · exact le_of_lt (lt_of_le_of_lt h1 H.hliw)
    · rcases Nat.eq_zero_or_pos d with hd | hd
      · subst hd; simp [nPat, Cc]; exact Nat.one_le_two_pow
      · have : q = 0 := by rcases Nat.mul_eq_zero.mp h1 with h | h <;> omega
        subst this; exact absurd j.isLt (Nat.not_lt_zero _))
  have hPP := H.hpP
  have hPw : 1024 * P < 2 ^ E.w := by nlinarith
  have hB1 : 1 ≤ Bz s pt := Nat.one_le_two_pow
  have hhw : h < 2 ^ E.w := lt_of_le_of_lt (Nat.le_mul_of_pos_right _ hB1) hHw
  unfold hiPassC
  refine runs_asg_seq (by okt [hH, hBz, H.hp]; omega) ?_
  okt [hH, hBz, H.hp]
  have hm := Nat.mod_lt (h * Bz s pt) hP0
  generalize hmd : h * Bz s pt % P = m at hm
  refine (passC_run (P := P) s pt aOm aF aPA (hiE aPhi aB) kFn
    (fun i => (φ (.inl (j, i))).val + m * (b (.inl (j, i))).val) (fun i => ω (pt, r, j, i))
    (σ.set rM m) j.val r.val (pt j).2.1.val j.isLt (by simp [H.hq]) (by simp [H.hd]) (by simp [H.hoff])
    (by simp [H.haq]) (by simp [H.hbq]) (by simp [H.hpat]) (by simp [hPj]) (by simp [hPr]) (by simp [H.hp])
    (fun i => by rw [St.set_arr, ← eLI_eq]; exact H.hom _) hL0w hrw hpw hRw hLA
    (fun i hi => by rw [St.set_arr]; exact hTab i hi) kFn_len kFn_bd
    (le_trans (Nat.mul_le_mul_left _ (by norm_num)) H.ha512) H.haq'
    (by rw [St.set_arr]; exact hDig) (pt j).2.1.isLt ?_ ?_ ?_ hPw H.hbB H.hd2 (by have := H.hw34; omega)).mono ?_
  · intro τ hτa hτf i hix
    have eM : τ.reg rM = m := by rw [hτf rM (by simp [pcW])]; simp
    have ePhi : τ.arr aPhi (j.val * d + i.val) = (φ (.inl (j, i))).val := by rw [hτa, St.set_arr]; exact hPhi i
    have eB : τ.arr aB (j.val * d + i.val) = (b (.inl (j, i))).val := by rw [hτa, St.set_arr]; exact hBa i
    have h1 := (φ (.inl (j, i))).val_lt; have h2 := (b (.inl (j, i))).val_lt
    have hix' : j.val * d + i.val + 1 ≤ q * d := by
      have : j.val * d + d ≤ q * d := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ j.isLt
      have := i.isLt; omega
    have hA1 : E.A * (j.val * d + i.val + 1) ≤ 2 ^ (E.w - 1) := le_trans (Nat.mul_le_mul_left _ hix') H.haqd
    have hmb : m * (b (.inl (j, i))).val ≤ P * P := Nat.mul_le_mul hm.le h2.le
    have hqdw : q * d < 2 ^ E.w :=
      lt_of_le_of_lt (Nat.le_mul_of_pos_left _ (Nat.one_le_two_pow : 1 ≤ Rmax d)) hRw
    unfold hiE
    okt [hix, eM, ePhi, eB]
    have hPPl : P * P + P + P < 2 ^ E.w := by omega
    bnd
  · unfold hiE; simp only [ecost]; have := cc_lt_pow 1 1 (by norm_num); omega
  · intro i
    have h1 := (φ (.inl (j, i))).val_lt; have h2 := (b (.inl (j, i))).val_lt
    have hmb : m * (b (.inl (j, i))).val ≤ P * P := Nat.mul_le_mul hm.le h2.le
    nlinarith
  · intro τ c ⟨hc, hps, hfr, harr, hpos⟩
    refine ⟨by simp only [ecost] at hc ⊢; omega, ?_, ?_, by simp [harr], by simp [hpos]⟩
    · rw [hps, ← hmd]
      exact if_congr (hiPass_nat b φ ω pt j r h).symm rfl rfl
    · intro y hy hyM
      rw [hfr y hy]; simp [hyM]

open Classical in
set_option maxHeartbeats 4000000 in
theorem loPassC_run {E : Env} {q d : ℕ} (s : ℕ) (pt : Pat q d) (aB aOm aG aPE : ℕ)
    (b : Co q d s → ZMod P) (ω : LI q d → Option (ZMod P)) (σ : St) (j : Fin q) (r : Fin (Rmax d)) (l : ℕ)
    (H : PassH E s pt P aOm ω σ) (hPj : σ.reg rPj = j.val) (hPr : σ.reg rPr = r.val) (hL : σ.reg rLl = l)
    (hlw : l < 2 ^ E.w)
    (hBa : ∀ i : Fin d, σ.arr aB (j.val * d + i.val) = (b (.inl (j, i))).val)
    (hTab : ArrL aG kGn σ) (hDig : σ.arr aPE j.val = (pt j).2.2.val) :
    Runs E (loPassC aB aOm aG aPE) σ fun τ c => c ≤ d * 253 + 340 ∧
      τ.reg rPs = (if loPass b ω pt j r l then 1 else 0) ∧
      (∀ y, y ∉ pcW → y ≠ rM → τ.reg y = σ.reg y) ∧ τ.arr = σ.arr ∧ τ.pos = σ.pos := by
  have hP0 : 0 < P := Nat.pos_of_ne_zero (NeZero.ne P)
  obtain ⟨hL0w, hLA, hrw, hRw⟩ := lbl_bounds pt r j H.hliw H.hlia H.hd2
  have hpw : (Det.ePat q d pt).val < 2 ^ E.w := lt_of_lt_of_le (Det.ePat q d pt).isLt (by
    have : nPat q d ≤ nLI q d ∨ q * d = 0 := by
      rcases Nat.eq_zero_or_pos (q * d) with h0 | h0
      · exact Or.inr h0
      · left; unfold nLI; exact Nat.le_mul_of_pos_right _ (Nat.mul_pos (Nat.two_pow_pos _) h0)
    rcases this with h1 | h1
    · exact le_of_lt (lt_of_le_of_lt h1 H.hliw)
    · rcases Nat.eq_zero_or_pos d with hd | hd
      · subst hd; simp [nPat, Cc]; exact Nat.one_le_two_pow
      · have : q = 0 := by rcases Nat.mul_eq_zero.mp h1 with h | h <;> omega
        subst this; exact absurd j.isLt (Nat.not_lt_zero _))
  have hPP := H.hpP
  have hPw : 1024 * P < 2 ^ E.w := by nlinarith
  unfold loPassC
  have hlP := Nat.mod_lt l hP0
  refine runs_asg_seq (by okt [hL, H.hp]; omega) ?_
  okt [hL, H.hp]
  have hm : P - l % P ≤ P := Nat.sub_le _ _
  generalize hmd : P - l % P = m at hm
  refine (passC_run (P := P) s pt aOm aG aPE (loE aB) kGn
    (fun i => m * (b (.inl (j, i))).val) (fun i => ω (pt, r, j, i))
    (σ.set rM m) j.val r.val (pt j).2.2.val j.isLt (by simp [H.hq]) (by simp [H.hd]) (by simp [H.hoff])
    (by simp [H.haq]) (by simp [H.hbq]) (by simp [H.hpat]) (by simp [hPj]) (by simp [hPr]) (by simp [H.hp])
    (fun i => by rw [St.set_arr, ← eLI_eq]; exact H.hom _) hL0w hrw hpw hRw hLA
    (fun i hi => by rw [St.set_arr]; exact hTab i hi) kGn_len kGn_bd
    (le_trans (Nat.mul_le_mul_left _ (by norm_num)) H.ha512) H.haq'
    (by rw [St.set_arr]; exact hDig) (pt j).2.2.isLt ?_ ?_ ?_ hPw H.hbB H.hd2 (by have := H.hw34; omega)).mono ?_
  · intro τ hτa hτf i hix
    have eM : τ.reg rM = m := by rw [hτf rM (by simp [pcW])]; simp
    have eB : τ.arr aB (j.val * d + i.val) = (b (.inl (j, i))).val := by rw [hτa, St.set_arr]; exact hBa i
    have h2 := (b (.inl (j, i))).val_lt
    have hix' : j.val * d + i.val + 1 ≤ q * d := by
      have : j.val * d + d ≤ q * d := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ j.isLt
      have := i.isLt; omega
    have hA1 : E.A * (j.val * d + i.val + 1) ≤ 2 ^ (E.w - 1) := le_trans (Nat.mul_le_mul_left _ hix') H.haqd
    have hmb : m * (b (.inl (j, i))).val ≤ P * P := Nat.mul_le_mul hm h2.le
    have hqdw : q * d < 2 ^ E.w :=
      lt_of_le_of_lt (Nat.le_mul_of_pos_left _ (Nat.one_le_two_pow : 1 ≤ Rmax d)) hRw
    unfold loE
    okt [hix, eM, eB]
    have hPPl : P * P + P + P < 2 ^ E.w := by omega
    bnd
  · unfold loE; simp only [ecost]; omega
  · intro i
    have h2 := (b (.inl (j, i))).val_lt
    have hmb : m * (b (.inl (j, i))).val ≤ P * P := Nat.mul_le_mul hm h2.le
    nlinarith
  · intro τ c ⟨hc, hps, hfr, harr, hpos⟩
    refine ⟨by simp only [ecost] at hc ⊢; omega, ?_, ?_, by simp [harr], by simp [hpos]⟩
    · rw [hps, ← hmd]
      exact if_congr (loPass_nat b ω pt j r l).symm rfl rfl
    · intro y hy hyM
      rw [hfr y hy]; simp [hyM]

/-! ## Counting the passing tables of a block -/

scoped notation "rPH" => (764 : ℕ)
scoped notation "rCM" => (765 : ℕ)
scoped notation "rRzj" => (766 : ℕ)

theorem PassH.congr {E : Env} {q d s : ℕ} {pt : Pat q d} {aOm : ℕ} {ω : LI q d → Option (ZMod P)}
    {σ τ : St} (H : PassH E s pt P aOm ω σ) (ha : τ.arr = σ.arr)
    (hr : ∀ y, y = rQ ∨ y = rD ∨ y = rOff ∨ y = rAQ ∨ y = rBQ ∨ y = rPat ∨ y = 514 → τ.reg y = σ.reg y) :
    PassH E s pt P aOm ω τ where
  hq := by rw [hr _ (by simp)]; exact H.hq
  hd := by rw [hr _ (by simp)]; exact H.hd
  hoff := by rw [hr _ (by simp)]; exact H.hoff
  haq := by rw [hr _ (by simp)]; exact H.haq
  hbq := by rw [hr _ (by simp)]; exact H.hbq
  hpat := by rw [hr _ (by simp)]; exact H.hpat
  hp := by rw [hr _ (by simp)]; exact H.hp
  hom := fun l => by rw [ha]; exact H.hom l
  hliw := H.hliw
  hlia := H.hlia
  ha512 := H.ha512
  haqd := H.haqd
  haq' := H.haq'
  hpP := H.hpP
  hbB := H.hbB
  hd2 := H.hd2
  hw34 := H.hw34

/-- Table `rPr` of block `rPj`: both tests, and the count `rCM` of tables where both pass. -/
def cntB (aPhi aB aOm aF aG aPA aPE : ℕ) : Cm :=
  .seq (hiPassC aPhi aB aOm aF aPA)
  (.seq (.asg rPH (.r rPs))
  (.seq (loPassC aB aOm aG aPE)
  (.seq (.asg rCM (.bin .add (.r rCM) (.bin .mul (.r rPH) (.r rPs)))) .skip)))

def cntC (aPhi aB aOm aF aG aPA aPE aRZ : ℕ) : Cm :=
  .seq (.asg rRzj (.ld aRZ (.r rPj))) (.seq (.asg rCM (.k 0)) (.rep rPr rRzj (cntB aPhi aB aOm aF aG aPA aPE)))

def cnW : List ℕ := [rI, rIx, rCo, rG, rTh, rY, rAr, rNs, rCn, rQD, rRmx, rJD, rL0, rDg, rLs, rRs, rPs,
  rM, rPH, rCM, rPr, rRzj]

theorem not_cnW {y : ℕ} (h : y ∉ cnW) : y ∉ pcW ∧ y ≠ rM ∧ y ≠ rPH ∧ y ≠ rCM ∧ y ≠ rPr ∧ y ≠ rRzj := by
  simp only [cnW, pcW, List.mem_cons, List.not_mem_nil, or_false, not_or] at h ⊢; tauto

open Classical in
noncomputable def cntF {q d s : ℕ} (b φ : Co q d s → ZMod P) (ω : LI q d → Option (ZMod P)) (pt : Pat q d) (j : Fin q)
    (h l : ℕ) (r : Fin (Rmax d)) : ℕ :=
  if hiPass b φ ω pt j r h ∧ loPass b ω pt j r l then 1 else 0

def CnI {q d s : ℕ} (b φ : Co q d s → ZMod P) (ω : LI q d → Option (ZMod P)) (pt : Pat q d) (j : Fin q)
    (h l : ℕ) (σ0 : St) (k : ℕ) (τ : St) : Prop :=
  τ.reg rCM = (∑ r : Fin (Rmax d), if r.val < k then cntF b φ ω pt j h l r else 0) ∧
  (∀ y, y ∉ cnW → τ.reg y = σ0.reg y) ∧ τ.reg rRzj = σ0.reg rRzj ∧ τ.arr = σ0.arr ∧ τ.pos = σ0.pos

open Classical in
theorem cntM_eq {q d s : ℕ} (b φ : Co q d s → ZMod P) (ω : LI q d → Option (ZMod P)) (pt : Pat q d)
    (j : Fin q) (h l : ℕ) :
    cntM b φ ω pt j h l = ∑ r : Fin (Rmax d), if r.val < Rz s pt j then cntF b φ ω pt j h l r else 0 := by
  unfold cntM cntF
  rw [card_filter]
  refine sum_congr rfl fun r _ => ?_
  by_cases h1 : r.val < Rz s pt j <;> simp [h1]

theorem Rz_le {q d : ℕ} (s : ℕ) (pt : Pat q d) (j : Fin q) : Rz s pt j ≤ Rmax d := by
  unfold Rz Rmax; exact Nat.pow_le_pow_right (by norm_num) (eR_le s pt j)

theorem cntF_le {q d s : ℕ} (b φ : Co q d s → ZMod P) (ω : LI q d → Option (ZMod P)) (pt : Pat q d)
    (j : Fin q) (h l : ℕ) (r : Fin (Rmax d)) : cntF b φ ω pt j h l r ≤ 1 := by
  unfold cntF; split_ifs <;> omega

theorem cntM_le {q d s : ℕ} (b φ : Co q d s → ZMod P) (ω : LI q d → Option (ZMod P)) (pt : Pat q d)
    (j : Fin q) (h l : ℕ) : cntM b φ ω pt j h l ≤ Rz s pt j := by
  rw [cntM_eq]
  have := sum_lt_le (cntF b φ ω pt j h l) 1 (Rz s pt j) (cntF_le b φ ω pt j h l) (Rz_le s pt j)
  omega

open Classical in
set_option maxHeartbeats 8000000 in
theorem cntB_step {E : Env} {q d : ℕ} (s : ℕ) (pt : Pat q d) (aPhi aB aOm aF aG aPA aPE : ℕ)
    (b φ : Co q d s → ZMod P) (ω : LI q d → Option (ZMod P)) (σ0 : St) (j : Fin q) (h l : ℕ)
    (H : PassH E s pt P aOm ω σ0) (hPj : σ0.reg rPj = j.val) (hH : σ0.reg rH = h)
    (hBz : σ0.reg rBz = Bz s pt) (hHw : h * Bz s pt < 2 ^ E.w) (hBzw : Bz s pt < 2 ^ E.w)
    (hL : σ0.reg rLl = l) (hlw : l < 2 ^ E.w)
    (hPhi : ∀ i : Fin d, σ0.arr aPhi (j.val * d + i.val) = (φ (.inl (j, i))).val)
    (hBa : ∀ i : Fin d, σ0.arr aB (j.val * d + i.val) = (b (.inl (j, i))).val)
    (hTF : ArrL aF kFn σ0) (hTG : ArrL aG kGn σ0)
    (hDA : σ0.arr aPA j.val = (pt j).2.1.val) (hDE : σ0.arr aPE j.val = (pt j).2.2.val)
    (k : ℕ) (hk : k < Rz s pt j) (τ : St) (hI : CnI b φ ω pt j h l σ0 k τ) :
    Runs E (cntB aPhi aB aOm aF aG aPA aPE) (τ.set rPr k) fun τ' c =>
      c ≤ d * 506 + 720 ∧ CnI b φ ω pt j h l σ0 (k + 1) τ' := by
  obtain ⟨hcm, hfr, hrz, harr, hpos⟩ := hI
  have hkR : k < Rmax d := lt_of_lt_of_le hk (Rz_le s pt j)
  have fr : ∀ y, y ∉ cnW → (τ.set rPr k).reg y = σ0.reg y := fun y hy => by
    rw [← hfr y hy]; simp [St.set_reg, (not_cnW hy).2.2.2.2.1]
  have tA : (τ.set rPr k).arr = σ0.arr := by simp [harr]
  have H1 : PassH E s pt P aOm ω (τ.set rPr k) := H.congr tA (fun y hy => fr y (by
    rcases hy with h | h | h | h | h | h | h <;> subst h <;> simp [cnW]))
  have hsz := sum_lt_le (cntF b φ ω pt j h l) 1 k (cntF_le b φ ω pt j h l) hkR.le
  have hw2 : 2 ≤ 2 ^ E.w := le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) H.hw34)
  unfold cntB
  refine runs_seq ((hiPassC_run s pt aPhi aB aOm aF aPA b φ ω (τ.set rPr k) j ⟨k, hkR⟩ h H1
    (by rw [fr _ (by simp [cnW])]; exact hPj) (by simp) (by rw [fr _ (by simp [cnW])]; exact hH)
    (by rw [fr _ (by simp [cnW])]; exact hBz) hHw hBzw (fun i => by rw [tA]; exact hPhi i)
    (fun i => by rw [tA]; exact hBa i) (fun i hi => by rw [tA]; exact hTF i hi) (by rw [tA]; exact hDA)).mono ?_)
  intro τ1 c1 ⟨hc1, hps1, hfr1, ha1, hp1⟩
  refine runs_asg_seq (by okt [hps1]; split_ifs <;> omega) ?_
  okt [hps1]
  have fr1 : ∀ y, y ∉ cnW → (τ1.set rPH (if hiPass b φ ω pt j ⟨k, hkR⟩ h then 1 else 0)).reg y = σ0.reg y :=
    fun y hy => by
      obtain ⟨h1, h2, h3, -⟩ := not_cnW hy
      rw [St.set_reg, if_neg h3, hfr1 y h1 h2, fr y hy]
  have tA1 : (τ1.set rPH (if hiPass b φ ω pt j ⟨k, hkR⟩ h then 1 else 0)).arr = σ0.arr := by simp [ha1, harr]
  have H2 := H.congr tA1 (fun y hy => fr1 y (by
    rcases hy with h | h | h | h | h | h | h <;> subst h <;> simp [cnW]))
  refine runs_seq ((loPassC_run s pt aB aOm aG aPE b ω _ j ⟨k, hkR⟩ l H2
    (by rw [fr1 _ (by simp [cnW])]; exact hPj) (by simp [hfr1 rPr (by simp [pcW]) (by simp)])
    (by rw [fr1 _ (by simp [cnW])]; exact hL) hlw
    (fun i => by rw [tA1]; exact hBa i) (fun i hi => by rw [tA1]; exact hTG i hi) (by rw [tA1]; exact hDE)).mono ?_)
  intro τ2 c2 ⟨hc2, hps2, hfr2, ha2, hp2⟩
  have tPH : τ2.reg rPH = (if hiPass b φ ω pt j ⟨k, hkR⟩ h then 1 else 0) := by
    rw [hfr2 rPH (by simp [pcW]) (by simp)]; simp
  have tCM : τ2.reg rCM = (∑ r : Fin (Rmax d), if r.val < k then cntF b φ ω pt j h l r else 0) := by
    rw [hfr2 rCM (by simp [pcW]) (by simp)]; simp [hfr1 rCM (by simp [pcW]) (by simp), hcm]
  have hRzw : Rz s pt j < 2 ^ E.w := lt_of_le_of_lt (Rz_le s pt j)
    (by unfold Rmax; exact Nat.pow_lt_pow_right (by norm_num) H.hd2)
  refine runs_asg_seq (by okt [tPH, hps2, tCM]; split_ifs <;> omega) ?_
  okt [tPH, hps2, tCM]
  refine runs_skip ?_
  refine ⟨by simp only [ecost]; omega, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [St.set_reg, reduceIte, Nat.reduceEqDiff]
    rw [sum_lt_succ (cntF b φ ω pt j h l) k hkR]
    congr 1
    unfold cntF; split_ifs <;> simp_all
  · intro y hy
    obtain ⟨h1, h2, h3, h4, -⟩ := not_cnW hy
    rw [St.set_reg, if_neg h4, hfr2 y h1 h2, fr1 y hy]
  · rw [St.set_reg, if_neg (by decide), hfr2 rRzj (by simp [pcW]) (by simp), St.set_reg, if_neg (by decide),
      hfr1 rRzj (by simp [pcW]) (by simp), St.set_reg, if_neg (by decide), hrz]
  · simp [ha2, ha1, harr]
  · simp [hp2, hp1, hpos]

open Classical in
/-- `cntC`: `rCM = cntM b φ ω pt j h l`, block `j` in `rPj`, digits `h` in `rH` and `l` in `rLl`. -/
theorem cntC_run {E : Env} {q d : ℕ} (s : ℕ) (pt : Pat q d) (aPhi aB aOm aF aG aPA aPE aRZ : ℕ)
    (b φ : Co q d s → ZMod P) (ω : LI q d → Option (ZMod P)) (σ : St) (j : Fin q) (h l : ℕ)
    (H : PassH E s pt P aOm ω σ) (hPj : σ.reg rPj = j.val) (hH : σ.reg rH = h)
    (hBz : σ.reg rBz = Bz s pt) (hHw : h * Bz s pt < 2 ^ E.w) (hBzw : Bz s pt < 2 ^ E.w)
    (hL : σ.reg rLl = l) (hlw : l < 2 ^ E.w)
    (hPhi : ∀ i : Fin d, σ.arr aPhi (j.val * d + i.val) = (φ (.inl (j, i))).val)
    (hBa : ∀ i : Fin d, σ.arr aB (j.val * d + i.val) = (b (.inl (j, i))).val)
    (hTF : ArrL aF kFn σ) (hTG : ArrL aG kGn σ)
    (hDA : σ.arr aPA j.val = (pt j).2.1.val) (hDE : σ.arr aPE j.val = (pt j).2.2.val)
    (hRZ : σ.arr aRZ j.val = Rz s pt j) :
    Runs E (cntC aPhi aB aOm aF aG aPA aPE aRZ) σ fun τ c => c ≤ Rz s pt j * (d * 506 + 723) + 30 ∧
      τ.reg rCM = cntM b φ ω pt j h l ∧ (∀ y, y ∉ cnW → τ.reg y = σ.reg y) ∧ τ.arr = σ.arr ∧
      τ.pos = σ.pos := by
  have hRzw : Rz s pt j < 2 ^ E.w := lt_of_le_of_lt (Rz_le s pt j)
    (by unfold Rmax; exact Nat.pow_lt_pow_right (by norm_num) H.hd2)
  have hjA : E.A * (j.val + 1) ≤ 2 ^ (E.w - 1) := le_trans (Nat.mul_le_mul_left _ j.isLt) H.haq'
  have hjw : j.val < 2 ^ E.w := by
    have : j.val < Rz s pt j * 0 + 2 ^ E.w := by
      have h2 : q ≤ q * Cc d + 1 := by have := Nat.le_mul_of_pos_right q (Cc_pos d); omega
      have h3 : q * Cc d + 1 ≤ (nn (q := q) (d := d) s + 1) * (q * Cc d + 1) := Nat.le_mul_of_pos_left _ (by omega)
      have := H.hbB; have := j.isLt; omega
    omega
  unfold cntC
  refine runs_asg_seq (by okt [hPj, hRZ]; omega) ?_
  okt [hPj, hRZ]
  refine runs_asg_seq (by okt []; omega) ?_
  refine runs_gen fun σ0 hσ0 => ?_
  have e0 : ∀ y, y ∉ cnW → σ0.reg y = σ.reg y := fun y hy => by
    rw [← hσ0]
    obtain ⟨-, -, -, h4, -, h6⟩ := not_cnW hy
    simp [St.set_reg, h4, h6]
  have a0 : σ0.arr = σ.arr := by rw [← hσ0]; simp
  have p0 : σ0.pos = σ.pos := by rw [← hσ0]; simp
  have sR : σ0.reg rRzj = Rz s pt j := by rw [← hσ0]; simp
  have sC : σ0.reg rCM = 0 := by rw [← hσ0]; simp
  have H0 : PassH E s pt P aOm ω σ0 := H.congr a0 (fun y hy => e0 y (by
    rcases hy with h | h | h | h | h | h | h <;> subst h <;> simp [cnW]))
  clear hσ0
  refine runs_rep (by rw [sR]; exact hRzw) (d * 506 + 720) (CnI b φ ω pt j h l σ0) ?_ ?_ ?_
  · exact ⟨by simp [sC], fun y _ => rfl, rfl, rfl, rfl⟩
  · intro k hk τ hI
    rw [sR] at hk
    exact cntB_step s pt aPhi aB aOm aF aG aPA aPE b φ ω σ0 j h l H0
      (by rw [e0 _ (by simp [cnW])]; exact hPj) (by rw [e0 _ (by simp [cnW])]; exact hH)
      (by rw [e0 _ (by simp [cnW])]; exact hBz) hHw hBzw (by rw [e0 _ (by simp [cnW])]; exact hL) hlw
      (fun i => by rw [a0]; exact hPhi i) (fun i => by rw [a0]; exact hBa i)
      (fun i hi => by rw [a0]; exact hTF i hi) (fun i hi => by rw [a0]; exact hTG i hi)
      (by rw [a0]; exact hDA) (by rw [a0]; exact hDE) k hk τ hI
  · intro τ c hc hI
    rw [sR] at hc hI ⊢
    obtain ⟨hcm, hfr, -, harr, hpos⟩ := hI
    refine ⟨by
      have : Rz s pt j * (d * 506 + 720 + 3) = Rz s pt j * (d * 506 + 723) := by ring
      simp only [ecost, cc_zero]; omega, ?_, ?_, by simp [harr, a0], by simp [hpos, p0]⟩
    · rw [St.set_reg, if_neg (by decide), hcm, cntM_eq]
    · intro y hy
      rw [St.set_reg, if_neg (not_cnW hy).2.2.2.2.1, hfr y hy, e0 y hy]

/-! ## The multiplicity `mu` -/

scoped notation "rMu" => (767 : ℕ)

def muB (aPhi aB aOm aF aG aPA aPE aRZ : ℕ) : Cm :=
  .seq (cntC aPhi aB aOm aF aG aPA aPE aRZ) (.seq (.asg rMu (.bin .mul (.r rMu) (.r rCM))) .skip)

/-- `rMu = mu b φ ω pt h l = ∏_j cntM`, over the blocks `j < q` (counter `rPj`). -/
def muC (aPhi aB aOm aF aG aPA aPE aRZ : ℕ) : Cm :=
  .seq (.asg rMu (.k 1)) (.rep rPj rQ (muB aPhi aB aOm aF aG aPA aPE aRZ))

def muW : List ℕ := [rI, rIx, rCo, rG, rTh, rY, rAr, rNs, rCn, rQD, rRmx, rJD, rL0, rDg, rLs, rRs, rPs,
  rM, rPH, rCM, rPr, rRzj, rMu, rPj]

theorem not_muW {y : ℕ} (h : y ∉ muW) : y ∉ cnW ∧ y ≠ rMu ∧ y ≠ rPj := by
  simp only [muW, cnW, List.mem_cons, List.not_mem_nil, or_false, not_or] at h ⊢; tauto

theorem prod_lt_succ {q : ℕ} (f : Fin q → ℕ) (k : ℕ) (hk : k < q) :
    (∏ i : Fin q, if i.val < k + 1 then f i else 1) = (∏ i : Fin q, if i.val < k then f i else 1) * f ⟨k, hk⟩ := by
  have e : ∀ i : Fin q, (if i.val < k + 1 then f i else 1) =
      (if i.val < k then f i else 1) * (if i = ⟨k, hk⟩ then f i else 1) := by
    intro i
    by_cases h1 : i.val < k
    · have : i ≠ ⟨k, hk⟩ := fun e => by rw [e] at h1; exact lt_irrefl _ h1
      simp [h1, this, show i.val < k + 1 by omega]
    · by_cases h2 : i = ⟨k, hk⟩
      · subst h2; simp
      · have : i.val ≠ k := fun e => h2 (Fin.ext e)
        simp [h1, h2, show ¬ i.val < k + 1 by omega]
  rw [prod_congr rfl fun i _ => e i, prod_mul_distrib, prod_ite_eq']; simp

theorem prod_lt_le {q : ℕ} (f g : Fin q → ℕ) (hf : ∀ i, f i ≤ g i) (hg : ∀ i, 1 ≤ g i) (k : ℕ) :
    (∏ i : Fin q, if i.val < k then f i else 1) ≤ ∏ i, g i :=
  prod_le_prod fun i _ => by split_ifs <;> simp [hf i, hg i]

def MuI {q d s : ℕ} (b φ : Co q d s → ZMod P) (ω : LI q d → Option (ZMod P)) (pt : Pat q d)
    (h l : ℕ) (σ0 : St) (k : ℕ) (τ : St) : Prop :=
  τ.reg rMu = (∏ j : Fin q, if j.val < k then cntM b φ ω pt j h l else 1) ∧
  (∀ y, y ∉ muW → τ.reg y = σ0.reg y) ∧ τ.arr = σ0.arr ∧ τ.pos = σ0.pos

theorem mu_eq {q d s : ℕ} (b φ : Co q d s → ZMod P) (ω : LI q d → Option (ZMod P)) (pt : Pat q d)
    (h l : ℕ) : (∏ j : Fin q, if j.val < q then cntM b φ ω pt j h l else 1) = mu b φ ω pt h l :=
  prod_congr rfl fun j _ => by simp [j.isLt]

/-- `muC`: `rMu = mu b φ ω pt h l`. -/
theorem muC_run {E : Env} {q d : ℕ} (s : ℕ) (pt : Pat q d) (aPhi aB aOm aF aG aPA aPE aRZ : ℕ)
    (b φ : Co q d s → ZMod P) (ω : LI q d → Option (ZMod P)) (σ : St) (h l : ℕ)
    (H : PassH E s pt P aOm ω σ) (hH : σ.reg rH = h)
    (hBz : σ.reg rBz = Bz s pt) (hHw : h * Bz s pt < 2 ^ E.w) (hBzw : Bz s pt < 2 ^ E.w)
    (hL : σ.reg rLl = l) (hlw : l < 2 ^ E.w)
    (hPhi : ∀ (j : Fin q) (i : Fin d), σ.arr aPhi (j.val * d + i.val) = (φ (.inl (j, i))).val)
    (hBa : ∀ (j : Fin q) (i : Fin d), σ.arr aB (j.val * d + i.val) = (b (.inl (j, i))).val)
    (hTF : ArrL aF kFn σ) (hTG : ArrL aG kGn σ)
    (hDA : ∀ j : Fin q, σ.arr aPA j.val = (pt j).2.1.val) (hDE : ∀ j : Fin q, σ.arr aPE j.val = (pt j).2.2.val)
    (hRZ : ∀ j : Fin q, σ.arr aRZ j.val = Rz s pt j) (hMw : ∏ j, Rz s pt j < 2 ^ E.w) :
    Runs E (muC aPhi aB aOm aF aG aPA aPE aRZ) σ fun τ c =>
      c ≤ q * (Rmax d * (d * 506 + 723) + 70) + 10 ∧
      τ.reg rMu = mu b φ ω pt h l ∧ (∀ y, y ∉ muW → τ.reg y = σ.reg y) ∧ τ.arr = σ.arr ∧
      τ.pos = σ.pos := by
  have hqw : q < 2 ^ E.w := by
    have h2 : q ≤ q * Cc d + 1 := by have := Nat.le_mul_of_pos_right q (Cc_pos d); omega
    have h3 : q * Cc d + 1 ≤ (nn (q := q) (d := d) s + 1) * (q * Cc d + 1) := Nat.le_mul_of_pos_left _ (by omega)
    have := H.hbB; omega
  have hR1 : ∀ j, 1 ≤ Rz s pt j := fun j => Nat.one_le_two_pow
  have hw2 : 2 ≤ 2 ^ E.w := le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) H.hw34)
  unfold muC
  refine runs_asg_seq (by okt []; omega) ?_
  refine runs_gen fun σ0 hσ0 => ?_
  have e0 : ∀ y, y ∉ muW → σ0.reg y = σ.reg y := fun y hy => by
    rw [← hσ0]; simp [St.set_reg, (not_muW hy).2.1]
  have a0 : σ0.arr = σ.arr := by rw [← hσ0]; simp
  have p0 : σ0.pos = σ.pos := by rw [← hσ0]; simp
  have sQ : σ0.reg rQ = q := by rw [e0 _ (by simp [muW])]; exact H.hq
  have sM : σ0.reg rMu = 1 := by rw [← hσ0]; simp
  clear hσ0
  refine runs_rep (by rw [sQ]; exact hqw) (Rmax d * (d * 506 + 723) + 60) (MuI b φ ω pt h l σ0) ?_ ?_ ?_
  · exact ⟨by simp [sM], fun y _ => rfl, rfl, rfl⟩
  · intro k hk τ hI
    rw [sQ] at hk
    obtain ⟨hmu, hfr, harr, hpos⟩ := hI
    have fr : ∀ y, y ∉ muW → (τ.set rPj k).reg y = σ.reg y := fun y hy => by
      rw [St.set_reg, if_neg (not_muW hy).2.2, hfr y hy, e0 y hy]
    have tA : (τ.set rPj k).arr = σ.arr := by simp [harr, a0]
    have H1 : PassH E s pt P aOm ω (τ.set rPj k) := H.congr tA (fun y hy => fr y (by
      rcases hy with h | h | h | h | h | h | h <;> subst h <;> simp [muW]))
    have hpk := prod_lt_le (fun j => cntM b φ ω pt j h l) (Rz s pt) (fun j => cntM_le b φ ω pt j h l) hR1 (k + 1)
    rw [prod_lt_succ _ k hk] at hpk
    beta_reduce at hpk
    have hpk0 := prod_lt_le (fun j => cntM b φ ω pt j h l) (Rz s pt) (fun j => cntM_le b φ ω pt j h l) hR1 k
    beta_reduce at hpk0
    refine runs_seq ((cntC_run s pt aPhi aB aOm aF aG aPA aPE aRZ b φ ω (τ.set rPj k) ⟨k, hk⟩ h l H1
      (by simp) (by rw [fr _ (by simp [muW])]; exact hH) (by rw [fr _ (by simp [muW])]; exact hBz) hHw hBzw
      (by rw [fr _ (by simp [muW])]; exact hL) hlw (fun i => by rw [tA]; exact hPhi _ i)
      (fun i => by rw [tA]; exact hBa _ i) (fun i hi => by rw [tA]; exact hTF i hi)
      (fun i hi => by rw [tA]; exact hTG i hi) (by rw [tA]; exact hDA _) (by rw [tA]; exact hDE _)
      (by rw [tA]; exact hRZ _)).mono ?_)
    intro τ1 c1 ⟨hc1, hcm1, hfr1, ha1, hp1⟩
    have tMu : τ1.reg rMu = ∏ j : Fin q, if j.val < k then cntM b φ ω pt j h l else 1 := by
      rw [hfr1 rMu (by simp [cnW])]; simp [hmu]
    have hck : cntM b φ ω pt ⟨k, hk⟩ h l < 2 ^ E.w := lt_of_le_of_lt (cntM_le b φ ω pt _ h l)
      (lt_of_le_of_lt (Rz_le s pt _) (by unfold Rmax; exact Nat.pow_lt_pow_right (by norm_num) H.hd2))
    refine runs_asg_seq (by okt [tMu, hcm1]; omega) ?_
    okt [tMu, hcm1]
    refine runs_skip ?_
    have hRz := Rz_le s pt ⟨k, hk⟩
    have : Rz s pt ⟨k, hk⟩ * (d * 506 + 723) ≤ Rmax d * (d * 506 + 723) := Nat.mul_le_mul_right _ hRz
    refine ⟨by simp only [ecost]; omega, ?_, ?_, ?_, ?_⟩
    · simp only [St.set_reg, reduceIte, Nat.reduceEqDiff]; rw [prod_lt_succ _ k hk]
    · intro y hy
      obtain ⟨h1, h2, -⟩ := not_muW hy
      rw [St.set_reg, if_neg h2, hfr1 y h1, fr y hy, e0 y hy]
    · simp [ha1, harr, a0]
    · simp [hp1, hpos]
  · intro τ c hc hI
    rw [sQ] at hc hI ⊢
    obtain ⟨hmu, hfr, harr, hpos⟩ := hI
    refine ⟨by
      have : q * (Rmax d * (d * 506 + 723) + 60 + 3) ≤ q * (Rmax d * (d * 506 + 723) + 70) :=
        Nat.mul_le_mul_left _ (by omega)
      simp only [ecost]; have := cc_lt_pow 1 1 (by norm_num); omega, ?_, ?_, by simp [harr, a0], by simp [hpos, p0]⟩
    · rw [St.set_reg, if_neg (by decide), hmu, mu_eq]
    · intro y hy
      rw [St.set_reg, if_neg (not_muW hy).2.2, hfr y hy, e0 y hy]

/-! ## The pattern of a frequency -/

set_option maxRecDepth 100000 in
theorem Dtnn_all' : Dtnn.all (fun v => decide (v ≤ 2 ^ 25)) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem Atnn_all' : Atnn.all (fun v => decide (v ≤ 2 ^ 25)) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem Etnn_all' : Etnn.all (fun v => decide (v ≤ 2 ^ 25)) = true := by decide +kernel

theorem tab_le25 (l : List ℕ) (h : l.all (fun v => decide (v ≤ 2 ^ 25)) = true) (a : ℕ) : l.getD a 0 ≤ 2 ^ 25 := by
  rw [List.all_eq_true] at h
  rw [List.getD_eq_getElem?_getD]
  cases hc : l[a]? with
  | none => simp
  | some v => have := h v (List.mem_of_getElem? hc); simpa using this

/-- The arc index of coordinate `(j, i)` at frequency `k`. -/
def aK {q d s : ℕ} (b φ : Co q d s → ZMod P) (k : ZMod P) (j : Fin q) (i : Fin d) : ℕ :=
  ((φ (.inl (j, i))).val + k.val * (b (.inl (j, i))).val) % P * 2048 / P

theorem aK_lt {q d s : ℕ} (b φ : Co q d s → ZMod P) (k : ZMod P) (j : Fin q) (i : Fin d) : aK b φ k j i < 2048 := by
  have hP0 : 0 < P := Nat.pos_of_ne_zero (NeZero.ne P)
  unfold aK
  rw [Nat.div_lt_iff_lt_mul hP0]
  have := Nat.mod_lt ((φ (.inl (j, i))).val + k.val * (b (.inl (j, i))).val) hP0
  nlinarith

theorem arc_xk {q d s : ℕ} (b φ : Co q d s → ZMod P) (k : ZMod P) (j : Fin q) (i : Fin d) :
    arc 2048 (SS.Fast.Checksum.blk (xk b φ k) j i) = aK b φ k j i := by
  unfold arc SS.Fast.Checksum.blk xk aK
  have e := hiArg (φ (.inl (j, i))) (b (.inl (j, i))) k.val
  rw [ZMod.natCast_zmod_val, Nat.mod_eq_of_lt (ZMod.val_lt k)] at e
  rw [e, cast_val]

theorem enc_bsum {d : ℕ} (f : ℕ → ℤ) (Tn : List ℕ) (hf : ∀ a < 2048, f a = (Tn.getD a 0 : ℤ) - 2 ^ 24)
    (hT : ∀ a, Tn.getD a 0 ≤ 2 ^ 25) (x : Fin d → ZMod P) (A : Fin d → ℕ) (hA : ∀ i, arc 2048 (x i) = A i)
    (hA5 : ∀ i, A i < 2048) : (enc d (bsum f x)).val = (∑ i, Tn.getD (A i) 0) + 2 ^ 24 * d := by
  have hS : bsum f x = ((∑ i, Tn.getD (A i) 0 : ℕ) : ℤ) - 2 ^ 24 * d := by
    unfold bsum
    rw [Nat.cast_sum, show (2 ^ 24 * d : ℤ) = ∑ _i : Fin d, (2 ^ 24 : ℤ) by simp; ring, ← sum_sub_distrib]
    exact sum_congr rfl fun i _ => by rw [hA i, hf _ (hA5 i)]
  have hle : (∑ i, Tn.getD (A i) 0) ≤ d * 2 ^ 25 := by
    have := sum_le_sum (s := univ) fun i _ => hT (A i); simpa using this
  unfold enc off Cc
  simp only
  rw [hS]
  have e : ((∑ i, Tn.getD (A i) 0 : ℕ) : ℤ) - 2 ^ 24 * d + 2 ^ 25 * d =
      (((∑ i, Tn.getD (A i) 0) + 2 ^ 24 * d : ℕ) : ℤ) := by push_cast; ring
  rw [e, Int.toNat_natCast, Nat.mod_eq_of_lt (by omega)]

/-- `patOf (xk b φ k) = pt` in natural numbers: the table sums of each block are the pattern digits. -/
theorem patOf_iff {q d s : ℕ} (b φ : Co q d s → ZMod P) (k : ZMod P) (pt : Pat q d) :
    patOf (xk b φ k) = pt ↔ ∀ j : Fin q,
      (∑ i, Dtnn.getD (aK b φ k j i) 0) + 2 ^ 24 * d = (pt j).1.val ∧
      (∑ i, Atnn.getD (aK b φ k j i) 0) + 2 ^ 24 * d = (pt j).2.1.val ∧
      (∑ i, Etnn.getD (aK b φ k j i) 0) + 2 ^ 24 * d = (pt j).2.2.val := by
  have hD := fun j => enc_bsum (d := d) Dz Dtnn (fun a ha => by rw [Dz_eq a ha, List.getD_eq_getElem _ _ (by
    rw [Dtnn_len]; exact ha)]) (tab_le25 _ Dtnn_all') (SS.Fast.Checksum.blk (xk b φ k) j) (aK b φ k j) (arc_xk b φ k j) (aK_lt b φ k j)
  have hA := fun j => enc_bsum (d := d) Az Atnn (fun a ha => by rw [Az_eq a ha, List.getD_eq_getElem _ _ (by
    rw [Atnn_len]; exact ha)]) (tab_le25 _ Atnn_all') (SS.Fast.Checksum.blk (xk b φ k) j) (aK b φ k j) (arc_xk b φ k j) (aK_lt b φ k j)
  have hE := fun j => enc_bsum (d := d) Ez Etnn (fun a ha => by rw [Ez_eq a ha, List.getD_eq_getElem _ _ (by
    rw [Etnn_len]; exact ha)]) (tab_le25 _ Etnn_all') (SS.Fast.Checksum.blk (xk b φ k) j) (aK b φ k j) (arc_xk b φ k j) (aK_lt b φ k j)
  rw [funext_iff]
  refine forall_congr' fun j => ?_
  unfold patOf
  rw [Prod.ext_iff, Prod.ext_iff, Fin.ext_iff, Fin.ext_iff, Fin.ext_iff, hD j, hA j, hE j]

end SS.Fast.Impl.HL

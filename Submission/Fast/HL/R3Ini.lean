import Submission.Fast.Numbers.R3Par
import Submission.Fast.HL.IniBase
import Submission.Fast.HL.WfB

/-!
# LM08-R3 Initialization Routine (`HL/R3Ini.lean`)

Clean, self-contained initialization for Route 3 (`0.48238 = 24119/50000`), with ZERO legacy
`Score`/`PatTab`/alias tables.

Starting from the state left by the input reader (`reg 0 = 0`, `reg 1 = 1`, `reg 2000 = n`,
`reg 2005 = t`, `arr 2200 j = a j`), `r3IniC` runs in `O(n²)` steps and sets up:
1. `r3IniPreC`: `log2 n` (`2201`), `30 * n` (`2202`), `log2 (30 * n)` (`2203`).
2. `iniAsgL r3IniL`: `FixH` registers (`510..513`), all `n`-dependent Pillar A registers
   (`hsN..hsEpsD`, `hsSMax..hsDGR3`), saved `FixH`/`dGR3` copies (`1712..1715`),
   `vecCode`/`blkC` registers (`1801, 1803..1810`), and Liu §5 `cfgR3` saved parameters (`1900..1907, 1910`).
3. `tabC 9 10`: fixed-point trig table `TabP E 9 10 (F_hs n) (F_hs n)`.
4. `hsE16TabC`: 16-entry unit-circle table `aHsE16Re/Im`.
5. `hsTwopiC`: `hsTwopi = zenc E.w (twopiF (F_hs n))`.
6. `hsWJCoreC`: quantized weight & prefix-sum tables `aHsWJ/aHsWJP`, `hsWJT`, `hsZpow`.
7. `hsRsTabC`: degree sample count & offset tables `aHsRs/aHsSkOff`, `hsSkTot`.
8. `r3WJP2C`: `hsWJP2 = 2 ^ bitsFor (wJ_tot (F_hs n) n)` via `O(F_hs n)` `hsLog2C`.
-/

open Finset SS.Fast SS.Fast.Det SS.Fast.Harmonic SS.Fast.Liu5 SS.Fast.Numbers

namespace SS.Fast.Impl.HL

/-! ## 1. Pure Expressions & Init Program `r3IniC` -/

def r3P2 (e : Ex) : Ex := .bin .shl (.k 1) e

def r3IniPreC : Cm :=
  .seq (iniLogC 2000 2201 2290)
  (.seq (.asg 2202 (.bin .mul (.k 30) (.r 2000)))
        (iniLogC 2202 2203 2290))

def r3IniPreW : List ℕ := [2201, 2202, 2203, 2290]

-- Derived pure expressions reading ONLY `[2000, 2005, 2201, 2202, 2203]`
def r3EF : Ex := .bin .div (.bin .mul (.k 11) (.r 2000)) (.k 5)
def r3EFH : Ex := .bin .add (.bin .shr (.bin .sub (.k 0) (.k 1)) (.k 1)) (.k 1)
def r3E4Lg1 : Ex := .bin .mul (.k 4) (.bin .add (.r 2201) (.k 1))
def r3EQmod : Ex := r3P2 r3E4Lg1
def r3EQSh : Ex := .bin .div (r3P2 r3EF) r3EQmod
def r3EEpsD : Ex := r3P2 (.bin .add (.bin .div (.r 2201) (.k 100)) (.k 1))
def r3ESMax : Ex := .bin .div (.bin .mul (.k 366) (.r 2000)) (.k 10000)
def r3EN2 : Ex := .bin .mul (.r 2000) (.r 2000)
def r3ETRec : Ex := .bin .mul (.k 3) (.r 2000)
def r3EMTay : Ex := .bin .mul (.k 2) (.r 2000)
def r3ELm : Ex := .bin .div (.bin .mul (.k 4823796) (.r 2000)) (.k 10000000)
def r3EKm : Ex := .bin .add (.r 2201) (.k 4)
def r3ELmKm : Ex := .bin .add r3ELm r3EKm
def r3ERm : Ex := r3P2 (.bin .add (.bin .div r3ELmKm (.k 2)) (.k 1))
def r3EKpr : Ex := .bin .mul (.k 128) (.r 2000)
def r3EFftK : Ex := .bin .add r3ELmKm (.k 2)
def r3EWBaseExp : Ex := .bin .div (.bin .mul (.k 4823794) (.r 2000)) (.k 10000000)
def r3EWBase : Ex := r3P2 r3EWBaseExp
def r3EShiftOut : Ex := r3P2 (.bin .sub r3EF (.bin .add (.r 2000) (.k 20)))
def r3EDGR3 : Ex := .bin .sub (.bin .add (.r 2000) (.k 20)) r3E4Lg1
def r3ECw : Ex := .bin .add (.bin .mul (.r 2000) (.r 2202)) (.k 1)
def r3EL0 : Ex := .bin .add (.bin .div (.bin .mul (.k 52325745) (.r 2000)) (.k 100000000)) (.k 1)
def r3EL0k0 : Ex := .bin .add r3EL0 r3EKm
def r3ER0 : Ex := r3P2 (.bin .add (.bin .div r3EL0k0 (.k 2)) (.k 1))
def r3ECapExp : Ex := .bin .add r3EWBaseExp (.k 1)
def r3ELogCap : Ex := .bin .add r3ECapExp (.k 1)
def r3Em : Ex := .bin .div (.bin .mul (.k 31909) (.r 2000)) (.k 100000)
def r3Ef : Ex := .bin .sub (.r 2000) (.bin .mul (.k 3) r3Em)
def r3ELogExt : Ex := .bin .add (.bin .add r3Em r3Ef) (.k 1)
def r3ECapMitm : Ex := r3P2 (.bin .sub r3Em (.bin .div (.bin .mul (.k 18) (.r 2000)) (.k 1000)))

def r3IniL : List (ℕ × Ex) :=
  -- FixH registers (510..513)
  [(510, r3EF), (511, r3P2 r3EF), (512, r3EFH), (513, r3EF),
   -- Pillar A n-dependent persistent registers
   (hsN, .r 2000), (hsF, r3EF), (hsQ2F, r3P2 r3EF), (hsQmod, r3EQmod),
   (hsQShift, r3EQSh), (hsEpsD, r3EEpsD),
   (hsSMax, r3ESMax), (hsKa, r3EN2), (hsTRec, r3ETRec), (hsMTay, r3EMTay),
   (hsLmP2, r3P2 r3ELm), (hsLmKmP2, r3P2 r3ELmKm), (hsRm, r3ERm), (hsKpr, r3EKpr),
   (hsFftK, r3EFftK), (hsFftN, r3P2 r3EFftK), (hsWBase, r3EWBase),
   (hsShiftOut, r3EShiftOut), (hsDGR3, r3EDGR3),
   -- Saved FixH + dGR3 copies for r3TgC
   (1712, r3EF), (1713, r3P2 r3EF), (1714, r3EF), (1715, r3EDGR3),
   -- vecCode + blkC registers (1801, 1803..1810)
   (1801, r3ECw),
   (1803, .bin .add (.r 2202) (.k 1)), (1804, .bin .add (.r 2203) (.k 1)),
   (1805, .r 2000), (1806, .r 2000),
   (1807, r3P2 r3EL0), (1808, r3P2 r3EL0k0), (1809, r3ER0), (1810, r3EN2),
   -- Liu §5 cfgR3 saved parameters (1900..1907, 1910)
   (1900, .bin .mul r3ECw (.r 2005)), (1901, r3P2 r3ECapExp), (1902, r3ELogCap),
   (1903, r3ELogExt), (1904, r3Em), (1905, r3Ef),
   (1906, r3EN2), (1907, r3ECapMitm), (1910, r3ECw)]

/-- Compute `hsWJP2 = 2 ^ bitsFor (wJ_tot (F_hs n) n)` in `O(F_hs n)` steps using `hsLog2C`. -/
def r3WJP2C : Cm :=
  .seq (.asg hmT1 (.bin .sub (.r hsWJT) (.k 1)))
  (.seq (hsLog2C hmT1 hmOut hmI hsF)
        (.asg hsWJP2 (.bin .shl (.k 1) (.bin .add (.r hmOut) (.k 1)))))

/-- Complete initialization program for Route 3 (`0.48238`). -/
def r3IniC : Cm :=
  .seq r3IniPreC
  (.seq (iniAsgL r3IniL)
  (.seq (tabC 9 10)
  (.seq hsE16TabC
  (.seq hsTwopiC
  (.seq hsWJCoreC
  (.seq hsRsTabC r3WJP2C))))))

/-- Worst-case step bound of `r3IniC` (quadratic in `n`). -/
def r3IniCost (n : ℕ) : ℕ :=
  1200 * n + iniCostL r3IniL + (11 * n / 5 * (33 * (11 * n / 5) + 110) + 60) + 31000

theorem r3IniPreC_wfB : wfcB 2300 r3IniPreC = true := by decide +kernel
theorem r3IniL_wfB : wfcB 2300 (iniAsgL r3IniL) = true := by decide +kernel
theorem r3TabC_wfB : wfcB 2300 (tabC 9 10) = true := by decide +kernel
theorem r3WJP2C_wfB : wfcB 2300 r3WJP2C = true := by decide +kernel

theorem r3IniC_wfB : wfcB 2300 r3IniC = true := by
  simp [r3IniC, wfcB, r3IniPreC_wfB, r3IniL_wfB, r3TabC_wfB, hsE16TabC_wfB, hsTwopiC_wfB,
    hsWJCoreC_wfB, hsRsTabC_wfB, r3WJP2C_wfB]

theorem r3IniL_ok : iniOkL (r3IniL.map Prod.fst) r3IniL = true := by decide +kernel
theorem r3IniL_nodup : (r3IniL.map Prod.fst).Nodup := by decide +kernel

/-- `r3IniCost n` is polynomial (`r3TmN r3IniCost 0`). -/
theorem r3TmN_iniCost : r3TmN r3IniCost 0 := by
  have hbd : ∀ n, r3IniCost n ≤ (iniCostL r3IniL + 35000) * (n + 1) * (n + 1) := fun n => by
    unfold r3IniCost
    have h1 : 11 * n / 5 ≤ 3 * n := by omega
    have h2 : 11 * n / 5 * (33 * (11 * n / 5) + 110) ≤ 3 * n * (99 * n + 110) := Nat.mul_le_mul h1 (by omega)
    have h3 : 1 ≤ (n + 1) * (n + 1) := Nat.mul_pos (by omega) (by omega)
    have h5 : 1200 * n + 3 * n * (99 * n + 110) + 31060 ≤ 35000 * ((n + 1) * (n + 1)) := by
      have e1 : 1200 * n + 3 * n * (99 * n + 110) + 31060 = 297 * (n * n) + 1530 * n + 31060 := by ring
      have e2 : 35000 * ((n + 1) * (n + 1)) = 35000 * (n * n) + 70000 * n + 35000 := by ring
      omega
    have h4 : iniCostL r3IniL ≤ iniCostL r3IniL * ((n + 1) * (n + 1)) := Nat.le_mul_of_pos_right _ h3
    generalize iniCostL r3IniL = C1 at h4 ⊢
    calc 1200 * n + C1 + (11 * n / 5 * (33 * (11 * n / 5) + 110) + 60) + 31000
        ≤ C1 + (1200 * n + 3 * n * (99 * n + 110) + 31060) := by omega
      _ ≤ C1 * ((n + 1) * (n + 1)) + 35000 * ((n + 1) * (n + 1)) := Nat.add_le_add h4 h5
      _ = (C1 + 35000) * (n + 1) * (n + 1) := by ring
  refine r3TmN_mono hbd ?_
  have h1 : r3TmN (fun n => n + 1) 0 := r3TmN_add_le 0 r3TmN_id (r3TmN_c 1) le_rfl le_rfl
  exact r3TmN_mul_le 0 (r3TmN_mul_le 0 (r3TmN_c _) h1 (by norm_num)) h1 (by norm_num)

/-! ## 2. Postcondition Structure `R3IniPost` -/

/-- Registers initialized by `r3IniL` plus `(0, 1, 2000, 2005)` that must be preserved across
`tabC 9 10`, `hsE16TabC`, `hsTwopiC`, `hsWJCoreC`, `hsRsTabC`, `r3WJP2C`. -/
def r3IniBaseKeep : List ℕ :=
  [0, 1, 510, 511, 512, 513, hsN, hsF, hsQ2F, hsQmod, hsQShift, hsEpsD,
   hsSMax, hsKa, hsTRec, hsMTay, hsLmP2, hsLmKmP2, hsRm, hsKpr, hsFftK, hsFftN,
   hsWBase, hsShiftOut, hsDGR3, 1712, 1713, 1714, 1715,
   1801, 1803, 1804, 1805, 1806, 1807, 1808, 1809, 1810,
   1900, 1901, 1902, 1903, 1904, 1905, 1906, 1907, 1910, 2000, 2005]

private theorem r3Tab_pres : (wr (tabC 9 10)).all (fun y => decide (y ∉ r3IniBaseKeep)) = true := by decide +kernel
private theorem r3E16_pres : (wr hsE16TabC).all (fun y => decide (y ∉ r3IniBaseKeep ∨ y = 510 ∨ y = 511 ∨ y = 513)) = true := by decide +kernel
private theorem r3WJ_pres : (wr hsWJCoreC).all (fun y => decide (y ∉ r3IniBaseKeep ++ [hsTwopi])) = true := by decide +kernel
private theorem r3Rs_pres : (wr hsRsTabC).all (fun y => decide (y ∉ r3IniBaseKeep ++ [hsTwopi, hsWJT, hsZpow])) = true := by decide +kernel
private theorem r3WJP2_pres : (wr r3WJP2C).all (fun y => decide (y ∉ r3IniBaseKeep ++ [hsTwopi, hsWJT, hsZpow, hsSkTot])) = true := by decide +kernel

/-- Complete postcondition established by `r3IniC` (all Pillar A tables + FixH/Pillar A/Vec/Blk/Liu5 regs). -/
structure R3IniPost (E : Env) (n t : ℕ) (a : ℕ → ℕ) (τ : St) : Prop where
  r0 : τ.reg 0 = 0
  r1 : τ.reg 1 = 1
  rn : τ.reg 2000 = n
  rt : τ.reg 2005 = t
  hin : ∀ j < n, τ.arr 2200 j = a j
  -- Precomputed Pillar A tables (`arr 9, 10, 130..135`)
  tabP : TabP E 9 10 (F_hs n) (F_hs n) τ
  hE16 : ∀ j < 16, τ.arr aHsE16Re j = zenc E.w (e16Tab j).1 ∧ τ.arr aHsE16Im j = zenc E.w (e16Tab j).2
  hWJ : ∀ j ≤ n, τ.arr aHsWJ j = wJ (F_hs n) j
  hWJP : ∀ j ≤ n, τ.arr aHsWJP j = wJPref (F_hs n) j
  hRs : ∀ s ≤ sMaxR3 n, τ.arr aHsRs s = RsNat n s ∧ τ.arr aHsSkOff s = ∑ r ∈ range s, RsNat n r
  -- FixH registers (`510..513`)
  fix : FixH E τ (F_hs n) (F_hs n)
  -- Pillar A n-dependent persistent registers (`700..722, 732`)
  rN : τ.reg hsN = n
  rF : τ.reg hsF = F_hs n
  rQ2F : τ.reg hsQ2F = 2 ^ F_hs n
  rQmod : τ.reg hsQmod = Qmod n
  rQSh : τ.reg hsQShift = 2 ^ F_hs n / Qmod n
  rEpsD : τ.reg hsEpsD = epsDen n
  rTwopi : τ.reg hsTwopi = zenc E.w (twopiF (F_hs n))
  rWJT : τ.reg hsWJT = wJ_tot (F_hs n) n
  rWJP2 : τ.reg hsWJP2 = 2 ^ bitsFor (wJ_tot (F_hs n) n)
  rZpow : τ.reg hsZpow = ZpowF (F_hs n) n
  rSMax : τ.reg hsSMax = sMaxR3 n
  rKa : τ.reg hsKa = KaR3 n
  rTRec : τ.reg hsTRec = TRecR3 n
  rMTay : τ.reg hsMTay = tayDegR3 n
  rLmP2 : τ.reg hsLmP2 = 2 ^ LmR3 n
  rLmKmP2 : τ.reg hsLmKmP2 = 2 ^ (LmR3 n + kmR3 n)
  rRm : τ.reg hsRm = r3Rm n
  rKpr : τ.reg hsKpr = KprimeR3 n
  rFftK : τ.reg hsFftK = fftExpR3 n
  rFftN : τ.reg hsFftN = 2 ^ fftExpR3 n
  rWBase : τ.reg hsWBase = WBase n
  rShiftOut : τ.reg hsShiftOut = 2 ^ (F_hs n - (n + 20))
  rDGR3 : τ.reg hsDGR3 = dGR3 n
  rSkTot : τ.reg hsSkTot = hsSkTotVal n
  -- Saved FixH + dGR3 copies (`1712..1715`)
  t_svF : τ.reg 1712 = F_hs n
  t_svQ : τ.reg 1713 = 2 ^ F_hs n
  t_svL : τ.reg 1714 = F_hs n
  t_svDG : τ.reg 1715 = dGR3 n
  -- vecCode + blkC registers (`1801, 1803..1810`)
  t_tpN : τ.reg 1801 = n * r3Nv n + 1
  t_VM : τ.reg 1803 = r3Nv n + 1
  t_VL : τ.reg 1804 = r3Lv n
  t_VK : τ.reg 1805 = n
  t_Vn : τ.reg 1806 = n
  t_tA : τ.reg 1807 = 2 ^ r3L0 n
  t_tB : τ.reg 1808 = 2 ^ (r3L0 n + r3k0 n)
  t_tR : τ.reg 1809 = r3R0 n
  t_tK : τ.reg 1810 = n ^ 2
  -- Liu §5 cfgR3 saved parameters (`1900..1907, 1910`)
  t_sCs : τ.reg 1900 = (n * r3Nv n + 1) * t
  t_sCap : τ.reg 1901 = capR3 n
  t_sLogCap : τ.reg 1902 = r3LogCapN n
  t_sLogExt : τ.reg 1903 = r3LogExtN n
  t_sm : τ.reg 1904 = mBlock cfgR3 n
  t_sf : τ.reg 1905 = n - 3 * mBlock cfgR3 n
  t_sKa : τ.reg 1906 = n ^ 2
  t_sCapM : τ.reg 1907 = l5CapMitm n
  t_sCw : τ.reg 1910 = n * r3Nv n + 1

/-! ## 3. Correctness Proof (`r3IniC_den`) -/

section IniProofs
variable {E : Env}

private theorem r3_ev_p2 {σ : St} {e : Ex} {x : ℕ} (he : ev E σ e = x) (h : 2 ^ x < 2 ^ E.w) :
    ev E σ (r3P2 e) = 2 ^ x := by
  have h1 : 1 < 2 ^ E.w := lt_of_le_of_lt Nat.one_le_two_pow h
  rw [r3P2, ev_shl (ev_k h1) he (by rw [one_mul]; exact h), one_mul]

private theorem r3_ev_fh {σ : St} (hw : 2 ≤ E.w) : ev E σ r3EFH = 2 ^ (E.w - 1) := by
  have h1 : 1 < 2 ^ E.w := Nat.one_lt_two_pow (by omega)
  have e2w : 2 ^ E.w = 2 * 2 ^ (E.w - 1) := by
    cases hw' : E.w with
    | zero => omega
    | succ k => simp [pow_succ']
  have h01 : opv E.w .sub 0 1 = 2 ^ E.w - 1 := by
    simp only [opv]; rw [Nat.add_zero, Nat.mod_eq_of_lt (by omega)]
  have hshr : opv E.w .shr (2 ^ E.w - 1) 1 = 2 ^ (E.w - 1) - 1 := by
    simp only [opv, Nat.shiftRight_eq_div_pow, pow_one]
    have hp : 1 ≤ 2 ^ (E.w - 1) := Nat.one_le_two_pow
    rw [e2w]; omega
  simp only [r3EFH, ev, Nat.zero_mod, Nat.mod_eq_of_lt h1, h01, hshr]
  rw [opv_add (by have : 1 ≤ 2 ^ (E.w - 1) := Nat.one_le_two_pow; omega)]
  have : 1 ≤ 2 ^ (E.w - 1) := Nat.one_le_two_pow
  omega

/-- Stage 1 correctness (`r3IniPreC`). -/
private theorem r3IniPreC_den (n : ℕ) (σ : St)
    (hn : 2 ^ 100 ≤ n) (hw : 4 * n + 7 ≤ E.w) (rN : σ.reg 2000 = n) :
    ∃ τ c, den E r3IniPreC σ = (.ok τ, c) ∧ c ≤ 600 * n + 85 ∧
      τ.reg 2000 = n ∧ τ.reg 2201 = Nat.log2 n ∧ τ.reg 2202 = 30 * n ∧
      τ.reg 2203 = Nat.log2 (30 * n) ∧
      (∀ y, y ∉ r3IniPreW → τ.reg y = σ.reg y) ∧ τ.arr = σ.arr ∧ τ.pos = σ.pos := by
  have hpw : ∀ k, k ≤ 4 * n + 6 → 2 ^ k < 2 ^ E.w := fun k hk =>
    Nat.pow_lt_pow_right (by norm_num) (by omega)
  have hnw : n < 2 ^ E.w := lt_trans Nat.lt_two_pow_self (hpw n (by omega))
  have h30n : 30 * n < 2 ^ E.w := by
    have : 30 * n ≤ 2 ^ (n + 5) := by
      calc 30 * n ≤ 2 ^ 5 * 2 ^ n := Nat.mul_le_mul (by norm_num) Nat.lt_two_pow_self.le
        _ = 2 ^ (n + 5) := by rw [← pow_add, add_comm]
    exact lt_of_le_of_lt this (hpw (n + 5) (by omega))
  obtain ⟨τ1, c1, d1, hc1, r1_lg, fr1, a1, p1⟩ :=
    iniLogC_den (E := E) σ 2000 2201 2290 n (by decide) (by decide) (by decide) (by omega) rN hnw
  set τ2 := τ1.set 2202 (30 * n)
  have d2 : den E (.asg 2202 (.bin .mul (.k 30) (.r 2000))) τ1 = (.ok τ2, ecost (.bin .mul (.k 30) (.r 2000)) + 1) :=
    den_asg_eq rfl (ev_mul (ev_k (by have := hpw 10 (by omega); omega))
      (ev_r' ((fr1 2000 (by decide) (by decide)).trans rN) hnw) h30n) h30n
  have hc2 : ecost (.bin .mul (.k 30) (.r 2000)) + 1 ≤ 70 := by
    have := cc_le 30; simp only [ecost]; omega
  obtain ⟨τ3, c3, d3, hc3, r3_lg, fr3, a3, p3⟩ :=
    iniLogC_den (E := E) τ2 2202 2203 2290 (30 * n) (by decide) (by decide) (by decide) (by omega)
      (by simp [τ2]) h30n
  refine ⟨τ3, c1 + (ecost (.bin .mul (.k 30) (.r 2000)) + 1 + c3), den_seq d1 (den_seq d2 d3), by omega,
    by rw [fr3 2000 (by decide) (by decide)]; simp [τ2, fr1 2000 (by decide) (by decide), rN],
    by rw [fr3 2201 (by decide) (by decide)]; simp [τ2, r1_lg],
    by rw [fr3 2202 (by decide) (by decide)]; simp [τ2],
    r3_lg, ?_, by rw [a3, show τ2.arr = τ1.arr from rfl, a1], by rw [p3, show τ2.pos = τ1.pos from rfl, p1]⟩
  intro y hy
  simp only [r3IniPreW, List.mem_cons, List.not_mem_nil, or_false, not_or] at hy
  obtain ⟨h1, h2, h3, h90⟩ := hy
  rw [fr3 y h3 h90]
  simp only [τ2, St.set_reg, h2, ↓reduceIte]
  exact fr1 y h1 h90

set_option maxHeartbeats 600000 in
/-- **Main correctness theorem for `r3IniC`**: from `BrPost` (`reg 0=0, 1=1, 2000=n, 2005=t, arr 2200=a`),
`r3IniC` runs in `≤ r3IniCost n` steps, establishes `R3IniPost`, and preserves `pos` and arrays outside
`[9, 10, aHsE16Re, aHsE16Im, aHsE16TmpRe, aHsE16TmpIm, aHsWJ, aHsWJP, aHsRs, aHsSkOff]`. -/
theorem r3IniC_den (n b t : ℕ) (a : ℕ → ℕ) (σ : St)
    (hn : 2 ^ 100 ≤ n) (hA : 1 ≤ E.A) (hA_ub : E.A ≤ 2 ^ 12)
    (hw : 4 * n + 4 * b + 7 ≤ E.w) (hbig : 12 * n ≤ 25 * b) (ht : t < 2 ^ b)
    (r0 : σ.reg 0 = 0) (r1 : σ.reg 1 = 1) (rN : σ.reg 2000 = n) (rt : σ.reg 2005 = t)
    (ha : ∀ j < n, σ.arr 2200 j = a j) :
    ∃ τ c, den E r3IniC σ = (.ok τ, c) ∧ c ≤ r3IniCost n ∧
      R3IniPost E n t a τ ∧
      (∀ ar, ar ∉ [9, 10, aHsE16Re, aHsE16Im, aHsE16TmpRe, aHsE16TmpIm, aHsWJ, aHsWJP, aHsRs, aHsSkOff] →
        τ.arr ar = σ.arr ar) ∧
      τ.pos = σ.pos := by
  have hn20 : 2 ^ 20 ≤ n := le_trans (by norm_num) hn
  have hlog := r3_logn n hn
  have hlog2 := r3_log2_small n hn20
  have hw592 : 592 * n / 100 + 7 ≤ E.w := by omega
  have hpw : ∀ k, k ≤ 4 * n + 4 * b + 6 → 2 ^ k < 2 ^ E.w := fun k hk =>
    Nat.pow_lt_pow_right (by norm_num) (by omega)
  have hpw5 : ∀ k, k ≤ 592 * n / 100 + 6 → 2 ^ k < 2 ^ E.w := fun k hk =>
    Nat.pow_lt_pow_right (by norm_num) (by omega)
  have hlt : ∀ x k, x ≤ 2 ^ k → k ≤ 4 * n + 4 * b + 6 → x < 2 ^ E.w := fun x k hx hk =>
    lt_of_le_of_lt hx (hpw k hk)
  have hnn : n ≤ 2 ^ n := Nat.lt_two_pow_self.le
  have hnlg : n ≤ 2 ^ (Nat.log2 n + 1) := Nat.lt_log2_self.le
  have hnw : n < 2 ^ E.w := hlt n n hnn (by omega)
  have h1w : 1 < 2 ^ E.w := hpw 0 (by omega)
  have hN_pow : ∀ k, n ^ k ≤ 2 ^ (k * (Nat.log2 n + 1)) := fun k => by
    rw [mul_comm, pow_mul]; exact Nat.pow_le_pow_left hnlg k
  -- Stage 1: `r3IniPreC`
  obtain ⟨τ1, c1, d1, hc1, r1_N, r1_lg, r1_30, r1_lv, fr1, a1, p1⟩ :=
    r3IniPreC_den (E := E) n σ hn (by omega) rN
  -- Stage 2: `iniAsgL r3IniL`
  have d2 : den E (iniAsgL r3IniL) τ1 = (.ok (iniSetL E τ1 τ1 r3IniL), iniCostL r3IniL) :=
    iniAsgL_den τ1 (r3IniL.map Prod.fst) r3IniL τ1 (iniOkL_mem r3IniL_ok) (fun _ _ => rfl)
      (fun p hp => List.mem_map_of_mem hp)
  set τ2 := iniSetL E τ1 τ1 r3IniL
  -- Evaluate all shared expressions on `τ1`
  have evN : ev E τ1 (.r 2000) = n := ev_r' r1_N hnw
  have ht_w : t < 2 ^ E.w := lt_trans ht (hpw b (by omega))
  have eT : ev E τ1 (.r 2005) = t := ev_r' ((fr1 2005 (by decide)).trans rt) ht_w
  have hlg_w : Nat.log2 n < 2 ^ E.w := lt_of_le_of_lt (Nat.log2_le_self n) hnw
  have eLg : ev E τ1 (.r 2201) = Nat.log2 n := ev_r' r1_lg hlg_w
  have h30n_w : 30 * n < 2 ^ E.w := hlt (30 * n) (n + 5)
    (by calc 30 * n ≤ 2 ^ 5 * 2 ^ n := Nat.mul_le_mul (by norm_num) hnn
          _ = 2 ^ (n + 5) := by rw [← pow_add, add_comm]) (by omega)
  have e30 : ev E τ1 (.r 2202) = 30 * n := ev_r' r1_30 h30n_w
  have hlv_w : Nat.log2 (30 * n) < 2 ^ E.w := lt_of_le_of_lt (Nat.log2_le_self _) h30n_w
  have eLv : ev E τ1 (.r 2203) = Nat.log2 (30 * n) := ev_r' r1_lv hlv_w
  have hk_w : ∀ k, k ≤ 100000000 → k < 2 ^ E.w := fun k hk => hlt k 27 (by omega) (by omega)
  have hcn_w : ∀ c, c ≤ 100000000 → c * n < 2 ^ E.w := fun c hc => hlt (c * n) (n + 27)
    (by calc c * n ≤ 2 ^ 27 * 2 ^ n := Nat.mul_le_mul (by omega) hnn
          _ = 2 ^ (n + 27) := by rw [← pow_add, add_comm]) (by omega)
  have hF_w : F_hs n < 2 ^ E.w := hlt (F_hs n) (n + 2) (by unfold F_hs; rw [pow_add]; norm_num; omega) (by omega)
  have eF : ev E τ1 r3EF = F_hs n :=
    ev_div (ev_mul (ev_k (hk_w 11 (by omega))) evN (hcn_w 11 (by omega))) (ev_k (hk_w 5 (by omega)))
  have h2F_w : 2 ^ F_hs n < 2 ^ E.w := hpw (F_hs n) (by unfold F_hs; omega)
  have e2F : ev E τ1 (r3P2 r3EF) = 2 ^ F_hs n := r3_ev_p2 eF h2F_w
  have eFH : ev E τ1 r3EFH = 2 ^ (E.w - 1) := r3_ev_fh (by omega)
  have h4Lg1_le : 4 * (Nat.log2 n + 1) ≤ n := by omega
  have e4Lg1 : ev E τ1 r3E4Lg1 = 4 * (Nat.log2 n + 1) :=
    ev_mul (ev_k (hk_w 4 (by omega))) (ev_add eLg (ev_k h1w) (by omega)) (by omega)
  have hQmod_w : Qmod n < 2 ^ E.w := hpw (4 * (Nat.log2 n + 1)) (by omega)
  have eQmod : ev E τ1 r3EQmod = Qmod n := r3_ev_p2 e4Lg1 hQmod_w
  have hQSh_w : 2 ^ F_hs n / Qmod n < 2 ^ E.w := lt_of_le_of_lt (Nat.div_le_self _ _) h2F_w
  have eQSh : ev E τ1 r3EQSh = 2 ^ F_hs n / Qmod n := ev_div e2F eQmod
  have hEps_le : epsDen n ≤ 2 * n := by
    unfold epsDen
    have h1 : 2 ^ (Nat.log2 n / 100) ≤ 2 ^ Nat.log2 n := Nat.pow_le_pow_right (by norm_num) (Nat.div_le_self _ _)
    have h2 : 2 ^ Nat.log2 n ≤ n := Nat.log2_self_le (by omega)
    rw [pow_succ]; omega
  have hEps_w : epsDen n < 2 ^ E.w := lt_of_le_of_lt hEps_le (hcn_w 2 (by omega))
  have eEpsD : ev E τ1 r3EEpsD = epsDen n :=
    r3_ev_p2 (ev_add (ev_div eLg (ev_k (hk_w 100 (by omega)))) (ev_k h1w) (by omega)) hEps_w
  have hSMax_w : sMaxR3 n < 2 ^ E.w := by unfold sMaxR3; omega
  have eSMax : ev E τ1 r3ESMax = sMaxR3 n :=
    ev_div (ev_mul (ev_k (hk_w 366 (by omega))) evN (hcn_w 366 (by omega))) (ev_k (hk_w 10000 (by omega)))
  have hN2_w : n ^ 2 < 2 ^ E.w := hlt (n ^ 2) (2 * n) (by rw [sq, two_mul, pow_add]; exact Nat.mul_le_mul hnn hnn) (by omega)
  have eN2 : ev E τ1 r3EN2 = n ^ 2 := by rw [sq]; exact ev_mul evN evN (by rw [← sq]; exact hN2_w)
  have hTRec_w : TRecR3 n < 2 ^ E.w := hcn_w 3 (by omega)
  have eTRec : ev E τ1 r3ETRec = TRecR3 n := ev_mul (ev_k (hk_w 3 (by omega))) evN hTRec_w
  have hMTay_w : tayDegR3 n < 2 ^ E.w := hcn_w 2 (by omega)
  have eMTay : ev E τ1 r3EMTay = tayDegR3 n := ev_mul (ev_k (hk_w 2 (by omega))) evN hMTay_w
  have hLm_le : LmR3 n ≤ n := by unfold LmR3; omega
  have eLm : ev E τ1 r3ELm = LmR3 n :=
    ev_div (ev_mul (ev_k (hk_w 4823796 (by omega))) evN (hcn_w 4823796 (by omega))) (ev_k (hk_w 10000000 (by omega)))
  have hKm_le : kmR3 n ≤ n := by unfold kmR3; omega
  have eKm : ev E τ1 r3EKm = kmR3 n := ev_add eLg (ev_k (hk_w 4 (by omega))) (by omega)
  have hLmKm_le : LmR3 n + kmR3 n ≤ 2 * n := by omega
  have eLmKm : ev E τ1 r3ELmKm = LmR3 n + kmR3 n := ev_add eLm eKm (by omega)
  have hLmP2_w : 2 ^ LmR3 n < 2 ^ E.w := hpw _ (by omega)
  have eLmP2 : ev E τ1 (r3P2 r3ELm) = 2 ^ LmR3 n := r3_ev_p2 eLm hLmP2_w
  have hLmKmP2_w : 2 ^ (LmR3 n + kmR3 n) < 2 ^ E.w := hpw _ (by omega)
  have eLmKmP2 : ev E τ1 (r3P2 r3ELmKm) = 2 ^ (LmR3 n + kmR3 n) := r3_ev_p2 eLmKm hLmKmP2_w
  have hRm_w : r3Rm n < 2 ^ E.w := hpw _ (by omega)
  have eRm : ev E τ1 r3ERm = r3Rm n :=
    r3_ev_p2 (ev_add (ev_div eLmKm (ev_k (hk_w 2 (by omega)))) (ev_k h1w) (by omega)) hRm_w
  have hKpr_w : KprimeR3 n < 2 ^ E.w := hcn_w 128 (by omega)
  have eKpr : ev E τ1 r3EKpr = KprimeR3 n := ev_mul (ev_k (hk_w 128 (by omega))) evN hKpr_w
  have hFftK_le : fftExpR3 n ≤ 2 * n + 2 := by unfold fftExpR3; omega
  have eFftK : ev E τ1 r3EFftK = fftExpR3 n := ev_add eLmKm (ev_k (hk_w 2 (by omega))) (by omega)
  have hFftN_w : 2 ^ fftExpR3 n < 2 ^ E.w := hpw _ (by omega)
  have eFftN : ev E τ1 (r3P2 r3EFftK) = 2 ^ fftExpR3 n := r3_ev_p2 eFftK hFftN_w
  have eWBaseExp : ev E τ1 r3EWBaseExp = 4823794 * n / 10000000 :=
    ev_div (ev_mul (ev_k (hk_w 4823794 (by omega))) evN (hcn_w 4823794 (by omega))) (ev_k (hk_w 10000000 (by omega)))
  have hWBase_w : WBase n < 2 ^ E.w := hpw _ (by omega)
  have eWBase : ev E τ1 r3EWBase = WBase n := r3_ev_p2 eWBaseExp hWBase_w
  have hN20_w : n + 20 < 2 ^ E.w := lt_of_le_of_lt (by omega : n + 20 ≤ 2 * n) (hcn_w 2 (by omega))
  have eN20 : ev E τ1 (.bin .add (.r 2000) (.k 20)) = n + 20 := ev_add evN (ev_k (hk_w 20 (by omega))) hN20_w
  have hShiftOut_w : 2 ^ (F_hs n - (n + 20)) < 2 ^ E.w := hpw _ (by unfold F_hs; omega)
  have eShiftOut : ev E τ1 r3EShiftOut = 2 ^ (F_hs n - (n + 20)) :=
    r3_ev_p2 (ev_sub eF eN20 (by unfold F_hs; omega) hF_w) hShiftOut_w
  have hDGR3_w : dGR3 n < 2 ^ E.w := lt_of_le_of_lt (Nat.sub_le _ _) hN20_w
  have eDGR3 : ev E τ1 r3EDGR3 = dGR3 n := ev_sub eN20 e4Lg1 (by omega) hN20_w
  have hCw_le : n * (30 * n) + 1 ≤ 2 ^ (2 * n + 6) := by
    have hsq : n * n ≤ 2 ^ (2 * n) := by rw [two_mul, pow_add]; exact Nat.mul_le_mul hnn hnn
    have hn1 : 1 ≤ n := by omega
    have h1n : 1 ≤ n * n := Nat.mul_le_mul hn1 hn1
    have h30 : n * (30 * n) = 30 * (n * n) := by ring
    have h1 : n * (30 * n) + 1 ≤ 64 * (n * n) := by linarith only [h1n, h30]
    calc n * (30 * n) + 1 ≤ 2 ^ 6 * 2 ^ (2 * n) := h1.trans (Nat.mul_le_mul_left _ hsq)
      _ = 2 ^ (2 * n + 6) := by rw [← pow_add, add_comm]
  have hCw_w : n * r3Nv n + 1 < 2 ^ E.w := hlt _ (2 * n + 6) hCw_le (by omega)
  have eCw : ev E τ1 r3ECw = n * r3Nv n + 1 :=
    ev_add (ev_mul evN e30 (lt_trans (Nat.lt_succ_self _) hCw_w)) (ev_k h1w) hCw_w
  have hCs_w : (n * r3Nv n + 1) * t < 2 ^ E.w := by
    have : (n * r3Nv n + 1) * t ≤ 2 ^ (2 * n + 6 + b) := by rw [pow_add]; exact Nat.mul_le_mul hCw_le ht.le
    exact hlt _ (2 * n + 6 + b) this (by omega)
  have eCs : ev E τ1 (.bin .mul r3ECw (.r 2005)) = (n * r3Nv n + 1) * t := ev_mul eCw eT hCs_w
  have hL0_le : r3L0 n ≤ n := by unfold r3L0 Liu5.L0R3; omega
  have eL0 : ev E τ1 r3EL0 = r3L0 n :=
    ev_add (ev_div (ev_mul (ev_k (hk_w 52325745 (by omega))) evN (hcn_w 52325745 (by omega)))
      (ev_k (hk_w 100000000 (by omega)))) (ev_k h1w) (by omega)
  have hL0k0_le : r3L0 n + r3k0 n ≤ 2 * n := by unfold r3k0 k0R3; omega
  have eL0k0 : ev E τ1 r3EL0k0 = r3L0 n + r3k0 n := ev_add eL0 eKm (by omega)
  have eR0 : ev E τ1 r3ER0 = r3R0 n :=
    r3_ev_p2 (ev_add (ev_div eL0k0 (ev_k (hk_w 2 (by omega)))) (ev_k h1w) (by omega)) (hpw _ (by omega))
  have eCapExp : ev E τ1 r3ECapExp = 4823794 * n / 10000000 + 1 := ev_add eWBaseExp (ev_k h1w) (by omega)
  have hCapR3_w : capR3 n < 2 ^ E.w := hpw _ (by omega)
  have eCapR3 : ev E τ1 (r3P2 r3ECapExp) = capR3 n := r3_ev_p2 eCapExp hCapR3_w
  have hLogCap_w : r3LogCapN n < 2 ^ E.w := by unfold r3LogCapN; omega
  have eLogCap : ev E τ1 r3ELogCap = r3LogCapN n := by
    have heq : r3LogCapN n = (4823794 * n / 10000000 + 1) + 1 := by unfold r3LogCapN; omega
    rw [heq]; exact ev_add eCapExp (ev_k h1w) (by omega)
  have hm_le : mBlock cfgR3 n ≤ n := by unfold mBlock cfgR3; dsimp only; omega
  have evM : ev E τ1 r3Em = mBlock cfgR3 n :=
    ev_div (ev_mul (ev_k (hk_w 31909 (by omega))) evN (hcn_w 31909 (by omega))) (ev_k (hk_w 100000 (by omega)))
  have h3m_le : 3 * mBlock cfgR3 n ≤ n := by unfold mBlock cfgR3; dsimp only; omega
  have eF_blk : ev E τ1 r3Ef = n - 3 * mBlock cfgR3 n :=
    ev_sub evN (ev_mul (ev_k (hk_w 3 (by omega))) evM (by omega)) h3m_le hnw
  have hLogExt_w : r3LogExtN n < 2 ^ E.w := by unfold r3LogExtN; omega
  have eLogExt : ev E τ1 r3ELogExt = r3LogExtN n := ev_add (ev_add evM eF_blk (by omega)) (ev_k h1w) hLogExt_w
  have hCapM_w : l5CapMitm n < 2 ^ E.w := hpw _ (by unfold mBlock cfgR3; dsimp only; omega)
  have eCapM : ev E τ1 r3ECapMitm = l5CapMitm n := by
    have h18 := ev_div (ev_mul (ev_k (hk_w 18 (by omega))) evN (hcn_w 18 (by omega))) (ev_k (hk_w 1000 (by omega)))
    have hsub := ev_sub evM h18 (by unfold mBlock cfgR3; dsimp only; omega) (by omega)
    exact r3_ev_p2 hsub hCapM_w
  have lk2 : ∀ y e v, r3IniL.lookup y = some e → ev E τ1 e = v → v < 2 ^ E.w → τ2.reg y = v := fun y e v hlk he hv => by
    rw [iniSetL_lookup τ1 y e r3IniL τ1 r3IniL_nodup hlk, he, Nat.mod_eq_of_lt hv]
  have out2 : ∀ y, y ∉ r3IniL.map Prod.fst → τ2.reg y = τ1.reg y := fun y hy => iniSetL_out τ1 y r3IniL τ1 hy
  -- Stage 3: `tabC 9 10` at `(F_hs n, F_hs n)`
  have hAF : E.A * (F_hs n + 2) ≤ 2 ^ (E.w - 1) := by
    have : F_hs n + 2 ≤ 4 * n := by unfold F_hs; omega
    exact r3_pwA hA_ub (this.trans (r3_mul (show 4 ≤ 2 ^ 2 by norm_num) hnn)) (by omega)
  obtain ⟨τ3, c3, d3, hc3, hTabP3, a3, fr3, p3⟩ :=
    tabC_den E τ2 9 10 (F_hs n) (F_hs n) (by decide) (by omega) hAF (by unfold F_hs; omega) (by unfold F_hs; omega)
      (lk2 510 r3EF _ rfl eF hF_w) (lk2 511 (r3P2 r3EF) _ rfl e2F h2F_w) (lk2 513 r3EF _ rfl eF hF_w)
  have hKeep3 : ∀ y ∈ r3IniBaseKeep, τ3.reg y = τ2.reg y := fun y hy =>
    fr3 y fun hm => (of_decide_eq_true (List.all_eq_true.mp r3Tab_pres y hm)) hy
  -- Stage 4: `hsE16TabC`
  have hA20 : E.A * 20 ≤ 2 ^ (E.w - 1) := le_trans (Nat.mul_le_mul_left _ (by unfold F_hs; omega)) hAF
  obtain ⟨τ4, c4, d4, hc4, hE16_4, rF4, rQ4, rL4, fr4, a4, p4⟩ :=
    hsE16TabC_den E τ3 (by omega) (by omega) hA20
      ((hKeep3 512 (by decide)).trans (lk2 512 r3EFH _ rfl eFH (Nat.pow_lt_pow_right (by norm_num) (by omega))))
      (by rw [hKeep3 510 (by decide), lk2 510 r3EF _ rfl eF hF_w]; exact hF_w)
      (by rw [hKeep3 511 (by decide), lk2 511 (r3P2 r3EF) _ rfl e2F h2F_w]; exact h2F_w)
      (by rw [hKeep3 513 (by decide), lk2 513 r3EF _ rfl eF hF_w]; exact hF_w)
  have hKeep4 : ∀ y ∈ r3IniBaseKeep, τ4.reg y = τ2.reg y := fun y hy => by
    by_cases h510 : y = 510
    · subst y; exact rF4.trans (hKeep3 510 hy)
    · by_cases h511 : y = 511
      · subst y; exact rQ4.trans (hKeep3 511 hy)
      · by_cases h513 : y = 513
        · subst y; exact rL4.trans (hKeep3 513 hy)
        · refine (fr4 y fun hm => ?_).trans (hKeep3 y hy)
          rcases of_decide_eq_true (List.all_eq_true.mp r3E16_pres y hm) with h | h | h | h
          · exact h hy
          · exact h510 h
          · exact h511 h
          · exact h513 h
  have hTabP4 : TabP E 9 10 (F_hs n) (F_hs n) τ4 := fun j hj => by
    rw [a4 9 (by decide) (by decide) (by decide) (by decide), a4 10 (by decide) (by decide) (by decide) (by decide)]
    exact hTabP3 j hj
  -- Stage 5: `hsTwopiC`
  obtain ⟨c5, d5, hc5⟩ := hsTwopiC_den E τ4 (F_hs n) (by unfold F_hs; omega) (by unfold F_hs; omega)
    ((hKeep4 510 (by decide)).trans (lk2 510 r3EF _ rfl eF hF_w)) hTabP4 hAF
  set τ5 := τ4.set hsTwopi (zenc E.w (twopiF (F_hs n)))
  have hKeep5 : ∀ y ∈ r3IniBaseKeep, τ5.reg y = τ2.reg y := fun y hy => by
    have hne : y ≠ hsTwopi := fun h => by subst h; simp [r3IniBaseKeep] at hy
    rw [show τ5.reg y = τ4.reg y by simp [τ5, hne]]; exact hKeep4 y hy
  -- Stage 6: `hsWJCoreC`
  have hAn2 : E.A * (n + 2) ≤ 2 ^ (E.w - 1) := le_trans (Nat.mul_le_mul_left _ (by unfold F_hs; omega)) hAF
  have hEps_w2 : 2 * (epsDen n * epsDen n) * 2 ^ F_hs n < 2 ^ E.w :=
    r3_pw (r3_mul (r3_mul (show 2 ≤ 2 ^ 1 by norm_num) (r3_mul (hEps_le.trans (r3_mul (show 2 ≤ 2 ^ 1 by norm_num) hnlg))
      (hEps_le.trans (r3_mul (show 2 ≤ 2 ^ 1 by norm_num) hnlg)))) le_rfl) (by unfold F_hs; omega)
  have hN4000 : 4000 * (n + 2) * 2 ^ F_hs n < 2 ^ E.w :=
    r3_pw (r3_mul (r3_mul (show 4000 ≤ 2 ^ 12 by norm_num) (r3_succ (r3_succ hnn))) le_rfl) (by unfold F_hs; omega)
  obtain ⟨τ6, c6, d6, hc6, hWJ6, rWJT6, rZpow6, fr6, a6, p6⟩ :=
    hsWJCoreC_den E τ5 n (F_hs n) (by omega) (by unfold F_hs; omega) (by unfold F_hs; omega) hAn2
      ((hKeep5 hsN (by decide)).trans (lk2 hsN (.r 2000) _ rfl evN hnw))
      ((hKeep5 hsF (by decide)).trans (lk2 hsF r3EF _ rfl eF hF_w))
      ((hKeep5 hsQ2F (by decide)).trans (lk2 hsQ2F (r3P2 r3EF) _ rfl e2F h2F_w))
      ((hKeep5 hsEpsD (by decide)).trans (lk2 hsEpsD r3EEpsD _ rfl eEpsD hEps_w))
      (by have := two_mul_wJ_tot_le (F_hs n) n; omega) (zOneF_le_two (F_hs n) n) hEps_le hEps_w2 hN4000
  have hKeep6 : ∀ y ∈ r3IniBaseKeep, τ6.reg y = τ2.reg y := fun y hy =>
    (fr6 y fun hm => (of_decide_eq_true (List.all_eq_true.mp r3WJ_pres y hm)) (List.mem_append_left _ hy)).trans (hKeep5 y hy)
  have rTwopi6 : τ6.reg hsTwopi = zenc E.w (twopiF (F_hs n)) :=
    (fr6 hsTwopi fun hm => (of_decide_eq_true (List.all_eq_true.mp r3WJ_pres hsTwopi hm)) (by decide)).trans (by simp [τ5])
  -- Stage 7: `hsRsTabC`
  have hRsTop : 2 ^ n * n ^ 30 * 10000 ^ (sMaxR3 n + 1) + 137 ^ (sMaxR3 n + 1) < 2 ^ E.w := by
    have h10k : 10000 ^ (sMaxR3 n + 1) ≤ 2 ^ (14 * (sMaxR3 n + 1)) := by
      rw [pow_mul]; exact Nat.pow_le_pow_left (by norm_num) _
    have h137 : 137 ^ (sMaxR3 n + 1) ≤ 2 ^ (8 * (sMaxR3 n + 1)) := by
      rw [pow_mul]; exact Nat.pow_le_pow_left (by norm_num) _
    have hA' : 2 ^ n * n ^ 30 * 10000 ^ (sMaxR3 n + 1) ≤ 2 ^ (n + 30 * (Nat.log2 n + 1) + 14 * (sMaxR3 n + 1)) :=
      r3_mul (r3_mul le_rfl (hN_pow 30)) h10k
    have hB' : 137 ^ (sMaxR3 n + 1) ≤ 2 ^ (n + 30 * (Nat.log2 n + 1) + 14 * (sMaxR3 n + 1)) :=
      r3_mono h137 (by omega)
    exact r3_pw (r3_add hA' hB') (by unfold sMaxR3; omega)
  obtain ⟨τ7, c7, d7, hc7, hRs7, rSkTot7, fr7, a7, p7⟩ :=
    hsRsTabC_den E τ6 n (by omega) (le_trans (Nat.mul_le_mul_left _ (by unfold sMaxR3; omega)) hAn2)
      ((hKeep6 hsN (by decide)).trans (lk2 hsN (.r 2000) _ rfl evN hnw))
      ((hKeep6 hsSMax (by decide)).trans (lk2 hsSMax r3ESMax _ rfl eSMax hSMax_w)) hRsTop
  have hKeep7 : ∀ y ∈ r3IniBaseKeep, τ7.reg y = τ2.reg y := fun y hy =>
    (fr7 y fun hm => (of_decide_eq_true (List.all_eq_true.mp r3Rs_pres y hm)) (List.mem_append_left _ hy)).trans (hKeep6 y hy)
  have rTwopi7 : τ7.reg hsTwopi = zenc E.w (twopiF (F_hs n)) :=
    (fr7 hsTwopi fun hm => (of_decide_eq_true (List.all_eq_true.mp r3Rs_pres hsTwopi hm)) (by decide)).trans rTwopi6
  have rWJT7 : τ7.reg hsWJT = wJ_tot (F_hs n) n :=
    (fr7 hsWJT fun hm => (of_decide_eq_true (List.all_eq_true.mp r3Rs_pres hsWJT hm)) (by decide)).trans rWJT6
  have rZpow7 : τ7.reg hsZpow = ZpowF (F_hs n) n :=
    (fr7 hsZpow fun hm => (of_decide_eq_true (List.all_eq_true.mp r3Rs_pres hsZpow hm)) (by decide)).trans rZpow6
  -- Stage 8: `r3WJP2C`
  have hWJT_pos : 1 ≤ wJ_tot (F_hs n) n := by
    have h1 : wJ (F_hs n) 1 ≤ wJ_tot (F_hs n) n :=
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩)
    have h2 : 1 ≤ wJ (F_hs n) 1 := by
      simp only [wJ]
      have h2f : 4323 ≤ 2 ^ F_hs n := le_trans (by norm_num : 4323 ≤ 2 ^ 13) (Nat.pow_le_pow_right (by norm_num) (by unfold F_hs; omega))
      exact Nat.div_pos (by omega) (by norm_num)
    omega
  have hWJT_lt : wJ_tot (F_hs n) n < 2 ^ F_hs n := by
    have h1 := two_mul_wJ_tot_le (F_hs n) n
    have h2 : 1 ≤ 2 ^ F_hs n := Nat.one_le_two_pow
    omega
  have hWJT_w : wJ_tot (F_hs n) n < 2 ^ E.w := lt_trans hWJT_lt h2F_w
  have hWJT1_w : wJ_tot (F_hs n) n - 1 < 2 ^ E.w := by omega
  have d8a : den E (.asg hmT1 (.bin .sub (.r hsWJT) (.k 1))) τ7 =
      (.ok (τ7.set hmT1 (wJ_tot (F_hs n) n - 1)), ecost (.bin .sub (.r hsWJT) (.k 1)) + 1) :=
    den_asg_eq rfl (ev_sub (ev_r' rWJT7 hWJT_w) (ev_k h1w) hWJT_pos hWJT_w) hWJT1_w
  set τ7a := τ7.set hmT1 (wJ_tot (F_hs n) n - 1)
  have hlgWJT_le : Nat.log2 (wJ_tot (F_hs n) n - 1) ≤ F_hs n := by
    rcases Nat.eq_zero_or_pos (wJ_tot (F_hs n) n - 1) with h0 | hpos
    · rw [h0]; simp
    · exact ((Nat.log2_lt hpos.ne').mpr (by omega)).le
  obtain ⟨τ7b, c8b, d8b, hc8b, rOut8b, fr8b, a8b, p8b⟩ :=
    hsLog2C_den E τ7a hmT1 hmOut hmI hsF (wJ_tot (F_hs n) n - 1) (F_hs n)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by omega)
      (by simp [τ7a]) (by simp [τ7a, hKeep7 hsF (by decide), lk2 hsF r3EF _ rfl eF hF_w])
      hWJT1_w (hlt (F_hs n + 1) (n + 2) (by unfold F_hs; rw [pow_add]; norm_num; omega) (by omega)) hlgWJT_le
  have hbits_eq : Nat.log2 (wJ_tot (F_hs n) n - 1) + 1 = bitsFor (wJ_tot (F_hs n) n) := rfl
  have hF_le_3n : F_hs n ≤ 3 * n := by unfold F_hs; omega
  have h2bits_w : 2 ^ bitsFor (wJ_tot (F_hs n) n) < 2 ^ E.w :=
    hpw (bitsFor (wJ_tot (F_hs n) n)) (by rw [← hbits_eq]; omega)
  have hbits_w : bitsFor (wJ_tot (F_hs n) n) < 2 ^ E.w := lt_trans Nat.lt_two_pow_self h2bits_w
  have eSh8 : ev E τ7b (.bin .shl (.k 1) (.bin .add (.r hmOut) (.k 1))) = 2 ^ bitsFor (wJ_tot (F_hs n) n) := by
    have he1 : ev E τ7b (.bin .add (.r hmOut) (.k 1)) = bitsFor (wJ_tot (F_hs n) n) := by
      rw [← hbits_eq]
      exact ev_add (ev_r' rOut8b (lt_of_le_of_lt hlgWJT_le hF_w)) (ev_k h1w) (by rw [hbits_eq]; exact hbits_w)
    simpa [one_mul] using ev_shl (ev_k h1w) he1 (by rw [one_mul]; exact h2bits_w)
  have d8c : den E (.asg hsWJP2 (.bin .shl (.k 1) (.bin .add (.r hmOut) (.k 1)))) τ7b =
      (.ok (τ7b.set hsWJP2 (2 ^ bitsFor (wJ_tot (F_hs n) n))),
        ecost (.bin .shl (.k 1) (.bin .add (.r hmOut) (.k 1))) + 1) :=
    den_asg_eq rfl eSh8 h2bits_w
  set τ8 := τ7b.set hsWJP2 (2 ^ bitsFor (wJ_tot (F_hs n) n))
  have d8 : den E r3WJP2C τ7 = (.ok τ8, _) := den_seq d8a (den_seq d8b d8c)
  have fr8 : ∀ y, y ∉ wr r3WJP2C → τ8.reg y = τ7.reg y := den_frame r3WJP2C τ7 τ8 (by rw [d8])
  have hKeep8 : ∀ y ∈ r3IniBaseKeep, τ8.reg y = τ2.reg y := fun y hy =>
    (fr8 y fun hm => (of_decide_eq_true (List.all_eq_true.mp r3WJP2_pres y hm)) (List.mem_append_left _ hy)).trans (hKeep7 y hy)
  have L8 : ∀ y e v, y ∈ r3IniBaseKeep → r3IniL.lookup y = some e → ev E τ1 e = v → v < 2 ^ E.w → τ8.reg y = v :=
    fun y e v hK hlk he hv => (hKeep8 y hK).trans (lk2 y e v hlk he hv)
  -- Assemble full derivation & postcondition
  have hall : den E r3IniC σ = (.ok τ8, _) :=
    den_seq d1 (den_seq d2 (den_seq d3 (den_seq d4 (den_seq d5 (den_seq d6 (den_seq d7 d8))))))
  have hArr8 : ∀ ar, ar ∉ [9, 10, aHsE16Re, aHsE16Im, aHsE16TmpRe, aHsE16TmpIm, aHsWJ, aHsWJP, aHsRs, aHsSkOff] →
      τ8.arr ar = σ.arr ar := fun ar har => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at har
    obtain ⟨h9, h10, h130, h131, h160, h161, h132, h133, h134, h135⟩ := har
    rw [show τ8.arr ar = τ7b.arr ar from rfl, a8b, show τ7a.arr ar = τ7.arr ar from rfl,
      a7 ar h134 h135, a6 ar h132 h133, show τ5.arr ar = τ4.arr ar from rfl,
      a4 ar h130 h131 h160 h161, a3 ar h9 h10, iniSetL_arr, a1]
  have h30F : 30 * F_hs n ≤ 2 ^ F_hs n := by
    have h1 : 30 * F_hs n ≤ 128 * n := by unfold F_hs; omega
    have h2 : 128 * n ≤ 2 ^ (n + 7) := by
      calc 128 * n ≤ 2 ^ 7 * 2 ^ n := Nat.mul_le_mul_left 128 hnn
        _ = 2 ^ (n + 7) := by rw [← pow_add, add_comm]
    exact (h1.trans h2).trans (Nat.pow_le_pow_right (by norm_num) (by unfold F_hs; omega))
  have hFix8 : FixH E τ8 (F_hs n) (F_hs n) :=
    ⟨by unfold F_hs; omega, h30F, le_rfl, by unfold F_hs; omega,
      L8 510 r3EF _ (by decide) rfl eF hF_w,
      L8 511 (r3P2 r3EF) _ (by decide) rfl e2F h2F_w,
      L8 512 r3EFH _ (by decide) rfl eFH (Nat.pow_lt_pow_right (by norm_num) (by omega)),
      L8 513 r3EF _ (by decide) rfl eF hF_w⟩
  refine ⟨τ8, _, hall, ?_, ?_, hArr8, ?_⟩
  · unfold r3IniCost; unfold F_hs at hc3 hc8b; unfold sMaxR3 at hc7
    simp only [ecost_bin, ecost_r, ecost_k, cc_one]
    omega
  · exact {
      r0 := by rw [hKeep8 0 (by decide), out2 0 (by decide +kernel), fr1 0 (by decide), r0]
      r1 := by rw [hKeep8 1 (by decide), out2 1 (by decide +kernel), fr1 1 (by decide), r1]
      rn := by rw [hKeep8 2000 (by decide), out2 2000 (by decide +kernel), r1_N]
      rt := by rw [hKeep8 2005 (by decide), out2 2005 (by decide +kernel), fr1 2005 (by decide), rt]
      hin := fun j hj => by rw [hArr8 2200 (by decide)]; exact ha j hj
      tabP := fun j hj => by
        rw [show τ8.arr 9 = τ7b.arr 9 from rfl, a8b, show τ7a.arr 9 = τ7.arr 9 from rfl,
          a7 9 (by decide) (by decide), a6 9 (by decide) (by decide), show τ5.arr 9 = τ4.arr 9 from rfl,
          show τ8.arr 10 = τ7b.arr 10 from rfl, a8b, show τ7a.arr 10 = τ7.arr 10 from rfl,
          a7 10 (by decide) (by decide), a6 10 (by decide) (by decide), show τ5.arr 10 = τ4.arr 10 from rfl]
        exact hTabP4 j hj
      hE16 := fun j hj => by
        rw [show τ8.arr aHsE16Re j = τ7b.arr aHsE16Re j from rfl, a8b, show τ7a.arr aHsE16Re j = τ7.arr aHsE16Re j from rfl,
          a7 aHsE16Re (by decide) (by decide), a6 aHsE16Re (by decide) (by decide), show τ5.arr aHsE16Re j = τ4.arr aHsE16Re j from rfl,
          show τ8.arr aHsE16Im j = τ7b.arr aHsE16Im j from rfl, a8b, show τ7a.arr aHsE16Im j = τ7.arr aHsE16Im j from rfl,
          a7 aHsE16Im (by decide) (by decide), a6 aHsE16Im (by decide) (by decide), show τ5.arr aHsE16Im j = τ4.arr aHsE16Im j from rfl]
        exact hE16_4 j hj
      hWJ := fun j hj => by
        rw [show τ8.arr aHsWJ j = τ7b.arr aHsWJ j from rfl, a8b, show τ7a.arr aHsWJ j = τ7.arr aHsWJ j from rfl,
          a7 aHsWJ (by decide) (by decide)]
        exact (hWJ6 j hj).1
      hWJP := fun j hj => by
        rw [show τ8.arr aHsWJP j = τ7b.arr aHsWJP j from rfl, a8b, show τ7a.arr aHsWJP j = τ7.arr aHsWJP j from rfl,
          a7 aHsWJP (by decide) (by decide)]
        exact (hWJ6 j hj).2
      hRs := fun s hs => by
        rw [show τ8.arr aHsRs s = τ7b.arr aHsRs s from rfl, a8b, show τ7a.arr aHsRs s = τ7.arr aHsRs s from rfl,
          show τ8.arr aHsSkOff s = τ7b.arr aHsSkOff s from rfl, a8b, show τ7a.arr aHsSkOff s = τ7.arr aHsSkOff s from rfl]
        exact hRs7 s hs
      fix := hFix8
      rN := L8 hsN (.r 2000) _ (by decide) rfl evN hnw
      rF := L8 hsF r3EF _ (by decide) rfl eF hF_w
      rQ2F := L8 hsQ2F (r3P2 r3EF) _ (by decide) rfl e2F h2F_w
      rQmod := L8 hsQmod r3EQmod _ (by decide) rfl eQmod hQmod_w
      rQSh := L8 hsQShift r3EQSh _ (by decide) rfl eQSh hQSh_w
      rEpsD := L8 hsEpsD r3EEpsD _ (by decide) rfl eEpsD hEps_w
      rTwopi := (fr8 hsTwopi fun hm => (of_decide_eq_true (List.all_eq_true.mp r3WJP2_pres hsTwopi hm)) (by decide)).trans rTwopi7
      rWJT := (fr8 hsWJT fun hm => (of_decide_eq_true (List.all_eq_true.mp r3WJP2_pres hsWJT hm)) (by decide)).trans rWJT7
      rWJP2 := by simp [τ8]
      rZpow := (fr8 hsZpow fun hm => (of_decide_eq_true (List.all_eq_true.mp r3WJP2_pres hsZpow hm)) (by decide)).trans rZpow7
      rSMax := L8 hsSMax r3ESMax _ (by decide) rfl eSMax hSMax_w
      rKa := L8 hsKa r3EN2 _ (by decide) rfl eN2 hN2_w
      rTRec := L8 hsTRec r3ETRec _ (by decide) rfl eTRec hTRec_w
      rMTay := L8 hsMTay r3EMTay _ (by decide) rfl eMTay hMTay_w
      rLmP2 := L8 hsLmP2 (r3P2 r3ELm) _ (by decide) rfl eLmP2 hLmP2_w
      rLmKmP2 := L8 hsLmKmP2 (r3P2 r3ELmKm) _ (by decide) rfl eLmKmP2 hLmKmP2_w
      rRm := L8 hsRm r3ERm _ (by decide) rfl eRm hRm_w
      rKpr := L8 hsKpr r3EKpr _ (by decide) rfl eKpr hKpr_w
      rFftK := L8 hsFftK r3EFftK _ (by decide) rfl eFftK (by omega)
      rFftN := L8 hsFftN (r3P2 r3EFftK) _ (by decide) rfl eFftN hFftN_w
      rWBase := L8 hsWBase r3EWBase _ (by decide) rfl eWBase hWBase_w
      rShiftOut := L8 hsShiftOut r3EShiftOut _ (by decide) rfl eShiftOut hShiftOut_w
      rDGR3 := L8 hsDGR3 r3EDGR3 _ (by decide) rfl eDGR3 hDGR3_w
      rSkTot := (fr8 hsSkTot fun hm => (of_decide_eq_true (List.all_eq_true.mp r3WJP2_pres hsSkTot hm)) (by decide)).trans rSkTot7
      t_svF := L8 1712 r3EF _ (by decide) rfl eF hF_w
      t_svQ := L8 1713 (r3P2 r3EF) _ (by decide) rfl e2F h2F_w
      t_svL := L8 1714 r3EF _ (by decide) rfl eF hF_w
      t_svDG := L8 1715 r3EDGR3 _ (by decide) rfl eDGR3 hDGR3_w
      t_tpN := L8 1801 r3ECw _ (by decide) rfl eCw hCw_w
      t_VM := L8 1803 _ _ (by decide) rfl
        (ev_add e30 (ev_k h1w) (hlt (30 * n + 1) (n + 6)
          (by calc 30 * n + 1 ≤ 64 * n := by omega
                _ ≤ 2 ^ 6 * 2 ^ n := Nat.mul_le_mul_left 64 hnn
                _ = 2 ^ (n + 6) := by rw [← pow_add, add_comm]) (by omega)))
        (hlt (r3Nv n + 1) (n + 6)
          (by unfold r3Nv; calc 30 * n + 1 ≤ 64 * n := by omega
                _ ≤ 2 ^ 6 * 2 ^ n := Nat.mul_le_mul_left 64 hnn
                _ = 2 ^ (n + 6) := by rw [← pow_add, add_comm]) (by omega))
      t_VL := L8 1804 _ _ (by decide) rfl
        (ev_add eLv (ev_k h1w) (lt_of_le_of_lt (Nat.succ_le_succ (Nat.log2_le_self (30 * n)))
          (hlt (30 * n + 1) (n + 6)
            (by calc 30 * n + 1 ≤ 64 * n := by omega
                  _ ≤ 2 ^ 6 * 2 ^ n := Nat.mul_le_mul_left 64 hnn
                  _ = 2 ^ (n + 6) := by rw [← pow_add, add_comm]) (by omega))))
        (lt_of_le_of_lt (Nat.succ_le_succ (Nat.log2_le_self (30 * n)))
          (hlt (30 * n + 1) (n + 6)
            (by calc 30 * n + 1 ≤ 64 * n := by omega
                  _ ≤ 2 ^ 6 * 2 ^ n := Nat.mul_le_mul_left 64 hnn
                  _ = 2 ^ (n + 6) := by rw [← pow_add, add_comm]) (by omega)))
      t_VK := L8 1805 (.r 2000) _ (by decide) rfl evN hnw
      t_Vn := L8 1806 (.r 2000) _ (by decide) rfl evN hnw
      t_tA := L8 1807 (r3P2 r3EL0) _ (by decide) rfl (r3_ev_p2 eL0 (hpw _ (by omega))) (hpw _ (by omega))
      t_tB := L8 1808 (r3P2 r3EL0k0) _ (by decide) rfl (r3_ev_p2 eL0k0 (hpw _ (by omega))) (hpw _ (by omega))
      t_tR := L8 1809 r3ER0 _ (by decide) rfl eR0 (hpw _ (by omega))
      t_tK := L8 1810 r3EN2 _ (by decide) rfl eN2 hN2_w
      t_sCs := L8 1900 _ _ (by decide) rfl eCs hCs_w
      t_sCap := L8 1901 (r3P2 r3ECapExp) _ (by decide) rfl eCapR3 hCapR3_w
      t_sLogCap := L8 1902 r3ELogCap _ (by decide) rfl eLogCap hLogCap_w
      t_sLogExt := L8 1903 r3ELogExt _ (by decide) rfl eLogExt hLogExt_w
      t_sm := L8 1904 r3Em _ (by decide) rfl evM (by omega)
      t_sf := L8 1905 r3Ef _ (by decide) rfl eF_blk (by omega)
      t_sKa := L8 1906 r3EN2 _ (by decide) rfl eN2 hN2_w
      t_sCapM := L8 1907 r3ECapMitm _ (by decide) rfl eCapM hCapM_w
      t_sCw := L8 1910 r3ECw _ (by decide) rfl eCw hCw_w }
  · rw [show τ8.pos = τ7b.pos from rfl, p8b, show τ7a.pos = τ7.pos from rfl, p7, p6,
      show τ5.pos = τ4.pos from rfl, p4, p3, iniSetL_pos, p1]

end IniProofs

end SS.Fast.Impl.HL

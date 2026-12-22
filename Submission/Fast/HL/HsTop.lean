import Submission.Fast.HL.HsSketch
import Submission.Fast.HL.HsFft
import Submission.Fast.HL.HsRec
import Submission.Fast.HL.AlPrime
import Submission.Fast.HL.Sort

/-!
# Pillar A Complete Word-RAM Harmonic Sketch Estimator (`HL/HsTop.lean`)

Assembles the full Word-RAM Pillar A engine `hsChkC` mirroring `Harmonic.hsEstProg` bit-for-bit
and tape-position-exact:
1. `hsDrawTrialsC` ↔ `iidDraws (TRecR3 n) (drawBucketTrial n P)` (`primeC` + `unifC`).
2. `hsRecoverClassC` ↔ `hsRecoverClass n P j a b skAll trials` (`hsNufftBucketsC` + `hsPhaseRecC`).
3. `hsEvalOneCandC` & `hsClassEvalC` ↔ per-class `hsEstEval` (`j = 0` scan, `j ≥ 1` recovery + `sortDD`
   + `hsFNormC` + `hsClassIdxC` + `hsJcQC` + `sdivC` by `Kj`).
4. `hsChkC` ↔ `hsEstProg P t wt`, with explicit worst-case cost `hsChkCost n P R_m = poly(n) · 2^(0.4823796 n)`,
   `wfcB 2300 hsChkC = true`, `aHsPhi = 3` holding `φ`, and all Liu5 arrays `100..127` & inputs `2, 9, 10`
   preserved untouched.
-/

open Finset SS.Prob SS.Prob.Prog SS.Fast SS.Fast.Det SS.Fast.Harmonic

namespace SS.Fast.Impl.HL

/-! ## 1. Extra `HsTop` Scratch Registers (within reserved `970..1049`) -/

scoped notation "htQ1" => (995 : ℕ)
scoped notation "htQ2" => (996 : ℕ)
scoped notation "htTmp" => (997 : ℕ)
scoped notation "htLim" => (998 : ℕ)

/-! ## 2. Machine Program Definitions & `wfcB 2300` -/

/-- Draw `hsTRec` independent `(m, c0)` bucket trials via `primeC` + `unifC`,
storing validity in `aHsTrOk` and `(m, c0)` in `aHsTrM`, `aHsTrC0`. -/
def hsDrawTrialsC : Cm :=
  .rep htTr hsTRec
    (.seq (.asg aqA (.r hsLmP2))
    (.seq (.asg aqB (.r hsLmKmP2))
    (.seq (.asg aqR (.r hsRm))
    (.seq (.asg aqK (.r hsKpr))
    (.seq primeC
          (.ite (.r aqF) (.k 1)
            (.sto aHsTrOk (.r htTr) (.k 0))
            (.seq (.asg htM (.r aqV))
            (.seq (.asg sP (.r hsP2))
            (.seq (.asg sM (.r hsP))
            (.seq (.asg sK (.r hsKa))
            (.seq unifC
                  (.ite (.r sF) (.k 1)
                    (.sto aHsTrOk (.r htTr) (.k 0))
                    (.seq (.sto aHsTrOk (.r htTr) (.k 1))
                    (.seq (.sto aHsTrM (.r htTr) (.r htM))
                          (.sto aHsTrC0 (.r htTr) (.r sV))))))))))))))))

/-- Recover candidate progression indices `< htKj` into `aHsCand[0 .. htCandN - 1]`
across all valid bucket trials and harmonic degrees `s = 0 .. hsSMax`. -/
def hsRecoverClassC : Cm :=
  .seq (.asg htCandN (.k 0))
  (.seq (.asg htSM1 (.bin .add (.r hsSMax) (.k 1)))
  (.seq (.asg htR1 (.bin .add (.r hsRPh) (.k 1)))
    (.rep htTr hsTRec
      (.seq (.asg htOK (.ld aHsTrOk (.r htTr)))
        (.ite (.k 0) (.r htOK)
          (.seq (.asg htM (.ld aHsTrM (.r htTr)))
          (.seq (.asg htC0 (.ld aHsTrC0 (.r htTr)))
            (.ite (.r hsFftN) (.r htM)
              .skip
              (.rep htS htSM1
                (.seq (.asg hfOff (.ld aHsSkOff (.r htS)))
                (.seq (.asg hfR (.ld aHsRs (.r htS)))
                (.seq (.asg hfKlen (.r htKj))
                (.seq (.asg hfM (.r htM))
                (.seq (.asg hfK (.r hsFftK))
                (.seq (.asg hfMTay (.r hsMTay))
                (.seq (.asg hfA (.r htA))
                (.seq (.asg hfB (.r htB))
                (.seq (.asg hfC0 (.r htC0))
                (.seq (.asg htCr (.k 0))
                (.seq (.rep htR htR1
                        (.seq (.asg hfCr (.r htCr))
                        (.seq (.asg hfUBase (.bin .mul (.r htR) (.r htM)))
                        (.seq hsNufftBucketsC
                              (.ite (.r htR) (.k 1)
                                (.asg htCr (.k 1))
                                (.asg htCr (.bin .mul (.k 2) (.r htCr))))))))
                      (.rep htH htM
                        (.seq (.asg hrR (.r hsRPh))
                        (.seq (.asg hrM (.r htM))
                        (.seq (.asg hrH (.r htH))
                        (.seq hsPhaseRecC
                              (.ite (.r hrOut) (.r htKj)
                                (.seq (.sto aHsCand (.r htCandN) (.r hrOut))
                                      (.asg htCandN (.bin .add (.r htCandN) (.k 1))))
                                .skip)))))))))))))))))))))
          .skip)))))

/-- Evaluate one candidate index `htLval < htKj`: filter by `classIdx = htJ` and accumulate `hsJcQC`
into `(htSum1, htSum2)`. -/
def hsEvalOneCandC : Cm :=
  .seq (.asg htKmod (.bin .rem (.bin .add (.bin .mul (.r htA) (.r htLval)) (.r htB)) (.r hsP)))
  (.seq (.asg hmK (.r htKmod))
  (.seq hsFNormC
  (.seq hsClassIdxC
        (.ite (.r hmCls) (.r htJ) .skip
          (.ite (.r htJ) (.r hmCls) .skip
            (.seq (.asg hmK (.r htKmod))
            (.seq hsJcQC
            (.seq (.asg htSum1 (.bin .add (.r htSum1) (.r hmR1)))
                  (.asg htSum2 (.bin .add (.r htSum2) (.r hmR2)))))))))))

/-- Evaluate class `htJ` (with progression length `htKj = KClass n P htJ`) and add its
divided contribution `(htSum1 / htKj, htSum2 / htKj)` into `(htRaw1, htRaw2)`. -/
def hsClassEvalC : Cm :=
  .seq (.asg htSum1 (.k 0))
  (.seq (.asg htSum2 (.k 0))
  (.seq (.ite (.r htJ) (.k 1)
          (.rep htL htKj
            (.seq (.asg htLval (.r htL)) hsEvalOneCandC))
          (.seq hsRecoverClassC
          (.seq (.asg oN (.r htCandN))
          (.seq (sortDD aHsCand aHsCandDD)
                (.rep htL oL
                  (.seq (.asg htLval (.ld aHsCandDD (.r htL))) hsEvalOneCandC))))))
  (.seq (sdivC htQ1 htSum1 htKj fH)
  (.seq (sdivC htQ2 htSum2 htKj fH)
  (.seq (.asg htRaw1 (.bin .add (.r htRaw1) (.r htQ1)))
        (.asg htRaw2 (.bin .add (.r htRaw2) (.r htQ2))))))))

/-- Complete Pillar A Harmonic Sketch Estimator command matching `Harmonic.hsEstProg P t wt`
bit-for-bit and tape-position-exact. Outputs `hsOk ∈ {0, 1}`, `(hsA1, hsA2) = zenc A_out` at scale `n + 20`,
and leaves `φ` in `aHsPhi = 3`. -/
def hsChkC : Cm :=
  .seq (.asg hsOk (.k 0))
  (.seq hsDrawPhiC
  (.seq hsSketchC
  (.seq (.asg sP (.r hsPm1P2))
  (.seq (.asg sM (.bin .sub (.r hsP) (.k 1)))
  (.seq (.asg sK (.r hsKa))
  (.seq unifC
        (.ite (.r sF) (.k 1) .skip
          (.seq (.asg htA (.bin .add (.r sV) (.k 1)))
          (.seq (.asg sP (.r hsP2))
          (.seq (.asg sM (.r hsP))
          (.seq (.asg sK (.r hsKa))
          (.seq unifC
                (.ite (.r sF) (.k 1) .skip
                  (.seq (.asg htB (.r sV))
                  (.seq hsDrawTrialsC
                  (.seq (.asg htRaw1 (.k 0))
                  (.seq (.asg htRaw2 (.k 0))
                  (.seq (.asg htPow2 (.k 1))
                  (.seq (.asg htD1 (.bin .add (.r hsDCls) (.k 1)))
                  (.seq (.rep htJ htD1
                          (.seq (.asg htTmp (.bin .mul (.r hsWBase) (.r htPow2)))
                          (.seq (.ite (.r htTmp) (.r hsP)
                                  (.asg htKj (.r htTmp))
                                  (.asg htKj (.r hsP)))
                          (.seq hsClassEvalC
                                (.asg htPow2 (.bin .mul (.k 2) (.r htPow2)))))))
                  (.seq (sdivC hsA1 htRaw1 hsShiftOut fH)
                  (.seq (sdivC hsA2 htRaw2 hsShiftOut fH)
                        (.asg hsOk (.k 1))))))))))))))))))))))))

theorem hsDrawTrialsC_wfB : wfcB 2300 hsDrawTrialsC = true := by decide +kernel
theorem hsRecoverClassC_wfB : wfcB 2300 hsRecoverClassC = true := by decide +kernel
theorem hsEvalOneCandC_wfB : wfcB 2300 hsEvalOneCandC = true := by decide +kernel
theorem hsClassEvalC_wfB : wfcB 2300 hsClassEvalC = true := by decide +kernel
theorem hsChkC_wfB : wfcB 2300 hsChkC = true := by decide +kernel

/-! ## 3. Shared Configuration, Cost Bounds, and Pure-Math Corollaries -/

/-- Total harmonic sketch entries across degrees `s = 0 .. sMaxR3 n`. -/
def hsSkTotVal (n : ℕ) : ℕ := ∑ s ∈ range (sMaxR3 n + 1), RsNat n s

/-- Upper bound on raw candidate list length in `hsRecoverClassC`. -/
def hsCandCap (n : ℕ) : ℕ := TRecR3 n * (sMaxR3 n + 1) * 2 ^ (LmR3 n + kmR3 n)

/-- Upper bound on a single `hsNufftBucketsC` call. -/
def hsNufftBktMaxCost (n : ℕ) : ℕ :=
  let F := F_hs n
  let κ := fftExpR3 n
  let M := tayDegR3 n
  let Rtot := hsSkTotVal n
  let mmax := 2 ^ (LmR3 n + kmR3 n)
  Rtot * (580 * F + 700) +
    2 * M * (κ * (2 ^ κ * (105 * κ + 420) + 80) + 25 * 2 ^ κ + 150 * mmax + 160 * Rtot + 120) +
    200 * mmax + 200

/-- Upper bound on `hsDrawTrialsC`. -/
def hsDrawTrialsCost (n R_m : ℕ) : ℕ :=
  TRecR3 n * (KprimeR3 n * (40 * R_m + 63) + 25 * KaR3 n + 120) + 10

/-- Upper bound on `hsRecoverClassC`. -/
def hsRecoverClassCost (n P : ℕ) : ℕ :=
  let mmax := 2 ^ (LmR3 n + kmR3 n)
  TRecR3 n * ((sMaxR3 n + 1) *
    ((RPhR3 P + 1) * (hsNufftBktMaxCost n + 40) + mmax * (2600 * RPhR3 P + 4550) + 120) + 60) + 40

/-- Upper bound on `hsEvalOneCandC`. -/
def hsEvalOneCandCost (n : ℕ) : ℕ :=
  let F := F_hs n
  (n + 1) * (n * (120 * F + 200) + 120 * F + 420) + 40 * F + 150

/-- Upper bound on `hsClassEvalC`. -/
def hsClassEvalCost (n P : ℕ) : ℕ :=
  let B := hsCandCap n
  hsRecoverClassCost n P + 350 * (B * (Nat.log 2 B + 1) + 1) +
    (WBase n + B) * (hsEvalOneCandCost n + 20) + 160

/-- Complete worst-case step bound for `hsChkC` on parameters `(n, P, R_m)`. -/
def hsChkCost (n P R_m : ℕ) : ℕ :=
  20 * n + hsSkTotVal n * (n * (50 * KaR3 n + 90 * n + 420) + 200) + 30 * (sMaxR3 n + 1) +
    50 * KaR3 n + hsDrawTrialsCost n R_m +
    (DClass n P + 1) * (hsClassEvalCost n P + 60) + 300

/-- Compact bound on `|(nufftBucketsF ...).i|` and `|(shiftDivF F (nufftBucketsF ...)).i|`. -/
def hsBktMagBound (n P : ℕ) : ℤ :=
  let F := F_hs n
  let κ := fftExpR3 n
  let M := tayDegR3 n
  let Rtot := hsSkTotVal n
  let qmax : ℤ := ((P / 2 ^ LmR3 n : ℕ) : ℤ)
  let B_in : ℤ := 8 * (qmax + 1) * (2 : ℤ) ^ F
  let S : ℤ := (Rtot : ℤ) * (2 * (2 * B_in + (M : ℤ)))
  2 * (M : ℤ) * (2 * S + 4 * (2 : ℤ) ^ κ + 1)

/-- Compact bound on `|(shiftDivF F (nufftBucketsF ...)).i|` fed to `hsPhaseRecC`. -/
def hsPhaseMagBound (n P : ℕ) : ℤ := hsBktMagBound n P / (2 : ℤ) ^ F_hs n + 1

/-- Bundled static preconditions for Pillar A Word-RAM execution. -/
structure HsEnv (E : Env) (n P R_m : ℕ) : Prop where
  hn : 1 ≤ n
  hF16 : 16 ≤ F_hs n
  h30F : 30 * F_hs n ≤ 2 ^ F_hs n
  h8n : 8 * n ≤ 2 ^ F_hs n
  hFn20 : n + 20 ≤ F_hs n
  hw : 2 * F_hs n + 6 ≤ E.w
  hnw : n < E.w
  hP2 : 2 ≤ P
  hQdiv : Qmod n ∣ 2 ^ F_hs n
  hκF : fftExpR3 n ≤ F_hs n
  h60κ : 60 * fftExpR3 n * fftExpR3 n ≤ 2 ^ F_hs n
  hWle : wJ_tot (F_hs n) n ≤ 2 ^ F_hs n
  hEps_le : epsDen n ≤ 2 * n
  hZpow16 : 16 ≤ ZpowF (F_hs n) n
  hZpow_w : ZpowF (F_hs n) n < 2 ^ E.w
  hEps_err : 30 * (F_hs n : ℝ) / 2 ^ F_hs n + 7 / 2 ^ F_hs n ≤ 1 / (2 * (P : ℝ))
  hFNorm_err : (n : ℝ) * (2 * (n : ℝ) * (30 * (F_hs n : ℝ) / 2 ^ F_hs n +
      7 * (n : ℝ) / 2 ^ F_hs n + 3 * (n : ℝ) / 2 ^ F_hs n) + 4 / 2 ^ F_hs n) ≤ 1 / (4 * (n : ℝ))
  hA1 : 1 ≤ E.A
  hAF : E.A * (F_hs n + 2) ≤ 2 ^ (E.w - 1)
  hAn : E.A * (n + 2) ≤ 2 ^ (E.w - 1)
  hAκ : E.A * (2 ^ fftExpR3 n + 1) ≤ 2 ^ (E.w - 1)
  hASk : E.A * (hsSkTotVal n + 2) ≤ 2 ^ (E.w - 1)
  hATr : E.A * (TRecR3 n + 1) ≤ 2 ^ (E.w - 1)
  hAU : E.A * ((RPhR3 P + 2) * 2 ^ (LmR3 n + kmR3 n) + 1) ≤ 2 ^ (E.w - 1)
  hACand : E.A * (4 * hsCandCap n + 4) ≤ 2 ^ (E.w - 1)
  hSkTot_w : hsSkTotVal n < 2 ^ E.w
  hCand_w : hsCandCap n + 2 < 2 ^ E.w
  hKa_w : KaR3 n < 2 ^ E.w
  hTRec_w : TRecR3 n + 1 < 2 ^ E.w
  hKpr_w : KprimeR3 n < 2 ^ E.w
  hRm_w : (R_m + 2) * (R_m + 2) < 2 ^ E.w
  hRm_B : 2 ^ (LmR3 n + kmR3 n) < (R_m + 2) * (R_m + 2)
  hLmKm_w : 2 ^ (LmR3 n + kmR3 n) + 2 < 2 ^ E.w
  hP2_lt : bitsFor P < E.w
  hPm1P2_lt : bitsFor (P - 1) < E.w
  hWJP2_lt : bitsFor (wJ_tot (F_hs n) n) < E.w
  hDCls_w : DClass n P + 1 < 2 ^ E.w
  hWBase_pow : WBase n * 2 ^ (DClass n P + 1) < 2 ^ E.w
  hPP : 2 * (P * P) + P + 2 ^ RPhR3 P < 2 ^ E.w
  hPR_w : P * 2 ^ (RPhR3 P + 3) + 2 ^ (RPhR3 P + 2) < 2 ^ E.w
  hRM_w : (RPhR3 P + 2) * 2 ^ (LmR3 n + kmR3 n) < 2 ^ E.w
  hP2κ : P * 2 ^ fftExpR3 n < 2 ^ (E.w - 2)
  h2PF : 2 * P * 2 ^ F_hs n < 2 ^ E.w
  hPF2 : (P : ℤ) * 2 ^ (F_hs n + 1) < 2 ^ (E.w - 2)
  hQ2 : 2 ^ F_hs n < 2 ^ (E.w - 2)
  hF2 : 2 ^ (2 * F_hs n + 5) < 2 ^ (E.w - 2)
  h2nF : 4 * (n + 2) * 2 ^ F_hs n < 2 ^ (E.w - 2)
  hMT2 : (tayDegR3 n + 1) * 2 ^ F_hs n < 2 ^ (E.w - 2)
  hLPW : (2 * (P : ℤ) + 1) * (2 : ℤ) ^ (2 * F_hs n + 2) < 2 ^ (E.w - 2)
  hUProd : 8 * (2 : ℤ) ^ F_hs n * (2 ^ (LmR3 n + kmR3 n) : ℤ) * (P : ℤ) < 2 ^ (E.w - 2)
  hCmulBd : 2 * (2 ^ (F_hs n + 1) * ((2 * ((P / 2 ^ LmR3 n : ℕ) : ℤ) + 3) * 2 ^ F_hs n)) < 2 ^ (E.w - 2)
  hBM : 2 * ((2 * ((hsSkTotVal n : ℤ) * (2 * (2 * (8 * (((P / 2 ^ LmR3 n : ℕ) : ℤ) + 1) * (2 : ℤ) ^ F_hs n) + (tayDegR3 n : ℤ)))) + 4 * (2 : ℤ) ^ fftExpR3 n) * 2 ^ (F_hs n + 1)) < 2 ^ (E.w - 2)
  hStepBd : (2 * (8 * (((P / 2 ^ LmR3 n : ℕ) : ℤ) + 1) * (2 : ℤ) ^ F_hs n) + (tayDegR3 n : ℤ)) * (2 * (2 : ℤ) ^ F_hs n) < 2 ^ (E.w - 2)
  hHPowBd : (2 : ℤ) ^ F_hs n * (2 ^ (LmR3 n + kmR3 n) : ℤ) < 2 ^ (E.w - 2)
  hBktBd : hsBktMagBound n P < 2 ^ (E.w - 2)
  hPhaseM_bd : 2 * (327680 * hsPhaseMagBound n P) ^ 2 < 2 ^ (E.w - 1)
  hRawBd : ((DClass n P + 1 : ℕ) : ℤ) * (2 ^ (F_hs n + 1) + 1) < 2 ^ (E.w - 2)
  hNPw : (n + 1) * P < 2 ^ E.w
  hNQw : (n + 1) * Qmod n < 2 ^ E.w
  hρw : ∀ p, E.ρ p < 2 ^ E.w

/-- Read-only precomputed Pillar A tables (`arr 2, 9, 10, 130..135`). -/
structure HsTabs (E : Env) (n P : ℕ) (wt : Fin n → ℕ) (σ : St) : Prop where
  hT : TabP E 9 10 (F_hs n) (F_hs n) σ
  hE16 : ∀ j < 16, σ.arr aHsE16Re j = zenc E.w (e16Tab j).1 ∧ σ.arr aHsE16Im j = zenc E.w (e16Tab j).2
  hWJ : ∀ j ≤ n, σ.arr aHsWJ j = wJ (F_hs n) j
  hWJP : ∀ j ≤ n, σ.arr aHsWJP j = wJPref (F_hs n) j
  hRs : ∀ s ≤ sMaxR3 n, σ.arr aHsRs s = RsNat n s ∧ σ.arr aHsSkOff s = ∑ r ∈ range s, RsNat n r
  hWt : ∀ i : Fin n, σ.arr 2 i.val = wt i % P

/-- Persistent Pillar A parameter registers (`FixH` + `hsN..hsTgt`). -/
structure HsRegs (E : Env) (n P R_m t : ℕ) (σ : St) : Prop where
  hx : FixH E σ (F_hs n) (F_hs n)
  rN : σ.reg hsN = n
  rF : σ.reg hsF = F_hs n
  rQ2F : σ.reg hsQ2F = 2 ^ F_hs n
  rQmod : σ.reg hsQmod = Qmod n
  rQSh : σ.reg hsQShift = 2 ^ F_hs n / Qmod n
  rEpsD : σ.reg hsEpsD = epsDen n
  rTwopi : σ.reg hsTwopi = zenc E.w (twopiF (F_hs n))
  rWJT : σ.reg hsWJT = wJ_tot (F_hs n) n
  rWJP2 : σ.reg hsWJP2 = 2 ^ bitsFor (wJ_tot (F_hs n) n)
  rZpow : σ.reg hsZpow = ZpowF (F_hs n) n
  rSMax : σ.reg hsSMax = sMaxR3 n
  rKa : σ.reg hsKa = KaR3 n
  rTRec : σ.reg hsTRec = TRecR3 n
  rMTay : σ.reg hsMTay = tayDegR3 n
  rLmP2 : σ.reg hsLmP2 = 2 ^ LmR3 n
  rLmKmP2 : σ.reg hsLmKmP2 = 2 ^ (LmR3 n + kmR3 n)
  rRm : σ.reg hsRm = R_m
  rKpr : σ.reg hsKpr = KprimeR3 n
  rFftK : σ.reg hsFftK = fftExpR3 n
  rFftN : σ.reg hsFftN = 2 ^ fftExpR3 n
  rWBase : σ.reg hsWBase = WBase n
  rShiftOut : σ.reg hsShiftOut = 2 ^ (F_hs n - (n + 20))
  rP : σ.reg hsP = P
  rP2 : σ.reg hsP2 = 2 ^ bitsFor P
  rPm1P2 : σ.reg hsPm1P2 = 2 ^ bitsFor (P - 1)
  rDCls : σ.reg hsDCls = DClass n P
  rRPh : σ.reg hsRPh = RPhR3 P
  rTgt : σ.reg hsTgt = t

/-- Read-only table transfer when `arr 2, 9, 10, 130..135` are unchanged. -/
lemma HsTabs.of_arrs {E : Env} {n P : ℕ} {wt : Fin n → ℕ} {σ τ : St} (h : HsTabs E n P wt σ)
    (h2 : τ.arr 2 = σ.arr 2) (h9 : τ.arr 9 = σ.arr 9) (h10 : τ.arr 10 = σ.arr 10)
    (h130 : τ.arr aHsE16Re = σ.arr aHsE16Re) (h131 : τ.arr aHsE16Im = σ.arr aHsE16Im)
    (h132 : τ.arr aHsWJ = σ.arr aHsWJ) (h133 : τ.arr aHsWJP = σ.arr aHsWJP)
    (h134 : τ.arr aHsRs = σ.arr aHsRs) (h135 : τ.arr aHsSkOff = σ.arr aHsSkOff) :
    HsTabs E n P wt τ :=
  ⟨fun m hm => by rw [h9, h10]; exact h.hT m hm,
   fun j hj => by rw [h130, h131]; exact h.hE16 j hj,
   fun j hj => by rw [h132]; exact h.hWJ j hj,
   fun j hj => by rw [h133]; exact h.hWJP j hj,
   fun s hs => by rw [h134, h135]; exact h.hRs s hs,
   fun i => by rw [h2]; exact h.hWt i⟩

/-- Register transfer across any command preserving persistent registers. -/
lemma HsRegs.of_eq {E : Env} {n P R_m t : ℕ} {σ τ : St} (h : HsRegs E n P R_m t σ)
    (hFix : FixH E τ (F_hs n) (F_hs n))
    (hEq : ∀ v ∈ [hsN, hsF, hsQ2F, hsQmod, hsQShift, hsEpsD, hsTwopi, hsWJT, hsWJP2, hsZpow,
      hsSMax, hsKa, hsTRec, hsMTay, hsLmP2, hsLmKmP2, hsRm, hsKpr, hsFftK, hsFftN, hsWBase,
      hsShiftOut, hsP, hsP2, hsPm1P2, hsDCls, hsRPh, hsTgt], τ.reg v = σ.reg v) :
    HsRegs E n P R_m t τ :=
  ⟨hFix,
   by rw [hEq hsN (by simp)]; exact h.rN, by rw [hEq hsF (by simp)]; exact h.rF,
   by rw [hEq hsQ2F (by simp)]; exact h.rQ2F, by rw [hEq hsQmod (by simp)]; exact h.rQmod,
   by rw [hEq hsQShift (by simp)]; exact h.rQSh, by rw [hEq hsEpsD (by simp)]; exact h.rEpsD,
   by rw [hEq hsTwopi (by simp)]; exact h.rTwopi, by rw [hEq hsWJT (by simp)]; exact h.rWJT,
   by rw [hEq hsWJP2 (by simp)]; exact h.rWJP2, by rw [hEq hsZpow (by simp)]; exact h.rZpow,
   by rw [hEq hsSMax (by simp)]; exact h.rSMax, by rw [hEq hsKa (by simp)]; exact h.rKa,
   by rw [hEq hsTRec (by simp)]; exact h.rTRec, by rw [hEq hsMTay (by simp)]; exact h.rMTay,
   by rw [hEq hsLmP2 (by simp)]; exact h.rLmP2, by rw [hEq hsLmKmP2 (by simp)]; exact h.rLmKmP2,
   by rw [hEq hsRm (by simp)]; exact h.rRm, by rw [hEq hsKpr (by simp)]; exact h.rKpr,
   by rw [hEq hsFftK (by simp)]; exact h.rFftK, by rw [hEq hsFftN (by simp)]; exact h.rFftN,
   by rw [hEq hsWBase (by simp)]; exact h.rWBase, by rw [hEq hsShiftOut (by simp)]; exact h.rShiftOut,
   by rw [hEq hsP (by simp)]; exact h.rP, by rw [hEq hsP2 (by simp)]; exact h.rP2,
   by rw [hEq hsPm1P2 (by simp)]; exact h.rPm1P2, by rw [hEq hsDCls (by simp)]; exact h.rDCls,
   by rw [hEq hsRPh (by simp)]; exact h.rRPh, by rw [hEq hsTgt (by simp)]; exact h.rTgt⟩

/-- Exact list of persistent Pillar A registers (all preserved by every helper subroutine). -/
def hsPersRegs : List ℕ :=
  [fF, fQ, fH, fL, hsN, hsF, hsQ2F, hsQmod, hsQShift, hsEpsD, hsTwopi, hsWJT, hsWJP2, hsZpow,
   hsSMax, hsKa, hsTRec, hsMTay, hsLmP2, hsLmKmP2, hsRm, hsKpr, hsFftK, hsFftN, hsWBase,
   hsShiftOut, hsP, hsP2, hsPm1P2, hsDCls, hsRPh, hsTgt]

/-- Persistent Pillar A registers excluding `fL` (temporarily saved/restored by `hsFftC`). -/
def hsPersRegsNoFL : List ℕ :=
  [fF, fQ, fH, hsN, hsF, hsQ2F, hsQmod, hsQShift, hsEpsD, hsTwopi, hsWJT, hsWJP2, hsZpow,
   hsSMax, hsKa, hsTRec, hsMTay, hsLmP2, hsLmKmP2, hsRm, hsKpr, hsFftK, hsFftN, hsWBase,
   hsShiftOut, hsP, hsP2, hsPm1P2, hsDCls, hsRPh, hsTgt]

lemma HsEnv.hPw {E : Env} {n P R_m : ℕ} (he : HsEnv E n P R_m) : P < 2 ^ E.w :=
  lt_of_le_of_lt (le_trans (Nat.le_add_left P _) (Nat.le_add_right _ _)) he.hPP

lemma HsEnv.hPPw {E : Env} {n P R_m : ℕ} (he : HsEnv E n P R_m) : P * P < 2 ^ E.w :=
  lt_of_le_of_lt (le_trans (by omega : P * P ≤ 2 * (P * P)) (le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))) he.hPP

lemma HsEnv.h2Pw {E : Env} {n P R_m : ℕ} (he : HsEnv E n P R_m) : 2 * P < 2 ^ E.w :=
  lt_of_le_of_lt (Nat.mul_le_mul_right P he.hP2) he.hPPw

lemma HsEnv.h2RPh_w {E : Env} {n P R_m : ℕ} (he : HsEnv E n P R_m) : 2 ^ RPhR3 P < 2 ^ E.w :=
  lt_of_le_of_lt (Nat.le_add_left _ _) he.hPP

lemma HsRegs.of_pers {E : Env} {n P R_m t : ℕ} {σ τ : St} (h : HsRegs E n P R_m t σ)
    (hEq : ∀ v ∈ hsPersRegs, τ.reg v = σ.reg v) : HsRegs E n P R_m t τ :=
  h.of_eq (h.hx.of (hEq fF (by decide)) (hEq fQ (by decide)) (hEq fH (by decide)) (hEq fL (by decide)))
    (fun v hv => hEq v (by
      rcases (by simpa using hv : v = hsN ∨ v = hsF ∨ v = hsQ2F ∨ v = hsQmod ∨ v = hsQShift ∨
        v = hsEpsD ∨ v = hsTwopi ∨ v = hsWJT ∨ v = hsWJP2 ∨ v = hsZpow ∨ v = hsSMax ∨ v = hsKa ∨
        v = hsTRec ∨ v = hsMTay ∨ v = hsLmP2 ∨ v = hsLmKmP2 ∨ v = hsRm ∨ v = hsKpr ∨ v = hsFftK ∨
        v = hsFftN ∨ v = hsWBase ∨ v = hsShiftOut ∨ v = hsP ∨ v = hsP2 ∨ v = hsPm1P2 ∨ v = hsDCls ∨
        v = hsRPh ∨ v = hsTgt) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl <;> decide))

lemma HsRegs.of_pers_noFL {E : Env} {n P R_m t : ℕ} {σ τ : St} (h : HsRegs E n P R_m t σ)
    (hL : τ.reg fL = F_hs n) (hEq : ∀ v ∈ hsPersRegsNoFL, τ.reg v = σ.reg v) : HsRegs E n P R_m t τ :=
  h.of_eq (h.hx.of (hEq fF (by decide)) (hEq fQ (by decide)) (hEq fH (by decide)) (hL.trans h.hx.rL.symm))
    (fun v hv => hEq v (by
      rcases (by simpa using hv : v = hsN ∨ v = hsF ∨ v = hsQ2F ∨ v = hsQmod ∨ v = hsQShift ∨
        v = hsEpsD ∨ v = hsTwopi ∨ v = hsWJT ∨ v = hsWJP2 ∨ v = hsZpow ∨ v = hsSMax ∨ v = hsKa ∨
        v = hsTRec ∨ v = hsMTay ∨ v = hsLmP2 ∨ v = hsLmKmP2 ∨ v = hsRm ∨ v = hsKpr ∨ v = hsFftK ∨
        v = hsFftN ∨ v = hsWBase ∨ v = hsShiftOut ∨ v = hsP ∨ v = hsP2 ∨ v = hsPm1P2 ∨ v = hsDCls ∨
        v = hsRPh ∨ v = hsTgt) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl <;> decide))

/-! ## 4. Pure-Math Bounds & Tape Properties -/

section PureMath

private lemma runP_unifSet_props {w : ℕ} (acc : ℕ → Bool) (L K : ℕ) (ρw : ℕ → BitVec w) :
    ∀ p x q, runP (unifSet (w := w) acc L K) ρw p = (some x, q) → acc x = true := by
  induction K with
  | zero => intro p x q h; simp [unifSet, runP] at h
  | succ K ih =>
    intro p x q h
    simp only [unifSet, lowBits, word, runP_bind, runP] at h
    split_ifs at h with ha
    · simp only [runP_ret, Prod.mk.injEq, Option.some.injEq] at h
      rw [← h.1]; exact ha
    · exact ih (p + 1) x q h

private lemma runP_primeDraw_bounds {w : ℕ} (L k K : ℕ) (ρw : ℕ → BitVec w) (p m q : ℕ)
    (h : runP (primeDraw (w := w) L k K) ρw p = (some m, q)) :
    2 ^ L < m ∧ m ≤ 2 ^ (L + k) := by
  simp only [primeDraw, runP_bind, runP_ret] at h
  rcases hu : runP (unifSet (w := w) (primeAcc L k) (L + k) K) ρw p with ⟨ox, q1⟩
  rw [hu] at h
  rcases ox with _ | x
  · simp at h
  · simp only [Option.map_some, Prod.mk.injEq, Option.some.injEq] at h
    have hacc := runP_unifSet_props (primeAcc L k) (L + k) K ρw p x q1 hu
    simp only [primeAcc, decide_eq_true_eq] at hacc
    have hle : 2 ^ L ≤ 2 ^ (L + k) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega

private lemma runP_unifCapped_lt_w {w : ℕ} (m L : ℕ) (ρw : ℕ → BitVec w) :
    ∀ K p v, (runP (unifCapped (w := w) m L K) ρw p).1 = some v → v < m
  | 0, _, _, h => by simp [unifCapped, runP] at h
  | K + 1, p, v, h => by
    simp only [unifCapped, lowBits, word, runP_bind, runP] at h
    split_ifs at h with hlt
    · simp only [runP_ret, Option.some.injEq] at h; omega
    · exact runP_unifCapped_lt_w m L ρw K (p + 1) v h

private lemma runP_drawBucketTrial_bounds {w : ℕ} (n P : ℕ) (ρw : ℕ → BitVec w) (p m c0 q : ℕ)
    (h : runP (drawBucketTrial (w := w) n P) ρw p = (some (m, c0), q)) :
    2 ^ LmR3 n < m ∧ m ≤ 2 ^ (LmR3 n + kmR3 n) ∧ c0 < P := by
  simp only [drawBucketTrial, runP_bind] at h
  rcases hm : runP (primeDraw (w := w) (LmR3 n) (kmR3 n) (KprimeR3 n)) ρw p with ⟨om, q1⟩
  rw [hm] at h
  rcases om with _ | m'
  · simp [runP] at h
  · simp only [runP_bind] at h
    rcases hc : runP (unifCapped (w := w) P (bitsFor P) (KaR3 n)) ρw q1 with ⟨oc, q2⟩
    rw [hc] at h
    rcases oc with _ | c0'
    · simp [runP] at h
    · simp only [runP_ret, Prod.mk.injEq, Option.some.injEq] at h
      rcases h with ⟨⟨rfl, rfl⟩, rfl⟩
      have hmb := runP_primeDraw_bounds (LmR3 n) (kmR3 n) (KprimeR3 n) ρw p m' q1 hm
      have hcb := runP_unifCapped_lt_w P (bitsFor P) ρw (KaR3 n) q1 c0' (by rw [hc])
      exact ⟨hmb.1, hmb.2, hcb⟩

private lemma runP_drawHarmTerm_bd {w n : ℕ} (F P : ℕ) (wt : Fin n → ℕ) (φ : Fin n → ZMod (Qmod n))
    (s Ka : ℕ) (hP : 0 < P) (ρw : ℕ → BitVec w) (p : ℕ) :
    let e := (runP (drawHarmTerm (w := w) F P wt φ s Ka) ρw p).1
    e.1 ≤ 2 ∧ e.2.1 < P ∧ e.2.2 < Qmod n := by
  dsimp only [drawHarmTerm]
  simp only [runP_bind]
  rcases runP (pickSub (w := w) (range n) s Ka) ρw p with ⟨_ | S, q1⟩
  · simp [runP, hP, NeZero.pos]
  · simp only [runP_bind, runP_ret]
    rcases hfe : (runP (drawHarmForElems (w := w) F P wt φ Ka (elems S)) ρw q1).1 with _ | ⟨sg, W, Φ⟩
    · simp [encodeHarmOpt, hP, NeZero.pos]
    · have hlt : ∀ (l : List ℕ) (r : ℕ) (sg : Bool) (W Φ : ℕ) (q : ℕ),
          runP (drawHarmForElems (w := w) F P wt φ Ka l) ρw r = (some (sg, W, Φ), q) →
          W < P ∧ Φ < Qmod n := by
        intro l; induction l with
        | nil => intro r sg W Φ q h; simp [drawHarmForElems, runP] at h; rcases h with ⟨⟨_, rfl, rfl⟩, _⟩; exact ⟨hP, NeZero.pos _⟩
        | cons a rest _ =>
          intro r sg W Φ q h
          simp only [drawHarmForElems, runP_bind] at h
          rcases h1 : runP (drawHarmElem (w := w) F n Ka) ρw r with ⟨_ | ⟨_, _, _⟩, q'⟩
          · rw [h1] at h; simp [runP] at h
          · rw [h1] at h; simp only [runP_bind] at h
            rcases h2 : runP (drawHarmForElems (w := w) F P wt φ Ka rest) ρw q' with ⟨_ | ⟨_, _, _⟩, q''⟩
            · rw [h2] at h; simp [runP] at h
            · rw [h2] at h; simp only [runP_ret, Prod.mk.injEq, Option.some.injEq] at h
              rcases h with ⟨⟨_, rfl, rfl⟩, _⟩
              exact ⟨Nat.mod_lt _ hP, Nat.mod_lt _ (NeZero.pos _)⟩
      obtain ⟨hW, hΦ⟩ := hlt (elems S) q1 sg W Φ _ (Prod.ext hfe rfl)
      simp only [encodeHarmOpt]; refine ⟨by split_ifs <;> omega, hW, hΦ⟩

private lemma runP_iidDraws_mem {w : ℕ} {α : Type} (p : Prog (BitVec w) α) (ρw : ℕ → BitVec w)
    (P : α → Prop) (hP : ∀ r, P (runP p ρw r).1) :
    ∀ R r x, x ∈ (runP (iidDraws R p) ρw r).1 → P x := by
  intro R; induction R with
  | zero => intro r x hx; simp [iidDraws, runP] at hx
  | succ R ih =>
    intro r x hx
    simp only [iidDraws, runP_bind, runP_ret, List.mem_cons] at hx
    rcases hx with rfl | hx'
    · exact hP r
    · exact ih _ x hx'

private lemma runP_seqL_mem {w : ℕ} {α β : Type} (f : α → Prog (BitVec w) β) (ρw : ℕ → BitVec w)
    (P : α → β → Prop) (hP : ∀ a r, P a (runP (f a) ρw r).1) :
    ∀ (l : List α) r pair, pair ∈ (runP (seqL l f) ρw r).1 → P pair.1 pair.2 := by
  intro l; induction l with
  | nil => intro r pair hp; simp [seqL, runP] at hp
  | cons a rest ih =>
    intro r pair hp
    simp only [seqL, runP_bind, runP_ret, List.mem_cons] at hp
    rcases hp with rfl | hp'
    · exact hP a r
    · exact ih _ pair hp'

private lemma runP_iidDraws_add' {w : ℕ} {α : Type} (p : Prog (BitVec w) α) (ρw : ℕ → BitVec w) :
    ∀ (a b r : ℕ),
      runP (iidDraws (a + b) p) ρw r =
        let x := runP (iidDraws a p) ρw r
        let y := runP (iidDraws b p) ρw x.2
        (x.1 ++ y.1, y.2) := by
  intro a; induction a with
  | zero => intro b r; simp [iidDraws, runP]
  | succ a ih =>
    intro b r
    rw [show a + 1 + b = (a + b) + 1 by omega]
    simp only [iidDraws, runP_bind, runP_ret, ih b]
    simp only [List.cons_append]

/-- Linear `L¹` magnitude bound for `nufftBucketsF` and `shiftDivF F ∘ nufftBucketsF`. -/
private lemma nufftBucketsF_abs_le {E : Env} {n P R_m : ℕ} (he : HsEnv E n P R_m)
    {K m a b c0 cr : ℕ} (hKP : K ≤ P) (hm_lo : 2 ^ LmR3 n < m) (hm_hi : m ≤ 2 ^ (LmR3 n + kmR3 n))
    (sk : List (ℕ × ℕ × ℕ)) (hSkLen : sk.length ≤ hsSkTotVal n) (h : Fin m) :
    have hm_le : m ≤ 2 ^ fftExpR3 n := by
      unfold fftExpR3; have : 2 ^ (LmR3 n + kmR3 n) ≤ 2 ^ (LmR3 n + kmR3 n + 2) :=
        Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    let bkt := nufftBucketsF (F_hs n) (fftExpR3 n) P (Qmod n) K m (tayDegR3 n) a b c0 cr hm_le sk h
    (|bkt.1| ≤ hsBktMagBound n P ∧ |bkt.2| ≤ hsBktMagBound n P) ∧
    (|(shiftDivF (F_hs n) bkt).1| ≤ hsPhaseMagBound n P ∧ |(shiftDivF (F_hs n) bkt).2| ≤ hsPhaseMagBound n P) := by
  have hm_pos : 0 < m := lt_trans (by positivity) hm_lo
  have hm4 : 4 * m ≤ 2 ^ fftExpR3 n := by
    unfold fftExpR3; rw [pow_add, show 2 ^ 2 = 4 by norm_num]; omega
  have hm_le : m ≤ 2 ^ fftExpR3 n := by omega
  have hP : 0 < P := by have := he.hP2; omega
  set F := F_hs n
  set κ := fftExpR3 n
  set M := tayDegR3 n
  set q0 := K / m
  have hq0_le : q0 ≤ P / 2 ^ LmR3 n :=
    le_trans (Nat.div_le_div_right hKP) (Nat.div_le_div_left hm_lo.le (by positivity))
  set B_in : ℤ := 8 * (((P / 2 ^ LmR3 n : ℕ) : ℤ) + 1) * (2 : ℤ) ^ F
  have hB0 : 0 ≤ B_in := by positivity
  have hB1_le : 8 * ((q0 : ℤ) + 1) * (2 : ℤ) ^ F ≤ B_in := by
    dsimp only [B_in]
    have hqZ : (q0 : ℤ) ≤ ((P / 2 ^ LmR3 n : ℕ) : ℤ) := by exact_mod_cast hq0_le
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have hB2_le : (2 : ℤ) ^ (F + 1) ≤ B_in := by
    dsimp only [B_in]; rw [pow_succ']
    exact mul_le_mul_of_nonneg_right (by linarith [Int.natCast_nonneg (P / 2 ^ LmR3 n)]) (by positivity)
  set terms1 := sk.map (makeTermMain F κ P (Qmod n) m q0 a b c0 cr)
  set terms2 := sk.map (makeTermRem F κ P (Qmod n) m q0 a b c0 cr)
  have hY1 := nufft1DF_abs_le (M_tay := M) (B_in := B_in) (by have := he.hF16; omega) he.h60κ hm_pos hm_le hB0 terms1 (fun t ht => by
    rw [show terms1 = sk.map _ from rfl, List.mem_map] at ht
    rcases ht with ⟨e, _, rfl⟩
    have hb := makeTermMain_bounds (Q := Qmod n) (q0 := q0) (a := a) (b := b) (c0 := c0) (cr := cr)
      he.hF16 he.h30F hP hm4 he.hEps_err e
    exact ⟨hb.1, hb.2.1, hb.2.2.1.trans hB1_le, hb.2.2.2.trans hB1_le⟩) h
  have hY2 := nufft1DF_abs_le (M_tay := M) (B_in := B_in) (by have := he.hF16; omega) he.h60κ hm_pos hm_le hB0 terms2 (fun t ht => by
    rw [show terms2 = sk.map _ from rfl, List.mem_map] at ht
    rcases ht with ⟨e, _, rfl⟩
    have hb := makeTermRem_bounds (Q := Qmod n) (q0 := q0) (a := a) (b := b) (c0 := c0) (cr := cr)
      he.hF16 he.h30F hP hm4 e
    exact ⟨hb.1, hb.2.1, hb.2.2.1.trans hB2_le, hb.2.2.2.trans hB2_le⟩) h
  have hlen1 : (terms1.length : ℤ) ≤ (hsSkTotVal n : ℤ) := by
    rw [show terms1.length = sk.length from List.length_map _]; exact_mod_cast hSkLen
  have hlen2 : (terms2.length : ℤ) ≤ (hsSkTotVal n : ℤ) := by
    rw [show terms2.length = sk.length from List.length_map _]; exact_mod_cast hSkLen
  set Smax : ℤ := (hsSkTotVal n : ℤ) * (2 * (2 * B_in + (M : ℤ)))
  have hS1 : (terms1.length : ℤ) * (2 * (2 * B_in + (M : ℤ))) ≤ Smax :=
    mul_le_mul_of_nonneg_right hlen1 (by positivity)
  have hS2 : (terms2.length : ℤ) * (2 * (2 * B_in + (M : ℤ))) ≤ Smax :=
    mul_le_mul_of_nonneg_right hlen2 (by positivity)
  have hhalf : ∀ z : ℤ, z ≤ (M : ℤ) * (2 * Smax + 4 * (2 : ℤ) ^ κ + 1) →
      2 * z ≤ hsBktMagBound n P := fun z hz => by
    unfold hsBktMagBound; dsimp only [Smax, B_in, F, κ, M] at hz ⊢; linarith
  have hY1_bd : |(nufft1DF F κ m M hm_le terms1 h).1| ≤ (M : ℤ) * (2 * Smax + 4 * (2 : ℤ) ^ κ + 1) ∧
      |(nufft1DF F κ m M hm_le terms1 h).2| ≤ (M : ℤ) * (2 * Smax + 4 * (2 : ℤ) ^ κ + 1) := by
    have hM0 : (0 : ℤ) ≤ M := Int.natCast_nonneg M
    have hmono := mul_le_mul_of_nonneg_left (show 2 * ((terms1.length : ℤ) * (2 * (2 * B_in + (M : ℤ)))) + 4 * (2 : ℤ) ^ κ + 1 ≤
      2 * Smax + 4 * (2 : ℤ) ^ κ + 1 by linarith only [hS1]) hM0
    exact ⟨hY1.1.trans hmono, hY1.2.trans hmono⟩
  have hY2_bd : |(nufft1DF F κ m M hm_le terms2 h).1| ≤ (M : ℤ) * (2 * Smax + 4 * (2 : ℤ) ^ κ + 1) ∧
      |(nufft1DF F κ m M hm_le terms2 h).2| ≤ (M : ℤ) * (2 * Smax + 4 * (2 : ℤ) ^ κ + 1) := by
    have hM0 : (0 : ℤ) ≤ M := Int.natCast_nonneg M
    have hmono := mul_le_mul_of_nonneg_left (show 2 * ((terms2.length : ℤ) * (2 * (2 * B_in + (M : ℤ)))) + 4 * (2 : ℤ) ^ κ + 1 ≤
      2 * Smax + 4 * (2 : ℤ) ^ κ + 1 by linarith only [hS2]) hM0
    exact ⟨hY2.1.trans hmono, hY2.2.trans hmono⟩
  have hbkt_bd : |(nufftBucketsF F κ P (Qmod n) K m M a b c0 cr hm_le sk h).1| ≤ hsBktMagBound n P ∧
      |(nufftBucketsF F κ P (Qmod n) K m M a b c0 cr hm_le sk h).2| ≤ hsBktMagBound n P := by
    unfold nufftBucketsF
    split_ifs
    · have h1 := (abs_add_le _ _).trans (add_le_add hY1_bd.1 hY2_bd.1)
      have h2 := (abs_add_le _ _).trans (add_le_add hY1_bd.2 hY2_bd.2)
      exact ⟨by linarith [hhalf _ le_rfl], by linarith [hhalf _ le_rfl]⟩
    · have hnn : 0 ≤ (M : ℤ) * (2 * Smax + 4 * (2 : ℤ) ^ κ + 1) := by positivity
      exact ⟨by linarith [hY1_bd.1, hhalf _ le_rfl], by linarith [hY1_bd.2, hhalf _ le_rfl]⟩
  have h2Fp : (0 : ℤ) < (2 : ℤ) ^ F := by positivity
  have hsh_bd : |(shiftDivF F (nufftBucketsF F κ P (Qmod n) K m M a b c0 cr hm_le sk h)).1| ≤ hsPhaseMagBound n P ∧
      |(shiftDivF F (nufftBucketsF F κ P (Qmod n) K m M a b c0 cr hm_le sk h)).2| ≤ hsPhaseMagBound n P := by
    unfold shiftDivF hsPhaseMagBound; dsimp only
    refine ⟨?_, ?_⟩
    · have h1 := abs_ediv_le_add_one (nufftBucketsF F κ P (Qmod n) K m M a b c0 cr hm_le sk h).1 h2Fp
      have h2 := Int.ediv_le_ediv h2Fp hbkt_bd.1
      linarith only [h1, h2]
    · have h1 := abs_ediv_le_add_one (nufftBucketsF F κ P (Qmod n) K m M a b c0 cr hm_le sk h).2 h2Fp
      have h2 := Int.ediv_le_ediv h2Fp hbkt_bd.2
      linarith only [h1, h2]
  exact ⟨hbkt_bd, hsh_bd⟩

private lemma prod_le_prod_nn {ι : Type*} [DecidableEq ι] (s : Finset ι) {f g : ι → ℝ}
    (h0 : ∀ i ∈ s, 0 ≤ f i) (h1 : ∀ i ∈ s, f i ≤ g i) : ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  induction s using Finset.induction with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact mul_le_mul (h1 a (Finset.mem_insert_self a t))
      (ih (fun i hi => h0 i (Finset.mem_insert_of_mem hi)) (fun i hi => h1 i (Finset.mem_insert_of_mem hi)))
      (Finset.prod_nonneg fun i hi => h0 i (Finset.mem_insert_of_mem hi))
      ((h0 a (Finset.mem_insert_self a t)).trans (h1 a (Finset.mem_insert_self a t)))

/-- Consequence of `he.hFNorm_err`: per-coordinate `cCoordF` bound, `fNormF` bound, `Nat.log2` bound,
and `jcQ` bound. -/
private lemma hs_eval_math_bounds {E : Env} {n P R_m : ℕ} (he : HsEnv E n P R_m)
    (wt : Fin n → ℕ) (φ : Fin n → ZMod (Qmod n)) (t k : ℕ) :
    (∀ i : Fin n, |((cCoordF n (F_hs n) (F_hs n) P wt k φ i : ℝ) / 2 ^ F_hs n)| ≤ 1 + 1 / (4 * (n : ℝ))) ∧
    |fNormF n (F_hs n) (F_hs n) P wt k φ| ≤ 2 ^ (F_hs n + 2) ∧
    Nat.log2 ((fNormF n (F_hs n) (F_hs n) P wt k φ).natAbs ^ 2 / ZpowF (F_hs n) n) ≤ 2 * F_hs n ∧
    ((n : ℝ) + 1) * (60 * (F_hs n : ℝ) + 6) / 2 ^ F_hs n ≤ 1 ∧
    |(jcQ (F_hs n) (F_hs n) P (Qmod n) t k (fun i => (φ i).val) wt).1| ≤ 2 ^ (F_hs n + 1) ∧
    |(jcQ (F_hs n) (F_hs n) P (Qmod n) t k (fun i => (φ i).val) wt).2| ≤ 2 ^ (F_hs n + 1) := by
  haveI : NeZero P := ⟨by have := he.hP2; omega⟩
  have hP : 0 < P := by have := he.hP2; omega
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast he.hn
  have h2F : (0 : ℝ) < 2 ^ F_hs n := by positivity
  have hsmall : 30 * (F_hs n : ℝ) / 2 ^ F_hs n ≤ 1 := by
    rw [div_le_one h2F]; exact_mod_cast he.h30F
  set δ0 : ℝ := 2 * (n : ℝ) * (30 * (F_hs n : ℝ) / 2 ^ F_hs n +
      7 * (n : ℝ) / 2 ^ F_hs n + 3 * (n : ℝ) / 2 ^ F_hs n) + 4 / 2 ^ F_hs n
  have hδ0_nn : 0 ≤ δ0 := by dsimp only [δ0]; positivity
  have hδ0_le : δ0 ≤ 1 / (4 * (n : ℝ)) := by
    have h1 : δ0 ≤ (n : ℝ) * δ0 := le_mul_of_one_le_left hδ0_nn hnR
    exact h1.trans he.hFNorm_err
  have hδ1 : (n : ℝ) * δ0 ≤ 1 := by
    have h1 : (1 : ℝ) / (4 * (n : ℝ)) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
    exact he.hFNorm_err.trans h1
  -- (1) `cCoordF`
  have hC : ∀ i : Fin n, |((cCoordF n (F_hs n) (F_hs n) P wt k φ i : ℝ) / 2 ^ F_hs n)| ≤ 1 + 1 / (4 * (n : ℝ)) := by
    intro i
    have herr := cCoordF_err he.hn (by have := he.hF16; omega) (by have := he.hF16; omega) hP he.hQdiv hsmall wt k φ i
    have hc1 : |cFun n (xAngle n P (fun j => (wt j : ℤ)) k φ i)| ≤ 1 := by
      have h1 := abs_cFun_le n (xAngle n P (fun j => (wt j : ℤ)) k φ i)
      have h2 : 1 / (1 + epsR n) ≤ 1 := by rw [div_le_one (by linarith [epsR_pos n])]; linarith [epsR_pos n]
      exact h1.trans h2
    have htri := abs_sub_abs_le_abs_sub ((cCoordF n (F_hs n) (F_hs n) P wt k φ i : ℝ) / 2 ^ F_hs n)
      (cFun n (xAngle n P (fun j => (wt j : ℤ)) k φ i))
    have h3 : (1 : ℝ) / 2 ^ F_hs n ≤ 4 / 2 ^ F_hs n := div_le_div_of_nonneg_right (by norm_num) h2F.le
    dsimp only [δ0] at hδ0_le
    linarith
  -- (2) `fNormF`
  have hfNorm_bd : |fNormF n (F_hs n) (F_hs n) P wt k φ| ≤ 2 ^ (F_hs n + 2) := by
    have herr := fNormF_err he.hn (by have := he.hF16; omega) (by have := he.hF16; omega) hP he.hQdiv hsmall wt k φ hδ1
    have hprod_le : (2 : ℝ) ^ (-(n : ℤ)) * ∏ i : Fin n, fFun n (xAngle n P (fun m => (wt m : ℤ)) k φ i) ≤ 1 := by
      have hfac : ∀ i : Fin n, fFun n (xAngle n P (fun m => (wt m : ℤ)) k φ i) ≤ 2 := by
        intro i; unfold fFun
        have h1 := abs_cFun_le n (xAngle n P (fun m => (wt m : ℤ)) k φ i)
        have h2 : 1 / (1 + epsR n) ≤ 1 := by rw [div_le_one (by linarith [epsR_pos n])]; linarith [epsR_pos n]
        linarith [(abs_le.mp (h1.trans h2)).2]
      have hfac0 : ∀ i : Fin n, 0 ≤ fFun n (xAngle n P (fun m => (wt m : ℤ)) k φ i) := by
        intro i; unfold fFun
        have h1 := abs_cFun_le n (xAngle n P (fun m => (wt m : ℤ)) k φ i)
        have h2 : 1 / (1 + epsR n) ≤ 1 := by rw [div_le_one (by linarith [epsR_pos n])]; linarith [epsR_pos n]
        linarith [(abs_le.mp (h1.trans h2)).1]
      have hp : ∏ i : Fin n, fFun n (xAngle n P (fun m => (wt m : ℤ)) k φ i) ≤ ∏ _i : Fin n, (2 : ℝ) :=
        prod_le_prod_nn Finset.univ (fun i _ => hfac0 i) (fun i _ => hfac i)
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hp
      have hinv : (2 : ℝ) ^ (-(n : ℤ)) * (2 : ℝ) ^ n = 1 := by
        rw [zpow_neg, zpow_natCast, inv_mul_cancel₀ (by positivity)]
      calc (2 : ℝ) ^ (-(n : ℤ)) * ∏ i : Fin n, fFun n (xAngle n P (fun m => (wt m : ℤ)) k φ i)
          ≤ (2 : ℝ) ^ (-(n : ℤ)) * (2 : ℝ) ^ n := mul_le_mul_of_nonneg_left hp (by positivity)
        _ = 1 := hinv
    have hprod_nn : 0 ≤ (2 : ℝ) ^ (-(n : ℤ)) * ∏ i : Fin n, fFun n (xAngle n P (fun m => (wt m : ℤ)) k φ i) := by
      refine mul_nonneg (by positivity) (Finset.prod_nonneg fun i _ => ?_)
      unfold fFun
      have h1 := abs_cFun_le n (xAngle n P (fun m => (wt m : ℤ)) k φ i)
      have h2 : 1 / (1 + epsR n) ≤ 1 := by rw [div_le_one (by linarith [epsR_pos n])]; linarith [epsR_pos n]
      linarith [(abs_le.mp (h1.trans h2)).1]
    have habs_div : |((fNormF n (F_hs n) (F_hs n) P wt k φ : ℝ) / 2 ^ F_hs n)| ≤ 2 := by
      have htri := abs_sub_abs_le_abs_sub ((fNormF n (F_hs n) (F_hs n) P wt k φ : ℝ) / 2 ^ F_hs n)
        ((2 : ℝ) ^ (-(n : ℤ)) * ∏ i : Fin n, fFun n (xAngle n P (fun m => (wt m : ℤ)) k φ i))
      rw [abs_of_nonneg hprod_nn] at htri
      have herr1 : |((fNormF n (F_hs n) (F_hs n) P wt k φ : ℝ) / 2 ^ F_hs n) -
          (2 : ℝ) ^ (-(n : ℤ)) * ∏ i : Fin n, fFun n (xAngle n P (fun m => (wt m : ℤ)) k φ i)| ≤ 1 :=
        herr.trans hδ1
      linarith only [htri, herr1, hprod_le]
    have hmul : |((fNormF n (F_hs n) (F_hs n) P wt k φ : ℝ))| ≤ 2 * 2 ^ F_hs n := by
      rw [abs_div, abs_of_pos h2F] at habs_div
      exact (div_le_iff₀ h2F).mp habs_div
    have hle4 : (|fNormF n (F_hs n) (F_hs n) P wt k φ| : ℝ) ≤ ((2 : ℤ) ^ (F_hs n + 2) : ℝ) := by
      have hc : (|fNormF n (F_hs n) (F_hs n) P wt k φ| : ℝ) = |(fNormF n (F_hs n) (F_hs n) P wt k φ : ℝ)| := by exact_mod_cast rfl
      have hpow : ((2 : ℤ) ^ (F_hs n + 2) : ℝ) = 4 * (2 : ℝ) ^ F_hs n := by push_cast; rw [pow_add]; ring
      linarith
    exact_mod_cast hle4
  -- (3) `Nat.log2 ≤ 2 * F_hs n`
  have hLog : Nat.log2 ((fNormF n (F_hs n) (F_hs n) P wt k φ).natAbs ^ 2 / ZpowF (F_hs n) n) ≤ 2 * F_hs n := by
    have hna : (fNormF n (F_hs n) (F_hs n) P wt k φ).natAbs ≤ 2 ^ (F_hs n + 2) := by
      have : ((fNormF n (F_hs n) (F_hs n) P wt k φ).natAbs : ℤ) = |fNormF n (F_hs n) (F_hs n) P wt k φ| := Int.natCast_natAbs _
      exact_mod_cast (this ▸ hfNorm_bd)
    have hq_le : (fNormF n (F_hs n) (F_hs n) P wt k φ).natAbs ^ 2 / ZpowF (F_hs n) n ≤ 2 ^ (2 * F_hs n) := by
      refine Nat.div_le_of_le_mul ?_
      calc (fNormF n (F_hs n) (F_hs n) P wt k φ).natAbs ^ 2
          ≤ (2 ^ (F_hs n + 2)) ^ 2 := Nat.pow_le_pow_left hna 2
        _ = 16 * 2 ^ (2 * F_hs n) := by rw [← pow_mul]; ring_nf
        _ ≤ ZpowF (F_hs n) n * 2 ^ (2 * F_hs n) := Nat.mul_le_mul_right _ he.hZpow16
    have hlt : (fNormF n (F_hs n) (F_hs n) P wt k φ).natAbs ^ 2 / ZpowF (F_hs n) n < 2 ^ (2 * F_hs n + 1) := by
      have : 2 ^ (2 * F_hs n) < 2 ^ (2 * F_hs n + 1) := Nat.pow_lt_pow_right (by norm_num) (by omega)
      omega
    by_cases h0 : (fNormF n (F_hs n) (F_hs n) P wt k φ).natAbs ^ 2 / ZpowF (F_hs n) n = 0
    · rw [h0]; simp
    · exact Nat.le_of_lt_succ ((Nat.log2_lt h0).mpr hlt)
  -- (4) `hD` for `hsJcQC_den` and `jcQ_err`
  have hD : ((n : ℝ) + 1) * (60 * (F_hs n : ℝ) + 6) / 2 ^ F_hs n ≤ 1 := by
    have hF1 : (1 : ℝ) ≤ F_hs n := by exact_mod_cast (show 1 ≤ F_hs n by have := he.hF16; omega)
    have hstep : ((n : ℝ) + 1) * (60 * (F_hs n : ℝ) + 6) / 2 ^ F_hs n ≤
        4 * ((n : ℝ) * (2 * (n : ℝ) * (30 * (F_hs n : ℝ) / 2 ^ F_hs n +
          7 * (n : ℝ) / 2 ^ F_hs n + 3 * (n : ℝ) / 2 ^ F_hs n) + 4 / 2 ^ F_hs n)) := by
      have heq : 4 * ((n : ℝ) * (2 * (n : ℝ) * (30 * (F_hs n : ℝ) / 2 ^ F_hs n +
          7 * (n : ℝ) / 2 ^ F_hs n + 3 * (n : ℝ) / 2 ^ F_hs n) + 4 / 2 ^ F_hs n)) =
          (240 * (n : ℝ) ^ 2 * (F_hs n : ℝ) + 80 * (n : ℝ) ^ 3 + 16 * (n : ℝ)) / 2 ^ F_hs n := by
        field_simp [h2F.ne']; ring
      rw [heq]
      refine div_le_div_of_nonneg_right ?_ h2F.le
      have hn2 : (n : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
      have hn3 : (n : ℝ) ^ 2 ≤ (n : ℝ) ^ 3 := by nlinarith
      have hnf : (n : ℝ) * (F_hs n : ℝ) ≤ (n : ℝ) ^ 2 * (F_hs n : ℝ) := by nlinarith
      have hF16 : (16 : ℝ) ≤ F_hs n := by exact_mod_cast he.hF16
      nlinarith
    have h4δ : 4 * ((n : ℝ) * δ0) ≤ 1 := by
      have h1 := mul_le_mul_of_nonneg_left he.hFNorm_err (by norm_num : (0 : ℝ) ≤ 4)
      have h2 : (4 : ℝ) * (1 / (4 * (n : ℝ))) = 1 / (n : ℝ) := by
        have hn0 : (n : ℝ) ≠ 0 := by linarith
        field_simp [hn0]
      have h3 : (1 : ℝ) / (n : ℝ) ≤ 1 := by rw [div_le_one (by linarith)]; exact hnR
      dsimp only [δ0]; linarith only [h1, h2, h3]
    exact hstep.trans h4δ
  -- (5) `jcQ` component bounds via `jcQ_err`
  have hDjc : ((n : ℝ) + 1) * (30 * (F_hs n : ℝ) / 2 ^ F_hs n + 7 / 2 ^ F_hs n + 4 / 2 ^ F_hs n) ≤ 1 := by
    have hstep : ((n : ℝ) + 1) * (30 * (F_hs n : ℝ) / 2 ^ F_hs n + 7 / 2 ^ F_hs n + 4 / 2 ^ F_hs n) ≤
        ((n : ℝ) + 1) * (60 * (F_hs n : ℝ) + 6) / 2 ^ F_hs n := by
      have hF1 : (1 : ℝ) ≤ F_hs n := by exact_mod_cast (show 1 ≤ F_hs n by have := he.hF16; omega)
      rw [mul_div_assoc ((n : ℝ) + 1)]
      refine mul_le_mul_of_nonneg_left (a := (n : ℝ) + 1) ?_ (by positivity)
      rw [show 30 * (F_hs n : ℝ) / 2 ^ F_hs n + 7 / 2 ^ F_hs n + 4 / 2 ^ F_hs n =
        (30 * (F_hs n : ℝ) + 11) / 2 ^ F_hs n by ring]
      exact div_le_div_of_nonneg_right (by linarith) h2F.le
    exact hstep.trans hD
  have hjc_err := jcQ_err (F_hs n) (F_hs n) P t k (by have := he.hF16; omega) he.h30F he.hQdiv φ wt hDjc
  have hJ_le : ‖((2 : ℝ) ^ n : ℂ)⁻¹ * Jval n P (fun i => (wt i : ℤ)) (t : ℤ) k φ‖ ≤ 1 := by
    rw [norm_mul, norm_inv, norm_pow, Complex.norm_real, Real.norm_ofNat]
    have hJv : ‖Jval n P (fun i => (wt i : ℤ)) (t : ℤ) k φ‖ ≤ (2 : ℝ) ^ n := by
      unfold Jval
      rw [norm_mul, norm_cis1, one_mul, norm_prod]
      calc ∏ i : Fin n, ‖(1 : ℂ) + Complex.exp (Complex.I * (xAngle n P (fun i => (wt i : ℤ)) k φ i : ℂ))‖
          ≤ ∏ _i : Fin n, (2 : ℝ) := prod_le_prod_nn Finset.univ (fun _ _ => norm_nonneg _) (fun i _ => by
            calc ‖(1 : ℂ) + Complex.exp (Complex.I * (xAngle n P (fun i => (wt i : ℤ)) k φ i : ℂ))‖
                ≤ ‖(1 : ℂ)‖ + ‖Complex.exp (Complex.I * (xAngle n P (fun i => (wt i : ℤ)) k φ i : ℂ))‖ := norm_add_le _ _
              _ = 2 := by rw [norm_one, mul_comm, Complex.norm_exp_ofReal_mul_I]; norm_num)
        _ = (2 : ℝ) ^ n := by simp
    have h2np : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    calc ((2 : ℝ) ^ n)⁻¹ * ‖Jval n P (fun i => (wt i : ℤ)) (t : ℤ) k φ‖
        ≤ ((2 : ℝ) ^ n)⁻¹ * (2 : ℝ) ^ n := mul_le_mul_of_nonneg_left hJv (by positivity)
      _ = 1 := inv_mul_cancel₀ h2np.ne'
  have hjc_norm : ‖toC (F_hs n) (jcQ (F_hs n) (F_hs n) P (Qmod n) t k (fun i => (φ i).val) wt)‖ ≤ 2 := by
    have h1 := norm_add_le (toC (F_hs n) (jcQ (F_hs n) (F_hs n) P (Qmod n) t k (fun i => (φ i).val) wt) -
      ((2 : ℝ) ^ n : ℂ)⁻¹ * Jval n P (fun i => (wt i : ℤ)) (t : ℤ) k φ)
      (((2 : ℝ) ^ n : ℂ)⁻¹ * Jval n P (fun i => (wt i : ℤ)) (t : ℤ) k φ)
    rw [sub_add_cancel] at h1; linarith
  have hjc1 : |(jcQ (F_hs n) (F_hs n) P (Qmod n) t k (fun i => (φ i).val) wt).1| ≤ 2 ^ (F_hs n + 1) := by
    have h1 := (Complex.abs_re_le_norm _).trans hjc_norm
    simp only [toC, abs_div, abs_of_pos h2F] at h1
    have h2 := (div_le_iff₀ h2F).mp h1
    have hc : (|(jcQ (F_hs n) (F_hs n) P (Qmod n) t k (fun i => (φ i).val) wt).1| : ℝ) =
        |((jcQ (F_hs n) (F_hs n) P (Qmod n) t k (fun i => (φ i).val) wt).1 : ℝ)| := by exact_mod_cast rfl
    have hpow : ((2 : ℤ) ^ (F_hs n + 1) : ℝ) = 2 * (2 : ℝ) ^ F_hs n := by push_cast; rw [pow_succ']
    exact_mod_cast (show (|(jcQ (F_hs n) (F_hs n) P (Qmod n) t k (fun i => (φ i).val) wt).1| : ℝ) ≤
      ((2 : ℤ) ^ (F_hs n + 1) : ℝ) by linarith)
  have hjc2 : |(jcQ (F_hs n) (F_hs n) P (Qmod n) t k (fun i => (φ i).val) wt).2| ≤ 2 ^ (F_hs n + 1) := by
    have h1 := (Complex.abs_im_le_norm _).trans hjc_norm
    simp only [toC, abs_div, abs_of_pos h2F] at h1
    have h2 := (div_le_iff₀ h2F).mp h1
    have hc : (|(jcQ (F_hs n) (F_hs n) P (Qmod n) t k (fun i => (φ i).val) wt).2| : ℝ) =
        |((jcQ (F_hs n) (F_hs n) P (Qmod n) t k (fun i => (φ i).val) wt).2 : ℝ)| := by exact_mod_cast rfl
    have hpow : ((2 : ℤ) ^ (F_hs n + 1) : ℝ) = 2 * (2 : ℝ) ^ F_hs n := by push_cast; rw [pow_succ']
    exact_mod_cast (show (|(jcQ (F_hs n) (F_hs n) P (Qmod n) t k (fun i => (φ i).val) wt).2| : ℝ) ≤
      ((2 : ℤ) ^ (F_hs n + 1) : ℝ) by linarith)
  exact ⟨hC, hfNorm_bd, hLog, hD, hjc1, hjc2⟩

end PureMath

/-! ## 5. Machine Execution Proofs (`hsDrawTrialsC` → `hsRecoverClassC` → `hsClassEvalC` → `hsChkC`) -/

section Machine
variable (E : Env) (ρw : ℕ → BitVec E.w) (hρ : ∀ r, (ρw r).toNat = E.ρ r)

include hρ in
/-- Theorem 1: `hsDrawTrialsC` matches `iidDraws (TRecR3 n) (drawBucketTrial n P)` bit-for-bit
and tape-position-exact. -/
theorem hsDrawTrialsC_den (σ : St) {n P R_m t : ℕ} (he : HsEnv E n P R_m)
    (hr : HsRegs E n P R_m t σ) :
    ∃ τ c, den E hsDrawTrialsC σ = (.ok τ, c) ∧ c ≤ hsDrawTrialsCost n R_m ∧
      τ.pos = (runP (iidDraws (TRecR3 n) (drawBucketTrial (w := E.w) n P)) ρw σ.pos).2 ∧
      (let trials := (runP (iidDraws (TRecR3 n) (drawBucketTrial (w := E.w) n P)) ρw σ.pos).1
       trials.length = TRecR3 n ∧
       ∀ i < TRecR3 n, match trials.getD i none with
         | none => τ.arr aHsTrOk i = 0
         | some (m, c0) => τ.arr aHsTrOk i = 1 ∧ τ.arr aHsTrM i = m ∧ τ.arr aHsTrC0 i = c0) ∧
      (∀ y, y ∉ wr hsDrawTrialsC → τ.reg y = σ.reg y) ∧
      (∀ a, a ≠ aHsTrOk → a ≠ aHsTrM → a ≠ aHsTrC0 → τ.arr a = σ.arr a) := by
  have hw1 : 1 ≤ E.w := by have := he.hw; omega
  have h1w : 1 < 2 ^ E.w := Nat.one_lt_two_pow (by omega)
  have hPw : P < 2 ^ E.w := he.hPw
  have hP2w : 2 ^ bitsFor P < 2 ^ E.w := Nat.pow_lt_pow_right (by norm_num) he.hP2_lt
  have hLmKm_w : 2 ^ (LmR3 n + kmR3 n) < 2 ^ E.w := lt_of_le_of_lt (Nat.le_add_right _ 2) he.hLmKm_w
  have hLm_w : 2 ^ LmR3 n < 2 ^ E.w := lt_of_le_of_lt (Nat.pow_le_pow_right (by norm_num) (by omega)) hLmKm_w
  have hRm_w : R_m < 2 ^ E.w := by
    have : R_m ≤ (R_m + 2) * (R_m + 2) := le_trans (by omega) (Nat.le_mul_self (R_m + 2))
    have := he.hRm_w; omega
  have hKeepPr : ∀ v ∈ [hsLmP2, hsLmKmP2, hsRm, hsKpr, hsP2, hsP, hsKa, hsTRec, htTr], v ∉ wr primeC := by decide +kernel
  have hKeepU : ∀ v ∈ [hsLmP2, hsLmKmP2, hsRm, hsKpr, hsP2, hsP, hsKa, hsTRec, htTr, htM], v ∉ wr unifC := by decide +kernel
  let trP := drawBucketTrial (w := E.w) n P
  let bTrElse : Cm :=
    .seq (.asg htM (.r aqV))
    (.seq (.asg sP (.r hsP2))
    (.seq (.asg sM (.r hsP))
    (.seq (.asg sK (.r hsKa))
    (.seq unifC
          (.ite (.r sF) (.k 1)
            (.sto aHsTrOk (.r htTr) (.k 0))
            (.seq (.sto aHsTrOk (.r htTr) (.k 1))
            (.seq (.sto aHsTrM (.r htTr) (.r htM))
                  (.sto aHsTrC0 (.r htTr) (.r sV)))))))))
  let bTr : Cm :=
    .seq (.asg aqA (.r hsLmP2))
    (.seq (.asg aqB (.r hsLmKmP2))
    (.seq (.asg aqR (.r hsRm))
    (.seq (.asg aqK (.r hsKpr))
    (.seq primeC
          (.ite (.r aqF) (.k 1)
            (.sto aHsTrOk (.r htTr) (.k 0))
            bTrElse)))))
  let I : ℕ → St → Prop := fun j τ =>
    τ.pos = (runP (iidDraws j trP) ρw σ.pos).2 ∧
    (runP (iidDraws j trP) ρw σ.pos).1.length = j ∧
    (∀ i < j, match (runP (iidDraws j trP) ρw σ.pos).1.getD i none with
      | none => τ.arr aHsTrOk i = 0
      | some (m, c0) => τ.arr aHsTrOk i = 1 ∧ τ.arr aHsTrM i = m ∧ τ.arr aHsTrC0 i = c0) ∧
    τ.reg hsLmP2 = 2 ^ LmR3 n ∧ τ.reg hsLmKmP2 = 2 ^ (LmR3 n + kmR3 n) ∧
    τ.reg hsRm = R_m ∧ τ.reg hsKpr = KprimeR3 n ∧
    τ.reg hsP2 = 2 ^ bitsFor P ∧ τ.reg hsP = P ∧ τ.reg hsKa = KaR3 n ∧
    (∀ a, a ≠ aHsTrOk → a ≠ aHsTrM → a ≠ aHsTrC0 → τ.arr a = σ.arr a)
  have hI0 : I 0 σ := ⟨by simp [iidDraws, runP], by simp [iidDraws, runP],
    fun _ h => absurd h (Nat.not_lt_zero _),
    hr.rLmP2, hr.rLmKmP2, hr.rRm, hr.rKpr, hr.rP2, hr.rP, hr.rKa, fun _ _ _ _ => rfl⟩
  let stepCost := KprimeR3 n * (40 * R_m + 63) + 25 * KaR3 n + 115
  obtain ⟨τ1, c1, d1, hc1, hI1⟩ := rep_inv (E := E) (s := bTr) (c := htTr) (n := hsTRec) (σ := σ)
    (by rw [hr.rTRec]; have := he.hTRec_w; omega) stepCost I hI0 (by
      intro j hj τ ⟨hPosτ, hLenτ, hPrevτ, rLmτ, rLmKmτ, rRmτ, rKprτ, rP2τ, rPτ, rKaτ, hArrτ⟩
      rw [hr.rTRec] at hj
      set τ0 := τ.set htTr j
      have hAj : E.A * (j + 1) ≤ 2 ^ (E.w - 1) := le_trans (Nat.mul_le_mul_left _ (by omega)) he.hATr
      have hjw : j < 2 ^ E.w := by have := he.hTRec_w; omega
      have s0 := den_asg_eq (E := E) (σ := τ0) (x := aqA) (e := .r hsLmP2) (by simp [sf]) (ev_r' (by simp [τ0, rLmτ]) hLm_w) hLm_w
      set τ1s := τ0.set aqA (2 ^ LmR3 n)
      have s1 := den_asg_eq (E := E) (σ := τ1s) (x := aqB) (e := .r hsLmKmP2) (by simp [sf]) (ev_r' (by simp [τ1s, τ0, rLmKmτ]) hLmKm_w) hLmKm_w
      set τ2s := τ1s.set aqB (2 ^ (LmR3 n + kmR3 n))
      have s2 := den_asg_eq (E := E) (σ := τ2s) (x := aqR) (e := .r hsRm) (by simp [sf]) (ev_r' (by simp [τ2s, τ1s, τ0, rRmτ]) hRm_w) hRm_w
      set τ3s := τ2s.set aqR R_m
      have s3 := den_asg_eq (E := E) (σ := τ3s) (x := aqK) (e := .r hsKpr) (by simp [sf]) (ev_r' (by simp [τ3s, τ2s, τ1s, τ0, rKprτ]) he.hKpr_w) he.hKpr_w
      set τ4s := τ3s.set aqK (KprimeR3 n)
      obtain ⟨τ5, cPr, sPr, hcPr, hPos5, hF5, hV5, hFr5, hArr5⟩ :=
        primeC_den (E := E) ρw hρ τ4s (LmR3 n) (kmR3 n) R_m (KprimeR3 n) hw1
          (by simp [τ4s, τ3s, τ2s, τ1s]) (by simp [τ4s, τ3s, τ2s]) (by simp [τ4s, τ3s]) (by simp [τ4s])
          he.hKpr_w he.hLmKm_w he.hRm_w he.hRm_B he.hρw
      have f5 : ∀ v ∈ [hsLmP2, hsLmKmP2, hsRm, hsKpr, hsP2, hsP, hsKa, hsTRec, htTr], τ5.reg v = τ4s.reg v :=
        fun v hv => hFr5 v (hKeepPr v hv)
      have hpos4 : τ4s.pos = τ.pos := rfl
      rw [hpos4] at hPos5 hF5 hV5
      have hrun_add := runP_iidDraws_add' trP ρw j 1 σ.pos
      have hrun1 : runP (iidDraws 1 trP) ρw τ.pos = ([(runP trP ρw τ.pos).1], (runP trP ρw τ.pos).2) := by
        simp [iidDraws, runP_bind, runP_ret]
      dsimp only at hrun_add; rw [← hPosτ, hrun1] at hrun_add
      rcases hpm : runP (primeDraw (w := E.w) (LmR3 n) (kmR3 n) (KprimeR3 n)) ρw τ.pos with ⟨om, q1⟩
      rw [hpm] at hPos5 hF5 hV5
      rcases om with _ | m
      · -- `primeDraw` returned `none`
        simp only [Option.isSome_none, Bool.false_eq_true, ite_false] at hF5
        have htr_none : runP trP ρw τ.pos = (none, q1) := by simp [trP, drawBucketTrial, runP_bind, hpm, runP]
        have s6 := den_sto_eq (E := E) (σ := τ5) (a := aHsTrOk) (i := .r htTr) (v := .k 0) (by simp [sf]) (by simp [sf])
          (ev_r' (show τ5.reg htTr = j by rw [f5 htTr (by simp)]; simp [τ4s, τ3s, τ2s, τ1s, τ0]) hjw) (ev_k (by omega)) hAj
        set τ6 := τ5.setA aHsTrOk j 0
        have hite : den E (.ite (.r aqF) (.k 1) (.sto aHsTrOk (.r htTr) (.k 0)) bTrElse) τ5 =
            (.ok τ6, ecost (.r aqF) + ecost (.k 1) + 1 + (ecost (.r htTr) + ecost (.k 0) + 3)) := by
          rw [den_ite_lt (by simp [sf]) (by simp [sf]) (ev_r' hF5 (by omega)) (ev_k h1w) (by omega), s6]
        refine ⟨τ6, _, den_seq s0 (den_seq s1 (den_seq s2 (den_seq s3 (den_seq sPr hite)))),
          by dsimp only [stepCost]; simp only [ecost_r, ecost_k, cc_zero, cc_one]; omega,
          by rw [hrun_add, htr_none]; exact hPos5,
          by rw [hrun_add, htr_none]; simp [hLenτ], ?_,
          by rw [show τ6.reg hsLmP2 = τ5.reg hsLmP2 from rfl, f5 hsLmP2 (by simp)]; simp [τ4s, τ3s, τ2s, τ1s, τ0, rLmτ],
          by rw [show τ6.reg hsLmKmP2 = τ5.reg hsLmKmP2 from rfl, f5 hsLmKmP2 (by simp)]; simp [τ4s, τ3s, τ2s, τ1s, τ0, rLmKmτ],
          by rw [show τ6.reg hsRm = τ5.reg hsRm from rfl, f5 hsRm (by simp)]; simp [τ4s, τ3s, τ2s, τ1s, τ0, rRmτ],
          by rw [show τ6.reg hsKpr = τ5.reg hsKpr from rfl, f5 hsKpr (by simp)]; simp [τ4s, τ3s, τ2s, τ1s, τ0, rKprτ],
          by rw [show τ6.reg hsP2 = τ5.reg hsP2 from rfl, f5 hsP2 (by simp)]; simp [τ4s, τ3s, τ2s, τ1s, τ0, rP2τ],
          by rw [show τ6.reg hsP = τ5.reg hsP from rfl, f5 hsP (by simp)]; simp [τ4s, τ3s, τ2s, τ1s, τ0, rPτ],
          by rw [show τ6.reg hsKa = τ5.reg hsKa from rfl, f5 hsKa (by simp)]; simp [τ4s, τ3s, τ2s, τ1s, τ0, rKaτ],
          fun a h1 h2 h3 => by funext p; simp [τ6, St.setA_arr, h1, hArr5, τ4s, τ3s, τ2s, τ1s, τ0, congrFun (hArrτ a h1 h2 h3) p]⟩
        intro i hi
        rw [hrun_add, htr_none]; dsimp only
        by_cases hij : i = j
        · subst i
          have hget : ((runP (iidDraws j trP) ρw σ.pos).1 ++ [none]).getD j none = none := by
            simp [List.getD_eq_getElem?_getD, hLenτ]
          rw [hget]
          simp [τ6, St.setA_arr]
        · have hget : ((runP (iidDraws j trP) ρw σ.pos).1 ++ [none]).getD i none =
              (runP (iidDraws j trP) ρw σ.pos).1.getD i none := by
            simp [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega : i < (runP (iidDraws j trP) ρw σ.pos).1.length)]
          rw [hget]
          have hp := hPrevτ i (by omega)
          rcases hgi : (runP (iidDraws j trP) ρw σ.pos).1.getD i none with _ | ⟨m', c0'⟩
          · rw [hgi] at hp; simp [τ6, St.setA_arr, hij, hArr5, τ4s, τ3s, τ2s, τ1s, τ0, hp]
          · rw [hgi] at hp; simp [τ6, St.setA_arr, hij, hArr5, τ4s, τ3s, τ2s, τ1s, τ0, hp]
      · -- `primeDraw` returned `some m`
        simp only [Option.isSome_some, ite_true] at hF5
        have hV5m : τ5.reg aqV = m := hV5 m rfl
        have hmb := runP_primeDraw_bounds (LmR3 n) (kmR3 n) (KprimeR3 n) ρw τ.pos m q1 hpm
        have hmw : m < 2 ^ E.w := lt_of_le_of_lt hmb.2 hLmKm_w
        have s6 := den_asg_eq (E := E) (σ := τ5) (x := htM) (e := .r aqV) (by simp [sf]) (ev_r' hV5m hmw) hmw
        set τ6 := τ5.set htM m
        have s7 := den_asg_eq (E := E) (σ := τ6) (x := sP) (e := .r hsP2) (by simp [sf])
          (ev_r' (by simp [τ6, f5 hsP2 (by simp), τ4s, τ3s, τ2s, τ1s, τ0, rP2τ]) hP2w) hP2w
        set τ7 := τ6.set sP (2 ^ bitsFor P)
        have s8 := den_asg_eq (E := E) (σ := τ7) (x := sM) (e := .r hsP) (by simp [sf])
          (ev_r' (by simp [τ7, τ6, f5 hsP (by simp), τ4s, τ3s, τ2s, τ1s, τ0, rPτ]) hPw) hPw
        set τ8 := τ7.set sM P
        have s9 := den_asg_eq (E := E) (σ := τ8) (x := sK) (e := .r hsKa) (by simp [sf])
          (ev_r' (by simp [τ8, τ7, τ6, f5 hsKa (by simp), τ4s, τ3s, τ2s, τ1s, τ0, rKaτ]) he.hKa_w) he.hKa_w
        set τ9 := τ8.set sK (KaR3 n)
        obtain ⟨τ10, cU, sU, hcU, hPos10, hF10, hV10⟩ :=
          unifC_den E ρw hρ τ9 P (bitsFor P) (KaR3 n) (by simp [τ9, τ8, τ7]) he.hP2_lt
            (by simp [τ9, τ8]) hPw (by simp [τ9]) he.hKa_w he.hρw
        have hFr10 := den_frame unifC τ9 τ10 (by rw [sU])
        have hArr10 : τ10.arr = τ.arr := by
          rw [den_arr unifC τ9 τ10 (by simp [unifC, unifB, noSto]) (by rw [sU])]
          simpa [τ9, τ8, τ7, τ6, τ4s, τ3s, τ2s, τ1s, τ0] using hArr5
        have f10 : ∀ v ∈ [hsLmP2, hsLmKmP2, hsRm, hsKpr, hsP2, hsP, hsKa, hsTRec, htTr, htM], τ10.reg v = τ9.reg v :=
          fun v hv => hFr10 v (hKeepU v hv)
        have hpos9 : τ9.pos = q1 := hPos5
        rw [hpos9] at hPos10 hF10 hV10
        have rTr10 : τ10.reg htTr = j := by rw [f10 htTr (by simp)]; simp [τ9, τ8, τ7, τ6, f5 htTr (by simp), τ4s, τ3s, τ2s, τ1s, τ0]
        have rM10 : τ10.reg htM = m := by rw [f10 htM (by simp)]; simp [τ9, τ8, τ7, τ6]
        rcases hc0 : runP (unifCapped (w := E.w) P (bitsFor P) (KaR3 n)) ρw q1 with ⟨oc0, q2⟩
        rw [hc0] at hPos10 hF10 hV10
        rcases oc0 with _ | c0
        · -- `unifCapped` returned `none`
          simp only [Option.isSome_none, Bool.false_eq_true, ite_false] at hF10
          have htr_none : runP trP ρw τ.pos = (none, q2) := by simp [trP, drawBucketTrial, runP_bind, hpm, hc0, runP]
          have s11 := den_sto_eq (E := E) (σ := τ10) (a := aHsTrOk) (i := .r htTr) (v := .k 0) (by simp [sf]) (by simp [sf])
            (ev_r' rTr10 hjw) (ev_k (by omega)) hAj
          set τ11 := τ10.setA aHsTrOk j 0
          have hite2 : den E (.ite (.r sF) (.k 1) (.sto aHsTrOk (.r htTr) (.k 0))
              (.seq (.sto aHsTrOk (.r htTr) (.k 1)) (.seq (.sto aHsTrM (.r htTr) (.r htM)) (.sto aHsTrC0 (.r htTr) (.r sV))))) τ10 =
              (.ok τ11, ecost (.r sF) + ecost (.k 1) + 1 + (ecost (.r htTr) + ecost (.k 0) + 3)) := by
            rw [den_ite_lt (by simp [sf]) (by simp [sf]) (ev_r' hF10 (by omega)) (ev_k h1w) (by omega), s11]
          have hite1 : den E (.ite (.r aqF) (.k 1) (.sto aHsTrOk (.r htTr) (.k 0)) bTrElse) τ5 =
              (.ok τ11, ecost (.r aqF) + ecost (.k 1) + 2 +
                (ecost (.r aqV) + 1 + (ecost (.r hsP2) + 1 + (ecost (.r hsP) + 1 + (ecost (.r hsKa) + 1 +
                  (cU + (ecost (.r sF) + ecost (.k 1) + 1 + (ecost (.r htTr) + ecost (.k 0) + 3)))))))) := by
            rw [den_ite_ge (by simp [sf]) (by simp [sf]) (ev_r' hF5 h1w) (ev_k h1w) (by omega),
              den_seq s6 (den_seq s7 (den_seq s8 (den_seq s9 (den_seq sU hite2))))]
          refine ⟨τ11, _, den_seq s0 (den_seq s1 (den_seq s2 (den_seq s3 (den_seq sPr hite1)))),
            by dsimp only [stepCost]; simp only [ecost_r, ecost_k, cc_zero, cc_one]; omega,
            by rw [hrun_add, htr_none]; exact hPos10,
            by rw [hrun_add, htr_none]; simp [hLenτ], ?_,
            by rw [show τ11.reg hsLmP2 = τ10.reg hsLmP2 from rfl, f10 hsLmP2 (by simp)]; simp [τ9, τ8, τ7, τ6, f5 hsLmP2 (by simp), τ4s, τ3s, τ2s, τ1s, τ0, rLmτ],
            by rw [show τ11.reg hsLmKmP2 = τ10.reg hsLmKmP2 from rfl, f10 hsLmKmP2 (by simp)]; simp [τ9, τ8, τ7, τ6, f5 hsLmKmP2 (by simp), τ4s, τ3s, τ2s, τ1s, τ0, rLmKmτ],
            by rw [show τ11.reg hsRm = τ10.reg hsRm from rfl, f10 hsRm (by simp)]; simp [τ9, τ8, τ7, τ6, f5 hsRm (by simp), τ4s, τ3s, τ2s, τ1s, τ0, rRmτ],
            by rw [show τ11.reg hsKpr = τ10.reg hsKpr from rfl, f10 hsKpr (by simp)]; simp [τ9, τ8, τ7, τ6, f5 hsKpr (by simp), τ4s, τ3s, τ2s, τ1s, τ0, rKprτ],
            by rw [show τ11.reg hsP2 = τ10.reg hsP2 from rfl, f10 hsP2 (by simp)]; simp [τ9, τ8, τ7, τ6, f5 hsP2 (by simp), τ4s, τ3s, τ2s, τ1s, τ0, rP2τ],
            by rw [show τ11.reg hsP = τ10.reg hsP from rfl, f10 hsP (by simp)]; simp [τ9, τ8, τ7, τ6, f5 hsP (by simp), τ4s, τ3s, τ2s, τ1s, τ0, rPτ],
            by rw [show τ11.reg hsKa = τ10.reg hsKa from rfl, f10 hsKa (by simp)]; simp [τ9, τ8, τ7, τ6, f5 hsKa (by simp), τ4s, τ3s, τ2s, τ1s, τ0, rKaτ],
            fun a h1 h2 h3 => by funext p; simp [τ11, St.setA_arr, h1, hArr10, congrFun (hArrτ a h1 h2 h3) p]⟩
          intro i hi
          rw [hrun_add, htr_none]; dsimp only
          by_cases hij : i = j
          · subst i
            have hget : ((runP (iidDraws j trP) ρw σ.pos).1 ++ [none]).getD j none = none := by
              simp [List.getD_eq_getElem?_getD, hLenτ]
            rw [hget]
            simp [τ11, St.setA_arr]
          · have hget : ((runP (iidDraws j trP) ρw σ.pos).1 ++ [none]).getD i none =
                (runP (iidDraws j trP) ρw σ.pos).1.getD i none := by
              simp [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega : i < (runP (iidDraws j trP) ρw σ.pos).1.length)]
            rw [hget]
            have hp := hPrevτ i (by omega)
            rcases hgi : (runP (iidDraws j trP) ρw σ.pos).1.getD i none with _ | ⟨m', c0'⟩
            · rw [hgi] at hp; simp [τ11, St.setA_arr, hij, hArr10, hp]
            · rw [hgi] at hp; simp [τ11, St.setA_arr, hij, hArr10, hp]
        · -- Both succeeded: `some (m, c0)`!
          simp only [Option.isSome_some, ite_true] at hF10
          have hV10c : τ10.reg sV = c0 := hV10 c0 rfl
          have hc0_lt : c0 < P := runP_unifCapped_lt_w P (bitsFor P) ρw (KaR3 n) q1 c0 (by rw [hc0])
          have htr_some : runP trP ρw τ.pos = (some (m, c0), q2) := by
            simp [trP, drawBucketTrial, runP_bind, hpm, hc0, runP]
          have s11 := den_sto_eq (E := E) (σ := τ10) (a := aHsTrOk) (i := .r htTr) (v := .k 1) (by simp [sf]) (by simp [sf])
            (ev_r' rTr10 hjw) (ev_k h1w) hAj
          set τ11 := τ10.setA aHsTrOk j 1
          have s12 := den_sto_eq (E := E) (σ := τ11) (a := aHsTrM) (i := .r htTr) (v := .r htM) (by simp [sf]) (by simp [sf])
            (ev_r' (by simp [τ11, rTr10]) hjw) (ev_r' (by simp [τ11, rM10]) hmw) hAj
          set τ12 := τ11.setA aHsTrM j m
          have s13 := den_sto_eq (E := E) (σ := τ12) (a := aHsTrC0) (i := .r htTr) (v := .r sV) (by simp [sf]) (by simp [sf])
            (ev_r' (show τ12.reg htTr = j by simp [τ12, τ11, rTr10]) hjw) (ev_r' (show τ12.reg sV = c0 by simp [τ12, τ11, hV10c]) (by omega)) hAj
          set τ13 := τ12.setA aHsTrC0 j c0
          have hite2 : den E (.ite (.r sF) (.k 1) (.sto aHsTrOk (.r htTr) (.k 0))
              (.seq (.sto aHsTrOk (.r htTr) (.k 1)) (.seq (.sto aHsTrM (.r htTr) (.r htM)) (.sto aHsTrC0 (.r htTr) (.r sV))))) τ10 =
              (.ok τ13, ecost (.r sF) + ecost (.k 1) + 2 +
                (ecost (.r htTr) + ecost (.k 1) + 3 + (ecost (.r htTr) + ecost (.r htM) + 3 + (ecost (.r htTr) + ecost (.r sV) + 3)))) := by
            rw [den_ite_ge (by simp [sf]) (by simp [sf]) (ev_r' hF10 h1w) (ev_k h1w) (by omega), den_seq s11 (den_seq s12 s13)]
          have hite1 : den E (.ite (.r aqF) (.k 1) (.sto aHsTrOk (.r htTr) (.k 0)) bTrElse) τ5 =
              (.ok τ13, ecost (.r aqF) + ecost (.k 1) + 2 +
                (ecost (.r aqV) + 1 + (ecost (.r hsP2) + 1 + (ecost (.r hsP) + 1 + (ecost (.r hsKa) + 1 +
                  (cU + (ecost (.r sF) + ecost (.k 1) + 2 +
                    (ecost (.r htTr) + ecost (.k 1) + 3 + (ecost (.r htTr) + ecost (.r htM) + 3 + (ecost (.r htTr) + ecost (.r sV) + 3)))))))))) := by
            rw [den_ite_ge (by simp [sf]) (by simp [sf]) (ev_r' hF5 h1w) (ev_k h1w) (by omega),
              den_seq s6 (den_seq s7 (den_seq s8 (den_seq s9 (den_seq sU hite2))))]
          refine ⟨τ13, _, den_seq s0 (den_seq s1 (den_seq s2 (den_seq s3 (den_seq sPr hite1)))),
            by dsimp only [stepCost]; simp only [ecost_r, ecost_k, cc_one]; omega,
            by rw [hrun_add, htr_some]; exact hPos10,
            by rw [hrun_add, htr_some]; simp [hLenτ], ?_,
            by rw [show τ13.reg hsLmP2 = τ10.reg hsLmP2 from rfl, f10 hsLmP2 (by simp)]; simp [τ9, τ8, τ7, τ6, f5 hsLmP2 (by simp), τ4s, τ3s, τ2s, τ1s, τ0, rLmτ],
            by rw [show τ13.reg hsLmKmP2 = τ10.reg hsLmKmP2 from rfl, f10 hsLmKmP2 (by simp)]; simp [τ9, τ8, τ7, τ6, f5 hsLmKmP2 (by simp), τ4s, τ3s, τ2s, τ1s, τ0, rLmKmτ],
            by rw [show τ13.reg hsRm = τ10.reg hsRm from rfl, f10 hsRm (by simp)]; simp [τ9, τ8, τ7, τ6, f5 hsRm (by simp), τ4s, τ3s, τ2s, τ1s, τ0, rRmτ],
            by rw [show τ13.reg hsKpr = τ10.reg hsKpr from rfl, f10 hsKpr (by simp)]; simp [τ9, τ8, τ7, τ6, f5 hsKpr (by simp), τ4s, τ3s, τ2s, τ1s, τ0, rKprτ],
            by rw [show τ13.reg hsP2 = τ10.reg hsP2 from rfl, f10 hsP2 (by simp)]; simp [τ9, τ8, τ7, τ6, f5 hsP2 (by simp), τ4s, τ3s, τ2s, τ1s, τ0, rP2τ],
            by rw [show τ13.reg hsP = τ10.reg hsP from rfl, f10 hsP (by simp)]; simp [τ9, τ8, τ7, τ6, f5 hsP (by simp), τ4s, τ3s, τ2s, τ1s, τ0, rPτ],
            by rw [show τ13.reg hsKa = τ10.reg hsKa from rfl, f10 hsKa (by simp)]; simp [τ9, τ8, τ7, τ6, f5 hsKa (by simp), τ4s, τ3s, τ2s, τ1s, τ0, rKaτ],
            fun a h1 h2 h3 => by funext p; simp [τ13, τ12, τ11, St.setA_arr, h1, h2, h3, hArr10, congrFun (hArrτ a h1 h2 h3) p]⟩
          intro i hi
          rw [hrun_add, htr_some]; dsimp only
          by_cases hij : i = j
          · subst i
            have hget : ((runP (iidDraws j trP) ρw σ.pos).1 ++ [some (m, c0)]).getD j none = some (m, c0) := by
              simp [List.getD_eq_getElem?_getD, hLenτ]
            rw [hget]
            simp [τ13, τ12, τ11, St.setA_arr]
          · have hget : ((runP (iidDraws j trP) ρw σ.pos).1 ++ [some (m, c0)]).getD i none =
                (runP (iidDraws j trP) ρw σ.pos).1.getD i none := by
              simp [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega : i < (runP (iidDraws j trP) ρw σ.pos).1.length)]
            rw [hget]
            have hp := hPrevτ i (by omega)
            rcases hgi : (runP (iidDraws j trP) ρw σ.pos).1.getD i none with _ | ⟨m', c0'⟩
            · rw [hgi] at hp; simp [τ13, τ12, τ11, St.setA_arr, hij, hArr10, hp]
            · rw [hgi] at hp; simp [τ13, τ12, τ11, St.setA_arr, hij, hArr10, hp])
  rw [hr.rTRec] at d1 hc1 hI1
  set τ2 := τ1.set htTr (TRecR3 n)
  have hd : den E hsDrawTrialsC σ = (.ok τ2, c1) := d1
  have hcost : c1 ≤ hsDrawTrialsCost n R_m := by
    unfold hsDrawTrialsCost; dsimp only [stepCost] at hc1
    exact le_trans hc1 (Nat.add_le_add (Nat.mul_le_mul_left _ (by omega)) (by omega))
  refine ⟨τ2, c1, hd, hcost, hI1.1, ⟨hI1.2.1, hI1.2.2.1⟩,
    fun y hy => den_frame hsDrawTrialsC σ _ (by rw [hd]) y hy,
    fun a h1 h2 h3 => hI1.2.2.2.2.2.2.2.2.2.2 a h1 h2 h3⟩

set_option maxHeartbeats 1000000 in
/-- Theorem 2: `hsRecoverClassC` recovers the exact list of candidates matching `hsRecoverClass`,
storing it contiguously in `aHsCand[0 .. htCandN - 1]`. -/
theorem hsRecoverClassC_den (σ : St) {n P R_m t j a b : ℕ} {wt : Fin n → ℕ}
    (skAll : List (ℕ × List (ℕ × ℕ × ℕ))) (trials : List (Option (ℕ × ℕ)))
    (he : HsEnv E n P R_m) (htab : HsTabs E n P wt σ) (hr : HsRegs E n P R_m t σ)
    (haP : a < P) (hbP : b < P)
    (rA : σ.reg htA = a) (rB : σ.reg htB = b) (rKj : σ.reg htKj = KClass n P j)
    (hSkLen : skAll.length = sMaxR3 n + 1)
    (hSkArr : ∀ s (hs : s ≤ sMaxR3 n),
      (skAll.getD s (0, [])).2.length = RsNat n s ∧
      (∀ e ∈ (skAll.getD s (0, [])).2, e.1 ≤ 2 ∧ e.2.1 < P ∧ e.2.2 < Qmod n) ∧
      ∀ idx < RsNat n s,
        let off := ∑ r ∈ range s, RsNat n r
        let e := (skAll.getD s (0, [])).2.getD idx (2, 0, 0)
        σ.arr aHsSkSg (off + idx) = e.1 ∧ σ.arr aHsSkW (off + idx) = e.2.1 ∧ σ.arr aHsSkPh (off + idx) = e.2.2)
    (hTrLen : trials.length = TRecR3 n)
    (hTrArr : ∀ tr < TRecR3 n, match trials.getD tr none with
      | none => σ.arr aHsTrOk tr = 0
      | some (m, c0) =>
        2 ^ LmR3 n < m ∧ m ≤ 2 ^ (LmR3 n + kmR3 n) ∧ c0 < P ∧
        σ.arr aHsTrOk tr = 1 ∧ σ.arr aHsTrM tr = m ∧ σ.arr aHsTrC0 tr = c0) :
    ∃ τ c L, den E hsRecoverClassC σ = (.ok τ, c) ∧ c ≤ hsRecoverClassCost n P ∧
      ArrL aHsCand L τ ∧ τ.reg htCandN = L.length ∧ L.length ≤ hsCandCap n ∧
      (∀ x ∈ L, x < KClass n P j) ∧ L.toFinset = hsRecoverClass n P j a b skAll trials ∧
      τ.reg fL = F_hs n ∧
      (∀ y, y ∉ wr hsRecoverClassC → τ.reg y = σ.reg y) ∧
      (∀ ar, ar ≠ aHsTermP → ar ≠ aHsTermU → ar ≠ aHsTermRe → ar ≠ aHsTermIm →
        ar ≠ aHsFft0Re → ar ≠ aHsFft0Im → ar ≠ aHsFft1Re → ar ≠ aHsFft1Im →
        ar ≠ aHsOutRe → ar ≠ aHsOutIm → ar ≠ aHsHPow → ar ≠ aHsBktRe → ar ≠ aHsBktIm →
        ar ≠ aHsURe → ar ≠ aHsUIm → ar ≠ aHsCand → τ.arr ar = σ.arr ar) ∧
      τ.pos = σ.pos := by
  have hP : 0 < P := by have := he.hP2; omega
  have hQ : 0 < Qmod n := NeZero.pos _
  have h1w : 1 < 2 ^ E.w := Nat.one_lt_two_pow (by have := he.hw; omega)
  have h2w : 2 < 2 ^ E.w := lt_of_lt_of_le (by norm_num : 2 < 2 ^ 2) (Nat.pow_le_pow_right (by norm_num) (by have := he.hw; omega))
  have hPw : P < 2 ^ E.w := he.hPw
  have hSM1_w : sMaxR3 n + 1 < 2 ^ E.w := by
    have h1 : sMaxR3 n + 1 ≤ E.w := by unfold sMaxR3; have := he.hnw; omega
    exact lt_of_le_of_lt h1 Nat.lt_two_pow_self
  have hR1_w : RPhR3 P + 1 < 2 ^ E.w := by
    have h1 : RPhR3 P + 1 < 2 ^ (RPhR3 P + 1) := Nat.lt_two_pow_self
    have h2 : 2 ^ (RPhR3 P + 1) ≤ P * 2 ^ (RPhR3 P + 3) :=
      le_trans (Nat.pow_le_pow_right (by norm_num) (by omega)) (Nat.le_mul_of_pos_left _ hP)
    exact lt_trans h1 (lt_of_le_of_lt h2 (lt_of_le_of_lt (Nat.le_add_right _ _) he.hPR_w))
  have hKjP : KClass n P j ≤ P := min_le_left _ _
  have hKjw : KClass n P j < 2 ^ E.w := lt_of_le_of_lt hKjP hPw
  have h2κw : 2 ^ fftExpR3 n < 2 ^ E.w := by
    have h1 : 2 ^ fftExpR3 n ≤ P * 2 ^ fftExpR3 n := Nat.le_mul_of_pos_left _ hP
    have h2 : 2 ^ (E.w - 2) < 2 ^ E.w := Nat.pow_lt_pow_right (by norm_num) (by have := he.hw; omega)
    have := he.hP2κ; omega
  have hκ_w : fftExpR3 n < 2 ^ E.w := lt_trans Nat.lt_two_pow_self h2κw
  have hMT_w : tayDegR3 n < 2 ^ E.w := by
    have h1 : tayDegR3 n < (tayDegR3 n + 1) * 2 ^ F_hs n :=
      lt_of_lt_of_le (by omega) (Nat.le_mul_of_pos_right _ (by positivity))
    have h2 : 2 ^ (E.w - 2) < 2 ^ E.w := Nat.pow_lt_pow_right (by norm_num) (by have := he.hw; omega)
    have := he.hMT2; omega
  -- Exact trial-level candidate list matching `hsRecoverClass`
  let oneTrial : Option (ℕ × ℕ) → List ℕ := fun ot =>
    match ot with
    | none => []
    | some (m, c0) =>
      if hm : m ≤ 2 ^ fftExpR3 n then
        skAll.flatMap fun p =>
          let U : ℕ → Fin m → ℤ × ℤ := fun r h =>
            shiftDivF (F_hs n) (nufftBucketsF (F_hs n) (fftExpR3 n) P (Qmod n) (KClass n P j) m (tayDegR3 n) a b c0 (crPh r) hm p.2 h)
          ((List.finRange m).map fun h => phaseRecF P (RPhR3 P) (fun r => U r h)).filter (· < KClass n P j)
      else []
  let oneDeg : (m : ℕ) → (c0 : ℕ) → (hm : m ≤ 2 ^ fftExpR3 n) → (ℕ × List (ℕ × ℕ × ℕ)) → List ℕ :=
    fun m c0 hm p =>
      let U : ℕ → Fin m → ℤ × ℤ := fun r h =>
        shiftDivF (F_hs n) (nufftBucketsF (F_hs n) (fftExpR3 n) P (Qmod n) (KClass n P j) m (tayDegR3 n) a b c0 (crPh r) hm p.2 h)
      ((List.finRange m).map fun h => phaseRecF P (RPhR3 P) (fun r => U r h)).filter (· < KClass n P j)
  have hKeepNB : ∀ v ∈ hsPersRegsNoFL ++ [htTr, htS, htR, htSM1, htR1, htM, htC0, htCr, htA, htB, htKj, htCandN,
      hfOff, hfR, hfKlen, hfM, hfK, hfMTay, hfA, hfB, hfC0], v ∉ wr hsNufftBucketsC := by decide +kernel
  have hKeepPR : ∀ v ∈ hsPersRegs ++ [htTr, htS, htH, htSM1, htR1, htM, htC0, htA, htB, htKj, htCandN],
      v ∉ wr hsPhaseRecC := by decide +kernel
  -- Preamble
  have d0 := den_asg_eq (E := E) (σ := σ) (x := htCandN) (e := .k 0) (by simp [sf]) (ev_k (by omega)) (by omega)
  set σ0 := σ.set htCandN 0
  have d1 := den_asg_eq (E := E) (σ := σ0) (x := htSM1) (e := .bin .add (.r hsSMax) (.k 1)) (by simp [sf])
    (ev_add (ev_r' (by simp [σ0, hr.rSMax]) (by omega)) (ev_k h1w) hSM1_w) hSM1_w
  set σ1 := σ0.set htSM1 (sMaxR3 n + 1)
  have d2 := den_asg_eq (E := E) (σ := σ1) (x := htR1) (e := .bin .add (.r hsRPh) (.k 1)) (by simp [sf])
    (ev_add (ev_r' (by simp [σ1, σ0, hr.rRPh]) (by omega)) (ev_k h1w) hR1_w) hR1_w
  set σ2 := σ1.set htR1 (RPhR3 P + 1)
  let mmax := 2 ^ (LmR3 n + kmR3 n)
  let perDeg := (RPhR3 P + 1) * (hsNufftBktMaxCost n + 40) + mmax * (2600 * RPhR3 P + 4550) + 115
  let perTr := (sMaxR3 n + 1) * (perDeg + 3) + 50
  -- Outer loop body
  let bTrThen : Cm :=
    .seq (.asg htM (.ld aHsTrM (.r htTr)))
    (.seq (.asg htC0 (.ld aHsTrC0 (.r htTr)))
      (.ite (.r hsFftN) (.r htM)
        .skip
        (.rep htS htSM1
          (.seq (.asg hfOff (.ld aHsSkOff (.r htS)))
          (.seq (.asg hfR (.ld aHsRs (.r htS)))
          (.seq (.asg hfKlen (.r htKj))
          (.seq (.asg hfM (.r htM))
          (.seq (.asg hfK (.r hsFftK))
          (.seq (.asg hfMTay (.r hsMTay))
          (.seq (.asg hfA (.r htA))
          (.seq (.asg hfB (.r htB))
          (.seq (.asg hfC0 (.r htC0))
          (.seq (.asg htCr (.k 0))
          (.seq (.rep htR htR1
                  (.seq (.asg hfCr (.r htCr))
                  (.seq (.asg hfUBase (.bin .mul (.r htR) (.r htM)))
                  (.seq hsNufftBucketsC
                        (.ite (.r htR) (.k 1)
                          (.asg htCr (.k 1))
                          (.asg htCr (.bin .mul (.k 2) (.r htCr))))))))
                (.rep htH htM
                  (.seq (.asg hrR (.r hsRPh))
                  (.seq (.asg hrM (.r htM))
                  (.seq (.asg hrH (.r htH))
                  (.seq hsPhaseRecC
                        (.ite (.r hrOut) (.r htKj)
                          (.seq (.sto aHsCand (.r htCandN) (.r hrOut))
                                (.asg htCandN (.bin .add (.r htCandN) (.k 1))))
                          .skip))))))))))))))))))))
  let bTr : Cm :=
    .seq (.asg htOK (.ld aHsTrOk (.r htTr)))
      (.ite (.k 0) (.r htOK) bTrThen .skip)
  let arSafe (τ : St) : Prop :=
    ∀ ar, ar ≠ aHsTermP → ar ≠ aHsTermU → ar ≠ aHsTermRe → ar ≠ aHsTermIm →
      ar ≠ aHsFft0Re → ar ≠ aHsFft0Im → ar ≠ aHsFft1Re → ar ≠ aHsFft1Im →
      ar ≠ aHsOutRe → ar ≠ aHsOutIm → ar ≠ aHsHPow → ar ≠ aHsBktRe → ar ≠ aHsBktIm →
      ar ≠ aHsURe → ar ≠ aHsUIm → ar ≠ aHsCand → τ.arr ar = σ.arr ar
  let ITr : ℕ → St → Prop := fun k τ =>
    let L := (trials.take k).flatMap oneTrial
    HsRegs E n P R_m t τ ∧
    τ.reg htSM1 = sMaxR3 n + 1 ∧ τ.reg htR1 = RPhR3 P + 1 ∧
    τ.reg htA = a ∧ τ.reg htB = b ∧ τ.reg htKj = KClass n P j ∧
    ArrL aHsCand L τ ∧ τ.reg htCandN = L.length ∧
    L.length ≤ k * (sMaxR3 n + 1) * mmax ∧
    arSafe τ ∧ τ.pos = σ.pos
  have hr2 : HsRegs E n P R_m t σ2 :=
    hr.of_pers (fun v hv => by
      have h1 : v ≠ htR1 := by rcases (by simpa [hsPersRegs] using hv) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      have h2 : v ≠ htSM1 := by rcases (by simpa [hsPersRegs] using hv) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      have h3 : v ≠ htCandN := by rcases (by simpa [hsPersRegs] using hv) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      simp [σ2, σ1, σ0, h1, h2, h3])
  have hITr0 : ITr 0 σ2 := ⟨hr2, by simp [σ2, σ1], by simp [σ2],
    by simp [σ2, σ1, σ0, rA], by simp [σ2, σ1, σ0, rB], by simp [σ2, σ1, σ0, rKj],
    fun _ h => absurd h (Nat.not_lt_zero _), by simp [σ2, σ1, σ0], by simp,
    fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => rfl, rfl⟩
  have rTRec2 : σ2.reg hsTRec = TRecR3 n := hr2.rTRec
  obtain ⟨τ3, c3, d3, hc3, hITr3⟩ := rep_inv (E := E) (s := bTr) (c := htTr) (n := hsTRec) (σ := σ2)
    (by rw [rTRec2]; have := he.hTRec_w; omega) perTr ITr hITr0 (by
      intro tr htr τ ⟨hrτ, rSM1τ, rR1τ, rAτ, rBτ, rKjτ, hArrLτ, rCNτ, hLenτ, hArτ, hPosτ⟩
      rw [rTRec2] at htr
      set τ0 := τ.set htTr tr
      have htr_lt_len : tr < trials.length := by omega
      have htake_tr : trials.take (tr + 1) = trials.take tr ++ [trials[tr]] := by
        rw [List.take_succ, List.getElem?_eq_getElem htr_lt_len, Option.toList_some]
      have hget_tr : trials.getD tr none = trials[tr] := by
        simp [List.getD_eq_getElem?_getD, htr_lt_len]
      have hAtr : E.A * (tr + 1) ≤ 2 ^ (E.w - 1) := le_trans (Nat.mul_le_mul_left _ (by omega)) he.hATr
      have htrw : tr < 2 ^ E.w := by have := he.hTRec_w; omega
      have eTr0 : ev E τ0 (.r htTr) = tr := ev_r' (by simp [τ0]) htrw
      have htr_spec := hTrArr tr htr
      rw [hget_tr] at htr_spec
      set Lprev := (trials.take tr).flatMap oneTrial
      rcases hot : trials[tr] with _ | ⟨m, c0⟩
      · -- `trials[tr] = none`: `aHsTrOk[tr] = 0`, skip!
        rw [hot] at htr_spec
        have hOk0 : τ0.arr aHsTrOk tr = 0 := by
          rw [show τ0.arr aHsTrOk tr = σ.arr aHsTrOk tr from congrFun (hArτ aHsTrOk (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) tr]
          exact htr_spec
        have p0 := den_asg_eq (E := E) (σ := τ0) (x := htOK) (e := .ld aHsTrOk (.r htTr))
          (by simp [sf, eTr0, hAtr]) (by rw [ev_ld eTr0, hOk0]) (by omega)
        set τ1 := τ0.set htOK 0
        have hite : den E (.ite (.k 0) (.r htOK) bTrThen .skip) τ1 = (.ok τ1, ecost (.k 0) + ecost (.r htOK) + 2 + 0) := by
          rw [den_ite_ge (by simp [sf]) (by simp [sf]) (ev_k (by omega)) (ev_r' (show τ1.reg htOK = 0 by simp [τ1]) (by omega)) (by omega)]; simp [den]
        have hL_eq : (trials.take (tr + 1)).flatMap oneTrial = Lprev := by
          rw [htake_tr, List.flatMap_append]; simp [hot, oneTrial, Lprev]
        refine ⟨τ1, _, den_seq p0 hite, by dsimp only [perTr]; simp only [ecost_ld, ecost_r, ecost_k, cc_zero]; omega,
          hrτ.of_pers (fun v hv => by
            have h1 : v ≠ htOK := by rcases (by simpa [hsPersRegs] using hv) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
            have h2 : v ≠ htTr := by rcases (by simpa [hsPersRegs] using hv) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
            simp [τ1, τ0, h1, h2]),
          by simp [τ1, τ0, rSM1τ], by simp [τ1, τ0, rR1τ], by simp [τ1, τ0, rAτ], by simp [τ1, τ0, rBτ],
          by simp [τ1, τ0, rKjτ],
          by rw [hL_eq]; exact hArrLτ, by rw [hL_eq]; simp [τ1, τ0, rCNτ],
          by rw [hL_eq]; calc Lprev.length ≤ tr * (sMaxR3 n + 1) * mmax := hLenτ
              _ ≤ (tr + 1) * (sMaxR3 n + 1) * mmax := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega)),
          hArτ, hPosτ⟩
      · -- `trials[tr] = some (m, c0)`: `aHsTrOk[tr] = 1`, `4 * m ≤ 2^κ`, run degree loop!
        rw [hot] at htr_spec
        obtain ⟨hm_lo, hm_hi, hc0P, hOk1_s, hM_s, hC0_s⟩ := htr_spec
        have hm_pos : 0 < m := lt_trans (by positivity) hm_lo
        have hm4 : 4 * m ≤ 2 ^ fftExpR3 n := by
          unfold fftExpR3; rw [pow_add, show 2 ^ 2 = 4 by norm_num]; omega
        have hm_le : m ≤ 2 ^ fftExpR3 n := by omega
        have hmw : m < 2 ^ E.w := lt_of_le_of_lt hm_hi (by have := he.hLmKm_w; omega)
        have hOk1 : τ0.arr aHsTrOk tr = 1 := by
          rw [show τ0.arr aHsTrOk tr = σ.arr aHsTrOk tr from congrFun (hArτ aHsTrOk (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) tr]
          exact hOk1_s
        have hMArr : τ0.arr aHsTrM tr = m := by
          rw [show τ0.arr aHsTrM tr = σ.arr aHsTrM tr from congrFun (hArτ aHsTrM (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) tr]
          exact hM_s
        have hC0Arr : τ0.arr aHsTrC0 tr = c0 := by
          rw [show τ0.arr aHsTrC0 tr = σ.arr aHsTrC0 tr from congrFun (hArτ aHsTrC0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) tr]
          exact hC0_s
        have p0 := den_asg_eq (E := E) (σ := τ0) (x := htOK) (e := .ld aHsTrOk (.r htTr))
          (by simp [sf, eTr0, hAtr]) (by rw [ev_ld eTr0, hOk1]) h1w
        set τ1 := τ0.set htOK 1
        have eTr1 : ev E τ1 (.r htTr) = tr := ev_r' (by simp [τ1, τ0]) htrw
        have p1 := den_asg_eq (E := E) (σ := τ1) (x := htM) (e := .ld aHsTrM (.r htTr))
          (by simp [sf, eTr1, hAtr]) (by rw [ev_ld eTr1, show τ1.arr = τ0.arr from rfl, hMArr]) hmw
        set τ2 := τ1.set htM m
        have eTr2 : ev E τ2 (.r htTr) = tr := ev_r' (by simp [τ2, τ1, τ0]) htrw
        have p2 := den_asg_eq (E := E) (σ := τ2) (x := htC0) (e := .ld aHsTrC0 (.r htTr))
          (by simp [sf, eTr2, hAtr]) (by rw [ev_ld eTr2, show τ2.arr = τ0.arr from rfl, hC0Arr]) (by omega)
        set τ3s := τ2.set htC0 c0
        -- Degree loop `s = 0 .. sMaxR3 n`
        let bS : Cm :=
          .seq (.asg hfOff (.ld aHsSkOff (.r htS)))
          (.seq (.asg hfR (.ld aHsRs (.r htS)))
          (.seq (.asg hfKlen (.r htKj))
          (.seq (.asg hfM (.r htM))
          (.seq (.asg hfK (.r hsFftK))
          (.seq (.asg hfMTay (.r hsMTay))
          (.seq (.asg hfA (.r htA))
          (.seq (.asg hfB (.r htB))
          (.seq (.asg hfC0 (.r htC0))
          (.seq (.asg htCr (.k 0))
          (.seq (.rep htR htR1
                  (.seq (.asg hfCr (.r htCr))
                  (.seq (.asg hfUBase (.bin .mul (.r htR) (.r htM)))
                  (.seq hsNufftBucketsC
                        (.ite (.r htR) (.k 1)
                          (.asg htCr (.k 1))
                          (.asg htCr (.bin .mul (.k 2) (.r htCr))))))))
                (.rep htH htM
                  (.seq (.asg hrR (.r hsRPh))
                  (.seq (.asg hrM (.r htM))
                  (.seq (.asg hrH (.r htH))
                  (.seq hsPhaseRecC
                        (.ite (.r hrOut) (.r htKj)
                          (.seq (.sto aHsCand (.r htCandN) (.r hrOut))
                                (.asg htCandN (.bin .add (.r htCandN) (.k 1))))
                          .skip))))))))))))))))
        let IS : ℕ → St → Prop := fun s υ =>
          let Ls := Lprev ++ (skAll.take s).flatMap (oneDeg m c0 hm_le)
          HsRegs E n P R_m t υ ∧
          υ.reg htSM1 = sMaxR3 n + 1 ∧ υ.reg htR1 = RPhR3 P + 1 ∧
          υ.reg htA = a ∧ υ.reg htB = b ∧ υ.reg htKj = KClass n P j ∧
          υ.reg htM = m ∧ υ.reg htC0 = c0 ∧
          ArrL aHsCand Ls υ ∧ υ.reg htCandN = Ls.length ∧
          Ls.length ≤ (tr * (sMaxR3 n + 1) + s) * mmax ∧
          arSafe υ ∧ υ.pos = σ.pos
        have hr3s : HsRegs E n P R_m t τ3s :=
          hrτ.of_pers (fun v hv => by
            have h1 : v ≠ htC0 := by rcases (by simpa [hsPersRegs] using hv) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
            have h2 : v ≠ htM := by rcases (by simpa [hsPersRegs] using hv) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
            have h3 : v ≠ htOK := by rcases (by simpa [hsPersRegs] using hv) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
            have h4 : v ≠ htTr := by rcases (by simpa [hsPersRegs] using hv) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
            simp [τ3s, τ2, τ1, τ0, h1, h2, h3, h4])
        have rSM1_3 : τ3s.reg htSM1 = sMaxR3 n + 1 := by simp [τ3s, τ2, τ1, τ0, rSM1τ]
        have hIS0 : IS 0 τ3s := ⟨hr3s, rSM1_3, by simp [τ3s, τ2, τ1, τ0, rR1τ],
          by simp [τ3s, τ2, τ1, τ0, rAτ], by simp [τ3s, τ2, τ1, τ0, rBτ], by simp [τ3s, τ2, τ1, τ0, rKjτ],
          by simp [τ3s, τ2], by simp [τ3s],
          by simpa only [List.take_zero, List.flatMap_nil, List.append_nil] using (ArrL.set (ArrL.set (ArrL.set (ArrL.set hArrLτ _ _) _ _) _ _) _ _),
          by simp [τ3s, τ2, τ1, τ0, rCNτ], by simpa using hLenτ, hArτ, hPosτ⟩
        obtain ⟨τ4s, cS, hDenS, hcS, hIS4⟩ := rep_inv (E := E) (s := bS) (c := htS) (n := htSM1) (σ := τ3s)
          (by rw [rSM1_3]; exact hSM1_w) perDeg IS hIS0 (by
            intro s hs υ ⟨hrυ, rSM1υ, rR1υ, rAυ, rBυ, rKjυ, rMυ, rC0υ, hArrLυ, rCNυ, hLenυ, hArυ, hPosυ⟩
            rw [rSM1_3] at hs
            have hs_le : s ≤ sMaxR3 n := by omega
            have hs_lt_len : s < skAll.length := by omega
            have htake_s : skAll.take (s + 1) = skAll.take s ++ [skAll[s]] := by
              rw [List.take_succ, List.getElem?_eq_getElem hs_lt_len, Option.toList_some]
            have hget_s : skAll.getD s (0, []) = skAll[s] := by
              simp [List.getD_eq_getElem?_getD, hs_lt_len]
            set sk := (skAll[s]).2
            obtain ⟨hsk_len, hsk_bd, hsk_arr⟩ := hSkArr s hs_le
            rw [hget_s] at hsk_len hsk_bd hsk_arr
            set off := ∑ r ∈ range s, RsNat n r
            have hoff_sum : off + sk.length ≤ hsSkTotVal n := by
              rw [hsk_len]; unfold hsSkTotVal
              have h1 : off + RsNat n s = ∑ r ∈ range (s + 1), RsNat n r := (sum_range_succ _ s).symm
              rw [h1]; exact sum_le_sum_of_subset (range_mono (by omega))
            have hSkLen_le : sk.length ≤ hsSkTotVal n := by omega
            have hAs : E.A * (s + 1) ≤ 2 ^ (E.w - 1) := le_trans (Nat.mul_le_mul_left _ (by
              have : sMaxR3 n ≤ n := by unfold sMaxR3; omega
              omega)) he.hAn
            set υ0 := υ.set htS s
            have eS0 : ev E υ0 (.r htS) = s := ev_r' (by simp [υ0]) (by omega)
            have hOffArr : υ0.arr aHsSkOff s = off := by
              rw [show υ0.arr aHsSkOff s = σ.arr aHsSkOff s from congrFun (hArυ aHsSkOff (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) s]
              exact (htab.hRs s hs_le).2
            have hRsArr : υ0.arr aHsRs s = sk.length := by
              rw [show υ0.arr aHsRs s = σ.arr aHsRs s from congrFun (hArυ aHsRs (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) s,
                  (htab.hRs s hs_le).1, hsk_len]
            have q0 := den_asg_eq (E := E) (σ := υ0) (x := hfOff) (e := .ld aHsSkOff (.r htS))
              (by simp [sf, eS0, hAs]) (by rw [ev_ld eS0, hOffArr]) (by have := he.hSkTot_w; omega)
            set υ1 := υ0.set hfOff off
            have eS1 : ev E υ1 (.r htS) = s := ev_r' (by simp [υ1, υ0]) (by omega)
            have q1 := den_asg_eq (E := E) (σ := υ1) (x := hfR) (e := .ld aHsRs (.r htS))
              (by simp [sf, eS1, hAs]) (by rw [ev_ld eS1, show υ1.arr = υ0.arr from rfl, hRsArr]) (by have := he.hSkTot_w; omega)
            set υ2 := υ1.set hfR sk.length
            have q2 := den_asg_eq (E := E) (σ := υ2) (x := hfKlen) (e := .r htKj) (by simp [sf]) (ev_r' (by simp [υ2, υ1, υ0, rKjυ]) hKjw) hKjw
            set υ3 := υ2.set hfKlen (KClass n P j)
            have q3 := den_asg_eq (E := E) (σ := υ3) (x := hfM) (e := .r htM) (by simp [sf]) (ev_r' (by simp [υ3, υ2, υ1, υ0, rMυ]) hmw) hmw
            set υ4 := υ3.set hfM m
            have q4 := den_asg_eq (E := E) (σ := υ4) (x := hfK) (e := .r hsFftK) (by simp [sf]) (ev_r' (by simp [υ4, υ3, υ2, υ1, υ0, hrυ.rFftK]) hκ_w) hκ_w
            set υ5 := υ4.set hfK (fftExpR3 n)
            have q5 := den_asg_eq (E := E) (σ := υ5) (x := hfMTay) (e := .r hsMTay) (by simp [sf]) (ev_r' (by simp [υ5, υ4, υ3, υ2, υ1, υ0, hrυ.rMTay]) hMT_w) hMT_w
            set υ6 := υ5.set hfMTay (tayDegR3 n)
            have q6 := den_asg_eq (E := E) (σ := υ6) (x := hfA) (e := .r htA) (by simp [sf]) (ev_r' (show υ6.reg htA = a by simp [υ6, υ5, υ4, υ3, υ2, υ1, υ0, rAυ]) (by omega)) (by omega)
            set υ7 := υ6.set hfA a
            have q7 := den_asg_eq (E := E) (σ := υ7) (x := hfB) (e := .r htB) (by simp [sf]) (ev_r' (show υ7.reg htB = b by simp [υ7, υ6, υ5, υ4, υ3, υ2, υ1, υ0, rBυ]) (by omega)) (by omega)
            set υ8 := υ7.set hfB b
            have q8 := den_asg_eq (E := E) (σ := υ8) (x := hfC0) (e := .r htC0) (by simp [sf]) (ev_r' (show υ8.reg htC0 = c0 by simp [υ8, υ7, υ6, υ5, υ4, υ3, υ2, υ1, υ0, rC0υ]) (by omega)) (by omega)
            set υ9 := υ8.set hfC0 c0
            have q9 := den_asg_eq (E := E) (σ := υ9) (x := htCr) (e := .k 0) (by simp [sf]) (ev_k (by omega)) (by omega)
            set υ10 := υ9.set htCr 0
            -- Inner loop 1: `r = 0 .. RPhR3 P`, running `hsNufftBucketsC` into `aHsURe/Im[r * m + h]`
            let Ufn : ℕ → Fin m → ℤ × ℤ := fun r h =>
              shiftDivF (F_hs n) (nufftBucketsF (F_hs n) (fftExpR3 n) P (Qmod n) (KClass n P j) m (tayDegR3 n) a b c0 (crPh r) hm_le sk h)
            let bR : Cm :=
              .seq (.asg hfCr (.r htCr))
              (.seq (.asg hfUBase (.bin .mul (.r htR) (.r htM)))
              (.seq hsNufftBucketsC
                    (.ite (.r htR) (.k 1) (.asg htCr (.k 1)) (.asg htCr (.bin .mul (.k 2) (.r htCr))))))
            let IR : ℕ → St → Prop := fun r ω =>
              HsRegs E n P R_m t ω ∧
              ω.reg htSM1 = sMaxR3 n + 1 ∧ ω.reg htR1 = RPhR3 P + 1 ∧
              ω.reg htA = a ∧ ω.reg htB = b ∧ ω.reg htKj = KClass n P j ∧
              ω.reg htM = m ∧ ω.reg htC0 = c0 ∧ ω.reg htCr = crPh r ∧
              ω.reg hfOff = off ∧ ω.reg hfR = sk.length ∧ ω.reg hfKlen = KClass n P j ∧
              ω.reg hfM = m ∧ ω.reg hfK = fftExpR3 n ∧ ω.reg hfMTay = tayDegR3 n ∧
              ω.reg hfA = a ∧ ω.reg hfB = b ∧ ω.reg hfC0 = c0 ∧
              ω.reg htCandN = υ.reg htCandN ∧
              (∀ r' < r, ∀ h : Fin m,
                ω.arr aHsURe (r' * m + h.val) = zenc E.w (Ufn r' h).1 ∧
                ω.arr aHsUIm (r' * m + h.val) = zenc E.w (Ufn r' h).2) ∧
              ω.arr aHsCand = υ.arr aHsCand ∧ arSafe ω ∧ ω.pos = σ.pos
            have hr10 : HsRegs E n P R_m t υ10 :=
              hrυ.of_pers (fun v hv => by
                have hne : ∀ x ∈ [htCr, hfC0, hfB, hfA, hfMTay, hfK, hfM, hfKlen, hfR, hfOff, htS], v ≠ x := by
                  rcases (by simpa [hsPersRegs] using hv) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
                simp [υ10, υ9, υ8, υ7, υ6, υ5, υ4, υ3, υ2, υ1, υ0,
                  hne htCr (by simp), hne hfC0 (by simp), hne hfB (by simp), hne hfA (by simp),
                  hne hfMTay (by simp), hne hfK (by simp), hne hfM (by simp), hne hfKlen (by simp),
                  hne hfR (by simp), hne hfOff (by simp), hne htS (by simp)])
            have rR1_10 : υ10.reg htR1 = RPhR3 P + 1 := by simp [υ10, υ9, υ8, υ7, υ6, υ5, υ4, υ3, υ2, υ1, υ0, rR1υ]
            have hIR0 : IR 0 υ10 := ⟨hr10, by simp [υ10, υ9, υ8, υ7, υ6, υ5, υ4, υ3, υ2, υ1, υ0, rSM1υ], rR1_10,
              by simp [υ10, υ9, υ8, υ7, υ6, υ5, υ4, υ3, υ2, υ1, υ0, rAυ],
              by simp [υ10, υ9, υ8, υ7, υ6, υ5, υ4, υ3, υ2, υ1, υ0, rBυ],
              by simp [υ10, υ9, υ8, υ7, υ6, υ5, υ4, υ3, υ2, υ1, υ0, rKjυ],
              by simp [υ10, υ9, υ8, υ7, υ6, υ5, υ4, υ3, υ2, υ1, υ0, rMυ],
              by simp [υ10, υ9, υ8, υ7, υ6, υ5, υ4, υ3, υ2, υ1, υ0, rC0υ],
              by simp [υ10, crPh],
              by simp [υ10, υ9, υ8, υ7, υ6, υ5, υ4, υ3, υ2, υ1],
              by simp [υ10, υ9, υ8, υ7, υ6, υ5, υ4, υ3, υ2],
              by simp [υ10, υ9, υ8, υ7, υ6, υ5, υ4, υ3],
              by simp [υ10, υ9, υ8, υ7, υ6, υ5, υ4],
              by simp [υ10, υ9, υ8, υ7, υ6, υ5],
              by simp [υ10, υ9, υ8, υ7, υ6],
              by simp [υ10, υ9, υ8, υ7],
              by simp [υ10, υ9, υ8],
              by simp [υ10, υ9],
              by simp [υ10, υ9, υ8, υ7, υ6, υ5, υ4, υ3, υ2, υ1, υ0],
              fun _ h => absurd h (Nat.not_lt_zero _), rfl, hArυ, hPosυ⟩
            obtain ⟨υ11, cR, hDenR, hcR, hIR11⟩ := rep_inv (E := E) (s := bR) (c := htR) (n := htR1) (σ := υ10)
              (by rw [rR1_10]; exact hR1_w) (hsNufftBktMaxCost n + 35) IR hIR0 (by
                intro r hr_lt ω ⟨hrω, rSM1ω, rR1ω, rAω, rBω, rKjω, rMω, rC0ω, rCrω,
                  rfOff, rfR, rfKl, rfM, rfK, rfMT, rfA, rfB, rfC0, rCNω, hUω, hCandω, hArω, hPosω⟩
                rw [rR1_10] at hr_lt
                set ω0 := ω.set htR r
                have hcr_le : crPh r ≤ 2 ^ RPhR3 P := by
                  unfold crPh; split_ifs
                  · exact Nat.zero_le _
                  · exact Nat.pow_le_pow_right (by norm_num) (by omega)
                have hcr_w : crPh r < 2 ^ E.w := lt_of_le_of_lt hcr_le he.h2RPh_w
                have hrm_lt : r * m + m < 2 ^ E.w := by
                  have h1 : (r + 1) * m ≤ (RPhR3 P + 2) * mmax := Nat.mul_le_mul (by omega) hm_hi
                  dsimp only [mmax] at h1; rw [add_mul, one_mul] at h1; have := he.hRM_w; omega
                have hAUr : E.A * (r * m + m + 1) ≤ 2 ^ (E.w - 1) := by
                  have h1 : (r + 1) * m ≤ (RPhR3 P + 2) * mmax := Nat.mul_le_mul (by omega) hm_hi
                  dsimp only [mmax] at h1; rw [add_mul, one_mul] at h1
                  exact le_trans (Nat.mul_le_mul_left _ (by omega)) he.hAU
                have s0 := den_asg_eq (E := E) (σ := ω0) (x := hfCr) (e := .r htCr) (by simp [sf]) (ev_r' (show ω0.reg htCr = crPh r by simp [ω0, rCrω]) hcr_w) hcr_w
                set ω1 := ω0.set hfCr (crPh r)
                have s1 := den_asg_eq (E := E) (σ := ω1) (x := hfUBase) (e := .bin .mul (.r htR) (.r htM)) (by simp [sf])
                  (ev_mul (ev_r' (show ω1.reg htR = r by simp [ω1, ω0]) (by omega)) (ev_r' (show ω1.reg htM = m by simp [ω1, ω0, rMω]) hmw) (by omega)) (by omega)
                set ω2 := ω1.set hfUBase (r * m)
                have hq0_le : KClass n P j / m ≤ P / 2 ^ LmR3 n :=
                  le_trans (Nat.div_le_div_right hKjP) (Nat.div_le_div_left hm_lo.le (by positivity))
                have hq0_le_P : KClass n P j / m ≤ P := le_trans (Nat.div_le_self _ _) hKjP
                have hQ0P : (KClass n P j / m) * P < 2 ^ E.w :=
                  lt_of_le_of_lt (Nat.mul_le_mul_right P hq0_le_P) he.hPPw
                have hQ0F : (KClass n P j / m) * 2 ^ F_hs n < 2 ^ E.w :=
                  lt_of_le_of_lt (Nat.mul_le_mul_right _ hq0_le_P) (lt_of_le_of_lt (Nat.mul_le_mul_right _ (by omega : P ≤ 2 * P)) he.h2PF)
                have hUProd' : 8 * (2 : ℤ) ^ F_hs n * (m : ℤ) * (P : ℤ) < 2 ^ (E.w - 2) := by
                  have hmZ : (m : ℤ) ≤ (mmax : ℤ) := by exact_mod_cast hm_hi
                  have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmZ (by positivity : (0 : ℤ) ≤ 8 * 2 ^ F_hs n)) (Int.natCast_nonneg P)
                  exact lt_of_le_of_lt h1 he.hUProd
                have hqZ : ((KClass n P j / m : ℕ) : ℤ) ≤ ((P / 2 ^ LmR3 n : ℕ) : ℤ) := by exact_mod_cast hq0_le
                have hCmul' : 2 * (2 ^ (F_hs n + 1) * ((2 * ((KClass n P j / m : ℕ) : ℤ) + 3) * 2 ^ F_hs n)) < 2 ^ (E.w - 2) := by
                  have h1 : (2 * ((KClass n P j / m : ℕ) : ℤ) + 3) * 2 ^ F_hs n ≤ (2 * ((P / 2 ^ LmR3 n : ℕ) : ℤ) + 3) * 2 ^ F_hs n :=
                    mul_le_mul_of_nonneg_right (by linarith) (by positivity)
                  have h2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℤ) ≤ 2 ^ (F_hs n + 1))) (by norm_num : (0 : ℤ) ≤ 2)
                  exact lt_of_le_of_lt h2 he.hCmulBd
                have hStep' : (2 * (8 * (((KClass n P j / m : ℕ) : ℤ) + 1) * (2 : ℤ) ^ F_hs n) + (tayDegR3 n : ℤ)) * (2 * (2 : ℤ) ^ F_hs n) < 2 ^ (E.w - 2) := by
                  have h1 : 8 * (((KClass n P j / m : ℕ) : ℤ) + 1) * (2 : ℤ) ^ F_hs n ≤ 8 * (((P / 2 ^ LmR3 n : ℕ) : ℤ) + 1) * (2 : ℤ) ^ F_hs n :=
                    mul_le_mul_of_nonneg_right (by linarith) (by positivity)
                  have h2 := mul_le_mul_of_nonneg_right (by linarith : 2 * (8 * (((KClass n P j / m : ℕ) : ℤ) + 1) * (2 : ℤ) ^ F_hs n) + (tayDegR3 n : ℤ) ≤
                    2 * (8 * (((P / 2 ^ LmR3 n : ℕ) : ℤ) + 1) * (2 : ℤ) ^ F_hs n) + (tayDegR3 n : ℤ)) (by positivity : (0 : ℤ) ≤ 2 * (2 : ℤ) ^ F_hs n)
                  exact lt_of_le_of_lt h2 he.hStepBd
                have hBM' : 2 * ((2 * ((sk.length : ℤ) * (2 * (2 * (8 * (((KClass n P j / m : ℕ) : ℤ) + 1) * (2 : ℤ) ^ F_hs n) + (tayDegR3 n : ℤ)))) + 4 * (2 : ℤ) ^ fftExpR3 n) * 2 ^ (F_hs n + 1)) < 2 ^ (E.w - 2) := by
                  have h1 : 8 * (((KClass n P j / m : ℕ) : ℤ) + 1) * (2 : ℤ) ^ F_hs n ≤ 8 * (((P / 2 ^ LmR3 n : ℕ) : ℤ) + 1) * (2 : ℤ) ^ F_hs n :=
                    mul_le_mul_of_nonneg_right (by linarith) (by positivity)
                  have hlenZ : (sk.length : ℤ) ≤ (hsSkTotVal n : ℤ) := by exact_mod_cast hSkLen_le
                  have h2 : (sk.length : ℤ) * (2 * (2 * (8 * (((KClass n P j / m : ℕ) : ℤ) + 1) * (2 : ℤ) ^ F_hs n) + (tayDegR3 n : ℤ))) ≤
                      (hsSkTotVal n : ℤ) * (2 * (2 * (8 * (((P / 2 ^ LmR3 n : ℕ) : ℤ) + 1) * (2 : ℤ) ^ F_hs n) + (tayDegR3 n : ℤ))) :=
                    mul_le_mul hlenZ (by linarith) (by positivity) (Int.natCast_nonneg _)
                  have h3 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by linarith :
                    2 * ((sk.length : ℤ) * (2 * (2 * (8 * (((KClass n P j / m : ℕ) : ℤ) + 1) * (2 : ℤ) ^ F_hs n) + (tayDegR3 n : ℤ)))) + 4 * (2 : ℤ) ^ fftExpR3 n ≤
                    2 * ((hsSkTotVal n : ℤ) * (2 * (2 * (8 * (((P / 2 ^ LmR3 n : ℕ) : ℤ) + 1) * (2 : ℤ) ^ F_hs n) + (tayDegR3 n : ℤ)))) + 4 * (2 : ℤ) ^ fftExpR3 n) (by positivity : (0 : ℤ) ≤ 2 ^ (F_hs n + 1))) (by norm_num : (0 : ℤ) ≤ 2)
                  exact lt_of_le_of_lt h3 he.hBM
                have hHPow' : (2 : ℤ) ^ F_hs n * (m : ℤ) < 2 ^ (E.w - 2) :=
                  lt_of_le_of_lt (mul_le_mul_of_nonneg_left (by exact_mod_cast hm_hi) (by positivity)) he.hHPowBd
                have hT2 : TabP E 9 10 (F_hs n) (F_hs n) ω2 := fun k' hk' => by
                  rw [show ω2.arr 9 = σ.arr 9 from hArω 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
                      show ω2.arr 10 = σ.arr 10 from hArω 10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
                  exact htab.hT k' hk'
                obtain ⟨ω3, cNB, sNB, hcNB, hU3, hU3_out, hx3, hFrNB, hArrNB, hPosNB⟩ :=
                  hsNufftBucketsC_den E ω2 (F_hs n) (fftExpR3 n) P (Qmod n) (KClass n P j) m (tayDegR3 n) a b c0 (crPh r) off (r * m) sk
                    hm_pos hm4 hm_le (hrω.hx.of (by simp [ω2, ω1, ω0]) (by simp [ω2, ω1, ω0]) (by simp [ω2, ω1, ω0]) (by simp [ω2, ω1, ω0])) hT2
                    he.hF16 he.hκF he.h60κ hP hQ he.hQdiv hKjP he.hEps_err he.hAF he.hAκ
                    (le_trans (Nat.mul_le_mul_left _ (by omega)) he.hASk)
                    (le_trans (Nat.mul_le_mul_left _ (by omega)) he.hASk) hAUr
                    (lt_of_le_of_lt (by omega : 2 * (P * P) + P + crPh r ≤ 2 * (P * P) + P + 2 ^ RPhR3 P) he.hPP)
                    he.hP2κ he.h2PF hQ0P hQ0F he.hQ2
                    (lt_of_le_of_lt (Nat.pow_le_pow_right (by norm_num) (by omega)) he.hF2)
                    he.hMT2 he.hLPW hUProd' hCmul' hBM' hStep' hHPow'
                    (fun h => let hb := (nufftBucketsF_abs_le he hKjP hm_lo hm_hi sk hSkLen_le h).1
                      ⟨lt_of_le_of_lt hb.1 he.hBktBd, lt_of_le_of_lt hb.2 he.hBktBd⟩)
                    (by have := he.hSkTot_w; omega) hrm_lt hcr_w haP hbP hc0P
                    (fun e he_mem => let hb := hsk_bd e he_mem; ⟨lt_of_le_of_lt hb.1 h2w, hb.2.1, hb.2.2⟩)
                    (by simp [ω2, ω1, ω0, hrω.rP]) (by simp [ω2, ω1, ω0, hrω.rQmod]) (by simp [ω2, ω1, ω0, hrω.rQSh])
                    (by simp [ω2, ω1, ω0, hrω.rTwopi])
                    (by simp [ω2, ω1, ω0, rfOff]) (by simp [ω2, ω1, ω0, rfR]) (by simp [ω2, ω1, ω0, rfKl])
                    (by simp [ω2, ω1, ω0, rfM]) (by simp [ω2, ω1, ω0, rfK]) (by simp [ω2, ω1, ω0, rfMT])
                    (by simp [ω2, ω1, ω0, rfA]) (by simp [ω2, ω1, ω0, rfB]) (by simp [ω2, ω1, ω0, rfC0])
                    (by simp [ω2, ω1]) (by simp [ω2])
                    (fun idx hidx => by
                      have hget_i : sk.getD idx (2, 0, 0) = sk[idx] := by simp [List.getD_eq_getElem?_getD, hidx]
                      have hsk_i := hsk_arr idx (hsk_len ▸ hidx)
                      rw [hget_i] at hsk_i
                      rw [show ω2.arr aHsSkSg (off + idx) = σ.arr aHsSkSg (off + idx) from congrFun (hArω aHsSkSg (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) _,
                          show ω2.arr aHsSkW (off + idx) = σ.arr aHsSkW (off + idx) from congrFun (hArω aHsSkW (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) _,
                          show ω2.arr aHsSkPh (off + idx) = σ.arr aHsSkPh (off + idx) from congrFun (hArω aHsSkPh (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) _]
                      exact hsk_i)
                have fNB : ∀ v ∈ hsPersRegsNoFL ++ [htTr, htS, htR, htSM1, htR1, htM, htC0, htCr, htA, htB, htKj, htCandN,
                    hfOff, hfR, hfKlen, hfM, hfK, hfMTay, hfA, hfB, hfC0], ω3.reg v = ω2.reg v :=
                  fun v hv => hFrNB v (hKeepNB v hv)
                -- Advance `htCr` to `crPh (r + 1)`
                have hRegR3 : ω3.reg htR = r := by rw [fNB htR (by decide)]; simp [ω2, ω1, ω0]
                have rCr3 : ω3.reg htCr = crPh r := by rw [fNB htCr (by decide)]; simp [ω2, ω1, ω0, rCrω]
                have hcr1_lt : crPh (r + 1) < 2 ^ E.w := by
                  unfold crPh; simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
                  have h1 : 2 ^ r ≤ 2 ^ RPhR3 P := Nat.pow_le_pow_right (by norm_num) (by omega)
                  exact lt_of_le_of_lt h1 he.h2RPh_w
                have sCr_ex : ∃ cCr, den E (.ite (.r htR) (.k 1) (.asg htCr (.k 1)) (.asg htCr (.bin .mul (.k 2) (.r htCr)))) ω3 =
                    (.ok (ω3.set htCr (crPh (r + 1))), cCr) ∧ cCr ≤ 15 := by
                  by_cases hr0 : r = 0
                  · have hRegR0 : ω3.reg htR = 0 := hRegR3.trans hr0
                    have hcr1 : crPh (r + 1) = 1 := by rw [hr0]; rfl
                    have hsub := den_asg_eq (E := E) (σ := ω3) (x := htCr) (e := .k 1) (by simp [sf]) (ev_k h1w) h1w
                    have hite : den E (.ite (.r htR) (.k 1) (.asg htCr (.k 1)) (.asg htCr (.bin .mul (.k 2) (.r htCr)))) ω3 =
                        (.ok (ω3.set htCr (crPh (r + 1))), ecost (.r htR) + ecost (.k 1) + 1 + (ecost (.k 1) + 1)) := by
                      rw [den_ite_lt (by simp [sf]) (by simp [sf]) (ev_r' hRegR0 (by omega)) (ev_k h1w) (by omega), hcr1, hsub]
                    exact ⟨_, hite, by simp [ecost_r, ecost_k, cc_one]⟩
                  · have h2cr : 2 * crPh r = crPh (r + 1) := by
                      unfold crPh; rw [if_neg hr0, if_neg (by omega), Nat.add_sub_cancel, ← pow_succ', show r - 1 + 1 = r by omega]
                    have hsub := den_asg_eq (E := E) (σ := ω3) (x := htCr) (e := .bin .mul (.k 2) (.r htCr)) (by simp [sf])
                      (by rw [← h2cr]; exact ev_mul (ev_k h2w) (ev_r' rCr3 hcr_w) (by omega)) hcr1_lt
                    have hite : den E (.ite (.r htR) (.k 1) (.asg htCr (.k 1)) (.asg htCr (.bin .mul (.k 2) (.r htCr)))) ω3 =
                        (.ok (ω3.set htCr (crPh (r + 1))), ecost (.r htR) + ecost (.k 1) + 2 + (ecost (.bin .mul (.k 2) (.r htCr)) + 1)) := by
                      rw [den_ite_ge (by simp [sf]) (by simp [sf]) (ev_r' hRegR3 (by omega)) (ev_k h1w) (by omega), hsub]
                    exact ⟨_, hite, by simp [ecost_bin, ecost_r, ecost_k, cc_one, cc_two]⟩
                obtain ⟨cCr, sCr, hcCr⟩ := sCr_ex
                set ω4 := ω3.set htCr (crPh (r + 1))
                have hcNB_le : cNB ≤ hsNufftBktMaxCost n := by
                  refine le_trans hcNB ?_
                  unfold hsNufftBktMaxCost; dsimp only
                  have h1 : sk.length * (580 * F_hs n + 700) ≤ hsSkTotVal n * (580 * F_hs n + 700) := Nat.mul_le_mul_right _ hSkLen_le
                  have h2 : 150 * m ≤ 150 * 2 ^ (LmR3 n + kmR3 n) := Nat.mul_le_mul_left _ hm_hi
                  have h3 : 160 * sk.length ≤ 160 * hsSkTotVal n := Nat.mul_le_mul_left _ hSkLen_le
                  have h4 : 2 * tayDegR3 n * (fftExpR3 n * (2 ^ fftExpR3 n * (105 * fftExpR3 n + 420) + 80) + 25 * 2 ^ fftExpR3 n + 150 * m + 160 * sk.length + 120) ≤
                      2 * tayDegR3 n * (fftExpR3 n * (2 ^ fftExpR3 n * (105 * fftExpR3 n + 420) + 80) + 25 * 2 ^ fftExpR3 n + 150 * 2 ^ (LmR3 n + kmR3 n) + 160 * hsSkTotVal n + 120) :=
                    Nat.mul_le_mul_left _ (by linarith only [h2, h3])
                  have h5 : 200 * m ≤ 200 * 2 ^ (LmR3 n + kmR3 n) := Nat.mul_le_mul_left _ hm_hi
                  linarith only [h1, h4, h5]
                refine ⟨ω4, _, den_seq s0 (den_seq s1 (den_seq sNB sCr)),
                  by simp only [ecost_bin, ecost_r]; omega,
                  hrω.of_pers_noFL (by simp [ω4, hx3.rL]) (fun v hv => by
                    have hne : v ≠ htCr ∧ v ≠ hfUBase ∧ v ≠ hfCr ∧ v ≠ htR := by
                      rcases (by simpa [hsPersRegsNoFL] using hv) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
                    rw [show ω4.reg v = ω3.reg v by simp [ω4, hne.1], fNB v (List.mem_append_left _ hv)]
                    simp [ω2, ω1, ω0, hne.2.1, hne.2.2.1, hne.2.2.2]),
                  by rw [show ω4.reg htSM1 = ω3.reg htSM1 by simp [ω4], fNB htSM1 (by decide)]; simp [ω2, ω1, ω0, rSM1ω],
                  by rw [show ω4.reg htR1 = ω3.reg htR1 by simp [ω4], fNB htR1 (by decide)]; simp [ω2, ω1, ω0, rR1ω],
                  by rw [show ω4.reg htA = ω3.reg htA by simp [ω4], fNB htA (by decide)]; simp [ω2, ω1, ω0, rAω],
                  by rw [show ω4.reg htB = ω3.reg htB by simp [ω4], fNB htB (by decide)]; simp [ω2, ω1, ω0, rBω],
                  by rw [show ω4.reg htKj = ω3.reg htKj by simp [ω4], fNB htKj (by decide)]; simp [ω2, ω1, ω0, rKjω],
                  by rw [show ω4.reg htM = ω3.reg htM by simp [ω4], fNB htM (by decide)]; simp [ω2, ω1, ω0, rMω],
                  by rw [show ω4.reg htC0 = ω3.reg htC0 by simp [ω4], fNB htC0 (by decide)]; simp [ω2, ω1, ω0, rC0ω],
                  by simp [ω4],
                  by rw [show ω4.reg hfOff = ω3.reg hfOff by simp [ω4], fNB hfOff (by decide)]; simp [ω2, ω1, ω0, rfOff],
                  by rw [show ω4.reg hfR = ω3.reg hfR by simp [ω4], fNB hfR (by decide)]; simp [ω2, ω1, ω0, rfR],
                  by rw [show ω4.reg hfKlen = ω3.reg hfKlen by simp [ω4], fNB hfKlen (by decide)]; simp [ω2, ω1, ω0, rfKl],
                  by rw [show ω4.reg hfM = ω3.reg hfM by simp [ω4], fNB hfM (by decide)]; simp [ω2, ω1, ω0, rfM],
                  by rw [show ω4.reg hfK = ω3.reg hfK by simp [ω4], fNB hfK (by decide)]; simp [ω2, ω1, ω0, rfK],
                  by rw [show ω4.reg hfMTay = ω3.reg hfMTay by simp [ω4], fNB hfMTay (by decide)]; simp [ω2, ω1, ω0, rfMT],
                  by rw [show ω4.reg hfA = ω3.reg hfA by simp [ω4], fNB hfA (by decide)]; simp [ω2, ω1, ω0, rfA],
                  by rw [show ω4.reg hfB = ω3.reg hfB by simp [ω4], fNB hfB (by decide)]; simp [ω2, ω1, ω0, rfB],
                  by rw [show ω4.reg hfC0 = ω3.reg hfC0 by simp [ω4], fNB hfC0 (by decide)]; simp [ω2, ω1, ω0, rfC0],
                  by rw [show ω4.reg htCandN = ω3.reg htCandN by simp [ω4], fNB htCandN (by decide)]; simp [ω2, ω1, ω0, rCNω],
                  ?_,
                  by rw [show ω4.arr aHsCand = ω3.arr aHsCand from rfl, hArrNB aHsCand (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hCandω,
                  fun ar h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 _ => by
                    rw [show ω4.arr ar = ω3.arr ar from rfl, hArrNB ar h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15]
                    exact hArω ar h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 (by assumption),
                  by simp [ω4, hPosNB, ω2, ω1, ω0, hPosω]⟩
                intro r' hr' h
                by_cases hrr' : r' = r
                · subst r'; exact hU3 h
                · have hlt : r' * m + h.val < r * m := by
                    have h1 : (r' + 1) * m ≤ r * m := Nat.mul_le_mul_right m (by omega)
                    rw [add_mul, one_mul] at h1; omega
                  have hout := hU3_out (r' * m + h.val) (Or.inl hlt)
                  rw [show ω4.arr aHsURe _ = ω3.arr aHsURe _ from rfl, show ω4.arr aHsUIm _ = ω3.arr aHsUIm _ from rfl,
                      hout.1, hout.2]
                  exact hUω r' (by omega) h)
            rw [rR1_10] at hDenR hcR hIR11
            set υ12 := υ11.set htR (RPhR3 P + 1)
            -- Inner loop 2: `h = 0 .. m - 1`, calling `hsPhaseRecC` and appending `< Kj` to `aHsCand`
            set Lbase := Lprev ++ (skAll.take s).flatMap (oneDeg m c0 hm_le)
            let degH : ℕ → List ℕ := fun h =>
              (((List.finRange m).take h).map fun h' => phaseRecF P (RPhR3 P) (fun r => Ufn r h')).filter (· < KClass n P j)
            let bH : Cm :=
              .seq (.asg hrR (.r hsRPh))
              (.seq (.asg hrM (.r htM))
              (.seq (.asg hrH (.r htH))
              (.seq hsPhaseRecC
                    (.ite (.r hrOut) (.r htKj)
                      (.seq (.sto aHsCand (.r htCandN) (.r hrOut))
                            (.asg htCandN (.bin .add (.r htCandN) (.k 1))))
                      .skip))))
            let IH : ℕ → St → Prop := fun h ω =>
              let Lh := Lbase ++ degH h
              HsRegs E n P R_m t ω ∧
              ω.reg htSM1 = sMaxR3 n + 1 ∧ ω.reg htR1 = RPhR3 P + 1 ∧
              ω.reg htA = a ∧ ω.reg htB = b ∧ ω.reg htKj = KClass n P j ∧
              ω.reg htM = m ∧ ω.reg htC0 = c0 ∧
              ArrL aHsCand Lh ω ∧ ω.reg htCandN = Lh.length ∧
              (∀ r ≤ RPhR3 P, ∀ h' : Fin m,
                ω.arr aHsURe (r * m + h'.val) = zenc E.w (Ufn r h').1 ∧
                ω.arr aHsUIm (r * m + h'.val) = zenc E.w (Ufn r h').2) ∧
              arSafe ω ∧ ω.pos = σ.pos
            have hr12 : HsRegs E n P R_m t υ12 :=
              hIR11.1.of_pers (fun v hv => by
                have hne : v ≠ htR := by rcases (by simpa [hsPersRegs] using hv) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
                simp [υ12, hne])
            have rM12 : υ12.reg htM = m := by simp [υ12, hIR11.2.2.2.2.2.2.1]
            have hIH0 : IH 0 υ12 := ⟨hr12, by simp [υ12, hIR11.2.1], by simp [υ12, hIR11.2.2.1],
              by simp [υ12, hIR11.2.2.2.1], by simp [υ12, hIR11.2.2.2.2.1], by simp [υ12, hIR11.2.2.2.2.2.1],
              rM12, by simp [υ12, hIR11.2.2.2.2.2.2.2.1],
              by simp only [degH, List.take_zero, List.map_nil, List.filter_nil, List.append_nil]; intro p hp; rw [show υ12.arr aHsCand p = υ.arr aHsCand p from congrFun hIR11.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 p]; exact hArrLυ p hp,
              by simp [degH, υ12, hIR11.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, rCNυ],
              fun r hr_le h' => hIR11.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 r (by omega) h',
              hIR11.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hIR11.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩
            obtain ⟨υ13, cH, qH, hcH, hIH13⟩ := rep_inv (E := E) (s := bH) (c := htH) (n := htM) (σ := υ12)
              (by rw [rM12]; exact hmw) (2600 * RPhR3 P + 4540) IH hIH0 (by
                intro h hh ω ⟨hrω, rSM1ω, rR1ω, rAω, rBω, rKjω, rMω, rC0ω, hArrLω, rCNω, hUω, hArω, hPosω⟩
                rw [rM12] at hh
                set ω0 := ω.set htH h
                let hF : Fin m := ⟨h, hh⟩
                have s0 := den_asg_eq (E := E) (σ := ω0) (x := hrR) (e := .r hsRPh) (by simp [sf]) (ev_r' (show ω0.reg hsRPh = RPhR3 P by simp [ω0, hrω.rRPh]) (by omega)) (by omega)
                set ω1 := ω0.set hrR (RPhR3 P)
                have s1 := den_asg_eq (E := E) (σ := ω1) (x := hrM) (e := .r htM) (by simp [sf]) (ev_r' (show ω1.reg htM = m by simp [ω1, ω0, rMω]) hmw) hmw
                set ω2 := ω1.set hrM m
                have s2 := den_asg_eq (E := E) (σ := ω2) (x := hrH) (e := .r htH) (by simp [sf]) (ev_r' (show ω2.reg htH = h by simp [ω2, ω1, ω0]) (by omega)) (by omega)
                set ω3 := ω2.set hrH h
                have hM0 : (0 : ℤ) ≤ hsPhaseMagBound n P := by unfold hsPhaseMagBound hsBktMagBound; positivity
                have hA16 : E.A * 16 ≤ 2 ^ (E.w - 1) := le_trans (Nat.mul_le_mul_left _ (by have := he.hF16; omega)) he.hAF
                have hAUm : E.A * ((RPhR3 P + 1) * m) ≤ 2 ^ (E.w - 1) := by
                  have h1 : (RPhR3 P + 1) * m ≤ (RPhR3 P + 2) * 2 ^ (LmR3 n + kmR3 n) :=
                    Nat.mul_le_mul (by omega) hm_hi
                  exact le_trans (Nat.mul_le_mul_left _ (by omega)) he.hAU
                have hRMm : (RPhR3 P + 2) * m < 2 ^ E.w := lt_of_le_of_lt (Nat.mul_le_mul_left _ hm_hi) he.hRM_w
                obtain ⟨ω4, cPR, sPR, hcPR, hOut4, hFrPR, hArrPR, hPosPR⟩ :=
                  hsPhaseRecC_den E ω3 P (RPhR3 P) m h (fun r => Ufn r hF) (hsPhaseMagBound n P)
                    (by have := he.hw; have := he.hF16; omega) he.hP2 (RPhR3_ge_one P) hm_pos hh hM0 hA16 hAUm
                    he.hPR_w hRMm he.hPhaseM_bd
                    (fun r _ => (nufftBucketsF_abs_le he hKjP hm_lo hm_hi sk hSkLen_le hF).2)
                    (fun j' hj' => by
                      rw [show ω3.arr aHsE16Re j' = σ.arr aHsE16Re j' from congrFun (hArω aHsE16Re (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) j',
                          show ω3.arr aHsE16Im j' = σ.arr aHsE16Im j' from congrFun (hArω aHsE16Im (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) j']
                      exact htab.hE16 j' hj')
                    (fun r hr_le => hUω r hr_le hF)
                    (by simp [ω3, ω2, ω1, ω0, hrω.hx.rH]) (by simp [ω3, ω2, ω1, ω0, hrω.rP])
                    (by simp [ω3, ω2, ω1]) (by simp [ω3, ω2]) (by simp [ω3])
                have fPR : ∀ v ∈ hsPersRegs ++ [htTr, htS, htH, htSM1, htR1, htM, htC0, htA, htB, htKj, htCandN],
                    ω4.reg v = ω3.reg v := fun v hv => hFrPR v (hKeepPR v hv)
                set v := phaseRecF P (RPhR3 P) (fun r => Ufn r hF)
                have hvP : v < P := Nat.mod_lt _ hP
                have hdeg_step : degH (h + 1) = degH h ++ (if v < KClass n P j then [v] else []) := by
                  dsimp only [degH]
                  have hlen_fr : h < (List.finRange m).length := by simp [hh]
                  rw [List.take_add_one, List.getElem?_eq_getElem hlen_fr, Option.toList_some, List.map_append,
                    List.filter_append, List.map_singleton, List.filter_cons, List.filter_nil, List.getElem_finRange]
                  by_cases hlt : v < KClass n P j <;> simp [hlt, v, hF]
                have hdeg_len : (degH h).length ≤ h := by
                  dsimp only [degH]
                  refine (List.length_filter_le _ _).trans ?_
                  rw [List.length_map, List.length_take, List.length_finRange]; omega
                have hCN_le : (Lbase ++ degH h).length < hsCandCap n := by
                  rw [List.length_append]
                  have h1 : (tr * (sMaxR3 n + 1) + s) * mmax + h < TRecR3 n * (sMaxR3 n + 1) * mmax := by
                    have h2 : tr * (sMaxR3 n + 1) + s + 1 ≤ TRecR3 n * (sMaxR3 n + 1) := by
                      have h3 : (tr + 1) * (sMaxR3 n + 1) ≤ TRecR3 n * (sMaxR3 n + 1) := Nat.mul_le_mul_right _ htr
                      rw [add_mul, one_mul] at h3; omega
                    have h4 : (tr * (sMaxR3 n + 1) + s + 1) * mmax ≤ TRecR3 n * (sMaxR3 n + 1) * mmax :=
                      Nat.mul_le_mul_right mmax h2
                    rw [add_mul, one_mul] at h4; omega
                  have hLb : Lbase.length ≤ (tr * (sMaxR3 n + 1) + s) * mmax := hLenυ
                  unfold hsCandCap; dsimp only [mmax] at h1 hLb; linarith only [hLb, hdeg_len, h1]
                have rCN4 : ω4.reg htCandN = (Lbase ++ degH h).length := by
                  rw [fPR htCandN (by decide)]; simp [ω3, ω2, ω1, ω0, rCNω]
                have rKj4 : ω4.reg htKj = KClass n P j := by
                  rw [fPR htKj (by decide)]; simp [ω3, ω2, ω1, ω0, rKjω]
                have hr4 : HsRegs E n P R_m t ω4 :=
                  hrω.of_pers (fun u hu => by
                    have hne : u ≠ hrH ∧ u ≠ hrM ∧ u ≠ hrR ∧ u ≠ htH := by
                      rcases (by simpa [hsPersRegs] using hu) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
                    rw [fPR u (List.mem_append_left _ hu)]; simp [ω3, ω2, ω1, ω0, hne.1, hne.2.1, hne.2.2.1, hne.2.2.2])
                by_cases hvK : v < KClass n P j
                · have hAC : E.A * ((Lbase ++ degH h).length + 1) ≤ 2 ^ (E.w - 1) :=
                    le_trans (Nat.mul_le_mul_left _ (by omega)) he.hACand
                  have hCNw : (Lbase ++ degH h).length + 1 < 2 ^ E.w := by have := he.hCand_w; omega
                  have s4 := den_sto_eq (E := E) (σ := ω4) (a := aHsCand) (i := .r htCandN) (v := .r hrOut)
                    (by simp [sf]) (by simp [sf]) (ev_r' rCN4 (by omega)) (ev_r' hOut4 (by omega)) hAC
                  set ω5 := ω4.setA aHsCand (Lbase ++ degH h).length v
                  have s5 := den_asg_eq (E := E) (σ := ω5) (x := htCandN) (e := .bin .add (.r htCandN) (.k 1))
                    (by simp [sf]) (ev_add (ev_r' (by simp [ω5, rCN4]) (by omega)) (ev_k h1w) hCNw) hCNw
                  set ω6 := ω5.set htCandN ((Lbase ++ degH h).length + 1)
                  have hite : den E (.ite (.r hrOut) (.r htKj)
                      (.seq (.sto aHsCand (.r htCandN) (.r hrOut)) (.asg htCandN (.bin .add (.r htCandN) (.k 1)))) .skip) ω4 =
                      (.ok ω6, ecost (.r hrOut) + ecost (.r htKj) + 1 +
                        (ecost (.r htCandN) + ecost (.r hrOut) + 3 + (ecost (.bin .add (.r htCandN) (.k 1)) + 1))) := by
                    rw [den_ite_lt (by simp [sf]) (by simp [sf]) (ev_r' hOut4 (by omega)) (ev_r' rKj4 hKjw) hvK, den_seq s4 s5]
                  refine ⟨ω6, _, den_seq s0 (den_seq s1 (den_seq s2 (den_seq sPR hite))),
                    by simp only [ecost_bin, ecost_r, ecost_k, cc_one]; omega,
                    hr4.of_pers (fun u hu => by
                      have hne : u ≠ htCandN := by rcases (by simpa [hsPersRegs] using hu) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
                      simp [ω6, ω5, hne]),
                    by rw [show ω6.reg htSM1 = ω4.reg htSM1 by simp [ω6, ω5], fPR htSM1 (by decide)]; simp [ω3, ω2, ω1, ω0, rSM1ω],
                    by rw [show ω6.reg htR1 = ω4.reg htR1 by simp [ω6, ω5], fPR htR1 (by decide)]; simp [ω3, ω2, ω1, ω0, rR1ω],
                    by rw [show ω6.reg htA = ω4.reg htA by simp [ω6, ω5], fPR htA (by decide)]; simp [ω3, ω2, ω1, ω0, rAω],
                    by rw [show ω6.reg htB = ω4.reg htB by simp [ω6, ω5], fPR htB (by decide)]; simp [ω3, ω2, ω1, ω0, rBω],
                    by rw [show ω6.reg htKj = ω4.reg htKj by simp [ω6, ω5]]; exact rKj4,
                    by rw [show ω6.reg htM = ω4.reg htM by simp [ω6, ω5], fPR htM (by decide)]; simp [ω3, ω2, ω1, ω0, rMω],
                    by rw [show ω6.reg htC0 = ω4.reg htC0 by simp [ω6, ω5], fPR htC0 (by decide)]; simp [ω3, ω2, ω1, ω0, rC0ω],
                    ?_, by rw [hdeg_step, if_pos hvK, ← List.append_assoc, List.length_append, List.length_singleton]; simp [ω6, ω5],
                    fun r hr_le h' => by
                      have hU4 := hUω r hr_le h'
                      simp [ω6, ω5, St.setA_arr, hArrPR, ω3, ω2, ω1, ω0, hU4],
                    fun ar h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 => by
                      funext p; simp [ω6, ω5, St.setA_arr, h16, hArrPR, ω3, ω2, ω1, ω0,
                        congrFun (hArω ar h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16) p],
                    by simp [ω6, ω5, hPosPR, ω3, ω2, ω1, ω0, hPosω]⟩
                  · rw [hdeg_step, if_pos hvK, ← List.append_assoc]
                    intro idx hidx
                    rw [List.length_append, List.length_singleton] at hidx
                    by_cases heq : idx = (Lbase ++ degH h).length
                    · subst idx; simp [ω6, ω5, St.setA_arr, List.getElem_append_right]
                    · have hlt : idx < (Lbase ++ degH h).length := by omega
                      have heq' : idx ≠ Lbase.length + (degH h).length := by rw [← List.length_append]; exact heq
                      rw [List.getElem_append_left hlt]
                      simp [ω6, ω5, St.setA_arr, heq', hArrPR, ω3, ω2, ω1, ω0, hArrLω idx hlt]
                · have hite : den E (.ite (.r hrOut) (.r htKj)
                      (.seq (.sto aHsCand (.r htCandN) (.r hrOut)) (.asg htCandN (.bin .add (.r htCandN) (.k 1)))) .skip) ω4 =
                      (.ok ω4, ecost (.r hrOut) + ecost (.r htKj) + 2 + 0) := by
                    rw [den_ite_ge (by simp [sf]) (by simp [sf]) (ev_r' hOut4 (by omega)) (ev_r' rKj4 hKjw) hvK]; simp [den]
                  have hLeq : Lbase ++ degH (h + 1) = Lbase ++ degH h := by rw [hdeg_step, if_neg hvK, List.append_nil]
                  refine ⟨ω4, _, den_seq s0 (den_seq s1 (den_seq s2 (den_seq sPR hite))),
                    by simp only [ecost_r]; omega, hr4,
                    by rw [fPR htSM1 (by decide)]; simp [ω3, ω2, ω1, ω0, rSM1ω],
                    by rw [fPR htR1 (by decide)]; simp [ω3, ω2, ω1, ω0, rR1ω],
                    by rw [fPR htA (by decide)]; simp [ω3, ω2, ω1, ω0, rAω],
                    by rw [fPR htB (by decide)]; simp [ω3, ω2, ω1, ω0, rBω], rKj4,
                    by rw [fPR htM (by decide)]; simp [ω3, ω2, ω1, ω0, rMω],
                    by rw [fPR htC0 (by decide)]; simp [ω3, ω2, ω1, ω0, rC0ω],
                    by rw [hLeq]; intro idx hidx; rw [show ω4.arr aHsCand idx = ω.arr aHsCand idx by simp [hArrPR, ω3, ω2, ω1, ω0]]; exact hArrLω idx hidx,
                    by rw [hLeq]; exact rCN4,
                    fun r hr_le h' => by simp [hArrPR, ω3, ω2, ω1, ω0, hUω r hr_le h'],
                    fun ar h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 => by
                      rw [hArrPR]; exact hArω ar h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16,
                    by simp [hPosPR, ω3, ω2, ω1, ω0, hPosω]⟩)
            rw [rM12] at qH hcH hIH13
            set υ14 := υ13.set htH m
            have hdeg_all : degH m = oneDeg m c0 hm_le skAll[s] := by
              dsimp only [degH, oneDeg, Ufn, sk]
              rw [List.take_of_length_le (by simp)]
            have hL_next : Lprev ++ (skAll.take (s + 1)).flatMap (oneDeg m c0 hm_le) = Lbase ++ degH m := by
              rw [htake_s, List.flatMap_append, List.flatMap_singleton, ← List.append_assoc, hdeg_all]
            have hdeg_len : (degH m).length ≤ mmax := by
              dsimp only [degH]
              refine (List.length_filter_le _ _).trans ?_
              rw [List.length_map, List.length_take, List.length_finRange]; omega
            refine ⟨υ14, _, den_seq q0 (den_seq q1 (den_seq q2 (den_seq q3 (den_seq q4 (den_seq q5
              (den_seq q6 (den_seq q7 (den_seq q8 (den_seq q9 (den_seq hDenR qH)))))))))),
              ?_,
              hIH13.1.of_pers (fun u hu => by
                have hne : u ≠ htH := by rcases (by simpa [hsPersRegs] using hu) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
                simp [υ14, hne]),
              by simp [υ14, hIH13.2.1], by simp [υ14, hIH13.2.2.1], by simp [υ14, hIH13.2.2.2.1],
              by simp [υ14, hIH13.2.2.2.2.1], by simp [υ14, hIH13.2.2.2.2.2.1],
              by simp [υ14, hIH13.2.2.2.2.2.2.1], by simp [υ14, hIH13.2.2.2.2.2.2.2.1],
              by rw [hL_next]; exact hIH13.2.2.2.2.2.2.2.2.1,
              by rw [hL_next]; simp [υ14, hIH13.2.2.2.2.2.2.2.2.2.1],
              by rw [hL_next, List.length_append]
                 have h1 : (tr * (sMaxR3 n + 1) + (s + 1)) * mmax = (tr * (sMaxR3 n + 1) + s) * mmax + mmax := by ring
                 have h2 : Lbase.length ≤ (tr * (sMaxR3 n + 1) + s) * mmax := hLenυ
                 linarith only [h1, h2, hdeg_len],
              hIH13.2.2.2.2.2.2.2.2.2.2.2.1, hIH13.2.2.2.2.2.2.2.2.2.2.2.2⟩
            · dsimp only [perDeg]; simp only [ecost_ld, ecost_r, ecost_k, cc_zero]
              have h1 : cR ≤ (RPhR3 P + 1) * (hsNufftBktMaxCost n + 40) :=
                hcR.trans (by
                  have hmul : (RPhR3 P + 1) * (hsNufftBktMaxCost n + 40) =
                      (RPhR3 P + 1) * (hsNufftBktMaxCost n + 35 + 3) + 2 * (RPhR3 P + 1) := by ring
                  have hge : 1 ≤ RPhR3 P := RPhR3_ge_one P
                  linarith only [hmul, hge])
              have h2 : cH ≤ mmax * (2600 * RPhR3 P + 4550) + 3 :=
                le_trans hcH (Nat.add_le_add_right (Nat.mul_le_mul hm_hi
                  (Nat.add_le_add_left (by decide : 4540 + 3 ≤ 4550) (2600 * RPhR3 P))) 3)
              linarith only [h1, h2] )
        rw [rSM1_3] at hDenS hcS hIS4
        set τ5s := τ4s.set htS (sMaxR3 n + 1)
        have hL_tr : (trials.take (tr + 1)).flatMap oneTrial = Lprev ++ (skAll.take (sMaxR3 n + 1)).flatMap (oneDeg m c0 hm_le) := by
          rw [htake_tr, List.flatMap_append, List.flatMap_singleton, hot]
          simp only [oneTrial, hm_le, ↓reduceDIte, List.take_of_length_le (le_of_eq hSkLen)]
          rfl
        have hite_m : den E (.ite (.r hsFftN) (.r htM) .skip (.rep htS htSM1 bS)) τ3s =
            (.ok τ5s, ecost (.r hsFftN) + ecost (.r htM) + 2 + cS) := by
          rw [den_ite_ge (by simp [sf]) (by simp [sf]) (ev_r' hr3s.rFftN h2κw) (ev_r' (show τ3s.reg htM = m by simp [τ3s, τ2]) hmw) (by omega), hDenS]
        have hite_ok : den E (.ite (.k 0) (.r htOK) bTrThen .skip) τ1 =
            (.ok τ5s, ecost (.k 0) + ecost (.r htOK) + 1 +
              (ecost (.ld aHsTrM (.r htTr)) + 1 + (ecost (.ld aHsTrC0 (.r htTr)) + 1 +
                (ecost (.r hsFftN) + ecost (.r htM) + 2 + cS)))) := by
          rw [den_ite_lt (by simp [sf]) (by simp [sf]) (ev_k (by omega)) (ev_r' (show τ1.reg htOK = 1 by simp [τ1]) h1w) (by omega),
            den_seq p1 (den_seq p2 hite_m)]
        refine ⟨τ5s, _, den_seq p0 hite_ok,
          by dsimp only [perTr]; simp only [ecost_ld, ecost_r, ecost_k, cc_zero]; omega,
          hIS4.1.of_pers (fun u hu => by
            have hne : u ≠ htS := by rcases (by simpa [hsPersRegs] using hu) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
            simp [τ5s, hne]),
          by simp [τ5s, hIS4.2.1], by simp [τ5s, hIS4.2.2.1], by simp [τ5s, hIS4.2.2.2.1],
          by simp [τ5s, hIS4.2.2.2.2.1], by simp [τ5s, hIS4.2.2.2.2.2.1],
          by rw [hL_tr]; exact hIS4.2.2.2.2.2.2.2.2.1,
          by rw [hL_tr]; simp [τ5s, hIS4.2.2.2.2.2.2.2.2.2.1],
          by rw [hL_tr]
             have h1 : (tr + 1) * (sMaxR3 n + 1) = tr * (sMaxR3 n + 1) + (sMaxR3 n + 1) := by ring
             rw [h1]; exact hIS4.2.2.2.2.2.2.2.2.2.2.1,
          hIS4.2.2.2.2.2.2.2.2.2.2.2.1, hIS4.2.2.2.2.2.2.2.2.2.2.2.2⟩)
  rw [rTRec2] at d3 hc3 hITr3
  set τ4 := τ3.set htTr (TRecR3 n)
  have hd : den E hsRecoverClassC σ = (.ok τ4, _) := den_seq d0 (den_seq d1 (den_seq d2 d3))
  set Lfin := trials.flatMap oneTrial
  have htake_all : trials.take (TRecR3 n) = trials := List.take_of_length_le (le_of_eq hTrLen)
  dsimp only [ITr] at hITr3
  rw [htake_all] at hITr3
  have hLfin_lt : ∀ x ∈ Lfin, x < KClass n P j := by
    intro x hx
    rw [show Lfin = trials.flatMap oneTrial from rfl, List.mem_flatMap] at hx
    rcases hx with ⟨ot, _, hxot⟩
    rcases ot with _ | ⟨m, c0⟩
    · simp [oneTrial] at hxot
    · simp only [oneTrial] at hxot
      split_ifs at hxot with hm
      · rw [List.mem_flatMap] at hxot
        rcases hxot with ⟨p, _, hxp⟩
        rw [List.mem_filter] at hxp
        exact of_decide_eq_true hxp.2
      · simp at hxot
  have hcost : ecost (.k 0) + 1 + (ecost (.bin .add (.r hsSMax) (.k 1)) + 1 +
      (ecost (.bin .add (.r hsRPh) (.k 1)) + 1 + c3)) ≤ hsRecoverClassCost n P := by
    unfold hsRecoverClassCost; dsimp only [perTr, perDeg, mmax] at hc3 ⊢
    simp only [ecost_bin, ecost_r, ecost_k, cc_zero, cc_one]
    have h2 := Nat.mul_le_mul_left (sMaxR3 n + 1)
      (Nat.add_le_add_left (by decide : 115 + 3 ≤ 120)
        ((RPhR3 P + 1) * (hsNufftBktMaxCost n + 40) + 2 ^ (LmR3 n + kmR3 n) * (2600 * RPhR3 P + 4550)))
    have h1 := Nat.add_le_add h2 (by decide : 50 + 3 ≤ 60)
    have h3 := Nat.mul_le_mul_left (TRecR3 n) h1
    linarith only [hc3, h3]
  refine ⟨τ4, _, Lfin, hd, hcost, hITr3.2.2.2.2.2.2.1,
    by rw [show τ4.reg htCandN = τ3.reg htCandN by simp [τ4]]; exact hITr3.2.2.2.2.2.2.2.1,
    hITr3.2.2.2.2.2.2.2.2.1, hLfin_lt, rfl, by simp [τ4, hITr3.1.hx.rL],
    fun y hy => den_frame hsRecoverClassC σ _ (by rw [hd]) y hy,
    hITr3.2.2.2.2.2.2.2.2.2.1, hITr3.2.2.2.2.2.2.2.2.2.2⟩

/-- Theorem 3a: `hsEvalOneCandC` evaluates one candidate `l < P` for class `j ≤ DClass n P`
and updates `(htSum1, htSum2)`. -/
theorem hsEvalOneCandC_den (σ : St) {n P R_m t j a b l : ℕ} {wt : Fin n → ℕ} {φ : Fin n → ZMod (Qmod n)}
    (acc : ℤ × ℤ) (he : HsEnv E n P R_m) (htab : HsTabs E n P wt σ) (hr : HsRegs E n P R_m t σ)
    (hjD : j ≤ DClass n P) (haP : a < P) (hbP : b < P) (hlP : l < P) (htP : t < P)
    (rA : σ.reg htA = a) (rB : σ.reg htB = b) (hRegJ : σ.reg htJ = j) (rLv : σ.reg htLval = l)
    (rS1 : σ.reg htSum1 = zenc E.w acc.1) (rS2 : σ.reg htSum2 = zenc E.w acc.2)
    (hPhi : ∀ i : Fin n, σ.arr aHsPhi i.val = (φ i).val) :
    let kl := (a * l + b) % P
    let cls := classIdx (DClass n P) (ZpowF (F_hs n) n) (fNormF n (F_hs n) (F_hs n) P wt kl φ, 0)
    let jc := jcQ (F_hs n) (F_hs n) P (Qmod n) t kl (fun i => (φ i).val) wt
    let acc' := if cls = j then (acc.1 + jc.1, acc.2 + jc.2) else acc
    ∃ τ c, den E hsEvalOneCandC σ = (.ok τ, c) ∧ c ≤ hsEvalOneCandCost n ∧
      τ.reg htSum1 = zenc E.w acc'.1 ∧ τ.reg htSum2 = zenc E.w acc'.2 ∧
      (∀ y, y ∉ wr hsEvalOneCandC → τ.reg y = σ.reg y) ∧ τ.arr = σ.arr ∧ τ.pos = σ.pos := by
  have hP : 0 < P := by have := he.hP2; omega
  have hPw : P < 2 ^ E.w := he.hPw
  have hPF : P * 2 ^ F_hs n < 2 ^ E.w :=
    lt_of_le_of_lt (Nat.mul_le_mul_right _ (by omega : P ≤ 2 * P)) he.h2PF
  have hPP' : P * P < 2 ^ E.w := he.hPPw
  set kl := (a * l + b) % P
  have hklP : kl < P := Nat.mod_lt _ hP
  have hal_lt : a * l + b < 2 ^ E.w := by
    have h1 : a * l < P * P := Nat.mul_lt_mul'' haP hlP
    have h2 : a * l + b < 2 * (P * P) + P := by omega
    exact lt_trans h2 (lt_of_le_of_lt (Nat.le_add_right _ _) he.hPP)
  have d0 := den_asg_eq (E := E) (σ := σ) (x := htKmod)
    (e := .bin .rem (.bin .add (.bin .mul (.r htA) (.r htLval)) (.r htB)) (.r hsP)) (by simp [sf])
    (ev_rem (ev_add (ev_mul (ev_r' rA (by omega)) (ev_r' rLv (by omega)) (by omega)) (ev_r' rB (by omega)) hal_lt)
      (ev_r' hr.rP hPw)) (by omega)
  set σ0 := σ.set htKmod kl
  have d1 := den_asg_eq (E := E) (σ := σ0) (x := hmK) (e := .r htKmod) (by simp [sf])
    (ev_r' (show σ0.reg htKmod = kl by simp [σ0]) (by omega)) (by omega)
  set σ1 := σ0.set hmK kl
  obtain ⟨hC, hfNorm_bd, hLog, hD, _, _⟩ := hs_eval_math_bounds he wt φ t kl
  obtain ⟨σ2, c2, d2, hc2, hOut2, hFr2, hArr2, hPos2⟩ :=
    hsFNormC_den E σ1 (F_hs n) P kl wt φ he.hn
      (hr.hx.of (by simp [σ1, σ0]) (by simp [σ1, σ0]) (by simp [σ1, σ0]) (by simp [σ1, σ0]))
      (htab.hT.of_arr rfl) he.hAF he.hAn hP hklP hPP' hPF he.hQdiv he.h8n he.hWle he.hEps_le he.h2nF he.hF2 hC
      (by simp [σ1, σ0, hr.rN]) (by simp [σ1, σ0, hr.rP]) (by simp [σ1])
      (by simp [σ1, σ0, hr.rQmod]) (by simp [σ1, σ0, hr.rQSh]) (by simp [σ1, σ0, hr.rEpsD])
      htab.hWt hPhi htab.hWJ
  have hKeepFN : ∀ v ∈ hsPersRegs ++ [htA, htB, htJ, htKmod, htSum1, htSum2], v ∉ wr hsFNormC := by decide +kernel
  have f2 : ∀ v ∈ hsPersRegs ++ [htA, htB, htJ, htKmod, htSum1, htSum2], σ2.reg v = σ1.reg v :=
    fun v hv => hFr2 v (hKeepFN v hv)
  have hDw : DClass n P < 2 ^ E.w := by have := he.hDCls_w; omega
  obtain ⟨σ3, c3, d3, hc3, hCls3, hFr3, hArr3, hPos3⟩ :=
    hsClassIdxC_den E σ2 (F_hs n) (DClass n P) (ZpowF (F_hs n) n) (fNormF n (F_hs n) (F_hs n) P wt kl φ)
      (by have := he.hF16; omega) he.hw
      (by rw [f2 hsF (by decide)]; simp [σ1, σ0, hr.rF])
      (by rw [f2 hsDCls (by decide)]; simp [σ1, σ0, hr.rDCls])
      (by rw [f2 hsZpow (by decide)]; simp [σ1, σ0, hr.rZpow])
      (by rw [f2 fH (by decide)]; simp [σ1, σ0, hr.hx.rH])
      hOut2 (by have := he.hZpow16; omega) he.hZpow_w hDw hfNorm_bd hLog
  have hKeepCI : ∀ v ∈ hsPersRegs ++ [htA, htB, htJ, htKmod, htSum1, htSum2], v ∉ wr hsClassIdxC := by decide +kernel
  have f3 : ∀ v ∈ hsPersRegs ++ [htA, htB, htJ, htKmod, htSum1, htSum2], σ3.reg v = σ1.reg v :=
    fun v hv => by rw [hFr3 v (hKeepCI v hv), f2 v hv]
  set cls := classIdx (DClass n P) (ZpowF (F_hs n) n) (fNormF n (F_hs n) (F_hs n) P wt kl φ, 0)
  have hcls_w : cls < 2 ^ E.w := lt_of_le_of_lt (Nat.min_le_left _ _) hDw
  have hjw : j < 2 ^ E.w := by omega
  have rJ3 : σ3.reg htJ = j := by rw [f3 htJ (by decide)]; simp [σ1, σ0, hRegJ]
  have rS13 : σ3.reg htSum1 = zenc E.w acc.1 := by rw [f3 htSum1 (by decide)]; simp [σ1, σ0, rS1]
  have rS23 : σ3.reg htSum2 = zenc E.w acc.2 := by rw [f3 htSum2 (by decide)]; simp [σ1, σ0, rS2]
  have hArr3' : σ3.arr = σ.arr := by rw [hArr3, hArr2]; rfl
  have hPos3' : σ3.pos = σ.pos := by rw [hPos3, hPos2]; rfl
  let bClsEq : Cm :=
    .seq (.asg hmK (.r htKmod))
    (.seq hsJcQC
    (.seq (.asg htSum1 (.bin .add (.r htSum1) (.r hmR1)))
          (.asg htSum2 (.bin .add (.r htSum2) (.r hmR2)))))
  let bClsElse : Cm := .ite (.r htJ) (.r hmCls) .skip bClsEq
  by_cases hlt1 : cls < j
  · have hne : cls ≠ j := by omega
    have d4 : den E (.ite (.r hmCls) (.r htJ) .skip bClsElse) σ3 = (.ok σ3, ecost (.r hmCls) + ecost (.r htJ) + 1 + 0) := by
      rw [den_ite_lt (by simp [sf]) (by simp [sf]) (ev_r' hCls3 hcls_w) (ev_r' rJ3 hjw) hlt1]; simp [den]
    have hd : den E hsEvalOneCandC σ = (.ok σ3, _) := den_seq d0 (den_seq d1 (den_seq d2 (den_seq d3 d4)))
    refine ⟨σ3, _, hd, ?_, by simp [hne, cls, rS13], by simp [hne, cls, rS23],
      fun y hy => den_frame hsEvalOneCandC σ _ (by rw [hd]) y hy, hArr3', hPos3'⟩
    · unfold hsEvalOneCandCost; simp only [ecost_bin, ecost_r]
      have h1 : (n + 1) * (n * (120 * F_hs n + 200) + 200) ≤ (n + 1) * (n * (120 * F_hs n + 200) + 120 * F_hs n + 420) :=
        Nat.mul_le_mul_left _ (by omega)
      omega
  · by_cases hlt2 : j < cls
    · have hne : cls ≠ j := by omega
      have d4 : den E (.ite (.r hmCls) (.r htJ) .skip bClsElse) σ3 =
          (.ok σ3, ecost (.r hmCls) + ecost (.r htJ) + 2 + (ecost (.r htJ) + ecost (.r hmCls) + 1 + 0)) := by
        rw [den_ite_ge (by simp [sf]) (by simp [sf]) (ev_r' hCls3 hcls_w) (ev_r' rJ3 hjw) hlt1,
            den_ite_lt (by simp [sf]) (by simp [sf]) (ev_r' rJ3 hjw) (ev_r' hCls3 hcls_w) hlt2]; simp [den]
      have hd : den E hsEvalOneCandC σ = (.ok σ3, _) := den_seq d0 (den_seq d1 (den_seq d2 (den_seq d3 d4)))
      refine ⟨σ3, _, hd, ?_, by simp [hne, cls, rS13], by simp [hne, cls, rS23],
        fun y hy => den_frame hsEvalOneCandC σ _ (by rw [hd]) y hy, hArr3', hPos3'⟩
      · unfold hsEvalOneCandCost; simp only [ecost_bin, ecost_r]
        have h1 : (n + 1) * (n * (120 * F_hs n + 200) + 200) ≤ (n + 1) * (n * (120 * F_hs n + 200) + 120 * F_hs n + 420) :=
          Nat.mul_le_mul_left _ (by omega)
        omega
    · have heq : cls = j := by omega
      have rKm3 : σ3.reg htKmod = kl := by rw [f3 htKmod (by decide)]; simp [σ1, σ0]
      have d4a := den_asg_eq (E := E) (σ := σ3) (x := hmK) (e := .r htKmod) (by simp [sf]) (ev_r' rKm3 (by omega)) (by omega)
      set σ4 := σ3.set hmK kl
      have hx4 : FixH E σ4 (F_hs n) (F_hs n) :=
        hr.hx.of (by simp [σ4, f3 fF (by decide), σ1, σ0]) (by simp [σ4, f3 fQ (by decide), σ1, σ0])
          (by simp [σ4, f3 fH (by decide), σ1, σ0]) (by simp [σ4, f3 fL (by decide), σ1, σ0])
      obtain ⟨σ5, c5, d5, hc5, hR1, hR2, hFr5, hArr5, hPos5⟩ :=
        hsJcQC_den E σ4 (F_hs n) P t kl wt φ hx4 (htab.hT.of_arr (by simp [σ4, hArr3']))
          he.hAF he.hAn hP hklP htP hPP' hPF he.hQdiv hD
          (by simp [σ4, f3 hsN (by decide), σ1, σ0, hr.rN]) (by simp [σ4, f3 hsP (by decide), σ1, σ0, hr.rP])
          (by simp [σ4, f3 hsTgt (by decide), σ1, σ0, hr.rTgt]) (by simp [σ4])
          (by simp [σ4, f3 hsQmod (by decide), σ1, σ0, hr.rQmod]) (by simp [σ4, f3 hsQShift (by decide), σ1, σ0, hr.rQSh])
          (fun i => by rw [show σ4.arr 2 i.val = σ.arr 2 i.val by simp [σ4, hArr3']]; exact htab.hWt i)
          (fun i => by rw [show σ4.arr aHsPhi i.val = σ.arr aHsPhi i.val by simp [σ4, hArr3']]; exact hPhi i)
      have hKeepJC : ∀ v ∈ [htSum1, htSum2], v ∉ wr hsJcQC := by decide +kernel
      have rS15 : σ5.reg htSum1 = zenc E.w acc.1 := by rw [hFr5 htSum1 (hKeepJC htSum1 (by simp))]; simp [σ4, rS13]
      have rS25 : σ5.reg htSum2 = zenc E.w acc.2 := by rw [hFr5 htSum2 (hKeepJC htSum2 (by simp))]; simp [σ4, rS23]
      set jc := jcQ (F_hs n) (F_hs n) P (Qmod n) t kl (fun i => (φ i).val) wt
      have d6 := den_asg_eq (E := E) (σ := σ5) (x := htSum1) (e := .bin .add (.r htSum1) (.r hmR1)) (by simp [sf])
        (ev_zadd (ev_zr rS15) (ev_zr hR1)) (zenc_lt _ _)
      set σ6 := σ5.set htSum1 (zenc E.w (acc.1 + jc.1))
      have d7 := den_asg_eq (E := E) (σ := σ6) (x := htSum2) (e := .bin .add (.r htSum2) (.r hmR2)) (by simp [sf])
        (ev_zadd (ev_zr (z := acc.2) (by simp [σ6, rS25])) (ev_zr (z := jc.2) (by simp [σ6, hR2]))) (zenc_lt _ _)
      set σ7 := σ6.set htSum2 (zenc E.w (acc.2 + jc.2))
      have d4 : den E (.ite (.r hmCls) (.r htJ) .skip bClsElse) σ3 =
          (.ok σ7, ecost (.r hmCls) + ecost (.r htJ) + 2 + (ecost (.r htJ) + ecost (.r hmCls) + 2 +
            (ecost (.r htKmod) + 1 + (c5 + (ecost (.bin .add (.r htSum1) (.r hmR1)) + 1 +
              (ecost (.bin .add (.r htSum2) (.r hmR2)) + 1)))))) := by
        rw [den_ite_ge (by simp [sf]) (by simp [sf]) (ev_r' hCls3 hcls_w) (ev_r' rJ3 hjw) hlt1,
            den_ite_ge (by simp [sf]) (by simp [sf]) (ev_r' rJ3 hjw) (ev_r' hCls3 hcls_w) hlt2,
            den_seq d4a (den_seq d5 (den_seq d6 d7))]
      have hd : den E hsEvalOneCandC σ = (.ok σ7, _) := den_seq d0 (den_seq d1 (den_seq d2 (den_seq d3 d4)))
      refine ⟨σ7, _, hd, ?_, by simp [heq, cls, jc, σ7, σ6], by simp [heq, cls, jc, σ7],
        fun y hy => den_frame hsEvalOneCandC σ _ (by rw [hd]) y hy,
        by simp [σ7, σ6, hArr5, σ4, hArr3'], by simp [σ7, σ6, hPos5, σ4, hPos3']⟩
      · unfold hsEvalOneCandCost; simp only [ecost_bin, ecost_r]
        have hsum : (n + 1) * (n * (120 * F_hs n + 200) + 200) + (n + 1) * (120 * F_hs n + 220) =
            (n + 1) * (n * (120 * F_hs n + 200) + 120 * F_hs n + 420) := by ring
        omega

/-- Folding `hsEvalOneCandC` over a duplicate-free list `L` with elements `< Kj` equals
the Finset sum over `L.toFinset.filter (fun l => l < Kj ∧ clsOf l = j)`. -/
private lemma foldl_cand_eq_sum {n : ℕ} (P t j a b : ℕ) (wt : Fin n → ℕ) (φ : Fin n → ZMod (Qmod n))
    (Kj : ℕ) (L : List ℕ) (hnd : L.Nodup) (hlt : ∀ x ∈ L, x < Kj) :
    let clsOf := fun l => classIdx (DClass n P) (ZpowF (F_hs n) n) (fNormF n (F_hs n) (F_hs n) P wt ((a * l + b) % P) φ, 0)
    let jcOf := fun l => jcQ (F_hs n) (F_hs n) P (Qmod n) t ((a * l + b) % P) (fun i => (φ i).val) wt
    L.foldl (fun (acc : ℤ × ℤ) l => if clsOf l = j then (acc.1 + (jcOf l).1, acc.2 + (jcOf l).2) else acc) (0, 0) =
      ∑ l ∈ L.toFinset.filter (fun l => l < Kj ∧ clsOf l = j), jcOf l := by
  intro clsOf jcOf
  induction L using List.reverseRecOn with
  | nil => simp
  | append_singleton xs x ih =>
    rw [List.nodup_append] at hnd
    have hnd_xs : xs.Nodup := hnd.1
    have hx_not : x ∉ xs := fun hx => hnd.2.2 x hx x List.mem_cons_self rfl
    have hlt_xs : ∀ y ∈ xs, y < Kj := fun y hy => hlt y (List.mem_append_left _ hy)
    have hx_lt : x < Kj := hlt x (List.mem_append_right _ List.mem_cons_self)
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil, ih hnd_xs hlt_xs]
    have hfs : (xs ++ [x]).toFinset = insert x xs.toFinset := by
      ext y; simp [List.mem_toFinset, or_comm]
    rw [hfs, Finset.filter_insert]
    have hx_not_f : x ∉ xs.toFinset.filter (fun l => l < Kj ∧ clsOf l = j) := by
      simp [List.mem_toFinset, hx_not]
    by_cases hcls : clsOf x = j
    · rw [if_pos hcls, if_pos ⟨hx_lt, hcls⟩, Finset.sum_insert hx_not_f]
      ext <;> simp [add_comm]
    · rw [if_neg hcls, if_neg (by intro h; exact hcls h.2)]

set_option maxHeartbeats 800000 in
/-- Theorem 3b: `hsClassEvalC` evaluates class `j ≤ DClass n P` and adds `(rawSum.1 / Kj, rawSum.2 / Kj)`
into `(htRaw1, htRaw2)`. -/
theorem hsClassEvalC_den (σ : St) {n P R_m t j a b : ℕ} {wt : Fin n → ℕ} {φ : Fin n → ZMod (Qmod n)}
    (skAll : List (ℕ × List (ℕ × ℕ × ℕ))) (trials : List (Option (ℕ × ℕ))) (rawIn : ℤ × ℤ)
    (he : HsEnv E n P R_m) (htab : HsTabs E n P wt σ) (hr : HsRegs E n P R_m t σ)
    (hjD : j ≤ DClass n P) (haP : a < P) (hbP : b < P) (htP : t < P)
    (rA : σ.reg htA = a) (rB : σ.reg htB = b) (hRegJ : σ.reg htJ = j) (rKj : σ.reg htKj = KClass n P j)
    (rRaw1 : σ.reg htRaw1 = zenc E.w rawIn.1) (rRaw2 : σ.reg htRaw2 = zenc E.w rawIn.2)
    (hPhi : ∀ i : Fin n, σ.arr aHsPhi i.val = (φ i).val)
    (hSkLen : skAll.length = sMaxR3 n + 1)
    (hSkArr : ∀ s (hs : s ≤ sMaxR3 n),
      (skAll.getD s (0, [])).2.length = RsNat n s ∧
      (∀ e ∈ (skAll.getD s (0, [])).2, e.1 ≤ 2 ∧ e.2.1 < P ∧ e.2.2 < Qmod n) ∧
      ∀ idx < RsNat n s,
        let off := ∑ r ∈ range s, RsNat n r
        let e := (skAll.getD s (0, [])).2.getD idx (2, 0, 0)
        σ.arr aHsSkSg (off + idx) = e.1 ∧ σ.arr aHsSkW (off + idx) = e.2.1 ∧ σ.arr aHsSkPh (off + idx) = e.2.2)
    (hTrLen : trials.length = TRecR3 n)
    (hTrArr : ∀ tr < TRecR3 n, match trials.getD tr none with
      | none => σ.arr aHsTrOk tr = 0
      | some (m, c0) =>
        2 ^ LmR3 n < m ∧ m ≤ 2 ^ (LmR3 n + kmR3 n) ∧ c0 < P ∧
        σ.arr aHsTrOk tr = 1 ∧ σ.arr aHsTrM tr = m ∧ σ.arr aHsTrC0 tr = c0) :
    let Kj := KClass n P j
    let clsOf := fun l => classIdx (DClass n P) (ZpowF (F_hs n) n) (fNormF n (F_hs n) (F_hs n) P wt ((a * l + b) % P) φ, 0)
    let jcOf := fun l => jcQ (F_hs n) (F_hs n) P (Qmod n) t ((a * l + b) % P) (fun i => (φ i).val) wt
    let cands : Finset ℕ := if j = 0 then range Kj else hsRecoverClass n P j a b skAll trials
    let rawSum := ∑ l ∈ cands.filter (fun l => l < Kj ∧ clsOf l = j), jcOf l
    let contrib : ℤ × ℤ := (rawSum.1 / (Kj : ℤ), rawSum.2 / (Kj : ℤ))
    ∃ τ c, den E hsClassEvalC σ = (.ok τ, c) ∧ c ≤ hsClassEvalCost n P ∧
      τ.reg htRaw1 = zenc E.w (rawIn.1 + contrib.1) ∧ τ.reg htRaw2 = zenc E.w (rawIn.2 + contrib.2) ∧
      τ.reg fL = F_hs n ∧
      (∀ y, y ∉ wr hsClassEvalC → τ.reg y = σ.reg y) ∧
      (∀ ar, ar ≠ aHsTermP → ar ≠ aHsTermU → ar ≠ aHsTermRe → ar ≠ aHsTermIm →
        ar ≠ aHsFft0Re → ar ≠ aHsFft0Im → ar ≠ aHsFft1Re → ar ≠ aHsFft1Im →
        ar ≠ aHsOutRe → ar ≠ aHsOutIm → ar ≠ aHsHPow → ar ≠ aHsBktRe → ar ≠ aHsBktIm →
        ar ≠ aHsURe → ar ≠ aHsUIm → ar ≠ aHsCand → ar ≠ aHsCandDD → τ.arr ar = σ.arr ar) ∧
      τ.pos = σ.pos := by
  have hP : 0 < P := by have := he.hP2; omega
  have h1w : 1 < 2 ^ E.w := Nat.one_lt_two_pow (by have := he.hw; omega)
  have hPw : P < 2 ^ E.w := he.hPw
  have hjw : j < 2 ^ E.w := by have := he.hDCls_w; omega
  set Kj := KClass n P j
  have hKj_pos : 0 < Kj := lt_min hP (Nat.mul_pos (WBase_pos n) (by positivity))
  have hKjP : Kj ≤ P := min_le_left _ _
  have hKj_w : Kj < 2 ^ E.w := lt_of_le_of_lt hKjP hPw
  have hKj_w2 : Kj < 2 ^ (E.w - 2) :=
    lt_of_le_of_lt (le_trans hKjP (Nat.le_mul_of_pos_right P (by positivity))) he.hP2κ
  let clsOf := fun l => classIdx (DClass n P) (ZpowF (F_hs n) n) (fNormF n (F_hs n) (F_hs n) P wt ((a * l + b) % P) φ, 0)
  let jcOf := fun l => jcQ (F_hs n) (F_hs n) P (Qmod n) t ((a * l + b) % P) (fun i => (φ i).val) wt
  let stepCand : ℤ × ℤ → ℕ → ℤ × ℤ := fun acc l =>
    if clsOf l = j then (acc.1 + (jcOf l).1, acc.2 + (jcOf l).2) else acc
  let cands : Finset ℕ := if j = 0 then range Kj else hsRecoverClass n P j a b skAll trials
  set rawSum := ∑ l ∈ cands.filter (fun l => l < Kj ∧ clsOf l = j), jcOf l
  have hKeepOC : ∀ v ∈ hsPersRegs ++ [htA, htB, htJ, htKj, htRaw1, htRaw2, htL, oL], v ∉ wr hsEvalOneCandC := by decide +kernel
  have hKeepRC : ∀ v ∈ hsPersRegsNoFL ++ [htA, htB, htJ, htKj, htRaw1, htRaw2, htSum1, htSum2], v ∉ wr hsRecoverClassC := by decide +kernel
  -- Zero `htSum1`, `htSum2`
  have d0 := den_asg_eq (E := E) (σ := σ) (x := htSum1) (e := .k 0) (by simp [sf]) (ev_k (by omega)) (by omega)
  set σ0 := σ.set htSum1 0
  have d1 := den_asg_eq (E := E) (σ := σ0) (x := htSum2) (e := .k 0) (by simp [sf]) (ev_k (by omega)) (by omega)
  set σ1 := σ0.set htSum2 0
  have hr1 : HsRegs E n P R_m t σ1 :=
    hr.of_pers (fun v hv => by
      have hne : v ≠ htSum2 ∧ v ≠ htSum1 := by
        rcases (by simpa [hsPersRegs] using hv) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      simp [σ1, σ0, hne.1, hne.2])
  -- Branch on `htJ < 1` (`j = 0` vs `j ≥ 1`)
  let branchCmd : Cm :=
    .ite (.r htJ) (.k 1)
      (.rep htL htKj (.seq (.asg htLval (.r htL)) hsEvalOneCandC))
      (.seq hsRecoverClassC
      (.seq (.asg oN (.r htCandN))
      (.seq (sortDD aHsCand aHsCandDD)
            (.rep htL oL (.seq (.asg htLval (.ld aHsCandDD (.r htL))) hsEvalOneCandC)))))
  have hBranch : ∃ σ2 cB, den E branchCmd σ1 = (.ok σ2, cB) ∧
      cB ≤ hsRecoverClassCost n P + 350 * (hsCandCap n * (Nat.log 2 (hsCandCap n) + 1) + 1) +
        (WBase n + hsCandCap n) * (hsEvalOneCandCost n + 20) + 40 ∧
      σ2.reg htSum1 = zenc E.w rawSum.1 ∧ σ2.reg htSum2 = zenc E.w rawSum.2 ∧
      σ2.reg htKj = Kj ∧ σ2.reg fH = 2 ^ (E.w - 1) ∧ σ2.reg fL = F_hs n ∧
      σ2.reg htRaw1 = zenc E.w rawIn.1 ∧ σ2.reg htRaw2 = zenc E.w rawIn.2 ∧
      (∀ ar, ar ≠ aHsTermP → ar ≠ aHsTermU → ar ≠ aHsTermRe → ar ≠ aHsTermIm →
        ar ≠ aHsFft0Re → ar ≠ aHsFft0Im → ar ≠ aHsFft1Re → ar ≠ aHsFft1Im →
        ar ≠ aHsOutRe → ar ≠ aHsOutIm → ar ≠ aHsHPow → ar ≠ aHsBktRe → ar ≠ aHsBktIm →
        ar ≠ aHsURe → ar ≠ aHsUIm → ar ≠ aHsCand → ar ≠ aHsCandDD → σ2.arr ar = σ.arr ar) ∧
      σ2.pos = σ.pos := by
    by_cases hj0 : j = 0
    · -- Direct scan `l = 0 .. Kj - 1`
      have hKj_W : Kj ≤ WBase n := by
        dsimp only [Kj, KClass]; rw [hj0, pow_zero, mul_one]; exact min_le_right _ _
      let I0 : ℕ → St → Prop := fun k τ =>
        HsRegs E n P R_m t τ ∧
        τ.reg htA = a ∧ τ.reg htB = b ∧ τ.reg htJ = j ∧ τ.reg htKj = Kj ∧
        τ.reg htRaw1 = zenc E.w rawIn.1 ∧ τ.reg htRaw2 = zenc E.w rawIn.2 ∧
        τ.reg htSum1 = zenc E.w ((List.range k).foldl stepCand (0, 0)).1 ∧
        τ.reg htSum2 = zenc E.w ((List.range k).foldl stepCand (0, 0)).2 ∧
        τ.arr = σ.arr ∧ τ.pos = σ.pos
      have rKj1 : σ1.reg htKj = Kj := by simp [σ1, σ0, rKj]
      have hI0 : I0 0 σ1 := ⟨hr1, by simp [σ1, σ0, rA], by simp [σ1, σ0, rB], by simp [σ1, σ0, hRegJ], rKj1,
        by simp [σ1, σ0, rRaw1], by simp [σ1, σ0, rRaw2],
        by simp [σ1, σ0, zenc], by simp [σ1, zenc], rfl, rfl⟩
      obtain ⟨τ2, c2, p2, hc2, hI2⟩ := rep_inv (E := E) (s := .seq (.asg htLval (.r htL)) hsEvalOneCandC)
        (c := htL) (n := htKj) (σ := σ1) (by rw [rKj1]; exact hKj_w) (hsEvalOneCandCost n + 10) I0 hI0 (by
          intro l hl τ ⟨hrτ, rAτ, rBτ, rJτ, rKjτ, rR1τ, rR2τ, rS1τ, rS2τ, hArrτ, hPosτ⟩
          rw [rKj1] at hl
          set τ0 := τ.set htL l
          have q0 := den_asg_eq (E := E) (σ := τ0) (x := htLval) (e := .r htL) (by simp [sf])
            (ev_r' (show τ0.reg htL = l by simp [τ0]) (by omega)) (by omega)
          set τ1 := τ0.set htLval l
          have hr1' : HsRegs E n P R_m t τ1 :=
            hrτ.of_pers (fun v hv => by
              have hne : v ≠ htLval ∧ v ≠ htL := by
                rcases (by simpa [hsPersRegs] using hv) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
              simp [τ1, τ0, hne.1, hne.2])
          have htab1 : HsTabs E n P wt τ1 := htab.of_arrs (by rw [show τ1.arr = σ.arr from hArrτ]) (by rw [show τ1.arr = σ.arr from hArrτ]) (by rw [show τ1.arr = σ.arr from hArrτ]) (by rw [show τ1.arr = σ.arr from hArrτ]) (by rw [show τ1.arr = σ.arr from hArrτ]) (by rw [show τ1.arr = σ.arr from hArrτ]) (by rw [show τ1.arr = σ.arr from hArrτ]) (by rw [show τ1.arr = σ.arr from hArrτ]) (by rw [show τ1.arr = σ.arr from hArrτ])
          obtain ⟨τ2', cOC, q1, hcOC, hS1', hS2', hFrOC, hArrOC, hPosOC⟩ :=
            hsEvalOneCandC_den E τ1 (l := l) ((List.range l).foldl stepCand (0, 0)) he htab1 hr1'
              hjD haP hbP (by omega) htP (by simp [τ1, τ0, rAτ]) (by simp [τ1, τ0, rBτ])
              (by simp [τ1, τ0, rJτ]) (by simp [τ1]) (by simp [τ1, τ0, rS1τ]) (by simp [τ1, τ0, rS2τ])
              (fun i => by rw [show τ1.arr = σ.arr from hArrτ]; exact hPhi i)
          have hstep : (List.range (l + 1)).foldl stepCand (0, 0) = stepCand ((List.range l).foldl stepCand (0, 0)) l := by
            rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
          refine ⟨τ2', _, den_seq q0 q1, by simp only [ecost_r]; omega,
            hr1'.of_pers (fun v hv => hFrOC v (hKeepOC v (List.mem_append_left _ hv))),
            by rw [hFrOC htA (hKeepOC htA (by decide))]; simp [τ1, τ0, rAτ],
            by rw [hFrOC htB (hKeepOC htB (by decide))]; simp [τ1, τ0, rBτ],
            by rw [hFrOC htJ (hKeepOC htJ (by decide))]; simp [τ1, τ0, rJτ],
            by rw [hFrOC htKj (hKeepOC htKj (by decide))]; simp [τ1, τ0, rKjτ],
            by rw [hFrOC htRaw1 (hKeepOC htRaw1 (by decide))]; simp [τ1, τ0, rR1τ],
            by rw [hFrOC htRaw2 (hKeepOC htRaw2 (by decide))]; simp [τ1, τ0, rR2τ],
            by rw [hstep]; exact hS1', by rw [hstep]; exact hS2',
            by rw [hArrOC]; exact hArrτ, by rw [hPosOC]; exact hPosτ⟩)
      rw [rKj1] at p2 hc2 hI2
      set τ3 := τ2.set htL Kj
      have hfold_eq : (List.range Kj).foldl stepCand (0, 0) = rawSum := by
        have h1 := foldl_cand_eq_sum P t j a b wt φ Kj (List.range Kj) List.nodup_range (fun x hx => List.mem_range.mp hx)
        have h2 : (List.range Kj).toFinset = range Kj := by ext x; simp [List.mem_toFinset]
        rw [h2] at h1
        simpa [rawSum, cands, hj0, stepCand, clsOf, jcOf] using h1
      have hite : den E branchCmd σ1 = (.ok τ3, ecost (.r htJ) + ecost (.k 1) + 1 + c2) := by
        rw [den_ite_lt (by simp [sf]) (by simp [sf]) (ev_r' (show σ1.reg htJ = j by simp [σ1, σ0, hRegJ]) hjw) (ev_k h1w) (by omega), p2]
      refine ⟨τ3, _, hite, ?_, by rw [← hfold_eq]; simp [τ3, hI2.2.2.2.2.2.2.2.1],
        by rw [← hfold_eq]; simp [τ3, hI2.2.2.2.2.2.2.2.2.1],
        by simp [τ3, hI2.2.2.2.2.1], by simp [τ3, hI2.1.hx.rH], by simp [τ3, hI2.1.hx.rL],
        by simp [τ3, hI2.2.2.2.2.2.1], by simp [τ3, hI2.2.2.2.2.2.2.1],
        fun ar _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => congrFun (show τ3.arr = σ.arr from hI2.2.2.2.2.2.2.2.2.2.1) ar,
        hI2.2.2.2.2.2.2.2.2.2.2⟩
      · simp only [ecost_r, ecost_k, cc_one]
        have h1 : Kj * (hsEvalOneCandCost n + 10 + 3) ≤ (WBase n + hsCandCap n) * (hsEvalOneCandCost n + 20) :=
          Nat.mul_le_mul (by omega) (by omega)
        omega
    · -- `j ≥ 1`: recover candidates via `hsRecoverClassC`, dedup via `sortDD`, then scan `aHsCandDD`!
      obtain ⟨τ2, cRC, Lraw, pRC, hcRC, hArrRaw, rCN2, hLenRaw, hRawLt, hRawFs, rFL2, hFrRC, hArrRC, hPosRC⟩ :=
        hsRecoverClassC_den E σ1 (j := j) skAll trials he (htab.of_arrs rfl rfl rfl rfl rfl rfl rfl rfl rfl) hr1
          haP hbP (by simp [σ1, σ0, rA]) (by simp [σ1, σ0, rB]) (by simp [σ1, σ0, rKj, Kj])
          hSkLen hSkArr hTrLen hTrArr
      have fRC : ∀ v ∈ hsPersRegsNoFL ++ [htA, htB, htJ, htKj, htRaw1, htRaw2, htSum1, htSum2], τ2.reg v = σ1.reg v :=
        fun v hv => hFrRC v (hKeepRC v hv)
      have hCNw : Lraw.length < 2 ^ E.w := by have := he.hCand_w; omega
      have pON := den_asg_eq (E := E) (σ := τ2) (x := oN) (e := .r htCandN) (by simp [sf]) (ev_r' rCN2 hCNw) hCNw
      set τ3 := τ2.set oN Lraw.length
      have hNw_dd : E.A * (4 * Lraw.length + 4) ≤ 2 ^ (E.w - 1) :=
        le_trans (Nat.mul_le_mul_left _ (by omega)) he.hACand
      obtain ⟨τ4, cDD, pDD, hcDD, ⟨Ldd, hArrDD, rOL4, hPairDD, hMemDD⟩, hRegDD, hArrDD_oth, hPosDD⟩ :=
        sortDD_den (E := E) aHsCand aHsCandDD Lraw τ3 (by decide) he.hA1 (by have := he.hw; omega) hNw_dd
          (ArrL.set hArrRaw _ _) (by simp [τ3])
      have hNdDD : Ldd.Nodup := hPairDD.nodup
      have hDDLt : ∀ x ∈ Ldd, x < Kj := fun x hx => hRawLt x ((hMemDD x).mp hx)
      have hDD_fs : Ldd.toFinset = hsRecoverClass n P j a b skAll trials := by
        rw [← hRawFs]; ext x; simp [List.mem_toFinset, hMemDD x]
      have hLenDD_le : Ldd.length ≤ hsCandCap n := by
        have h1 : Ldd.length = Ldd.toFinset.card := (List.toFinset_card_of_nodup hNdDD).symm
        have h2 : Ldd.toFinset = Lraw.toFinset := by ext x; simp [List.mem_toFinset, hMemDD x]
        rw [h1, h2]; exact (List.toFinset_card_le Lraw).trans hLenRaw
      have hLenDD_w : Ldd.length < 2 ^ E.w := by have := he.hCand_w; omega
      have hKeepDD : ∀ v ∈ hsPersRegsNoFL ++ [htA, htB, htJ, htKj, htRaw1, htRaw2, htSum1, htSum2], v < oW ∨ oL < v := by
        intro v hv
        rcases (by simpa [hsPersRegsNoFL] using hv) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      have fDD : ∀ v ∈ hsPersRegsNoFL ++ [htA, htB, htJ, htKj, htRaw1, htRaw2, htSum1, htSum2], τ4.reg v = σ1.reg v := fun v hv => by
        rw [hRegDD v (hKeepDD v hv)]
        have hne : v ≠ oN := by
          rcases (by simpa [hsPersRegsNoFL] using hv) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
        simp [τ3, hne, fRC v hv]
      have rFL4 : τ4.reg fL = F_hs n := by
        rw [hRegDD fL (by decide)]; simp [τ3, rFL2]
      have hArr4_oth : ∀ ar, ar ≠ aHsTermP → ar ≠ aHsTermU → ar ≠ aHsTermRe → ar ≠ aHsTermIm →
          ar ≠ aHsFft0Re → ar ≠ aHsFft0Im → ar ≠ aHsFft1Re → ar ≠ aHsFft1Im →
          ar ≠ aHsOutRe → ar ≠ aHsOutIm → ar ≠ aHsHPow → ar ≠ aHsBktRe → ar ≠ aHsBktIm →
          ar ≠ aHsURe → ar ≠ aHsUIm → ar ≠ aHsCand → ar ≠ aHsCandDD → τ4.arr ar = σ.arr ar := by
        intro ar h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17
        rw [hArrDD_oth ar h16 h17]
        exact hArrRC ar h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16
      have hr4 : HsRegs E n P R_m t τ4 := hr1.of_pers_noFL rFL4 (fun v hv => fDD v (List.mem_append_left _ hv))
      have htab4 : HsTabs E n P wt τ4 := htab.of_arrs
        (hArr4_oth 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
        (hArr4_oth 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
        (hArr4_oth 10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
        (hArr4_oth aHsE16Re (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
        (hArr4_oth aHsE16Im (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
        (hArr4_oth aHsWJ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
        (hArr4_oth aHsWJP (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
        (hArr4_oth aHsRs (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
        (hArr4_oth aHsSkOff (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
      have hPhi4 : ∀ i : Fin n, τ4.arr aHsPhi i.val = (φ i).val := fun i => by
        rw [congrFun (hArr4_oth aHsPhi (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) i.val]
        exact hPhi i
      -- Scan `Ldd` in `aHsCandDD[0 .. oL - 1]`
      let I1 : ℕ → St → Prop := fun k τ =>
        HsRegs E n P R_m t τ ∧
        τ.reg htA = a ∧ τ.reg htB = b ∧ τ.reg htJ = j ∧ τ.reg htKj = Kj ∧
        τ.reg htRaw1 = zenc E.w rawIn.1 ∧ τ.reg htRaw2 = zenc E.w rawIn.2 ∧
        τ.reg htSum1 = zenc E.w ((Ldd.take k).foldl stepCand (0, 0)).1 ∧
        τ.reg htSum2 = zenc E.w ((Ldd.take k).foldl stepCand (0, 0)).2 ∧
        τ.arr = τ4.arr ∧ τ.pos = σ.pos
      have hI1_0 : I1 0 τ4 := ⟨hr4,
        by rw [fDD htA (by decide)]; simp [σ1, σ0, rA],
        by rw [fDD htB (by decide)]; simp [σ1, σ0, rB],
        by rw [fDD htJ (by decide)]; simp [σ1, σ0, hRegJ],
        by rw [fDD htKj (by decide)]; simp [σ1, σ0, rKj],
        by rw [fDD htRaw1 (by decide)]; simp [σ1, σ0, rRaw1],
        by rw [fDD htRaw2 (by decide)]; simp [σ1, σ0, rRaw2],
        by rw [fDD htSum1 (by decide)]; simp [σ1, σ0, zenc],
        by rw [fDD htSum2 (by decide)]; simp [σ1, zenc],
        rfl, by rw [hPosDD, show τ3.pos = τ2.pos from rfl, hPosRC]; rfl⟩
      obtain ⟨τ5, cScan, pScan, hcScan, hI5⟩ := rep_inv (E := E)
        (s := .seq (.asg htLval (.ld aHsCandDD (.r htL))) hsEvalOneCandC) (c := htL) (n := oL) (σ := τ4)
        (by rw [rOL4]; exact hLenDD_w) (hsEvalOneCandCost n + 15) I1 hI1_0 (by
          intro k hk τ ⟨hrτ, rAτ, rBτ, rJτ, rKjτ, rR1τ, rR2τ, rS1τ, rS2τ, hArrτ, hPosτ⟩
          rw [rOL4] at hk
          set τ0 := τ.set htL k
          have hAk : E.A * (k + 1) ≤ 2 ^ (E.w - 1) := le_trans (Nat.mul_le_mul_left _ (by omega)) he.hACand
          have eL0 : ev E τ0 (.r htL) = k := ev_r' (by simp [τ0]) (by omega)
          set lv := Ldd[k]
          have hlvK : lv < Kj := hDDLt lv (List.getElem_mem hk)
          have hlvArr : τ0.arr aHsCandDD k = lv := by rw [show τ0.arr = τ4.arr from hArrτ]; exact hArrDD k hk
          have q0 := den_asg_eq (E := E) (σ := τ0) (x := htLval) (e := .ld aHsCandDD (.r htL))
            (by simp [sf, eL0, hAk]) (by rw [ev_ld eL0, hlvArr]) (by omega)
          set τ1 := τ0.set htLval lv
          have hr1' : HsRegs E n P R_m t τ1 :=
            hrτ.of_pers (fun v hv => by
              have hne : v ≠ htLval ∧ v ≠ htL := by
                rcases (by simpa [hsPersRegs] using hv) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
              simp [τ1, τ0, hne.1, hne.2])
          have htab1 : HsTabs E n P wt τ1 := htab4.of_arrs (by rw [show τ1.arr = τ4.arr from hArrτ]) (by rw [show τ1.arr = τ4.arr from hArrτ]) (by rw [show τ1.arr = τ4.arr from hArrτ]) (by rw [show τ1.arr = τ4.arr from hArrτ]) (by rw [show τ1.arr = τ4.arr from hArrτ]) (by rw [show τ1.arr = τ4.arr from hArrτ]) (by rw [show τ1.arr = τ4.arr from hArrτ]) (by rw [show τ1.arr = τ4.arr from hArrτ]) (by rw [show τ1.arr = τ4.arr from hArrτ])
          obtain ⟨τ2', cOC, q1, hcOC, hS1', hS2', hFrOC, hArrOC, hPosOC⟩ :=
            hsEvalOneCandC_den E τ1 (l := lv) ((Ldd.take k).foldl stepCand (0, 0)) he htab1 hr1'
              hjD haP hbP (by omega) htP (by simp [τ1, τ0, rAτ]) (by simp [τ1, τ0, rBτ])
              (by simp [τ1, τ0, rJτ]) (by simp [τ1]) (by simp [τ1, τ0, rS1τ]) (by simp [τ1, τ0, rS2τ])
              (fun i => by rw [show τ1.arr = τ4.arr from hArrτ]; exact hPhi4 i)
          have hstep : (Ldd.take (k + 1)).foldl stepCand (0, 0) = stepCand ((Ldd.take k).foldl stepCand (0, 0)) lv := by
            rw [List.take_succ, List.getElem?_eq_getElem hk, Option.toList_some, List.foldl_append, List.foldl_cons, List.foldl_nil]
          refine ⟨τ2', _, den_seq q0 q1, by simp only [ecost_ld, ecost_r]; omega,
            hr1'.of_pers (fun v hv => hFrOC v (hKeepOC v (List.mem_append_left _ hv))),
            by rw [hFrOC htA (hKeepOC htA (by decide))]; simp [τ1, τ0, rAτ],
            by rw [hFrOC htB (hKeepOC htB (by decide))]; simp [τ1, τ0, rBτ],
            by rw [hFrOC htJ (hKeepOC htJ (by decide))]; simp [τ1, τ0, rJτ],
            by rw [hFrOC htKj (hKeepOC htKj (by decide))]; simp [τ1, τ0, rKjτ],
            by rw [hFrOC htRaw1 (hKeepOC htRaw1 (by decide))]; simp [τ1, τ0, rR1τ],
            by rw [hFrOC htRaw2 (hKeepOC htRaw2 (by decide))]; simp [τ1, τ0, rR2τ],
            by rw [hstep]; exact hS1', by rw [hstep]; exact hS2',
            by rw [hArrOC]; exact hArrτ, by rw [hPosOC]; exact hPosτ⟩)
      rw [rOL4] at pScan hcScan hI5
      set τ6 := τ5.set htL Ldd.length
      have hfold_eq : (Ldd.take Ldd.length).foldl stepCand (0, 0) = rawSum := by
        rw [List.take_of_length_le le_rfl]
        have h1 := foldl_cand_eq_sum P t j a b wt φ Kj Ldd hNdDD hDDLt
        rw [hDD_fs] at h1
        simpa [rawSum, cands, hj0, stepCand, clsOf, jcOf] using h1
      have hite : den E branchCmd σ1 = (.ok τ6, ecost (.r htJ) + ecost (.k 1) + 2 +
          (cRC + (ecost (.r htCandN) + 1 + (cDD + cScan)))) := by
        rw [den_ite_ge (by simp [sf]) (by simp [sf]) (ev_r' (show σ1.reg htJ = j by simp [σ1, σ0, hRegJ]) hjw) (ev_k h1w) (by omega),
            den_seq pRC (den_seq pON (den_seq pDD pScan))]
      refine ⟨τ6, _, hite, ?_, by rw [← hfold_eq]; simp [τ6, hI5.2.2.2.2.2.2.2.1],
        by rw [← hfold_eq]; simp [τ6, hI5.2.2.2.2.2.2.2.2.1],
        by simp [τ6, hI5.2.2.2.2.1], by simp [τ6, hI5.1.hx.rH], by simp [τ6, hI5.1.hx.rL],
        by simp [τ6, hI5.2.2.2.2.2.1], by simp [τ6, hI5.2.2.2.2.2.2.1],
        fun ar h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 => by
          rw [show τ6.arr = τ4.arr from hI5.2.2.2.2.2.2.2.2.2.1]
          exact hArr4_oth ar h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17,
        hI5.2.2.2.2.2.2.2.2.2.2⟩
      · simp only [ecost_r, ecost_k, cc_one]
        have h1 : cDD ≤ 350 * (hsCandCap n * (Nat.log 2 (hsCandCap n) + 1) + 1) :=
          le_trans hcDD (Nat.mul_le_mul_left 350 (Nat.add_le_add_right
            (Nat.mul_le_mul hLenRaw (Nat.add_le_add_right (Nat.log_mono_right hLenRaw) 1)) 1))
        have h2 : Ldd.length * (hsEvalOneCandCost n + 15 + 3) ≤ (WBase n + hsCandCap n) * (hsEvalOneCandCost n + 20) :=
          Nat.mul_le_mul (by omega) (by omega)
        omega
  obtain ⟨σ2, cB, hDenB, hcB, rS1_2, rS2_2, rKj2, rH2, rL2, rR1_2, rR2_2, hArr2, hPos2⟩ := hBranch
  -- Bound `|rawSum.1|, |rawSum.2| < 2^(E.w - 2)` for `sdivC` by `Kj`!
  have hraw_bd : |rawSum.1| < 2 ^ (E.w - 2) ∧ |rawSum.2| < 2 ^ (E.w - 2) := by
    have hsub : cands.filter (fun l => l < Kj ∧ clsOf l = j) ⊆ range Kj := by
      intro l hl; exact mem_range.mpr (mem_filter.mp hl).2.1
    have hcard : (cands.filter (fun l => l < Kj ∧ clsOf l = j)).card ≤ P :=
      (card_le_card hsub).trans (by rw [card_range]; exact hKjP)
    have hsum1 : |rawSum.1| ≤ ((cands.filter (fun l => l < Kj ∧ clsOf l = j)).card : ℤ) * 2 ^ (F_hs n + 1) := by
      rw [show rawSum.1 = ∑ l ∈ cands.filter (fun l => l < Kj ∧ clsOf l = j), (jcOf l).1 from Prod.fst_sum]
      calc |∑ l ∈ cands.filter (fun l => l < Kj ∧ clsOf l = j), (jcOf l).1|
          ≤ ∑ l ∈ cands.filter (fun l => l < Kj ∧ clsOf l = j), |(jcOf l).1| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _l ∈ cands.filter (fun l => l < Kj ∧ clsOf l = j), (2 : ℤ) ^ (F_hs n + 1) :=
            sum_le_sum fun l _ => (hs_eval_math_bounds he wt φ t ((a * l + b) % P)).2.2.2.2.1
        _ = _ := by simp
    have hsum2 : |rawSum.2| ≤ ((cands.filter (fun l => l < Kj ∧ clsOf l = j)).card : ℤ) * 2 ^ (F_hs n + 1) := by
      rw [show rawSum.2 = ∑ l ∈ cands.filter (fun l => l < Kj ∧ clsOf l = j), (jcOf l).2 from Prod.snd_sum]
      calc |∑ l ∈ cands.filter (fun l => l < Kj ∧ clsOf l = j), (jcOf l).2|
          ≤ ∑ l ∈ cands.filter (fun l => l < Kj ∧ clsOf l = j), |(jcOf l).2| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _l ∈ cands.filter (fun l => l < Kj ∧ clsOf l = j), (2 : ℤ) ^ (F_hs n + 1) :=
            sum_le_sum fun l _ => (hs_eval_math_bounds he wt φ t ((a * l + b) % P)).2.2.2.2.2
        _ = _ := by simp
    have hcm : ((cands.filter (fun l => l < Kj ∧ clsOf l = j)).card : ℤ) * 2 ^ (F_hs n + 1) ≤ (P : ℤ) * 2 ^ (F_hs n + 1) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
    exact ⟨lt_of_le_of_lt (hsum1.trans hcm) he.hPF2, lt_of_le_of_lt (hsum2.trans hcm) he.hPF2⟩
  obtain ⟨cq1, dQ1, hcq1⟩ := sdivC_den E (by have := he.hw; omega) htQ1 htSum1 htKj fH σ2 rawSum.1 Kj
    rS1_2 rKj2 hKj_pos hKj_w2 rH2 (abs_lt.mp hraw_bd.1).1.le (abs_lt.mp hraw_bd.1).2
  set σ3 := σ2.set htQ1 (zenc E.w (rawSum.1 / (Kj : ℤ)))
  obtain ⟨cq2, dQ2, hcq2⟩ := sdivC_den E (by have := he.hw; omega) htQ2 htSum2 htKj fH σ3 rawSum.2 Kj
    (by simp [σ3, rS2_2]) (by simp [σ3, rKj2]) hKj_pos hKj_w2 (by simp [σ3, rH2])
    (abs_lt.mp hraw_bd.2).1.le (abs_lt.mp hraw_bd.2).2
  set σ4 := σ3.set htQ2 (zenc E.w (rawSum.2 / (Kj : ℤ)))
  have dA1 := den_asg_eq (E := E) (σ := σ4) (x := htRaw1) (e := .bin .add (.r htRaw1) (.r htQ1)) (by simp [sf])
    (ev_zadd (ev_zr (z := rawIn.1) (by simp [σ4, σ3, rR1_2])) (ev_zr (z := rawSum.1 / (Kj : ℤ)) (by simp [σ4, σ3]))) (zenc_lt _ _)
  set σ5 := σ4.set htRaw1 (zenc E.w (rawIn.1 + rawSum.1 / (Kj : ℤ)))
  have dA2 := den_asg_eq (E := E) (σ := σ5) (x := htRaw2) (e := .bin .add (.r htRaw2) (.r htQ2)) (by simp [sf])
    (ev_zadd (ev_zr (z := rawIn.2) (by simp [σ5, σ4, σ3, rR2_2])) (ev_zr (z := rawSum.2 / (Kj : ℤ)) (by simp [σ5, σ4]))) (zenc_lt _ _)
  set σ6 := σ5.set htRaw2 (zenc E.w (rawIn.2 + rawSum.2 / (Kj : ℤ)))
  have hd : den E hsClassEvalC σ = (.ok σ6, _) :=
    den_seq d0 (den_seq d1 (den_seq hDenB (den_seq dQ1 (den_seq dQ2 (den_seq dA1 dA2)))))
  refine ⟨σ6, _, hd, ?_, by simp [σ6, σ5, rawSum, cands, clsOf, jcOf], by simp [σ6, rawSum, cands, clsOf, jcOf], by simp [σ6, σ5, σ4, σ3, rL2],
    fun y hy => den_frame hsClassEvalC σ _ (by rw [hd]) y hy,
    fun ar h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 => by
      exact hArr2 ar h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17, hPos2⟩
  · unfold hsClassEvalCost; simp only [ecost_bin, ecost_r, ecost_k, cc_zero]; omega

set_option maxHeartbeats 1600000 in
include hρ in
/-- Master Pillar A Machine Theorem: `hsChkC` executes `Harmonic.hsEstProg P t wt` bit-for-bit
and tape-position-exact within `hsChkCost n P R_m` steps, storing `φ` in `aHsPhi = 3` and
preserving all Liu5 arrays `100..127` and input/table arrays `2, 9, 10, 130..135`. -/
theorem hsChkC_den (σ : St) {n P R_m t : ℕ} {wt : Fin n → ℕ}
    (he : HsEnv E n P R_m) (htab : HsTabs E n P wt σ) (hr : HsRegs E n P R_m t σ) (htP : t < P) :
    ∃ τ c, den E hsChkC σ = (.ok τ, c) ∧ c ≤ hsChkCost n P R_m ∧
      τ.pos = (runP (hsEstProg (w := E.w) P t wt) ρw σ.pos).2 ∧
      τ.reg hsOk = (if (runP (hsEstProg (w := E.w) P t wt) ρw σ.pos).1.isSome then 1 else 0) ∧
      (∀ φ z, (runP (hsEstProg (w := E.w) P t wt) ρw σ.pos).1 = some (φ, z) →
        (∀ i : Fin n, τ.arr aHsPhi i.val = (φ i).val) ∧
        ∃ A_out : ℤ × ℤ, τ.reg hsA1 = zenc E.w A_out.1 ∧ τ.reg hsA2 = zenc E.w A_out.2 ∧
          z = ((2 : ℝ) ^ n : ℂ) * toC (n + 20) A_out) ∧
      (∀ y, y ∉ wr hsChkC → τ.reg y = σ.reg y) ∧
      (∀ ar, ar ≠ aHsPhi → (ar < 136 ∨ 159 < ar) → τ.arr ar = σ.arr ar) := by
  have hP : 0 < P := by have := he.hP2; omega
  have h1w : 1 < 2 ^ E.w := Nat.one_lt_two_pow (by have := he.hw; omega)
  have h2w : 2 < 2 ^ E.w := lt_of_lt_of_le (by norm_num : 2 < 2 ^ 2) (Nat.pow_le_pow_right (by norm_num) (by have := he.hw; omega))
  have hPw : P < 2 ^ E.w := he.hPw
  have hP2w : 2 ^ bitsFor P < 2 ^ E.w := Nat.pow_lt_pow_right (by norm_num) he.hP2_lt
  have hPm1P2w : 2 ^ bitsFor (P - 1) < 2 ^ E.w := Nat.pow_lt_pow_right (by norm_num) he.hPm1P2_lt
  have hQlt : 2 ^ F_hs n < 2 ^ E.w := Nat.pow_lt_pow_right (by norm_num) (by have := he.hw; omega)
  have hQmod_w : Qmod n < 2 ^ E.w := lt_of_le_of_lt (Nat.le_of_dvd (by positivity) he.hQdiv) hQlt
  have hNw : n < 2 ^ E.w := lt_trans he.hnw Nat.lt_two_pow_self
  have hKeepPhi : ∀ v ∈ hsPersRegs, v ∉ wr hsDrawPhiC := by decide +kernel
  have hKeepSk : ∀ v ∈ hsPersRegs, v ∉ wr hsSketchC := by decide +kernel
  have hKeepU : ∀ v ∈ hsPersRegs ++ [htA, htB], v ∉ wr unifC := by decide +kernel
  have hKeepTr : ∀ v ∈ hsPersRegs ++ [htA, htB], v ∉ wr hsDrawTrialsC := by decide +kernel
  have hKeepCE : ∀ v ∈ hsPersRegsNoFL ++ [htA, htB, htJ, htD1, htPow2], v ∉ wr hsClassEvalC := by decide +kernel
  let bBElse : Cm :=
    .seq (.asg htB (.r sV))
    (.seq hsDrawTrialsC
    (.seq (.asg htRaw1 (.k 0))
    (.seq (.asg htRaw2 (.k 0))
    (.seq (.asg htPow2 (.k 1))
    (.seq (.asg htD1 (.bin .add (.r hsDCls) (.k 1)))
    (.seq (.rep htJ htD1
            (.seq (.asg htTmp (.bin .mul (.r hsWBase) (.r htPow2)))
            (.seq (.ite (.r htTmp) (.r hsP)
                    (.asg htKj (.r htTmp))
                    (.asg htKj (.r hsP)))
            (.seq hsClassEvalC
                  (.asg htPow2 (.bin .mul (.k 2) (.r htPow2)))))))
    (.seq (sdivC hsA1 htRaw1 hsShiftOut fH)
    (.seq (sdivC hsA2 htRaw2 hsShiftOut fH)
          (.asg hsOk (.k 1))))))))))
  let bA0Else : Cm :=
    .seq (.asg htA (.bin .add (.r sV) (.k 1)))
    (.seq (.asg sP (.r hsP2))
    (.seq (.asg sM (.r hsP))
    (.seq (.asg sK (.r hsKa))
    (.seq unifC
          (.ite (.r sF) (.k 1) .skip bBElse)))))
  -- Step 1: `hsOk := 0`
  have d0 := den_asg_eq (E := E) (σ := σ) (x := hsOk) (e := .k 0) (by simp [sf]) (ev_k (by omega)) (by omega)
  set σ0 := σ.set hsOk 0
  have hr0 : HsRegs E n P R_m t σ0 :=
    hr.of_pers (fun v hv => by
      have hne : v ≠ hsOk := by rcases (by simpa [hsPersRegs] using hv) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      simp [σ0, hne])
  -- Step 2: `hsDrawPhiC`
  obtain ⟨σ1, cPhi, d1, hcPhi, hPos1, hPhi1, hFr1, hArr1⟩ :=
    hsDrawPhiC_den E ρw hρ σ0 n (le_trans (Nat.mul_le_mul_left _ (by omega)) he.hAn) hNw hQmod_w he.hρw hr0.rN hr0.rQmod
  rcases hφ : runP (drawPhiQ (w := E.w) n) ρw σ.pos with ⟨φ, q1⟩
  have hpos0 : σ0.pos = σ.pos := rfl
  rw [hpos0, hφ] at hPos1 hPhi1
  have hr1 : HsRegs E n P R_m t σ1 := hr0.of_pers (fun v hv => hFr1 v (hKeepPhi v hv))
  have htab1 : HsTabs E n P wt σ1 := htab.of_arrs
    (hArr1 2 (by decide)) (hArr1 9 (by decide)) (hArr1 10 (by decide))
    (hArr1 aHsE16Re (by decide)) (hArr1 aHsE16Im (by decide))
    (hArr1 aHsWJ (by decide)) (hArr1 aHsWJP (by decide)) (hArr1 aHsRs (by decide)) (hArr1 aHsSkOff (by decide))
  -- Step 3: `hsSketchC`
  have hWJT_w : wJ_tot (F_hs n) n < 2 ^ E.w := lt_of_le_of_lt he.hWle hQlt
  obtain ⟨σ2, cSk, d2, hcSk, hPos2, ⟨hSkLen, hSkSpec⟩, hFr2, hArr2⟩ :=
    hsSketchC_den E ρw hρ σ1 P wt φ (by have := he.hw; omega) he.hnw hP he.hAn he.hASk he.hSkTot_w he.hKa_w
      hWJT_w he.hWJP2_lt he.h2Pw (by have := he.hNQw; have := he.hn; nlinarith) he.hNPw he.hNQw he.hρw
      hr1.rN hr1.rP hr1.rQmod hr1.rWJT hr1.rWJP2 hr1.rKa hr1.rSMax htab1.hWJP htab1.hRs htab1.hWt hPhi1
  rcases hsk : runP (hsSketchProg (w := E.w) P wt φ) ρw q1 with ⟨skAll, q2⟩
  rw [hPos1, hsk] at hPos2 hSkLen hSkSpec
  dsimp only at hPos2 hSkLen hSkSpec
  have hr2 : HsRegs E n P R_m t σ2 := hr1.of_pers (fun v hv => hFr2 v (hKeepSk v hv))
  have htab2 : HsTabs E n P wt σ2 := htab1.of_arrs
    (hArr2 2 (by decide) (by decide) (by decide) (by decide))
    (hArr2 9 (by decide) (by decide) (by decide) (by decide))
    (hArr2 10 (by decide) (by decide) (by decide) (by decide))
    (hArr2 aHsE16Re (by decide) (by decide) (by decide) (by decide))
    (hArr2 aHsE16Im (by decide) (by decide) (by decide) (by decide))
    (hArr2 aHsWJ (by decide) (by decide) (by decide) (by decide))
    (hArr2 aHsWJP (by decide) (by decide) (by decide) (by decide))
    (hArr2 aHsRs (by decide) (by decide) (by decide) (by decide))
    (hArr2 aHsSkOff (by decide) (by decide) (by decide) (by decide))
  have hPhi2 : ∀ i : Fin n, σ2.arr aHsPhi i.val = (φ i).val := fun i => by
    rw [congrFun (hArr2 aHsPhi (by decide) (by decide) (by decide) (by decide)) i.val]; exact hPhi1 i
  have hSkBd_all : ∀ s ≤ sMaxR3 n, ∀ e ∈ (skAll.getD s (0, [])).2, e.1 ≤ 2 ∧ e.2.1 < P ∧ e.2.2 < Qmod n := by
    intro s hs e he_mem
    have hlt_s : s < skAll.length := by omega
    have hget_s : skAll.getD s (0, []) = skAll[s] := by simp [List.getD_eq_getElem?_getD, hlt_s]
    have hmem_pair : skAll[s] ∈ (runP (hsSketchProg (w := E.w) P wt φ) ρw q1).1 := by
      rw [hsk]; exact List.getElem_mem hlt_s
    have hpred := runP_seqL_mem (fun s' => iidDraws (RsNat n s') (drawHarmTerm (w := E.w) (F_hs n) P wt φ s' (KaR3 n))) ρw
      (fun _ l => ∀ e' ∈ l, e'.1 ≤ 2 ∧ e'.2.1 < P ∧ e'.2.2 < Qmod n)
      (fun s' r => runP_iidDraws_mem _ ρw _ (fun r' => runP_drawHarmTerm_bd (F_hs n) P wt φ s' (KaR3 n) hP ρw r') (RsNat n s') r)
      (List.range (sMaxR3 n + 1)) q1 skAll[s] hmem_pair
    rw [hget_s] at he_mem; exact hpred e he_mem
  have hOk2 : σ2.reg hsOk = 0 := by
    rw [hFr2 hsOk (by decide +kernel), hFr1 hsOk (by decide +kernel)]; simp [σ0]
  -- Step 4: Draw `a0 ← unifCapped (P - 1) (bitsFor (P - 1)) (KaR3 n)`
  have d3 := den_asg_eq (E := E) (σ := σ2) (x := sP) (e := .r hsPm1P2) (by simp [sf]) (ev_r' hr2.rPm1P2 hPm1P2w) hPm1P2w
  set σ3 := σ2.set sP (2 ^ bitsFor (P - 1))
  have d4 := den_asg_eq (E := E) (σ := σ3) (x := sM) (e := .bin .sub (.r hsP) (.k 1)) (by simp [sf])
    (ev_sub (ev_r' (by simp [σ3, hr2.rP]) hPw) (ev_k h1w) (by omega) hPw) (by omega)
  set σ4 := σ3.set sM (P - 1)
  have d5 := den_asg_eq (E := E) (σ := σ4) (x := sK) (e := .r hsKa) (by simp [sf])
    (ev_r' (by simp [σ4, σ3, hr2.rKa]) he.hKa_w) he.hKa_w
  set σ5 := σ4.set sK (KaR3 n)
  obtain ⟨σ6, cUa, d6, hcUa, hPos6, hF6, hV6⟩ :=
    unifC_den E ρw hρ σ5 (P - 1) (bitsFor (P - 1)) (KaR3 n) (by simp [σ5, σ4, σ3]) he.hPm1P2_lt
      (by simp [σ5, σ4]) (by omega) (by simp [σ5]) he.hKa_w he.hρw
  have hFr6 := den_frame unifC σ5 σ6 (by rw [d6])
  have hArr6 : σ6.arr = σ2.arr := by rw [den_arr unifC σ5 σ6 (by simp [unifC, unifB, noSto]) (by rw [d6])]; rfl
  have hr6 : HsRegs E n P R_m t σ6 :=
    hr2.of_pers (fun v hv => by
      rw [hFr6 v (hKeepU v (List.mem_append_left _ hv))]
      have hne : v ≠ sK ∧ v ≠ sM ∧ v ≠ sP := by
        rcases (by simpa [hsPersRegs] using hv) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      simp [σ5, σ4, σ3, hne.1, hne.2.1, hne.2.2])
  have hOk6 : σ6.reg hsOk = 0 := by rw [hFr6 hsOk (by decide +kernel)]; simp [σ5, σ4, σ3, hOk2]
  have hpos5 : σ5.pos = q2 := hPos2
  rw [hpos5] at hPos6 hF6 hV6
  rcases ha0 : runP (unifCapped (w := E.w) (P - 1) (bitsFor (P - 1)) (KaR3 n)) ρw q2 with ⟨oa0, q3⟩
  rw [ha0] at hPos6 hF6 hV6
  rcases oa0 with _ | a0
  · -- `oa0 = none`: skip, `hsOk = 0`
    simp only [Option.isSome_none, Bool.false_eq_true, ite_false] at hF6
    have hrun_none : runP (hsEstProg (w := E.w) P t wt) ρw σ.pos = (none, q3) := by
      simp [hsEstProg, runP_bind, hφ, hsk, ha0, runP]
    have d7 : den E (.ite (.r sF) (.k 1) .skip bA0Else) σ6 = (.ok σ6, ecost (.r sF) + ecost (.k 1) + 1 + 0) := by
      rw [den_ite_lt (by simp [sf]) (by simp [sf]) (ev_r' hF6 (by omega)) (ev_k h1w) (by omega)]; simp [den]
    have hd : den E hsChkC σ = (.ok σ6, _) :=
      den_seq d0 (den_seq d1 (den_seq d2 (den_seq d3 (den_seq d4 (den_seq d5 (den_seq d6 d7))))))
    refine ⟨σ6, _, hd, ?_, by rw [hrun_none]; exact hPos6, by rw [hrun_none]; simpa using hOk6,
      fun _ _ h => by rw [hrun_none] at h; simp at h,
      fun y hy => den_frame hsChkC σ _ (by rw [hd]) y hy,
      fun ar hne hrange => by
        rw [hArr6, hArr2 ar (by omega) (by omega) (by omega) (by omega), hArr1 ar hne]; rfl⟩
    · unfold hsChkCost hsSkTotVal; simp only [ecost_bin, ecost_r, ecost_k, cc_zero, cc_one]; omega
  · -- `oa0 = some a0`
    simp only [Option.isSome_some, ite_true] at hF6
    have hV6a : σ6.reg sV = a0 := hV6 a0 rfl
    have ha0_lt : a0 < P - 1 := runP_unifCapped_lt_w (P - 1) (bitsFor (P - 1)) ρw (KaR3 n) q2 a0 (by rw [ha0])
    have haP : a0 + 1 < P := by omega
    have d7a := den_asg_eq (E := E) (σ := σ6) (x := htA) (e := .bin .add (.r sV) (.k 1)) (by simp [sf])
      (ev_add (ev_r' hV6a (by omega)) (ev_k h1w) (by omega)) (by omega)
    set σ7 := σ6.set htA (a0 + 1)
    -- Step 5: Draw `b ← unifCapped P (bitsFor P) (KaR3 n)`
    have d8 := den_asg_eq (E := E) (σ := σ7) (x := sP) (e := .r hsP2) (by simp [sf]) (ev_r' (by simp [σ7, hr6.rP2]) hP2w) hP2w
    set σ8 := σ7.set sP (2 ^ bitsFor P)
    have d9 := den_asg_eq (E := E) (σ := σ8) (x := sM) (e := .r hsP) (by simp [sf]) (ev_r' (by simp [σ8, σ7, hr6.rP]) hPw) hPw
    set σ9 := σ8.set sM P
    have d10 := den_asg_eq (E := E) (σ := σ9) (x := sK) (e := .r hsKa) (by simp [sf]) (ev_r' (by simp [σ9, σ8, σ7, hr6.rKa]) he.hKa_w) he.hKa_w
    set σ10 := σ9.set sK (KaR3 n)
    obtain ⟨σ11, cUb, d11, hcUb, hPos11, hF11, hV11⟩ :=
      unifC_den E ρw hρ σ10 P (bitsFor P) (KaR3 n) (by simp [σ10, σ9, σ8]) he.hP2_lt
        (by simp [σ10, σ9]) hPw (by simp [σ10]) he.hKa_w he.hρw
    have hFr11 := den_frame unifC σ10 σ11 (by rw [d11])
    have hArr11 : σ11.arr = σ2.arr := by rw [den_arr unifC σ10 σ11 (by simp [unifC, unifB, noSto]) (by rw [d11])]; exact hArr6
    have hr11 : HsRegs E n P R_m t σ11 :=
      hr6.of_pers (fun v hv => by
        rw [hFr11 v (hKeepU v (List.mem_append_left _ hv))]
        have hne : v ≠ sK ∧ v ≠ sM ∧ v ≠ sP ∧ v ≠ htA := by
          rcases (by simpa [hsPersRegs] using hv) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
        simp [σ10, σ9, σ8, σ7, hne.1, hne.2.1, hne.2.2.1, hne.2.2.2])
    have rA11 : σ11.reg htA = a0 + 1 := by rw [hFr11 htA (hKeepU htA (by decide))]; simp [σ10, σ9, σ8, σ7]
    have hOk11 : σ11.reg hsOk = 0 := by rw [hFr11 hsOk (by decide +kernel)]; simp [σ10, σ9, σ8, σ7, hOk6]
    have hpos10 : σ10.pos = q3 := hPos6
    rw [hpos10] at hPos11 hF11 hV11
    rcases hb : runP (unifCapped (w := E.w) P (bitsFor P) (KaR3 n)) ρw q3 with ⟨ob, q4⟩
    rw [hb] at hPos11 hF11 hV11
    rcases ob with _ | b
    · -- `ob = none`: skip, `hsOk = 0`
      simp only [Option.isSome_none, Bool.false_eq_true, ite_false] at hF11
      have hrun_none : runP (hsEstProg (w := E.w) P t wt) ρw σ.pos = (none, q4) := by
        simp [hsEstProg, runP_bind, hφ, hsk, ha0, hb, runP]
      have d12 : den E (.ite (.r sF) (.k 1) .skip bBElse) σ11 = (.ok σ11, ecost (.r sF) + ecost (.k 1) + 1 + 0) := by
        rw [den_ite_lt (by simp [sf]) (by simp [sf]) (ev_r' hF11 (by omega)) (ev_k h1w) (by omega)]; simp [den]
      have d7 : den E (.ite (.r sF) (.k 1) .skip bA0Else) σ6 = (.ok σ11,
          ecost (.r sF) + ecost (.k 1) + 2 +
            (ecost (.bin .add (.r sV) (.k 1)) + 1 + (ecost (.r hsP2) + 1 + (ecost (.r hsP) + 1 +
              (ecost (.r hsKa) + 1 + (cUb + (ecost (.r sF) + ecost (.k 1) + 1 + 0))))))) := by
        rw [den_ite_ge (by simp [sf]) (by simp [sf]) (ev_r' hF6 h1w) (ev_k h1w) (by omega),
            den_seq d7a (den_seq d8 (den_seq d9 (den_seq d10 (den_seq d11 d12))))]
      have hd : den E hsChkC σ = (.ok σ11, _) :=
        den_seq d0 (den_seq d1 (den_seq d2 (den_seq d3 (den_seq d4 (den_seq d5 (den_seq d6 d7))))))
      refine ⟨σ11, _, hd, ?_, by rw [hrun_none]; exact hPos11, by rw [hrun_none]; simpa using hOk11,
        fun _ _ h => by rw [hrun_none] at h; simp at h,
        fun y hy => den_frame hsChkC σ _ (by rw [hd]) y hy,
        fun ar hne hrange => by
          rw [hArr11, hArr2 ar (by omega) (by omega) (by omega) (by omega), hArr1 ar hne]; rfl⟩
      · unfold hsChkCost hsSkTotVal; simp only [ecost_bin, ecost_r, ecost_k, cc_zero, cc_one]; omega
    · -- Both `a = a0 + 1` and `b` succeeded!
      simp only [Option.isSome_some, ite_true] at hF11
      have hV11b : σ11.reg sV = b := hV11 b rfl
      have hbP : b < P := runP_unifCapped_lt_w P (bitsFor P) ρw (KaR3 n) q3 b (by rw [hb])
      have d12a := den_asg_eq (E := E) (σ := σ11) (x := htB) (e := .r sV) (by simp [sf]) (ev_r' hV11b (by omega)) (by omega)
      set σ12 := σ11.set htB b
      have hr12 : HsRegs E n P R_m t σ12 :=
        hr11.of_pers (fun v hv => by
          have hne : v ≠ htB := by rcases (by simpa [hsPersRegs] using hv) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
          simp [σ12, hne])
      -- Step 6: `hsDrawTrialsC`
      obtain ⟨σ13, cTr, d13, hcTr, hPos13, ⟨hTrLen, hTrSpec⟩, hFr13, hArr13⟩ :=
        hsDrawTrialsC_den E ρw hρ σ12 he hr12
      rcases htr : runP (iidDraws (TRecR3 n) (drawBucketTrial (w := E.w) n P)) ρw q4 with ⟨trials, q5⟩
      have hpos12 : σ12.pos = q4 := hPos11
      rw [hpos12, htr] at hPos13 hTrLen hTrSpec
      dsimp only at hPos13 hTrLen hTrSpec
      have hr13 : HsRegs E n P R_m t σ13 := hr12.of_pers (fun v hv => hFr13 v (hKeepTr v (List.mem_append_left _ hv)))
      have rA13 : σ13.reg htA = a0 + 1 := by rw [hFr13 htA (hKeepTr htA (by decide))]; simp [σ12, rA11]
      have rB13 : σ13.reg htB = b := by rw [hFr13 htB (hKeepTr htB (by decide))]; simp [σ12]
      have hTrArr13 : ∀ tr < TRecR3 n, match trials.getD tr none with
          | none => σ13.arr aHsTrOk tr = 0
          | some (m, c0) => 2 ^ LmR3 n < m ∧ m ≤ 2 ^ (LmR3 n + kmR3 n) ∧ c0 < P ∧
              σ13.arr aHsTrOk tr = 1 ∧ σ13.arr aHsTrM tr = m ∧ σ13.arr aHsTrC0 tr = c0 := by
        intro tr htr_lt
        have htr_len : tr < trials.length := hTrLen.symm ▸ htr_lt
        have hsp := hTrSpec tr htr_lt
        rcases hget : trials.getD tr none with _ | ⟨m, c0⟩
        · rw [hget] at hsp; exact hsp
        · rw [hget] at hsp
          have hmem_t : some (m, c0) ∈ (runP (iidDraws (TRecR3 n) (drawBucketTrial (w := E.w) n P)) ρw q4).1 := by
            rw [htr]; have : trials.getD tr none = trials[tr]'htr_len := by simp [List.getD_eq_getElem?_getD, htr_len]
            rw [← hget, this]; exact List.getElem_mem htr_len
          have hbd := runP_iidDraws_mem (drawBucketTrial (w := E.w) n P) ρw
            (fun o => ∀ m' c0', o = some (m', c0') → 2 ^ LmR3 n < m' ∧ m' ≤ 2 ^ (LmR3 n + kmR3 n) ∧ c0' < P)
            (fun r m' c0' heq => runP_drawBucketTrial_bounds n P ρw r m' c0' _ (Prod.ext heq rfl))
            (TRecR3 n) q4 (some (m, c0)) hmem_t m c0 rfl
          exact ⟨hbd.1, hbd.2.1, hbd.2.2, hsp.1, hsp.2.1, hsp.2.2⟩
      -- Step 7: Class loop `j = 0 .. DClass n P`
      have d14 := den_asg_eq (E := E) (σ := σ13) (x := htRaw1) (e := .k 0) (by simp [sf]) (ev_k (by omega)) (by omega)
      set σ14 := σ13.set htRaw1 0
      have d15 := den_asg_eq (E := E) (σ := σ14) (x := htRaw2) (e := .k 0) (by simp [sf]) (ev_k (by omega)) (by omega)
      set σ15 := σ14.set htRaw2 0
      have d16 := den_asg_eq (E := E) (σ := σ15) (x := htPow2) (e := .k 1) (by simp [sf]) (ev_k h1w) h1w
      set σ16 := σ15.set htPow2 1
      have d17 := den_asg_eq (E := E) (σ := σ16) (x := htD1) (e := .bin .add (.r hsDCls) (.k 1)) (by simp [sf])
        (ev_add (ev_r' (by simp [σ16, σ15, σ14, hr13.rDCls]) (by have := he.hDCls_w; omega)) (ev_k h1w) he.hDCls_w) he.hDCls_w
      set σ17 := σ16.set htD1 (DClass n P + 1)
      let clsSumFn : ℕ → ℤ × ℤ := fun j =>
        let Kj := KClass n P j
        let clsOf := fun l => classIdx (DClass n P) (ZpowF (F_hs n) n) (fNormF n (F_hs n) (F_hs n) P wt (((a0 + 1) * l + b) % P) φ, 0)
        let jcOf := fun l => jcQ (F_hs n) (F_hs n) P (Qmod n) t (((a0 + 1) * l + b) % P) (fun i => (φ i).val) wt
        let cands : Finset ℕ := if j = 0 then range Kj else hsRecoverClass n P j (a0 + 1) b skAll trials
        let rawSum := ∑ l ∈ cands.filter (fun l => l < Kj ∧ clsOf l = j), jcOf l
        (rawSum.1 / (Kj : ℤ), rawSum.2 / (Kj : ℤ))
      let bJ : Cm :=
        .seq (.asg htTmp (.bin .mul (.r hsWBase) (.r htPow2)))
        (.seq (.ite (.r htTmp) (.r hsP) (.asg htKj (.r htTmp)) (.asg htKj (.r hsP)))
        (.seq hsClassEvalC
              (.asg htPow2 (.bin .mul (.k 2) (.r htPow2)))))
      let IJ : ℕ → St → Prop := fun k τ =>
        let acc := ∑ j ∈ range k, clsSumFn j
        HsRegs E n P R_m t τ ∧
        τ.reg htA = a0 + 1 ∧ τ.reg htB = b ∧ τ.reg htPow2 = 2 ^ k ∧
        τ.reg htRaw1 = zenc E.w acc.1 ∧ τ.reg htRaw2 = zenc E.w acc.2 ∧
        (∀ ar, ar ≠ aHsTermP → ar ≠ aHsTermU → ar ≠ aHsTermRe → ar ≠ aHsTermIm →
          ar ≠ aHsFft0Re → ar ≠ aHsFft0Im → ar ≠ aHsFft1Re → ar ≠ aHsFft1Im →
          ar ≠ aHsOutRe → ar ≠ aHsOutIm → ar ≠ aHsHPow → ar ≠ aHsBktRe → ar ≠ aHsBktIm →
          ar ≠ aHsURe → ar ≠ aHsUIm → ar ≠ aHsCand → ar ≠ aHsCandDD → τ.arr ar = σ13.arr ar) ∧
        τ.pos = q5
      have hr17 : HsRegs E n P R_m t σ17 :=
        hr13.of_pers (fun v hv => by
          have hne : v ≠ htD1 ∧ v ≠ htPow2 ∧ v ≠ htRaw2 ∧ v ≠ htRaw1 := by
            rcases (by simpa [hsPersRegs] using hv) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
          simp [σ17, σ16, σ15, σ14, hne.1, hne.2.1, hne.2.2.1, hne.2.2.2])
      have rD1_17 : σ17.reg htD1 = DClass n P + 1 := by simp [σ17]
      have hIJ0 : IJ 0 σ17 := ⟨hr17, by simp [σ17, σ16, σ15, σ14, rA13], by simp [σ17, σ16, σ15, σ14, rB13],
        by simp [σ17, σ16], by simp [σ17, σ16, σ15, σ14, zenc], by simp [σ17, σ16, σ15, zenc],
        fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => rfl, hPos13⟩
      obtain ⟨σ18, cCls, d18, hcCls, hIJ18⟩ := rep_inv (E := E) (s := bJ) (c := htJ) (n := htD1) (σ := σ17)
        (by rw [rD1_17]; exact he.hDCls_w) (hsClassEvalCost n P + 50) IJ hIJ0 (by
          intro j hj τ ⟨hrτ, rAτ, rBτ, rPowτ, rR1τ, rR2τ, hArrτ, hPosτ⟩
          rw [rD1_17] at hj
          have hjD : j ≤ DClass n P := by omega
          set τ0 := τ.set htJ j
          have hWB_w : WBase n < 2 ^ E.w :=
            lt_of_le_of_lt (Nat.le_mul_of_pos_right _ (by positivity)) he.hWBase_pow
          have h2j1_lt : WBase n * 2 ^ (j + 1) < 2 ^ E.w :=
            lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) (by omega))) he.hWBase_pow
          have h2j_lt : WBase n * 2 ^ j < 2 ^ E.w :=
            lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) (by omega))) he.hWBase_pow
          have hpowj_w : 2 ^ j < 2 ^ E.w := lt_of_le_of_lt (Nat.le_mul_of_pos_left _ (WBase_pos n)) h2j_lt
          have hpowj1_w : 2 ^ (j + 1) < 2 ^ E.w := lt_of_le_of_lt (Nat.le_mul_of_pos_left _ (WBase_pos n)) h2j1_lt
          have p0 := den_asg_eq (E := E) (σ := τ0) (x := htTmp) (e := .bin .mul (.r hsWBase) (.r htPow2)) (by simp [sf])
            (ev_mul (ev_r' (by simp [τ0, hrτ.rWBase]) hWB_w) (ev_r' (by simp [τ0, rPowτ]) hpowj_w) h2j_lt) h2j_lt
          set τ1 := τ0.set htTmp (WBase n * 2 ^ j)
          have hKj_ite : ∃ cMin, den E (.ite (.r htTmp) (.r hsP) (.asg htKj (.r htTmp)) (.asg htKj (.r hsP))) τ1 =
              (.ok (τ1.set htKj (KClass n P j)), cMin) ∧ cMin ≤ 10 := by
            by_cases hlt : WBase n * 2 ^ j < P
            · have hsub := den_asg_eq (E := E) (σ := τ1) (x := htKj) (e := .r htTmp) (by simp [sf]) (ev_r' (by simp [τ1]) h2j_lt) h2j_lt
              have heq : KClass n P j = WBase n * 2 ^ j := by unfold KClass; exact Nat.min_eq_right hlt.le
              have hite : den E (.ite (.r htTmp) (.r hsP) (.asg htKj (.r htTmp)) (.asg htKj (.r hsP))) τ1 =
                  (.ok (τ1.set htKj (KClass n P j)), ecost (.r htTmp) + ecost (.r hsP) + 1 + (ecost (.r htTmp) + 1)) := by
                rw [den_ite_lt (by simp [sf]) (by simp [sf]) (ev_r' (by simp [τ1]) h2j_lt) (ev_r' (by simp [τ1, τ0, hrτ.rP]) hPw) hlt, heq, hsub]
              exact ⟨_, hite, by simp [ecost_r]⟩
            · have hsub := den_asg_eq (E := E) (σ := τ1) (x := htKj) (e := .r hsP) (by simp [sf]) (ev_r' (by simp [τ1, τ0, hrτ.rP]) hPw) hPw
              have heq : KClass n P j = P := by unfold KClass; exact Nat.min_eq_left (by omega)
              have hite : den E (.ite (.r htTmp) (.r hsP) (.asg htKj (.r htTmp)) (.asg htKj (.r hsP))) τ1 =
                  (.ok (τ1.set htKj (KClass n P j)), ecost (.r htTmp) + ecost (.r hsP) + 2 + (ecost (.r hsP) + 1)) := by
                rw [den_ite_ge (by simp [sf]) (by simp [sf]) (ev_r' (by simp [τ1]) h2j_lt) (ev_r' (by simp [τ1, τ0, hrτ.rP]) hPw) hlt, heq, hsub]
              exact ⟨_, hite, by simp [ecost_r]⟩
          obtain ⟨cMin, pMin, hcMin⟩ := hKj_ite
          set τ2 := τ1.set htKj (KClass n P j)
          have hr2' : HsRegs E n P R_m t τ2 :=
            hrτ.of_pers (fun v hv => by
              have hne : v ≠ htKj ∧ v ≠ htTmp ∧ v ≠ htJ := by
                rcases (by simpa [hsPersRegs] using hv) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
              simp [τ2, τ1, τ0, hne.1, hne.2.1, hne.2.2])
          have hArr2_13 : ∀ ar, ar ≠ aHsTermP → ar ≠ aHsTermU → ar ≠ aHsTermRe → ar ≠ aHsTermIm →
              ar ≠ aHsFft0Re → ar ≠ aHsFft0Im → ar ≠ aHsFft1Re → ar ≠ aHsFft1Im →
              ar ≠ aHsOutRe → ar ≠ aHsOutIm → ar ≠ aHsHPow → ar ≠ aHsBktRe → ar ≠ aHsBktIm →
              ar ≠ aHsURe → ar ≠ aHsUIm → ar ≠ aHsCand → ar ≠ aHsCandDD → τ2.arr ar = σ13.arr ar := hArrτ
          have hArr2_2 : ∀ ar, ar ≠ aHsTermP → ar ≠ aHsTermU → ar ≠ aHsTermRe → ar ≠ aHsTermIm →
              ar ≠ aHsFft0Re → ar ≠ aHsFft0Im → ar ≠ aHsFft1Re → ar ≠ aHsFft1Im →
              ar ≠ aHsOutRe → ar ≠ aHsOutIm → ar ≠ aHsHPow → ar ≠ aHsBktRe → ar ≠ aHsBktIm →
              ar ≠ aHsURe → ar ≠ aHsUIm → ar ≠ aHsCand → ar ≠ aHsCandDD →
              ar ≠ aHsTrOk → ar ≠ aHsTrM → ar ≠ aHsTrC0 → τ2.arr ar = σ2.arr ar := by
            intro ar h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20
            rw [hArr2_13 ar h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17, hArr13 ar h18 h19 h20]; exact congrFun hArr11 ar
          have htab2' : HsTabs E n P wt τ2 := htab2.of_arrs
            (hArr2_2 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
            (hArr2_2 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
            (hArr2_2 10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
            (hArr2_2 aHsE16Re (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
            (hArr2_2 aHsE16Im (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
            (hArr2_2 aHsWJ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
            (hArr2_2 aHsWJP (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
            (hArr2_2 aHsRs (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
            (hArr2_2 aHsSkOff (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
          have hPhi2' : ∀ i : Fin n, τ2.arr aHsPhi i.val = (φ i).val := fun i => by
            rw [congrFun (hArr2_2 aHsPhi (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) i.val]
            exact hPhi2 i
          obtain ⟨τ3, cCE, pCE, hcCE, rR1_3, rR2_3, rFL_3, hFrCE, hArrCE, hPosCE⟩ :=
            hsClassEvalC_den E τ2 skAll trials (∑ j' ∈ range j, clsSumFn j') he htab2' hr2'
              hjD haP hbP htP (by simp [τ2, τ1, τ0, rAτ]) (by simp [τ2, τ1, τ0, rBτ]) (by simp [τ2, τ1, τ0]) (by simp [τ2])
              (by simp [τ2, τ1, τ0, rR1τ]) (by simp [τ2, τ1, τ0, rR2τ]) hPhi2' hSkLen
              (fun s hs => ⟨(hSkSpec s hs).2.1, hSkBd_all s hs, fun idx hidx => by
                dsimp only
                rw [congrFun (hArr2_2 aHsSkSg (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) _,
                    congrFun (hArr2_2 aHsSkW (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) _,
                    congrFun (hArr2_2 aHsSkPh (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) _]
                exact (hSkSpec s hs).2.2 idx hidx⟩)
              hTrLen (fun tr htr_lt => by
                have hsp := hTrArr13 tr htr_lt
                have h1 : τ2.arr aHsTrOk tr = σ13.arr aHsTrOk tr := congrFun (hArr2_13 aHsTrOk (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) tr
                have h2 : τ2.arr aHsTrM tr = σ13.arr aHsTrM tr := congrFun (hArr2_13 aHsTrM (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) tr
                have h3 : τ2.arr aHsTrC0 tr = σ13.arr aHsTrC0 tr := congrFun (hArr2_13 aHsTrC0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) tr
                rcases hgt : trials.getD tr none with _ | ⟨m, c0⟩
                · rw [hgt] at hsp; rw [h1]; exact hsp
                · rw [hgt] at hsp; rw [h1, h2, h3]; exact hsp)
          have rPow3 : τ3.reg htPow2 = 2 ^ j := by rw [hFrCE htPow2 (hKeepCE htPow2 (by decide))]; simp [τ2, τ1, τ0, rPowτ]
          have h2pow : 2 * 2 ^ j = 2 ^ (j + 1) := (pow_succ' 2 j).symm
          have pPow := den_asg_eq (E := E) (σ := τ3) (x := htPow2) (e := .bin .mul (.k 2) (.r htPow2)) (by simp [sf])
            (by rw [← h2pow]; exact ev_mul (ev_k h2w) (ev_r' rPow3 hpowj_w) (by omega)) hpowj1_w
          set τ4 := τ3.set htPow2 (2 ^ (j + 1))
          have hsum_step : ∑ j' ∈ range (j + 1), clsSumFn j' = (∑ j' ∈ range j, clsSumFn j') + clsSumFn j :=
            Finset.sum_range_succ _ j
          refine ⟨τ4, _, den_seq p0 (den_seq pMin (den_seq pCE pPow)),
            by simp only [ecost_bin, ecost_r, ecost_k, cc_two]; omega,
            hr2'.of_pers_noFL (by simp [τ4, rFL_3]) (fun v hv => by
              have hne : v ≠ htPow2 := by rcases (by simpa [hsPersRegsNoFL] using hv) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
              rw [show τ4.reg v = τ3.reg v by simp [τ4, hne], hFrCE v (hKeepCE v (List.mem_append_left _ hv))]),
            by rw [show τ4.reg htA = τ3.reg htA by simp [τ4], hFrCE htA (hKeepCE htA (by decide))]; simp [τ2, τ1, τ0, rAτ],
            by rw [show τ4.reg htB = τ3.reg htB by simp [τ4], hFrCE htB (hKeepCE htB (by decide))]; simp [τ2, τ1, τ0, rBτ],
            by simp [τ4],
            by rw [hsum_step]; simpa [τ4, clsSumFn] using rR1_3,
            by rw [hsum_step]; simpa [τ4, clsSumFn] using rR2_3,
            fun ar h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 => by
              rw [show τ4.arr ar = τ3.arr ar from rfl, hArrCE ar h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17]
              exact hArr2_13 ar h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17,
            by rw [show τ4.pos = τ3.pos from rfl, hPosCE]; exact hPosτ⟩)
      rw [rD1_17] at d18 hcCls hIJ18
      set σ19 := σ18.set htJ (DClass n P + 1)
      set A_raw : ℤ × ℤ := ∑ j ∈ range (DClass n P + 1), clsSumFn j
      -- Bound `|A_raw.1|, |A_raw.2| < 2^(E.w - 2)` for final `sdivC` by `2^(F - (n + 20))`!
      have hAraw_bd : |A_raw.1| < 2 ^ (E.w - 2) ∧ |A_raw.2| < 2 ^ (E.w - 2) := by
        have hper : ∀ j ∈ range (DClass n P + 1), |(clsSumFn j).1| ≤ 2 ^ (F_hs n + 1) + 1 ∧ |(clsSumFn j).2| ≤ 2 ^ (F_hs n + 1) + 1 := by
          intro j _
          dsimp only [clsSumFn]
          set Kj := KClass n P j
          have hKj_pos : 0 < Kj := lt_min hP (Nat.mul_pos (WBase_pos n) (by positivity))
          have hKjZ : (0 : ℤ) < (Kj : ℤ) := by exact_mod_cast hKj_pos
          set S := (if j = 0 then range Kj else hsRecoverClass n P j (a0 + 1) b skAll trials).filter
            (fun l => l < Kj ∧ classIdx (DClass n P) (ZpowF (F_hs n) n) (fNormF n (F_hs n) (F_hs n) P wt (((a0 + 1) * l + b) % P) φ, 0) = j)
          have hcard : S.card ≤ Kj := (card_le_card (fun l hl => mem_range.mpr (mem_filter.mp hl).2.1)).trans (by rw [card_range])
          have hs1 : |(∑ l ∈ S, (jcQ (F_hs n) (F_hs n) P (Qmod n) t (((a0 + 1) * l + b) % P) (fun i => (φ i).val) wt).1)| ≤ (Kj : ℤ) * 2 ^ (F_hs n + 1) :=
            (Finset.abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun l _ => (hs_eval_math_bounds he wt φ t (((a0 + 1) * l + b) % P)).2.2.2.2.1).trans
              (by simp only [sum_const, nsmul_eq_mul]; exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)))
          have hs2 : |(∑ l ∈ S, (jcQ (F_hs n) (F_hs n) P (Qmod n) t (((a0 + 1) * l + b) % P) (fun i => (φ i).val) wt).2)| ≤ (Kj : ℤ) * 2 ^ (F_hs n + 1) :=
            (Finset.abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun l _ => (hs_eval_math_bounds he wt φ t (((a0 + 1) * l + b) % P)).2.2.2.2.2).trans
              (by simp only [sum_const, nsmul_eq_mul]; exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)))
          have heq1 : (∑ l ∈ S, jcQ (F_hs n) (F_hs n) P (Qmod n) t (((a0 + 1) * l + b) % P) (fun i => (φ i).val) wt).1 =
              ∑ l ∈ S, (jcQ (F_hs n) (F_hs n) P (Qmod n) t (((a0 + 1) * l + b) % P) (fun i => (φ i).val) wt).1 := Prod.fst_sum
          have heq2 : (∑ l ∈ S, jcQ (F_hs n) (F_hs n) P (Qmod n) t (((a0 + 1) * l + b) % P) (fun i => (φ i).val) wt).2 =
              ∑ l ∈ S, (jcQ (F_hs n) (F_hs n) P (Qmod n) t (((a0 + 1) * l + b) % P) (fun i => (φ i).val) wt).2 := Prod.snd_sum
          rw [heq1, heq2]
          refine ⟨?_, ?_⟩
          · have h1 := abs_ediv_le_add_one (∑ l ∈ S, (jcQ (F_hs n) (F_hs n) P (Qmod n) t (((a0 + 1) * l + b) % P) (fun i => (φ i).val) wt).1) hKjZ
            have h2 : |∑ l ∈ S, (jcQ (F_hs n) (F_hs n) P (Qmod n) t (((a0 + 1) * l + b) % P) (fun i => (φ i).val) wt).1| / (Kj : ℤ) ≤ 2 ^ (F_hs n + 1) :=
              Int.ediv_le_of_le_mul hKjZ (by linarith only [hs1])
            linarith only [h1, h2]
          · have h1 := abs_ediv_le_add_one (∑ l ∈ S, (jcQ (F_hs n) (F_hs n) P (Qmod n) t (((a0 + 1) * l + b) % P) (fun i => (φ i).val) wt).2) hKjZ
            have h2 : |∑ l ∈ S, (jcQ (F_hs n) (F_hs n) P (Qmod n) t (((a0 + 1) * l + b) % P) (fun i => (φ i).val) wt).2| / (Kj : ℤ) ≤ 2 ^ (F_hs n + 1) :=
              Int.ediv_le_of_le_mul hKjZ (by linarith only [hs2])
            linarith only [h1, h2]
        have h1 : |A_raw.1| ≤ ((DClass n P + 1 : ℕ) : ℤ) * (2 ^ (F_hs n + 1) + 1) := by
          rw [show A_raw.1 = ∑ j ∈ range (DClass n P + 1), (clsSumFn j).1 from Prod.fst_sum]
          exact (Finset.abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun j hj => (hper j hj).1).trans (by simp))
        have h2 : |A_raw.2| ≤ ((DClass n P + 1 : ℕ) : ℤ) * (2 ^ (F_hs n + 1) + 1) := by
          rw [show A_raw.2 = ∑ j ∈ range (DClass n P + 1), (clsSumFn j).2 from Prod.snd_sum]
          exact (Finset.abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun j hj => (hper j hj).2).trans (by simp))
        exact ⟨lt_of_le_of_lt h1 he.hRawBd, lt_of_le_of_lt h2 he.hRawBd⟩
      -- Step 8: Final shift `sdivC` by `2^(F_hs n - (n + 20))` and `hsOk := 1`
      have hSh_w2 : 2 ^ (F_hs n - (n + 20)) < 2 ^ (E.w - 2) :=
        lt_of_le_of_lt (Nat.pow_le_pow_right (by norm_num) (Nat.sub_le _ _)) he.hQ2
      obtain ⟨cS1, dS1, hcS1⟩ := sdivC_den E (by have := he.hw; omega) hsA1 htRaw1 hsShiftOut fH σ19 A_raw.1 (2 ^ (F_hs n - (n + 20)))
        (by simp [σ19, A_raw, hIJ18.2.2.2.2.1]) (by simp [σ19, hIJ18.1.rShiftOut]) (by positivity) hSh_w2
        (by simp [σ19, hIJ18.1.hx.rH]) (abs_lt.mp hAraw_bd.1).1.le (abs_lt.mp hAraw_bd.1).2
      set σ20 := σ19.set hsA1 (zenc E.w (A_raw.1 / (2 ^ (F_hs n - (n + 20)) : ℤ)))
      obtain ⟨cS2, dS2, hcS2⟩ := sdivC_den E (by have := he.hw; omega) hsA2 htRaw2 hsShiftOut fH σ20 A_raw.2 (2 ^ (F_hs n - (n + 20)))
        (by simp [σ20, σ19, A_raw, hIJ18.2.2.2.2.2.1]) (by simp [σ20, σ19, hIJ18.1.rShiftOut]) (by positivity) hSh_w2
        (by simp [σ20, σ19, hIJ18.1.hx.rH]) (abs_lt.mp hAraw_bd.2).1.le (abs_lt.mp hAraw_bd.2).2
      set σ21 := σ20.set hsA2 (zenc E.w (A_raw.2 / (2 ^ (F_hs n - (n + 20)) : ℤ)))
      have dOk := den_asg_eq (E := E) (σ := σ21) (x := hsOk) (e := .k 1) (by simp [sf]) (ev_k h1w) h1w
      set σ22 := σ21.set hsOk 1
      have d12 : den E (.ite (.r sF) (.k 1) .skip bBElse) σ11 = (.ok σ22,
          ecost (.r sF) + ecost (.k 1) + 2 +
            (ecost (.r sV) + 1 + (cTr + (ecost (.k 0) + 1 + (ecost (.k 0) + 1 + (ecost (.k 1) + 1 +
              (ecost (.bin .add (.r hsDCls) (.k 1)) + 1 + (cCls + (cS1 + (cS2 + (ecost (.k 1) + 1))))))))))) := by
        rw [den_ite_ge (by simp [sf]) (by simp [sf]) (ev_r' hF11 h1w) (ev_k h1w) (by omega),
            den_seq d12a (den_seq d13 (den_seq d14 (den_seq d15 (den_seq d16 (den_seq d17 (den_seq d18 (den_seq dS1 (den_seq dS2 dOk))))))))]
      have d7 : den E (.ite (.r sF) (.k 1) .skip bA0Else) σ6 = (.ok σ22,
          ecost (.r sF) + ecost (.k 1) + 2 +
            (ecost (.bin .add (.r sV) (.k 1)) + 1 + (ecost (.r hsP2) + 1 + (ecost (.r hsP) + 1 +
              (ecost (.r hsKa) + 1 + (cUb + (ecost (.r sF) + ecost (.k 1) + 2 +
                (ecost (.r sV) + 1 + (cTr + (ecost (.k 0) + 1 + (ecost (.k 0) + 1 + (ecost (.k 1) + 1 +
                  (ecost (.bin .add (.r hsDCls) (.k 1)) + 1 + (cCls + (cS1 + (cS2 + (ecost (.k 1) + 1))))))))))))))))) := by
        rw [den_ite_ge (by simp [sf]) (by simp [sf]) (ev_r' hF6 h1w) (ev_k h1w) (by omega),
            den_seq d7a (den_seq d8 (den_seq d9 (den_seq d10 (den_seq d11 d12))))]
      have hd : den E hsChkC σ = (.ok σ22, _) :=
        den_seq d0 (den_seq d1 (den_seq d2 (den_seq d3 (den_seq d4 (den_seq d5 (den_seq d6 d7))))))
      let A_out : ℤ × ℤ := (A_raw.1 / (2 ^ (F_hs n - (n + 20)) : ℤ), A_raw.2 / (2 ^ (F_hs n - (n + 20)) : ℤ))
      have hAout_eq : hsEstEval P t wt φ (a0 + 1) b skAll trials = A_out := rfl
      have hrun_some : runP (hsEstProg (w := E.w) P t wt) ρw σ.pos =
          (some (φ, ((2 : ℝ) ^ n : ℂ) * toC (n + 20) A_out), q5) := by
        simp only [hsEstProg, runP_bind, hφ, hsk, ha0, hb, htr, runP, hAout_eq]
      refine ⟨σ22, _, hd, ?_, by rw [hrun_some]; exact hIJ18.2.2.2.2.2.2.2,
        by rw [hrun_some]; simp [σ22], ?_,
        fun y hy => den_frame hsChkC σ _ (by rw [hd]) y hy,
        fun ar hne hrange => by
          rw [show σ22.arr ar = σ18.arr ar from rfl,
              hIJ18.2.2.2.2.2.2.1 ar (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
              hArr13 ar (by omega) (by omega) (by omega),
              show σ12.arr ar = σ11.arr ar from rfl,
              hArr11, hArr2 ar (by omega) (by omega) (by omega) (by omega), hArr1 ar hne]; rfl⟩
      · change cSk ≤ hsSkTotVal n * (n * (50 * KaR3 n + 90 * n + 420) + 200) + 30 * (sMaxR3 n + 1) + 20 at hcSk
        have h1 : cCls ≤ (DClass n P + 1) * (hsClassEvalCost n P + 60) + 3 :=
          hcCls.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ (by omega)) 3)
        unfold hsChkCost
        simp only [ecost_bin, ecost_r, ecost_k, cc_zero, cc_one]
        linarith only [hcPhi, hcSk, hcUa, hcUb, hcTr, h1, hcS1, hcS2]
      · intro φ' z hsome
        rw [hrun_some] at hsome
        simp only [Option.some.injEq, Prod.mk.injEq] at hsome
        rcases hsome with ⟨rfl, rfl⟩
        refine ⟨fun i => ?_, A_out, by simp [σ22, σ21, σ20, A_out], by simp [σ22, σ21, A_out], rfl⟩
        rw [show σ22.arr aHsPhi i.val = σ18.arr aHsPhi i.val from rfl,
            congrFun (hIJ18.2.2.2.2.2.2.1 aHsPhi (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) i.val,
            congrFun (hArr13 aHsPhi (by decide) (by decide) (by decide)) i.val,
            show σ12.arr aHsPhi i.val = σ11.arr aHsPhi i.val from rfl,
            congrFun (congrFun hArr11 aHsPhi) i.val]
        exact hPhi2 i

end Machine

end SS.Fast.Impl.HL

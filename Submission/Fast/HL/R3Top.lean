import Submission.Fast.HL.R3Ini
import Submission.Fast.HL.AlPrime
import Submission.Fast.Impl.Vec
import Submission.Fast.Liu5.StageErr
import Submission.Fast.Assembly.Target
import Submission.Fast.HL.BrTop

/-!
# LM08-R3 Complete Word-RAM Main Program (`HL/R3Top.lean`)

Assembles the full Route 3 (`0.48238 = 24119/50000`) main branch `r3MainS`, wiring:
- Pillar A (`HL/HsTop.lean`): Harmonic Sketch Estimator `hsChkC` ↔ `Harmonic.hsEstProg`
- Pillar B (`HL/Liu5Stage.lean`, `HL/Liu5Dec.lean`, `HL/Liu5Mitm.lean`): Liu §5 Oriented Join
  + Factored Checksum Decision `l5DecC aHsPhi` at separate phase modulus `Qmod n` (`dGR3 n`).
- Rate ceiling `r3AC = 4823796 / 10000000 < 24119 / 50000 = 0.48238`.
-/

open Finset BigOSpeedrun.SubsetSum SS.Prob SS.Prob.Prog
open SS.Fast SS.Fast.Det SS.Fast.Harmonic SS.Fast.Liu5 SS.Fast.Numbers SS.Fast.Impl

namespace SS.Fast.Impl.HL

/-! ## 1. Canonical Sorted Dictionaries & Probabilistic Program `r3FullRun` -/

/-- Canonical strictly increasing `List ℕ` for a nonnegative `Finset ℤ`. -/
def r3SortSum (S : Finset ℤ) : List ℕ := (S.image Int.toNat).sort (· ≤ ·)

theorem r3_list_eq_of_strict : ∀ {L1 L2 : List ℕ},
    L1.Pairwise (· < ·) → L2.Pairwise (· < ·) → (∀ x, x ∈ L1 ↔ x ∈ L2) → L1 = L2
  | [], [], _, _, _ => rfl
  | [], y :: _, _, _, h => absurd ((h y).mpr List.mem_cons_self) List.not_mem_nil
  | x :: _, [], _, _, h => absurd ((h x).mp List.mem_cons_self) List.not_mem_nil
  | x :: xs, y :: ys, h1, h2, h => by
    rw [List.pairwise_cons] at h1 h2
    have hxy : x = y := by
      have hx : x ∈ y :: ys := (h x).mp List.mem_cons_self
      have hy : y ∈ x :: xs := (h y).mpr List.mem_cons_self
      rcases List.mem_cons.mp hx with rfl | hx'
      · rfl
      · rcases List.mem_cons.mp hy with rfl | hy'
        · rfl
        · exact absurd (lt_trans (h1.1 y hy') (h2.1 x hx')) (lt_irrefl x)
    subst hxy
    congr 1
    refine r3_list_eq_of_strict h1.2 h2.2 fun z => ?_
    constructor
    · intro hz
      have hne : z ≠ x := ne_of_gt (h1.1 z hz)
      rcases List.mem_cons.mp ((h z).mp (List.mem_cons_of_mem x hz)) with rfl | hz'
      · exact absurd rfl hne
      · exact hz'
    · intro hz
      have hne : z ≠ x := ne_of_gt (h2.1 z hz)
      rcases List.mem_cons.mp ((h z).mpr (List.mem_cons_of_mem x hz)) with rfl | hz'
      · exact absurd rfl hne
      · exact hz'

theorem r3SortSum_props {n : ℕ} (c : ℕ → ℕ) (S : Finset (Fin n)) :
    let w : Fin n → ℤ := fun i => (c i.val : ℤ)
    let L := r3SortSum (sumSet w S)
    L.Pairwise (· < ·) ∧ (∀ x : ℕ, x ∈ L ↔ (x : ℤ) ∈ sumSet w S) := by
  intro w L
  have hle : L.Pairwise (· ≤ ·) := Finset.pairwise_sort _ _
  have hnd : L.Nodup := Finset.sort_nodup _ _
  have hlt : L.Pairwise (· < ·) := by
    rw [List.pairwise_iff_getElem] at hle ⊢
    intro i j hi hj hij
    have h1 := hle i j hi hj hij
    have hne : L[i] ≠ L[j] := fun h => by
      have hfin : (⟨i, hi⟩ : Fin L.length) = ⟨j, hj⟩ := List.nodup_iff_injective_getElem.mp hnd h
      have : i = j := congrArg Fin.val hfin
      omega
    omega
  refine ⟨hlt, fun x => ?_⟩
  rw [show x ∈ L ↔ x ∈ (sumSet w S).image Int.toNat from Finset.mem_sort (· ≤ ·)]
  constructor
  · intro hx
    obtain ⟨z, hz, rfl⟩ := mem_image.mp hx
    obtain ⟨I, hI, rfl⟩ := mem_sumSet.mp hz
    have hnn : (0 : ℤ) ≤ ∑ i ∈ I, w i := sum_nonneg fun i _ => Int.natCast_nonneg _
    rw [Int.toNat_of_nonneg hnn]
    exact mem_sumSet.mpr ⟨I, hI, rfl⟩
  · intro hx
    exact mem_image.mpr ⟨(x : ℤ), hx, Int.toNat_natCast x⟩

/-- Canonical sorted subset-sum dictionary for block `A` of `bpOf n (mBlock cfgR3 n) c`. -/
def r3LA (n : ℕ) (c : ℕ → ℕ) : List ℕ :=
  let w : Fin n → ℤ := fun i => (c i.val : ℤ)
  r3SortSum (sumSet w (bpOf n (mBlock cfgR3 n) w).A)

/-- Canonical sorted subset-sum dictionary for block `B` of `bpOf n (mBlock cfgR3 n) c`. -/
def r3LB (n : ℕ) (c : ℕ → ℕ) : List ℕ :=
  let w : Fin n → ℤ := fun i => (c i.val : ℤ)
  r3SortSum (sumSet w (bpOf n (mBlock cfgR3 n) w).B)

theorem r3LA_props (n : ℕ) (c : ℕ → ℕ) :
    let w : Fin n → ℤ := fun i => (c i.val : ℤ)
    let bp := bpOf n (mBlock cfgR3 n) w
    (r3LA n c).Pairwise (· < ·) ∧
    (∀ x : ℕ, x ∈ r3LA n c ↔ (x : ℤ) ∈ sumSet w bp.A) ∧
    0 < (r3LA n c).length ∧ (r3LA n c).length ≤ 2 ^ mBlock cfgR3 n := by
  intro w bp
  obtain ⟨hlt, hmem⟩ := r3SortSum_props c bp.A
  have h0 : 0 ∈ r3LA n c := (hmem 0).mpr (mem_sumSet.mpr ⟨∅, empty_subset _, by simp⟩)
  have hpos : 0 < (r3LA n c).length := List.length_pos_of_mem h0
  have hlen : (r3LA n c).length = (sumSet w bp.A).card := by
    have h1 : (r3LA n c).length = ((sumSet w bp.A).image Int.toNat).card := Finset.length_sort (· ≤ ·)
    rw [h1]; exact card_image_of_injOn fun x hx y hy hxy => by
      obtain ⟨Ix, _, rfl⟩ := mem_sumSet.mp hx
      obtain ⟨Iy, _, rfl⟩ := mem_sumSet.mp hy
      have hx0 : (0 : ℤ) ≤ ∑ i ∈ Ix, w i := sum_nonneg fun _ _ => Int.natCast_nonneg _
      have hy0 : (0 : ℤ) ≤ ∑ i ∈ Iy, w i := sum_nonneg fun _ _ => Int.natCast_nonneg _
      rw [← Int.toNat_of_nonneg hx0, ← Int.toNat_of_nonneg hy0, hxy]
  have hle : (r3LA n c).length ≤ 2 ^ mBlock cfgR3 n := by
    rw [hlen]
    have hm3 : 3 * mBlock cfgR3 n ≤ n := by unfold mBlock cfgR3; dsimp only; omega
    calc (sumSet w bp.A).card ≤ bp.A.powerset.card := card_image_le
      _ = 2 ^ bp.A.card := card_powerset _
      _ = 2 ^ mBlock cfgR3 n := by rw [(bpOf_props hm3 w).1]
  exact ⟨hlt, hmem, hpos, hle⟩

theorem r3LB_props (n : ℕ) (c : ℕ → ℕ) :
    let w : Fin n → ℤ := fun i => (c i.val : ℤ)
    let bp := bpOf n (mBlock cfgR3 n) w
    (r3LB n c).Pairwise (· < ·) ∧
    (∀ x : ℕ, x ∈ r3LB n c ↔ (x : ℤ) ∈ sumSet w bp.B) ∧
    0 < (r3LB n c).length ∧ (r3LB n c).length ≤ 2 ^ mBlock cfgR3 n := by
  intro w bp
  obtain ⟨hlt, hmem⟩ := r3SortSum_props c bp.B
  have h0 : 0 ∈ r3LB n c := (hmem 0).mpr (mem_sumSet.mpr ⟨∅, empty_subset _, by simp⟩)
  have hpos : 0 < (r3LB n c).length := List.length_pos_of_mem h0
  have hlen : (r3LB n c).length = (sumSet w bp.B).card := by
    have h1 : (r3LB n c).length = ((sumSet w bp.B).image Int.toNat).card := Finset.length_sort (· ≤ ·)
    rw [h1]; exact card_image_of_injOn fun x hx y hy hxy => by
      obtain ⟨Ix, _, rfl⟩ := mem_sumSet.mp hx
      obtain ⟨Iy, _, rfl⟩ := mem_sumSet.mp hy
      have hx0 : (0 : ℤ) ≤ ∑ i ∈ Ix, w i := sum_nonneg fun _ _ => Int.natCast_nonneg _
      have hy0 : (0 : ℤ) ≤ ∑ i ∈ Iy, w i := sum_nonneg fun _ _ => Int.natCast_nonneg _
      rw [← Int.toNat_of_nonneg hx0, ← Int.toNat_of_nonneg hy0, hxy]
  have hle : (r3LB n c).length ≤ 2 ^ mBlock cfgR3 n := by
    rw [hlen]
    have hm3 : 3 * mBlock cfgR3 n ≤ n := by unfold mBlock cfgR3; dsimp only; omega
    calc (sumSet w bp.B).card ≤ bp.B.powerset.card := card_image_le
      _ = 2 ^ bp.B.card := card_powerset _
      _ = 2 ^ mBlock cfgR3 n := by rw [(bpOf_props hm3 w).2.1]
  exact ⟨hlt, hmem, hpos, hle⟩

/-- Natural tie-broken weights `c_i = (n * 30n + 1) * a_i + u_i` for `i < n`. -/
def r3cN {n : ℕ} (aN : ℕ → ℕ) (u : Fin n → Fin (r3Nv n + 1)) (i : ℕ) : ℕ :=
  if h : i < n then (n * r3Nv n + 1) * aN i + (u ⟨i, h⟩).val else 0

theorem r3cN_eq_cOf {n : ℕ} (aN : ℕ → ℕ) (u : Fin n → Fin (r3Nv n + 1)) :
    (fun i : Fin n => (r3cN aN u i.val : ℤ)) = cOf (r3Nv n) (fun i : Fin n => (aN i.val : ℤ)) u := by
  funext i; simp only [r3cN, i.isLt, ↓reduceDIte, cOf, Cw]; push_cast; ring

theorem r3Tgt_eq_tOf (n t j : ℕ) :
    (((n * r3Nv n + 1) * t + j : ℕ) : ℤ) = tOf n (r3Nv n) (t : ℤ) j := by
  simp only [tOf, Cw]; push_cast; ring

/-- One `LM08-R3` target program: Pillar A harmonic sketch `hsEstProg`, Pillar B Liu §5 stage
`l5StageProg`, and factored decision `l5DecR n (Qmod n)`. -/
noncomputable def r3Trun {w n : ℕ} (aN : ℕ → ℕ) (t : ℕ) (u : Fin n → Fin (r3Nv n + 1))
    (P : ℕ) [NeZero P] (j : ℕ) : Prog (BitVec w) Bool :=
  let cNat := r3cN aN u
  let cZ : Fin n → ℤ := fun i => (cNat i.val : ℤ)
  let wt : Fin n → ℕ := fun i => cNat i.val
  let m := mBlock cfgR3 n
  let bp := bpOf n m cZ
  let blkM := bpMIdx n m cZ
  let W := ∑ k ∈ range n, cNat k
  let Tgt := (n * r3Nv n + 1) * t + j
  l5TargetRun
    (hsEstProg (w := w) P (Tgt % P) wt)
    (l5StageProg (w := w) P m (n ^ 2) (l5ScheduleR3 n (sumSet cZ bp.M).card)
      (l5EvalR3 n blkM W Tgt P (capR3 n) cNat (r3LA n cNat) (r3LB n cNat)))
    id
    (l5DecR n (Qmod n) cZ bp)

/-- Complete probabilistic algorithm for `LM08-R3` (`0.48238`), matching `r3MainS` bit-for-bit. -/
noncomputable def r3FullRun {w n : ℕ} (aN : ℕ → ℕ) (t : ℕ) : Prog (BitVec w) Bool :=
  letI := Classical.propDecidable (l5HighDef (fun i : Fin n => (aN i.val : ℤ)))
  letI := Classical.propDecidable (∃ S : Finset (Fin n), ∑ i ∈ S, aN i.val = t)
  if l5HighDef (fun i : Fin n => (aN i.val : ℤ)) then
    ret (decide (∃ S : Finset (Fin n), ∑ i ∈ S, aN i.val = t))
  else
    Prog.bind (drawVec (w := w) (r3Nv n) (r3Lv n) (r3Kv n) n) fun ou =>
      ou.elim (ret false) fun u =>
        Prog.bind (primeDraw (w := w) (r3L0 n) (r3k0 n) (r3K0 n)) fun optP =>
          optP.elim (ret false) fun P =>
            if hP : P = 0 then ret false else
              haveI : NeZero P := ⟨hP⟩
              allRun (r3Nv n) n (r3Trun aN t u P)

/-! ## 2. Machine Program Definitions & Disjointness Lemmas -/

scoped notation "r3TgJ" => (1707 : ℕ)
scoped notation "r3TpJ" => (1800 : ℕ)
scoped notation "r3TpN" => (1801 : ℕ)
scoped notation "r3TpV" => (1802 : ℕ)
scoped notation "r3TpP" => (1811 : ℕ)

/-- Load persistent Liu §5 and `hsP` registers at start of `r3SuCode`. -/
def r3SuLoadC : Cm :=
  .seq (.asg l5N (.r 2000))
  (.seq (.asg l5m (.r 1904))
  (.seq (.asg l5f (.r 1905))
  (.seq (.asg l5P (.r r3TpP))
  (.seq (.asg l5Ka (.r 1906))
  (.seq (.asg l5LcP (.r 2000))
  (.seq (.asg l5Cap (.r 1901))
  (.seq (.asg l5LogCap (.r 1902))
  (.seq (.asg l5LogExt (.r 1903))
        (.asg hsP (.r r3TpP))))))))))

/-- Compute per-prime Pillar A registers (`hsP2`, `hsPm1P2`, `hsDCls`, `hsRPh`) in `O(n)` steps. -/
def r3SuHsC : Cm :=
  .seq (.asg hmT1 (.bin .sub (.r hsP) (.k 1)))
  (.seq (hsLog2C hmT1 hmOut hmI hsN)
  (.seq (.asg hsP2 (.bin .shl (.k 1) (.bin .add (.r hmOut) (.k 1))))
  (.seq (.asg hmT1 (.bin .sub (.r hsP) (.k 2)))
  (.seq (hsLog2C hmT1 hmOut hmI hsN)
  (.seq (.asg hsPm1P2 (.bin .shl (.k 1) (.bin .add (.r hmOut) (.k 1))))
  (.seq (.ite (.r hsWBase) (.r hsP)
          (.seq (.asg hmT1 (.bin .div (.bin .sub (.r hsP) (.k 1)) (.r hsWBase)))
          (.seq (hsLog2C hmT1 hmOut hmI hsN)
                (.asg hsDCls (.bin .add (.r hmOut) (.k 1)))))
          (.asg hsDCls (.k 0)))
  (.seq (hsLog2C hsP hmOut hmI hsN)
        (.asg hsRPh (.bin .add (.r hmOut) (.k 2))))))))))

/-- Fill body for `aL5W[i] = c_i` and `arr 2[i] = c_i % P`. -/
def r3SuFillC : Cm :=
  .seq (.asg l5U (.bin .add (.bin .mul (.r 1910) (.ld 2200 (.r l5I))) (.ld 2206 (.r l5I))))
  (.seq (.sto aL5W (.r l5I) (.r l5U))
        (.sto 2 (.r l5I) (.bin .rem (.r l5U) (.r l5P))))

/-- Per-`(u, P)` setup routine. -/
def r3SuCode : Cm :=
  .seq r3SuLoadC (.seq r3SuHsC (.seq (.rep l5I l5N r3SuFillC) l5SetupDictC))

/-- Per-target prologue: computes `l5Tgt`, `hsTgt = l5Tgt % P`, restores `fF, fQ, fL` and `l5P`. -/
def r3TgInitC : Cm :=
  .seq (.asg l5Tgt (.bin .add (.r 1900) (.r r3TgJ)))
  (.seq (.asg hsTgt (.bin .rem (.r l5Tgt) (.r hsP)))
  (.seq (.asg fF (.r 1712))
  (.seq (.asg fQ (.r 1713))
  (.seq (.asg fL (.r 1714))
        (.asg l5P (.r hsP))))))

/-- Load `l5P := hsQmod`, `dG := dGR3 n`, `dA1 := hsA1`, `dA2 := hsA2` for `l5DecC aHsPhi`. -/
def r3DecPrepC : Cm :=
  .seq (.asg l5P (.r hsQmod))
  (.seq (.asg dG (.r 1715))
  (.seq (.asg dA1 (.r hsA1))
        (.asg dA2 (.r hsA2))))

/-- Per-target verdict step: sets `dO = 0`, and if `hsOk = 1` runs `l5DecC aHsPhi` at modulus `Qmod n`
and restores `l5P := hsP`. -/
def r3TgDecC : Cm :=
  .seq (.asg dO (.k 0))
       (.ite (.r hsOk) (.k 1) .skip
         (.ite (.k 1) (.r hsOk) .skip
           (.seq r3DecPrepC
           (.seq (l5DecC aHsPhi)
                 (.asg l5P (.r hsP))))))

/-- Complete per-target routine: `r3TgInitC ; hsChkC ; l5StageC ; r3TgDecC`. -/
def r3TgC : Cm :=
  .seq r3TgInitC (.seq hsChkC (.seq l5StageC r3TgDecC))

/-- Loop over all `n * 30n + 1` targets, ORing `dO` into `r3TpV`. -/
def r3AllC : Cm :=
  .seq (.asg r3TpV (.k 0))
       (.rep r3TpJ r3TpN
         (.seq (.asg r3TgJ (.r r3TpJ))
         (.seq r3TgC
               (.asg r3TpV (.bin .or (.r r3TpV) (.r dO))))))

/-- Load `primeC` parameters from `1807..1810`. -/
def r3BlkLoadC : Cm :=
  .seq (.asg aqA (.r 1807))
  (.seq (.asg aqB (.r 1808))
  (.seq (.asg aqR (.r 1809))
        (.asg aqK (.r 1810))))

/-- Post-`vecCode` compiled block: draw prime `P`, run `r3SuCode`, run `r3AllC`, halt with verdict. -/
def r3BlkC : Cm :=
  .seq (.seq r3BlkLoadC primeC)
       (.ite (.r aqF) (.k 1) (.halt false)
         (.seq (.asg r3TpP (.r aqV))
         (.seq r3SuCode
         (.seq r3AllC
               (.ite (.r r3TpV) (.k 1) (.halt false) (.halt true))))))

/-- Move `vecCode` constants from `1803..1806` into `uM, uL, uK, vN`. -/
def r3TvSet : Stmt :=
  .seq (mov uM 1803) (.seq (mov uL 1804) (.seq (mov uK 1805) (mov vN 1806)))

/-- Complete Route 3 (`0.48238`) main branch statement. -/
def r3MainS : Stmt :=
  .seq (comp r3IniC)
  (.seq (comp l5MitmC)
  (.seq r3TvSet
  (.seq (vecCode 2206)
        (.ite uOK 1 (.halt false) (comp r3BlkC)))))

-- Well-formedness checks (`wfcB 2300` / `wfsB 2300`)
theorem r3SuLoadC_wfB : wfcB 2300 r3SuLoadC = true := by decide +kernel
theorem r3SuHsC_wfB : wfcB 2300 r3SuHsC = true := by decide +kernel
theorem r3SuFillC_wfB : wfcB 2300 (.rep l5I l5N r3SuFillC) = true := by decide +kernel
theorem r3SuCode_wfB : wfcB 2300 r3SuCode = true := by
  rw [r3SuCode, wfcB, r3SuLoadC_wfB, wfcB, r3SuHsC_wfB, wfcB, r3SuFillC_wfB, l5SetupDictC_wfB]; rfl
theorem r3TgInitC_wfB : wfcB 2300 r3TgInitC = true := by decide +kernel
theorem r3DecPrepC_wfB : wfcB 2300 r3DecPrepC = true := by decide +kernel
theorem r3DecC_wfB : wfcB 2300 (l5DecC aHsPhi) = true := l5DecC_wfB aHsPhi (by decide)
theorem r3TgDecC_wfB : wfcB 2300 r3TgDecC = true := by
  simp [r3TgDecC, wfcB, wfeB, r3DecPrepC_wfB, r3DecC_wfB]; decide
theorem r3PrimeC_wfB : wfcB 2300 primeC = true := by decide +kernel
theorem r3TvSet_wfB : wfsB 2300 r3TvSet = true := by decide +kernel
theorem r3VecCode_wfB : wfsB 2300 (vecCode 2206) = true := by decide +kernel

/-- Registers preserved across `l5MitmC` (Case 2), `vecCode`, `primeC`. -/
def r3IniKeepRegs : List ℕ :=
  [0, 1, 510, 511, 512, 513,
   hsN, hsF, hsQ2F, hsQmod, hsQShift, hsEpsD, hsTwopi, hsWJT, hsWJP2, hsZpow,
   hsSMax, hsKa, hsTRec, hsMTay, hsLmP2, hsLmKmP2, hsRm, hsKpr, hsFftK, hsFftN,
   hsWBase, hsShiftOut, hsDGR3, hsSkTot,
   1712, 1713, 1714, 1715, 1801, 1803, 1804, 1805, 1806,
   1807, 1808, 1809, 1810, 1900, 1901, 1902, 1903, 1904, 1905, 1906, 1907, 1910, 2000, 2005]

/-- Core registers stored inside `R3Pre` (excluding loop/index regs `1707, 1800, 1801, 1802`). -/
def r3PreCoreRegs : List ℕ :=
  [512, hsN, hsF, hsQ2F, hsQmod, hsQShift, hsEpsD, hsTwopi, hsWJT, hsWJP2, hsZpow,
   hsSMax, hsKa, hsTRec, hsMTay, hsLmP2, hsLmKmP2, hsRm, hsKpr, hsFftK, hsFftN,
   hsWBase, hsShiftOut, hsDGR3, hsP, hsP2, hsPm1P2, hsDCls, hsRPh, hsSkTot,
   1400, 1401, 1402, 1403, 1404, 1405, 1406, 1407, 1408, 1409, 1410, 1411, 1412, 1413, 1414, 1415,
   1419, 1421, 1712, 1713, 1714, 1715, 1900]

/-- All registers preserved across every target step `r3TgC`. -/
def r3PreRegs : List ℕ := r3PreCoreRegs ++ [1707, 1800, 1801, 1802]

/-- Arrays preserved across every target step `r3TgC`. -/
def r3PreArrs : List ℕ :=
  [2, 9, 10, 100, 104, 105, 106, aHsE16Re, aHsE16Im, aHsWJ, aHsWJP, aHsRs, aHsSkOff]

-- Fast kernel disjointness checks
theorem r3Mitm_pres_ini : (wr l5MitmC).all (fun y => decide (y ∉ r3IniKeepRegs)) = true := by decide +kernel
theorem r3Prime_pres_ini : (wr primeC).all (fun y => decide (y ∉ r3IniKeepRegs)) = true := by decide +kernel
theorem r3SuHs_pres :
    (wr r3SuHsC).all (fun y => decide (y ∉ [512, hsN, hsF, hsQ2F, hsQmod, hsQShift, hsEpsD, hsTwopi,
      hsWJT, hsWJP2, hsZpow, hsSMax, hsKa, hsTRec, hsMTay, hsLmP2, hsLmKmP2, hsRm, hsKpr, hsFftK,
      hsFftN, hsWBase, hsShiftOut, hsDGR3, hsP, hsSkTot, 1400, 1401, 1402, 1403, 1404, 1405, 1406,
      1419, 1421, 1712, 1713, 1714, 1715, 1801, 1900, 1910])) = true := by decide +kernel
theorem r3SetupDict_pres_pre :
    (wr l5SetupDictC).all (fun y => decide (y ∉ [512, hsN, hsF, hsQ2F, hsQmod, hsQShift, hsEpsD, hsTwopi,
      hsWJT, hsWJP2, hsZpow, hsSMax, hsKa, hsTRec, hsMTay, hsLmP2, hsLmKmP2, hsRm, hsKpr, hsFftK,
      hsFftN, hsWBase, hsShiftOut, hsDGR3, hsP, hsP2, hsPm1P2, hsDCls, hsRPh, hsSkTot,
      1400, 1401, 1402, 1403, 1404, 1405, 1406, 1419, 1421, 1712, 1713, 1714, 1715, 1801, 1900])) = true := by decide +kernel
theorem r3TgInit_pres_regs : (wr r3TgInitC).all (fun y => decide (y ∉ r3PreRegs ∨ y = l5P)) = true := by decide +kernel
theorem r3HsChk_pres_regs : (wr hsChkC).all (fun y => decide (y ∉ r3PreRegs ∧ y ≠ l5Tgt)) = true := by decide +kernel
theorem r3Stage_pres_regs :
    (wr l5StageC).all (fun y => decide (y ∉ r3PreRegs ∧ y ≠ hsOk ∧ y ≠ hsA1 ∧ y ≠ hsA2)) = true := by decide +kernel
/-- Array-write set of a `Cm` program (self-contained, avoids importing dead R2 `ChkPre`). -/
def r3Sa : Cm → List ℕ
  | .sto a _ _ => [a]
  | .seq s t => r3Sa s ++ r3Sa t
  | .ite _ _ s t => r3Sa s ++ r3Sa t
  | .rep _ _ s => r3Sa s
  | _ => []

private theorem r3_repD_arrF (f : St → R × ℕ) (c : ℕ) (l : List ℕ)
    (hf : ∀ σ σ', (f σ).1 = .ok σ' → ∀ a, a ∉ l → σ'.arr a = σ.arr a) :
    ∀ r k σ σ', (repD f c r k σ).1 = .ok σ' → ∀ a, a ∉ l → σ'.arr a = σ.arr a
  | 0, _, _, _, h => by simp only [repD, R.ok.injEq] at h; intro a _; rw [← h]; rfl
  | r + 1, k, σ, σ', h => by
    simp only [repD] at h
    split at h
    · rename_i σ1 c1 hfe
      intro a ha
      rw [r3_repD_arrF f c l hf r (k + 1) σ1 σ' h a ha, hf _ _ (by rw [hfe]) a ha]; rfl
    · simp at h
    · simp at h

private theorem r3_den_arrF (E : Env) :
    ∀ (s : Cm) (σ σ' : St), (den E s σ).1 = .ok σ' → ∀ a, a ∉ r3Sa s → σ'.arr a = σ.arr a
  | .asg _ _, _, _, h, _, _ => by
    simp only [den] at h; split_ifs at h; simp only [R.ok.injEq] at h; subst h; rfl
  | .sto b _ _, _, _, h, a, ha => by
    simp only [den] at h; split_ifs at h; simp only [R.ok.injEq] at h; subst h
    simp only [r3Sa, List.mem_singleton] at ha; funext k; simp [ha]
  | .rnd _, _, _, h, _, _ => by simp only [den, R.ok.injEq] at h; subst h; rfl
  | .seq s t, σ, σ', h, a, ha => by
    simp only [r3Sa, List.mem_append, not_or] at ha; simp only [den] at h
    split at h
    · rename_i σ1 c1 hs
      rw [r3_den_arrF E t σ1 σ' h a ha.2, r3_den_arrF E s σ σ1 (by rw [hs]) a ha.1]
    · rename_i r hr; exact (hr σ' (den E s σ).2 (Prod.ext h rfl)).elim
  | .ite _ _ s t, σ, σ', h, a, ha => by
    simp only [r3Sa, List.mem_append, not_or] at ha; simp only [den] at h; split_ifs at h
    · exact r3_den_arrF E s σ σ' h a ha.1
    · exact r3_den_arrF E t σ σ' h a ha.2
  | .rep c _ s, _, _, h, a, ha => by
    simp only [r3Sa] at ha; simp only [den] at h; split_ifs at h
    exact r3_repD_arrF (den E s) c (r3Sa s) (fun σ σ' h' => r3_den_arrF E s σ σ' h') _ _ _ _ h a ha
  | .halt _, _, _, h, _, _ => by simp [den] at h
  | .skip, _, _, h, _, _ => by simp only [den, R.ok.injEq] at h; rw [h]

theorem r3Stage_pres_arrs :
    (r3Sa l5StageC).all (fun a => decide (a ∉ r3PreArrs ∧ a ≠ aHsPhi)) = true := by decide +kernel
theorem r3TgDec_pres_regs : (wr r3TgDecC).all (fun y => decide (y ∉ r3PreRegs ∨ y = l5P)) = true := by decide +kernel
theorem r3Dec_pres_regs : (wr (l5DecC aHsPhi)).all (fun y => decide (y ∉ r3PreRegs)) = true := by decide +kernel

private theorem r3_nwr_of_all {s : Cm} {L : List ℕ}
    (h : (wr s).all (fun y => decide (y ∉ L)) = true) {r : ℕ} (hr : r ∈ L) : r ∉ wr s := fun hm =>
  (of_decide_eq_true (List.all_eq_true.mp h r hm)) hr

private theorem r3HsChk_nwr_pre {r : ℕ} (hr : r ∈ r3PreRegs) : r ∉ wr hsChkC := fun hm =>
  (of_decide_eq_true (List.all_eq_true.mp r3HsChk_pres_regs r hm)).1 hr

private theorem r3HsChk_nwr_tgt : l5Tgt ∉ wr hsChkC := fun hm =>
  (of_decide_eq_true (List.all_eq_true.mp r3HsChk_pres_regs l5Tgt hm)).2 rfl

private theorem r3TgC_nwr_pre_ne_l5P {r : ℕ} (hr : r ∈ r3PreRegs) (hne : r ≠ l5P) : r ∉ wr r3TgC := by
  simp only [r3TgC, wr, List.mem_append, not_or]
  refine ⟨fun hm => ?_, r3HsChk_nwr_pre hr,
    fun hm => (of_decide_eq_true (List.all_eq_true.mp r3Stage_pres_regs r hm)).1 hr,
    fun hm => ?_⟩
  · rcases of_decide_eq_true (List.all_eq_true.mp r3TgInit_pres_regs r hm) with h | h
    · exact h hr
    · exact hne h
  · rcases of_decide_eq_true (List.all_eq_true.mp r3TgDec_pres_regs r hm) with h | h
    · exact h hr
    · exact hne h

theorem r3BlkC_wfB : wfcB 2300 r3BlkC = true := by
  have htg : wfcB 2300 r3TgC = true := by
    simp [r3TgC, wfcB, r3TgInitC_wfB, hsChkC_wfB, l5StageC_wfB, r3TgDecC_wfB]
  have h1800 : r3TpJ ∉ wr r3TgC := r3TgC_nwr_pre_ne_l5P (by decide) (by decide)
  have h1801 : r3TpN ∉ wr r3TgC := r3TgC_nwr_pre_ne_l5P (by decide) (by decide)
  have hall : wfcB 2300 r3AllC = true := by
    simp only [r3AllC, wfcB, wfeB, wr, List.mem_append, htg, Bool.and_true, Bool.true_and,
      Bool.and_eq_true, decide_eq_true_eq, h1800, h1801]
    decide
  have hld : wfcB 2300 r3BlkLoadC = true := by decide +kernel
  simp only [r3BlkC, wfcB, wfeB, hld, r3PrimeC_wfB, r3SuCode_wfB, hall, Bool.and_true, Bool.true_and]
  decide

theorem r3MainS_wf {E : Env} (hA : 2300 ≤ E.A) (hS : bB ≤ E.S) (hT : TLay E) : WF E r3MainS :=
  ⟨comp_wf hT _ (wfcB_ok hA hS _ r3IniC_wfB),
   comp_wf hT _ (wfcB_ok hA hS _ l5MitmC_wfB),
   wfsB_ok hA hS _ r3TvSet_wfB,
   wfsB_ok hA hS _ r3VecCode_wfB,
   wfRd_ok hA hS (by decide), wfRd_ok hA hS (by decide),
   trivial, comp_wf hT _ (wfcB_ok hA hS _ r3BlkC_wfB)⟩

/-! ## 3. Cost Definitions & Asymptotic Rate `≤ r3AC < 24119/50000` -/

def r3SuCost (n : ℕ) : ℕ :=
  let m := mBlock cfgR3 n
  140 * n + 60 * (m + 1) * (m + 1) +
    3 * (2 ^ m * (26 * m + 25) + 350 * (2 ^ m * (m + 1) + 1)) + 30 * 2 ^ m + 750

def r3StageCost (n : ℕ) : ℕ :=
  (350 * r3LogCapN n + 400) * (capR3 n + 1) + 200 * (n + 1)

def r3DecCost (n : ℕ) : ℕ :=
  let m := mBlock cfgR3 n
  l5DecL n * (33 * l5DecF n + 110) +
    2 * (2 ^ m * (98 * m + 103 * l5DecL n + 200) + 18 * 2 ^ m) +
    350 * (capR3 n * (Nat.log 2 (capR3 n) + 1) + 1) +
    capR3 n * (35 * n + 103 * l5DecL n + 265) + 600

def r3TgCost (n : ℕ) : ℕ :=
  hsChkCostMax n + r3StageCost n + r3DecCost n + 120

def r3MainCost (n : ℕ) : ℕ :=
  r3IniCost n + l5MitmCost n + 20 + 4 + ((10 * n + 13) * n + 5) + 2 +
    (r3K0 n * (40 * r3R0 n + 63) + r3SuCost n + (n * r3Nv n + 1) * (r3TgCost n + 9) + 60)

theorem r3TmN_suCost : r3TmN r3SuCost r3AC := by
  have hAC0 : (0 : ℝ) ≤ r3AC := by unfold r3AC; norm_num
  have h2m := r3TmN_2m
  have hm : r3TmN (fun n => mBlock cfgR3 n) 0 :=
    r3TmN_mono (fun n => by unfold mBlock cfgR3; dsimp only; omega) r3TmN_id
  have hm1 : r3TmN (fun n => mBlock cfgR3 n + 1) 0 := r3TmN_add_le 0 hm (r3TmN_c 1) le_rfl le_rfl
  unfold r3SuCost; dsimp only
  have t1 := r3TmN_mul_le 0 (r3TmN_c 140) r3TmN_id (by norm_num)
  have t3 := r3TmN_mul_le 0 (r3TmN_mul_le 0 (r3TmN_c 60) hm1 (by norm_num)) hm1 (by norm_num)
  have t4a := r3TmN_mul_le r3AC h2m (r3TmN_add_le 0 (r3TmN_mul_le 0 (r3TmN_c 26) hm (by norm_num)) (r3TmN_c 25) le_rfl le_rfl) (by linarith)
  have t4b := r3TmN_mul_le r3AC (r3TmN_c 350) (r3TmN_add_le r3AC (r3TmN_mul_le r3AC h2m hm1 (by linarith)) (r3TmN_c 1) le_rfl hAC0) (by linarith)
  have t4 := r3TmN_mul_le r3AC (r3TmN_c 3) (r3TmN_add_le r3AC t4a t4b le_rfl le_rfl) (by linarith)
  have t5 := r3TmN_mul_le r3AC (r3TmN_c 30) h2m (by linarith)
  exact r3TmN_add_le r3AC (r3TmN_add_le r3AC (r3TmN_add_le r3AC
    (r3TmN_add_le 0 t1 t3 le_rfl le_rfl) t4 hAC0 le_rfl) t5 le_rfl le_rfl)
    (r3TmN_c 750) le_rfl hAC0

theorem r3TmN_stageCost : r3TmN r3StageCost r3AC := by
  have hAC0 : (0 : ℝ) ≤ r3AC := by unfold r3AC; norm_num
  have hlc : r3TmN r3LogCapN 0 :=
    r3TmN_mono (fun n => by unfold r3LogCapN; omega : ∀ n, r3LogCapN n ≤ n + 2)
      (r3TmN_add_le 0 r3TmN_id (r3TmN_c 2) le_rfl le_rfl)
  unfold r3StageCost
  have t1 := r3TmN_mul_le r3AC (r3TmN_add_le 0 (r3TmN_mul_le 0 (r3TmN_c 350) hlc (by norm_num)) (r3TmN_c 400) le_rfl le_rfl)
    (r3TmN_add_le r3AC r3TmN_capR3 (r3TmN_c 1) le_rfl hAC0) (by linarith)
  have t2 := r3TmN_mul_le 0 (r3TmN_c 200) (r3TmN_add_le 0 r3TmN_id (r3TmN_c 1) le_rfl le_rfl) (by norm_num)
  exact r3TmN_add_le r3AC t1 t2 le_rfl hAC0

theorem r3TmN_decCost : r3TmN r3DecCost r3AC := by
  have hAC0 : (0 : ℝ) ≤ r3AC := by unfold r3AC; norm_num
  have h2m := r3TmN_2m
  have hcap := r3TmN_capR3
  have hm : r3TmN (fun n => mBlock cfgR3 n) 0 :=
    r3TmN_mono (fun n => by unfold mBlock cfgR3; dsimp only; omega) r3TmN_id
  have hL : r3TmN l5DecL 0 := r3TmN_add_le 0 r3TmN_id (r3TmN_c 20) le_rfl le_rfl
  have hF : r3TmN l5DecF 0 :=
    r3TmN_mono (fun n => by unfold l5DecF; omega : ∀ n, l5DecF n ≤ 2 * n + 20)
      (r3TmN_add_le 0 (r3TmN_mul_le 0 (r3TmN_c 2) r3TmN_id (by norm_num)) (r3TmN_c 20) le_rfl le_rfl)
  have hlogC : r3TmN (fun n => Nat.log 2 (capR3 n)) 0 := r3TmN_log hAC0 hcap
  unfold r3DecCost
  have t1 := r3TmN_mul_le 0 hL (r3TmN_add_le 0 (r3TmN_mul_le 0 (r3TmN_c 33) hF (by norm_num)) (r3TmN_c 110) le_rfl le_rfl) (by norm_num)
  have t2 := r3TmN_mul_le r3AC (r3TmN_c 2)
    (r3TmN_add_le r3AC (r3TmN_mul_le r3AC h2m (r3TmN_add_le 0 (r3TmN_add_le 0
      (r3TmN_mul_le 0 (r3TmN_c 98) hm (by norm_num)) (r3TmN_mul_le 0 (r3TmN_c 103) hL (by norm_num)) le_rfl le_rfl)
      (r3TmN_c 200) le_rfl le_rfl) (by linarith))
      (r3TmN_mul_le r3AC (r3TmN_c 18) h2m (by linarith)) le_rfl le_rfl) (by linarith)
  have t3 := r3TmN_mul_le r3AC (r3TmN_c 350)
    (r3TmN_add_le r3AC (r3TmN_mul_le r3AC hcap (r3TmN_add_le 0 hlogC (r3TmN_c 1) le_rfl le_rfl) (by linarith))
      (r3TmN_c 1) le_rfl hAC0) (by linarith)
  have t4 := r3TmN_mul_le r3AC hcap (r3TmN_add_le 0 (r3TmN_add_le 0
    (r3TmN_mul_le 0 (r3TmN_c 35) r3TmN_id (by norm_num)) (r3TmN_mul_le 0 (r3TmN_c 103) hL (by norm_num)) le_rfl le_rfl)
    (r3TmN_c 265) le_rfl le_rfl) (by linarith)
  exact r3TmN_add_le r3AC (r3TmN_add_le r3AC (r3TmN_add_le r3AC (r3TmN_add_le r3AC t1 t2 hAC0 le_rfl) t3 le_rfl le_rfl)
    t4 le_rfl le_rfl) (r3TmN_c 600) le_rfl hAC0

theorem r3TmN_mainCost : r3TmN r3MainCost r3AC := by
  have hAC0 : (0 : ℝ) ≤ r3AC := by unfold r3AC; norm_num
  have hTg : r3TmN r3TgCost r3AC := by
    unfold r3TgCost
    exact r3TmN_add_le _ (r3TmN_add_le _ (r3TmN_add_le _ r3TmN_hsChkCostMax r3TmN_stageCost le_rfl le_rfl)
      r3TmN_decCost le_rfl le_rfl) (r3TmN_c 120) le_rfl hAC0
  have hK0 : r3TmN r3K0 0 := r3TmN_npow 2
  have hPr : r3TmN (fun n => r3K0 n * (40 * r3R0 n + 63)) r3AC :=
    r3TmN_mul_le _ hK0 (r3TmN_add_le r3AC (r3TmN_mul_le r3AC (r3TmN_c 40) r3TmN_R0 (by linarith))
      (r3TmN_c 63) le_rfl hAC0) (by linarith)
  have hNv : r3TmN (fun n => n * r3Nv n + 1) 0 :=
    r3TmN_add_le 0 (r3TmN_mul_le 0 r3TmN_id (r3TmN_mul_le 0 (r3TmN_c 30) r3TmN_id (by norm_num)) (by norm_num))
      (r3TmN_c 1) le_rfl le_rfl
  have hAll : r3TmN (fun n => (n * r3Nv n + 1) * (r3TgCost n + 9)) r3AC :=
    r3TmN_mul_le _ hNv (r3TmN_add_le _ hTg (r3TmN_c 9) le_rfl hAC0) (by linarith)
  have hVec : r3TmN (fun n => (10 * n + 13) * n + 5) 0 :=
    r3TmN_add_le 0 (r3TmN_mul_le 0 (r3TmN_add_le 0 (r3TmN_mul_le 0 (r3TmN_c 10) r3TmN_id (by norm_num))
      (r3TmN_c 13) le_rfl le_rfl) r3TmN_id (by norm_num)) (r3TmN_c 5) le_rfl le_rfl
  unfold r3MainCost
  exact r3TmN_add_le _
    (r3TmN_add_le _ (r3TmN_add_le _ (r3TmN_add_le _ (r3TmN_add_le _ (r3TmN_add_le _
      r3TmN_iniCost r3TmN_mitmCost hAC0 le_rfl) (r3TmN_c 20) le_rfl hAC0) (r3TmN_c 4) le_rfl hAC0)
      hVec le_rfl hAC0) (r3TmN_c 2) le_rfl hAC0)
    (r3TmN_add_le _ (r3TmN_add_le _ (r3TmN_add_le _ hPr r3TmN_suCost le_rfl le_rfl) hAll le_rfl le_rfl)
      (r3TmN_c 60) le_rfl hAC0)
    le_rfl le_rfl

/-! ## 4. Target-Loop Precondition `R3Pre` & Setup Execution `r3SuCode_den` -/

/-- Target-independent invariant maintained across all `n * 30n + 1` targets for fixed `(u, P)`. -/
structure R3Pre (E : Env) (n b t : ℕ) (aN : ℕ → ℕ) (u : Fin n → Fin (r3Nv n + 1)) (P : ℕ) [NeZero P]
    (σ : St) : Prop where
  hn : 2 ^ 100 ≤ n
  hA : 1 ≤ E.A
  hA_ub : E.A ≤ 2 ^ 12
  hw : 4 * n + 4 * b + 7 ≤ E.w
  hbig : 12 * n ≤ 25 * b
  ha : ∀ i < n, aN i < 2 ^ b
  ht : t < 2 ^ b
  hPm : P ∈ primeSet (r3L0 n) (r3k0 n)
  he : HsEnv E n P (r3Rm n)
  hex : R3EnvExtra E n P
  hNM_gt : 2 ^ (mBlock cfgR3 n - 18 * n / 1000) <
    (sumSet (fun i : Fin n => (r3cN aN u i.val : ℤ))
      (bpOf n (mBlock cfgR3 n) (fun i => (r3cN aN u i.val : ℤ))).M).card
  -- Pillar A read-only tables & target-independent registers
  tabs : HsTabs E n P (fun i : Fin n => r3cN aN u i.val) σ
  r_fH : σ.reg fH = 2 ^ (E.w - 1)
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
  rRm : σ.reg hsRm = r3Rm n
  rKpr : σ.reg hsKpr = KprimeR3 n
  rFftK : σ.reg hsFftK = fftExpR3 n
  rFftN : σ.reg hsFftN = 2 ^ fftExpR3 n
  rWBase : σ.reg hsWBase = WBase n
  rShiftOut : σ.reg hsShiftOut = 2 ^ (F_hs n - (n + 20))
  rDGR3 : σ.reg hsDGR3 = dGR3 n
  rP : σ.reg hsP = P
  rP2 : σ.reg hsP2 = 2 ^ bitsFor P
  rPm1P2 : σ.reg hsPm1P2 = 2 ^ bitsFor (P - 1)
  rDCls : σ.reg hsDCls = DClass n P
  rRPh : σ.reg hsRPh = RPhR3 P
  rSkTot : σ.reg hsSkTot = hsSkTotVal n
  -- Saved Fix/dGR3/Cs registers
  r_svF : σ.reg 1712 = F_hs n
  r_svQ : σ.reg 1713 = 2 ^ F_hs n
  r_svL : σ.reg 1714 = F_hs n
  r_svDG : σ.reg 1715 = dGR3 n
  r_sCs : σ.reg 1900 = (n * r3Nv n + 1) * t
  -- Liu §5 persistent registers & arrays
  r_l5N : σ.reg l5N = n
  r_l5m : σ.reg l5m = mBlock cfgR3 n
  r_l5f : σ.reg l5f = n - 3 * mBlock cfgR3 n
  r_l5P : σ.reg l5P = P
  r_l5Ka : σ.reg l5Ka = n ^ 2
  r_l5LcP : σ.reg l5LcP = n
  r_l5Cap : σ.reg l5Cap = capR3 n
  r_l5Wtot : σ.reg l5Wtot = ∑ j ∈ range n, r3cN aN u j
  r_l5RM : σ.reg l5RM = bpMIdx n (mBlock cfgR3 n) (fun i => (r3cN aN u i.val : ℤ))
  r_l5NM : σ.reg l5NM = (sumSet (fun i : Fin n => (r3cN aN u i.val : ℤ))
    (bpOf n (mBlock cfgR3 n) (fun i => (r3cN aN u i.val : ℤ))).M).card
  r_l5NA : σ.reg l5NA = (r3LA n (r3cN aN u)).length
  r_l5NB : σ.reg l5NB = (r3LB n (r3cN aN u)).length
  r_l5PowM : σ.reg l5PowM = 2 ^ mBlock cfgR3 n
  r_l5PowF : σ.reg l5PowF = 2 ^ (n - 3 * mBlock cfgR3 n)
  r_l5LogCap : σ.reg l5LogCap = r3LogCapN n
  r_l5LogExt : σ.reg l5LogExt = r3LogExtN n
  arrW : ∀ j < n, σ.arr aL5W j = r3cN aN u j
  arrBin : ∀ i ≤ mBlock cfgR3 n, ∀ j ≤ mBlock cfgR3 n,
    σ.arr aL5Bin (i * (mBlock cfgR3 n + 1) + j) = i.choose j
  arrA : ArrL aL5SumA (r3LA n (r3cN aN u)) σ
  arrB : ArrL aL5SumB (r3LB n (r3cN aN u)) σ

theorem R3Pre.of_pres {E : Env} {n b t : ℕ} {aN : ℕ → ℕ} {u : Fin n → Fin (r3Nv n + 1)}
    {P : ℕ} [NeZero P] {σ τ : St} (H : R3Pre E n b t aN u P σ)
    (hr : ∀ y ∈ r3PreCoreRegs, τ.reg y = σ.reg y) (ha : ∀ a ∈ r3PreArrs, τ.arr a = σ.arr a) :
    R3Pre E n b t aN u P τ :=
  { hn := H.hn, hA := H.hA, hA_ub := H.hA_ub, hw := H.hw, hbig := H.hbig, ha := H.ha, ht := H.ht,
    hPm := H.hPm, he := H.he, hex := H.hex, hNM_gt := H.hNM_gt,
    tabs := H.tabs.of_arrs (ha 2 (by simp [r3PreArrs])) (ha 9 (by simp [r3PreArrs]))
      (ha 10 (by simp [r3PreArrs])) (ha aHsE16Re (by simp [r3PreArrs]))
      (ha aHsE16Im (by simp [r3PreArrs])) (ha aHsWJ (by simp [r3PreArrs]))
      (ha aHsWJP (by simp [r3PreArrs])) (ha aHsRs (by simp [r3PreArrs]))
      (ha aHsSkOff (by simp [r3PreArrs])),
    r_fH := (hr fH (by decide)).trans H.r_fH,
    rN := (hr hsN (by decide)).trans H.rN, rF := (hr hsF (by decide)).trans H.rF,
    rQ2F := (hr hsQ2F (by decide)).trans H.rQ2F, rQmod := (hr hsQmod (by decide)).trans H.rQmod,
    rQSh := (hr hsQShift (by decide)).trans H.rQSh, rEpsD := (hr hsEpsD (by decide)).trans H.rEpsD,
    rTwopi := (hr hsTwopi (by decide)).trans H.rTwopi, rWJT := (hr hsWJT (by decide)).trans H.rWJT,
    rWJP2 := (hr hsWJP2 (by decide)).trans H.rWJP2, rZpow := (hr hsZpow (by decide)).trans H.rZpow,
    rSMax := (hr hsSMax (by decide)).trans H.rSMax, rKa := (hr hsKa (by decide)).trans H.rKa,
    rTRec := (hr hsTRec (by decide)).trans H.rTRec, rMTay := (hr hsMTay (by decide)).trans H.rMTay,
    rLmP2 := (hr hsLmP2 (by decide)).trans H.rLmP2, rLmKmP2 := (hr hsLmKmP2 (by decide)).trans H.rLmKmP2,
    rRm := (hr hsRm (by decide)).trans H.rRm, rKpr := (hr hsKpr (by decide)).trans H.rKpr,
    rFftK := (hr hsFftK (by decide)).trans H.rFftK, rFftN := (hr hsFftN (by decide)).trans H.rFftN,
    rWBase := (hr hsWBase (by decide)).trans H.rWBase, rShiftOut := (hr hsShiftOut (by decide)).trans H.rShiftOut,
    rDGR3 := (hr hsDGR3 (by decide)).trans H.rDGR3, rP := (hr hsP (by decide)).trans H.rP,
    rP2 := (hr hsP2 (by decide)).trans H.rP2, rPm1P2 := (hr hsPm1P2 (by decide)).trans H.rPm1P2,
    rDCls := (hr hsDCls (by decide)).trans H.rDCls, rRPh := (hr hsRPh (by decide)).trans H.rRPh,
    rSkTot := (hr hsSkTot (by decide)).trans H.rSkTot,
    r_svF := (hr 1712 (by decide)).trans H.r_svF, r_svQ := (hr 1713 (by decide)).trans H.r_svQ,
    r_svL := (hr 1714 (by decide)).trans H.r_svL, r_svDG := (hr 1715 (by decide)).trans H.r_svDG,
    r_sCs := (hr 1900 (by decide)).trans H.r_sCs,
    r_l5N := (hr l5N (by decide)).trans H.r_l5N, r_l5m := (hr l5m (by decide)).trans H.r_l5m,
    r_l5f := (hr l5f (by decide)).trans H.r_l5f, r_l5P := (hr l5P (by decide)).trans H.r_l5P,
    r_l5Ka := (hr l5Ka (by decide)).trans H.r_l5Ka, r_l5LcP := (hr l5LcP (by decide)).trans H.r_l5LcP,
    r_l5Cap := (hr l5Cap (by decide)).trans H.r_l5Cap, r_l5Wtot := (hr l5Wtot (by decide)).trans H.r_l5Wtot,
    r_l5RM := (hr l5RM (by decide)).trans H.r_l5RM, r_l5NM := (hr l5NM (by decide)).trans H.r_l5NM,
    r_l5NA := (hr l5NA (by decide)).trans H.r_l5NA, r_l5NB := (hr l5NB (by decide)).trans H.r_l5NB,
    r_l5PowM := (hr l5PowM (by decide)).trans H.r_l5PowM, r_l5PowF := (hr l5PowF (by decide)).trans H.r_l5PowF,
    r_l5LogCap := (hr l5LogCap (by decide)).trans H.r_l5LogCap,
    r_l5LogExt := (hr l5LogExt (by decide)).trans H.r_l5LogExt,
    arrW := fun j hj => by rw [ha aL5W (by simp [r3PreArrs])]; exact H.arrW j hj,
    arrBin := fun i hi j hj => by rw [ha aL5Bin (by simp [r3PreArrs])]; exact H.arrBin i hi j hj,
    arrA := fun i hi => by rw [ha aL5SumA (by simp [r3PreArrs])]; exact H.arrA i hi,
    arrB := fun i hi => by rw [ha aL5SumB (by simp [r3PreArrs])]; exact H.arrB i hi }

section TopProofs
variable {E : Env}

private theorem r3_nCw_le {n : ℕ} (hn : 2 ^ 100 ≤ n) : n * (n * r3Nv n + 1) ≤ 2 ^ (n / 1000) := by
  have hlog := r3_logn n hn
  have hn2 : n ≤ 2 ^ (Nat.log2 n + 1) := Nat.lt_log2_self.le
  have h1 : n * (n * r3Nv n + 1) ≤ 32 * (n * n * n) := by
    unfold r3Nv; nlinarith
  have h2 : 32 * (n * n * n) ≤ 2 ^ (3 * (Nat.log2 n + 1) + 5) := by
    calc 32 * (n * n * n) ≤ 2 ^ 5 * (2 ^ (Nat.log2 n + 1) * 2 ^ (Nat.log2 n + 1) * 2 ^ (Nat.log2 n + 1)) :=
          Nat.mul_le_mul_left 32 (Nat.mul_le_mul (Nat.mul_le_mul hn2 hn2) hn2)
      _ = 2 ^ (3 * (Nat.log2 n + 1) + 5) := by rw [← pow_add, ← pow_add, ← pow_add]; congr 1; ring
  exact r3_mono (h1.trans h2) (by norm_num at hlog; omega)

private theorem r3_sumW_le {n b : ℕ} (hn : 2 ^ 100 ≤ n) (aN : ℕ → ℕ) (u : Fin n → Fin (r3Nv n + 1))
    (ha : ∀ i < n, aN i < 2 ^ b) :
    ∑ j ∈ range n, r3cN aN u j ≤ 2 ^ (n / 1000 + b) := by
  have hterm : ∀ j ∈ range n, r3cN aN u j ≤ (n * r3Nv n + 1) * 2 ^ b := fun j hj => by
    have hjn : j < n := mem_range.mp hj
    simp only [r3cN, hjn, ↓reduceDIte]
    have hai : aN j + 1 ≤ 2 ^ b := ha j hjn
    have hui : (u ⟨j, hjn⟩).val ≤ n * r3Nv n := by
      have h1 := (u ⟨j, hjn⟩).isLt
      have h2 : r3Nv n ≤ n * r3Nv n := Nat.le_mul_of_pos_left _ (by omega)
      omega
    have hmul : (n * r3Nv n + 1) * aN j + (n * r3Nv n + 1) = (n * r3Nv n + 1) * (aN j + 1) := by ring
    have hle : (n * r3Nv n + 1) * (aN j + 1) ≤ (n * r3Nv n + 1) * 2 ^ b := Nat.mul_le_mul_left _ hai
    omega
  calc ∑ j ∈ range n, r3cN aN u j ≤ ∑ _j ∈ range n, ((n * r3Nv n + 1) * 2 ^ b) := sum_le_sum hterm
    _ = n * (n * r3Nv n + 1) * 2 ^ b := by rw [sum_const, card_range, smul_eq_mul, mul_assoc]
    _ ≤ 2 ^ (n / 1000) * 2 ^ b := Nat.mul_le_mul_right _ (r3_nCw_le hn)
    _ = 2 ^ (n / 1000 + b) := (pow_add _ _ _).symm

private theorem r3_tgt_le {n b t j : ℕ} (hn : 2 ^ 100 ≤ n) (ht : t < 2 ^ b) (hj : j ≤ n * r3Nv n) :
    (n * r3Nv n + 1) * t + j ≤ 2 ^ (n / 1000 + b) := by
  have h1 : (n * r3Nv n + 1) * t + j ≤ (n * r3Nv n + 1) * 2 ^ b := by
    have hmul : (n * r3Nv n + 1) * t + (n * r3Nv n + 1) = (n * r3Nv n + 1) * (t + 1) := by ring
    have hle : (n * r3Nv n + 1) * (t + 1) ≤ (n * r3Nv n + 1) * 2 ^ b := Nat.mul_le_mul_left _ ht
    omega
  have h2 : n * r3Nv n + 1 ≤ n * (n * r3Nv n + 1) := Nat.le_mul_of_pos_left _ (by omega)
  calc (n * r3Nv n + 1) * t + j ≤ n * (n * r3Nv n + 1) * 2 ^ b := h1.trans (Nat.mul_le_mul_right _ h2)
    _ ≤ 2 ^ (n / 1000) * 2 ^ b := Nat.mul_le_mul_right _ (r3_nCw_le hn)
    _ = 2 ^ (n / 1000 + b) := (pow_add _ _ _).symm

/-- Execution theorem for per-prime Pillar A register setup `r3SuHsC`. -/
private theorem r3SuHsC_den {n P : ℕ} (σ : St) (hn : 2 ^ 100 ≤ n) (hw : 4 * n + 7 ≤ E.w)
    (hPm : P ∈ primeSet (r3L0 n) (r3k0 n))
    (rN : σ.reg hsN = n) (rP : σ.reg hsP = P) (rWB : σ.reg hsWBase = WBase n) :
    ∃ τ c, den E r3SuHsC σ = (.ok τ, c) ∧ c ≤ 80 * n + 80 ∧
      τ.reg hsP2 = 2 ^ bitsFor P ∧ τ.reg hsPm1P2 = 2 ^ bitsFor (P - 1) ∧
      τ.reg hsDCls = DClass n P ∧ τ.reg hsRPh = RPhR3 P ∧
      (∀ y, y ∉ wr r3SuHsC → τ.reg y = σ.reg y) ∧ τ.arr = σ.arr ∧ τ.pos = σ.pos := by
  have hn20 : 2 ^ 20 ≤ n := le_trans (by norm_num) hn
  have hpw : ∀ k, k ≤ 4 * n + 6 → 2 ^ k < 2 ^ E.w := fun k hk =>
    Nat.pow_lt_pow_right (by norm_num) (by omega)
  have h1w : 1 < 2 ^ E.w := hpw 0 (by omega)
  have h2w : 2 < 2 ^ E.w := by simpa using hpw 1 (by omega)
  have hnw : n + 1 < 2 ^ E.w := lt_of_le_of_lt (by omega : n + 1 ≤ 2 * n) (lt_trans Nat.lt_two_pow_self (hpw (2 * n) (by omega)))
  have hP2 : 2 ≤ P := (mem_primeSet hPm).1.two_le
  have hP_le : P ≤ 2 ^ (5234 * n / 10000) := r3_P_le n hn20 hPm
  have hP_lt_2n : P < 2 ^ n := lt_of_le_of_lt hP_le (Nat.pow_lt_pow_right (by norm_num) (by omega))
  have hPw : P < 2 ^ E.w := r3_pw hP_le (by omega)
  have hWBw : WBase n < 2 ^ E.w := hpw _ (by omega)
  have hlg_le : ∀ x ≤ P, Nat.log2 x ≤ n := fun x hx => by
    rcases Nat.eq_zero_or_pos x with rfl | hpos
    · simp
    · exact ((Nat.log2_lt hpos.ne').mpr (lt_of_le_of_lt hx hP_lt_2n)).le
  -- 1. `hsP2 := 2 ^ bitsFor P`
  have d1a : den E (.asg hmT1 (.bin .sub (.r hsP) (.k 1))) σ =
      (.ok (σ.set hmT1 (P - 1)), ecost (.bin .sub (.r hsP) (.k 1)) + 1) :=
    den_asg_eq rfl (ev_sub (ev_r' rP hPw) (ev_k h1w) (by omega) hPw) (by omega)
  set σ1a := σ.set hmT1 (P - 1)
  obtain ⟨σ1b, c1b, d1b, hc1b, rOut1b, fr1b, a1b, p1b⟩ :=
    hsLog2C_den E σ1a hmT1 hmOut hmI hsN (P - 1) n (by decide) (by decide) (by decide) (by decide) (by decide)
      (by omega) (by simp [σ1a]) (by simp [σ1a, rN]) (by omega) hnw (hlg_le _ (by omega))
  have h2bP : 2 ^ bitsFor P < 2 ^ E.w := hpw (bitsFor P) (by unfold bitsFor; have := hlg_le (P - 1) (by omega); omega)
  have d1c : den E (.asg hsP2 (.bin .shl (.k 1) (.bin .add (.r hmOut) (.k 1)))) σ1b =
      (.ok (σ1b.set hsP2 (2 ^ bitsFor P)), ecost (.bin .shl (.k 1) (.bin .add (.r hmOut) (.k 1))) + 1) :=
    den_asg_eq rfl (by
      have hadd : ev E σ1b (.bin .add (.r hmOut) (.k 1)) = bitsFor P := by
        unfold bitsFor; exact ev_add (ev_r' rOut1b (by have := hlg_le (P - 1) (by omega); omega)) (ev_k h1w) (by have := hlg_le (P - 1) (by omega); omega)
      simpa [one_mul] using ev_shl (ev_k h1w) hadd (by rw [one_mul]; exact h2bP)) h2bP
  set σ1 := σ1b.set hsP2 (2 ^ bitsFor P)
  have rN1 : σ1.reg hsN = n := by simp [σ1, fr1b hsN (by decide) (by decide), σ1a, rN]
  have rP1 : σ1.reg hsP = P := by simp [σ1, fr1b hsP (by decide) (by decide), σ1a, rP]
  have rWB1 : σ1.reg hsWBase = WBase n := by simp [σ1, fr1b hsWBase (by decide) (by decide), σ1a, rWB]
  -- 2. `hsPm1P2 := 2 ^ bitsFor (P - 1)`
  have d2a : den E (.asg hmT1 (.bin .sub (.r hsP) (.k 2))) σ1 =
      (.ok (σ1.set hmT1 (P - 2)), ecost (.bin .sub (.r hsP) (.k 2)) + 1) :=
    den_asg_eq rfl (ev_sub (ev_r' rP1 hPw) (ev_k h2w) hP2 hPw) (by omega)
  set σ2a := σ1.set hmT1 (P - 2)
  obtain ⟨σ2b, c2b, d2b, hc2b, rOut2b, fr2b, a2b, p2b⟩ :=
    hsLog2C_den E σ2a hmT1 hmOut hmI hsN (P - 2) n (by decide) (by decide) (by decide) (by decide) (by decide)
      (by omega) (by simp [σ2a]) (by simp [σ2a, rN1]) (by omega) hnw (hlg_le _ (by omega))
  have hbm1_eq : Nat.log2 (P - 2) + 1 = bitsFor (P - 1) := by unfold bitsFor; rfl
  have h2bPm1 : 2 ^ bitsFor (P - 1) < 2 ^ E.w := hpw (bitsFor (P - 1)) (by rw [← hbm1_eq]; have := hlg_le (P - 2) (by omega); omega)
  have d2c : den E (.asg hsPm1P2 (.bin .shl (.k 1) (.bin .add (.r hmOut) (.k 1)))) σ2b =
      (.ok (σ2b.set hsPm1P2 (2 ^ bitsFor (P - 1))), ecost (.bin .shl (.k 1) (.bin .add (.r hmOut) (.k 1))) + 1) :=
    den_asg_eq rfl (by
      have hadd : ev E σ2b (.bin .add (.r hmOut) (.k 1)) = bitsFor (P - 1) := by
        rw [← hbm1_eq]; exact ev_add (ev_r' rOut2b (by have := hlg_le (P - 2) (by omega); omega)) (ev_k h1w) (by have := hlg_le (P - 2) (by omega); omega)
      simpa [one_mul] using ev_shl (ev_k h1w) hadd (by rw [one_mul]; exact h2bPm1)) h2bPm1
  set σ2 := σ2b.set hsPm1P2 (2 ^ bitsFor (P - 1))
  have rN2 : σ2.reg hsN = n := by simp [σ2, fr2b hsN (by decide) (by decide), σ2a, rN1]
  have rP2 : σ2.reg hsP = P := by simp [σ2, fr2b hsP (by decide) (by decide), σ2a, rP1]
  have rWB2 : σ2.reg hsWBase = WBase n := by simp [σ2, fr2b hsWBase (by decide) (by decide), σ2a, rWB1]
  have rP2_2 : σ2.reg hsP2 = 2 ^ bitsFor P := by simp [σ2, fr2b hsP2 (by decide) (by decide), σ2a, σ1]
  -- 3. `hsDCls := DClass n P`
  obtain ⟨σ3, c3, d3, hc3, rD3, rN3, rP3, rP2_3, rPm1_3, a3, p3⟩ :
      ∃ σ3 c3, den E (.ite (.r hsWBase) (.r hsP)
          (.seq (.asg hmT1 (.bin .div (.bin .sub (.r hsP) (.k 1)) (.r hsWBase)))
          (.seq (hsLog2C hmT1 hmOut hmI hsN) (.asg hsDCls (.bin .add (.r hmOut) (.k 1)))))
          (.asg hsDCls (.k 0))) σ2 = (.ok σ3, c3) ∧ c3 ≤ 18 * n + 25 ∧
        σ3.reg hsDCls = DClass n P ∧ σ3.reg hsN = n ∧ σ3.reg hsP = P ∧
        σ3.reg hsP2 = 2 ^ bitsFor P ∧ σ3.reg hsPm1P2 = 2 ^ bitsFor (P - 1) ∧
        σ3.arr = σ2.arr ∧ σ3.pos = σ2.pos := by
    by_cases hgt : WBase n < P
    · have hq_le : (P - 1) / WBase n ≤ P := le_trans (Nat.div_le_self _ _) (by omega)
      have d3a : den E (.asg hmT1 (.bin .div (.bin .sub (.r hsP) (.k 1)) (.r hsWBase))) σ2 =
          (.ok (σ2.set hmT1 ((P - 1) / WBase n)), ecost (.bin .div (.bin .sub (.r hsP) (.k 1)) (.r hsWBase)) + 1) :=
        den_asg_eq rfl (ev_div (ev_sub (ev_r' rP2 hPw) (ev_k h1w) (by omega) hPw) (ev_r' rWB2 hWBw)) (by omega)
      set σ3a := σ2.set hmT1 ((P - 1) / WBase n)
      obtain ⟨σ3b, c3b, d3b, hc3b, rOut3b, fr3b, a3b, p3b⟩ :=
        hsLog2C_den E σ3a hmT1 hmOut hmI hsN ((P - 1) / WBase n) n (by decide) (by decide) (by decide) (by decide) (by decide)
          (by omega) (by simp [σ3a]) (by simp [σ3a, rN2]) (by omega) hnw (hlg_le _ hq_le)
      have hD_eq : Nat.log2 ((P - 1) / WBase n) + 1 = DClass n P := by
        unfold DClass; rw [ite_eq_right (fun h => absurd h (by omega))]
      have hDw : DClass n P < 2 ^ E.w := by rw [← hD_eq]; have := hlg_le _ hq_le; omega
      have d3c : den E (.asg hsDCls (.bin .add (.r hmOut) (.k 1))) σ3b =
          (.ok (σ3b.set hsDCls (DClass n P)), ecost (.bin .add (.r hmOut) (.k 1)) + 1) :=
        den_asg_eq rfl (by rw [← hD_eq]; exact ev_add (ev_r' rOut3b (by have := hlg_le _ hq_le; omega)) (ev_k h1w) (by have := hlg_le _ hq_le; omega)) hDw
      set σ3 := σ3b.set hsDCls (DClass n P)
      refine ⟨σ3, _, by rw [den_ite_lt rfl rfl (ev_r' rWB2 hWBw) (ev_r' rP2 hPw) hgt, den_seq d3a (den_seq d3b d3c)],
        by simp only [ecost_bin, ecost_r, ecost_k, cc_one]; omega,
        by simp [σ3], by simp [σ3, fr3b hsN (by decide) (by decide), σ3a, rN2],
        by simp [σ3, fr3b hsP (by decide) (by decide), σ3a, rP2],
        by simp [σ3, fr3b hsP2 (by decide) (by decide), σ3a, rP2_2],
        by simp [σ3, fr3b hsPm1P2 (by decide) (by decide), σ3a, σ2],
        by rw [show σ3.arr = σ3b.arr from rfl, a3b]; rfl, by rw [show σ3.pos = σ3b.pos from rfl, p3b]; rfl⟩
    · have hD0 : DClass n P = 0 := by unfold DClass; simp [show P ≤ WBase n by omega]
      have d3a : den E (.asg hsDCls (.k 0)) σ2 = (.ok (σ2.set hsDCls 0), ecost (.k 0) + 1) :=
        den_asg_eq rfl (ev_k (by omega)) (by omega)
      refine ⟨σ2.set hsDCls 0, _, by rw [den_ite_ge rfl rfl (ev_r' rWB2 hWBw) (ev_r' rP2 hPw) hgt, d3a],
        by simp only [ecost_r, ecost_k, cc_zero]; omega,
        by simp [hD0], by simp [rN2], by simp [rP2], by simp [rP2_2], by simp [σ2], rfl, rfl⟩
  -- 4. `hsRPh := RPhR3 P`
  obtain ⟨σ4a, c4a, d4a, hc4a, rOut4a, fr4a, a4a, p4a⟩ :=
    hsLog2C_den E σ3 hsP hmOut hmI hsN P n (by decide) (by decide) (by decide) (by decide) (by decide)
      (by omega) rP3 rN3 hPw hnw (hlg_le P le_rfl)
  have hnw2 : n + 2 < 2 ^ E.w := lt_of_le_of_lt (by omega : n + 2 ≤ 2 * n) (lt_trans Nat.lt_two_pow_self (hpw (2 * n) (by omega)))
  have hRPh_w : RPhR3 P < 2 ^ E.w := by unfold RPhR3; have := hlg_le P le_rfl; omega
  have d4b : den E (.asg hsRPh (.bin .add (.r hmOut) (.k 2))) σ4a =
      (.ok (σ4a.set hsRPh (RPhR3 P)), ecost (.bin .add (.r hmOut) (.k 2)) + 1) :=
    den_asg_eq rfl (ev_add (ev_r' rOut4a (by have := hlg_le P le_rfl; omega)) (ev_k h2w) hRPh_w) hRPh_w
  set σ4 := σ4a.set hsRPh (RPhR3 P)
  have hall : den E r3SuHsC σ = (.ok σ4, _) :=
    den_seq d1a (den_seq d1b (den_seq d1c (den_seq d2a (den_seq d2b (den_seq d2c (den_seq d3 (den_seq d4a d4b)))))))
  refine ⟨σ4, _, hall,
    by simp only [ecost_bin, ecost_r, ecost_k, cc_one, cc_two]; omega,
    by simp [σ4, fr4a hsP2 (by decide) (by decide), rP2_3],
    by simp [σ4, fr4a hsPm1P2 (by decide) (by decide), rPm1_3],
    by simp [σ4, fr4a hsDCls (by decide) (by decide), rD3],
    by simp [σ4],
    fun y hy => den_frame r3SuHsC σ σ4 (by rw [hall]) y hy,
    by rw [show σ4.arr = σ4a.arr from rfl, a4a, a3, show σ2.arr = σ2b.arr from rfl, a2b,
        show σ2a.arr = σ1.arr from rfl, show σ1.arr = σ1b.arr from rfl, a1b]; rfl,
    by rw [show σ4.pos = σ4a.pos from rfl, p4a, p3, show σ2.pos = σ2b.pos from rfl, p2b,
        show σ2a.pos = σ1.pos from rfl, show σ1.pos = σ1b.pos from rfl, p1b]; rfl⟩

/-- Setup execution theorem: `r3SuCode` establishes `R3Pre`, preserves `r3TpN` (`1801`) and `pos`. -/
theorem r3SuCode_den {n b t : ℕ} (aN : ℕ → ℕ) (u : Fin n → Fin (r3Nv n + 1)) (P : ℕ) [NeZero P] (σ : St)
    (hn : 2 ^ 100 ≤ n) (hA : 1 ≤ E.A) (hA_ub : E.A ≤ 2 ^ 12) (hw : 4 * n + 4 * b + 7 ≤ E.w)
    (hbig : 12 * n ≤ 25 * b) (ha : ∀ i < n, aN i < 2 ^ b) (ht : t < 2 ^ b)
    (hPm : P ∈ primeSet (r3L0 n) (r3k0 n)) (he : HsEnv E n P (r3Rm n)) (hex : R3EnvExtra E n P)
    (hNM_gt : 2 ^ (mBlock cfgR3 n - 18 * n / 1000) <
      (sumSet (fun i : Fin n => (r3cN aN u i.val : ℤ))
        (bpOf n (mBlock cfgR3 n) (fun i => (r3cN aN u i.val : ℤ))).M).card)
    (hIni : R3IniPost E n t aN σ) (rP : σ.reg r3TpP = P) (hu : ∀ i : Fin n, σ.arr 2206 i.val = (u i).val) :
    ∃ τ c_st, den E r3SuCode σ = (.ok τ, c_st) ∧ c_st ≤ r3SuCost n ∧
      R3Pre E n b t aN u P τ ∧ τ.reg r3TpN = n * r3Nv n + 1 ∧ τ.pos = σ.pos := by
  have hn20 : 2 ^ 20 ≤ n := le_trans (by norm_num) hn
  have hpw : ∀ k, k ≤ 4 * n + 4 * b + 6 → 2 ^ k < 2 ^ E.w := fun k hk =>
    Nat.pow_lt_pow_right (by norm_num) (by omega)
  have hnn : n ≤ 2 ^ n := Nat.lt_two_pow_self.le
  have hnw : n < 2 ^ E.w := lt_of_le_of_lt hnn (hpw n (by omega))
  have hPw : P < 2 ^ E.w := r3_pw (r3_P_le n hn20 hPm) (by omega)
  have hm3 : 3 * mBlock cfgR3 n ≤ n := by unfold mBlock cfgR3; dsimp only; omega
  have hCw_lt : n * r3Nv n + 1 < 2 ^ E.w :=
    r3_pw ((Nat.le_mul_of_pos_left _ (by omega : 0 < n)).trans (r3_nCw_le hn)) (by omega)
  have hSumW_le := r3_sumW_le hn aN u ha
  have hSumW_w : ∑ j ∈ range n, r3cN aN u j < 2 ^ E.w := r3_pw hSumW_le (by omega)
  -- 1. Load persistent registers (`r3SuLoadC`)
  set s01 := σ.set l5N n
  set s02 := s01.set l5m (mBlock cfgR3 n)
  set s03 := s02.set l5f (n - 3 * mBlock cfgR3 n)
  set s04 := s03.set l5P P
  set s05 := s04.set l5Ka (n ^ 2)
  set s06 := s05.set l5LcP n
  set s07 := s06.set l5Cap (capR3 n)
  set s08 := s07.set l5LogCap (r3LogCapN n)
  set s09 := s08.set l5LogExt (r3LogExtN n)
  set σ1 := s09.set hsP P
  have hCap_w : capR3 n < 2 ^ E.w := hpw (4823794 * n / 10000000 + 1) (by omega)
  have hN2_w : n ^ 2 < 2 ^ E.w := r3_pw (e := 2 * n) (by rw [sq, two_mul, pow_add]; exact Nat.mul_le_mul hnn hnn) (by omega)
  have dLoad : den E r3SuLoadC σ = (.ok σ1, 20) := by
    have a1 : den E (.asg l5N (.r 2000)) σ = (.ok s01, 2) :=
      al_asg rfl (by simp [ev, hIni.rn, Nat.mod_eq_of_lt hnw])
    have a2 : den E (.asg l5m (.r 1904)) s01 = (.ok s02, 2) :=
      al_asg rfl (by simp [ev, s01, hIni.t_sm, Nat.mod_eq_of_lt (by omega : mBlock cfgR3 n < 2 ^ E.w)])
    have a3 : den E (.asg l5f (.r 1905)) s02 = (.ok s03, 2) :=
      al_asg rfl (by simp [ev, s02, s01, hIni.t_sf, Nat.mod_eq_of_lt (by omega : n - 3 * mBlock cfgR3 n < 2 ^ E.w)])
    have a4 : den E (.asg l5P (.r r3TpP)) s03 = (.ok s04, 2) :=
      al_asg rfl (by simp [ev, s03, s02, s01, rP, Nat.mod_eq_of_lt hPw])
    have a5 : den E (.asg l5Ka (.r 1906)) s04 = (.ok s05, 2) :=
      al_asg rfl (by simp [ev, s04, s03, s02, s01, hIni.t_sKa, Nat.mod_eq_of_lt hN2_w])
    have a6 : den E (.asg l5LcP (.r 2000)) s05 = (.ok s06, 2) :=
      al_asg rfl (by simp [ev, s05, s04, s03, s02, s01, hIni.rn, Nat.mod_eq_of_lt hnw])
    have a7 : den E (.asg l5Cap (.r 1901)) s06 = (.ok s07, 2) :=
      al_asg rfl (by simp [ev, s06, s05, s04, s03, s02, s01, hIni.t_sCap, Nat.mod_eq_of_lt hCap_w])
    have a8 : den E (.asg l5LogCap (.r 1902)) s07 = (.ok s08, 2) :=
      al_asg rfl (by simp [ev, s07, s06, s05, s04, s03, s02, s01, hIni.t_sLogCap, Nat.mod_eq_of_lt (by unfold r3LogCapN; omega : r3LogCapN n < 2 ^ E.w)])
    have a9 : den E (.asg l5LogExt (.r 1903)) s08 = (.ok s09, 2) :=
      al_asg rfl (by simp [ev, s08, s07, s06, s05, s04, s03, s02, s01, hIni.t_sLogExt, Nat.mod_eq_of_lt (by unfold r3LogExtN mBlock cfgR3; dsimp only; omega : r3LogExtN n < 2 ^ E.w)])
    have a10 : den E (.asg hsP (.r r3TpP)) s09 = (.ok σ1, 2) :=
      al_asg rfl (by simp [ev, s09, s08, s07, s06, s05, s04, s03, s02, s01, rP, Nat.mod_eq_of_lt hPw])
    exact den_seq a1 (den_seq a2 (den_seq a3 (den_seq a4 (den_seq a5
      (den_seq a6 (den_seq a7 (den_seq a8 (den_seq a9 a10))))))))
  -- 2. Compute per-prime Pillar A registers (`r3SuHsC`)
  obtain ⟨σ1h, c1h, d1h, hc1h, rP2_1h, rPm1_1h, rDCls_1h, rRPh_1h, fr1h, a1h, p1h⟩ :=
    r3SuHsC_den (E := E) σ1 hn (by omega) hPm
      (by simp [σ1, s09, s08, s07, s06, s05, s04, s03, s02, s01, hIni.rN])
      (by simp [σ1])
      (by simp [σ1, s09, s08, s07, s06, s05, s04, s03, s02, s01, hIni.rWBase])
  have h1h_keep : ∀ r ∈ [512, hsN, hsF, hsQ2F, hsQmod, hsQShift, hsEpsD, hsTwopi,
      hsWJT, hsWJP2, hsZpow, hsSMax, hsKa, hsTRec, hsMTay, hsLmP2, hsLmKmP2, hsRm, hsKpr, hsFftK,
      hsFftN, hsWBase, hsShiftOut, hsDGR3, hsP, hsSkTot, 1400, 1401, 1402, 1403, 1404, 1405, 1406,
      1419, 1421, 1712, 1713, 1714, 1715, 1801, 1900, 1910], σ1h.reg r = σ1.reg r := fun r hr =>
    fr1h r (r3_nwr_of_all r3SuHs_pres hr)
  -- 3. Fill `aL5W[j] = r3cN aN u j` and `arr 2[j] = r3cN aN u j % P`
  have hAn : E.A * (n + 1) ≤ 2 ^ (E.w - 1) := r3_pwA hA_ub (r3_succ hnn) (by omega)
  let I : ℕ → St → Prop := fun k τ =>
    (∀ j < k, τ.arr aL5W j = r3cN aN u j ∧ τ.arr 2 j = r3cN aN u j % P) ∧
    (∀ y, y ≠ l5I → y ≠ l5U → τ.reg y = σ1h.reg y) ∧
    (∀ a, a ≠ aL5W → a ≠ 2 → τ.arr a = σ.arr a) ∧ τ.pos = σ.pos
  have rN1h : σ1h.reg l5N = n := (h1h_keep l5N (by decide)).trans (by simp [σ1, s09, s08, s07, s06, s05, s04, s03, s02, s01])
  obtain ⟨τ2, c2, d2, hc2, hI2⟩ := rep_inv (E := E) (s := r3SuFillC) (c := l5I) (n := l5N) (σ := σ1h)
    (by rw [rN1h]; exact hnw) 26 I
    ⟨fun _ h => absurd h (Nat.not_lt_zero _), fun _ _ _ => rfl, fun _ _ _ => a1h ▸ rfl, p1h⟩ (by
      intro k hk τ ⟨hprev, hreg, harr, hpos⟩
      rw [rN1h] at hk
      set τ0 := τ.set l5I k
      have hk_w : k < 2 ^ E.w := lt_trans hk hnw
      have hsf_k : E.A * (k + 1) ≤ 2 ^ (E.w - 1) := le_trans (Nat.mul_le_mul_left _ (by omega)) hAn
      have ha_k : τ0.arr 2200 k = aN k := by rw [show τ0.arr 2200 = τ.arr 2200 from rfl, harr 2200 (by decide) (by decide)]; exact hIni.hin k hk
      have hu_k : τ0.arr 2206 k = (u ⟨k, hk⟩).val := by rw [show τ0.arr 2206 = τ.arr 2206 from rfl, harr 2206 (by decide) (by decide)]; exact hu ⟨k, hk⟩
      have r1910 : τ0.reg 1910 = n * r3Nv n + 1 := by
        simp [τ0, hreg 1910 (by decide) (by decide), h1h_keep 1910 (by decide), σ1, s09, s08, s07, s06, s05, s04, s03, s02, s01, hIni.t_sCw]
      have rP0 : τ0.reg l5P = P := by
        simp [τ0, hreg l5P (by decide) (by decide), h1h_keep l5P (by decide), σ1, s09, s08, s07, s06, s05, s04]
      have hc_le : r3cN aN u k ≤ ∑ j ∈ range n, r3cN aN u j := single_le_sum (fun _ _ => Nat.zero_le _) (mem_range.mpr hk)
      have hc_w : r3cN aN u k < 2 ^ E.w := lt_of_le_of_lt hc_le hSumW_w
      have hmul_w : (n * r3Nv n + 1) * aN k < 2 ^ E.w := by
        have : (n * r3Nv n + 1) * aN k ≤ r3cN aN u k := by simp [r3cN, hk]
        omega
      have hc_eq : (n * r3Nv n + 1) * aN k + (u ⟨k, hk⟩).val = r3cN aN u k := by simp [r3cN, hk]
      set τ1 := τ0.set l5U (r3cN aN u k)
      have s1 : den E (.asg l5U (.bin .add (.bin .mul (.r 1910) (.ld 2200 (.r l5I))) (.ld 2206 (.r l5I)))) τ0 = (.ok τ1, 12) := by
        have hsf : sf E τ0 (.bin .add (.bin .mul (.r 1910) (.ld 2200 (.r l5I))) (.ld 2206 (.r l5I))) = true := by
          simp [sf, ev, τ0, Nat.mod_eq_of_lt hk_w, hsf_k]
        have he1 : ev E τ0 (.ld 2200 (.r l5I)) = aN k := by simp [ev, τ0, Nat.mod_eq_of_lt hk_w, ha_k]
        have he2 : ev E τ0 (.ld 2206 (.r l5I)) = (u ⟨k, hk⟩).val := by simp [ev, τ0, Nat.mod_eq_of_lt hk_w, hu_k]
        have hev : ev E τ0 (.bin .add (.bin .mul (.r 1910) (.ld 2200 (.r l5I))) (.ld 2206 (.r l5I))) = r3cN aN u k := by
          have := ev_add (ev_mul (ev_r' r1910 hCw_lt) he1 hmul_w) he2 (hc_eq.symm ▸ hc_w)
          rwa [hc_eq] at this
        simpa [ecost] using den_asg_eq (E := E) hsf hev hc_w
      set τ1' := τ1.setA aL5W k (r3cN aN u k)
      have s2 : den E (.sto aL5W (.r l5I) (.r l5U)) τ1 = (.ok τ1', 5) := by
        have heI : ev E τ1 (.r l5I) = k := by simp [ev, τ1, τ0, Nat.mod_eq_of_lt hk_w]
        have heU : ev E τ1 (.r l5U) = r3cN aN u k := by simp [ev, τ1, Nat.mod_eq_of_lt hc_w]
        simpa [ecost] using den_sto_eq (E := E) (a := aL5W) (i := .r l5I) (v := .r l5U) rfl rfl heI heU hsf_k
      set τ2' := τ1'.setA 2 k (r3cN aN u k % P)
      have s3 : den E (.sto 2 (.r l5I) (.bin .rem (.r l5U) (.r l5P))) τ1' = (.ok τ2', 7) := by
        have heI : ev E τ1' (.r l5I) = k := by simp [ev, τ1', τ1, τ0, Nat.mod_eq_of_lt hk_w]
        have heU : ev E τ1' (.r l5U) = r3cN aN u k := by simp [ev, τ1', τ1, Nat.mod_eq_of_lt hc_w]
        have heP : ev E τ1' (.r l5P) = P := by simp [ev, τ1', τ1, rP0, Nat.mod_eq_of_lt hPw]
        have heM : ev E τ1' (.bin .rem (.r l5U) (.r l5P)) = r3cN aN u k % P := ev_rem (E := E) heU heP
        simpa [ecost] using den_sto_eq (E := E) (a := 2) (i := .r l5I) (v := .bin .rem (.r l5U) (.r l5P))
          rfl rfl heI heM hsf_k
      refine ⟨τ2', 24, den_seq s1 (den_seq s2 s3), by omega, ?_,
        fun y hy1 hy2 => by simp [τ2', τ1', τ1, τ0, hy1, hy2, hreg y hy1 hy2],
        fun a ha1 ha2 => by funext j; simp [τ2', τ1', τ1, τ0, ha1, ha2, harr a ha1 ha2], by simp [τ2', τ1', τ1, τ0, hpos]⟩
      intro j hj
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
      · simp [τ2', τ1', τ1, τ0, Nat.ne_of_lt hlt, hprev j hlt]
      · simp [τ2', τ1'])
  rw [rN1h] at d2 hc2 hI2
  set σ2 := τ2.set l5I n
  -- 4. Run `l5SetupDictC`
  have hm1_lt : (mBlock cfgR3 n + 1) * (mBlock cfgR3 n + 1) < 2 ^ E.w := by
    have : (mBlock cfgR3 n + 1) * (mBlock cfgR3 n + 1) ≤ (n + 1) * (n + 1) := Nat.mul_le_mul (by omega) (by omega)
    exact r3_pw (this.trans (r3_mul (r3_succ hnn) (r3_succ hnn))) (by omega)
  have hAb : E.A * ((mBlock cfgR3 n + 1) * (mBlock cfgR3 n + 1) + 1) ≤ 2 ^ (E.w - 1) := by
    have h1 : (mBlock cfgR3 n + 1) * (mBlock cfgR3 n + 1) + 1 ≤ 2 ^ (2 * n + 3) := by
      have : (mBlock cfgR3 n + 1) * (mBlock cfgR3 n + 1) ≤ 2 ^ (2 * n + 2) :=
        (Nat.mul_le_mul (by omega : mBlock cfgR3 n + 1 ≤ n + 1) (by omega)).trans
          (r3_mono (r3_mul (r3_succ hnn) (r3_succ hnn)) (by omega))
      exact r3_succ this
    exact r3_pwA hA_ub h1 (by omega)
  have hA2m : E.A * (4 * 2 ^ mBlock cfgR3 n + 4) ≤ 2 ^ (E.w - 1) := by
    have h1 : 4 * 2 ^ mBlock cfgR3 n + 4 ≤ 2 ^ (mBlock cfgR3 n + 3) := by
      rw [pow_add]; have := Nat.one_le_two_pow (n := mBlock cfgR3 n); omega
    exact r3_pwA hA_ub h1 (by unfold mBlock cfgR3; dsimp only; omega)
  obtain ⟨τ3, c3, d3, hc3, rW3, rPM3, rPF3, rRM3, rNM3, rNA3, rNB3, hBin3,
      ⟨LA, LB, hArrA3, hLenA3, hPairA3, hMemA3, hArrB3, hLenB3, hPairB3, hMemB3⟩, hfr3, ha3, hp3⟩ :=
    l5SetupDictC_den (E := E) n (mBlock cfgR3 n) (r3cN aN u) σ2 hA (by omega) hm3 (by omega) hm1_lt hSumW_w hAn hAb hA2m
      (by simp [σ2, hI2.2.1 l5N (by decide) (by decide), rN1h])
      (by simp [σ2, hI2.2.1 l5m (by decide) (by decide), h1h_keep l5m (by decide), σ1, s09, s08, s07, s06, s05, s04, s03, s02])
      (by simp [σ2, hI2.2.1 l5f (by decide) (by decide), h1h_keep l5f (by decide), σ1, s09, s08, s07, s06, s05, s04, s03])
      (fun j hj => (hI2.1 j hj).1)
  have hLA_eq : LA = r3LA n (r3cN aN u) :=
    r3_list_eq_of_strict hPairA3 (r3LA_props n (r3cN aN u)).1
      (fun x => (hMemA3 x).trans ((r3LA_props n (r3cN aN u)).2.1 x).symm)
  have hLB_eq : LB = r3LB n (r3cN aN u) :=
    r3_list_eq_of_strict hPairB3 (r3LB_props n (r3cN aN u)).1
      (fun x => (hMemB3 x).trans ((r3LB_props n (r3cN aN u)).2.1 x).symm)
  rw [hLA_eq] at hArrA3 hLenA3
  rw [hLB_eq] at hArrB3 hLenB3
  have hall : den E r3SuCode σ = (.ok τ3, 20 + (c1h + (c2 + c3))) :=
    den_seq dLoad (den_seq d1h (den_seq d2 d3))
  have hReg3h : ∀ r ∈ [512, hsN, hsF, hsQ2F, hsQmod, hsQShift, hsEpsD, hsTwopi,
      hsWJT, hsWJP2, hsZpow, hsSMax, hsKa, hsTRec, hsMTay, hsLmP2, hsLmKmP2, hsRm, hsKpr, hsFftK,
      hsFftN, hsWBase, hsShiftOut, hsDGR3, hsP, hsP2, hsPm1P2, hsDCls, hsRPh, hsSkTot,
      1400, 1401, 1402, 1403, 1404, 1405, 1406, 1419, 1421, 1712, 1713, 1714, 1715, 1801, 1900],
      τ3.reg r = σ1h.reg r := fun r hr => by
    rw [hfr3 r (r3_nwr_of_all r3SetupDict_pres_pre hr)]
    have hne : r ≠ l5I ∧ r ≠ l5U := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    simp only [σ2, St.set_reg, hne.1, ↓reduceIte]
    exact hI2.2.1 r hne.1 hne.2
  have hArr3_orig : ∀ a ∈ [9, 10, aHsE16Re, aHsE16Im, aHsWJ, aHsWJP, aHsRs, aHsSkOff],
      τ3.arr a = σ.arr a := fun a ha' => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha'
    rcases ha' with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      (rw [ha3 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)];
       exact hI2.2.2.1 _ (by decide) (by decide))
  refine ⟨τ3, _, hall, ?_, ?_, ?_, by rw [hp3]; exact hI2.2.2.2⟩
  · unfold r3SuCost; dsimp only; omega
  · exact {
      hn := hn, hA := hA, hA_ub := hA_ub, hw := hw, hbig := hbig, ha := ha, ht := ht,
      hPm := hPm, he := he, hex := hex, hNM_gt := hNM_gt,
      tabs := {
        hT := fun m hm => by rw [hArr3_orig 9 (by simp), hArr3_orig 10 (by simp)]; exact hIni.tabP m hm
        hE16 := fun j hj => by rw [hArr3_orig aHsE16Re (by simp), hArr3_orig aHsE16Im (by simp)]; exact hIni.hE16 j hj
        hWJ := fun j hj => by rw [hArr3_orig aHsWJ (by simp)]; exact hIni.hWJ j hj
        hWJP := fun j hj => by rw [hArr3_orig aHsWJP (by simp)]; exact hIni.hWJP j hj
        hRs := fun s hs => by rw [hArr3_orig aHsRs (by simp), hArr3_orig aHsSkOff (by simp)]; exact hIni.hRs s hs
        hWt := fun i => by
          rw [ha3 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
          exact (hI2.1 i.val i.isLt).2 },
      r_fH := by rw [hReg3h fH (by decide), h1h_keep fH (by decide)]; simp [σ1, s09, s08, s07, s06, s05, s04, s03, s02, s01, hIni.fix.rH],
      rN := by rw [hReg3h hsN (by decide), h1h_keep hsN (by decide)]; simp [σ1, s09, s08, s07, s06, s05, s04, s03, s02, s01, hIni.rN],
      rF := by rw [hReg3h hsF (by decide), h1h_keep hsF (by decide)]; simp [σ1, s09, s08, s07, s06, s05, s04, s03, s02, s01, hIni.rF],
      rQ2F := by rw [hReg3h hsQ2F (by decide), h1h_keep hsQ2F (by decide)]; simp [σ1, s09, s08, s07, s06, s05, s04, s03, s02, s01, hIni.rQ2F],
      rQmod := by rw [hReg3h hsQmod (by decide), h1h_keep hsQmod (by decide)]; simp [σ1, s09, s08, s07, s06, s05, s04, s03, s02, s01, hIni.rQmod],
      rQSh := by rw [hReg3h hsQShift (by decide), h1h_keep hsQShift (by decide)]; simp [σ1, s09, s08, s07, s06, s05, s04, s03, s02, s01, hIni.rQSh],
      rEpsD := by rw [hReg3h hsEpsD (by decide), h1h_keep hsEpsD (by decide)]; simp [σ1, s09, s08, s07, s06, s05, s04, s03, s02, s01, hIni.rEpsD],
      rTwopi := by rw [hReg3h hsTwopi (by decide), h1h_keep hsTwopi (by decide)]; simp [σ1, s09, s08, s07, s06, s05, s04, s03, s02, s01, hIni.rTwopi],
      rWJT := by rw [hReg3h hsWJT (by decide), h1h_keep hsWJT (by decide)]; simp [σ1, s09, s08, s07, s06, s05, s04, s03, s02, s01, hIni.rWJT],
      rWJP2 := by rw [hReg3h hsWJP2 (by decide), h1h_keep hsWJP2 (by decide)]; simp [σ1, s09, s08, s07, s06, s05, s04, s03, s02, s01, hIni.rWJP2],
      rZpow := by rw [hReg3h hsZpow (by decide), h1h_keep hsZpow (by decide)]; simp [σ1, s09, s08, s07, s06, s05, s04, s03, s02, s01, hIni.rZpow],
      rSMax := by rw [hReg3h hsSMax (by decide), h1h_keep hsSMax (by decide)]; simp [σ1, s09, s08, s07, s06, s05, s04, s03, s02, s01, hIni.rSMax],
      rKa := by rw [hReg3h hsKa (by decide), h1h_keep hsKa (by decide)]; simp [σ1, s09, s08, s07, s06, s05, s04, s03, s02, s01, hIni.rKa],
      rTRec := by rw [hReg3h hsTRec (by decide), h1h_keep hsTRec (by decide)]; simp [σ1, s09, s08, s07, s06, s05, s04, s03, s02, s01, hIni.rTRec],
      rMTay := by rw [hReg3h hsMTay (by decide), h1h_keep hsMTay (by decide)]; simp [σ1, s09, s08, s07, s06, s05, s04, s03, s02, s01, hIni.rMTay],
      rLmP2 := by rw [hReg3h hsLmP2 (by decide), h1h_keep hsLmP2 (by decide)]; simp [σ1, s09, s08, s07, s06, s05, s04, s03, s02, s01, hIni.rLmP2],
      rLmKmP2 := by rw [hReg3h hsLmKmP2 (by decide), h1h_keep hsLmKmP2 (by decide)]; simp [σ1, s09, s08, s07, s06, s05, s04, s03, s02, s01, hIni.rLmKmP2],
      rRm := by rw [hReg3h hsRm (by decide), h1h_keep hsRm (by decide)]; simp [σ1, s09, s08, s07, s06, s05, s04, s03, s02, s01, hIni.rRm],
      rKpr := by rw [hReg3h hsKpr (by decide), h1h_keep hsKpr (by decide)]; simp [σ1, s09, s08, s07, s06, s05, s04, s03, s02, s01, hIni.rKpr],
      rFftK := by rw [hReg3h hsFftK (by decide), h1h_keep hsFftK (by decide)]; simp [σ1, s09, s08, s07, s06, s05, s04, s03, s02, s01, hIni.rFftK],
      rFftN := by rw [hReg3h hsFftN (by decide), h1h_keep hsFftN (by decide)]; simp [σ1, s09, s08, s07, s06, s05, s04, s03, s02, s01, hIni.rFftN],
      rWBase := by rw [hReg3h hsWBase (by decide), h1h_keep hsWBase (by decide)]; simp [σ1, s09, s08, s07, s06, s05, s04, s03, s02, s01, hIni.rWBase],
      rShiftOut := by rw [hReg3h hsShiftOut (by decide), h1h_keep hsShiftOut (by decide)]; simp [σ1, s09, s08, s07, s06, s05, s04, s03, s02, s01, hIni.rShiftOut],
      rDGR3 := by rw [hReg3h hsDGR3 (by decide), h1h_keep hsDGR3 (by decide)]; simp [σ1, s09, s08, s07, s06, s05, s04, s03, s02, s01, hIni.rDGR3],
      rP := by rw [hReg3h hsP (by decide), h1h_keep hsP (by decide)]; simp [σ1],
      rP2 := (hReg3h hsP2 (by decide)).trans rP2_1h,
      rPm1P2 := (hReg3h hsPm1P2 (by decide)).trans rPm1_1h,
      rDCls := (hReg3h hsDCls (by decide)).trans rDCls_1h,
      rRPh := (hReg3h hsRPh (by decide)).trans rRPh_1h,
      rSkTot := by rw [hReg3h hsSkTot (by decide), h1h_keep hsSkTot (by decide)]; simp [σ1, s09, s08, s07, s06, s05, s04, s03, s02, s01, hIni.rSkTot],
      r_svF := by rw [hReg3h 1712 (by decide), h1h_keep 1712 (by decide)]; simp [σ1, s09, s08, s07, s06, s05, s04, s03, s02, s01, hIni.t_svF],
      r_svQ := by rw [hReg3h 1713 (by decide), h1h_keep 1713 (by decide)]; simp [σ1, s09, s08, s07, s06, s05, s04, s03, s02, s01, hIni.t_svQ],
      r_svL := by rw [hReg3h 1714 (by decide), h1h_keep 1714 (by decide)]; simp [σ1, s09, s08, s07, s06, s05, s04, s03, s02, s01, hIni.t_svL],
      r_svDG := by rw [hReg3h 1715 (by decide), h1h_keep 1715 (by decide)]; simp [σ1, s09, s08, s07, s06, s05, s04, s03, s02, s01, hIni.t_svDG],
      r_sCs := by rw [hReg3h 1900 (by decide), h1h_keep 1900 (by decide)]; simp [σ1, s09, s08, s07, s06, s05, s04, s03, s02, s01, hIni.t_sCs],
      r_l5N := (hReg3h l5N (by decide)).trans rN1h,
      r_l5m := by rw [hReg3h l5m (by decide), h1h_keep l5m (by decide)]; simp [σ1, s09, s08, s07, s06, s05, s04, s03, s02],
      r_l5f := by rw [hReg3h l5f (by decide), h1h_keep l5f (by decide)]; simp [σ1, s09, s08, s07, s06, s05, s04, s03],
      r_l5P := by rw [hReg3h l5P (by decide), h1h_keep l5P (by decide)]; simp [σ1, s09, s08, s07, s06, s05, s04],
      r_l5Ka := by rw [hReg3h l5Ka (by decide), h1h_keep l5Ka (by decide)]; simp [σ1, s09, s08, s07, s06, s05],
      r_l5LcP := by rw [hReg3h l5LcP (by decide), h1h_keep l5LcP (by decide)]; simp [σ1, s09, s08, s07, s06],
      r_l5Cap := by rw [hReg3h l5Cap (by decide), h1h_keep l5Cap (by decide)]; simp [σ1, s09, s08, s07],
      r_l5Wtot := rW3, r_l5RM := rRM3, r_l5NM := rNM3,
      r_l5NA := rNA3.trans hLenA3.symm, r_l5NB := rNB3.trans hLenB3.symm,
      r_l5PowM := rPM3, r_l5PowF := rPF3,
      r_l5LogCap := by rw [hReg3h l5LogCap (by decide), h1h_keep l5LogCap (by decide)]; simp [σ1, s09, s08],
      r_l5LogExt := by rw [hReg3h l5LogExt (by decide), h1h_keep l5LogExt (by decide)]; simp [σ1, s09],
      arrW := fun j hj => by
        rw [ha3 aL5W (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
        exact (hI2.1 j hj).1,
      arrBin := hBin3, arrA := hArrA3, arrB := hArrB3 }
  · rw [hReg3h r3TpN (by decide), h1h_keep r3TpN (by decide)]
    simp [σ1, s09, s08, s07, s06, s05, s04, s03, s02, s01, hIni.t_tpN]

/-! ## 5. Per-Target Execution Theorem (`r3TgC_den`) -/

private theorem r3_clWord_lt_two_pow_n {n m : ℕ} {LA LB : List ℕ} {cw : ℕ}
    (hm3 : 3 * m ≤ n) (hLA : LA.length ≤ 2 ^ m) (hv : ClWordValid n m LA LB cw) :
    cw < 2 ^ n := by
  have h1 : cw / 2 ^ (n - 3 * m) / 2 ^ m / 2 ^ m < 2 ^ m := lt_of_lt_of_le hv.2 hLA
  rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul] at h1
  have heq : 2 ^ (n - 3 * m) * (2 ^ m * 2 ^ m) = 2 ^ (n - m) := by
    rw [← pow_add, ← pow_add]; congr 1; omega
  rw [heq, Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)] at h1
  rw [← pow_add, Nat.add_sub_cancel' (by omega : m ≤ n)] at h1
  exact h1

/-- Exact algebraic bridge between Pillar A output scaling `2^n * toC (n + 20) A_out` and
`l5DecC`'s `scl n (Qmod n) * toC (dGR3 n) A_out`! -/
private theorem r3_scl_toC_eq {n : ℕ} (hn : 2 ^ 20 ≤ n) (A : ℤ × ℤ) :
    scl n (Qmod n) * toC (dGR3 n) A = ((2 : ℝ) ^ n : ℂ) * toC (n + 20) A := by
  have hlog := r3_log2_small n hn
  have h4le : 4 * (Nat.log2 n + 1) ≤ n + 20 := by omega
  have hpow : (2 : ℝ) ^ (4 * (Nat.log2 n + 1)) * (2 : ℝ) ^ dGR3 n = (2 : ℝ) ^ (n + 20) := by
    rw [← pow_add]; congr 1; unfold dGR3; omega
  have hscl : scl n (Qmod n) = (((2 : ℝ) ^ n / (2 : ℝ) ^ (4 * (Nat.log2 n + 1)) : ℝ) : ℂ) := by
    unfold scl Qmod; push_cast; rfl
  have h2n : ((2 : ℝ) ^ n : ℂ) = (((2 : ℝ) ^ n : ℝ) : ℂ) := by push_cast; rfl
  rw [hscl, h2n]
  apply Complex.ext
  · simp only [toC, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    rw [div_mul_div_comm, mul_div_assoc, hpow]
  · simp only [toC, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
    rw [div_mul_div_comm, mul_div_assoc, hpow]

/-- Injectivity of `toC s : ℤ × ℤ → ℂ`. -/
private theorem r3_toC_inj {s : ℕ} {A B : ℤ × ℤ} (h : toC s A = toC s B) : A = B := by
  have hpos : ((2 : ℝ) ^ s) ≠ 0 := by positivity
  have h1 : (A.1 : ℝ) / (2 : ℝ) ^ s = (B.1 : ℝ) / (2 : ℝ) ^ s := by
    have := congrArg Complex.re h; simpa [toC] using this
  have h2 : (A.2 : ℝ) / (2 : ℝ) ^ s = (B.2 : ℝ) / (2 : ℝ) ^ s := by
    have := congrArg Complex.im h; simpa [toC] using this
  have h1' : (A.1 : ℝ) = (B.1 : ℝ) := (div_left_inj' hpos).mp h1
  have h2' : (A.2 : ℝ) = (B.2 : ℝ) := (div_left_inj' hpos).mp h2
  exact Prod.ext (by exact_mod_cast h1') (by exact_mod_cast h2')

/-- Component bound on `jcQ` directly from `he.hFNorm_err` and `jcQ_err`. -/
private theorem r3_jcQ_abs_le {n P R_m : ℕ} (he : HsEnv E n P R_m)
    (wt : Fin n → ℕ) (φ : Fin n → ZMod (Qmod n)) (t k : ℕ) :
    |(jcQ (F_hs n) (F_hs n) P (Qmod n) t k (fun i => (φ i).val) wt).1| ≤ 2 ^ (F_hs n + 1) ∧
    |(jcQ (F_hs n) (F_hs n) P (Qmod n) t k (fun i => (φ i).val) wt).2| ≤ 2 ^ (F_hs n + 1) := by
  have : NeZero P := ⟨by have := he.hP2; omega⟩
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast he.hn
  have h2F : (0 : ℝ) < (2 : ℝ) ^ F_hs n := by positivity
  have hDjc : ((n : ℝ) + 1) * (30 * (F_hs n : ℝ) / 2 ^ F_hs n + 7 / 2 ^ F_hs n + 4 / 2 ^ F_hs n) ≤ 1 := by
    have h1 : (n : ℝ) + 1 ≤ 2 * (n : ℝ) * (n : ℝ) := by nlinarith
    have h2 : 30 * (F_hs n : ℝ) / 2 ^ F_hs n + 7 / 2 ^ F_hs n + 4 / 2 ^ F_hs n ≤
        30 * (F_hs n : ℝ) / 2 ^ F_hs n + 7 * (n : ℝ) / 2 ^ F_hs n + 3 * (n : ℝ) / 2 ^ F_hs n + 4 / 2 ^ F_hs n := by
      have h7 : (7 : ℝ) / 2 ^ F_hs n ≤ 7 * (n : ℝ) / 2 ^ F_hs n := div_le_div_of_nonneg_right (by linarith) h2F.le
      have h3 : (0 : ℝ) ≤ 3 * (n : ℝ) / 2 ^ F_hs n := by positivity
      linarith
    have h3 : ((n : ℝ) + 1) * (30 * (F_hs n : ℝ) / 2 ^ F_hs n + 7 / 2 ^ F_hs n + 4 / 2 ^ F_hs n) ≤
        (n : ℝ) * (2 * (n : ℝ) * (30 * (F_hs n : ℝ) / 2 ^ F_hs n + 7 * (n : ℝ) / 2 ^ F_hs n + 3 * (n : ℝ) / 2 ^ F_hs n) + 4 / 2 ^ F_hs n) := by
      have hF1 : (1 : ℝ) ≤ F_hs n := by exact_mod_cast (show 1 ≤ F_hs n by have := he.hF16; omega)
      have hnum : ((n : ℝ) + 1) * (30 * (F_hs n : ℝ) + 11) ≤
          (n : ℝ) * (2 * (n : ℝ) * (30 * (F_hs n : ℝ) + 10 * (n : ℝ)) + 4) := by nlinarith
      have hL : ((n : ℝ) + 1) * (30 * (F_hs n : ℝ) / 2 ^ F_hs n + 7 / 2 ^ F_hs n + 4 / 2 ^ F_hs n) =
          ((n : ℝ) + 1) * (30 * (F_hs n : ℝ) + 11) / 2 ^ F_hs n := by ring
      have hR : (n : ℝ) * (2 * (n : ℝ) * (30 * (F_hs n : ℝ) / 2 ^ F_hs n + 7 * (n : ℝ) / 2 ^ F_hs n + 3 * (n : ℝ) / 2 ^ F_hs n) + 4 / 2 ^ F_hs n) =
          (n : ℝ) * (2 * (n : ℝ) * (30 * (F_hs n : ℝ) + 10 * (n : ℝ)) + 4) / 2 ^ F_hs n := by ring
      rw [hL, hR]; exact div_le_div_of_nonneg_right hnum h2F.le
    have h4 : 1 / (4 * (n : ℝ)) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
    exact h3.trans (he.hFNorm_err.trans h4)
  have hjc_err := jcQ_err (F_hs n) (F_hs n) P t k (by have := he.hF16; omega) he.h30F he.hQdiv φ wt hDjc
  have hJ_le : ‖((2 : ℝ) ^ n : ℂ)⁻¹ * Jval n P (fun i => (wt i : ℤ)) (t : ℤ) k φ‖ ≤ 1 := by
    rw [norm_mul, norm_inv, norm_pow, Complex.norm_real, Real.norm_ofNat]
    have hJv : ‖Jval n P (fun i => (wt i : ℤ)) (t : ℤ) k φ‖ ≤ (2 : ℝ) ^ n := by
      unfold Jval; rw [norm_mul, norm_cis1, one_mul, norm_prod]
      have hterm : ∀ i : Fin n, ‖(1 : ℂ) + Complex.exp (Complex.I * (xAngle n P (fun i => (wt i : ℤ)) k φ i : ℂ))‖ ≤ 2 := fun i => by
        calc ‖(1 : ℂ) + Complex.exp (Complex.I * (xAngle n P (fun i => (wt i : ℤ)) k φ i : ℂ))‖
            ≤ ‖(1 : ℂ)‖ + ‖Complex.exp (Complex.I * (xAngle n P (fun i => (wt i : ℤ)) k φ i : ℂ))‖ := norm_add_le _ _
          _ = 2 := by rw [norm_one, mul_comm, Complex.norm_exp_ofReal_mul_I]; norm_num
      have hprod : ∀ s : Finset (Fin n), ∏ i ∈ s, ‖(1 : ℂ) + Complex.exp (Complex.I * (xAngle n P (fun i => (wt i : ℤ)) k φ i : ℂ))‖ ≤ (2 : ℝ) ^ s.card := by
        intro s; induction s using Finset.induction_on with
        | empty => simp
        | @insert a s ha ih =>
          rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, pow_succ']
          exact mul_le_mul (hterm a) ih (Finset.prod_nonneg fun _ _ => norm_nonneg _) (by norm_num)
      simpa using hprod Finset.univ
    have h2np : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    calc ((2 : ℝ) ^ n)⁻¹ * ‖Jval n P (fun i => (wt i : ℤ)) (t : ℤ) k φ‖
        ≤ ((2 : ℝ) ^ n)⁻¹ * (2 : ℝ) ^ n := mul_le_mul_of_nonneg_left hJv (by positivity)
      _ = 1 := inv_mul_cancel₀ h2np.ne'
  have hjc_norm : ‖toC (F_hs n) (jcQ (F_hs n) (F_hs n) P (Qmod n) t k (fun i => (φ i).val) wt)‖ ≤ 2 := by
    have h1 := norm_add_le (toC (F_hs n) (jcQ (F_hs n) (F_hs n) P (Qmod n) t k (fun i => (φ i).val) wt) -
      ((2 : ℝ) ^ n : ℂ)⁻¹ * Jval n P (fun i => (wt i : ℤ)) (t : ℤ) k φ)
      (((2 : ℝ) ^ n : ℂ)⁻¹ * Jval n P (fun i => (wt i : ℤ)) (t : ℤ) k φ)
    rw [sub_add_cancel] at h1; linarith
  refine ⟨?_, ?_⟩
  · have h1 := (Complex.abs_re_le_norm _).trans hjc_norm
    simp only [toC, abs_div, abs_of_pos h2F] at h1
    have h2 := (div_le_iff₀ h2F).mp h1
    have hc : (|(jcQ (F_hs n) (F_hs n) P (Qmod n) t k (fun i => (φ i).val) wt).1| : ℝ) =
        |((jcQ (F_hs n) (F_hs n) P (Qmod n) t k (fun i => (φ i).val) wt).1 : ℝ)| := by exact_mod_cast rfl
    have hpow : ((2 : ℤ) ^ (F_hs n + 1) : ℝ) = 2 * (2 : ℝ) ^ F_hs n := by push_cast; rw [pow_succ']
    exact_mod_cast (show (|(jcQ (F_hs n) (F_hs n) P (Qmod n) t k (fun i => (φ i).val) wt).1| : ℝ) ≤
      ((2 : ℤ) ^ (F_hs n + 1) : ℝ) by linarith)
  · have h1 := (Complex.abs_im_le_norm _).trans hjc_norm
    simp only [toC, abs_div, abs_of_pos h2F] at h1
    have h2 := (div_le_iff₀ h2F).mp h1
    have hc : (|(jcQ (F_hs n) (F_hs n) P (Qmod n) t k (fun i => (φ i).val) wt).2| : ℝ) =
        |((jcQ (F_hs n) (F_hs n) P (Qmod n) t k (fun i => (φ i).val) wt).2 : ℝ)| := by exact_mod_cast rfl
    have hpow : ((2 : ℤ) ^ (F_hs n + 1) : ℝ) = 2 * (2 : ℝ) ^ F_hs n := by push_cast; rw [pow_succ']
    exact_mod_cast (show (|(jcQ (F_hs n) (F_hs n) P (Qmod n) t k (fun i => (φ i).val) wt).2| : ℝ) ≤
      ((2 : ℤ) ^ (F_hs n + 1) : ℝ) by linarith)

/-- Coordinate magnitude bound on `hsEstEval` (used to discharge `l5DecC_den`'s word-size check). -/
private theorem r3_hsEstEval_abs_le {n P R_m t : ℕ} {wt : Fin n → ℕ}
    (he : HsEnv E n P R_m) (φ : Fin n → ZMod (Qmod n)) (a b : ℕ)
    (skAll : List (ℕ × List (ℕ × ℕ × ℕ))) (trials : List (Option (ℕ × ℕ))) :
    let A := hsEstEval P t wt φ a b skAll trials
    |A.1| ≤ ((DClass n P + 1 : ℕ) : ℤ) * 2 ^ (n + 22) + 2 ∧
    |A.2| ≤ ((DClass n P + 1 : ℕ) : ℤ) * 2 ^ (n + 22) + 2 := by
  have hP : 0 < P := by have := he.hP2; omega
  unfold hsEstEval shiftDivF; dsimp only
  set D := DClass n P
  set F := F_hs n
  let clsOf (l : ℕ) : ℕ := classIdx D (ZpowF F n) (fNormF n F F P wt ((a * l + b) % P) φ, 0)
  let jcOf (l : ℕ) : ℤ × ℤ := jcQ F F P (Qmod n) t ((a * l + b) % P) (fun i => (φ i).val) wt
  let classSum (j : ℕ) : ℤ × ℤ :=
    let Kj := KClass n P j
    let cands : Finset ℕ := if j = 0 then range Kj else hsRecoverClass n P j a b skAll trials
    let rawSum := ∑ l ∈ cands.filter (fun l => l < Kj ∧ clsOf l = j), jcOf l
    (rawSum.1 / (Kj : ℤ), rawSum.2 / (Kj : ℤ))
  have hper : ∀ j ∈ range (D + 1), |(classSum j).1| ≤ 2 ^ (F + 1) + 1 ∧ |(classSum j).2| ≤ 2 ^ (F + 1) + 1 := by
    intro j _
    dsimp only [classSum]
    set Kj := KClass n P j
    have hKj_pos : 0 < Kj := lt_min hP (Nat.mul_pos (WBase_pos n) (by positivity))
    have hKjZ : (0 : ℤ) < (Kj : ℤ) := by exact_mod_cast hKj_pos
    set S := (if j = 0 then range Kj else hsRecoverClass n P j a b skAll trials).filter (fun l => l < Kj ∧ clsOf l = j)
    have hcard : S.card ≤ Kj := (card_le_card (fun l hl => mem_range.mpr (mem_filter.mp hl).2.1)).trans (by rw [card_range])
    have hs1 : |(∑ l ∈ S, jcOf l).1| ≤ (Kj : ℤ) * 2 ^ (F + 1) := by
      rw [Prod.fst_sum]
      exact (Finset.abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun l _ =>
        (r3_jcQ_abs_le he wt φ t ((a * l + b) % P)).1).trans
        (by simp only [sum_const, nsmul_eq_mul]; exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)))
    have hs2 : |(∑ l ∈ S, jcOf l).2| ≤ (Kj : ℤ) * 2 ^ (F + 1) := by
      rw [Prod.snd_sum]
      exact (Finset.abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun l _ =>
        (r3_jcQ_abs_le he wt φ t ((a * l + b) % P)).2).trans
        (by simp only [sum_const, nsmul_eq_mul]; exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)))
    refine ⟨?_, ?_⟩
    · have h1 := abs_ediv_le_add_one (∑ l ∈ S, jcOf l).1 hKjZ
      have h2 : |(∑ l ∈ S, jcOf l).1| / (Kj : ℤ) ≤ 2 ^ (F + 1) := Int.ediv_le_of_le_mul hKjZ (by linarith only [hs1])
      linarith only [h1, h2]
    · have h1 := abs_ediv_le_add_one (∑ l ∈ S, jcOf l).2 hKjZ
      have h2 : |(∑ l ∈ S, jcOf l).2| / (Kj : ℤ) ≤ 2 ^ (F + 1) := Int.ediv_le_of_le_mul hKjZ (by linarith only [hs2])
      linarith only [h1, h2]
  have hraw1 : |(∑ j ∈ range (D + 1), classSum j).1| ≤ ((D + 1 : ℕ) : ℤ) * (2 ^ (F + 1) + 1) := by
    rw [Prod.fst_sum]
    exact (Finset.abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun j hj => (hper j hj).1).trans (by simp))
  have hraw2 : |(∑ j ∈ range (D + 1), classSum j).2| ≤ ((D + 1 : ℕ) : ℤ) * (2 ^ (F + 1) + 1) := by
    rw [Prod.snd_sum]
    exact (Finset.abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun j hj => (hper j hj).2).trans (by simp))
  have hsh_pos : (0 : ℤ) < (2 : ℤ) ^ (F - (n + 20)) := by positivity
  have h2F_le : (2 : ℤ) ^ (F + 1) + 1 ≤ 2 ^ (n + 22) * (2 : ℤ) ^ (F - (n + 20)) := by
    have h1 : (2 : ℤ) ^ (F + 1) + 1 ≤ (2 : ℤ) ^ (F + 2) := by
      have : (1 : ℤ) ≤ (2 : ℤ) ^ (F + 1) := one_le_pow₀ (by norm_num)
      have hpow2 : (2 : ℤ) ^ (F + 2) = 2 * (2 : ℤ) ^ (F + 1) := by
        rw [show F + 2 = (F + 1) + 1 by omega, pow_succ']
      linarith only [this, hpow2]
    have h2 : (2 : ℤ) ^ (F + 2) = 2 ^ (n + 22) * (2 : ℤ) ^ (F - (n + 20)) := by
      rw [← pow_add]; congr 1; have := he.hFn20; omega
    linarith
  have hdiv_step : ∀ x : ℤ, |x| ≤ ((D + 1 : ℕ) : ℤ) * (2 ^ (F + 1) + 1) →
      |x / (2 : ℤ) ^ (F - (n + 20))| ≤ ((D + 1 : ℕ) : ℤ) * 2 ^ (n + 22) + 2 := fun x hx => by
    have h1 := abs_ediv_le_add_one x hsh_pos
    have h2 : |x| ≤ (((D + 1 : ℕ) : ℤ) * 2 ^ (n + 22)) * (2 : ℤ) ^ (F - (n + 20)) :=
      hx.trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left h2F_le (by positivity))
    have h3 : |x| / (2 : ℤ) ^ (F - (n + 20)) ≤ ((D + 1 : ℕ) : ℤ) * 2 ^ (n + 22) :=
      Int.ediv_le_of_le_mul hsh_pos h2
    linarith only [h1, h3]
  exact ⟨hdiv_step _ hraw1, hdiv_step _ hraw2⟩

/-- Any `(φ, z)` produced by `hsEstProg` is `2^n * toC (n + 20) A_out` with bounded `|A_out.i|`. -/
private theorem r3_hsEstProg_Aout_abs {n P R_m t : ℕ} {wt : Fin n → ℕ}
    (he : HsEnv E n P R_m) (ρw : ℕ → BitVec E.w) (p : ℕ) (φ : Fin n → ZMod (Qmod n)) (z : ℂ)
    (hsome : (runP (hsEstProg (w := E.w) P t wt) ρw p).1 = some (φ, z))
    (A_out : ℤ × ℤ) (hz : z = ((2 : ℝ) ^ n : ℂ) * toC (n + 20) A_out) :
    |A_out.1| ≤ ((DClass n P + 1 : ℕ) : ℤ) * 2 ^ (n + 22) + 2 ∧
    |A_out.2| ≤ ((DClass n P + 1 : ℕ) : ℤ) * 2 ^ (n + 22) + 2 := by
  unfold hsEstProg at hsome
  rcases h1 : runP (drawPhiQ (w := E.w) n) ρw p with ⟨φ0, q1⟩
  rcases h2 : runP (hsSketchProg (w := E.w) P wt φ0) ρw q1 with ⟨skAll, q2⟩
  rcases h3 : runP (unifCapped (w := E.w) (P - 1) (bitsFor (P - 1)) (KaR3 n)) ρw q2 with ⟨oa0, q3⟩
  rw [runP_bind, h1, runP_bind, h2, runP_bind, h3] at hsome
  rcases oa0 with _ | a0
  · simp [runP_ret] at hsome
  · rcases h4 : runP (unifCapped (w := E.w) P (bitsFor P) (KaR3 n)) ρw q3 with ⟨ob, q4⟩
    rw [runP_bind, h4] at hsome
    rcases ob with _ | b
    · simp [runP_ret] at hsome
    · rcases h5 : runP (iidDraws (TRecR3 n) (drawBucketTrial (w := E.w) n P)) ρw q4 with ⟨trials, q5⟩
      rw [runP_bind, h5, runP_ret] at hsome
      simp only [Option.some.injEq, Prod.mk.injEq] at hsome
      rcases hsome with ⟨rfl, hz'⟩
      have h2n : (((2 : ℝ) ^ n : ℂ)) ≠ 0 := by norm_cast; positivity
      have htoC : toC (n + 20) A_out = toC (n + 20) (hsEstEval P t wt φ0 (a0 + 1) b skAll trials) :=
        mul_left_cancel₀ h2n (hz.symm.trans hz'.symm)
      rw [r3_toC_inj htoC]
      exact r3_hsEstEval_abs_le he φ0 (a0 + 1) b skAll trials

/-- Per-target prologue execution (`r3TgInitC_den`). -/
private theorem r3TgInitC_den {n b t j : ℕ} {aN : ℕ → ℕ} {u : Fin n → Fin (r3Nv n + 1)}
    {P : ℕ} [NeZero P] (σ : St) (H : R3Pre E n b t aN u P σ) (rj : σ.reg r3TgJ = j) (hj : j ≤ n * r3Nv n) :
    let Tgt := (n * r3Nv n + 1) * t + j
    ∃ τ c, den E r3TgInitC σ = (.ok τ, c) ∧ c ≤ 20 ∧
      τ.reg l5Tgt = Tgt ∧ τ.reg hsTgt = Tgt % P ∧
      τ.reg fF = F_hs n ∧ τ.reg fQ = 2 ^ F_hs n ∧ τ.reg fL = F_hs n ∧ τ.reg l5P = P ∧
      (∀ y ∈ r3PreRegs, τ.reg y = σ.reg y) ∧ τ.arr = σ.arr ∧ τ.pos = σ.pos := by
  intro Tgt
  have hn := H.hn; have hw := H.hw
  have hn20 : 2 ^ 20 ≤ n := le_trans (by norm_num) hn
  have hpw : ∀ k, k ≤ 4 * n + 4 * b + 6 → 2 ^ k < 2 ^ E.w := fun k hk =>
    Nat.pow_lt_pow_right (by norm_num) (by omega)
  have hTgt_w : Tgt < 2 ^ E.w := r3_pw (r3_tgt_le hn H.ht hj) (by omega)
  have hCs_w : (n * r3Nv n + 1) * t < 2 ^ E.w := lt_of_le_of_lt (Nat.le_add_right _ j) hTgt_w
  have hj_w : j < 2 ^ E.w := lt_of_le_of_lt (Nat.le_add_left j _) hTgt_w
  have hPw : P < 2 ^ E.w := r3_pw (r3_P_le n hn20 H.hPm) (by omega)
  have hP0 : 0 < P := (mem_primeSet H.hPm).1.pos
  have hF_w : F_hs n < 2 ^ E.w := by
    unfold F_hs; exact lt_of_le_of_lt (by omega : 11 * n / 5 ≤ 3 * n) (lt_trans Nat.lt_two_pow_self (hpw (3 * n) (by omega)))
  have h2F_w : 2 ^ F_hs n < 2 ^ E.w := hpw (F_hs n) (by unfold F_hs; omega)
  set σ1 := σ.set l5Tgt Tgt
  have d1 : den E (.asg l5Tgt (.bin .add (.r 1900) (.r r3TgJ))) σ = (.ok σ1, 4) := by
    simpa [ecost] using den_asg_eq (E := E) rfl (ev_add (ev_r' H.r_sCs hCs_w) (ev_r' rj hj_w) hTgt_w) hTgt_w
  set σ2 := σ1.set hsTgt (Tgt % P)
  have d2 : den E (.asg hsTgt (.bin .rem (.r l5Tgt) (.r hsP))) σ1 = (.ok σ2, 4) := by
    have hmod_w : Tgt % P < 2 ^ E.w := (Nat.mod_lt _ hP0).trans hPw
    have hev : ev E σ1 (.bin .rem (.r l5Tgt) (.r hsP)) = Tgt % P :=
      ev_rem (E := E) (ev_r' (by simp [σ1]) hTgt_w) (ev_r' (by simp [σ1, H.rP]) hPw)
    simpa [ecost] using den_asg_eq (E := E) rfl hev hmod_w
  set σ3 := σ2.set fF (F_hs n)
  have d3 : den E (.asg fF (.r 1712)) σ2 = (.ok σ3, 2) :=
    al_asg rfl (by simp [ev, σ2, σ1, H.r_svF, Nat.mod_eq_of_lt hF_w])
  set σ4 := σ3.set fQ (2 ^ F_hs n)
  have d4 : den E (.asg fQ (.r 1713)) σ3 = (.ok σ4, 2) :=
    al_asg rfl (by simp [ev, σ3, σ2, σ1, H.r_svQ, Nat.mod_eq_of_lt h2F_w])
  set σ5 := σ4.set fL (F_hs n)
  have d5 : den E (.asg fL (.r 1714)) σ4 = (.ok σ5, 2) :=
    al_asg rfl (by simp [ev, σ4, σ3, σ2, σ1, H.r_svL, Nat.mod_eq_of_lt hF_w])
  set σ6 := σ5.set l5P P
  have d6 : den E (.asg l5P (.r hsP)) σ5 = (.ok σ6, 2) :=
    al_asg rfl (by simp [ev, σ5, σ4, σ3, σ2, σ1, H.rP, Nat.mod_eq_of_lt hPw])
  have hall : den E r3TgInitC σ = (.ok σ6, 16) :=
    den_seq d1 (den_seq d2 (den_seq d3 (den_seq d4 (den_seq d5 d6))))
  refine ⟨σ6, 16, hall, by omega, by simp [σ6, σ5, σ4, σ3, σ2, σ1],
    by simp [σ6, σ5, σ4, σ3, σ2], by simp [σ6, σ5, σ4, σ3], by simp [σ6, σ5, σ4],
    by simp [σ6, σ5], by simp [σ6], fun y hy => ?_,
    by simp [σ6, σ5, σ4, σ3, σ2, σ1], by simp [σ6, σ5, σ4, σ3, σ2, σ1]⟩
  by_cases hP : y = l5P
  · subst y; simp [σ6, H.r_l5P]
  · exact den_frame (E := E) r3TgInitC σ σ6 (by rw [hall]) y fun hm => by
      rcases of_decide_eq_true (List.all_eq_true.mp r3TgInit_pres_regs y hm) with h | h
      · exact h hy
      · exact hP h

/-- Per-target verdict step (`r3TgDecC`): switches `l5P` to `Qmod n`, runs `l5DecC aHsPhi` with
`dG = dGR3 n`, and restores `l5P := P`. -/
private theorem r3TgDecC_den {n b t : ℕ} {aN : ℕ → ℕ} {u : Fin n → Fin (r3Nv n + 1)} {P : ℕ} [NeZero P]
    (τ3 : St) (H3 : R3Pre E n b t aN u P τ3) (fnd : List ℕ)
    (oc : Option ((Fin n → ZMod (Qmod n)) × ℂ))
    (hOk_eq : τ3.reg hsOk = if oc.isSome then 1 else 0)
    (hRes : ∀ φ z, oc = some (φ, z) →
      (∀ i : Fin n, τ3.arr aHsPhi i.val = (φ i).val) ∧
      ∃ A_out : ℤ × ℤ, τ3.reg hsA1 = zenc E.w A_out.1 ∧ τ3.reg hsA2 = zenc E.w A_out.2 ∧
        z = ((2 : ℝ) ^ n : ℂ) * toC (n + 20) A_out ∧
        |A_out.1| ≤ ((DClass n P + 1 : ℕ) : ℤ) * 2 ^ (n + 22) + 2 ∧
        |A_out.2| ≤ ((DClass n P + 1 : ℕ) : ℤ) * 2 ^ (n + 22) + 2)
    (hArrFnd : ArrL aL5Fnd fnd τ3) (rFnd : τ3.reg l5Fnd = fnd.length) (hFnd_le : fnd.length ≤ capR3 n)
    (hFnd_val : ∀ cw ∈ fnd, ClWordValid n (mBlock cfgR3 n) (r3LA n (r3cN aN u)) (r3LB n (r3cN aN u)) cw) :
    let cNat := r3cN aN u
    let cZ : Fin n → ℤ := fun i => (cNat i.val : ℤ)
    let m := mBlock cfgR3 n
    let bp := bpOf n m cZ
    let blkM := bpMIdx n m cZ
    let clSet := fnd.toFinset.image (decodeClWord n m blkM (r3LA n cNat) (r3LB n cNat))
    ∃ τ4 c4, den E r3TgDecC τ3 = (.ok τ4, c4) ∧ c4 ≤ r3DecCost n + 40 ∧
      τ4.pos = τ3.pos ∧
      τ4.reg dO = (if oc.elim false (fun r => l5DecR n (Qmod n) cZ bp r.1 r.2 clSet) then 1 else 0) ∧
      R3Pre E n b t aN u P τ4 ∧ τ4.reg r3TgJ = τ3.reg r3TgJ := by
  intro cNat cZ m bp blkM clSet
  have hn := H3.hn; have hA := H3.hA; have hA_ub := H3.hA_ub; have hw := H3.hw; have hbig := H3.hbig
  have hn20 : 2 ^ 20 ≤ n := le_trans (by norm_num) hn
  have hlog := r3_logn n hn
  have hlog2 := r3_log2_small n hn20
  have hw592 : 592 * n / 100 + 7 ≤ E.w := by omega
  have hpw : ∀ k, k ≤ 4 * n + 4 * b + 6 → 2 ^ k < 2 ^ E.w := fun k hk =>
    Nat.pow_lt_pow_right (by norm_num) (by omega)
  have hnn : n ≤ 2 ^ n := Nat.lt_two_pow_self.le
  have hm3 : 3 * m ≤ n := by unfold m mBlock cfgR3; dsimp only; omega
  have h1w : 1 < 2 ^ E.w := Nat.one_lt_two_pow (by omega)
  have hPw : P < 2 ^ E.w := r3_pw (r3_P_le n hn20 H3.hPm) (by omega)
  have hQ_pos : 0 < Qmod n := by unfold Qmod; positivity
  have hQ_le : Qmod n ≤ 2 ^ (4 * (Nat.log2 n + 1)) := le_rfl
  have hQ_w : Qmod n < 2 ^ E.w := hpw _ (by omega)
  set τ3a := τ3.set dO 0
  have d4a : den E (.asg dO (.k 0)) τ3 = (.ok τ3a, 2) := by simp [den, ev, sf, ecost, τ3a]
  have hOk_lt : τ3.reg hsOk < 2 ^ E.w := by rw [hOk_eq]; split_ifs <;> omega
  have eOk3a : ev E τ3a (.r hsOk) = τ3.reg hsOk := by simp [ev, τ3a, Nat.mod_eq_of_lt hOk_lt]
  have e1_3a : ev E τ3a (.k 1) = 1 := ev_k h1w
  rcases oc with _ | ⟨φ, z⟩
  · simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at hOk_eq
    have d4b : den E (.ite (.r hsOk) (.k 1) .skip (.ite (.k 1) (.r hsOk) .skip
        (.seq r3DecPrepC (.seq (l5DecC aHsPhi) (.asg l5P (.r hsP)))))) τ3a =
        (.ok τ3a, ecost (.r hsOk) + ecost (.k 1) + 1 + 0) :=
      l5_den_ite_t (e1 := .r hsOk) (e2 := .k 1) rfl rfl (by rw [eOk3a, e1_3a, hOk_eq]; omega) rfl
    refine ⟨τ3a, _, den_seq d4a d4b, by simp only [ecost_r, ecost_k, cc_one]; omega, rfl, by simp [τ3a],
      H3.of_pres (fun y hy => by simp [τ3a, show y ≠ dO from fun h => by subst h; simp [r3PreCoreRegs] at hy]) (fun _ _ => rfl),
      by simp [τ3a]⟩
  · simp only [Option.isSome_some, ↓reduceIte] at hOk_eq
    obtain ⟨hPhi3, A_out, rA1_3, rA2_3, hz_eq, hA1_abs, hA2_abs⟩ := hRes φ z rfl
    have hDG_w : dGR3 n < 2 ^ E.w := by
      unfold dGR3; exact lt_of_le_of_lt (by omega : n + 20 - 4 * (Nat.log2 n + 1) ≤ 2 * n)
        (lt_trans Nat.lt_two_pow_self (hpw (2 * n) (by omega)))
    set s1 := τ3a.set l5P (Qmod n)
    set s2 := s1.set dG (dGR3 n)
    set s3 := s2.set dA1 (zenc E.w A_out.1)
    set τ3b := s3.set dA2 (zenc E.w A_out.2)
    have dSet : den E r3DecPrepC τ3a = (.ok τ3b, 8) := by
      have b1 : den E (.asg l5P (.r hsQmod)) τ3a = (.ok s1, 2) :=
        al_asg rfl (by simp [ev, τ3a, H3.rQmod, Nat.mod_eq_of_lt hQ_w])
      have b2 : den E (.asg dG (.r 1715)) s1 = (.ok s2, 2) :=
        al_asg rfl (by simp [ev, s1, τ3a, H3.r_svDG, Nat.mod_eq_of_lt hDG_w])
      have b3 : den E (.asg dA1 (.r hsA1)) s2 = (.ok s3, 2) :=
        al_asg rfl (by simp [ev, s2, s1, τ3a, rA1_3, Nat.mod_eq_of_lt (zenc_lt E.w A_out.1)])
      have b4 : den E (.asg dA2 (.r hsA2)) s3 = (.ok τ3b, 2) :=
        al_asg rfl (by simp [ev, s3, s2, s1, τ3a, rA2_3, Nat.mod_eq_of_lt (zenc_lt E.w A_out.2)])
      exact den_seq b1 (den_seq b2 (den_seq b3 b4))
    set W := ∑ k ∈ range n, cNat k
    set LA := r3LA n cNat
    set LB := r3LB n cNat
    have hW_le : W ≤ 2 ^ (n / 1000 + b) := r3_sumW_le hn aN u H3.ha
    obtain ⟨hLA_lt, hLA_mem, _, hLA_le⟩ := r3LA_props n cNat
    obtain ⟨hLB_lt, hLB_mem, _, hLB_le⟩ := r3LB_props n cNat
    have hLA_le' : LA.length ≤ 2 ^ m := hLA_le
    have hLB_le' : LB.length ≤ 2 ^ m := hLB_le
    have hE_cap : E.A * (4 * capR3 n + 4) ≤ 2 ^ (E.w - 1) := by
      have h1 : 4 * capR3 n + 4 ≤ 2 ^ (4823794 * n / 10000000 + 4) := by
        unfold capR3; rw [show 4 * 2 ^ (4823794 * n / 10000000 + 1) + 4 = 4 * (2 ^ (4823794 * n / 10000000 + 1) + 1) by ring]
        exact r3_mono (r3_mul (show 4 ≤ 2 ^ 2 by norm_num) (r3_succ le_rfl)) (by omega)
      exact r3_pwA hA_ub h1 (by omega)
    have hAL_dec : E.A * (l5DecL n + 2) ≤ 2 ^ (E.w - 1) :=
      r3_pwA hA_ub (by unfold l5DecL; exact le_trans (by omega : n + 20 + 2 ≤ 2 * n) Nat.lt_two_pow_self.le) (by omega)
    have hAN_A : E.A * (2 * LA.length + 2) ≤ 2 ^ (E.w - 1) :=
      r3_pwA hA_ub (by have : 2 * LA.length + 2 ≤ 2 ^ (m + 2) := by
                         rw [show 2 ^ (m + 2) = 4 * 2 ^ m by ring]; have := Nat.one_le_two_pow (n := m); omega
                       exact this) (by unfold m mBlock cfgR3; dsimp only; omega)
    have hAN_B : E.A * (2 * LB.length + 2) ≤ 2 ^ (E.w - 1) :=
      r3_pwA hA_ub (by have : 2 * LB.length + 2 ≤ 2 ^ (m + 2) := by
                         rw [show 2 ^ (m + 2) = 4 * 2 ^ m by ring]; have := Nat.one_le_two_pow (n := m); omega
                       exact this) (by unfold m mBlock cfgR3; dsimp only; omega)
    have hAfnd : E.A * (4 * fnd.length + 4) ≤ 2 ^ (E.w - 1) :=
      le_trans (Nat.mul_le_mul_left _ (by omega : 4 * fnd.length + 4 ≤ 4 * capR3 n + 4)) hE_cap
    have hfnd_w : fnd.length < 2 ^ E.w := lt_of_le_of_lt hFnd_le (hpw (4823794 * n / 10000000 + 1) (by omega))
    have hSumR_w : (fnd.length : ℤ) * 2 ^ (2 * m + l5DecF n + 5) < 2 ^ (E.w - 2) := by
      have h1 : fnd.length * 2 ^ (2 * m + l5DecF n + 5) ≤ 2 ^ (4823794 * n / 10000000 + 1 + (2 * m + l5DecF n + 5)) :=
        r3_mul hFnd_le le_rfl
      have h2 : fnd.length * 2 ^ (2 * m + l5DecF n + 5) < 2 ^ (E.w - 2) :=
        r3_pw2 h1 (by unfold m mBlock cfgR3 l5DecF; dsimp only; omega)
      exact_mod_cast h2
    have hA_bd : ∀ x : ℤ, |x| ≤ ((DClass n P + 1 : ℕ) : ℤ) * 2 ^ (n + 22) + 2 →
        |x| * 2 ^ (n + l5DecF n - dGR3 n) < 2 ^ (E.w - 2) := fun x hx => by
      have hD : DClass n P ≤ n := H3.hex.hDCls_le
      have h1 : (DClass n P + 1) * 2 ^ (n + 22) + 2 ≤ 2 ^ (2 * n + 25) := by
        have hDn : DClass n P + 1 ≤ 2 ^ (n + 1) := (show DClass n P + 1 ≤ 2 * n by omega).trans (by rw [pow_succ']; omega)
        have h2 := r3_mul hDn (le_refl (2 ^ (n + 22)))
        have h3 : 2 ≤ 2 ^ (n + 1 + (n + 22)) := by
          have := Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) (show 1 ≤ n + 1 + (n + 22) by omega); omega
        exact r3_mono (r3_add h2 h3) (by omega)
      have h1Z : |x| ≤ (2 : ℤ) ^ (2 * n + 25) := hx.trans (by exact_mod_cast h1)
      have hmul : |x| * (2 : ℤ) ^ (n + l5DecF n - dGR3 n) ≤ (2 : ℤ) ^ (2 * n + 25 + (n + l5DecF n - dGR3 n)) := by
        rw [pow_add]; exact mul_le_mul_of_nonneg_right h1Z (by positivity)
      have hlt_exp : 2 * n + 25 + (n + l5DecF n - dGR3 n) < E.w - 2 := by unfold l5DecF dGR3; omega
      exact lt_of_le_of_lt hmul (by exact_mod_cast Nat.pow_lt_pow_right (by norm_num : 1 < 2) hlt_exp)
    obtain ⟨τ4a, c4d, d4d, hc4d, hO4a, fr4a, ha4a, hp4a⟩ :=
      l5DecC_den (E := E) aHsPhi n m W (Qmod n) (dGR3 n) cNat φ A_out LA LB fnd τ3b
        hA (by omega) (by decide) hm3 hQ_pos (by unfold dGR3 l5DecF; omega)
        (r3_pw (r3_mul hQ_le le_rfl) (by unfold l5DecL; omega))
        (r3_pw (r3_mul (show 2 ≤ 2 ^ 1 by norm_num) hQ_le) (by omega))
        (r3_pw2 hQ_le (by omega)) (r3_pw hW_le (by omega))
        (lt_of_le_of_lt (by omega : 11 * n + 200 ≤ 16 * n) (r3_pw (r3_mul (show 16 ≤ 2 ^ 4 by norm_num) hnn) (by omega)))
        (by unfold l5DecF; omega) (r3_pw2 le_rfl (by unfold m mBlock cfgR3 l5DecF; dsimp only; omega))
        hSumR_w (hA_bd A_out.1 hA1_abs) (hA_bd A_out.2 hA2_abs) (hpw _ (by unfold l5DecF dGR3; omega))
        hAL_dec hAN_A hAN_B hAfnd hfnd_w le_rfl hLA_lt hLB_lt hLA_le hLB_le hLA_mem hLB_mem
        (fun cw hcw => ⟨hFnd_val cw hcw, lt_trans (r3_clWord_lt_two_pow_n hm3 hLA_le (hFnd_val cw hcw)) (hpw n (by omega))⟩)
        (by simp [τ3b, s3, s2, s1, τ3a, H3.r_l5N]) (by simp [τ3b, s3, s2, s1, τ3a, H3.r_l5m, m])
        (by simp [τ3b, s3, s2, s1, τ3a, H3.r_l5f, m]) (by simp [τ3b, s3, s2, s1])
        (by simp [τ3b, s3, s2, s1, τ3a, H3.r_l5RM, m, cNat]) (by simp [τ3b, s3, s2, s1, τ3a, H3.r_l5NA, LA, cNat])
        (by simp [τ3b, s3, s2, s1, τ3a, H3.r_l5NB, LB, cNat]) (by simp [τ3b, s3, s2, s1, τ3a, H3.r_l5PowM, m])
        (by simp [τ3b, s3, s2, s1, τ3a, H3.r_l5PowF, m]) (by simp [τ3b, s3, s2, s1, τ3a, rFnd])
        (by simp [τ3b, s3, s2, s1, τ3a, H3.r_fH]) (by simp [τ3b, s3, s2]) (by simp [τ3b, s3]) (by simp [τ3b])
        H3.arrW (fun j hj => by simpa [τ3b, s3, s2, s1, τ3a] using hPhi3 ⟨j, hj⟩) H3.arrA H3.arrB hArrFnd
    have rHsP4a : τ4a.reg hsP = P := by
      rw [fr4a hsP (r3_nwr_of_all r3Dec_pres_regs (by decide))]; simp [τ3b, s3, s2, s1, τ3a, H3.rP]
    set τ4 := τ4a.set l5P P
    have dRest : den E (.asg l5P (.r hsP)) τ4a = (.ok τ4, 2) :=
      al_asg rfl (by simp [ev, rHsP4a, Nat.mod_eq_of_lt hPw])
    have hite2 := l5_den_ite_f (e1 := .k 1) (e2 := .r hsOk) (s1 := .skip) rfl rfl
      (by rw [eOk3a, e1_3a, hOk_eq]; omega) (den_seq dSet (den_seq d4d dRest))
    have hite1 := l5_den_ite_f (e1 := .r hsOk) (e2 := .k 1) (s1 := .skip) rfl rfl
      (by rw [eOk3a, e1_3a, hOk_eq]; omega) hite2
    have d4 := den_seq d4a hite1
    change den E r3TgDecC τ3 = _ at d4
    have hc4d_le : c4d ≤ r3DecCost n - 50 := by
      have hlg : Nat.log 2 fnd.length ≤ Nat.log 2 (capR3 n) := Nat.log_mono_right hFnd_le
      have h1 : fnd.length * (Nat.log 2 fnd.length + 1) ≤ capR3 n * (Nat.log 2 (capR3 n) + 1) :=
        Nat.mul_le_mul hFnd_le (Nat.succ_le_succ hlg)
      have h2 : fnd.length * (35 * n + 103 * l5DecL n + 265) ≤ capR3 n * (35 * n + 103 * l5DecL n + 265) :=
        Nat.mul_le_mul_right _ hFnd_le
      unfold r3DecCost; dsimp only; dsimp only [m] at hc4d; omega
    have hO4_eq : τ4.reg dO = (if l5DecR n (Qmod n) cZ bp φ z clSet then 1 else 0) := by
      rw [show τ4.reg dO = τ4a.reg dO by simp [τ4], hO4a, r3_scl_toC_eq hn20 A_out, ← hz_eq]
    refine ⟨τ4, _, d4, ?_, by rw [show τ4.pos = τ4a.pos from rfl, hp4a]; rfl,
      by rw [Option.elim_some]; exact hO4_eq,
      H3.of_pres (fun y hy => by
        by_cases hP' : y = l5P
        · subst y; simp [τ4, H3.r_l5P]
        · exact den_frame (E := E) r3TgDecC τ3 τ4 (by rw [d4]) y fun hm => by
            rcases of_decide_eq_true (List.all_eq_true.mp r3TgDec_pres_regs y hm) with h | h
            · exact h (List.mem_append_left _ hy)
            · exact hP' h)
        (fun a ha' => by
          rw [show τ4.arr a = τ4a.arr a from rfl]
          exact ha4a a (by
            simp only [r3PreArrs, List.mem_cons, List.not_mem_nil, or_false] at ha'
            rcases ha' with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> omega)),
      den_frame (E := E) r3TgDecC τ3 τ4 (by rw [d4]) r3TgJ fun hm => by
        rcases of_decide_eq_true (List.all_eq_true.mp r3TgDec_pres_regs r3TgJ hm) with h | h
        · exact h (by decide)
        · exact absurd h (by decide)⟩
    have : ecost (.r hsOk) + ecost (.k 1) ≤ 6 := by simp [ecost, cc_one]
    omega

/-- **Per-target execution theorem**: `r3TgC` matches `r3Trun aN t u P j` bit-for-bit on every tape,
runs in `≤ r3TgCost n`, preserves `R3Pre` and `r3TgJ`, and leaves verdict in `dO`. -/
theorem r3TgC_den (ρw : ℕ → BitVec E.w) (hρ : ∀ p, E.ρ p = (ρw p).toNat)
    {n b t j : ℕ} {aN : ℕ → ℕ} {u : Fin n → Fin (r3Nv n + 1)} {P : ℕ} [NeZero P]
    (σ : St) (H : R3Pre E n b t aN u P σ) (rj : σ.reg r3TgJ = j) (hj : j ≤ n * r3Nv n) :
    ∃ τ c, den E r3TgC σ = (.ok τ, c) ∧ c ≤ r3TgCost n ∧
      τ.pos = (runP (r3Trun (w := E.w) aN t u P j) ρw σ.pos).2 ∧
      τ.reg dO = (if (runP (r3Trun (w := E.w) aN t u P j) ρw σ.pos).1 then 1 else 0) ∧
      R3Pre E n b t aN u P τ ∧ τ.reg r3TgJ = j := by
  have hn := H.hn; have hA := H.hA; have hA_ub := H.hA_ub; have hw := H.hw; have hPm := H.hPm
  have hn20 : 2 ^ 20 ≤ n := le_trans (by norm_num) hn
  have hpw : ∀ k, k ≤ 4 * n + 4 * b + 6 → 2 ^ k < 2 ^ E.w := fun k hk =>
    Nat.pow_lt_pow_right (by norm_num) (by omega)
  set cNat := r3cN aN u
  set cZ : Fin n → ℤ := fun i => (cNat i.val : ℤ)
  set wt : Fin n → ℕ := fun i => cNat i.val
  set m := mBlock cfgR3 n
  set bp := bpOf n m cZ
  set blkM := bpMIdx n m cZ
  set W := ∑ k ∈ range n, cNat k
  set Tgt := (n * r3Nv n + 1) * t + j
  set LA := r3LA n cNat
  set LB := r3LB n cNat
  have hP_le := r3_P_le n hn20 hPm
  have hP0 : 0 < P := (mem_primeSet hPm).1.pos
  -- Step 1: `r3TgInitC`
  obtain ⟨τ1, c1, d1, hc1, rTgt1, rHsTgt1, rfF1, rfQ1, rfL1, rl5P1, hfr1, ha1, hp1⟩ :=
    r3TgInitC_den (E := E) σ H rj hj
  have H1 : R3Pre E n b t aN u P τ1 :=
    H.of_pres (fun y hy => hfr1 y (List.mem_append_left _ hy)) (fun a _ => by rw [ha1])
  -- Step 2: `hsChkC`
  have hFix1 : FixH E τ1 (F_hs n) (F_hs n) :=
    ⟨by have := H1.he.hF16; omega, H1.he.h30F, le_rfl, by have := H1.he.hw; omega,
      rfF1, rfQ1, H1.r_fH, rfL1⟩
  have hHsRegs1 : HsRegs E n P (r3Rm n) (Tgt % P) τ1 :=
    ⟨hFix1, H1.rN, H1.rF, H1.rQ2F, H1.rQmod, H1.rQSh, H1.rEpsD, H1.rTwopi, H1.rWJT, H1.rWJP2,
     H1.rZpow, H1.rSMax, H1.rKa, H1.rTRec, H1.rMTay, H1.rLmP2, H1.rLmKmP2, H1.rRm, H1.rKpr,
     H1.rFftK, H1.rFftN, H1.rWBase, H1.rShiftOut, H1.rP, H1.rP2, H1.rPm1P2, H1.rDCls, H1.rRPh, rHsTgt1⟩
  obtain ⟨τ2, c2, d2, hc2, hp2, hOk2, hRes2, hfr2, ha2⟩ :=
    hsChkC_den E ρw (fun p => (hρ p).symm) τ1 (P := P) (R_m := r3Rm n) (t := Tgt % P) (wt := wt)
      H1.he H1.tabs hHsRegs1 (Nat.mod_lt _ hP0)
  have hc2_max : c2 ≤ hsChkCostMax n := hc2.trans (hsChkCost_le_max H1.hex.hDCls_le H1.hex.hRPh_le)
  have H2 : R3Pre E n b t aN u P τ2 :=
    H1.of_pres (fun y hy => hfr2 y (r3HsChk_nwr_pre (List.mem_append_left _ hy)))
      (fun a ha => ha2 a (by
        simp only [r3PreArrs, List.mem_cons, List.not_mem_nil, or_false] at ha
        rcases ha with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
        (by
          simp only [r3PreArrs, List.mem_cons, List.not_mem_nil, or_false] at ha
          rcases ha with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> omega))
  -- Step 3: `l5StageC`
  have hW_le : W ≤ 2 ^ (n / 1000 + b) := r3_sumW_le hn aN u H.ha
  have hTgt_le : Tgt ≤ 2 ^ (n / 1000 + b) := r3_tgt_le hn H.ht hj
  have hP_ks_cap : P * (5 * W + Tgt + 2) * (capR3 n + 1) < 2 ^ E.w := by
    have hks : 5 * W + Tgt + 2 ≤ 2 ^ (n / 1000 + b + 3) := by
      rw [pow_add]; norm_num; have := Nat.one_le_two_pow (n := n / 1000 + b); omega
    have hcap1 : capR3 n + 1 ≤ 2 ^ (4823794 * n / 10000000 + 2) := by unfold capR3; exact r3_succ le_rfl
    exact r3_pw (r3_mul (r3_mul hP_le hks) hcap1) (by omega)
  have hE_cap : E.A * (4 * capR3 n + 4) ≤ 2 ^ (E.w - 1) := by
    have h1 : 4 * capR3 n + 4 ≤ 2 ^ (4823794 * n / 10000000 + 4) := by
      unfold capR3; rw [show 4 * 2 ^ (4823794 * n / 10000000 + 1) + 4 = 4 * (2 ^ (4823794 * n / 10000000 + 1) + 1) by ring]
      exact r3_mono (r3_mul (show 4 ≤ 2 ^ 2 by norm_num) (r3_succ le_rfl)) (by omega)
    exact r3_pwA hA_ub h1 (by omega)
  obtain ⟨hLA_lt, hLA_mem, hLA_pos, hLA_le⟩ := r3LA_props n cNat
  obtain ⟨hLB_lt, hLB_mem, hLB_pos, hLB_le⟩ := r3LB_props n cNat
  obtain ⟨τ3, c3, d3, hc3, hp3, hArrFnd3, rFnd3, _, hFnd_le, hFnd_val, hEval_eq, hfr3, _⟩ :=
    l5StageC_den (E := E) ρw hρ n W Tgt P n (capR3 n) (r3LogCapN n) (r3LogExtN n) cNat LA LB τ2
      (by omega) hA (by omega) (mem_primeSet hPm).2.1.le (r3_pw (r3_mul hP_le hP_le) (by omega))
      hP_ks_cap (hpw (n + m + 4) (by unfold m mBlock cfgR3; dsimp only; omega))
      hE_cap (Nat.pow_le_pow_right (by norm_num) (by omega)) le_rfl
      (by have := r3_bitsFor_le (show 1 ≤ n by omega) (r3_mono hP_le (by omega)); omega)
      (by have := r3_bitsFor_le (show 1 ≤ n by omega) (r3_mono hP_le (by omega)); omega)
      (by unfold r3LogCapN; exact lt_of_le_of_lt (by omega : 4823794 * n / 10000000 + 2 ≤ n) (lt_trans Nat.lt_two_pow_self (hpw n (by omega))))
      (by unfold capR3 r3LogCapN; rw [show 4823794 * n / 10000000 + 2 = (4823794 * n / 10000000 + 1) + 1 by omega, pow_succ]; have := Nat.one_le_two_pow (n := 4823794 * n / 10000000 + 1); omega)
      rfl le_rfl H2.hNM_gt hLA_pos hLB_pos hLA_lt.nodup hLB_lt.nodup hLA_le hLB_le hLA_mem hLB_mem
      H2.r_l5N H2.r_l5m H2.r_l5f H2.r_l5P H2.r_l5Ka H2.r_l5LcP H2.r_l5Cap H2.r_l5Wtot
      H2.r_l5RM H2.r_l5NM H2.r_l5NA H2.r_l5NB H2.r_l5PowM H2.r_l5PowF
      ((hfr2 l5Tgt r3HsChk_nwr_tgt).trans rTgt1)
      H2.r_l5LogCap H2.r_l5LogExt H2.arrW H2.arrBin H2.arrA H2.arrB
  have hStage_arr : ∀ a, a ∉ r3Sa l5StageC → τ3.arr a = τ2.arr a := r3_den_arrF E l5StageC τ2 τ3 (by rw [d3])
  have hStage_pres_reg : ∀ y, y ∈ r3PreRegs ∨ y = hsOk ∨ y = hsA1 ∨ y = hsA2 → y ∉ wr l5StageC := fun y hy hm => by
    have h := of_decide_eq_true (List.all_eq_true.mp r3Stage_pres_regs y hm)
    rcases hy with hy | rfl | rfl | rfl
    · exact h.1 hy
    · exact h.2.1 rfl
    · exact h.2.2.1 rfl
    · exact h.2.2.2 rfl
  have hStage_pres_arr : ∀ a, a ∈ r3PreArrs ∨ a = aHsPhi → a ∉ r3Sa l5StageC := fun a ha hm => by
    have h := of_decide_eq_true (List.all_eq_true.mp r3Stage_pres_arrs a hm)
    rcases ha with ha | rfl
    · exact h.1 ha
    · exact h.2 rfl
  have H3 : R3Pre E n b t aN u P τ3 :=
    H2.of_pres (fun y hy => hfr3 y (hStage_pres_reg y (Or.inl (List.mem_append_left _ hy))))
      (fun a ha => hStage_arr a (hStage_pres_arr a (Or.inl ha)))
  have rOk3 : τ3.reg hsOk = τ2.reg hsOk := hfr3 hsOk (hStage_pres_reg hsOk (Or.inr (Or.inl rfl)))
  have rA1_3 : τ3.reg hsA1 = τ2.reg hsA1 := hfr3 hsA1 (hStage_pres_reg hsA1 (Or.inr (Or.inr (Or.inl rfl))))
  have rA2_3 : τ3.reg hsA2 = τ2.reg hsA2 := hfr3 hsA2 (hStage_pres_reg hsA2 (Or.inr (Or.inr (Or.inr rfl))))
  -- Step 4: `r3TgDecC`
  set chkP := hsEstProg (w := E.w) P (Tgt % P) wt
  set stP := l5StageProg (w := E.w) P m (n ^ 2) (l5ScheduleR3 n (sumSet cZ bp.M).card)
    (l5EvalR3 n blkM W Tgt P (capR3 n) cNat LA LB)
  set fnd := (l5EvalWordsR3 n m blkM W Tgt P (capR3 n) cNat LA LB
    (runP (seqL (l5ScheduleR3 n (sumSet cZ bp.M).card) fun k => l5DrawTrial P m (m1Layer cfgR3 m k) (n ^ 2)) ρw τ2.pos).1).1
  obtain ⟨τ4, c4, d4, hc4, hp4, hO4, H4, rj4⟩ :=
    r3TgDecC_den (E := E) τ3 H3 fnd (runP chkP ρw σ.pos).1
      (by rw [rOk3, ← hp1]; exact hOk2)
      (fun φ z hchk => by
        rw [hp1] at hRes2
        obtain ⟨hPhi2, A_out, rA1_2, rA2_2, hz_eq⟩ := hRes2 φ z hchk
        obtain ⟨hA1_b, hA2_b⟩ := r3_hsEstProg_Aout_abs H1.he ρw σ.pos φ z hchk A_out hz_eq
        exact ⟨fun i => by rw [hStage_arr aHsPhi (hStage_pres_arr aHsPhi (Or.inr rfl))]; exact hPhi2 i,
          A_out, rA1_3.trans rA1_2, rA2_3.trans rA2_2, hz_eq, hA1_b, hA2_b⟩)
      hArrFnd3 rFnd3 hFnd_le hFnd_val
  have hTrun_unfold : runP (r3Trun (w := E.w) aN t u P j) ρw σ.pos =
      ((runP chkP ρw σ.pos).1.elim false (fun r => l5DecR n (Qmod n) cZ bp r.1 r.2
        (runP stP ρw (runP chkP ρw σ.pos).2).1),
       (runP stP ρw (runP chkP ρw σ.pos).2).2) := by
    simp [r3Trun, l5TargetRun, chkP, stP, cNat, cZ, wt, m, bp, blkM, W, Tgt, LA, LB, runP_bind, runP_ret]
  have hSt_pos : (runP stP ρw (runP chkP ρw σ.pos).2).2 = τ3.pos := by
    simp only [stP, l5StageProg, runP_bind, runP_ret]; rw [hp3, hp2, hp1]
  have hSt_val : (runP stP ρw (runP chkP ρw σ.pos).2).1 = fnd.toFinset.image (decodeClWord n m blkM LA LB) := by
    simp only [stP, l5StageProg, runP_bind, runP_ret]; rw [← hp1, ← hp2, hEval_eq]
  refine ⟨τ4, c1 + (c2 + (c3 + c4)), den_seq d1 (den_seq d2 (den_seq d3 d4)),
    by unfold r3TgCost r3StageCost; omega,
    by rw [hTrun_unfold, hSt_pos, hp4],
    by rw [hTrun_unfold, hSt_val]; exact hO4, H4,
    by rw [rj4, hfr3 r3TgJ (hStage_pres_reg r3TgJ (Or.inl (by decide))),
        hfr2 r3TgJ (r3HsChk_nwr_pre (by decide)), hfr1 r3TgJ (by decide), rj]⟩

/-! ## 6. Full Target Loop (`r3AllC`), Prime Block (`r3BlkC`), & Main Branch (`r3MainS`) -/

private def r3TpSt {w : ℕ} (tr : ℕ → Prog (BitVec w) Bool) (ρ : ℕ → BitVec w) (r0 : ℕ) : ℕ → Bool × ℕ
  | 0 => (false, r0)
  | k + 1 => ((r3TpSt tr ρ r0 k).1 || (runP (tr k) ρ (r3TpSt tr ρ r0 k).2).1, (runP (tr k) ρ (r3TpSt tr ρ r0 k).2).2)

private theorem r3_tp_seqL {w : ℕ} (tr : ℕ → Prog (BitVec w) Bool) (ρ : ℕ → BitVec w) (r0 N : ℕ) :
    ∀ m k, k + m = N →
      ((r3TpSt tr ρ r0 k).1 || ((runP (seqL (List.range' k m) tr) ρ (r3TpSt tr ρ r0 k).2).1.any fun r => r.2)) =
          (r3TpSt tr ρ r0 N).1 ∧
        (runP (seqL (List.range' k m) tr) ρ (r3TpSt tr ρ r0 k).2).2 = (r3TpSt tr ρ r0 N).2
  | 0, k, hk => by subst hk; simp [seqL]
  | m + 1, k, hk => by
    obtain ⟨h1, h2⟩ := r3_tp_seqL tr ρ r0 N m (k + 1) (by omega)
    simp only [List.range'_succ, seqL, runP_bind, runP_ret, List.any_cons] at h1 h2 ⊢
    simp only [r3TpSt] at h1 h2
    exact ⟨by rw [← h1, Bool.or_assoc], h2⟩

private theorem r3_runP_allRun {w : ℕ} (Nv n : ℕ) (tr : ℕ → Prog (BitVec w) Bool) (ρ : ℕ → BitVec w) (r0 : ℕ) :
    runP (allRun Nv n tr) ρ r0 = r3TpSt tr ρ r0 (n * Nv + 1) := by
  obtain ⟨h1, h2⟩ := r3_tp_seqL tr ρ r0 (n * Nv + 1) (n * Nv + 1) 0 (by omega)
  simp only [r3TpSt, Bool.false_or] at h1 h2
  unfold allRun
  rw [runP_bind, runP_ret, List.range_eq_range', h1, h2]; rfl

private theorem r3_or_bool (a b : Bool) :
    ((if a then 1 else 0) ||| (if b then 1 else 0) : ℕ) = if (a || b) then 1 else 0 := by
  cases a <;> cases b <;> rfl

/-- All-targets execution theorem (`r3AllC_den`). -/
theorem r3AllC_den (ρw : ℕ → BitVec E.w) (hρ : ∀ p, E.ρ p = (ρw p).toNat)
    {n b t : ℕ} {aN : ℕ → ℕ} {u : Fin n → Fin (r3Nv n + 1)} {P : ℕ} [NeZero P]
    (σ : St) (H : R3Pre E n b t aN u P σ) (rN : σ.reg r3TpN = n * r3Nv n + 1) :
    ∃ τ c, den E r3AllC σ = (.ok τ, c) ∧ c ≤ (n * r3Nv n + 1) * (r3TgCost n + 9) + 5 ∧
      τ.pos = (runP (allRun (r3Nv n) n (r3Trun (w := E.w) aN t u P)) ρw σ.pos).2 ∧
      τ.reg r3TpV = (if (runP (allRun (r3Nv n) n (r3Trun (w := E.w) aN t u P)) ρw σ.pos).1 then 1 else 0) := by
  have hn := H.hn; have hw := H.hw
  have h1w : 1 < 2 ^ E.w := Nat.one_lt_two_pow (by omega)
  have hNw : n * r3Nv n + 1 < 2 ^ E.w :=
    r3_pw ((Nat.le_mul_of_pos_left _ (by omega : 0 < n)).trans (r3_nCw_le hn)) (by omega)
  set σ1 := σ.set r3TpV 0
  have d0 : den E (.asg r3TpV (.k 0)) σ = (.ok σ1, 2) := by simp [den, ev, sf, ecost, σ1]
  have hPre_set' : ∀ τ y v, (y = r3TpJ ∨ y = r3TpV ∨ y = r3TgJ) → R3Pre E n b t aN u P τ →
      R3Pre E n b t aN u P (τ.set y v) := fun τ y v hy Hτ =>
    Hτ.of_pres (fun r hr => by
      have hne : r ≠ y := by
        rcases hy with rfl | rfl | rfl <;>
          (intro h; subst h; simp [r3PreCoreRegs] at hr)
      simp [hne]) (fun _ _ => rfl)
  let tr := r3Trun (w := E.w) aN t u P
  let I : ℕ → St → Prop := fun k τ => R3Pre E n b t aN u P τ ∧
    τ.pos = (r3TpSt tr ρw σ.pos k).2 ∧
    τ.reg r3TpV = (if (r3TpSt tr ρw σ.pos k).1 then 1 else 0) ∧
    τ.reg r3TpN = n * r3Nv n + 1
  obtain ⟨τ, c', hr, hc, hI⟩ := rep_inv (E := E)
    (s := .seq (.asg r3TgJ (.r r3TpJ)) (.seq r3TgC (.asg r3TpV (.bin .or (.r r3TpV) (.r dO)))))
    (c := r3TpJ) (n := r3TpN) (σ := σ1) (by simp [σ1, rN, hNw]) (r3TgCost n + 6) I
    ⟨hPre_set' σ r3TpV 0 (Or.inr (Or.inl rfl)) H, by simp [σ1, r3TpSt], by simp [σ1, r3TpSt], by simp [σ1, rN]⟩
    (by
      intro k hk τ ⟨hτP, hτp, hτV, hτN⟩
      have hk' : k < n * r3Nv n + 1 := by simpa [σ1, rN] using hk
      have hkw : k < 2 ^ E.w := lt_trans hk' hNw
      set τ0 := τ.set r3TpJ k
      set τ1 := τ0.set r3TgJ k
      have e1 : den E (.asg r3TgJ (.r r3TpJ)) τ0 = (.ok τ1, 2) :=
        al_asg rfl (by simp [ev, τ0, Nat.mod_eq_of_lt hkw])
      have hP1 : R3Pre E n b t aN u P τ1 := hPre_set' _ _ _ (Or.inr (Or.inr rfl)) (hPre_set' _ _ _ (Or.inl rfl) hτP)
      obtain ⟨τ2, ct, hdt, hct, hpt, hvt, hP2, -⟩ := r3TgC_den (E := E) (j := k) ρw hρ τ1 hP1 (by simp [τ1]) (by omega)
      have hV2 : τ2.reg r3TpV = (if (r3TpSt tr ρw σ.pos k).1 then 1 else 0) := by
        rw [den_frame (E := E) r3TgC τ1 τ2 (by rw [hdt]) r3TpV (r3TgC_nwr_pre_ne_l5P (by decide) (by decide))]; simp [τ1, τ0, hτV]
      have hN2 : τ2.reg r3TpN = n * r3Nv n + 1 := by
        rw [den_frame (E := E) r3TgC τ1 τ2 (by rw [hdt]) r3TpN (r3TgC_nwr_pre_ne_l5P (by decide) (by decide))]; simp [τ1, τ0, hτN]
      have hblt : ∀ b : Bool, (if b then 1 else 0 : ℕ) < 2 ^ E.w := fun b => by
        cases b
        · exact Nat.two_pow_pos _
        · exact h1w
      set b1 := (r3TpSt tr ρw σ.pos k).1
      set b2 := (runP (tr k) ρw (r3TpSt tr ρw σ.pos k).2).1
      have hvt' : τ2.reg dO = (if b2 then 1 else 0) := by
        simpa only [b2, show τ1.pos = (r3TpSt tr ρw σ.pos k).2 from hτp] using hvt
      set τ3 := τ2.set r3TpV (if (b1 || b2) then 1 else 0)
      have e3 : den E (.asg r3TpV (.bin .or (.r r3TpV) (.r dO))) τ2 = (.ok τ3, 4) :=
        al_asg rfl (by
          simp only [ev, hV2, hvt', Nat.mod_eq_of_lt (hblt b1), Nat.mod_eq_of_lt (hblt b2), opv, r3_or_bool,
            Nat.mod_eq_of_lt (hblt (b1 || b2))])
      refine ⟨τ3, 2 + (ct + 4), den_seq e1 (den_seq hdt e3), by omega,
        hPre_set' τ2 r3TpV _ (Or.inr (Or.inl rfl)) hP2,
        by simp only [τ3, St.set_pos, hpt, show τ1.pos = (r3TpSt tr ρw σ.pos k).2 from hτp, r3TpSt, tr],
        by simp [τ3, r3TpSt, b1, b2], by simp [τ3, hN2]⟩)
  have hN1 : σ1.reg r3TpN = n * r3Nv n + 1 := by simp [σ1, rN]
  rw [hN1] at hr hc hI
  have hcost : r3TgCost n + 6 + 3 = r3TgCost n + 9 := by omega
  rw [hcost] at hc
  refine ⟨τ.set r3TpJ (n * r3Nv n + 1), 2 + c', den_seq d0 hr, by omega,
    by rw [r3_runP_allRun]; exact hI.2.1,
    by rw [r3_runP_allRun]; simpa [tr] using hI.2.2.1⟩

private theorem r3_unifSet_acc {w : ℕ} (ρ : ℕ → BitVec w) (A : ℕ → Bool) (L : ℕ) :
    ∀ K p x, (runP (unifSet (w := w) A L K) ρ p).1 = some x → A x = true
  | 0, _, _, h => by simp [unifSet] at h
  | K + 1, p, x, h => by
    rw [al_runP_unifSet_succ] at h
    split_ifs at h with hA
    · simp only [Option.some.injEq] at h; subst h; exact hA
    · exact r3_unifSet_acc ρ A L K (p + 1) x h

/-- Prime-block execution theorem (`r3BlkC_den`). -/
theorem r3BlkC_den (ρw : ℕ → BitVec E.w) (hρ : ∀ p, E.ρ p = (ρw p).toNat)
    {n b t : ℕ} {aN : ℕ → ℕ} {u : Fin n → Fin (r3Nv n + 1)} (σ : St)
    (hn : 2 ^ 100 ≤ n) (hA : 1 ≤ E.A) (hA_ub : E.A ≤ 2 ^ 12) (hw : 4 * n + 4 * b + 7 ≤ E.w)
    (hbig : 12 * n ≤ 25 * b) (ha : ∀ i < n, aN i < 2 ^ b) (ht : t < 2 ^ b)
    (hEnv : ∀ P ∈ primeSet (r3L0 n) (r3k0 n), HsEnv E n P (r3Rm n) ∧ R3EnvExtra E n P)
    (hNM_gt : 2 ^ (mBlock cfgR3 n - 18 * n / 1000) <
      (sumSet (fun i : Fin n => (r3cN aN u i.val : ℤ))
        (bpOf n (mBlock cfgR3 n) (fun i => (r3cN aN u i.val : ℤ))).M).card)
    (hIni : R3IniPost E n t aN σ) (hu : ∀ i : Fin n, σ.arr 2206 i.val = (u i).val) :
    ∃ c, den E r3BlkC σ =
        (.halt (runP (Prog.bind (primeDraw (w := E.w) (r3L0 n) (r3k0 n) (r3K0 n)) fun optP =>
          optP.elim (ret false) fun P =>
            if hP : P = 0 then ret false else
              haveI : NeZero P := ⟨hP⟩
              allRun (r3Nv n) n (r3Trun (w := E.w) aN t u P)) ρw σ.pos).1, c) ∧
      c ≤ r3K0 n * (40 * r3R0 n + 63) + r3SuCost n + (n * r3Nv n + 1) * (r3TgCost n + 9) + 60 := by
  have hn20 : 2 ^ 20 ≤ n := le_trans (by norm_num) hn
  have hρ' : ∀ p, (ρw p).toNat = E.ρ p := fun p => (hρ p).symm
  have hρw : ∀ p, E.ρ p < 2 ^ E.w := fun p => by rw [hρ p]; exact (ρw p).isLt
  have hpw : ∀ k, k ≤ 4 * n + 4 * b + 6 → 2 ^ k < 2 ^ E.w := fun k hk =>
    Nat.pow_lt_pow_right (by norm_num) (by omega)
  have h1w : 1 < 2 ^ E.w := Nat.one_lt_two_pow (by omega)
  have hL0k0_le : r3L0 n + r3k0 n ≤ n := by
    have := r3_log2_small n hn20; unfold r3L0 Liu5.L0R3 r3k0 k0R3; omega
  have hAw : 2 ^ r3L0 n < 2 ^ E.w := hpw (r3L0 n) (by omega)
  have hBw : 2 ^ (r3L0 n + r3k0 n) + 2 < 2 ^ E.w := by
    have : 2 ^ (r3L0 n + r3k0 n) + 2 ≤ 2 ^ (n + 1) := by
      rw [pow_succ]
      have h1 := Nat.pow_le_pow_right (n := 2) (by norm_num) hL0k0_le
      have h2 : 2 ^ 2 ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    exact lt_of_le_of_lt this (hpw (n + 1) (by omega))
  have hRw : (r3R0 n + 2) * (r3R0 n + 2) < 2 ^ E.w := by
    have h1 : r3R0 n + 2 ≤ 2 ^ ((r3L0 n + r3k0 n) / 2 + 2) := by
      unfold r3R0
      have hpow : 2 ^ ((r3L0 n + r3k0 n) / 2 + 2) = 2 * 2 ^ ((r3L0 n + r3k0 n) / 2 + 1) := by ring
      have hpos : 2 ≤ 2 ^ ((r3L0 n + r3k0 n) / 2 + 1) := by
        simpa using Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) (by omega : 1 ≤ (r3L0 n + r3k0 n) / 2 + 1)
      omega
    exact r3_pw (r3_mul h1 h1) (by omega)
  have hRB : 2 ^ (r3L0 n + r3k0 n) < (r3R0 n + 2) * (r3R0 n + 2) := by
    unfold r3R0
    have h1 : 2 ^ (r3L0 n + r3k0 n) < 2 ^ ((r3L0 n + r3k0 n) / 2 + 1) * 2 ^ ((r3L0 n + r3k0 n) / 2 + 1) := by
      rw [← pow_add]; exact Nat.pow_lt_pow_right (by norm_num) (by omega)
    have h2 : 2 ^ ((r3L0 n + r3k0 n) / 2 + 1) * 2 ^ ((r3L0 n + r3k0 n) / 2 + 1) ≤
        (2 ^ ((r3L0 n + r3k0 n) / 2 + 1) + 2) * (2 ^ ((r3L0 n + r3k0 n) / 2 + 1) + 2) :=
      Nat.mul_le_mul (by omega) (by omega)
    omega
  have hKw : r3K0 n < 2 ^ E.w := by
    unfold r3K0; have hnn : n ≤ 2 ^ n := Nat.lt_two_pow_self.le
    exact r3_pw (e := 2 * n) (by rw [sq, two_mul, pow_add]; exact Nat.mul_le_mul hnn hnn) (by omega)
  have hR0_w : r3R0 n < 2 ^ E.w := by unfold r3R0; exact hpw _ (by omega)
  set b01 := σ.set aqA (2 ^ r3L0 n)
  set b02 := b01.set aqB (2 ^ (r3L0 n + r3k0 n))
  set b03 := b02.set aqR (r3R0 n)
  set σ1 := b03.set aqK (r3K0 n)
  have dLoad : den E r3BlkLoadC σ = (.ok σ1, 8) := by
    have a1 : den E (.asg aqA (.r 1807)) σ = (.ok b01, 2) := al_asg rfl (by simp [ev, hIni.t_tA, Nat.mod_eq_of_lt hAw])
    have a2 : den E (.asg aqB (.r 1808)) b01 = (.ok b02, 2) := al_asg rfl (by simp [ev, b01, hIni.t_tB, Nat.mod_eq_of_lt (by omega : 2 ^ (r3L0 n + r3k0 n) < 2 ^ E.w)])
    have a3 : den E (.asg aqR (.r 1809)) b02 = (.ok b03, 2) := al_asg rfl (by simp [ev, b02, b01, hIni.t_tR, Nat.mod_eq_of_lt hR0_w])
    have a4 : den E (.asg aqK (.r 1810)) b03 = (.ok σ1, 2) := al_asg rfl (by simp [ev, b03, b02, b01, hIni.t_tK, show r3K0 n = n ^ 2 from rfl, Nat.mod_eq_of_lt (show n ^ 2 < 2 ^ E.w from hKw)])
    exact den_seq a1 (den_seq a2 (den_seq a3 a4))
  obtain ⟨τ, cp, dPrime, hcp, hpP, hPF, hPV, hPfr, hPa⟩ :=
    primeC_den (E := E) ρw hρ' σ1 (r3L0 n) (r3k0 n) (r3R0 n) (r3K0 n) (by omega)
      (by simp [σ1, b03, b02, b01]) (by simp [σ1, b03, b02]) (by simp [σ1, b03]) (by simp [σ1]) hKw hBw hRw hRB hρw
  rw [show σ1.pos = σ.pos from rfl] at hpP hPF hPV
  have hPre_prime : ∀ r ∈ r3IniKeepRegs, τ.reg r = σ.reg r := fun r hr => by
    rw [hPfr r (r3_nwr_of_all r3Prime_pres_ini hr)]
    have hne : r ≠ aqA ∧ r ≠ aqB ∧ r ≠ aqR ∧ r ≠ aqK := by
      simp only [r3IniKeepRegs, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    simp [σ1, b03, b02, b01, hne.1, hne.2.1, hne.2.2.1, hne.2.2.2]
  have hPa_eq : τ.arr = σ.arr := hPa
  rw [runP_bind]
  revert hPF hPV
  rcases hoP : (runP (primeDraw (w := E.w) (r3L0 n) (r3k0 n) (r3K0 n)) ρw σ.pos).1 with _ | P
  · intro hPF _
    simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at hPF
    simp only [Option.elim_none, runP_ret]
    have hite : den E (.ite (.r aqF) (.k 1) (.halt false)
        (.seq (.asg r3TpP (.r aqV)) (.seq r3SuCode (.seq r3AllC (.ite (.r r3TpV) (.k 1) (.halt false) (.halt true)))))) τ = (.halt false, 6) := by
      have := l5_den_ite_t (E := E) (σ := τ) (e1 := .r aqF) (e2 := .k 1) (s1 := .halt false)
        (s2 := .seq (.asg r3TpP (.r aqV)) (.seq r3SuCode (.seq r3AllC (.ite (.r r3TpV) (.k 1) (.halt false) (.halt true)))))
        rfl rfl (by simp [ev, hPF, Nat.mod_eq_of_lt h1w]) (rfl : den E (.halt false) τ = (.halt false, 1))
      simpa [ecost, cc_one] using this
    refine ⟨8 + cp + 6, ?_, by omega⟩
    unfold r3BlkC; rw [den_seq_ok (den_seq dLoad dPrime), hite]
  · intro hPF hPV
    simp only [Option.isSome_some, ↓reduceIte] at hPF
    have hPm : P ∈ primeSet (r3L0 n) (r3k0 n) := by
      rw [runP_primeDraw] at hoP
      rcases hx : (runP (unifSet (w := E.w) (primeAcc (r3L0 n) (r3k0 n)) (r3L0 n + r3k0 n) (r3K0 n)) ρw σ.pos).1 with _ | x
      · rw [hx] at hoP; simp at hoP
      · rw [hx] at hoP; simp only [Option.map_some, Option.some.injEq] at hoP; subst hoP
        have hA' := r3_unifSet_acc ρw _ _ (r3K0 n) σ.pos x hx
        rw [← accSet_prime]; refine Finset.mem_image.mpr ⟨x, ?_, rfl⟩
        simp only [primeAcc, decide_eq_true_eq] at hA'
        simp only [accSet, Finset.mem_filter, Finset.mem_range, primeAcc, decide_eq_true_eq]
        exact ⟨Nat.lt_of_lt_of_le hA'.1 (Nat.sub_le _ _), hA'⟩
    have hPne : P ≠ 0 := (mem_primeSet hPm).1.ne_zero
    have : NeZero P := ⟨hPne⟩
    have hPw : P < 2 ^ E.w := r3_pw (r3_P_le n hn20 hPm) (by omega)
    have hV' : τ.reg aqV = P := hPV P rfl
    set τ1 := τ.set r3TpP P
    have dTpP : den E (.asg r3TpP (.r aqV)) τ = (.ok τ1, 2) :=
      al_asg rfl (by simp [ev, hV', Nat.mod_eq_of_lt hPw])
    have hIni1 : R3IniPost E n t aN τ1 := {
      r0 := by simp [τ1, hPre_prime 0 (by decide), hIni.r0],
      r1 := by simp [τ1, hPre_prime 1 (by decide), hIni.r1],
      rn := by simp [τ1, hPre_prime 2000 (by decide), hIni.rn],
      rt := by simp [τ1, hPre_prime 2005 (by decide), hIni.rt],
      hin := fun j hj => by rw [show τ1.arr = σ.arr from hPa_eq]; exact hIni.hin j hj,
      tabP := fun j hj => by rw [show τ1.arr = σ.arr from hPa_eq]; exact hIni.tabP j hj,
      hE16 := fun j hj => by rw [show τ1.arr = σ.arr from hPa_eq]; exact hIni.hE16 j hj,
      hWJ := fun j hj => by rw [show τ1.arr = σ.arr from hPa_eq]; exact hIni.hWJ j hj,
      hWJP := fun j hj => by rw [show τ1.arr = σ.arr from hPa_eq]; exact hIni.hWJP j hj,
      hRs := fun s hs => by rw [show τ1.arr = σ.arr from hPa_eq]; exact hIni.hRs s hs,
      fix := hIni.fix.of (by simp [τ1, hPre_prime 510 (by decide)]) (by simp [τ1, hPre_prime 511 (by decide)])
        (by simp [τ1, hPre_prime 512 (by decide)]) (by simp [τ1, hPre_prime 513 (by decide)]),
      rN := by simp [τ1, hPre_prime hsN (by decide), hIni.rN],
      rF := by simp [τ1, hPre_prime hsF (by decide), hIni.rF],
      rQ2F := by simp [τ1, hPre_prime hsQ2F (by decide), hIni.rQ2F],
      rQmod := by simp [τ1, hPre_prime hsQmod (by decide), hIni.rQmod],
      rQSh := by simp [τ1, hPre_prime hsQShift (by decide), hIni.rQSh],
      rEpsD := by simp [τ1, hPre_prime hsEpsD (by decide), hIni.rEpsD],
      rTwopi := by simp [τ1, hPre_prime hsTwopi (by decide), hIni.rTwopi],
      rWJT := by simp [τ1, hPre_prime hsWJT (by decide), hIni.rWJT],
      rWJP2 := by simp [τ1, hPre_prime hsWJP2 (by decide), hIni.rWJP2],
      rZpow := by simp [τ1, hPre_prime hsZpow (by decide), hIni.rZpow],
      rSMax := by simp [τ1, hPre_prime hsSMax (by decide), hIni.rSMax],
      rKa := by simp [τ1, hPre_prime hsKa (by decide), hIni.rKa],
      rTRec := by simp [τ1, hPre_prime hsTRec (by decide), hIni.rTRec],
      rMTay := by simp [τ1, hPre_prime hsMTay (by decide), hIni.rMTay],
      rLmP2 := by simp [τ1, hPre_prime hsLmP2 (by decide), hIni.rLmP2],
      rLmKmP2 := by simp [τ1, hPre_prime hsLmKmP2 (by decide), hIni.rLmKmP2],
      rRm := by simp [τ1, hPre_prime hsRm (by decide), hIni.rRm],
      rKpr := by simp [τ1, hPre_prime hsKpr (by decide), hIni.rKpr],
      rFftK := by simp [τ1, hPre_prime hsFftK (by decide), hIni.rFftK],
      rFftN := by simp [τ1, hPre_prime hsFftN (by decide), hIni.rFftN],
      rWBase := by simp [τ1, hPre_prime hsWBase (by decide), hIni.rWBase],
      rShiftOut := by simp [τ1, hPre_prime hsShiftOut (by decide), hIni.rShiftOut],
      rDGR3 := by simp [τ1, hPre_prime hsDGR3 (by decide), hIni.rDGR3],
      rSkTot := by simp [τ1, hPre_prime hsSkTot (by decide), hIni.rSkTot],
      t_svF := by simp [τ1, hPre_prime 1712 (by decide), hIni.t_svF],
      t_svQ := by simp [τ1, hPre_prime 1713 (by decide), hIni.t_svQ],
      t_svL := by simp [τ1, hPre_prime 1714 (by decide), hIni.t_svL],
      t_svDG := by simp [τ1, hPre_prime 1715 (by decide), hIni.t_svDG],
      t_tpN := by simp [τ1, hPre_prime 1801 (by decide), hIni.t_tpN],
      t_VM := by simp [τ1, hPre_prime 1803 (by decide), hIni.t_VM],
      t_VL := by simp [τ1, hPre_prime 1804 (by decide), hIni.t_VL],
      t_VK := by simp [τ1, hPre_prime 1805 (by decide), hIni.t_VK],
      t_Vn := by simp [τ1, hPre_prime 1806 (by decide), hIni.t_Vn],
      t_tA := by simp [τ1, hPre_prime 1807 (by decide), hIni.t_tA],
      t_tB := by simp [τ1, hPre_prime 1808 (by decide), hIni.t_tB],
      t_tR := by simp [τ1, hPre_prime 1809 (by decide), hIni.t_tR],
      t_tK := by simp [τ1, hPre_prime 1810 (by decide), hIni.t_tK],
      t_sCs := by simp [τ1, hPre_prime 1900 (by decide), hIni.t_sCs],
      t_sCap := by simp [τ1, hPre_prime 1901 (by decide), hIni.t_sCap],
      t_sLogCap := by simp [τ1, hPre_prime 1902 (by decide), hIni.t_sLogCap],
      t_sLogExt := by simp [τ1, hPre_prime 1903 (by decide), hIni.t_sLogExt],
      t_sm := by simp [τ1, hPre_prime 1904 (by decide), hIni.t_sm],
      t_sf := by simp [τ1, hPre_prime 1905 (by decide), hIni.t_sf],
      t_sKa := by simp [τ1, hPre_prime 1906 (by decide), hIni.t_sKa],
      t_sCapM := by simp [τ1, hPre_prime 1907 (by decide), hIni.t_sCapM],
      t_sCw := by simp [τ1, hPre_prime 1910 (by decide), hIni.t_sCw] }
    obtain ⟨heP, hexP⟩ := hEnv P hPm
    obtain ⟨τ2, csu, dsu, hcsu, hPre2, rN2, hp2⟩ :=
      r3SuCode_den (E := E) aN u P τ1 hn hA hA_ub hw hbig ha ht hPm heP hexP hNM_gt hIni1 (by simp [τ1])
        (fun i => by rw [show τ1.arr = σ.arr from hPa_eq]; exact hu i)
    obtain ⟨τ3, call, dall, hcall, _, hV3⟩ := r3AllC_den (E := E) ρw hρ τ2 hPre2 rN2
    have hp2' : τ2.pos = (runP (primeDraw (w := E.w) (r3L0 n) (r3k0 n) (r3K0 n)) ρw σ.pos).2 := by
      rw [hp2]; exact hpP
    rw [hp2'] at hV3
    set ans := (runP (allRun (r3Nv n) n (r3Trun (w := E.w) aN t u P)) ρw
      (runP (primeDraw (w := E.w) (r3L0 n) (r3k0 n) (r3K0 n)) ρw σ.pos).2).1
    have hiteV : ∃ cv, den E (.ite (.r r3TpV) (.k 1) (.halt false) (.halt true)) τ3 = (.halt ans, cv) ∧ cv ≤ 7 := by
      cases hans : ans
      · rw [hans] at hV3; simp only [Bool.false_eq_true, ↓reduceIte] at hV3
        refine ⟨_, l5_den_ite_t (E := E) (σ := τ3) (e1 := .r r3TpV) (e2 := .k 1) rfl rfl
          (by simp [ev, hV3, Nat.mod_eq_of_lt h1w]) rfl, by simp [ecost, cc_one]⟩
      · rw [hans] at hV3; simp only [↓reduceIte] at hV3
        refine ⟨_, l5_den_ite_f (E := E) (σ := τ3) (e1 := .r r3TpV) (e2 := .k 1) rfl rfl
          (by simp [ev, hV3, Nat.mod_eq_of_lt h1w]) rfl, by simp [ecost, cc_one]⟩
    obtain ⟨cv, hdenV, hcv⟩ := hiteV
    have hbody : den E (.seq (.asg r3TpP (.r aqV)) (.seq r3SuCode (.seq r3AllC (.ite (.r r3TpV) (.k 1) (.halt false) (.halt true))))) τ =
        (.halt ans, 2 + (csu + (call + cv))) := by
      rw [den_seq_ok dTpP, den_seq_ok dsu, den_seq_ok dall, hdenV]
    have hiteF := l5_den_ite_f (E := E) (σ := τ) (e1 := .r aqF) (e2 := .k 1) (s1 := .halt false) rfl rfl
      (by simp [ev, hPF, Nat.mod_eq_of_lt h1w]) hbody
    simp only [Option.elim_some, hPne, ↓reduceDIte]
    refine ⟨8 + cp + (ecost (.r aqF) + ecost (.k 1) + 2 + (2 + (csu + (call + cv)))), ?_, ?_⟩
    · unfold r3BlkC; rw [den_seq_ok (den_seq dLoad dPrime), hiteF]
    · simp only [ecost, cc_one]; omega

/-- **Main-branch execution theorem**: `r3MainS` halts with `(runP (r3FullRun aN t) ρw 0).1` in
at most `r3MainCost n` steps on every tape `ρw` and every input with `12 * n ≤ 25 * b`. -/
theorem r3MainS_hl (ρw : ℕ → BitVec E.w) (hρ : ∀ p, E.ρ p = (ρw p).toNat)
    {n b t : ℕ} (hT : TLay E) (hA : 2300 ≤ E.A) (hA_ub : E.A ≤ 2 ^ 12) (hS : bB ≤ E.S)
    (hn : 2 ^ 100 ≤ n) (hw : 4 * n + 4 * b + 7 ≤ E.w) (hbig : 12 * n ≤ 25 * b)
    (hEnv : ∀ P ∈ primeSet (r3L0 n) (r3k0 n), HsEnv E n P (r3Rm n) ∧ R3EnvExtra E n P)
    (aN : ℕ → ℕ) (ha : ∀ i < n, aN i < 2 ^ b) (ht : t < 2 ^ b)
    (m : St) (m0 : m.reg 0 = 0) (m1 : m.reg 1 = 1) (mn : m.reg 2000 = n) (mt : m.reg 2005 = t)
    (ma : ∀ i < n, m.arr 2200 i = aN i) (mp : m.pos = 0) :
    Hl E r3MainS m (runP (r3FullRun (w := E.w) (n := n) aN t) ρw 0).1 (r3MainCost n) := by
  have hA1 : 1 ≤ E.A := by omega
  have hρ' : ∀ p, (ρw p).toNat = E.ρ p := fun p => (hρ p).symm
  have hpw : ∀ k, k ≤ 4 * n + 4 * b + 6 → 2 ^ k < 2 ^ E.w := fun k hk =>
    Nat.pow_lt_pow_right (by norm_num) (by omega)
  have hnn : n ≤ 2 ^ n := Nat.lt_two_pow_self.le
  -- 1. `r3IniC`
  obtain ⟨τ1, c1, d1, hc1, hIni1, _, hp1⟩ :=
    r3IniC_den (E := E) n b t aN m hn hA1 hA_ub hw hbig ht m0 m1 mn mt ma
  have hwf1 : WFc E r3IniC := wfcB_ok hA hS _ r3IniC_wfB
  obtain ⟨m1s, hok1, hag1⟩ := den_Ok hT hwf1 m0 m1 d1
  have hR1 : ∀ y, y < 3000 → m1s.reg y = τ1.reg y := fun y hy => hag1.2.2 y (by unfold isT tB; omega)
  have hIni1s : R3IniPost E n t aN m1s := {
    r0 := (hR1 0 (by norm_num)).trans hIni1.r0, r1 := (hR1 1 (by norm_num)).trans hIni1.r1,
    rn := (hR1 2000 (by norm_num)).trans hIni1.rn, rt := (hR1 2005 (by norm_num)).trans hIni1.rt,
    hin := fun j hj => by rw [hag1.1]; exact hIni1.hin j hj,
    tabP := fun j hj => by rw [hag1.1]; exact hIni1.tabP j hj,
    hE16 := fun j hj => by rw [hag1.1]; exact hIni1.hE16 j hj,
    hWJ := fun j hj => by rw [hag1.1]; exact hIni1.hWJ j hj,
    hWJP := fun j hj => by rw [hag1.1]; exact hIni1.hWJP j hj,
    hRs := fun s hs => by rw [hag1.1]; exact hIni1.hRs s hs,
    fix := hIni1.fix.of (hR1 510 (by norm_num)) (hR1 511 (by norm_num)) (hR1 512 (by norm_num)) (hR1 513 (by norm_num)),
    rN := (hR1 hsN (by norm_num)).trans hIni1.rN, rF := (hR1 hsF (by norm_num)).trans hIni1.rF,
    rQ2F := (hR1 hsQ2F (by norm_num)).trans hIni1.rQ2F, rQmod := (hR1 hsQmod (by norm_num)).trans hIni1.rQmod,
    rQSh := (hR1 hsQShift (by norm_num)).trans hIni1.rQSh, rEpsD := (hR1 hsEpsD (by norm_num)).trans hIni1.rEpsD,
    rTwopi := (hR1 hsTwopi (by norm_num)).trans hIni1.rTwopi, rWJT := (hR1 hsWJT (by norm_num)).trans hIni1.rWJT,
    rWJP2 := (hR1 hsWJP2 (by norm_num)).trans hIni1.rWJP2, rZpow := (hR1 hsZpow (by norm_num)).trans hIni1.rZpow,
    rSMax := (hR1 hsSMax (by norm_num)).trans hIni1.rSMax, rKa := (hR1 hsKa (by norm_num)).trans hIni1.rKa,
    rTRec := (hR1 hsTRec (by norm_num)).trans hIni1.rTRec, rMTay := (hR1 hsMTay (by norm_num)).trans hIni1.rMTay,
    rLmP2 := (hR1 hsLmP2 (by norm_num)).trans hIni1.rLmP2, rLmKmP2 := (hR1 hsLmKmP2 (by norm_num)).trans hIni1.rLmKmP2,
    rRm := (hR1 hsRm (by norm_num)).trans hIni1.rRm, rKpr := (hR1 hsKpr (by norm_num)).trans hIni1.rKpr,
    rFftK := (hR1 hsFftK (by norm_num)).trans hIni1.rFftK, rFftN := (hR1 hsFftN (by norm_num)).trans hIni1.rFftN,
    rWBase := (hR1 hsWBase (by norm_num)).trans hIni1.rWBase, rShiftOut := (hR1 hsShiftOut (by norm_num)).trans hIni1.rShiftOut,
    rDGR3 := (hR1 hsDGR3 (by norm_num)).trans hIni1.rDGR3, rSkTot := (hR1 hsSkTot (by norm_num)).trans hIni1.rSkTot,
    t_svF := (hR1 1712 (by norm_num)).trans hIni1.t_svF, t_svQ := (hR1 1713 (by norm_num)).trans hIni1.t_svQ,
    t_svL := (hR1 1714 (by norm_num)).trans hIni1.t_svL, t_svDG := (hR1 1715 (by norm_num)).trans hIni1.t_svDG,
    t_tpN := (hR1 1801 (by norm_num)).trans hIni1.t_tpN,
    t_VM := (hR1 1803 (by norm_num)).trans hIni1.t_VM, t_VL := (hR1 1804 (by norm_num)).trans hIni1.t_VL,
    t_VK := (hR1 1805 (by norm_num)).trans hIni1.t_VK, t_Vn := (hR1 1806 (by norm_num)).trans hIni1.t_Vn,
    t_tA := (hR1 1807 (by norm_num)).trans hIni1.t_tA, t_tB := (hR1 1808 (by norm_num)).trans hIni1.t_tB,
    t_tR := (hR1 1809 (by norm_num)).trans hIni1.t_tR, t_tK := (hR1 1810 (by norm_num)).trans hIni1.t_tK,
    t_sCs := (hR1 1900 (by norm_num)).trans hIni1.t_sCs, t_sCap := (hR1 1901 (by norm_num)).trans hIni1.t_sCap,
    t_sLogCap := (hR1 1902 (by norm_num)).trans hIni1.t_sLogCap, t_sLogExt := (hR1 1903 (by norm_num)).trans hIni1.t_sLogExt,
    t_sm := (hR1 1904 (by norm_num)).trans hIni1.t_sm, t_sf := (hR1 1905 (by norm_num)).trans hIni1.t_sf,
    t_sKa := (hR1 1906 (by norm_num)).trans hIni1.t_sKa, t_sCapM := (hR1 1907 (by norm_num)).trans hIni1.t_sCapM,
    t_sCw := (hR1 1910 (by norm_num)).trans hIni1.t_sCw }
  have hp1s : m1s.pos = 0 := by rw [hag1.2.1, hp1, mp]
  -- 2. `l5MitmC`
  have hSumA_w : ∑ j ∈ range n, aN j < 2 ^ E.w := by
    have h1 : ∑ j ∈ range n, aN j ≤ n * 2 ^ b :=
      (sum_le_sum fun j hj => (ha j (mem_range.mp hj)).le).trans (by simp)
    exact r3_pw (h1.trans (r3_mul hnn le_rfl)) (by omega)
  have hAn : E.A * (n + 1) ≤ 2 ^ (E.w - 1) := r3_pwA hA_ub (r3_succ hnn) (by omega)
  have hA2m : E.A * (4 * 2 ^ mBlock cfgR3 n + 4) ≤ 2 ^ (E.w - 1) := by
    have h1 : 4 * 2 ^ mBlock cfgR3 n + 4 ≤ 2 ^ (mBlock cfgR3 n + 3) := by
      rw [pow_add]; have := Nat.one_le_two_pow (n := mBlock cfgR3 n); omega
    exact r3_pwA hA_ub h1 (by unfold mBlock cfgR3; dsimp only; omega)
  have hAM : E.A * (4 * (l5CapMitm n * 2 ^ ((n - 2 * mBlock cfgR3 n) / 2 + 2)) + 2 * l5CapMitm n +
      2 * 2 ^ ((n - 2 * mBlock cfgR3 n) / 2 + 2) + 8) ≤ 2 ^ (E.w - 1) := by
    have h1 : l5CapMitm n ≤ 2 ^ (mBlock cfgR3 n) := by
      unfold l5CapMitm; exact Nat.pow_le_pow_right (by norm_num) (Nat.sub_le _ _)
    have h2 : l5CapMitm n * 2 ^ ((n - 2 * mBlock cfgR3 n) / 2 + 2) ≤ 2 ^ (n / 2 + 3) :=
      r3_mono (r3_mul h1 le_rfl) (by unfold mBlock cfgR3; dsimp only; omega)
    have h3 : 4 * (l5CapMitm n * 2 ^ ((n - 2 * mBlock cfgR3 n) / 2 + 2)) + 2 * l5CapMitm n +
        2 * 2 ^ ((n - 2 * mBlock cfgR3 n) / 2 + 2) + 8 ≤ 2 ^ (n + 5) := by
      have ha' : l5CapMitm n ≤ 2 ^ (n / 2 + 3) := r3_mono h1 (by unfold mBlock cfgR3; dsimp only; omega)
      have hb' : 2 ^ ((n - 2 * mBlock cfgR3 n) / 2 + 2) ≤ 2 ^ (n / 2 + 3) :=
        Nat.pow_le_pow_right (by norm_num) (by unfold mBlock cfgR3; dsimp only; omega)
      have hc' : 2 ^ (n / 2 + 3) ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) (by omega)
      have hd' : 2 ^ (n + 5) = 32 * 2 ^ n := by rw [pow_add]; ring
      have he' : 1 ≤ 2 ^ n := Nat.one_le_two_pow
      omega
    exact r3_pwA hA_ub h3 (by omega)
  have hMitm := l5MitmC_den (E := E) n t aN m1s hA1 (by omega) (by omega)
    (lt_of_le_of_lt (by omega : 2 * n + 2 ≤ 4 * n) (r3_pw (r3_mul (show 4 ≤ 2 ^ 2 by norm_num) hnn) (by omega)))
    (by omega) hSumA_w (lt_of_le_of_lt ht (hpw b (by omega))) hAn hA2m hAM
    hIni1s.rn hIni1s.rt hIni1s.t_sm hIni1s.t_sf hIni1s.t_sCapM hIni1s.hin
  have hwf2 : WFc E l5MitmC := wfcB_ok hA hS _ l5MitmC_wfB
  by_cases hHi : l5HighDef (fun i : Fin n => (aN i.val : ℤ))
  · -- Case 1: High-deficiency deterministic exact MITM halts immediately!
    obtain ⟨c2, d2, hc2⟩ := hMitm.1 hHi
    have hHl2 := den_Hl hT hwf2 hIni1s.r0 hIni1s.r1 d2
    have hRun : (runP (r3FullRun (w := E.w) (n := n) aN t) ρw 0).1 = decide (∃ S : Finset (Fin n), ∑ i ∈ S, aN i.val = t) := by
      simp [r3FullRun, hHi, runP_ret]
    rw [hRun]
    exact Hl.mono (Hl.seq_ok (hok1.mono hc1) (Hl.seq_halt (hHl2.mono hc2))) (by unfold r3MainCost; omega)
  · -- Case 2: Low-deficiency! Proceed to `r3TvSet`, `vecCode 2206`, `r3BlkC`!
    obtain ⟨τ2, c2, d2, hc2, hfr2, ha2, hp2, hNM_all⟩ := hMitm.2 hHi
    obtain ⟨m2s, hok2, hag2⟩ := den_Ok hT hwf2 hIni1s.r0 hIni1s.r1 d2
    have hR2 : ∀ y, y < 3000 → m2s.reg y = τ2.reg y := fun y hy => hag2.2.2 y (by unfold isT tB; omega)
    have hK2 : ∀ r ∈ r3IniKeepRegs, m2s.reg r = m1s.reg r := fun r hr => by
      have hlt : r < 3000 := by
        simp only [r3IniKeepRegs, List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> omega
      rw [hR2 r hlt, hfr2 r (r3_nwr_of_all r3Mitm_pres_ini hr)]
    have hA2_eq : ∀ a ∈ [9, 10, aHsE16Re, aHsE16Im, aHsWJ, aHsWJP, aHsRs, aHsSkOff, 2200],
        m2s.arr a = m1s.arr a := fun a ha' => by
      rw [hag2.1]
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha'
      rcases ha' with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> exact ha2 _ (by decide) (by decide) (by decide) (by decide)
    -- 3. `r3TvSet`
    have hNv_w : r3Nv n + 1 < 2 ^ E.w := r3_pw (by unfold r3Nv; calc 30 * n + 1 ≤ 64 * n := by omega
      _ ≤ 2 ^ 6 * 2 ^ n := Nat.mul_le_mul_left 64 hnn
      _ = 2 ^ (n + 6) := by rw [← pow_add, add_comm]) (by omega)
    have h2Lv_w : 2 ^ r3Lv n < 2 ^ E.w := by
      have h1 := r3_hL2 n (by omega)
      have h2 : 2 * (r3Nv n + 1) ≤ 2 ^ (n + 7) := by
        unfold r3Nv; calc 2 * (30 * n + 1) ≤ 128 * n := by omega
          _ ≤ 2 ^ 7 * 2 ^ n := Nat.mul_le_mul_left 128 hnn
          _ = 2 ^ (n + 7) := by rw [← pow_add, add_comm]
      exact r3_pw (h1.trans h2) (by omega)
    have hLv_w : r3Lv n < 2 ^ E.w := lt_trans Nat.lt_two_pow_self h2Lv_w
    have hnw : n < 2 ^ E.w := r3_pw hnn (by omega)
    set m3s := (((m2s.set uM (r3Nv n + 1)).set uL (r3Lv n)).set uK (r3Kv n)).set vN n
    have hok3 : Ok E r3TvSet m2s m3s 4 := by
      have e0 : m2s.reg 0 = 0 := (hK2 0 (by decide)).trans hIni1s.r0
      refine Ok.seq (Ok.op' E (σ' := m2s.set uM (r3Nv n + 1)) ?_)
        (Ok.seq (Ok.op' E (σ' := (m2s.set uM (r3Nv n + 1)).set uL (r3Lv n)) ?_)
        (Ok.seq (Ok.op' E (σ' := ((m2s.set uM (r3Nv n + 1)).set uL (r3Lv n)).set uK (r3Kv n)) ?_)
        (Ok.op' E ?_)))
      · rw [hK2 1803 (by decide), hIni1s.t_VM, e0, opv_add (by omega)]
      · simp only [St.set_reg, show (1804 : ℕ) ≠ uM by decide, show (0 : ℕ) ≠ uM by decide, ↓reduceIte]
        rw [hK2 1804 (by decide), hIni1s.t_VL, e0, opv_add (by omega)]; simp
      · simp only [St.set_reg, show (1805 : ℕ) ≠ uM by decide, show (0 : ℕ) ≠ uM by decide,
          show (1805 : ℕ) ≠ uL by decide, show (0 : ℕ) ≠ uL by decide, ↓reduceIte]
        rw [hK2 1805 (by decide), hIni1s.t_VK, e0, opv_add (by omega)]; simp [r3Kv]
      · simp only [St.set_reg, show (1806 : ℕ) ≠ uM by decide, show (0 : ℕ) ≠ uM by decide,
          show (1806 : ℕ) ≠ uL by decide, show (0 : ℕ) ≠ uL by decide,
          show (1806 : ℕ) ≠ uK by decide, show (0 : ℕ) ≠ uK by decide, ↓reduceIte]
        rw [hK2 1806 (by decide), hIni1s.t_Vn, e0, opv_add (by omega)]; rfl
    -- 4. `vecCode 2206`
    have e30 : m3s.reg 0 = 0 := by simp [m3s, hK2 0 (by decide), hIni1s.r0]
    have e31 : m3s.reg 1 = 1 := by simp [m3s, hK2 1 (by decide), hIni1s.r1]
    obtain ⟨m4s, hok4, hp4, hov4, hfr4⟩ :=
      vec_code E ρw hρ' 2206 (r3Nv n) (r3Lv n) (r3Kv n) n (by unfold r3Kv; exact hnw) hNv_w h2Lv_w hnw hAn
        m3s e30 e31 (by simp [m3s]) (by simp [m3s]) (by simp [m3s]) (by simp [m3s])
    have hp3s : m3s.pos = 0 := by simp [m3s, hag2.2.1, hp2, hp1s]
    rw [hp3s] at hp4 hov4
    have hK4 : ∀ r ∈ r3IniKeepRegs, m4s.reg r = m1s.reg r := fun r hr => by
      have hnv : r ∉ vecR ∧ r ≠ uM ∧ r ≠ uL ∧ r ≠ uK ∧ r ≠ vN := by
        simp only [r3IniKeepRegs, List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      rw [hfr4.2 r hnv.1]; simp only [m3s, St.set_reg, hnv.2.1, hnv.2.2.1, hnv.2.2.2.1, hnv.2.2.2.2, ↓reduceIte]
      exact hK2 r hr
    have hA4 : ∀ a ∈ [9, 10, aHsE16Re, aHsE16Im, aHsWJ, aHsWJP, aHsRs, aHsSkOff, 2200],
        m4s.arr a = m1s.arr a := fun a ha' => by
      have hne : a ∉ [2206] := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ha'
        rcases ha' with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      rw [hfr4.1 a hne]; exact hA2_eq a ha'
    have e40 : m4s.reg 0 = 0 := (hK4 0 (by decide)).trans hIni1s.r0
    have e41 : m4s.reg 1 = 1 := (hK4 1 (by decide)).trans hIni1s.r1
    have hFull : (runP (r3FullRun (w := E.w) (n := n) aN t) ρw 0).1 =
        (runP ((runP (drawVec (w := E.w) (r3Nv n) (r3Lv n) (r3Kv n) n) ρw 0).1.elim (ret false) fun u =>
          Prog.bind (primeDraw (w := E.w) (r3L0 n) (r3k0 n) (r3K0 n)) fun optP =>
            optP.elim (ret false) fun P =>
              if hP : P = 0 then ret false else
                haveI : NeZero P := ⟨hP⟩
                allRun (r3Nv n) n (r3Trun (w := E.w) aN t u P)) ρw
          (runP (drawVec (w := E.w) (r3Nv n) (r3Lv n) (r3Kv n) n) ρw 0).2).1 := by
      simp [r3FullRun, hHi, runP_bind]
    rw [hFull]
    have hMitm_le : c2 ≤ l5MitmCost n + 20 := le_trans hc2 (Nat.add_le_add_right (l5MitmChkCost_le n) 20)
    revert hov4
    rcases hou : (runP (drawVec (w := E.w) (r3Nv n) (r3Lv n) (r3Kv n) n) ρw 0).1 with _ | u
    · intro hov4
      have hu0 : m4s.reg uOK = 0 := hov4
      simp only [Option.elim_none, runP_ret]
      refine Hl.mono (Hl.seq_ok (hok1.mono hc1) (Hl.seq_ok (hok2.mono hMitm_le)
        (Hl.seq_ok hok3 (Hl.seq_ok hok4 (Hl.iteT (by rw [hu0, e41]; omega) (Hl.halt _ _)))))) ?_
      unfold r3MainCost r3Kv; omega
    · intro hov4
      obtain ⟨hu1, hau⟩ := hov4
      simp only [Option.elim_some]
      have hIni4 : R3IniPost E n t aN m4s := {
        r0 := e40, r1 := e41,
        rn := (hK4 2000 (by decide)).trans hIni1s.rn, rt := (hK4 2005 (by decide)).trans hIni1s.rt,
        hin := fun j hj => by rw [hA4 2200 (by simp)]; exact hIni1s.hin j hj,
        tabP := fun j hj => by rw [hA4 9 (by simp), hA4 10 (by simp)]; exact hIni1s.tabP j hj,
        hE16 := fun j hj => by rw [hA4 aHsE16Re (by simp), hA4 aHsE16Im (by simp)]; exact hIni1s.hE16 j hj,
        hWJ := fun j hj => by rw [hA4 aHsWJ (by simp)]; exact hIni1s.hWJ j hj,
        hWJP := fun j hj => by rw [hA4 aHsWJP (by simp)]; exact hIni1s.hWJP j hj,
        hRs := fun s hs => by rw [hA4 aHsRs (by simp), hA4 aHsSkOff (by simp)]; exact hIni1s.hRs s hs,
        fix := hIni1s.fix.of (hK4 510 (by decide)) (hK4 511 (by decide)) (hK4 512 (by decide)) (hK4 513 (by decide)),
        rN := (hK4 hsN (by decide)).trans hIni1s.rN, rF := (hK4 hsF (by decide)).trans hIni1s.rF,
        rQ2F := (hK4 hsQ2F (by decide)).trans hIni1s.rQ2F, rQmod := (hK4 hsQmod (by decide)).trans hIni1s.rQmod,
        rQSh := (hK4 hsQShift (by decide)).trans hIni1s.rQSh, rEpsD := (hK4 hsEpsD (by decide)).trans hIni1s.rEpsD,
        rTwopi := (hK4 hsTwopi (by decide)).trans hIni1s.rTwopi, rWJT := (hK4 hsWJT (by decide)).trans hIni1s.rWJT,
        rWJP2 := (hK4 hsWJP2 (by decide)).trans hIni1s.rWJP2, rZpow := (hK4 hsZpow (by decide)).trans hIni1s.rZpow,
        rSMax := (hK4 hsSMax (by decide)).trans hIni1s.rSMax, rKa := (hK4 hsKa (by decide)).trans hIni1s.rKa,
        rTRec := (hK4 hsTRec (by decide)).trans hIni1s.rTRec, rMTay := (hK4 hsMTay (by decide)).trans hIni1s.rMTay,
        rLmP2 := (hK4 hsLmP2 (by decide)).trans hIni1s.rLmP2, rLmKmP2 := (hK4 hsLmKmP2 (by decide)).trans hIni1s.rLmKmP2,
        rRm := (hK4 hsRm (by decide)).trans hIni1s.rRm, rKpr := (hK4 hsKpr (by decide)).trans hIni1s.rKpr,
        rFftK := (hK4 hsFftK (by decide)).trans hIni1s.rFftK, rFftN := (hK4 hsFftN (by decide)).trans hIni1s.rFftN,
        rWBase := (hK4 hsWBase (by decide)).trans hIni1s.rWBase, rShiftOut := (hK4 hsShiftOut (by decide)).trans hIni1s.rShiftOut,
        rDGR3 := (hK4 hsDGR3 (by decide)).trans hIni1s.rDGR3, rSkTot := (hK4 hsSkTot (by decide)).trans hIni1s.rSkTot,
        t_svF := (hK4 1712 (by decide)).trans hIni1s.t_svF, t_svQ := (hK4 1713 (by decide)).trans hIni1s.t_svQ,
        t_svL := (hK4 1714 (by decide)).trans hIni1s.t_svL, t_svDG := (hK4 1715 (by decide)).trans hIni1s.t_svDG,
        t_tpN := (hK4 1801 (by decide)).trans hIni1s.t_tpN,
        t_VM := (hK4 1803 (by decide)).trans hIni1s.t_VM, t_VL := (hK4 1804 (by decide)).trans hIni1s.t_VL,
        t_VK := (hK4 1805 (by decide)).trans hIni1s.t_VK, t_Vn := (hK4 1806 (by decide)).trans hIni1s.t_Vn,
        t_tA := (hK4 1807 (by decide)).trans hIni1s.t_tA, t_tB := (hK4 1808 (by decide)).trans hIni1s.t_tB,
        t_tR := (hK4 1809 (by decide)).trans hIni1s.t_tR, t_tK := (hK4 1810 (by decide)).trans hIni1s.t_tK,
        t_sCs := (hK4 1900 (by decide)).trans hIni1s.t_sCs, t_sCap := (hK4 1901 (by decide)).trans hIni1s.t_sCap,
        t_sLogCap := (hK4 1902 (by decide)).trans hIni1s.t_sLogCap, t_sLogExt := (hK4 1903 (by decide)).trans hIni1s.t_sLogExt,
        t_sm := (hK4 1904 (by decide)).trans hIni1s.t_sm, t_sf := (hK4 1905 (by decide)).trans hIni1s.t_sf,
        t_sKa := (hK4 1906 (by decide)).trans hIni1s.t_sKa, t_sCapM := (hK4 1907 (by decide)).trans hIni1s.t_sCapM,
        t_sCw := (hK4 1910 (by decide)).trans hIni1s.t_sCw }
      have hNM_u : 2 ^ (mBlock cfgR3 n - 18 * n / 1000) <
          (sumSet (fun i : Fin n => (r3cN aN u i.val : ℤ))
            (bpOf n (mBlock cfgR3 n) (fun i => (r3cN aN u i.val : ℤ))).M).card := by
        rw [r3cN_eq_cOf]; exact hNM_all (r3Nv n) u
      obtain ⟨cBlk, dBlk, hcBlk⟩ :=
        r3BlkC_den (E := E) ρw hρ (aN := aN) (u := u) m4s hn hA1 hA_ub hw hbig ha ht hEnv hNM_u hIni4
          (fun i => by simpa using hau i)
      have hHlBlk := den_Hl hT (wfcB_ok hA hS _ r3BlkC_wfB) e40 e41 dBlk
      rw [hp4] at hHlBlk
      refine Hl.mono (Hl.seq_ok (hok1.mono hc1) (Hl.seq_ok (hok2.mono hMitm_le)
        (Hl.seq_ok hok3 (Hl.seq_ok hok4 (Hl.iteF (by rw [hu1, e41]; omega) (hHlBlk.mono hcBlk)))))) ?_
      unfold r3MainCost r3Kv; omega

end TopProofs

end SS.Fast.Impl.HL

import Submission.Fast.HL.Liu5Dict
import Submission.Fast.HL.Search
import Submission.Fast.Assembly.Logic

/-!
# Liu §5 Deterministic High-Deficiency Check & Exact Block-MITM Solver (`HL/Liu5Mitm.lean`)

Runs once on the original input weights `a` (in `arr 2200`) and target `t` (in `reg 2005`)
immediately after `l5IniC`, BEFORE `vecCode` and `primeC`.

1. Computes sorted deduplicated `S₀ = Σ_a(B₀)` and `S₂ = Σ_a(B₂)` via `l5BlkSumC` (`HL/Liu5Dict.lean`),
   where `B₀ = [0, m)`, `B₂ = [2m, 3m)`, `m = mBlock cfgR3 n = 31909*n/100000`.
2. Compares `|S₀|, |S₂|` against `l5CapMitm n = 2^(m - 18*n/1000)` (in `reg 1907`):
   - **Case 2 (`capM < |S₀| ∨ capM < |S₂|`)**: Exits cleanly (`.ok τ`) in `O(n · 2^{0.3180 n})`
     preserving all init registers/arrays and `τ.pos = σ.pos`. By `sumSet_cOf_card_ge`, EVERY
     tie-broken instance `cOf Nv a u` satisfies `l5CapMitm n < |sumSet (cOf Nv a u) bp.M|`,
     directly discharging `hNM` in `l5Stage_err_R3` with zero probabilistic error!
   - **Case 1 (`|S₀| ≤ capM ∧ |S₂| ≤ capM`)**: Partitions the remaining indices `B₁ ∪ E` evenly into
     `L₁` (`k₁ = m/2 + f/2`) and `R₁` (`k₂ = (m - m/2) + (f - f/2)`), enumerates `T₁ = Σ_a(L₁)` and
     `T₂ = Σ_a(R₁)` via `l5BlkSumC`, forms pairwise sums `LA = S₀ + T₁` and `LB = S₂ + T₂`
     (`|LA|, |LB| ≤ 4 · 2^{0.4876 n}`), sorts `LB` via `sortC`, binary-searches `t - x` in `LB` via
     `bsC`, and **halts deterministically with exact `decide x.yes`** (error = `0`) in time
     `O(n · 2^{0.4876 n}) ≪ 2^{0.4878 n}`.
-/

open Finset SS.Fast SS.Fast.Liu5

namespace SS.Fast.Impl.HL

/-! ## 1. Pure-Math Helpers: `sumSet_cOf_card_ge`, Exact Partition, Sorted Binary Search -/

/-- Threshold `2^(m - 18*n/1000)` matching `hNM` in `l5Stage_err_R3`. -/
def l5CapMitm (n : ℕ) : ℕ := 2 ^ (mBlock cfgR3 n - 18 * n / 1000)

/-- High-deficiency predicate on original integer weights `a`: both `B₀` and `B₂` are small. -/
def l5HighDef {n : ℕ} (a : Fin n → ℤ) : Prop :=
  (sumSet a (blockFin n (mBlock cfgR3 n) 0)).card ≤ l5CapMitm n ∧
  (sumSet a (blockFin n (mBlock cfgR3 n) 2)).card ≤ l5CapMitm n

/-- Adding tie-breaker `u : Fin n → Fin (Nv + 1)` with multiplier `M = n*Nv + 1` never shrinks
the subset-sum cardinality of any index subset `B ⊆ Fin n`. -/
theorem sumSet_cOf_card_ge {n Nv : ℕ} (a : Fin n → ℤ) (u : Fin n → Fin (Nv + 1)) (B : Finset (Fin n)) :
    (sumSet a B).card ≤ (sumSet (cOf Nv a u) B).card := by
  set M : ℤ := Cw n Nv
  have hMpos : (0 : ℤ) < M := by unfold M Cw; positivity
  have hsub : sumSet a B ⊆ (sumSet (cOf Nv a u) B).image (fun z : ℤ => z / M) := by
    intro y hy
    obtain ⟨S, hSB, rfl⟩ := mem_sumSet.mp hy
    refine mem_image.mpr ⟨∑ i ∈ S, cOf Nv a u i, mem_sumSet.mpr ⟨S, hSB, rfl⟩, ?_⟩
    have hexp : ∑ i ∈ S, cOf Nv a u i = (∑ i ∈ S, ((u i : ℕ) : ℤ)) + (∑ i ∈ S, a i) * M := by
      unfold cOf
      rw [sum_add_distrib, ← mul_sum, add_comm, mul_comm]
    have hu0 : (0 : ℤ) ≤ ∑ i ∈ S, ((u i : ℕ) : ℤ) := sum_nonneg fun i _ => Int.natCast_nonneg _
    have huM : ∑ i ∈ S, ((u i : ℕ) : ℤ) < M := by
      have h1 : ∑ i ∈ S, (u i : ℕ) ≤ S.card * Nv := by
        calc ∑ i ∈ S, (u i : ℕ) ≤ ∑ _i ∈ S, Nv := sum_le_sum fun i _ => Nat.le_of_lt_succ (u i).isLt
          _ = S.card * Nv := by simp
      have h2 : S.card ≤ n := by
        have := card_le_univ S; simpa [Fintype.card_fin] using this
      have h3 : ∑ i ∈ S, (u i : ℕ) < n * Nv + 1 := by
        have := Nat.mul_le_mul_right Nv h2; omega
      have hcast : ((∑ i ∈ S, (u i : ℕ) : ℕ) : ℤ) = ∑ i ∈ S, ((u i : ℕ) : ℤ) := by push_cast; rfl
      rw [← hcast]; unfold M Cw; exact_mod_cast h3
    rw [hexp, Int.add_mul_ediv_right _ _ hMpos.ne', Int.ediv_eq_zero_of_lt hu0 huM, zero_add]
  exact (card_le_card hsub).trans card_image_le

/-- If `¬ l5HighDef a`, then `l5CapMitm n < |sumSet (cOf Nv a u) bp.M|` for EVERY tie vector `u`! -/
theorem not_l5HighDef_imp_hNM {n Nv : ℕ} (a : Fin n → ℤ) (u : Fin n → Fin (Nv + 1))
    (h : ¬ l5HighDef a) :
    l5CapMitm n < (sumSet (cOf Nv a u) (bpOf n (mBlock cfgR3 n) (cOf Nv a u)).M).card := by
  set m := mBlock cfgR3 n
  set c := cOf Nv a u
  have h0 := sumSet_cOf_card_ge a u (blockFin n m 0)
  have h2 := sumSet_cOf_card_ge a u (blockFin n m 2)
  have hM0 : (sumSet c (blockFin n m 0)).card ≤ (sumSet c (bpOf n m c).M).card := by
    unfold bpOf; dsimp only; split_ifs with h1 h2' <;> dsimp only <;> omega
  have hM2 : (sumSet c (blockFin n m 2)).card ≤ (sumSet c (bpOf n m c).M).card := by
    unfold bpOf; dsimp only; split_ifs with h1 h2' <;> dsimp only <;> omega
  unfold l5HighDef at h
  by_cases hc0 : (sumSet a (blockFin n m 0)).card ≤ l5CapMitm n
  · have hc2 : l5CapMitm n < (sumSet a (blockFin n m 2)).card := by
      by_contra hle; exact h ⟨hc0, by dsimp only [m] at hle; omega⟩
    exact lt_of_lt_of_le hc2 (h2.trans hM2)
  · have hc0' : l5CapMitm n < (sumSet a (blockFin n m 0)).card := by omega
    exact lt_of_lt_of_le hc0' (h0.trans hM0)

/-- Strictly increasing list `L'` matching `sumSet` of nonnegative weights has `L'.length = (sumSet ...).card`. -/
theorem list_len_eq_sumSet_card {n : ℕ} (c : ℕ → ℕ) (B : Finset (Fin n)) (L' : List ℕ)
    (hPair : L'.Pairwise (· < ·))
    (hMem : ∀ x : ℕ, x ∈ L' ↔ (x : ℤ) ∈ sumSet (fun i : Fin n => (c i.val : ℤ)) B) :
    L'.length = (sumSet (fun i : Fin n => (c i.val : ℤ)) B).card := by
  have hnd : L'.Nodup := hPair.imp fun h => ne_of_lt h
  have hndZ : (L'.map (fun x : ℕ => (x : ℤ))).Nodup :=
    hnd.map (fun _ _ h => Int.ofNat.inj h)
  have hfin : (L'.map (fun x : ℕ => (x : ℤ))).toFinset = sumSet (fun i : Fin n => (c i.val : ℤ)) B := by
    ext z
    simp only [List.mem_toFinset, List.mem_map]
    constructor
    · rintro ⟨x, hx, rfl⟩; exact (hMem x).mp hx
    · intro hz
      obtain ⟨S, hSB, rfl⟩ := mem_sumSet.mp hz
      refine ⟨∑ i ∈ S, c i.val, (hMem _).mpr ?_, by push_cast; rfl⟩
      exact mem_sumSet.mpr ⟨S, hSB, by push_cast; rfl⟩
  rw [← hfin, List.toFinset_card_of_nodup hndZ, List.length_map]

/-- Sorted list lower-bound lookup: `v ∈ l` iff `lo < l.length ∧ l[lo] ≤ v`, where `lo = (l.filter (· < v)).length`. -/
theorem sorted_mem_iff_filter_lt (l : List ℕ) (hs : l.Pairwise (· ≤ ·)) (v : ℕ) :
    v ∈ l ↔ ∃ h : (l.filter (· < v)).length < l.length, l[(l.filter (· < v)).length]'h ≤ v := by
  set lo := (l.filter (· < v)).length
  have hlo_le : lo ≤ l.length := List.length_filter_le _ _
  have hlt_all : ∀ i (hi : i < l.length), i < lo → l[i] < v := by
    intro i hi hio
    by_contra hge
    have hge' : v ≤ l[i] := by omega
    have hsub : (l.filter (· < v)).length ≤ i := by
      have ht : l.filter (· < v) = (l.take i).filter (· < v) ++ (l.drop i).filter (· < v) := by
        rw [← List.filter_append, List.take_append_drop]
      have hd : (l.drop i).filter (· < v) = [] := by
        rw [List.filter_eq_nil_iff]
        intro x hx
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
        rw [List.getElem_drop, decide_eq_true_eq, not_lt]
        rw [List.length_drop] at hj
        rcases Nat.eq_or_lt_of_le (Nat.zero_le j) with rfl | hjpos
        · simpa using hge'
        · exact le_trans hge' (List.pairwise_iff_getElem.mp hs i (i + j) hi (by omega) (by omega))
      rw [ht, hd, List.append_nil]
      exact (List.length_filter_le _ _).trans (by rw [List.length_take]; omega)
    omega
  have hge_all : ∀ i (hi : i < l.length), lo ≤ i → v ≤ l[i] := by
    intro i hi hio
    by_contra hlt
    have hlt' : l[i] < v := by omega
    have hge_lo : i + 1 ≤ lo := by
      have ht : l.filter (· < v) = (l.take (i + 1)).filter (· < v) ++ (l.drop (i + 1)).filter (· < v) := by
        rw [← List.filter_append, List.take_append_drop]
      have htake : (l.take (i + 1)).filter (· < v) = l.take (i + 1) := by
        rw [List.filter_eq_self]
        intro x hx
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
        rw [List.getElem_take, decide_eq_true_eq]
        rw [List.length_take] at hj
        rcases Nat.lt_or_eq_of_le (show j ≤ i by omega) with hjlt | rfl
        · exact lt_of_le_of_lt (List.pairwise_iff_getElem.mp hs j i (by omega) hi hjlt) hlt'
        · exact hlt'
      have : (l.take (i + 1)).length ≤ lo := by
        show (l.take (i + 1)).length ≤ (l.filter (· < v)).length
        rw [ht, htake, List.length_append]; omega
      rw [List.length_take] at this; omega
    omega
  constructor
  · intro hv
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hv
    have hjge : lo ≤ j := by
      by_contra hlt; have := hlt_all j hj (by omega); omega
    have hlo_lt : lo < l.length := by omega
    refine ⟨hlo_lt, ?_⟩
    rcases Nat.eq_or_lt_of_le hjge with hjeq | hlt
    · simp only [hjeq]; exact le_refl _
    · exact List.pairwise_iff_getElem.mp hs lo j hlo_lt hj hlt
  · rintro ⟨hlo_lt, hle⟩
    have hge : v ≤ l[lo]'hlo_lt := hge_all lo hlo_lt (le_refl _)
    have heq : l[lo]'hlo_lt = v := by omega
    rw [← heq]; exact List.getElem_mem hlo_lt

/-! ## 2. Word-RAM Subroutines for `l5MitmC` -/

/-- Copy `n` (`l5N`) weights from `arr 2200` into `aL5W`, enumerate `S₀ = Σ(B₀)` into `aL5B0`
and `S₂ = Σ(B₂)` into `aL5B2`, leaving sizes in `l5N0` and `l5N2`. -/
def l5MitmCheckC : Cm :=
  .seq (.asg l5N (.r 2000))
  (.seq (.rep l5I l5N (.sto aL5W (.r l5I) (.ld 2200 (.r l5I))))
  (.seq (.asg l5m (.r 1904))
  (.seq (.asg l5PowM (.bin .shl (.k 1) (.r l5m)))
  (.seq (.asg l5Base (.k 0))
  (.seq (l5BlkSumC aL5B0)
  (.seq (.asg l5N0 (.r oL))
  (.seq (.asg l5Base (.bin .mul (.k 2) (.r l5m)))
  (.seq (l5BlkSumC aL5B2)
        (.asg l5N2 (.r oL))))))))))

/-- Pairwise sum table `aOut[0 .. rNX*rNY) := {aX[i] + aY[j]}` leaving total length in `rOut`. -/
def l5PairSumC (aX aY aOut rNX rNY rOut : ℕ) : Cm :=
  .seq (.asg rOut (.k 0))
  (.rep l5I rNX
    (.seq (.asg l5U (.ld aX (.r l5I)))
    (.rep l5J rNY
      (.seq (.sto aOut (.r rOut) (.bin .add (.r l5U) (.ld aY (.r l5J))))
            (.asg rOut (.bin .add (.r rOut) (.k 1)))))))

/-- Single scan step: for `x = aL5SumA[l5I]`, if `x < t + 1`, binary-search `t - x` in sorted
`aL5SumB[0 .. bN)` and set `l5G := 1` on match. -/
def l5MitmScanOne : Cm :=
  .seq (.asg l5U (.ld aL5SumA (.r l5I)))
  (.ite (.r l5U) (.r l5T5)
    (.seq (.asg bV (.bin .sub (.r 2005) (.r l5U)))
    (.seq (bsC aL5SumB)
          (.ite (.r bLo) (.r bN)
            (.ite (.r bV) (.ld aL5SumB (.r bLo))
              .skip
              (.asg l5G (.k 1)))
            .skip)))
    .skip)

/-- Copy two slices `[rB1, rB1+rK1)` and `[rB2, rB2+rK2)` into `aL5W`, run `l5BlkSumC aL5B1`,
leaving size in `l5N1`. -/
def l5MitmHalfC (rB1 rK1 rB2 rK2 : ℕ) : Cm :=
  .seq (.rep l5I rK1 (.sto aL5W (.r l5I) (.ld 2200 (.bin .add (.r rB1) (.r l5I)))))
  (.seq (.rep l5I rK2 (.sto aL5W (.bin .add (.r rK1) (.r l5I)) (.ld 2200 (.bin .add (.r rB2) (.r l5I)))))
  (.seq (.asg l5m (.bin .add (.r rK1) (.r rK2)))
  (.seq (.asg l5PowM (.bin .shl (.k 1) (.r l5m)))
  (.seq (.asg l5Base (.k 0))
  (.seq (l5BlkSumC aL5B1)
        (.asg l5N1 (.r oL)))))))

/-- Binary-search scan of `aL5SumA[0..l5NA)` against sorted `aL5SumB[0..l5NB)` and final halt. -/
def l5MitmScanC : Cm :=
  .seq (.asg bN (.r l5NB))
  (.seq (.asg bS (.r 2000))
  (.seq (.asg l5G (.k 0))
  (.seq (.asg l5T5 (.bin .add (.r 2005) (.k 1)))
  (.seq (.rep l5I l5NA l5MitmScanOne)
        (.ite (.r l5G) (.k 1) (.halt false) (.halt true))))))

/-- Exact MITM solver for Case 1 (`l5N0 ≤ capM ∧ l5N2 ≤ capM`): computes `T₁, T₂`, forms
`LA = S₀ + T₁` in `aL5SumA` and `LB = S₂ + T₂` in `aL5SumB`, sorts `LB`, scans `LA` with binary
search in `LB`, and halts with `decide x.yes`. -/
def l5MitmSolveC : Cm :=
  .seq (.asg l5T0 (.bin .div (.r 1904) (.k 2)))
  (.seq (.asg l5T1 (.bin .div (.r 1905) (.k 2)))
  (.seq (.asg l5T2 (.bin .mul (.k 3) (.r 1904)))
  (.seq (l5MitmHalfC 1904 l5T0 l5T2 l5T1)
  (.seq (l5PairSumC aL5B0 aL5B1 aL5SumA l5N0 l5N1 l5NA)
  (.seq (.asg l5T3 (.bin .sub (.r 1904) (.r l5T0)))
  (.seq (.asg l5T4 (.bin .sub (.r 1905) (.r l5T1)))
  (.seq (.asg l5G (.bin .add (.r 1904) (.r l5T0)))
  (.seq (.asg l5H (.bin .add (.r l5T2) (.r l5T1)))
  (.seq (l5MitmHalfC l5G l5T3 l5H l5T4)
  (.seq (l5PairSumC aL5B2 aL5B1 aL5SumB l5N2 l5N1 l5NB)
  (.seq (.asg oN (.r l5NB))
  (.seq (sortC aL5SumB aL5Tmp)
        l5MitmScanC))))))))))))

/-- Complete deterministic pre-check + exact block-MITM routine. -/
def l5MitmC : Cm :=
  .seq l5MitmCheckC
    (.ite (.r 1907) (.r l5N0)
      .skip
      (.ite (.r 1907) (.r l5N2)
        .skip
        l5MitmSolveC))

theorem l5MitmCheckC_wfB : wfcB 2300 l5MitmCheckC = true := by decide +kernel
theorem l5MitmSolveC_wfB : wfcB 2300 l5MitmSolveC = true := by decide +kernel
theorem l5MitmC_wfB : wfcB 2300 l5MitmC = true := by decide +kernel

/-! ## 3. Cost Functions & Asymptotics -/

/-- Upper bound for the deterministic `B₀, B₂` check (Case 2 cost). -/
def l5MitmChkCost (n : ℕ) : ℕ :=
  let m := mBlock cfgR3 n
  25 * n + 2 * (2 ^ m * (26 * m + 25) + 350 * (2 ^ m * (m + 1) + 1) + 15) + 100

/-- Upper bound for the full MITM solver (Case 1 cost, dominates Case 2). -/
def l5MitmCost (n : ℕ) : ℕ :=
  let m := mBlock cfgR3 n
  let k2 := (n - 2 * m) / 2 + 2
  let capM := l5CapMitm n
  let M := capM * 2 ^ k2
  l5MitmChkCost n + 50 * n + 2 * (2 ^ k2 * (26 * k2 + 25) + 350 * (2 ^ k2 * (k2 + 1) + 1) + 15) +
    2 * (20 * M + 15 * capM + 20) + 350 * (M * (n + 1) + 1) + M * (43 * n + 60) + 200

theorem l5MitmChkCost_le (n : ℕ) : l5MitmChkCost n ≤ l5MitmCost n := by
  unfold l5MitmCost; dsimp only; omega

/-! ## 4. Word-RAM Correctness Proofs -/

section MitmProofs
variable {E : Env}

/-- Correctness of `l5PairSumC`: builds `Lout` of length `LX.length * LY.length` whose members are
exactly `{x + y | x ∈ LX, y ∈ LY}`. -/
private theorem l5PairSumC_den (aX aY aOut rNX rNY rOut : ℕ) (LX LY : List ℕ) (σ : St)
    (hOutX : aOut ≠ aX) (hOutY : aOut ≠ aY)
    (hI_nX : l5I ≠ rNX) (hI_nY : l5I ≠ rNY) (hI_out : l5I ≠ rOut)
    (hJ_nX : l5J ≠ rNX) (hJ_nY : l5J ≠ rNY) (hJ_out : l5J ≠ rOut)
    (hU_nX : l5U ≠ rNX) (hU_nY : l5U ≠ rNY) (hU_out : l5U ≠ rOut)
    (hOut_nX : rOut ≠ rNX) (hOut_nY : rOut ≠ rNY)
    (hA : 1 ≤ E.A) (hw : 1 ≤ E.w)
    (hSum : ∀ x ∈ LX, ∀ y ∈ LY, x + y < 2 ^ E.w)
    (hAmax : E.A * (LX.length * LY.length + LX.length + LY.length + 2) ≤ 2 ^ (E.w - 1))
    (hLX : ArrL aX LX σ) (hLY : ArrL aY LY σ)
    (hrNX : σ.reg rNX = LX.length) (hrNY : σ.reg rNY = LY.length) :
    ∃ τ c, den E (l5PairSumC aX aY aOut rNX rNY rOut) σ = (.ok τ, c) ∧
      c ≤ 20 * (LX.length * LY.length) + 15 * LX.length + 20 ∧
      (∃ Lout : List ℕ, ArrL aOut Lout τ ∧ τ.reg rOut = Lout.length ∧
        Lout.length = LX.length * LY.length ∧
        (∀ z, z ∈ Lout ↔ ∃ x ∈ LX, ∃ y ∈ LY, z = x + y)) ∧
      (∀ y, y ∉ wr (l5PairSumC aX aY aOut rNX rNY rOut) → τ.reg y = σ.reg y) ∧
      (∀ a, a ≠ aOut → τ.arr a = σ.arr a) ∧ τ.pos = σ.pos := by
  have e : 2 ^ E.w = 2 * 2 ^ (E.w - 1) := by rw [← pow_succ']; congr 1; omega
  have hMlt : LX.length * LY.length + LX.length + LY.length + 2 ≤ 2 ^ (E.w - 1) :=
    le_trans (Nat.le_mul_of_pos_left _ hA) hAmax
  have h1w : 1 < 2 ^ E.w := by omega
  have hXlt : LX.length < 2 ^ E.w := by omega
  have hYlt : LY.length < 2 ^ E.w := by omega
  set σ1 := σ.set rOut 0
  have s0 : den E (.asg rOut (.k 0)) σ = (.ok σ1, 2) := by simp [den, ev, sf, ecost, σ1]
  let mkRow : ℕ → List ℕ := fun i => if hi : i < LX.length then LY.map (fun y => LX[i]'hi + y) else []
  let pref : ℕ → List ℕ := fun t => (List.range t).flatMap mkRow
  have hpref_len : ∀ t ≤ LX.length, (pref t).length = t * LY.length := by
    intro t ht
    induction t with
    | zero => simp [pref]
    | succ t ih =>
      simp only [pref, List.range_succ, List.flatMap_append, List.length_append, List.flatMap_cons,
        List.flatMap_nil, List.append_nil, mkRow, show t < LX.length by omega, ↓reduceDIte,
        List.length_map]
      rw [ih (by omega)]; ring
  let Iout : ℕ → St → Prop := fun t τ =>
    τ.reg rNX = LX.length ∧ τ.reg rNY = LY.length ∧ τ.reg rOut = t * LY.length ∧
    ArrL aOut (pref t) τ ∧ (∀ a, a ≠ aOut → τ.arr a = σ.arr a) ∧ τ.pos = σ.pos
  obtain ⟨τ1, c1, hrep, hc1, hI1⟩ := rep_inv (E := E)
    (s := .seq (.asg l5U (.ld aX (.r l5I)))
      (.rep l5J rNY (.seq (.sto aOut (.r rOut) (.bin .add (.r l5U) (.ld aY (.r l5J))))
        (.asg rOut (.bin .add (.r rOut) (.k 1))))))
    (c := l5I) (n := rNX) (σ := σ1) (by simp [σ1, hOut_nX.symm, hrNX, hXlt]) (20 * LY.length + 12) Iout
    ⟨by simp [σ1, hOut_nX.symm, hrNX], by simp [σ1, hOut_nY.symm, hrNY], by simp [σ1],
      fun k hk => by simp [pref] at hk, fun _ _ => rfl, rfl⟩
    (by
      intro i hi τ ⟨rXt, rYt, rOt, hPre, hArr, hPos⟩
      have hiX : i < LX.length := by simp [σ1, hOut_nX.symm, hrNX] at hi; exact hi
      set τ0 := τ.set l5I i
      have hsf_i : E.A * (i + 1) ≤ 2 ^ (E.w - 1) := le_trans (Nat.mul_le_mul_left _ (by omega)) hAmax
      have hXi_val : τ0.arr aX i = LX[i]'hiX := by rw [show τ0.arr aX = σ.arr aX from hArr aX hOutX.symm]; exact hLX i hiX
      set xv := (LX[i]'hiX) % 2 ^ E.w
      set τa := τ0.set l5U xv
      have sU : den E (.asg l5U (.ld aX (.r l5I))) τ0 = (.ok τa, 5) := by
        simp only [den, sf, ev, τ0, St.set_reg, ↓reduceIte, Nat.mod_eq_of_lt (by omega : i < 2 ^ E.w),
          hsf_i, decide_true, Bool.and_self, hXi_val, ecost, τa, xv]
      let Iin : ℕ → St → Prop := fun j ρ =>
        ρ.reg rNX = LX.length ∧ ρ.reg rNY = LY.length ∧ ρ.reg l5U = xv ∧
        ρ.reg rOut = i * LY.length + j ∧
        ArrL aOut (pref i ++ (LY.take j).map (fun y => LX[i]'hiX + y)) ρ ∧
        (∀ a, a ≠ aOut → ρ.arr a = σ.arr a) ∧ ρ.pos = σ.pos
      obtain ⟨τb, c2, hrin, hcin, hIin⟩ := rep_inv (E := E)
        (s := .seq (.sto aOut (.r rOut) (.bin .add (.r l5U) (.ld aY (.r l5J))))
          (.asg rOut (.bin .add (.r rOut) (.k 1))))
        (c := l5J) (n := rNY) (σ := τa) (by simp [τa, τ0, hU_nY.symm, hI_nY.symm, rYt, hYlt]) 17 Iin
        ⟨by simp [τa, τ0, hU_nX.symm, hI_nX.symm, rXt],
         by simp [τa, τ0, hU_nY.symm, hI_nY.symm, rYt],
         by simp [τa], by simp [τa, τ0, hU_out.symm, hI_out.symm, rOt],
         by intro k hk; simp only [List.take_zero, List.map_nil, List.append_nil] at hk ⊢; exact hPre k hk,
         fun a ha => by simpa [τa, τ0] using hArr a ha, by simp [τa, τ0, hPos]⟩
        (by
          intro j hj ρ ⟨rXr, rYr, rUr, rOr, hPr, hAr, hPrp⟩
          have hjY : j < LY.length := by simp [τa, τ0, hU_nY.symm, hI_nY.symm, rYt] at hj; exact hj
          set ρ0 := ρ.set l5J j
          set idx := i * LY.length + j
          have hidx_lt : idx < LX.length * LY.length := by
            calc i * LY.length + j < i * LY.length + LY.length := by omega
              _ = (i + 1) * LY.length := by ring
              _ ≤ LX.length * LY.length := Nat.mul_le_mul_right _ (by omega)
          have hsf_j : E.A * (j + 1) ≤ 2 ^ (E.w - 1) := le_trans (Nat.mul_le_mul_left _ (by omega)) hAmax
          have hsf_idx : E.A * (idx + 1) ≤ 2 ^ (E.w - 1) := le_trans (Nat.mul_le_mul_left _ (by omega)) hAmax
          have hYj_val : ρ0.arr aY j = LY[j]'hjY := by
            rw [show ρ0.arr aY = σ.arr aY from hAr aY hOutY.symm]; exact hLY j hjY
          have hxy_lt : LX[i]'hiX + LY[j]'hjY < 2 ^ E.w :=
            hSum _ (List.getElem_mem hiX) _ (List.getElem_mem hjY)
          have hxv_eq : xv = LX[i]'hiX := Nat.mod_eq_of_lt (by omega)
          have eAdd : ev E ρ0 (.bin .add (.r l5U) (.ld aY (.r l5J))) = LX[i]'hiX + LY[j]'hjY := by
            simp only [ev, ρ0, St.set_reg, show l5U ≠ l5J by decide, ↓reduceIte, rUr, hxv_eq,
              Nat.mod_eq_of_lt (by omega : LX[i]'hiX < 2 ^ E.w),
              Nat.mod_eq_of_lt (by omega : j < 2 ^ E.w), hYj_val]
            exact opv_add hxy_lt
          set ρ1 := ρ0.setA aOut idx (LX[i]'hiX + LY[j]'hjY)
          have hs1 : den E (.sto aOut (.r rOut) (.bin .add (.r l5U) (.ld aY (.r l5J)))) ρ0 = (.ok ρ1, 10) := by
            simp only [den, sf, ev, ρ0, St.set_reg, hJ_out.symm, ↓reduceIte, rOr,
              Nat.mod_eq_of_lt (by omega : idx < 2 ^ E.w), Nat.mod_eq_of_lt (by omega : j < 2 ^ E.w),
              hsf_idx, hsf_j, decide_true, Bool.and_self, hYj_val, ecost, ρ1,
              show l5U ≠ l5J by decide, rUr, hxv_eq, Nat.mod_eq_of_lt (by omega : LX[i]'hiX < 2 ^ E.w),
              opv_add hxy_lt, Nat.mod_eq_of_lt hxy_lt]
          set ρ2 := ρ1.set rOut (idx + 1)
          have hs2 : den E (.asg rOut (.bin .add (.r rOut) (.k 1))) ρ1 = (.ok ρ2, 6) := by
            simpa [ecost, cc] using al_asg (E := E) (σ := ρ1) (x := rOut)
              (e := .bin .add (.r rOut) (.k 1)) (v := idx + 1) rfl (by
                simp only [ev, ρ1, St.setA_reg, ρ0, St.set_reg, hJ_out.symm, ↓reduceIte, rOr,
                  Nat.mod_eq_of_lt (by omega : idx < 2 ^ E.w), Nat.mod_eq_of_lt h1w]
                rw [opv_add (by omega), Nat.mod_eq_of_lt (by omega)])
          refine ⟨ρ2, 10 + 6, den_seq hs1 hs2, by omega,
            by simp [ρ2, hOut_nX.symm, ρ1, ρ0, hJ_nX.symm, rXr],
            by simp [ρ2, hOut_nY.symm, ρ1, ρ0, hJ_nY.symm, rYr],
            by simp [ρ2, hU_out, ρ1, ρ0, show l5U ≠ l5J by decide, rUr],
            by simp [ρ2, idx]; ring, ?_,
            fun a ha => by simp [ρ2, ρ1, l5_setA_arr_ne _ _ _ ha, ρ0, hAr a ha],
            by simp [ρ2, ρ1, ρ0, hPrp]⟩
          intro k hk
          have htake_eq : pref i ++ (LY.take (j + 1)).map (fun y => LX[i]'hiX + y) =
              (pref i ++ (LY.take j).map (fun y => LX[i]'hiX + y)) ++ [LX[i]'hiX + LY[j]'hjY] := by
            rw [List.take_succ_eq_append_getElem hjY, List.map_append, List.append_assoc]; rfl
          have hlen_pre : (pref i ++ (LY.take j).map (fun y => LX[i]'hiX + y)).length = idx := by
            rw [List.length_append, hpref_len i hiX.le, List.length_map, List.length_take, Nat.min_eq_left hjY.le]
          revert hk; rw [htake_eq]; intro hk
          rcases Nat.lt_or_eq_of_le (show k ≤ idx by rw [List.length_append, hlen_pre] at hk; simp at hk; omega) with hklt | rfl
          · rw [List.getElem_append_left (by omega)]
            simp only [ρ2, St.set_arr, ρ1, St.setA_arr, true_and, show k ≠ idx by omega, ↓reduceIte]
            exact hPr k (by omega)
          · rw [List.getElem_append_right (by omega)]
            simp [ρ2, ρ1, hlen_pre])
      have rYa : τa.reg rNY = LY.length := by simp [τa, τ0, hU_nY.symm, hI_nY.symm, rYt]
      rw [rYa] at hrin hcin hIin
      refine ⟨τb.set l5J LY.length, 5 + c2, den_seq sU hrin, by omega,
        by simp [hJ_nX.symm, hIin.1], by simp [hJ_nY.symm, hIin.2.1],
        by simp [hJ_out.symm, hIin.2.2.2.1]; ring, ?_,
        fun a ha => by simpa using hIin.2.2.2.2.2.1 a ha, by simp [hIin.2.2.2.2.2.2]⟩
      have hpe : pref (i + 1) = pref i ++ (LY.take LY.length).map (fun y => LX[i]'hiX + y) := by
        simp only [pref, List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
          List.append_nil, mkRow, hiX, ↓reduceDIte, List.take_length]
      rw [hpe]; exact ArrL.set hIin.2.2.2.2.1 _ _)
  have rX1 : σ1.reg rNX = LX.length := by simp [σ1, hOut_nX.symm, hrNX]
  rw [rX1] at hrep hc1 hI1
  have hall : den E (l5PairSumC aX aY aOut rNX rNY rOut) σ = (.ok (τ1.set l5I LX.length), 2 + c1) :=
    den_seq s0 hrep
  refine ⟨τ1.set l5I LX.length, _, hall, ?_, ⟨pref LX.length, ArrL.set hI1.2.2.2.1 _ _, ?_, hpref_len _ le_rfl, ?_⟩,
    fun y hy => den_frame (E := E) _ σ _ (by rw [hall]) y hy,
    fun a ha => by simpa using hI1.2.2.2.2.1 a ha, by simp [hI1.2.2.2.2.2]⟩
  · have : LX.length * (20 * LY.length + 12 + 3) = 20 * (LX.length * LY.length) + 15 * LX.length := by ring
    omega
  · simp [hI_out.symm, hI1.2.2.1, hpref_len _ le_rfl]
  · intro z
    simp only [pref, List.mem_flatMap, List.mem_range]
    constructor
    · rintro ⟨i, hi, hz⟩
      simp only [mkRow, hi, ↓reduceDIte, List.mem_map] at hz
      obtain ⟨y, hy, rfl⟩ := hz
      exact ⟨LX[i]'hi, List.getElem_mem hi, y, hy, rfl⟩
    · rintro ⟨x, hx, y, hy, rfl⟩
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
      exact ⟨i, hi, by simp only [mkRow, hi, ↓reduceDIte, List.mem_map]; exact ⟨y, hy, rfl⟩⟩

/-- Correctness of `l5MitmCheckC`: populates `aL5B0` (`S₀`, len `l5N0`) and `aL5B2` (`S₂`, len `l5N2`). -/
private theorem l5MitmCheckC_den (n : ℕ) (a : ℕ → ℕ) (σ : St)
    (hA : 1 ≤ E.A) (hw : 1 ≤ E.w) (hn : 10 ≤ n) (hnw : 2 * n + 2 < 2 ^ E.w) (hmw : mBlock cfgR3 n < E.w)
    (hSumW : (∑ j ∈ range n, a j) < 2 ^ E.w)
    (hAn : E.A * (n + 1) ≤ 2 ^ (E.w - 1))
    (hA2m : E.A * (4 * 2 ^ mBlock cfgR3 n + 4) ≤ 2 ^ (E.w - 1))
    (rN : σ.reg 2000 = n) (rm : σ.reg 1904 = mBlock cfgR3 n)
    (ha : ∀ j < n, σ.arr 2200 j = a j) :
    ∃ τ c, den E l5MitmCheckC σ = (.ok τ, c) ∧ c ≤ l5MitmChkCost n ∧
      (∃ L0 L2 : List ℕ,
        ArrL aL5B0 L0 τ ∧ τ.reg l5N0 = L0.length ∧ L0.Pairwise (· < ·) ∧
        (∀ x : ℕ, x ∈ L0 ↔ (x : ℤ) ∈ sumSet (fun i : Fin n => (a i.val : ℤ)) (blockFin n (mBlock cfgR3 n) 0)) ∧
        ArrL aL5B2 L2 τ ∧ τ.reg l5N2 = L2.length ∧ L2.Pairwise (· < ·) ∧
        (∀ x : ℕ, x ∈ L2 ↔ (x : ℤ) ∈ sumSet (fun i : Fin n => (a i.val : ℤ)) (blockFin n (mBlock cfgR3 n) 2))) ∧
      (∀ y, y ∉ wr l5MitmCheckC → τ.reg y = σ.reg y) ∧
      (∀ ar, ar ≠ aL5W → ar ≠ aL5Tmp → ar ≠ aL5B0 → ar ≠ aL5B2 → τ.arr ar = σ.arr ar) ∧
      τ.pos = σ.pos := by
  set m := mBlock cfgR3 n
  have hm3 : 3 * m ≤ n := by show 3 * (31909 * n / 100000) ≤ n; omega
  have h1w : 1 < 2 ^ E.w := lt_of_lt_of_le (by norm_num) (Nat.pow_le_pow_right (by norm_num) hw)
  have h2m_lt : 2 ^ m < 2 ^ E.w := Nat.pow_lt_pow_right (by norm_num) hmw
  have hmlt : m < 2 ^ E.w := by omega
  have ha_lt : ∀ j < n, a j < 2 ^ E.w := fun j hj =>
    lt_of_le_of_lt (single_le_sum (f := a) (fun _ _ => Nat.zero_le _) (mem_range.mpr hj)) hSumW
  set σ1 := σ.set l5N n
  have s1 : den E (.asg l5N (.r 2000)) σ = (.ok σ1, 2) :=
    al_asg rfl (by simp [ev, rN, Nat.mod_eq_of_lt (by omega : n < 2 ^ E.w)])
  -- Copy arr 2200 → aL5W
  obtain ⟨τc, cc_cp, hcp, hcc_cp, hIc⟩ := rep_inv (E := E)
    (s := .sto aL5W (.r l5I) (.ld 2200 (.r l5I))) (c := l5I) (n := l5N) (σ := σ1)
    (by simp [σ1]; omega) 10
    (fun t τ => (∀ j < t, τ.arr aL5W j = a j) ∧ (∀ ar, ar ≠ aL5W → τ.arr ar = σ.arr ar) ∧
      (∀ y, y ≠ l5I → τ.reg y = σ1.reg y) ∧ τ.pos = σ.pos)
    ⟨fun _ hj => absurd hj (Nat.not_lt_zero _), fun _ _ => rfl, fun _ _ => rfl, rfl⟩
    (by
      intro j hj τ ⟨hprev, harr, hreg, hpos⟩
      have hjn : j < n := by simp [σ1] at hj; exact hj
      set τ0 := τ.set l5I j
      have hsf_j : E.A * (j + 1) ≤ 2 ^ (E.w - 1) := le_trans (Nat.mul_le_mul_left _ (by omega)) hAn
      have haj : τ0.arr 2200 j = a j := by
        rw [show τ0.arr 2200 = σ.arr 2200 from harr 2200 (by decide)]; exact ha j hjn
      have hst : den E (.sto aL5W (.r l5I) (.ld 2200 (.r l5I))) τ0 = (.ok (τ0.setA aL5W j (a j)), 8) := by
        simp only [den, sf, ev, τ0, St.set_reg, ↓reduceIte, Nat.mod_eq_of_lt (by omega : j < 2 ^ E.w),
          hsf_j, decide_true, Bool.and_self, haj, Nat.mod_eq_of_lt (ha_lt j hjn), ecost]
      refine ⟨τ0.setA aL5W j (a j), 8, hst, by omega, ?_,
        fun ar har => by rw [l5_setA_arr_ne _ _ _ har]; exact harr ar har,
        fun y hy => by simp [τ0, hy, hreg y hy], by simp [τ0, hpos]⟩
      intro k hk
      rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | rfl
      · simp [τ0, hlt.ne, hprev k hlt]
      · simp)
  have rN1 : σ1.reg l5N = n := by simp [σ1]
  rw [rN1] at hcp hcc_cp hIc
  set σ2 := τc.set l5I n
  set σ3 := σ2.set l5m m
  have s3 : den E (.asg l5m (.r 1904)) σ2 = (.ok σ3, 2) :=
    al_asg rfl (by simp [ev, σ2, hIc.2.2.1 1904 (by decide), σ1, rm, Nat.mod_eq_of_lt hmlt])
  set σ4 := σ3.set l5PowM (2 ^ m)
  have s4 : den E (.asg l5PowM (.bin .shl (.k 1) (.r l5m))) σ3 = (.ok σ4, 6) := by
    simpa [ecost, cc] using al_asg (E := E) (σ := σ3) (x := l5PowM)
      (e := .bin .shl (.k 1) (.r l5m)) (v := 2 ^ m) rfl (by
        simp only [ev, σ3, St.set_reg, ↓reduceIte, Nat.mod_eq_of_lt h1w, Nat.mod_eq_of_lt hmlt, opv,
          Nat.shiftLeft_eq, one_mul, Nat.mod_eq_of_lt h2m_lt])
  set σ5 := σ4.set l5Base 0
  have s5 : den E (.asg l5Base (.k 0)) σ4 = (.ok σ5, 2) := by simp [den, ev, sf, ecost, σ5]
  obtain ⟨τ6, c6, d6, hc6, ⟨L0, hA0, hL0, hP0, hM0⟩, hfr6, har6, hp6⟩ :=
    l5BlkSumC_den (E := E) aL5B0 n m 0 a σ5 (by decide) (by decide) (by decide) hA hw hmw (by omega)
      hSumW hAn hA2m (by simp [σ5, σ4, σ3]) (by simp [σ5, σ4]) (by simp [σ5])
      (fun j hj => by simp only [σ5, σ4, σ3, σ2, St.set_arr]; exact hIc.1 j hj)
  have hL0_lt : L0.length < 2 ^ E.w := by
    have hcard := list_len_eq_sumSet_card a (blockFin n m 0) L0 hP0 hM0
    have hle : (sumSet (fun i : Fin n => (a i.val : ℤ)) (blockFin n m 0)).card ≤ 2 ^ (blockFin n m 0).card := by
      unfold sumSet; exact card_image_le.trans (by rw [card_powerset])
    have hbc : (blockFin n m 0).card ≤ m := by
      have hsub : (blockFin n m 0).image Fin.val ⊆ range m := by
        intro x hx; obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
        simp only [blockFin, mem_filter, mem_univ, true_and] at hi; exact mem_range.mpr (by omega)
      have := (card_image_of_injective _ Fin.val_injective).symm.le.trans (card_le_card hsub)
      simpa using this
    calc L0.length = (sumSet _ (blockFin n m 0)).card := hcard
      _ ≤ 2 ^ (blockFin n m 0).card := hle
      _ ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hbc
      _ < 2 ^ E.w := h2m_lt
  set σ7 := τ6.set l5N0 L0.length
  have s7 : den E (.asg l5N0 (.r oL)) τ6 = (.ok σ7, 2) :=
    al_asg rfl (by simp [ev, hL0, Nat.mod_eq_of_lt hL0_lt])
  have rm7 : σ7.reg l5m = m := by
    simp only [σ7, St.set_reg, show l5m ≠ l5N0 by decide, ↓reduceIte]
    rw [hfr6 l5m (by decide +kernel)]; simp [σ5, σ4, σ3]
  have rP7 : σ7.reg l5PowM = 2 ^ m := by
    simp only [σ7, St.set_reg, show l5PowM ≠ l5N0 by decide, ↓reduceIte]
    rw [hfr6 l5PowM (by decide +kernel)]; simp [σ5, σ4]
  set σ8 := σ7.set l5Base (2 * m)
  have s8 : den E (.asg l5Base (.bin .mul (.k 2) (.r l5m))) σ7 = (.ok σ8, 7) := by
    simpa [ecost, cc] using al_asg (E := E) (σ := σ7) (x := l5Base)
      (e := .bin .mul (.k 2) (.r l5m)) (v := 2 * m) rfl (by
        simp only [ev, rm7, Nat.mod_eq_of_lt (by omega : 2 < 2 ^ E.w), Nat.mod_eq_of_lt hmlt]
        rw [opv_mul (by omega), Nat.mod_eq_of_lt (by omega)])
  obtain ⟨τ9, c9, d9, hc9, ⟨L2, hA2, hL2, hP2, hM2⟩, hfr9, har9, hp9⟩ :=
    l5BlkSumC_den (E := E) aL5B2 n m 2 a σ8 (by decide) (by decide) (by decide) hA hw hmw (by omega)
      hSumW hAn hA2m (by simp [σ8, rm7]) (by simp [σ8, rP7]) (by simp [σ8])
      (fun j hj => by
        simp only [σ8, σ7, St.set_arr]
        rw [har6 aL5W (by decide) (by decide)]
        simp only [σ5, σ4, σ3, σ2, St.set_arr]; exact hIc.1 j hj)
  have hL2_lt : L2.length < 2 ^ E.w := by
    have hcard := list_len_eq_sumSet_card a (blockFin n m 2) L2 hP2 hM2
    have hle : (sumSet (fun i : Fin n => (a i.val : ℤ)) (blockFin n m 2)).card ≤ 2 ^ (blockFin n m 2).card := by
      unfold sumSet; exact card_image_le.trans (by rw [card_powerset])
    have hbc : (blockFin n m 2).card ≤ m := by
      have hsub : (blockFin n m 2).image (fun i : Fin n => i.val - 2 * m) ⊆ range m := by
        intro x hx; obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
        simp only [blockFin, mem_filter, mem_univ, true_and] at hi; exact mem_range.mpr (by omega)
      have hinj : Set.InjOn (fun i : Fin n => i.val - 2 * m) (blockFin n m 2) := by
        intro i1 h1 i2 h2 heq
        simp only [mem_coe, blockFin, mem_filter, mem_univ, true_and] at h1 h2
        dsimp only at heq
        exact Fin.ext (by omega)
      have := (card_image_of_injOn hinj).symm.le.trans (card_le_card hsub)
      simpa using this
    calc L2.length = (sumSet _ (blockFin n m 2)).card := hcard
      _ ≤ 2 ^ (blockFin n m 2).card := hle
      _ ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hbc
      _ < 2 ^ E.w := h2m_lt
  set τ10 := τ9.set l5N2 L2.length
  have s10 : den E (.asg l5N2 (.r oL)) τ9 = (.ok τ10, 2) :=
    al_asg rfl (by simp [ev, hL2, Nat.mod_eq_of_lt hL2_lt])
  have hall : den E l5MitmCheckC σ =
      (.ok τ10, 2 + (cc_cp + (2 + (6 + (2 + (c6 + (2 + (7 + (c9 + 2))))))))) := by
    unfold l5MitmCheckC
    rw [den_seq_ok s1, den_seq_ok hcp, den_seq_ok s3, den_seq_ok s4, den_seq_ok s5,
      den_seq_ok d6, den_seq_ok s7, den_seq_ok s8, den_seq_ok d9, s10]
  refine ⟨τ10, _, hall, ?_, ⟨L0, L2, ?_, ?_, hP0, hM0, ArrL.set hA2 _ _, by simp [τ10], hP2, hM2⟩,
    fun y hy => den_frame (E := E) l5MitmCheckC σ τ10 (by rw [hall]) y hy,
    fun ar hW hT h0 h2 => by
      simp only [τ10, St.set_arr]
      rw [har9 ar hT h2]; simp only [σ8, σ7, St.set_arr]
      rw [har6 ar hT h0]; simp only [σ5, σ4, σ3, σ2, St.set_arr]
      exact hIc.2.1 ar hW,
    by simp [τ10, hp9, σ8, σ7, hp6, σ5, σ4, σ3, σ2, hIc.2.2.2]⟩
  · unfold l5MitmChkCost; dsimp only; change _ ≤ 25 * n + 2 * (2 ^ m * (26 * m + 25) + 350 * (2 ^ m * (m + 1) + 1) + 15) + 100; omega
  · intro k hk; simp only [τ10, St.set_arr]
    rw [har9 aL5B0 (by decide) (by decide)]; simp only [σ8, σ7, St.set_arr]; exact hA0 k hk
  · simp only [τ10, St.set_reg, show l5N0 ≠ l5N2 by decide, ↓reduceIte]
    rw [hfr9 l5N0 (by decide +kernel)]; simp [σ8, σ7]

/-- Helper: copy two contiguous slices `[b1, b1+k1)` and `[b2, b2+k2)` from `arr 2200` into
`aL5W[0 .. k1+k2)`, run `l5BlkSumC aL5B1`, and set `l5N1 := oL`. -/
private theorem l5MitmHalf_den (n b1 k1 b2 k2 : ℕ) (a : ℕ → ℕ) (σ : St)
    (hA : 1 ≤ E.A) (hw : 1 ≤ E.w) (hk1w : k1 + k2 < E.w) (hbd1 : b1 + k1 ≤ n) (hbd2 : b2 + k2 ≤ n)
    (hdisj : b1 + k1 ≤ b2)
    (hSumW : (∑ j ∈ range n, a j) < 2 ^ E.w)
    (hAn : E.A * (n + 1) ≤ 2 ^ (E.w - 1))
    (hA2k : E.A * (4 * 2 ^ (k1 + k2) + 4) ≤ 2 ^ (E.w - 1))
    (rB1 rK1 rB2 rK2 : ℕ)
    (hB1_ne : rB1 ≠ l5I ∧ rB1 ≠ l5m ∧ rB1 ≠ l5PowM ∧ rB1 ≠ l5Base)
    (hK1_ne : rK1 ≠ l5I ∧ rK1 ≠ l5m ∧ rK1 ≠ l5PowM ∧ rK1 ≠ l5Base)
    (hB2_ne : rB2 ≠ l5I ∧ rB2 ≠ l5m ∧ rB2 ≠ l5PowM ∧ rB2 ≠ l5Base)
    (hK2_ne : rK2 ≠ l5I ∧ rK2 ≠ l5m ∧ rK2 ≠ l5PowM ∧ rK2 ≠ l5Base)
    (h1 : σ.reg rB1 = b1) (h2 : σ.reg rK1 = k1) (h3 : σ.reg rB2 = b2) (h4 : σ.reg rK2 = k2)
    (ha : ∀ j < n, σ.arr 2200 j = a j) :
    let Sset : Finset (Fin n) := univ.filter fun i : Fin n =>
      (b1 ≤ i.val ∧ i.val < b1 + k1) ∨ (b2 ≤ i.val ∧ i.val < b2 + k2)
    ∃ τ c, den E (l5MitmHalfC rB1 rK1 rB2 rK2) σ = (.ok τ, c) ∧
      c ≤ 20 * (k1 + k2) + (2 ^ (k1 + k2) * (26 * (k1 + k2) + 25) + 350 * (2 ^ (k1 + k2) * (k1 + k2 + 1) + 1) + 15) + 25 ∧
      (∃ T : List ℕ, ArrL aL5B1 T τ ∧ τ.reg l5N1 = T.length ∧ T.length ≤ 2 ^ (k1 + k2) ∧
        (∀ x : ℕ, x ∈ T ↔ (x : ℤ) ∈ sumSet (fun i : Fin n => (a i.val : ℤ)) Sset)) ∧
      (∀ y, y ∉ wr (l5MitmHalfC rB1 rK1 rB2 rK2) → τ.reg y = σ.reg y) ∧
      (∀ ar, ar ≠ aL5W → ar ≠ aL5Tmp → ar ≠ aL5B1 → τ.arr ar = σ.arr ar) ∧ τ.pos = σ.pos := by
  set k := k1 + k2
  let w : ℕ → ℕ := fun j => if j < k1 then a (b1 + j) else a (b2 + (j - k1))
  have h1w : 1 < 2 ^ E.w := lt_of_lt_of_le (by norm_num) (Nat.pow_le_pow_right (by norm_num) hw)
  have hnw : n < 2 ^ E.w := by
    have : n + 1 ≤ 2 ^ (E.w - 1) := le_trans (Nat.le_mul_of_pos_left _ hA) hAn
    have : 2 ^ (E.w - 1) < 2 ^ E.w := Nat.pow_lt_pow_right (by norm_num) (by omega)
    omega
  have h2k_lt : 2 ^ k < 2 ^ E.w := Nat.pow_lt_pow_right (by norm_num) hk1w
  have hSumW' : ∑ j ∈ range k, w j < 2 ^ E.w := by
    let f : ℕ → ℕ := fun j => if j < k1 then b1 + j else b2 + (j - k1)
    have hinj : Set.InjOn f (range k) := by
      intro x hx y hy hxy
      simp only [mem_coe, mem_range] at hx hy
      dsimp only [f] at hxy
      split_ifs at hxy <;> omega
    have hsub : (range k).image f ⊆ range n := by
      intro z hz; obtain ⟨j, hj, rfl⟩ := mem_image.mp hz
      simp only [mem_range] at hj ⊢; dsimp only [f]; split_ifs <;> omega
    have hle : ∑ j ∈ range k, w j ≤ ∑ z ∈ range n, a z := by
      calc ∑ j ∈ range k, w j = ∑ j ∈ range k, a (f j) := by
            apply sum_congr rfl; intro j _; simp only [w, f]; split_ifs <;> rfl
        _ = ∑ z ∈ (range k).image f, a z := (sum_image hinj).symm
        _ ≤ ∑ z ∈ range n, a z := sum_le_sum_of_subset hsub
    exact lt_of_le_of_lt hle hSumW
  have ha_lt : ∀ j < n, a j < 2 ^ E.w := fun j hj =>
    lt_of_le_of_lt (single_le_sum (f := a) (fun _ _ => Nat.zero_le _) (mem_range.mpr hj)) hSumW
  -- Loop 1: copy b1+[0..k1) into aL5W[0..k1)
  obtain ⟨τ1, c1, d1, hc1, hI1⟩ := rep_inv (E := E)
    (s := .sto aL5W (.r l5I) (.ld 2200 (.bin .add (.r rB1) (.r l5I)))) (c := l5I) (n := rK1) (σ := σ)
    (by rw [h2]; omega) 14
    (fun t τ => (∀ j < t, τ.arr aL5W j = a (b1 + j)) ∧ (∀ ar, ar ≠ aL5W → τ.arr ar = σ.arr ar) ∧
      (∀ y, y ≠ l5I → τ.reg y = σ.reg y) ∧ τ.pos = σ.pos)
    ⟨fun _ hj => absurd hj (Nat.not_lt_zero _), fun _ _ => rfl, fun _ _ => rfl, rfl⟩
    (by
      intro j hj τ ⟨hprev, harr, hreg, hpos⟩
      rw [h2] at hj
      set τ0 := τ.set l5I j
      have hsf_j : E.A * (j + 1) ≤ 2 ^ (E.w - 1) := le_trans (Nat.mul_le_mul_left _ (by omega)) hAn
      have hsf_bj : E.A * (b1 + j + 1) ≤ 2 ^ (E.w - 1) := le_trans (Nat.mul_le_mul_left _ (by omega)) hAn
      have hB1t : τ0.reg rB1 = b1 := by simp [τ0, hB1_ne.1, hreg rB1 hB1_ne.1, h1]
      have evI : ev E τ0 (.r l5I) = j := by simp [ev, τ0, Nat.mod_eq_of_lt (by omega : j < 2 ^ E.w)]
      have eIdx : ev E τ0 (.bin .add (.r rB1) (.r l5I)) = b1 + j := by
        simp only [ev, hB1t, τ0, St.set_reg, ↓reduceIte, Nat.mod_eq_of_lt (by omega : b1 < 2 ^ E.w),
          Nat.mod_eq_of_lt (by omega : j < 2 ^ E.w)]
        exact opv_add (by omega)
      have haj : τ0.arr 2200 (b1 + j) = a (b1 + j) := by
        rw [show τ0.arr 2200 = σ.arr 2200 from harr 2200 (by decide)]; exact ha (b1 + j) (by omega)
      have eLd : ev E τ0 (.ld 2200 (.bin .add (.r rB1) (.r l5I))) = a (b1 + j) := by
        show τ0.arr 2200 (ev E τ0 _) = _; rw [eIdx, haj]
      have hst : den E (.sto aL5W (.r l5I) (.ld 2200 (.bin .add (.r rB1) (.r l5I)))) τ0 =
          (.ok (τ0.setA aL5W j (a (b1 + j))), 10) := by
        simpa [ecost, Nat.mod_eq_of_lt (ha_lt (b1 + j) (by omega))] using
          den_sto_eq (E := E) (σ := τ0) (a := aL5W) (i := .r l5I)
            (v := .ld 2200 (.bin .add (.r rB1) (.r l5I))) (x := j) (y := a (b1 + j))
            rfl (by simp [sf, eIdx, hsf_bj]) evI eLd hsf_j
      refine ⟨τ0.setA aL5W j (a (b1 + j)), 10, hst, by omega, ?_,
        fun ar har => by rw [l5_setA_arr_ne _ _ _ har]; exact harr ar har,
        fun y hy => by simp [τ0, hy, hreg y hy], by simp [τ0, hpos]⟩
      intro i hi
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
      · simp [τ0, hlt.ne, hprev i hlt]
      · simp)
  rw [h2] at d1 hc1 hI1
  set σ1 := τ1.set l5I k1
  -- Loop 2: copy b2+[0..k2) into aL5W[k1..k1+k2)
  obtain ⟨τ2, c2, d2, hc2, hI2⟩ := rep_inv (E := E)
    (s := .sto aL5W (.bin .add (.r rK1) (.r l5I)) (.ld 2200 (.bin .add (.r rB2) (.r l5I))))
    (c := l5I) (n := rK2) (σ := σ1)
    (by simp [σ1, hK2_ne.1, hI1.2.2.1 rK2 hK2_ne.1, h4]; omega) 17
    (fun t τ => (∀ j < k1, τ.arr aL5W j = a (b1 + j)) ∧
      (∀ j < t, τ.arr aL5W (k1 + j) = a (b2 + j)) ∧
      (∀ ar, ar ≠ aL5W → τ.arr ar = σ.arr ar) ∧
      (∀ y, y ≠ l5I → τ.reg y = σ.reg y) ∧ τ.pos = σ.pos)
    ⟨by simpa [σ1] using hI1.1, fun _ hj => absurd hj (Nat.not_lt_zero _),
      by simpa [σ1] using hI1.2.1, fun y hy => by simp [σ1, hy, hI1.2.2.1 y hy], by simp [σ1, hI1.2.2.2]⟩
    (by
      intro j hj τ ⟨hprev1, hprev2, harr, hreg, hpos⟩
      have hjk2 : j < k2 := by simp [σ1, hK2_ne.1, hI1.2.2.1 rK2 hK2_ne.1, h4] at hj; exact hj
      set τ0 := τ.set l5I j
      have hsf_dst : E.A * (k1 + j + 1) ≤ 2 ^ (E.w - 1) := le_trans (Nat.mul_le_mul_left _ (by omega)) hAn
      have hsf_src : E.A * (b2 + j + 1) ≤ 2 ^ (E.w - 1) := le_trans (Nat.mul_le_mul_left _ (by omega)) hAn
      have hK1t : τ0.reg rK1 = k1 := by simp [τ0, hK1_ne.1, hreg rK1 hK1_ne.1, h2]
      have hB2t : τ0.reg rB2 = b2 := by simp [τ0, hB2_ne.1, hreg rB2 hB2_ne.1, h3]
      have eDst : ev E τ0 (.bin .add (.r rK1) (.r l5I)) = k1 + j := by
        simp only [ev, hK1t, τ0, St.set_reg, ↓reduceIte, Nat.mod_eq_of_lt (by omega : k1 < 2 ^ E.w),
          Nat.mod_eq_of_lt (by omega : j < 2 ^ E.w)]
        exact opv_add (by omega)
      have eSrc : ev E τ0 (.bin .add (.r rB2) (.r l5I)) = b2 + j := by
        simp only [ev, hB2t, τ0, St.set_reg, ↓reduceIte, Nat.mod_eq_of_lt (by omega : b2 < 2 ^ E.w),
          Nat.mod_eq_of_lt (by omega : j < 2 ^ E.w)]
        exact opv_add (by omega)
      have haj : τ0.arr 2200 (b2 + j) = a (b2 + j) := by
        rw [show τ0.arr 2200 = σ.arr 2200 from harr 2200 (by decide)]; exact ha (b2 + j) (by omega)
      have eLd : ev E τ0 (.ld 2200 (.bin .add (.r rB2) (.r l5I))) = a (b2 + j) := by
        show τ0.arr 2200 (ev E τ0 _) = _; rw [eSrc, haj]
      have hst : den E (.sto aL5W (.bin .add (.r rK1) (.r l5I)) (.ld 2200 (.bin .add (.r rB2) (.r l5I)))) τ0 =
          (.ok (τ0.setA aL5W (k1 + j) (a (b2 + j))), 12) := by
        simpa [ecost, Nat.mod_eq_of_lt (ha_lt (b2 + j) (by omega))] using
          den_sto_eq (E := E) (σ := τ0) (a := aL5W) (i := .bin .add (.r rK1) (.r l5I))
            (v := .ld 2200 (.bin .add (.r rB2) (.r l5I))) (x := k1 + j) (y := a (b2 + j))
            rfl (by simp [sf, eSrc, hsf_src]) eDst eLd hsf_dst
      refine ⟨τ0.setA aL5W (k1 + j) (a (b2 + j)), 12, hst, by omega,
        fun i hi => by simp only [St.setA_arr, true_and, show i ≠ k1 + j by omega, ↓reduceIte, τ0, St.set_arr]; exact hprev1 i hi, ?_,
        fun ar har => by rw [l5_setA_arr_ne _ _ _ har]; exact harr ar har,
        fun y hy => by simp [τ0, hy, hreg y hy], by simp [τ0, hpos]⟩
      intro i hi
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
      · simp only [St.setA_arr, true_and, show k1 + i ≠ k1 + j by omega, ↓reduceIte, τ0, St.set_arr]; exact hprev2 i hlt
      · simp)
  have hK2_1 : σ1.reg rK2 = k2 := by simp [σ1, hK2_ne.1, hI1.2.2.1 rK2 hK2_ne.1, h4]
  rw [hK2_1] at d2 hc2 hI2
  set σ2 := τ2.set l5I k2
  set σ3 := σ2.set l5m k
  have s3 : den E (.asg l5m (.bin .add (.r rK1) (.r rK2))) σ2 = (.ok σ3, 4) := by
    simpa [ecost, cc] using al_asg (E := E) (σ := σ2) (x := l5m)
      (e := .bin .add (.r rK1) (.r rK2)) (v := k) rfl (by
        simp only [ev, σ2, St.set_reg, hK1_ne.1, hK2_ne.1, ↓reduceIte,
          hI2.2.2.2.1 rK1 hK1_ne.1, hI2.2.2.2.1 rK2 hK2_ne.1, h2, h4,
          Nat.mod_eq_of_lt (by omega : k1 < 2 ^ E.w), Nat.mod_eq_of_lt (by omega : k2 < 2 ^ E.w)]
        rw [opv_add (by omega), Nat.mod_eq_of_lt (by omega)])
  set σ4 := σ3.set l5PowM (2 ^ k)
  have s4 : den E (.asg l5PowM (.bin .shl (.k 1) (.r l5m))) σ3 = (.ok σ4, 6) := by
    simpa [ecost, cc] using al_asg (E := E) (σ := σ3) (x := l5PowM)
      (e := .bin .shl (.k 1) (.r l5m)) (v := 2 ^ k) rfl (by
        simp only [ev, σ3, St.set_reg, ↓reduceIte, Nat.mod_eq_of_lt h1w, Nat.mod_eq_of_lt (by omega : k < 2 ^ E.w),
          opv, Nat.shiftLeft_eq, one_mul, Nat.mod_eq_of_lt h2k_lt])
  set σ5 := σ4.set l5Base 0
  have s5 : den E (.asg l5Base (.k 0)) σ4 = (.ok σ5, 2) := by simp [den, ev, sf, ecost, σ5]
  have hw_arr : ∀ j < k, σ5.arr aL5W j = w j := by
    intro j hj
    simp only [σ5, σ4, σ3, σ2, St.set_arr, w]
    by_cases hjk1 : j < k1
    · rw [if_pos hjk1]; exact hI2.1 j hjk1
    · rw [if_neg hjk1]
      have := hI2.2.1 (j - k1) (by omega)
      rwa [show k1 + (j - k1) = j by omega] at this
  have hAk : E.A * (k + 1) ≤ 2 ^ (E.w - 1) := le_trans (Nat.mul_le_mul_left _ (by omega)) hAn
  obtain ⟨τ6, c6, d6, hc6, ⟨T, hAT, hLT, hPT, hMT⟩, hfr6, har6, hp6⟩ :=
    l5BlkSumC_den (E := E) aL5B1 k k 0 w σ5 (by decide) (by decide) (by decide) hA hw hk1w (by omega)
      hSumW' hAk hA2k (by simp [σ5, σ4, σ3]) (by simp [σ5, σ4]) (by simp [σ5]) hw_arr
  have hT_le : T.length ≤ 2 ^ k := by
    have hcard := list_len_eq_sumSet_card w (blockFin k k 0) T hPT hMT
    have hle : (sumSet (fun i : Fin k => (w i.val : ℤ)) (blockFin k k 0)).card ≤ 2 ^ (blockFin k k 0).card := by
      unfold sumSet; exact card_image_le.trans (by rw [card_powerset])
    have hbc : (blockFin k k 0).card ≤ k := by
      have := card_le_univ (blockFin k k 0); simpa [Fintype.card_fin] using this
    rw [hcard]; exact hle.trans (Nat.pow_le_pow_right (by norm_num) hbc)
  have hT_lt : T.length < 2 ^ E.w := lt_of_le_of_lt hT_le h2k_lt
  set τ7 := τ6.set l5N1 T.length
  have s7 : den E (.asg l5N1 (.r oL)) τ6 = (.ok τ7, 2) :=
    al_asg rfl (by simp [ev, hLT, Nat.mod_eq_of_lt hT_lt])
  have hall : den E (l5MitmHalfC rB1 rK1 rB2 rK2) σ = (.ok τ7, c1 + (c2 + (4 + (6 + (2 + (c6 + 2)))))) := by
    unfold l5MitmHalfC
    rw [den_seq_ok d1, den_seq_ok d2, den_seq_ok s3, den_seq_ok s4, den_seq_ok s5, den_seq_ok d6, s7]
  -- Equivalence between sumSet w (blockFin k k 0) and sumSet a Sset
  have hEqSum : ∀ x : ℕ, (x : ℤ) ∈ sumSet (fun i : Fin k => (w i.val : ℤ)) (blockFin k k 0) ↔
      (x : ℤ) ∈ sumSet (fun i : Fin n => (a i.val : ℤ))
        (univ.filter fun i : Fin n => (b1 ≤ i.val ∧ i.val < b1 + k1) ∨ (b2 ≤ i.val ∧ i.val < b2 + k2)) := by
    intro x
    let g : Fin k → Fin n := fun j =>
      if hj : j.val < k1 then ⟨b1 + j.val, by omega⟩ else ⟨b2 + (j.val - k1), by have := j.isLt; dsimp only [k] at this; omega⟩
    have hg_inj : Function.Injective g := by
      intro i j hij
      have hv := congrArg Fin.val hij
      have hi := i.isLt; have hj := j.isLt; dsimp only [k] at hi hj
      dsimp only [g] at hv
      by_cases h1 : i.val < k1 <;> by_cases h2 : j.val < k1 <;>
        simp only [h1, h2, ↓reduceDIte] at hv <;> apply Fin.ext <;> omega
    have hg_mem : ∀ j : Fin k, g j ∈ univ.filter fun i : Fin n =>
        (b1 ≤ i.val ∧ i.val < b1 + k1) ∨ (b2 ≤ i.val ∧ i.val < b2 + k2) := by
      intro j; have hj := j.isLt; dsimp only [k] at hj
      simp only [mem_filter, mem_univ, true_and, g]
      by_cases h1 : j.val < k1 <;> simp only [h1, ↓reduceDIte] <;> omega
    have hg_w : ∀ j : Fin k, a (g j).val = w j.val := by
      intro j; simp only [g, w]; by_cases h1 : j.val < k1 <;> simp only [h1, ↓reduceDIte, ↓reduceIte]
    have hbk : blockFin k k 0 = univ := by
      ext j; simp only [blockFin, mem_filter, mem_univ, true_and, zero_mul, zero_add, one_mul, Nat.zero_le, j.isLt, and_self]
    simp only [hbk, mem_sumSet]
    constructor
    · rintro ⟨S, -, hS⟩
      refine ⟨S.image g, fun z hz => ?_, ?_⟩
      · obtain ⟨j, _, rfl⟩ := mem_image.mp hz; exact hg_mem j
      · rw [sum_image (fun i _ j _ h => hg_inj h)]
        simpa [hg_w] using hS
    · rintro ⟨U, hU, hUs⟩
      let pre : Finset (Fin k) := univ.filter fun j => g j ∈ U
      have himg : pre.image g = U := by
        ext z; simp only [mem_image, pre, mem_filter, mem_univ, true_and]
        constructor
        · rintro ⟨j, hj, rfl⟩; exact hj
        · intro hz
          have hzf := hU hz
          simp only [mem_filter, mem_univ, true_and] at hzf
          rcases hzf with ⟨h1', h2'⟩ | ⟨h1', h2'⟩
          · refine ⟨⟨z.val - b1, by dsimp only [k]; omega⟩, ?_, ?_⟩
            · convert hz using 1; apply Fin.ext; simp only [g, show z.val - b1 < k1 by omega, ↓reduceDIte]; omega
            · apply Fin.ext; simp only [g, show z.val - b1 < k1 by omega, ↓reduceDIte]; omega
          · refine ⟨⟨k1 + (z.val - b2), by dsimp only [k]; omega⟩, ?_, ?_⟩
            · convert hz using 1; apply Fin.ext; simp only [g, show ¬ (k1 + (z.val - b2) < k1) by omega, ↓reduceDIte]; omega
            · apply Fin.ext; simp only [g, show ¬ (k1 + (z.val - b2) < k1) by omega, ↓reduceDIte]; omega
      refine ⟨pre, subset_univ _, ?_⟩
      rw [← hUs, ← himg, sum_image (fun i _ j _ h => hg_inj h)]
      apply sum_congr rfl; intro j _; simp [hg_w]
  refine ⟨τ7, _, hall, by dsimp only [k] at hc6 ⊢; omega,
    ⟨T, ArrL.set hAT _ _, by simp [τ7], hT_le, fun x => (hMT x).trans (hEqSum x)⟩,
    fun y hy => den_frame (E := E) _ σ τ7 (by rw [hall]) y hy,
    fun ar hW hT hB1 => by
      simp only [τ7, St.set_arr]
      rw [har6 ar hT hB1]; simp only [σ5, σ4, σ3, σ2, St.set_arr]
      exact hI2.2.2.1 ar hW,
    by simp [τ7, hp6, σ5, σ4, σ3, σ2, hI2.2.2.2.2]⟩

/-- Factored scan + halt lemma for `l5MitmScanC`. -/
private theorem l5MitmScanC_den (n t : ℕ) (LA LB : List ℕ) (τ13 : St)
    (hA : 1 ≤ E.A) (hw : 1 ≤ E.w) (hnw : n < 2 ^ E.w) (htw : t + 1 < 2 ^ E.w)
    (hLA_w : ∀ x ∈ LA, x < 2 ^ E.w) (hLB_w : ∀ y ∈ LB, y < 2 ^ E.w)
    (hLB_2n : LB.length < 2 ^ n)
    (hAM : E.A * (2 * LB.length + LA.length + 4) ≤ 2 ^ (E.w - 1))
    (hSortB : LB.Pairwise (· ≤ ·))
    (rNB : τ13.reg l5NB = LB.length) (rN : τ13.reg 2000 = n)
    (rt : τ13.reg 2005 = t) (rNA : τ13.reg l5NA = LA.length)
    (hALA : ArrL aL5SumA LA τ13) (hALB : ArrL aL5SumB LB τ13) :
    ∃ c, den E l5MitmScanC τ13 = (.halt (decide (∃ x ∈ LA, ∃ y ∈ LB, x + y = t)), c) ∧
      c ≤ LA.length * (43 * n + 55) + 30 := by
  have h1w : 1 < 2 ^ E.w := lt_of_lt_of_le (by norm_num) (Nat.pow_le_pow_right (by norm_num) hw)
  have hMlt : 2 * LB.length + LA.length + 4 ≤ 2 ^ (E.w - 1) := le_trans (Nat.le_mul_of_pos_left _ hA) hAM
  have e2w : 2 ^ E.w = 2 * 2 ^ (E.w - 1) := by rw [← pow_succ']; congr 1; omega
  have hLA_lt : LA.length < 2 ^ E.w := by omega
  have hLB_lt : LB.length < 2 ^ E.w := by omega
  set σ14 := τ13.set bN LB.length
  have s14 : den E (.asg bN (.r l5NB)) τ13 = (.ok σ14, 2) :=
    al_asg rfl (by simp [ev, rNB, Nat.mod_eq_of_lt hLB_lt])
  set σ15 := σ14.set bS n
  have s15 : den E (.asg bS (.r 2000)) σ14 = (.ok σ15, 2) :=
    al_asg rfl (by simp [ev, σ14, rN, Nat.mod_eq_of_lt hnw])
  set σ16 := σ15.set l5G 0
  have s16 : den E (.asg l5G (.k 0)) σ15 = (.ok σ16, 2) := by simp [den, ev, sf, ecost, σ16]
  set σ17 := σ16.set l5T5 (t + 1)
  have s17 : den E (.asg l5T5 (.bin .add (.r 2005) (.k 1))) σ16 = (.ok σ17, 6) := by
    simpa [ecost, cc] using al_asg (E := E) (σ := σ16) (x := l5T5)
      (e := .bin .add (.r 2005) (.k 1)) (v := t + 1) rfl (by
        simp only [ev, σ16, σ15, σ14, St.set_reg, show (2005 : ℕ) ≠ l5G by decide,
          show (2005 : ℕ) ≠ bS by decide, show (2005 : ℕ) ≠ bN by decide, ↓reduceIte,
          rt, Nat.mod_eq_of_lt (by omega : t < 2 ^ E.w), Nat.mod_eq_of_lt h1w]
        rw [opv_add htw, Nat.mod_eq_of_lt htw])
  let foundPre : ℕ → Prop := fun k => ∃ i : ℕ, ∃ hi : i < k, ∃ hiA : i < LA.length,
    ∃ y ∈ LB, LA[i]'hiA + y = t
  let Iscan : ℕ → St → Prop := fun k ρ =>
    ρ.reg bN = LB.length ∧ ρ.reg bS = n ∧ ρ.reg 2005 = t ∧ ρ.reg l5T5 = t + 1 ∧
    ρ.reg l5NA = LA.length ∧ ArrL aL5SumA LA ρ ∧ ArrL aL5SumB LB ρ ∧
    ρ.reg l5G = if foundPre k then 1 else 0
  have hALA17 : ArrL aL5SumA LA σ17 := ArrL.set (ArrL.set (ArrL.set (ArrL.set hALA _ _) _ _) _ _) _ _
  have hALB17 : ArrL aL5SumB LB σ17 := ArrL.set (ArrL.set (ArrL.set (ArrL.set hALB _ _) _ _) _ _) _ _
  obtain ⟨τ18, c18, d18, hc18, hI18⟩ := rep_inv (E := E) (s := l5MitmScanOne) (c := l5I) (n := l5NA)
    (σ := σ17) (by simp [σ17, σ16, σ15, σ14, rNA, hLA_lt]) (43 * n + 52) Iscan
    ⟨by simp [σ17, σ16, σ15, σ14], by simp [σ17, σ16, σ15],
     by simp [σ17, σ16, σ15, σ14, rt], by simp [σ17],
     by simp [σ17, σ16, σ15, σ14, rNA], hALA17, hALB17, by simp [σ17, σ16, foundPre]⟩
    (by
      intro i hi ρ ⟨rbN, rbS, r2005, rT5, rNA', hA_r, hB_r, hrG⟩
      have hiA : i < LA.length := by simp [σ17, σ16, σ15, σ14, rNA] at hi; exact hi
      set ρ0 := ρ.set l5I i
      have hLAi_lt : LA[i]'hiA < 2 ^ E.w := hLA_w _ (List.getElem_mem hiA)
      have hsf_i : E.A * (i + 1) ≤ 2 ^ (E.w - 1) := le_trans (Nat.mul_le_mul_left _ (by omega)) hAM
      set ρ1 := ρ0.set l5U (LA[i]'hiA)
      have hsU : den E (.asg l5U (.ld aL5SumA (.r l5I))) ρ0 = (.ok ρ1, 5) := by
        simp only [den, sf, ev, ρ0, St.set_reg, St.set_arr, ↓reduceIte, Nat.mod_eq_of_lt (by omega : i < 2 ^ E.w),
          hsf_i, decide_true, Bool.and_self, hA_r i hiA, Nat.mod_eq_of_lt hLAi_lt, ecost, ρ1]
      have hsf_U : sf E ρ1 (.r l5U) = true := rfl
      have hsf_T5 : sf E ρ1 (.r l5T5) = true := rfl
      have eU : ev E ρ1 (.r l5U) = LA[i]'hiA := by simp [ev, ρ1, Nat.mod_eq_of_lt hLAi_lt]
      have eT5 : ev E ρ1 (.r l5T5) = t + 1 := by simp [ev, ρ1, ρ0, rT5, Nat.mod_eq_of_lt htw]
      by_cases hle : LA[i]'hiA ≤ t
      · set v := t - LA[i]'hiA
        have hv_lt : v < 2 ^ E.w := by omega
        set ρ2 := ρ1.set bV v
        have hsV : den E (.asg bV (.bin .sub (.r 2005) (.r l5U))) ρ1 = (.ok ρ2, 4) := by
          simpa [ecost, cc] using al_asg (E := E) (σ := ρ1) (x := bV)
            (e := .bin .sub (.r 2005) (.r l5U)) (v := v) rfl (by
              simp only [ev, ρ1, ρ0, St.set_reg, show (2005 : ℕ) ≠ l5U by decide,
                show (2005 : ℕ) ≠ l5I by decide, ↓reduceIte, r2005,
                Nat.mod_eq_of_lt (by omega : t < 2 ^ E.w), Nat.mod_eq_of_lt hLAi_lt]
              rw [opv_sub hle (by omega), Nat.mod_eq_of_lt hv_lt])
        obtain ⟨ρ3, cbs, dbs, hcbs, hbLo, hfr_bs, harr_bs, -⟩ :=
          bs_den (E := E) aL5SumB LB v n ρ2 hA hw (le_trans (Nat.mul_le_mul_left _ (by omega)) hAM)
            (ArrL.set (ArrL.set (ArrL.set hB_r _ _) _ _) _ _) hSortB
            (by simp [ρ2, ρ1, ρ0, rbN]) (by simp [ρ2]) hv_lt (by simp [ρ2, ρ1, ρ0, rbS]) hnw hLB_2n
        set lo := (LB.filter (· < v)).length
        have hlo_le : lo ≤ LB.length := List.length_filter_le _ _
        have eLo : ev E ρ3 (.r bLo) = lo := by simp [ev, hbLo, Nat.mod_eq_of_lt (by omega : lo < 2 ^ E.w)]
        have ebN : ev E ρ3 (.r bN) = LB.length := by
          rw [ev, hfr_bs bN (by decide) (by decide) (by decide) (by decide)]
          simp [ρ2, ρ1, ρ0, rbN, Nat.mod_eq_of_lt hLB_lt]
        have ebV : ev E ρ3 (.r bV) = v := by
          rw [ev, hfr_bs bV (by decide) (by decide) (by decide) (by decide)]
          simp [ρ2, Nat.mod_eq_of_lt hv_lt]
        have hmatch_iff : (∃ y ∈ LB, LA[i]'hiA + y = t) ↔ (∃ h : lo < LB.length, LB[lo]'h ≤ v) := by
          rw [← sorted_mem_iff_filter_lt LB hSortB v]
          constructor
          · rintro ⟨y, hy, heq⟩; convert hy using 1; omega
          · intro hv; exact ⟨v, hv, by omega⟩
        have hfp_step : foundPre (i + 1) ↔ (foundPre i ∨ ∃ y ∈ LB, LA[i]'hiA + y = t) := by
          constructor
          · rintro ⟨j, hj, hjA, y, hy, heq⟩
            rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
            · exact Or.inl ⟨j, hlt, hjA, y, hy, heq⟩
            · exact Or.inr ⟨y, hy, heq⟩
          · rintro (⟨j, hj, hjA, y, hy, heq⟩ | ⟨y, hy, heq⟩)
            · exact ⟨j, by omega, hjA, y, hy, heq⟩
            · exact ⟨i, by omega, hiA, y, hy, heq⟩
        have hG3 : ρ3.reg l5G = if foundPre i then 1 else 0 := by
          rw [hfr_bs l5G (by decide) (by decide) (by decide) (by decide)]; simp [ρ2, ρ1, ρ0, hrG]
        have hA3 : ArrL aL5SumA LA ρ3 := fun k hk => by rw [harr_bs]; exact hA_r k hk
        have hB3 : ArrL aL5SumB LB ρ3 := fun k hk => by rw [harr_bs]; exact hB_r k hk
        by_cases hlo_lt : lo < LB.length
        · have hsf_lo : E.A * (lo + 1) ≤ 2 ^ (E.w - 1) := le_trans (Nat.mul_le_mul_left _ (by omega)) hAM
          have hLBlo_val : ρ3.arr aL5SumB lo = LB[lo]'hlo_lt := hB3 lo hlo_lt
          have hLBlo_lt : LB[lo]'hlo_lt < 2 ^ E.w := hLB_w _ (List.getElem_mem hlo_lt)
          have hsf_ld : sf E ρ3 (.ld aL5SumB (.r bLo)) = true := by simp [sf, eLo, hsf_lo]
          have eLd : ev E ρ3 (.ld aL5SumB (.r bLo)) = LB[lo]'hlo_lt := by
            show ρ3.arr aL5SumB (ev E ρ3 (.r bLo)) = _; rw [eLo, hLBlo_val]
          by_cases hlt_v : v < LB[lo]'hlo_lt
          · have hno : ¬ ∃ y ∈ LB, LA[i]'hiA + y = t := by rw [hmatch_iff]; rintro ⟨_, hle'⟩; omega
            have hite2 := l5_den_ite_t (e1 := .r bV) (e2 := .ld aL5SumB (.r bLo)) (s2 := .asg l5G (.k 1))
              (E := E) (σ := ρ3) rfl hsf_ld (by rw [ebV, eLd]; exact hlt_v) (rfl : den E .skip ρ3 = (.ok ρ3, 0))
            have hite1 := l5_den_ite_t (e1 := .r bLo) (e2 := .r bN) (s2 := .skip) rfl rfl
              (by rw [eLo, ebN]; exact hlo_lt) hite2
            have hall1 := den_seq hsU (l5_den_ite_t (e1 := .r l5U) (e2 := .r l5T5) (s2 := .skip) hsf_U hsf_T5
              (by rw [eU, eT5]; omega) (den_seq hsV (den_seq dbs hite1)))
            refine ⟨ρ3, _, hall1, by simp only [ecost]; omega,
              by rw [hfr_bs bN (by decide) (by decide) (by decide) (by decide)]; simp [ρ2, ρ1, ρ0, rbN],
              by rw [hfr_bs bS (by decide) (by decide) (by decide) (by decide)]; simp [ρ2, ρ1, ρ0, rbS],
              by rw [hfr_bs 2005 (by decide) (by decide) (by decide) (by decide)]; simp [ρ2, ρ1, ρ0, r2005],
              by rw [hfr_bs l5T5 (by decide) (by decide) (by decide) (by decide)]; simp [ρ2, ρ1, ρ0, rT5],
              by rw [hfr_bs l5NA (by decide) (by decide) (by decide) (by decide)]; simp [ρ2, ρ1, ρ0, rNA'],
              hA3, hB3, by rw [hG3]; simp [hfp_step, hno]⟩
          · have hyes : ∃ y ∈ LB, LA[i]'hiA + y = t := hmatch_iff.mpr ⟨hlo_lt, by omega⟩
            have hsetG := den_asg_eq (E := E) (σ := ρ3) (x := l5G) (e := .k 1) (v := 1) rfl (ev_k h1w) h1w
            have hite2 := l5_den_ite_f (e1 := .r bV) (e2 := .ld aL5SumB (.r bLo)) (s1 := .skip)
              (E := E) (σ := ρ3) rfl hsf_ld (by rw [ebV, eLd]; exact hlt_v) hsetG
            have hite1 := l5_den_ite_t (e1 := .r bLo) (e2 := .r bN) (s2 := .skip) rfl rfl
              (by rw [eLo, ebN]; exact hlo_lt) hite2
            have hall1 := den_seq hsU (l5_den_ite_t (e1 := .r l5U) (e2 := .r l5T5) (s2 := .skip) hsf_U hsf_T5
              (by rw [eU, eT5]; omega) (den_seq hsV (den_seq dbs hite1)))
            refine ⟨ρ3.set l5G 1, _, hall1, by simp only [ecost, cc_one]; omega,
              by simp only [St.set_reg, show bN ≠ l5G by decide, ↓reduceIte]; rw [hfr_bs bN (by decide) (by decide) (by decide) (by decide)]; simp [ρ2, ρ1, ρ0, rbN],
              by simp only [St.set_reg, show bS ≠ l5G by decide, ↓reduceIte]; rw [hfr_bs bS (by decide) (by decide) (by decide) (by decide)]; simp [ρ2, ρ1, ρ0, rbS],
              by simp only [St.set_reg, show (2005 : ℕ) ≠ l5G by decide, ↓reduceIte]; rw [hfr_bs 2005 (by decide) (by decide) (by decide) (by decide)]; simp [ρ2, ρ1, ρ0, r2005],
              by simp only [St.set_reg, show l5T5 ≠ l5G by decide, ↓reduceIte]; rw [hfr_bs l5T5 (by decide) (by decide) (by decide) (by decide)]; simp [ρ2, ρ1, ρ0, rT5],
              by simp only [St.set_reg, show l5NA ≠ l5G by decide, ↓reduceIte]; rw [hfr_bs l5NA (by decide) (by decide) (by decide) (by decide)]; simp [ρ2, ρ1, ρ0, rNA'],
              ArrL.set hA3 _ _, ArrL.set hB3 _ _, by simp [hfp_step, hyes]⟩
        · have hno : ¬ ∃ y ∈ LB, LA[i]'hiA + y = t := by rw [hmatch_iff]; rintro ⟨h', _⟩; exact hlo_lt h'
          have hite1 := l5_den_ite_f (e1 := .r bLo) (e2 := .r bN)
            (s1 := .ite (.r bV) (.ld aL5SumB (.r bLo)) .skip (.asg l5G (.k 1)))
            rfl rfl (by rw [eLo, ebN]; exact hlo_lt) (rfl : den E .skip ρ3 = (.ok ρ3, 0))
          have hall1 := den_seq hsU (l5_den_ite_t (e1 := .r l5U) (e2 := .r l5T5) (s2 := .skip) hsf_U hsf_T5
            (by rw [eU, eT5]; omega) (den_seq hsV (den_seq dbs hite1)))
          refine ⟨ρ3, _, hall1, by simp only [ecost]; omega,
            by rw [hfr_bs bN (by decide) (by decide) (by decide) (by decide)]; simp [ρ2, ρ1, ρ0, rbN],
            by rw [hfr_bs bS (by decide) (by decide) (by decide) (by decide)]; simp [ρ2, ρ1, ρ0, rbS],
            by rw [hfr_bs 2005 (by decide) (by decide) (by decide) (by decide)]; simp [ρ2, ρ1, ρ0, r2005],
            by rw [hfr_bs l5T5 (by decide) (by decide) (by decide) (by decide)]; simp [ρ2, ρ1, ρ0, rT5],
            by rw [hfr_bs l5NA (by decide) (by decide) (by decide) (by decide)]; simp [ρ2, ρ1, ρ0, rNA'],
            hA3, hB3, by rw [hG3]; simp [hfp_step, hno]⟩
      · have hno : ¬ ∃ y ∈ LB, LA[i]'hiA + y = t := by rintro ⟨y, _, heq⟩; omega
        have hfp_step : foundPre (i + 1) ↔ foundPre i := by
          constructor
          · rintro ⟨j, hj, hjA, y, hy, heq⟩
            rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
            · exact ⟨j, hlt, hjA, y, hy, heq⟩
            · exact absurd ⟨y, hy, heq⟩ hno
          · rintro ⟨j, hj, hjA, y, hy, heq⟩; exact ⟨j, by omega, hjA, y, hy, heq⟩
        have hall1 := den_seq hsU (l5_den_ite_f (e1 := .r l5U) (e2 := .r l5T5)
          (s1 := .seq (.asg bV (.bin .sub (.r 2005) (.r l5U))) (.seq (bsC aL5SumB)
            (.ite (.r bLo) (.r bN) (.ite (.r bV) (.ld aL5SumB (.r bLo)) .skip (.asg l5G (.k 1))) .skip)))
          hsf_U hsf_T5 (by rw [eU, eT5]; omega) (rfl : den E .skip ρ1 = (.ok ρ1, 0)))
        refine ⟨ρ1, _, hall1, by simp only [ecost]; omega,
          by simp [ρ1, ρ0, rbN], by simp [ρ1, ρ0, rbS], by simp [ρ1, ρ0, r2005],
          by simp [ρ1, ρ0, rT5], by simp [ρ1, ρ0, rNA'],
          ArrL.set (ArrL.set hA_r _ _) _ _, ArrL.set (ArrL.set hB_r _ _) _ _,
          by simp [ρ1, ρ0, hrG, hfp_step]⟩)
  have rNA_17 : σ17.reg l5NA = LA.length := by simp [σ17, σ16, σ15, σ14, rNA]
  rw [rNA_17] at d18 hc18 hI18
  have hf_iff : foundPre LA.length ↔ (∃ x ∈ LA, ∃ y ∈ LB, x + y = t) := by
    constructor
    · rintro ⟨i, _, hiA, y, hy, heq⟩; exact ⟨LA[i]'hiA, List.getElem_mem hiA, y, hy, heq⟩
    · rintro ⟨x, hx, y, hy, heq⟩
      obtain ⟨i, hiA, rfl⟩ := List.getElem_of_mem hx
      exact ⟨i, hiA, hiA, y, hy, heq⟩
  set σ19 := τ18.set l5I LA.length
  have rG19 : σ19.reg l5G = if foundPre LA.length then 1 else 0 := by simp [σ19, hI18.2.2.2.2.2.2.2]
  have hpre : den E l5MitmScanC τ13 =
      ((den E (.ite (.r l5G) (.k 1) (.halt false) (.halt true)) σ19).1,
        2 + (2 + (2 + (6 + (c18 + (den E (.ite (.r l5G) (.k 1) (.halt false) (.halt true)) σ19).2))))) := by
    unfold l5MitmScanC
    rw [den_seq_ok s14, den_seq_ok s15, den_seq_ok s16, den_seq_ok s17, den_seq_ok d18]
  rw [show 43 * n + 52 + 3 = 43 * n + 55 by omega] at hc18
  by_cases hfnd : foundPre LA.length
  · have hdec : decide (∃ x ∈ LA, ∃ y ∈ LB, x + y = t) = true := decide_eq_true (hf_iff.mp hfnd)
    have hbr : den E (.ite (.r l5G) (.k 1) (.halt false) (.halt true)) σ19 = (.halt true, 7) := by
      simp [den, sf, ev, rG19, hfnd, Nat.mod_eq_of_lt h1w]
    rw [hdec]
    refine ⟨2 + (2 + (2 + (6 + (c18 + 7)))), by rw [hpre, hbr], by omega⟩
  · have hdec : decide (∃ x ∈ LA, ∃ y ∈ LB, x + y = t) = false := decide_eq_false (fun h => hfnd (hf_iff.mpr h))
    have hbr : den E (.ite (.r l5G) (.k 1) (.halt false) (.halt true)) σ19 = (.halt false, 6) := by
      simp [den, sf, ev, rG19, hfnd, Nat.mod_eq_of_lt h1w]
    rw [hdec]
    refine ⟨2 + (2 + (2 + (6 + (c18 + 6)))), by rw [hpre, hbr], by omega⟩

/-- Exact 4-part partition equivalence for `l5MitmSolveC`. -/
private theorem l5Mitm_partition_iff {n t : ℕ} (a : ℕ → ℕ) (B0 L1 B2 R1 : Finset (Fin n))
    (hDL : Disjoint B0 L1) (hDR : Disjoint B2 R1) (hDLR : Disjoint (B0 ∪ L1) (B2 ∪ R1))
    (hCov : (B0 ∪ L1) ∪ (B2 ∪ R1) = univ)
    (L0 T1 L2 T2 LA LB : List ℕ)
    (hM0 : ∀ x : ℕ, x ∈ L0 ↔ (x : ℤ) ∈ sumSet (fun i : Fin n => (a i.val : ℤ)) B0)
    (hMT1 : ∀ x : ℕ, x ∈ T1 ↔ (x : ℤ) ∈ sumSet (fun i : Fin n => (a i.val : ℤ)) L1)
    (hM2 : ∀ x : ℕ, x ∈ L2 ↔ (x : ℤ) ∈ sumSet (fun i : Fin n => (a i.val : ℤ)) B2)
    (hMT2 : ∀ x : ℕ, x ∈ T2 ↔ (x : ℤ) ∈ sumSet (fun i : Fin n => (a i.val : ℤ)) R1)
    (hMLA : ∀ z, z ∈ LA ↔ ∃ x ∈ L0, ∃ y ∈ T1, z = x + y)
    (hMLB : ∀ z, z ∈ LB ↔ ∃ x ∈ L2, ∃ y ∈ T2, z = x + y) :
    (∃ x ∈ LA, ∃ y ∈ LB, x + y = t) ↔ (∃ S : Finset (Fin n), ∑ i ∈ S, a i.val = t) := by
  constructor
  · rintro ⟨x, hx, y, hy, hxy⟩
    obtain ⟨x0, hx0, x1, hx1, rfl⟩ := (hMLA x).mp hx
    obtain ⟨y0, hy0, y1, hy1, rfl⟩ := (hMLB y).mp hy
    obtain ⟨S0, hS0, hs0⟩ := mem_sumSet.mp ((hM0 x0).mp hx0)
    obtain ⟨SL, hSL, hsL⟩ := mem_sumSet.mp ((hMT1 x1).mp hx1)
    obtain ⟨S2, hS2, hs2⟩ := mem_sumSet.mp ((hM2 y0).mp hy0)
    obtain ⟨SR, hSR, hsR⟩ := mem_sumSet.mp ((hMT2 y1).mp hy1)
    refine ⟨(S0 ∪ SL) ∪ (S2 ∪ SR), ?_⟩
    have hd1 : Disjoint S0 SL := Disjoint.mono hS0 hSL hDL
    have hd2 : Disjoint S2 SR := Disjoint.mono hS2 hSR hDR
    have hd3 : Disjoint (S0 ∪ SL) (S2 ∪ SR) :=
      Disjoint.mono (union_subset_union hS0 hSL) (union_subset_union hS2 hSR) hDLR
    have hZ : ((∑ i ∈ (S0 ∪ SL) ∪ (S2 ∪ SR), a i.val : ℕ) : ℤ) = (t : ℤ) := by
      push_cast; rw [sum_union hd3, sum_union hd1, sum_union hd2, hs0, hsL, hs2, hsR]
      exact_mod_cast hxy
    exact Int.ofNat.inj hZ
  · rintro ⟨S, hS⟩
    set S0 := S ∩ B0; set SL := S ∩ L1; set S2 := S ∩ B2; set SR := S ∩ R1
    have hpar : S = (S0 ∪ SL) ∪ (S2 ∪ SR) := by
      ext i; simp only [S0, SL, S2, SR, mem_union, mem_inter]
      have hi : i ∈ (B0 ∪ L1) ∪ (B2 ∪ R1) := by rw [hCov]; exact mem_univ i
      simp only [mem_union] at hi; tauto
    have hd1 : Disjoint S0 SL := Disjoint.mono inter_subset_right inter_subset_right hDL
    have hd2 : Disjoint S2 SR := Disjoint.mono inter_subset_right inter_subset_right hDR
    have hd3 : Disjoint (S0 ∪ SL) (S2 ∪ SR) :=
      Disjoint.mono (union_subset_union inter_subset_right inter_subset_right)
        (union_subset_union inter_subset_right inter_subset_right) hDLR
    refine ⟨∑ i ∈ S0, a i.val + ∑ i ∈ SL, a i.val, ?_,
      ∑ i ∈ S2, a i.val + ∑ i ∈ SR, a i.val, ?_, ?_⟩
    · exact (hMLA _).mpr ⟨_, (hM0 _).mpr (mem_sumSet.mpr ⟨S0, inter_subset_right, by push_cast; rfl⟩),
        _, (hMT1 _).mpr (mem_sumSet.mpr ⟨SL, inter_subset_right, by push_cast; rfl⟩), rfl⟩
    · exact (hMLB _).mpr ⟨_, (hM2 _).mpr (mem_sumSet.mpr ⟨S2, inter_subset_right, by push_cast; rfl⟩),
        _, (hMT2 _).mpr (mem_sumSet.mpr ⟨SR, inter_subset_right, by push_cast; rfl⟩), rfl⟩
    · rw [← hS, hpar, sum_union hd3, sum_union hd1, sum_union hd2]

/-- Correctness of `l5MitmSolveC`: halts with `decide (∃ S : Finset (Fin n), ∑ i ∈ S, a i = t)`. -/
private theorem l5MitmSolveC_den (n t : ℕ) (a : ℕ → ℕ) (L0 L2 : List ℕ) (σ : St)
    (hA : 1 ≤ E.A) (hw : 1 ≤ E.w) (hn : 2 ^ 10 ≤ n) (hnw : 2 * n + 2 < 2 ^ E.w) (hnmw : n < E.w)
    (hSumW : (∑ j ∈ range n, a j) < 2 ^ E.w) (htw : t + 1 < 2 ^ E.w)
    (hAn : E.A * (n + 1) ≤ 2 ^ (E.w - 1))
    (hAM : E.A * (4 * (l5CapMitm n * 2 ^ ((n - 2 * mBlock cfgR3 n) / 2 + 2)) + 2 * l5CapMitm n + 2 * 2 ^ ((n - 2 * mBlock cfgR3 n) / 2 + 2) + 8) ≤ 2 ^ (E.w - 1))
    (rN : σ.reg 2000 = n) (rt : σ.reg 2005 = t) (rm : σ.reg 1904 = mBlock cfgR3 n)
    (rf : σ.reg 1905 = n - 3 * mBlock cfgR3 n)
    (rN0 : σ.reg l5N0 = L0.length) (rN2 : σ.reg l5N2 = L2.length)
    (hL0_cap : L0.length ≤ l5CapMitm n) (hL2_cap : L2.length ≤ l5CapMitm n)
    (hA0 : ArrL aL5B0 L0 σ) (hA2 : ArrL aL5B2 L2 σ)
    (hM0 : ∀ x : ℕ, x ∈ L0 ↔ (x : ℤ) ∈ sumSet (fun i : Fin n => (a i.val : ℤ)) (blockFin n (mBlock cfgR3 n) 0))
    (hM2 : ∀ x : ℕ, x ∈ L2 ↔ (x : ℤ) ∈ sumSet (fun i : Fin n => (a i.val : ℤ)) (blockFin n (mBlock cfgR3 n) 2))
    (ha : ∀ j < n, σ.arr 2200 j = a j) :
    ∃ c, den E l5MitmSolveC σ =
        (.halt (decide (∃ S : Finset (Fin n), ∑ i ∈ S, a i.val = t)), c) ∧
      c ≤ l5MitmCost n - l5MitmChkCost n := by
  set m := mBlock cfgR3 n
  set f := n - 3 * m
  set m1 := m / 2; set f1 := f / 2; set k1 := m1 + f1
  set m2 := m - m1; set f2 := f - f1; set k2 := m2 + f2
  set k2b := (n - 2 * m) / 2 + 2
  set capM := l5CapMitm n
  set M := capM * 2 ^ k2b
  have hm3 : 3 * m ≤ n := by show 3 * (31909 * n / 100000) ≤ n; omega
  have hmf : 3 * m + f = n := by omega
  have hk1_le : k1 ≤ k2b := by omega
  have hk2_le : k2 ≤ k2b := by omega
  have hk1w : k1 < E.w := by omega
  have hk2w : k2 < E.w := by omega
  have h1w : 1 < 2 ^ E.w := lt_of_lt_of_le (by norm_num) (Nat.pow_le_pow_right (by norm_num) hw)
  have h2w : 2 < 2 ^ E.w := by omega
  have h3w : 3 < 2 ^ E.w := by omega
  have hM_lt_2n : M < 2 ^ n := by
    have h1 : m - 18 * n / 1000 + k2b < n := by
      show mBlock cfgR3 n - 18 * n / 1000 + ((n - 2 * mBlock cfgR3 n) / 2 + 2) < n
      unfold mBlock cfgR3; dsimp only; omega
    calc M = 2 ^ (m - 18 * n / 1000) * 2 ^ k2b := rfl
      _ = 2 ^ (m - 18 * n / 1000 + k2b) := (pow_add 2 _ _).symm
      _ < 2 ^ n := Nat.pow_lt_pow_right (by norm_num) h1
  have h2k1_le : 2 ^ k1 ≤ 2 ^ k2b := Nat.pow_le_pow_right (by norm_num) hk1_le
  have h2k2_le : 2 ^ k2 ≤ 2 ^ k2b := Nat.pow_le_pow_right (by norm_num) hk2_le
  have hcap_pos : 1 ≤ capM := Nat.one_le_two_pow
  have hM_ge : 2 ^ k2b ≤ M := Nat.le_mul_of_pos_left _ hcap_pos
  have hA2k1 : E.A * (4 * 2 ^ k1 + 4) ≤ 2 ^ (E.w - 1) := le_trans (Nat.mul_le_mul_left _ (by omega)) hAM
  have hA2k2 : E.A * (4 * 2 ^ k2 + 4) ≤ 2 ^ (E.w - 1) := le_trans (Nat.mul_le_mul_left _ (by omega)) hAM
  have hdisj_sum : ∀ (A B : Finset (Fin n)), Disjoint A B → ∀ x y : ℕ,
      (x : ℤ) ∈ sumSet (fun i : Fin n => (a i.val : ℤ)) A →
      (y : ℤ) ∈ sumSet (fun i : Fin n => (a i.val : ℤ)) B →
      x + y < 2 ^ E.w := by
    intro A B hAB x y hx hy
    obtain ⟨SA, hSA, hSx⟩ := mem_sumSet.mp hx
    obtain ⟨SB, hSB, hSy⟩ := mem_sumSet.mp hy
    have hdisjS : Disjoint SA SB := Disjoint.mono hSA hSB hAB
    have hcast : ((x + y : ℕ) : ℤ) = ((∑ i ∈ SA ∪ SB, a i.val : ℕ) : ℤ) := by
      push_cast; rw [sum_union hdisjS, hSx, hSy]
    have heq : x + y = ∑ i ∈ SA ∪ SB, a i.val := Int.ofNat.inj hcast
    rw [heq]
    have hle : ∑ i ∈ SA ∪ SB, a i.val ≤ ∑ j ∈ range n, a j := by
      calc ∑ i ∈ SA ∪ SB, a i.val = ∑ j ∈ (SA ∪ SB).image Fin.val, a j :=
            (sum_image fun i _ j _ h => Fin.val_injective h).symm
        _ ≤ ∑ j ∈ range n, a j := sum_le_sum_of_subset (fun z hz => by
            obtain ⟨i, _, rfl⟩ := mem_image.mp hz; exact mem_range.mpr i.isLt)
    exact lt_of_le_of_lt hle hSumW
  set σ1 := σ.set l5T0 m1
  have s1 : den E (.asg l5T0 (.bin .div (.r 1904) (.k 2))) σ = (.ok σ1, 7) := by
    simpa [ecost, cc] using al_asg (E := E) (σ := σ) (x := l5T0) (e := .bin .div (.r 1904) (.k 2))
      (v := m1) rfl (by
        simp only [ev, rm, Nat.mod_eq_of_lt (by omega : m < 2 ^ E.w), Nat.mod_eq_of_lt h2w, opv_div]
        exact Nat.mod_eq_of_lt (by omega))
  set σ2 := σ1.set l5T1 f1
  have s2 : den E (.asg l5T1 (.bin .div (.r 1905) (.k 2))) σ1 = (.ok σ2, 7) := by
    simpa [ecost, cc] using al_asg (E := E) (σ := σ1) (x := l5T1) (e := .bin .div (.r 1905) (.k 2))
      (v := f1) rfl (by
        simp only [ev, σ1, St.set_reg, show (1905 : ℕ) ≠ l5T0 by decide, ↓reduceIte, rf,
          Nat.mod_eq_of_lt (by omega : f < 2 ^ E.w), Nat.mod_eq_of_lt h2w, opv_div]
        exact Nat.mod_eq_of_lt (by omega))
  set σ3 := σ2.set l5T2 (3 * m)
  have s3 : den E (.asg l5T2 (.bin .mul (.k 3) (.r 1904))) σ2 = (.ok σ3, 8) := by
    have hcc3 : cc 3 = 5 := by simp [cc]
    simpa [ecost, hcc3] using al_asg (E := E) (σ := σ2) (x := l5T2) (e := .bin .mul (.k 3) (.r 1904))
      (v := 3 * m) rfl (by
        simp only [ev, σ2, σ1, St.set_reg, show (1904 : ℕ) ≠ l5T1 by decide,
          show (1904 : ℕ) ≠ l5T0 by decide, ↓reduceIte, rm,
          Nat.mod_eq_of_lt h3w, Nat.mod_eq_of_lt (by omega : m < 2 ^ E.w)]
        rw [opv_mul (by omega), Nat.mod_eq_of_lt (by omega)])
  let L1set : Finset (Fin n) := univ.filter fun i : Fin n =>
    (m ≤ i.val ∧ i.val < m + m1) ∨ (3 * m ≤ i.val ∧ i.val < 3 * m + f1)
  obtain ⟨τ4, c4, d4, hc4, ⟨T1, hAT1, hN1_4, hT1_le, hMT1⟩, hfr4, har4, -⟩ :=
    l5MitmHalf_den (E := E) n m m1 (3 * m) f1 a σ3 hA hw hk1w (by omega) (by omega) (by omega)
      hSumW hAn hA2k1 1904 l5T0 l5T2 l5T1 (by decide) (by decide) (by decide) (by decide)
      (by simp [σ3, σ2, σ1, rm]) (by simp [σ3, σ2, σ1]) (by simp [σ3]) (by simp [σ3, σ2])
      (fun j hj => by simp only [σ3, σ2, σ1, St.set_arr]; exact ha j hj)
  have hDisjL : Disjoint (blockFin n m 0) L1set := by
    rw [Finset.disjoint_left]; intro i h0 h1
    simp only [blockFin, L1set, mem_filter, mem_univ, true_and] at h0 h1; omega
  have hAmaxA : E.A * (L0.length * T1.length + L0.length + T1.length + 2) ≤ 2 ^ (E.w - 1) := by
    have hprod : L0.length * T1.length ≤ M := Nat.mul_le_mul hL0_cap (hT1_le.trans h2k1_le)
    exact le_trans (Nat.mul_le_mul_left _ (by have := hT1_le.trans h2k1_le; omega)) hAM
  obtain ⟨τ5, c5, d5, hc5, ⟨LA, hALA, hNA_5, hLA_len, hMLA⟩, hfr5, har5, -⟩ :=
    l5PairSumC_den (E := E) aL5B0 aL5B1 aL5SumA l5N0 l5N1 l5NA L0 T1 τ4
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) hA hw
      (fun x hx y hy => hdisj_sum _ _ hDisjL x y ((hM0 x).mp hx) ((hMT1 y).mp hy)) hAmaxA
      (fun k hk => by rw [har4 aL5B0 (by decide) (by decide) (by decide)]; simp only [σ3, σ2, σ1, St.set_arr]; exact hA0 k hk)
      hAT1 (by rw [hfr4 l5N0 (by decide +kernel)]; simp [σ3, σ2, σ1, rN0]) hN1_4
  have r1904_5 : τ5.reg 1904 = m := by rw [hfr5 1904 (by decide +kernel), hfr4 1904 (by decide +kernel)]; simp [σ3, σ2, σ1, rm]
  have r1905_5 : τ5.reg 1905 = f := by rw [hfr5 1905 (by decide +kernel), hfr4 1905 (by decide +kernel)]; simp [σ3, σ2, σ1, rf]
  have rT0_5 : τ5.reg l5T0 = m1 := by rw [hfr5 l5T0 (by decide +kernel), hfr4 l5T0 (by decide +kernel)]; simp [σ3, σ2, σ1]
  have rT1_5 : τ5.reg l5T1 = f1 := by rw [hfr5 l5T1 (by decide +kernel), hfr4 l5T1 (by decide +kernel)]; simp [σ3, σ2]
  have rT2_5 : τ5.reg l5T2 = 3 * m := by rw [hfr5 l5T2 (by decide +kernel), hfr4 l5T2 (by decide +kernel)]; simp [σ3]
  set σ6 := τ5.set l5T3 m2
  have s6 : den E (.asg l5T3 (.bin .sub (.r 1904) (.r l5T0))) τ5 = (.ok σ6, 4) := by
    simpa [ecost, cc] using al_asg (E := E) (σ := τ5) (x := l5T3) (e := .bin .sub (.r 1904) (.r l5T0))
      (v := m2) rfl (by
        simp only [ev, r1904_5, rT0_5, Nat.mod_eq_of_lt (by omega : m < 2 ^ E.w), Nat.mod_eq_of_lt (by omega : m1 < 2 ^ E.w)]
        rw [opv_sub (by omega : m1 ≤ m) (by omega), Nat.mod_eq_of_lt (by omega)])
  set σ7 := σ6.set l5T4 f2
  have s7 : den E (.asg l5T4 (.bin .sub (.r 1905) (.r l5T1))) σ6 = (.ok σ7, 4) := by
    simpa [ecost, cc] using al_asg (E := E) (σ := σ6) (x := l5T4) (e := .bin .sub (.r 1905) (.r l5T1))
      (v := f2) rfl (by
        simp only [ev, σ6, St.set_reg, show (1905 : ℕ) ≠ l5T3 by decide, show l5T1 ≠ l5T3 by decide, ↓reduceIte,
          r1905_5, rT1_5, Nat.mod_eq_of_lt (by omega : f < 2 ^ E.w), Nat.mod_eq_of_lt (by omega : f1 < 2 ^ E.w)]
        rw [opv_sub (by omega : f1 ≤ f) (by omega), Nat.mod_eq_of_lt (by omega)])
  set σ8 := σ7.set l5G (m + m1)
  have s8 : den E (.asg l5G (.bin .add (.r 1904) (.r l5T0))) σ7 = (.ok σ8, 4) := by
    simpa [ecost, cc] using al_asg (E := E) (σ := σ7) (x := l5G) (e := .bin .add (.r 1904) (.r l5T0))
      (v := m + m1) rfl (by
        simp only [ev, σ7, σ6, St.set_reg, show (1904 : ℕ) ≠ l5T4 by decide, show (1904 : ℕ) ≠ l5T3 by decide,
          show l5T0 ≠ l5T4 by decide, show l5T0 ≠ l5T3 by decide, ↓reduceIte,
          r1904_5, rT0_5, Nat.mod_eq_of_lt (by omega : m < 2 ^ E.w), Nat.mod_eq_of_lt (by omega : m1 < 2 ^ E.w)]
        rw [opv_add (by omega), Nat.mod_eq_of_lt (by omega)])
  set σ9 := σ8.set l5H (3 * m + f1)
  have s9 : den E (.asg l5H (.bin .add (.r l5T2) (.r l5T1))) σ8 = (.ok σ9, 4) := by
    simpa [ecost, cc] using al_asg (E := E) (σ := σ8) (x := l5H) (e := .bin .add (.r l5T2) (.r l5T1))
      (v := 3 * m + f1) rfl (by
        simp only [ev, σ8, σ7, σ6, St.set_reg, show l5T2 ≠ l5G by decide, show l5T2 ≠ l5T4 by decide,
          show l5T2 ≠ l5T3 by decide, show l5T1 ≠ l5G by decide, show l5T1 ≠ l5T4 by decide,
          show l5T1 ≠ l5T3 by decide, ↓reduceIte, rT2_5, rT1_5,
          Nat.mod_eq_of_lt (by omega : 3 * m < 2 ^ E.w), Nat.mod_eq_of_lt (by omega : f1 < 2 ^ E.w)]
        rw [opv_add (by omega), Nat.mod_eq_of_lt (by omega)])
  let R1set : Finset (Fin n) := univ.filter fun i : Fin n =>
    (m + m1 ≤ i.val ∧ i.val < m + m1 + m2) ∨ (3 * m + f1 ≤ i.val ∧ i.val < 3 * m + f1 + f2)
  obtain ⟨τ10, c10, d10, hc10, ⟨T2, hAT2, hN1_10, hT2_le, hMT2⟩, hfr10, har10, -⟩ :=
    l5MitmHalf_den (E := E) n (m + m1) m2 (3 * m + f1) f2 a σ9 hA hw hk2w (by omega) (by omega) (by omega)
      hSumW hAn hA2k2 l5G l5T3 l5H l5T4 (by decide) (by decide) (by decide) (by decide)
      (by simp [σ9, σ8]) (by simp [σ9, σ8, σ7, σ6]) (by simp [σ9]) (by simp [σ9, σ8, σ7])
      (fun j hj => by
        simp only [σ9, σ8, σ7, σ6, St.set_arr]
        rw [har5 2200 (by decide), har4 2200 (by decide) (by decide) (by decide)]
        simp only [σ3, σ2, σ1, St.set_arr]; exact ha j hj)
  have hDisjR : Disjoint (blockFin n m 2) R1set := by
    rw [Finset.disjoint_left]; intro i h2' hr
    simp only [blockFin, R1set, mem_filter, mem_univ, true_and] at h2' hr; omega
  have hAmaxB : E.A * (L2.length * T2.length + L2.length + T2.length + 2) ≤ 2 ^ (E.w - 1) := by
    have hprod : L2.length * T2.length ≤ M := Nat.mul_le_mul hL2_cap (hT2_le.trans h2k2_le)
    exact le_trans (Nat.mul_le_mul_left _ (by have := hT2_le.trans h2k2_le; omega)) hAM
  obtain ⟨τ11, c11, d11, hc11, ⟨LB0, hALB0, hNB_11, hLB0_len, hMLB0⟩, hfr11, har11, -⟩ :=
    l5PairSumC_den (E := E) aL5B2 aL5B1 aL5SumB l5N2 l5N1 l5NB L2 T2 τ10
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) hA hw
      (fun x hx y hy => hdisj_sum _ _ hDisjR x y ((hM2 x).mp hx) ((hMT2 y).mp hy)) hAmaxB
      (fun k hk => by
        rw [har10 aL5B2 (by decide) (by decide) (by decide)]
        simp only [σ9, σ8, σ7, σ6, St.set_arr]
        rw [har5 aL5B2 (by decide), har4 aL5B2 (by decide) (by decide) (by decide)]
        simp only [σ3, σ2, σ1, St.set_arr]; exact hA2 k hk)
      hAT2
      (by
        rw [hfr10 l5N2 (by decide +kernel)]; simp only [σ9, σ8, σ7, σ6, St.set_reg,
          show l5N2 ≠ l5H by decide, show l5N2 ≠ l5G by decide, show l5N2 ≠ l5T4 by decide,
          show l5N2 ≠ l5T3 by decide, ↓reduceIte]
        rw [hfr5 l5N2 (by decide +kernel), hfr4 l5N2 (by decide +kernel)]; simp [σ3, σ2, σ1, rN2])
      hN1_10
  have hLB0_le_M : LB0.length ≤ M := by rw [hLB0_len]; exact Nat.mul_le_mul hL2_cap (hT2_le.trans h2k2_le)
  have hLA_le_M : LA.length ≤ M := by rw [hLA_len]; exact Nat.mul_le_mul hL0_cap (hT1_le.trans h2k1_le)
  have hM_lt_w : M < 2 ^ E.w := lt_trans hM_lt_2n (Nat.pow_lt_pow_right (by norm_num) hnmw)
  set σ12 := τ11.set oN LB0.length
  have s12 : den E (.asg oN (.r l5NB)) τ11 = (.ok σ12, 2) :=
    al_asg rfl (by simp [ev, hNB_11, Nat.mod_eq_of_lt (by omega : LB0.length < 2 ^ E.w)])
  obtain ⟨τ13, c13, d13, hc13, ⟨LB, hALB, hPermB, hSortB⟩, hfr13, har13, -⟩ :=
    sort_den (E := E) aL5SumB aL5Tmp LB0 σ12 (by decide) hA hw
      (le_trans (Nat.mul_le_mul_left _ (by omega)) hAM) (ArrL.set hALB0 _ _) (by simp [σ12])
  have hLB_len : LB.length = LB0.length := hPermB.length_eq
  have hLB_le_M : LB.length ≤ M := by omega
  have hlogB : Nat.log 2 LB0.length ≤ n := by
    by_cases h0 : LB0.length = 0
    · simp [h0]
    · exact (Nat.log_lt_of_lt_pow h0 (lt_of_le_of_lt hLB0_le_M hM_lt_2n)).le
  have hLA_w : ∀ x ∈ LA, x < 2 ^ E.w := fun x hx => by
    obtain ⟨x0, hx0, x1, hx1, rfl⟩ := (hMLA x).mp hx
    exact hdisj_sum _ _ hDisjL x0 x1 ((hM0 x0).mp hx0) ((hMT1 x1).mp hx1)
  have hLB_w : ∀ y ∈ LB, y < 2 ^ E.w := fun y hy => by
    obtain ⟨y0, hy0, y1, hy1, rfl⟩ := (hMLB0 y).mp (hPermB.subset hy)
    exact hdisj_sum _ _ hDisjR y0 y1 ((hM2 y0).mp hy0) ((hMT2 y1).mp hy1)
  have rNB_13 : τ13.reg l5NB = LB.length := by
    rw [hfr13 l5NB (by decide), show σ12.reg l5NB = LB0.length by simp [σ12, hNB_11], hLB_len]
  have rN_13 : τ13.reg 2000 = n := by
    rw [hfr13 2000 (by decide)]; simp only [σ12, St.set_reg, show (2000 : ℕ) ≠ oN by decide, ↓reduceIte]
    rw [hfr11 2000 (by decide +kernel), hfr10 2000 (by decide +kernel)]
    simp only [σ9, σ8, σ7, σ6, St.set_reg, show (2000 : ℕ) ≠ l5H by decide, show (2000 : ℕ) ≠ l5G by decide,
      show (2000 : ℕ) ≠ l5T4 by decide, show (2000 : ℕ) ≠ l5T3 by decide, ↓reduceIte]
    rw [hfr5 2000 (by decide +kernel), hfr4 2000 (by decide +kernel)]; simp [σ3, σ2, σ1, rN]
  have rt_13 : τ13.reg 2005 = t := by
    rw [hfr13 2005 (by decide)]; simp only [σ12, St.set_reg, show (2005 : ℕ) ≠ oN by decide, ↓reduceIte]
    rw [hfr11 2005 (by decide +kernel), hfr10 2005 (by decide +kernel)]
    simp only [σ9, σ8, σ7, σ6, St.set_reg, show (2005 : ℕ) ≠ l5H by decide, show (2005 : ℕ) ≠ l5G by decide,
      show (2005 : ℕ) ≠ l5T4 by decide, show (2005 : ℕ) ≠ l5T3 by decide, ↓reduceIte]
    rw [hfr5 2005 (by decide +kernel), hfr4 2005 (by decide +kernel)]; simp [σ3, σ2, σ1, rt]
  have rNA_13 : τ13.reg l5NA = LA.length := by
    rw [hfr13 l5NA (by decide)]; simp only [σ12, St.set_reg, show l5NA ≠ oN by decide, ↓reduceIte]
    rw [hfr11 l5NA (by decide +kernel), hfr10 l5NA (by decide +kernel)]
    simp only [σ9, σ8, σ7, σ6, St.set_reg, show l5NA ≠ l5H by decide, show l5NA ≠ l5G by decide,
      show l5NA ≠ l5T4 by decide, show l5NA ≠ l5T3 by decide, ↓reduceIte]
    exact hNA_5
  have hALA_13 : ArrL aL5SumA LA τ13 := fun k hk => by
    rw [har13 aL5SumA (by decide) (by decide)]; simp only [σ12, St.set_arr]
    rw [har11 aL5SumA (by decide), har10 aL5SumA (by decide) (by decide) (by decide)]
    simp only [σ9, σ8, σ7, σ6, St.set_arr]; exact hALA k hk
  obtain ⟨c14, d14, hc14⟩ := l5MitmScanC_den (E := E) n t LA LB τ13 hA hw (by omega) htw hLA_w hLB_w
    (lt_of_le_of_lt hLB_le_M hM_lt_2n) (le_trans (Nat.mul_le_mul_left _ (by omega)) hAM)
    hSortB rNB_13 rN_13 rt_13 rNA_13 hALA_13 hALB
  have hDLR : Disjoint (blockFin n m 0 ∪ L1set) (blockFin n m 2 ∪ R1set) := by
    rw [Finset.disjoint_left]; intro i hL hR
    simp only [mem_union, L1set, R1set, blockFin, mem_filter, mem_univ, true_and] at hL hR; omega
  have hCov : (blockFin n m 0 ∪ L1set) ∪ (blockFin n m 2 ∪ R1set) = univ := by
    ext i; simp only [mem_union, L1set, R1set, blockFin, mem_filter, mem_univ, true_and, iff_true]
    have := i.isLt; omega
  have hpart := l5Mitm_partition_iff (t := t) a (blockFin n m 0) L1set (blockFin n m 2) R1set
    hDisjL hDisjR hDLR hCov L0 T1 L2 T2 LA LB hM0 hMT1 hM2 hMT2 hMLA
    (fun z => (hPermB.mem_iff).trans (hMLB0 z))
  have hdec_eq : decide (∃ x ∈ LA, ∃ y ∈ LB, x + y = t) = decide (∃ S : Finset (Fin n), ∑ i ∈ S, a i.val = t) :=
    decide_eq_decide.mpr hpart
  rw [hdec_eq] at d14
  refine ⟨7 + (7 + (8 + (c4 + (c5 + (4 + (4 + (4 + (4 + (c10 + (c11 + (2 + (c13 + c14)))))))))))), ?_, ?_⟩
  · unfold l5MitmSolveC
    rw [den_seq_ok s1, den_seq_ok s2, den_seq_ok s3, den_seq_ok d4, den_seq_ok d5,
      den_seq_ok s6, den_seq_ok s7, den_seq_ok s8, den_seq_ok s9, den_seq_ok d10,
      den_seq_ok d11, den_seq_ok s12, den_seq_ok d13, d14]
  · have h4b : c4 ≤ 20 * k1 + (2 ^ k2b * (26 * k2b + 25) + 350 * (2 ^ k2b * (k2b + 1) + 1) + 15) + 25 := by
      have ha' : 2 ^ k1 * (26 * k1 + 25) ≤ 2 ^ k2b * (26 * k2b + 25) := Nat.mul_le_mul h2k1_le (by omega)
      have hb' : 2 ^ k1 * (k1 + 1) ≤ 2 ^ k2b * (k2b + 1) := Nat.mul_le_mul h2k1_le (by omega)
      change c4 ≤ 20 * k1 + (2 ^ k1 * (26 * k1 + 25) + 350 * (2 ^ k1 * (k1 + 1) + 1) + 15) + 25 at hc4
      linarith
    have h10b : c10 ≤ 20 * k2 + (2 ^ k2b * (26 * k2b + 25) + 350 * (2 ^ k2b * (k2b + 1) + 1) + 15) + 25 := by
      have ha' : 2 ^ k2 * (26 * k2 + 25) ≤ 2 ^ k2b * (26 * k2b + 25) := Nat.mul_le_mul h2k2_le (by omega)
      have hb' : 2 ^ k2 * (k2 + 1) ≤ 2 ^ k2b * (k2b + 1) := Nat.mul_le_mul h2k2_le (by omega)
      change c10 ≤ 20 * k2 + (2 ^ k2 * (26 * k2 + 25) + 350 * (2 ^ k2 * (k2 + 1) + 1) + 15) + 25 at hc10
      linarith
    have h5b : c5 ≤ 20 * M + 15 * capM + 20 := by
      have : L0.length * T1.length ≤ M := Nat.mul_le_mul hL0_cap (hT1_le.trans h2k1_le); linarith
    have h11b : c11 ≤ 20 * M + 15 * capM + 20 := by
      have : L2.length * T2.length ≤ M := Nat.mul_le_mul hL2_cap (hT2_le.trans h2k2_le); linarith
    have h13b : c13 ≤ 350 * (M * (n + 1) + 1) := by
      have : LB0.length * (Nat.log 2 LB0.length + 1) ≤ M * (n + 1) := Nat.mul_le_mul hLB0_le_M (by omega); linarith
    have h14b : c14 ≤ M * (43 * n + 60) + 30 := by
      have h1 : LA.length * (43 * n + 55) ≤ M * (43 * n + 60) := Nat.mul_le_mul hLA_le_M (by omega); linarith
    have hk12 : 20 * k1 + 20 * k2 ≤ 50 * n := by omega
    have hsub : l5MitmCost n = l5MitmChkCost n +
        (50 * n + 2 * (2 ^ k2b * (26 * k2b + 25) + 350 * (2 ^ k2b * (k2b + 1) + 1) + 15) +
          2 * (20 * M + 15 * capM + 20) + 350 * (M * (n + 1) + 1) + M * (43 * n + 60) + 200) := by
      unfold l5MitmCost; dsimp only; change _ = l5MitmChkCost n + _; ring
    rw [hsub, Nat.add_sub_cancel_left]
    clear * - h4b h10b h5b h11b h13b h14b hk12
    linarith

/-- **Main theorem for `l5MitmC`**:
- If `l5HighDef a`: halts deterministically with `decide (∃ S, ∑ i ∈ S, a i = t)` in `≤ l5MitmCost n`.
- If `¬ l5HighDef a`: returns `.ok τ` in `≤ l5MitmChkCost n`, preserving all regs outside `wr l5MitmC`,
  all arrays outside `100..105, 107`, and `τ.pos = σ.pos`, AND every tie-broken instance satisfies
  `l5CapMitm n < |sumSet (cOf Nv a u) bp.M|`. -/
theorem l5MitmC_den (n t : ℕ) (a : ℕ → ℕ) (σ : St)
    (hA : 1 ≤ E.A) (hw : 1 ≤ E.w) (hn : 2 ^ 10 ≤ n) (hnw : 2 * n + 2 < 2 ^ E.w) (hnmw : n < E.w)
    (hSumW : (∑ j ∈ range n, a j) < 2 ^ E.w) (htw : t + 1 < 2 ^ E.w)
    (hAn : E.A * (n + 1) ≤ 2 ^ (E.w - 1))
    (hA2m : E.A * (4 * 2 ^ mBlock cfgR3 n + 4) ≤ 2 ^ (E.w - 1))
    (hAM : E.A * (4 * (l5CapMitm n * 2 ^ ((n - 2 * mBlock cfgR3 n) / 2 + 2)) + 2 * l5CapMitm n + 2 * 2 ^ ((n - 2 * mBlock cfgR3 n) / 2 + 2) + 8) ≤ 2 ^ (E.w - 1))
    (rN : σ.reg 2000 = n) (rt : σ.reg 2005 = t)
    (rm : σ.reg 1904 = mBlock cfgR3 n) (rf : σ.reg 1905 = n - 3 * mBlock cfgR3 n)
    (rcap : σ.reg 1907 = l5CapMitm n)
    (ha : ∀ j < n, σ.arr 2200 j = a j) :
    let aZ : Fin n → ℤ := fun i => (a i.val : ℤ)
    (l5HighDef aZ →
      ∃ c, den E l5MitmC σ = (.halt (decide (∃ S : Finset (Fin n), ∑ i ∈ S, a i.val = t)), c) ∧
        c ≤ l5MitmCost n + 20) ∧
    (¬ l5HighDef aZ →
      ∃ τ c, den E l5MitmC σ = (.ok τ, c) ∧ c ≤ l5MitmChkCost n + 20 ∧
        (∀ y, y ∉ wr l5MitmC → τ.reg y = σ.reg y) ∧
        (∀ ar, ar ≠ aL5W → ar ≠ aL5Tmp → ar ≠ aL5B0 → ar ≠ aL5B2 → τ.arr ar = σ.arr ar) ∧
        τ.pos = σ.pos ∧
        (∀ (Nv : ℕ) (u : Fin n → Fin (Nv + 1)),
          l5CapMitm n < (sumSet (cOf Nv aZ u) (bpOf n (mBlock cfgR3 n) (cOf Nv aZ u)).M).card)) := by
  set aZ : Fin n → ℤ := fun i => (a i.val : ℤ)
  set m := mBlock cfgR3 n
  have hmw : m < E.w := by unfold m mBlock cfgR3; dsimp only; omega
  obtain ⟨τ1, c1, d1, hc1, ⟨L0, L2, hA0, rN0, hP0, hM0, hA2, rN2, hP2, hM2⟩, hfr1, har1, hp1⟩ :=
    l5MitmCheckC_den (E := E) n a σ hA hw (by omega) hnw hmw hSumW hAn hA2m rN rm ha
  have hL0_eq : L0.length = (sumSet aZ (blockFin n m 0)).card :=
    list_len_eq_sumSet_card a (blockFin n m 0) L0 hP0 hM0
  have hL2_eq : L2.length = (sumSet aZ (blockFin n m 2)).card :=
    list_len_eq_sumSet_card a (blockFin n m 2) L2 hP2 hM2
  have hcap_lt : l5CapMitm n < 2 ^ E.w :=
    Nat.pow_lt_pow_right (by norm_num) (by unfold mBlock cfgR3; dsimp only; omega)
  have hL0_lt : L0.length < 2 ^ E.w := by
    rw [hL0_eq]
    have hle : (sumSet aZ (blockFin n m 0)).card ≤ 2 ^ (blockFin n m 0).card := by
      unfold sumSet; exact card_image_le.trans (by rw [card_powerset])
    have hbc : (blockFin n m 0).card ≤ n := by have := card_le_univ (blockFin n m 0); simpa [Fintype.card_fin] using this
    exact lt_of_le_of_lt (hle.trans (Nat.pow_le_pow_right (by norm_num) hbc)) (Nat.pow_lt_pow_right (by norm_num) hnmw)
  have hL2_lt : L2.length < 2 ^ E.w := by
    rw [hL2_eq]
    have hle : (sumSet aZ (blockFin n m 2)).card ≤ 2 ^ (blockFin n m 2).card := by
      unfold sumSet; exact card_image_le.trans (by rw [card_powerset])
    have hbc : (blockFin n m 2).card ≤ n := by have := card_le_univ (blockFin n m 2); simpa [Fintype.card_fin] using this
    exact lt_of_le_of_lt (hle.trans (Nat.pow_le_pow_right (by norm_num) hbc)) (Nat.pow_lt_pow_right (by norm_num) hnmw)
  have r1907 : τ1.reg 1907 = l5CapMitm n := by rw [hfr1 1907 (by decide +kernel), rcap]
  have evCap : ev E τ1 (.r 1907) = l5CapMitm n := by simp [ev, r1907, Nat.mod_eq_of_lt hcap_lt]
  have eN0 : ev E τ1 (.r l5N0) = L0.length := by simp [ev, rN0, Nat.mod_eq_of_lt hL0_lt]
  have eN2 : ev E τ1 (.r l5N2) = L2.length := by simp [ev, rN2, Nat.mod_eq_of_lt hL2_lt]
  constructor
  · intro hHi
    have hle0 : L0.length ≤ l5CapMitm n := by rw [hL0_eq]; exact hHi.1
    have hle2 : L2.length ≤ l5CapMitm n := by rw [hL2_eq]; exact hHi.2
    obtain ⟨c2, d2, hc2⟩ := l5MitmSolveC_den (E := E) n t a L0 L2 τ1 hA hw hn hnw hnmw hSumW htw hAn hAM
      (by rw [hfr1 2000 (by decide +kernel), rN]) (by rw [hfr1 2005 (by decide +kernel), rt])
      (by rw [hfr1 1904 (by decide +kernel), rm]) (by rw [hfr1 1905 (by decide +kernel), rf])
      rN0 rN2 hle0 hle2 hA0 hA2 hM0 hM2
      (fun j hj => by rw [har1 2200 (by decide) (by decide) (by decide) (by decide)]; exact ha j hj)
    have hite2 := l5_den_ite_f (e1 := .r 1907) (e2 := .r l5N2) (s1 := .skip) rfl rfl (by rw [evCap, eN2]; omega) d2
    have hite1 := l5_den_ite_f (e1 := .r 1907) (e2 := .r l5N0) (s1 := .skip) rfl rfl (by rw [evCap, eN0]; omega) hite2
    refine ⟨c1 + (ecost (.r 1907) + ecost (.r l5N0) + 2 + (ecost (.r 1907) + ecost (.r l5N2) + 2 + c2)), ?_, ?_⟩
    · unfold l5MitmC; rw [den_seq_ok d1, hite1]
    · have := l5MitmChkCost_le n; simp only [ecost]; omega
  · intro hLo
    have hNM : ∀ (Nv : ℕ) (u : Fin n → Fin (Nv + 1)),
        l5CapMitm n < (sumSet (cOf Nv aZ u) (bpOf n (mBlock cfgR3 n) (cOf Nv aZ u)).M).card :=
      fun Nv u => not_l5HighDef_imp_hNM aZ u hLo
    by_cases hc0 : l5CapMitm n < L0.length
    · have hite := l5_den_ite_t (e1 := .r 1907) (e2 := .r l5N0)
        (s2 := .ite (.r 1907) (.r l5N2) .skip l5MitmSolveC)
        rfl rfl (by rw [evCap, eN0]; exact hc0) (rfl : den E .skip τ1 = (.ok τ1, 0))
      have hall : den E l5MitmC σ = (.ok τ1, _) := den_seq d1 hite
      refine ⟨τ1, _, hall, by simp only [ecost]; omega,
        fun y hy => den_frame (E := E) l5MitmC σ τ1 (by rw [hall]) y hy, har1, hp1, hNM⟩
    · have hc2 : l5CapMitm n < L2.length := by
        unfold l5HighDef at hLo; rw [← hL0_eq, ← hL2_eq] at hLo; omega
      have hite2 := l5_den_ite_t (e1 := .r 1907) (e2 := .r l5N2) (s2 := l5MitmSolveC) rfl rfl
        (by rw [evCap, eN2]; exact hc2) (rfl : den E .skip τ1 = (.ok τ1, 0))
      have hite1 := l5_den_ite_f (e1 := .r 1907) (e2 := .r l5N0) (s1 := .skip) rfl rfl
        (by rw [evCap, eN0]; exact hc0) hite2
      have hall : den E l5MitmC σ = (.ok τ1, _) := den_seq d1 hite1
      refine ⟨τ1, _, hall, by simp only [ecost]; omega,
        fun y hy => den_frame (E := E) l5MitmC σ τ1 (by rw [hall]) y hy, har1, hp1, hNM⟩

end MitmProofs

end SS.Fast.Impl.HL

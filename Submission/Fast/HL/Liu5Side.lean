import Submission.Fast.HL.Liu5Signed
import Submission.Fast.HL.Liu5Dict
import Submission.Fast.HL.Sort
import Submission.Fast.HL.Search

/-!
# Liu §5 Word-RAM Exterior Table & Disjoint-Range Side Builder (`HL/Liu5Side.lean`)

1. Pure-`ℕ` shifted arithmetic (`+ 2 * W` shift) making both Left (`isRight = false`) and Right
   (`isRight = true`) 100% symmetric, nonnegative, and branchless.
2. `l5ExtC isRight aSum`: builds `aL5ExtVal[extIdx]` and sorted `aL5ExtKey[0..extN)` where
   `key = ((a * (val % P)) % P) * extCap + extIdx`, in `O(extN * (eLen + log extN))`.
3. `l5EmitRangeC`: appends a contiguous slice `[rLo, rHi)` of `aL5ExtKey` into `(aOutKey, aOutDat)`
   incrementing `rLen` and `l5Tot`.
4. `l5SideC isRight aSum aCoordsX aCoordsSig aOutKey aOutDat rLenOut`: runs `l5ExtC`, `l5SignedC`,
   and the online-budgeted interior probe loop (3 `bsC` queries per interior item, zero `if/else`
   on wrap-around), proving:
   - Unconditional worst-case cost bound + soundness (`lenOut ≤ cap`, every emitted record ∈ `allRecs`),
   - Exact completeness (`ArrL aOutKey/Dat allRecs`, `l5Tot = tot0 + allRecs.length`) whenever
     `tot0 + allRecs.length ≤ cap`,
   - Exact duplicate-free bijection `allRecs ↔ l5RetLeft` (resp. `l5RetRight`)!
-/

open Finset SS.Fast SS.Fast.Liu5

namespace SS.Fast.Impl.HL

/-! ## 1. Pure Disjoint-Range Affine Filter & Sorted-Slice Theorems -/

/-- Branchless disjoint-interval characterization of `(hExt + base) % P < L` on `ℕ`. -/
theorem l5AffineRange_iff {P L base hExt : ℕ} (hP : 0 < P) (hLP : L ≤ P)
    (hb : base < P) (hh : hExt < P) :
    (hExt + base) % P < L ↔ hExt < L - base ∨ (P - base ≤ hExt ∧ hExt < P + L - base) := by
  by_cases hsum : hExt + base < P
  · rw [Nat.mod_eq_of_lt hsum]
    constructor
    · intro h; left; omega
    · rintro (h | ⟨h1, _⟩) <;> omega
  · have hmod : (hExt + base) % P = hExt + base - P := by
      have h1 : hExt + base - P < P := by omega
      have h2 : hExt + base = (hExt + base - P) + P := by omega
      conv_lhs => rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt h1]
    rw [hmod]
    constructor
    · intro h; right; omega
    · rintro (h | ⟨_, h2⟩) <;> omega

theorem l5AffineRange_disj {P L base hExt : ℕ} (hLP : L ≤ P) :
    ¬ (hExt < L - base ∧ P - base ≤ hExt) := by omega

/-- In a nondecreasing list `K`, `k = K[p]` satisfies `k < v` iff `p < (K.filter (· < v)).length`. -/
theorem l5_sorted_lt_iff {K : List ℕ} (hs : K.Pairwise (· ≤ ·)) (v : ℕ) {p : ℕ} (hp : p < K.length) :
    K[p] < v ↔ p < (K.filter (· < v)).length := by
  set lo := (K.filter (· < v)).length
  have hlo_le : lo ≤ K.length := List.length_filter_le _ _
  have hlt_lo : ∀ i (hi : i < K.length), i < lo → K[i] < v := by
    intro i hi hlt
    by_contra hge; push Not at hge
    have hsub : (K.filter (· < v)).length ≤ i := by
      have htake : K = K.take i ++ K.drop i := (List.take_append_drop i K).symm
      have hdrop_nil : (K.drop i).filter (· < v) = [] := by
        rw [List.filter_eq_nil_iff]
        intro x hx
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
        rw [List.getElem_drop]
        have hij : i + j < K.length := by rw [List.length_drop] at hj; omega
        have hle : K[i] ≤ K[i + j] := by
          rcases Nat.eq_zero_or_pos j with rfl | hjpos
          · simp
          · exact List.pairwise_iff_getElem.mp hs i (i + j) hi hij (by omega)
        simp; omega
      have hlen : (K.filter (· < v)).length = ((K.take i).filter (· < v)).length := by
        conv_lhs => rw [htake, List.filter_append, hdrop_nil, List.append_nil]
      rw [hlen]
      exact (List.length_filter_le _ _).trans (List.length_take_le i K)
    omega
  have hge_lo : ∀ i (hi : i < K.length), lo ≤ i → v ≤ K[i] := by
    intro i hi hge
    by_contra hlt; push Not at hlt
    have hgt : i + 1 ≤ (K.filter (· < v)).length := by
      have htake : K = K.take (i + 1) ++ K.drop (i + 1) := (List.take_append_drop (i + 1) K).symm
      have hall : (K.take (i + 1)).filter (· < v) = K.take (i + 1) := by
        rw [List.filter_eq_self]
        intro x hx
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
        rw [List.getElem_take]
        have hjlt : j ≤ i := by rw [List.length_take] at hj; omega
        have hle : K[j] ≤ K[i] := by
          rcases Nat.eq_or_lt_of_le hjlt with rfl | hlt'
          · exact le_rfl
          · exact List.pairwise_iff_getElem.mp hs j i (by omega) hi hlt'
        simp; omega
      have hlen : (K.take (i + 1)).length ≤ (K.filter (· < v)).length := by
        conv_rhs => rw [htake, List.filter_append, hall, List.length_append]
        omega
      rw [List.length_take] at hlen; omega
    omega
  constructor
  · intro h; by_contra hge; exact absurd h (not_lt.mpr (hge_lo p hp (not_lt.mp hge)))
  · intro h; exact hlt_lo p hp h

/-- Exact slice characterization for the 3-query `bsC` affine filter on sorted `K`. -/
theorem l5SortedSlice_spec {K : List ℕ} {P L base extCap : ℕ}
    (hs : K.Pairwise (· ≤ ·)) (hnd : K.Nodup) (hP : 0 < P) (hLP : L ≤ P) (hb : base < P)
    (heC : 0 < extCap) (hK : ∀ k ∈ K, k / extCap < P) :
    let hi1 := (K.filter (· < (L - base) * extCap)).length
    let lo2 := (K.filter (· < (P - base) * extCap)).length
    let hi2 := (K.filter (· < (P + L - base) * extCap)).length
    let slice := K.take hi1 ++ (K.drop lo2).take (hi2 - lo2)
    hi1 ≤ lo2 ∧ lo2 ≤ hi2 ∧ hi2 ≤ K.length ∧
    slice.Nodup ∧
    (∀ k, k ∈ slice ↔ k ∈ K ∧ (k / extCap + base) % P < L) := by
  intro hi1 lo2 hi2 slice
  have hdiv_lt : ∀ k X : ℕ, k < X * extCap ↔ k / extCap < X := fun k X =>
    ⟨fun h => Nat.div_lt_of_lt_mul (by rwa [mul_comm]),
     fun h => by
      have h1 := Nat.div_add_mod k extCap
      have h2 := Nat.mod_lt k heC
      have h3 : (k / extCap + 1) * extCap ≤ X * extCap := Nat.mul_le_mul_right extCap h
      nlinarith⟩
  have hmono_flt : ∀ a b : ℕ, a ≤ b → (K.filter (· < a)).length ≤ (K.filter (· < b)).length := by
    intro a b hab
    clear hi1 lo2 hi2 slice
    induction K with
    | nil => simp
    | cons x xs ih =>
      simp only [List.filter_cons]
      have ih' := ih (List.pairwise_cons.mp hs).2 (List.nodup_cons.mp hnd).2 (fun k hk => hK k (List.mem_cons_of_mem _ hk))
      by_cases ha : x < a
      · have hb' : x < b := lt_of_lt_of_le ha hab
        simp [ha, hb', ih']
      · by_cases hb' : x < b <;> simp [ha, hb'] <;> omega
  have h12 : hi1 ≤ lo2 := hmono_flt _ _ (Nat.mul_le_mul_right extCap (by omega))
  have h23 : lo2 ≤ hi2 := hmono_flt _ _ (Nat.mul_le_mul_right extCap (by omega))
  have h3len : hi2 ≤ K.length := List.length_filter_le _ _
  have hnd_sub : slice.Nodup := by
    have htake_nd : (K.take hi1).Nodup := hnd.sublist (List.take_sublist _ _)
    have hdrop_nd : ((K.drop lo2).take (hi2 - lo2)).Nodup :=
      (hnd.sublist (List.drop_sublist _ _)).sublist (List.take_sublist _ _)
    rw [List.nodup_append]
    refine ⟨htake_nd, hdrop_nd, fun x hx y hy hxy => ?_⟩
    subst hxy
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
    obtain ⟨j, hj, heq⟩ := List.getElem_of_mem hy
    rw [List.getElem_take] at heq
    rw [List.getElem_drop] at heq
    have hi' : i < hi1 := by rw [List.length_take] at hi; omega
    have hj' : lo2 + j < K.length := by rw [List.length_take, List.length_drop] at hj; omega
    have hne : i ≠ lo2 + j := by omega
    have heq' : K[i] = K[lo2 + j] := by simpa [List.getElem_take] using heq.symm
    exact hne ((List.Nodup.getElem_inj_iff hnd).mp heq')
  refine ⟨h12, h23, h3len, hnd_sub, fun k => ?_⟩
  constructor
  · intro hk
    rw [List.mem_append] at hk
    rcases hk with hk1 | hk2
    · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hk1
      rw [List.length_take] at hi; rw [List.getElem_take]
      have hiK : i < K.length := by omega
      have hmem : K[i] ∈ K := List.getElem_mem hiK
      have hlt : K[i] < (L - base) * extCap := (l5_sorted_lt_iff hs _ hiK).mpr (by omega)
      exact ⟨hmem, (l5AffineRange_iff hP hLP hb (hK _ hmem)).mpr (Or.inl ((hdiv_lt _ _).mp hlt))⟩
    · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hk2
      rw [List.length_take, List.length_drop] at hj; rw [List.getElem_take, List.getElem_drop]
      have hjK : lo2 + j < K.length := by omega
      have hmem : K[lo2 + j] ∈ K := List.getElem_mem hjK
      have hge : (P - base) * extCap ≤ K[lo2 + j] := by
        by_contra hlt; have := (l5_sorted_lt_iff hs _ hjK).mp (not_le.mp hlt); omega
      have hlt : K[lo2 + j] < (P + L - base) * extCap := (l5_sorted_lt_iff hs _ hjK).mpr (by omega)
      have hge_d : P - base ≤ K[lo2 + j] / extCap := by
        by_contra h; exact absurd ((hdiv_lt _ _).mpr (not_le.mp h)) (not_lt.mpr hge)
      exact ⟨hmem, (l5AffineRange_iff hP hLP hb (hK _ hmem)).mpr (Or.inr ⟨hge_d, (hdiv_lt _ _).mp hlt⟩)⟩
  · rintro ⟨hk, haff⟩
    obtain ⟨p, hp, rfl⟩ := List.getElem_of_mem hk
    rcases (l5AffineRange_iff hP hLP hb (hK _ hk)).mp haff with h1 | ⟨h2, h3⟩
    · have hp1 : p < hi1 := (l5_sorted_lt_iff hs _ hp).mp ((hdiv_lt _ _).mpr h1)
      rw [List.mem_append]; left
      exact List.mem_of_getElem (i := p) (h := by rw [List.length_take]; omega) (by rw [List.getElem_take])
    · have hp2 : lo2 ≤ p := by
        by_contra hlt; have := (hdiv_lt K[p] (P - base)).mp ((l5_sorted_lt_iff hs _ hp).mpr (not_le.mp hlt)); omega
      have hp3 : p < hi2 := (l5_sorted_lt_iff hs _ hp).mp ((hdiv_lt _ _).mpr h3)
      rw [List.mem_append]; right
      refine List.mem_of_getElem (i := p - lo2) (h := by rw [List.length_take, List.length_drop]; omega) ?_
      rw [List.getElem_take, List.getElem_drop]; congr 1; omega

/-! ## 2. Word-RAM Exterior Table Builder `l5ExtC` -/

/-- Compute `bSum` of `bMask` (`l5V`) on `aL5W[l5T1 .. l5T1 + l5T2)`, store `aL5ExtVal[extIdx]` and
`aL5ExtKey[extIdx]`. Reads `l5U = uIdx`, `l5V = bMask`, `l5PowE = 2^eLen`, `l5ExtCap`, `l5Wtot`, `l5P`, `l5A`. -/
def l5ExtOne (isRight : Bool) (aSum : ℕ) : Cm :=
  .seq (.asg l5X (.k 0))
  (.seq (.asg l5Y (.r l5V))
  (.seq (.rep l5J l5T2
    (.seq (.ite (.k 0) (.bin .and (.r l5Y) (.k 1))
            (.asg l5X (.bin .add (.r l5X) (.ld aL5W (.bin .add (.r l5T1) (.r l5J)))))
            .skip)
          (.asg l5Y (.bin .shr (.r l5Y) (.k 1)))))
  (.seq (.asg l5Z (.bin .add (.ld aSum (.r l5U)) (.r l5X)))
  (.seq (if isRight then .asg l5Z (.bin .sub (.r l5Wtot) (.r l5Z)) else .skip)
  (.seq (.asg l5C (.bin .add (.bin .mul (.r l5U) (.r l5PowE)) (.r l5V)))
  (.seq (.sto aL5ExtVal (.r l5C) (.r l5Z))
        (.sto aL5ExtKey (.r l5C)
          (.bin .add
            (.bin .mul (.bin .rem (.bin .mul (.r l5A) (.bin .rem (.r l5Z) (.r l5P))) (.r l5P)) (.r l5ExtCap))
            (.r l5C)))))))))

/-- Build exterior value table `aL5ExtVal` and sorted key table `aL5ExtKey[0..l5ExtN)`. -/
def l5ExtC (isRight : Bool) (aSum : ℕ) : Cm :=
  .seq (.asg l5PowE (.bin .shl (.k 1) (.r l5T2)))
  (.seq (.asg l5ExtN (.bin .mul (.r l5T0) (.r l5PowE)))
  (.seq (.asg l5ExtCap (.bin .add (.r l5ExtN) (.k 1)))
  (.seq (.rep l5U l5T0 (.rep l5V l5PowE (l5ExtOne isRight aSum)))
  (.seq (.asg oN (.r l5ExtN))
        (sortC aL5ExtKey aL5Tmp)))))

theorem l5ExtC_wfB_L : wfcB 2300 (l5ExtC false aL5SumA) = true := by decide +kernel
theorem l5ExtC_wfB_R : wfcB 2300 (l5ExtC true aL5SumB) = true := by decide +kernel

/-- Pure exterior value function matching `aL5ExtVal[uIdx * 2^eLen + bMask]`. -/
def l5ExtValFn (isRight : Bool) (W eStart eLen : ℕ) (c : ℕ → ℕ) (LSum : List ℕ) (extIdx : ℕ) : ℕ :=
  let uIdx := extIdx / 2 ^ eLen
  let bMask := extIdx % 2 ^ eLen
  let raw := LSum.getD uIdx 0 + blkMaskSum c eStart eLen bMask
  if isRight then W - raw else raw

/-- Pure unsorted exterior key list matching `aL5ExtKey` before `sortC`. -/
def l5ExtKeysRaw (isRight : Bool) (W P a eStart eLen : ℕ) (c : ℕ → ℕ) (LSum : List ℕ) : List ℕ :=
  let extN := LSum.length * 2 ^ eLen
  let extCap := extN + 1
  (List.range extN).map fun idx =>
    let v := l5ExtValFn isRight W eStart eLen c LSum idx
    ((a * (v % P)) % P) * extCap + idx

/-! ## 3. Word-RAM Emitted-Range Loop `l5EmitRangeC` & Full Side Builder `l5SideC` -/

/-- Append records for `p ∈ [rLo, rHi)` from `aL5ExtKey`/`aL5ExtVal` into `(aOutKey, aOutDat)` at `rLen`,
incrementing `rLen` and `l5Tot`. Uses `l5I, l5D, l5E, l5G, l5H, l5Q`. -/
def l5EmitRangeC (aOutKey aOutDat rLen rLo rHi : ℕ) : Cm :=
  .seq (.asg l5D (.bin .sub (.r rHi) (.r rLo)))
  (.rep l5I l5D
    (.seq (.asg l5E (.bin .add (.r rLo) (.r l5I)))
    (.seq (.asg l5G (.bin .rem (.ld aL5ExtKey (.r l5E)) (.r l5ExtCap)))
    (.seq (.asg l5H (.bin .add (.ld aL5ExtVal (.r l5G)) (.r l5J3)))
    (.seq (.asg l5Q (.bin .add
            (.bin .mul (.bin .add (.bin .mul (.bin .add (.bin .mul (.r l5G) (.r l5PowM)) (.r l5J4))
              (.r l5PowM)) (.r l5J5)) (.r l5PowM)) (.r l5J6)))
    (.seq (.sto aOutKey (.r rLen) (.r l5H))
    (.seq (.sto aOutDat (.r rLen) (.r l5Q))
    (.seq (.asg rLen (.bin .add (.r rLen) (.k 1)))
          (.asg l5Tot (.bin .add (.r l5Tot) (.k 1)))))))))))

/-- Compute `xMask` (`l5J4`) and `xSum` (`l5J8`) for `xPos = l5J0` over `aCoordsX[0..l5T3)`. -/
def l5SideXSumC (aCoordsX : ℕ) : Cm :=
  .seq (.asg l5J4 (.k 0))
  (.seq (.asg l5J8 (.k 0))
  (.seq (.asg l5Y (.r l5J0))
  (.rep l5I l5T3
    (.seq (.ite (.k 0) (.bin .and (.r l5Y) (.k 1))
            (.seq (.asg l5C (.ld aCoordsX (.r l5I)))
            (.seq (.asg l5J4 (.bin .add (.r l5J4) (.bin .shl (.k 1) (.r l5C))))
                  (.asg l5J8 (.bin .add (.r l5J8) (.ld aL5W (.bin .add (.r l5Base) (.r l5C)))))))
            .skip)
          (.asg l5Y (.bin .shr (.r l5Y) (.k 1)))))))

/-- First half of `l5SideProbePreC`: unpacks `sigW`, runs `l5m` Pos/Neg loop, computes `l5J3 = intVal`
and `l5J11 = base`. -/
def l5SideProbeIntC (isRight : Bool) : Cm :=
  .seq (.asg l5C (.ld aL5Sig0 (.r l5J1)))
  (.seq (.asg l5J5 (.bin .div (.r l5C) (.r l5PowM)))
  (.seq (.asg l5J6 (.bin .rem (.r l5C) (.r l5PowM)))
  (.seq (.asg l5J9 (.k 0))
  (.seq (.asg l5J10 (.k 0))
  (.seq (.asg l5X (.r l5J5))
  (.seq (.asg l5Y (.r l5J6))
  (.seq (.rep l5I l5m
    (.seq (.ite (.k 0) (.bin .and (.r l5Y) (.k 1))
            (.asg l5J9 (.bin .add (.r l5J9) (.ld aL5W (.bin .add (.r l5Base) (.r l5I)))))
            (.ite (.k 0) (.bin .and (.r l5X) (.k 1))
              (.asg l5J10 (.bin .add (.r l5J10) (.ld aL5W (.bin .add (.r l5Base) (.r l5I)))))
              .skip))
    (.seq (.asg l5X (.bin .shr (.r l5X) (.k 1)))
          (.asg l5Y (.bin .shr (.r l5Y) (.k 1))))))
  (.seq (if isRight
          then .asg l5J3 (.bin .sub (.bin .add (.bin .add (.r l5Tgt) (.r l5Wtot)) (.r l5J10))
                                    (.bin .add (.r l5J8) (.r l5J9)))
          else .asg l5J3 (.bin .sub (.bin .add (.bin .add (.bin .mul (.k 2) (.r l5Wtot)) (.r l5J8)) (.r l5J9))
                                    (.r l5J10)))
        (.asg l5J11 (.bin .rem (.bin .add (.bin .mul (.r l5A) (.bin .rem (.r l5J3) (.r l5P))) (.r l5Ssh)) (.r l5P)))))))))))

/-- Prefix of `l5SideProbeC`: runs `l5SideProbeIntC`, then the 3 `bsC` queries and `l5J12 = ch.length`. -/
def l5SideProbePreC (isRight : Bool) : Cm :=
  .seq (l5SideProbeIntC isRight)
  (.seq (.asg bN (.r l5ExtN))
  (.seq (.asg bS (.r l5LogExt))
  (.seq (.ite (.r l5J11) (.r l5Len)
          (.seq (.asg bV (.bin .mul (.bin .sub (.r l5Len) (.r l5J11)) (.r l5ExtCap)))
          (.seq (bsC aL5ExtKey)
                (.asg l5Hi1 (.r bLo))))
          (.asg l5Hi1 (.k 0)))
  (.seq (.asg bV (.bin .mul (.bin .sub (.r l5P) (.r l5J11)) (.r l5ExtCap)))
  (.seq (bsC aL5ExtKey)
  (.seq (.asg l5Lo2 (.r bLo))
  (.seq (.asg bV (.bin .mul (.bin .sub (.bin .add (.r l5P) (.r l5Len)) (.r l5J11)) (.r l5ExtCap)))
  (.seq (bsC aL5ExtKey)
  (.seq (.asg l5Hi2 (.r bLo))
        (.asg l5J12 (.bin .add (.r l5Hi1) (.bin .sub (.r l5Hi2) (.r l5Lo2)))))))))))))

/-- Inner probe body for one signed vector `sigW = aL5Sig0[l5J1]`. -/
def l5SideProbeC (isRight : Bool) (aOutKey aOutDat rLenOut : ℕ) : Cm :=
  .seq (l5SideProbePreC isRight)
       (.ite (.r l5Cap) (.bin .add (.r l5Tot) (.r l5J12))
          (.asg l5Tot (.bin .add (.r l5Cap) (.k 1)))
          (.seq (.asg l5Lo1 (.k 0))
          (.seq (l5EmitRangeC aOutKey aOutDat rLenOut l5Lo1 l5Hi1)
                (l5EmitRangeC aOutKey aOutDat rLenOut l5Lo2 l5Hi2))))

/-- Complete online-budgeted side retained-record builder (Left or Right). -/
def l5SideC (isRight : Bool) (aSum aCoordsX aCoordsSig aOutKey aOutDat rLenOut : ℕ) : Cm :=
  .seq (l5ExtC isRight aSum)
  (.seq (.asg l5U (.r l5T4))
  (.seq (.asg l5V (.r l5T5))
  (.seq (l5SignedC aCoordsSig)
  (.seq (.asg rLenOut (.k 0))
  (.seq (.asg l5J7 (.bin .shl (.k 1) (.r l5T3)))
  (.seq (.asg l5Base (.bin .mul (.r l5RM) (.r l5m)))
        (.rep l5J0 l5J7
          (.seq (l5SideXSumC aCoordsX)
                (.rep l5J1 l5SigN (l5SideProbeC isRight aOutKey aOutDat rLenOut))))))))))

theorem l5SideC_wfB_L : wfcB 2300 (l5SideC false aL5SumA aL5M1 aL5M2 aL5RLKey aL5RLDat l5LenL) = true := by
  decide +kernel
theorem l5SideC_wfB_R : wfcB 2300 (l5SideC true aL5SumB aL5M2 aL5M1 aL5RRKey aL5RRDat l5LenR) = true := by
  decide +kernel

/-! ## 4. Pure Side Mirror & Exact Execution Proofs -/

/-- Pure `xMask` and `xSum` matching `l5SideXSumC`. -/
def sideXMask (csX : List ℕ) (xPos : ℕ) : ℕ :=
  ∑ d ∈ (range csX.length).filter (fun d => xPos.testBit d), 2 ^ (csX.getD d 0)

def sideXSum (c : ℕ → ℕ) (baseM : ℕ) (csX : List ℕ) (xPos : ℕ) : ℕ :=
  ∑ d ∈ (range csX.length).filter (fun d => xPos.testBit d), c (baseM + csX.getD d 0)

/-- Pure `posSum` and `negSum` matching the inner `l5m` loop of `l5SideProbeC`. -/
def sidePosSum (c : ℕ → ℕ) (baseM m P_mask : ℕ) : ℕ :=
  ∑ d ∈ (range m).filter (fun d => P_mask.testBit d), c (baseM + d)

def sideNegSum (c : ℕ → ℕ) (baseM m S_mask P_mask : ℕ) : ℕ :=
  ∑ d ∈ (range m).filter (fun d => !P_mask.testBit d && S_mask.testBit d), c (baseM + d)

/-- Pure interior value matching `l5J3` in `l5SideProbeC`. -/
def sideIntVal (isRight : Bool) (W Tgt baseM m : ℕ) (c : ℕ → ℕ) (csX : List ℕ) (xPos sigW : ℕ) : ℕ :=
  let xSum := sideXSum c baseM csX xPos
  let S_mask := sigW / 2 ^ m
  let P_mask := sigW % 2 ^ m
  let posSum := sidePosSum c baseM m P_mask
  let negSum := sideNegSum c baseM m S_mask P_mask
  if isRight then Tgt + W + negSum - (xSum + posSum) else 2 * W + xSum + posSum - negSum

/-- Pure packed record `(keyOff, dat)` for one hit key `k ∈ K`. -/
def sidePackRec (isRight : Bool) (W Tgt eStart eLen baseM m extCap : ℕ) (c : ℕ → ℕ)
    (LSum csX : List ℕ) (xPos sigW k : ℕ) : ℕ × ℕ :=
  let extIdx := k % extCap
  let extVal := l5ExtValFn isRight W eStart eLen c LSum extIdx
  let intVal := sideIntVal isRight W Tgt baseM m c csX xPos sigW
  let xMask := sideXMask csX xPos
  let S_mask := sigW / 2 ^ m
  let P_mask := sigW % 2 ^ m
  (extVal + intVal, ((extIdx * 2 ^ m + xMask) * 2 ^ m + S_mask) * 2 ^ m + P_mask)

/-- Pure list of records emitted for one `(xPos, sigW)` probe given sorted exterior key list `K`. -/
def sideProbeRecs (isRight : Bool) (W Tgt P a s_sh L eStart eLen baseM m : ℕ) (c : ℕ → ℕ)
    (LSum csX K : List ℕ) (xPos sigW : ℕ) : List (ℕ × ℕ) :=
  let extCap := LSum.length * 2 ^ eLen + 1
  let intVal := sideIntVal isRight W Tgt baseM m c csX xPos sigW
  let base := (a * (intVal % P) + s_sh) % P
  let hi1 := (K.filter (· < (L - base) * extCap)).length
  let lo2 := (K.filter (· < (P - base) * extCap)).length
  let hi2 := (K.filter (· < (P + L - base) * extCap)).length
  let slice := K.take hi1 ++ (K.drop lo2).take (hi2 - lo2)
  slice.map (sidePackRec isRight W Tgt eStart eLen baseM m extCap c LSum csX xPos sigW)

/-- Pure complete uncapped list of records scanned by `l5SideC` for sorted `K`. -/
def sideAllRecs (isRight : Bool) (W Tgt P a s_sh L eStart eLen baseM m jSide : ℕ) (c : ℕ → ℕ)
    (LSum csX csSig K : List ℕ) : List (ℕ × ℕ) :=
  (List.range (2 ^ csX.length)).flatMap fun xPos =>
    (sigOut (2 ^ m) jSide csSig).flatMap fun sigW =>
      sideProbeRecs isRight W Tgt P a s_sh L eStart eLen baseM m c LSum csX K xPos sigW

/-- Pure online-budgeted accumulation mirror: processes `chunks` starting from `(acc, tot)`. -/
def budgetAccum (cap : ℕ) (init : List (ℕ × ℕ) × ℕ) (chunks : List (List (ℕ × ℕ))) : List (ℕ × ℕ) × ℕ :=
  chunks.foldl (fun st ch =>
    if cap < st.2 + ch.length then (st.1, cap + 1) else (st.1 ++ ch, st.2 + ch.length)) init

theorem budgetAccum_append (cap : ℕ) (init : List (ℕ × ℕ) × ℕ) (c1 c2 : List (List (ℕ × ℕ))) :
    budgetAccum cap init (c1 ++ c2) = budgetAccum cap (budgetAccum cap init c1) c2 :=
  List.foldl_append

theorem budgetAccum_mono_len (cap : ℕ) (acc0 : List (ℕ × ℕ)) (tot0 : ℕ) (chunks : List (List (ℕ × ℕ))) :
    acc0.length ≤ (budgetAccum cap (acc0, tot0) chunks).1.length := by
  induction chunks generalizing acc0 tot0 with
  | nil => exact le_rfl
  | cons ch rest ih =>
    simp only [budgetAccum, List.foldl_cons]
    split_ifs
    · exact ih acc0 (cap + 1)
    · exact le_trans (by simp) (ih (acc0 ++ ch) (tot0 + ch.length))

theorem budgetAccum_cons (cap : ℕ) (acc0 : List (ℕ × ℕ)) (tot0 : ℕ) (ch : List (ℕ × ℕ))
    (rest : List (List (ℕ × ℕ))) :
    budgetAccum cap (acc0, tot0) (ch :: rest) =
      budgetAccum cap (if cap < tot0 + ch.length then (acc0, cap + 1) else (acc0 ++ ch, tot0 + ch.length)) rest := rfl

theorem sum_sub_telescope (f : ℕ → ℕ) : ∀ N, (∀ i < N, f i ≤ f (i + 1)) →
    ∑ i ∈ range N, (f (i + 1) - f i) = f N - f 0
  | 0, _ => by simp
  | N + 1, h => by
    rw [sum_range_succ, sum_sub_telescope f N (fun i hi => h i (by omega))]
    have h0N : ∀ k ≤ N, f 0 ≤ f k := by
      intro k hk; induction k with
      | zero => exact le_rfl
      | succ k ih => exact le_trans (ih (by omega)) (h k (by omega))
    have hle := h0N N le_rfl
    have hN1 : f N ≤ f (N + 1) := h N (by omega)
    omega

theorem budgetAccum_props (cap : ℕ) (acc0 : List (ℕ × ℕ)) (tot0 : ℕ) (chunks : List (List (ℕ × ℕ)))
    (ht0 : tot0 ≤ cap + 1) :
    let res := budgetAccum cap (acc0, tot0) chunks
    let all := chunks.flatten
    res.1.length ≤ acc0.length + (cap - tot0) ∧
    res.2 ≤ cap + 1 ∧
    (∀ x ∈ res.1, x ∈ acc0 ∨ x ∈ all) ∧
    (tot0 + all.length ≤ cap → res.1 = acc0 ++ all ∧ res.2 = tot0 + all.length) ∧
    (cap < tot0 + all.length → res.2 = cap + 1) := by
  induction chunks generalizing acc0 tot0 with
  | nil =>
    refine ⟨by simp [budgetAccum], ht0, fun x hx => Or.inl hx,
      fun _ => ⟨by simp [budgetAccum], by simp [budgetAccum]⟩,
      fun h => by simp [budgetAccum] at h ⊢; omega⟩
  | cons ch rest ih =>
    dsimp only
    rw [budgetAccum_cons, List.flatten_cons, List.length_append]
    by_cases hov : cap < tot0 + ch.length
    · rw [if_pos hov]
      obtain ⟨h1, h2, h3, _, h5⟩ := ih acc0 (cap + 1) (le_refl _)
      refine ⟨by omega, h2, fun x hx => by
          rcases h3 x hx with h | h
          · exact Or.inl h
          · exact Or.inr (List.mem_append_right _ h),
        fun hle => absurd hle (by omega),
        fun _ => h5 (by omega)⟩
    · rw [if_neg hov]
      obtain ⟨h1, h2, h3, h4, h5⟩ := ih (acc0 ++ ch) (tot0 + ch.length) (by omega)
      refine ⟨by rw [List.length_append] at h1; omega, h2, fun x hx => by
          rcases h3 x hx with h | h
          · rcases List.mem_append.mp h with h | h
            · exact Or.inl h
            · exact Or.inr (List.mem_append_left _ h)
          · exact Or.inr (List.mem_append_right _ h),
        fun hle => by
          obtain ⟨ha, ht⟩ := h4 (by omega)
          exact ⟨by rw [ha, List.append_assoc], by omega⟩,
        fun hgt => h5 (by omega)⟩

theorem budgetAccum_take_len_mono (cap : ℕ) (init : List (ℕ × ℕ) × ℕ) (chunks : List (List (ℕ × ℕ)))
    {k : ℕ} (hk : k < chunks.length) :
    (budgetAccum cap init (chunks.take k)).1.length ≤
      (budgetAccum cap init (chunks.take (k + 1))).1.length := by
  rw [List.take_succ_eq_append_getElem hk, budgetAccum_append]
  exact budgetAccum_mono_len cap _ _ _

/-! ## 5. Word-RAM Execution Proofs (`l5ExtC`, `l5EmitRangeC`, `l5SideXSumC`, `l5SideProbeC`, `l5SideC`) -/

section SideExec
variable {E : Env}

private theorem l5ExtOne_den (isRight : Bool) (aSum n eStart eLen uIdx bMask W P a : ℕ)
    (c : ℕ → ℕ) (LSum : List ℕ) (τ0 : St)
    (hSum1 : aSum ≠ aL5ExtVal) (hSum2 : aSum ≠ aL5ExtKey)
    (hW1 : aL5W ≠ aL5ExtVal) (hW2 : aL5W ≠ aL5ExtKey)
    (hA : 1 ≤ E.A) (hw : 1 ≤ E.w) (hP : 0 < P) (haP : a < P)
    (hPP : P * P < 2 ^ E.w) (hPext : P * (LSum.length * 2 ^ eLen + 1) < 2 ^ E.w)
    (hAext : E.A * (LSum.length * 2 ^ eLen + 1) ≤ 2 ^ (E.w - 1))
    (hAn : E.A * (n + 1) ≤ 2 ^ (E.w - 1))
    (heN : eStart + eLen ≤ n) (hu : uIdx < LSum.length) (hb : bMask < 2 ^ eLen)
    (hW_lt : W < 2 ^ E.w) (hSumW : (∑ j ∈ range n, c j) ≤ W)
    (hRawLe : LSum.getD uIdx 0 + blkMaskSum c eStart eLen bMask ≤ W)
    (rU : τ0.reg l5U = uIdx) (rV : τ0.reg l5V = bMask)
    (hrT1 : τ0.reg l5T1 = eStart) (hrT2 : τ0.reg l5T2 = eLen)
    (rPowE : τ0.reg l5PowE = 2 ^ eLen) (rCap : τ0.reg l5ExtCap = LSum.length * 2 ^ eLen + 1)
    (rW : τ0.reg l5Wtot = W) (rP : τ0.reg l5P = P) (rA : τ0.reg l5A = a)
    (hArrSum : ArrL aSum LSum τ0) (hc : ∀ j < n, τ0.arr aL5W j = c j) :
    let extN := LSum.length * 2 ^ eLen
    let extCap := extN + 1
    let idx := uIdx * 2 ^ eLen + bMask
    let val := l5ExtValFn isRight W eStart eLen c LSum idx
    let key := ((a * (val % P)) % P) * extCap + idx
    ∃ τ' c', den E (l5ExtOne isRight aSum) τ0 = (.ok τ', c') ∧ c' ≤ 26 * eLen + 47 ∧
      τ'.arr aL5ExtVal idx = val ∧ τ'.arr aL5ExtKey idx = key ∧
      (∀ k, k ≠ idx → τ'.arr aL5ExtVal k = τ0.arr aL5ExtVal k) ∧
      (∀ k, k ≠ idx → τ'.arr aL5ExtKey k = τ0.arr aL5ExtKey k) ∧
      (∀ y, y ∉ wr (l5ExtOne isRight aSum) → τ'.reg y = τ0.reg y) ∧
      (∀ arr, arr ≠ aL5ExtVal → arr ≠ aL5ExtKey → τ'.arr arr = τ0.arr arr) ∧
      τ'.pos = τ0.pos := by
  intro extN extCap idx val key
  have h1w : 1 < 2 ^ E.w := lt_of_lt_of_le (by norm_num) (Nat.pow_le_pow_right (by norm_num) hw)
  have hnw : n < 2 ^ E.w := by
    have : n + 1 ≤ 2 ^ (E.w - 1) := le_trans (Nat.le_mul_of_pos_left _ hA) hAn
    have : 2 ^ (E.w - 1) < 2 ^ E.w := Nat.pow_lt_pow_right (by norm_num) (by omega)
    omega
  have hExtCap_w : extCap < 2 ^ E.w := by
    have : extCap ≤ 2 ^ (E.w - 1) := le_trans (Nat.le_mul_of_pos_left _ hA) hAext
    have : 2 ^ (E.w - 1) < 2 ^ E.w := Nat.pow_lt_pow_right (by norm_num) (by omega)
    omega
  have h2e_pos : 0 < 2 ^ eLen := Nat.two_pow_pos eLen
  have h2e_le : 2 ^ eLen ≤ extN := Nat.le_mul_of_pos_left _ (by omega)
  have hidx_lt : idx < extN := by
    have : (uIdx + 1) * 2 ^ eLen ≤ extN := Nat.mul_le_mul_right _ hu
    have : (uIdx + 1) * 2 ^ eLen = uIdx * 2 ^ eLen + 2 ^ eLen := by ring
    omega
  have hidx_w : idx < 2 ^ E.w := lt_trans hidx_lt (by omega)
  have h2e_w : 2 ^ eLen < 2 ^ E.w := by omega
  have hu_le : uIdx < extN := lt_of_lt_of_le hu (Nat.le_mul_of_pos_right _ h2e_pos)
  have hu_w : uIdx < 2 ^ E.w := by omega
  have hb_w : bMask < 2 ^ E.w := lt_trans hb h2e_w
  have heL_w : eLen < 2 ^ E.w := by omega
  have heS_w : eStart < 2 ^ E.w := by omega
  have hP_w : P < 2 ^ E.w := lt_of_le_of_lt (Nat.le_mul_of_pos_right P hP) hPP
  have hdiv_mod : idx / 2 ^ eLen = uIdx ∧ idx % 2 ^ eLen = bMask := by
    have h1 : idx = bMask + 2 ^ eLen * uIdx := by simp only [idx]; ring
    rw [h1, Nat.add_mul_div_left _ _ h2e_pos, Nat.div_eq_of_lt hb, zero_add,
        Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hb]
    exact ⟨rfl, rfl⟩
  have hval_eq : val = if isRight then W - (LSum.getD uIdx 0 + blkMaskSum c eStart eLen bMask)
      else (LSum.getD uIdx 0 + blkMaskSum c eStart eLen bMask) := by
    simp only [val, l5ExtValFn, hdiv_mod.1, hdiv_mod.2]
  have hval_le : val ≤ W := by rw [hval_eq]; split_ifs <;> omega
  have hval_w : val < 2 ^ E.w := lt_of_le_of_lt hval_le hW_lt
  set τ1 := τ0.set l5X 0
  have s1 : den E (.asg l5X (.k 0)) τ0 = (.ok τ1, 2) := by simp [den, ev, sf, ecost, τ1]
  set τ2 := τ1.set l5Y bMask
  have s2 : den E (.asg l5Y (.r l5V)) τ1 = (.ok τ2, 2) :=
    al_asg rfl (by simp [ev, τ1, rV, Nat.mod_eq_of_lt hb_w])
  let Iin : ℕ → St → Prop := fun j ρ =>
    ρ.reg l5T1 = eStart ∧ ρ.reg l5T2 = eLen ∧
    ρ.reg l5X = ∑ k ∈ (range j).filter (fun k => bMask.testBit k), c (eStart + k) ∧
    ρ.reg l5Y = bMask >>> j ∧ ρ.arr = τ0.arr ∧ ρ.pos = τ0.pos
  obtain ⟨τ3, c3, hrep, hc3, hIin⟩ := rep_inv (E := E)
    (s := .seq (.ite (.k 0) (.bin .and (.r l5Y) (.k 1))
        (.asg l5X (.bin .add (.r l5X) (.ld aL5W (.bin .add (.r l5T1) (.r l5J))))) .skip)
      (.asg l5Y (.bin .shr (.r l5Y) (.k 1))))
    (c := l5J) (n := l5T2) (σ := τ2) (by simp [τ2, τ1, hrT2, heL_w]) 22 Iin
    ⟨by simp [τ2, τ1, hrT1], by simp [τ2, τ1, hrT2], by simp [τ2, τ1], by simp [τ2], rfl, rfl⟩
    (by
      intro j hj ρ ⟨rT1ρ, rT2ρ, rXρ, rYρ, haρ, hpρ⟩
      have hje : j < eLen := by simp [τ2, τ1, hrT2] at hj; exact hj
      set ρ0 := ρ.set l5J j
      have hesj : eStart + j < n := by omega
      have hsf_j : E.A * (eStart + j + 1) ≤ 2 ^ (E.w - 1) := le_trans (Nat.mul_le_mul_left _ (by omega)) hAn
      have hX_le : ρ0.reg l5X ≤ W := by
        simp only [ρ0, St.set_reg, show l5X ≠ l5J by decide, ↓reduceIte, rXρ]
        have hsub : ((range j).filter fun k => bMask.testBit k).image (fun k => eStart + k) ⊆ range n := by
          intro x hx; obtain ⟨k, hk, rfl⟩ := mem_image.mp hx
          have := mem_range.mp (mem_filter.mp hk).1; exact mem_range.mpr (by omega)
        calc ∑ k ∈ (range j).filter (fun k => bMask.testBit k), c (eStart + k)
            = ∑ x ∈ ((range j).filter fun k => bMask.testBit k).image (fun k => eStart + k), c x := by
              rw [sum_image]; intro x1 _ x2 _ h; exact Nat.add_left_cancel h
          _ ≤ ∑ x ∈ range n, c x := sum_le_sum_of_subset hsub
          _ ≤ W := hSumW
      have hX_lt : ρ0.reg l5X < 2 ^ E.w := lt_of_le_of_lt hX_le hW_lt
      have hY_lt : bMask >>> j < 2 ^ E.w := lt_of_le_of_lt (Nat.shiftRight_le bMask j) hb_w
      have eAnd : ev E ρ0 (.bin .and (.r l5Y) (.k 1)) = if bMask.testBit j then 1 else 0 := by
        simp only [ev, ρ0, St.set_reg, show l5Y ≠ l5J by decide, ↓reduceIte, rYρ,
          Nat.mod_eq_of_lt hY_lt, Nat.mod_eq_of_lt h1w, opv, l5_shr_and_one]
      have eNextY : ∀ ρ', ρ'.reg l5Y = bMask >>> j →
          den E (.asg l5Y (.bin .shr (.r l5Y) (.k 1))) ρ' = (.ok (ρ'.set l5Y (bMask >>> (j + 1))), 6) := by
        intro ρ' hY'
        simpa [ecost, cc] using al_asg (E := E) (σ := ρ') (x := l5Y)
          (e := .bin .shr (.r l5Y) (.k 1)) (v := bMask >>> (j + 1)) rfl (by
            simp only [ev, hY', Nat.mod_eq_of_lt hY_lt, Nat.mod_eq_of_lt h1w, opv]
            rw [Nat.shiftRight_add, Nat.mod_eq_of_lt (lt_of_le_of_lt (Nat.shiftRight_le _ _) hY_lt)])
      have h0 : ev E ρ0 (.k 0) = 0 := by simp [ev]
      by_cases htb : bMask.testBit j
      · have hadd_le : ρ0.reg l5X + c (eStart + j) ≤ W := by
          simp only [ρ0, St.set_reg, show l5X ≠ l5J by decide, ↓reduceIte, rXρ]
          have hnot : eStart + j ∉ ((range j).filter fun k => bMask.testBit k).image (fun k => eStart + k) := by
            intro hmem; obtain ⟨k, hk, heq⟩ := mem_image.mp hmem
            have := mem_range.mp (mem_filter.mp hk).1; omega
          have hsub : insert (eStart + j) (((range j).filter fun k => bMask.testBit k).image (fun k => eStart + k)) ⊆ range n := by
            refine insert_subset (mem_range.mpr hesj) ?_
            intro x hx; obtain ⟨k, hk, rfl⟩ := mem_image.mp hx
            have := mem_range.mp (mem_filter.mp hk).1; exact mem_range.mpr (by omega)
          calc (∑ k ∈ (range j).filter (fun k => bMask.testBit k), c (eStart + k)) + c (eStart + j)
              = c (eStart + j) + ∑ x ∈ ((range j).filter fun k => bMask.testBit k).image (fun k => eStart + k), c x := by
                rw [add_comm, sum_image]; intro x1 _ x2 _ h; exact Nat.add_left_cancel h
            _ = ∑ x ∈ insert (eStart + j) (((range j).filter fun k => bMask.testBit k).image (fun k => eStart + k)), c x :=
                (sum_insert hnot).symm
            _ ≤ ∑ x ∈ range n, c x := sum_le_sum_of_subset hsub
            _ ≤ W := hSumW
        have hadd_lt : ρ0.reg l5X + c (eStart + j) < 2 ^ E.w := lt_of_le_of_lt hadd_le hW_lt
        have eIdx : ev E ρ0 (.bin .add (.r l5T1) (.r l5J)) = eStart + j := by
          simp only [ev, ρ0, St.set_reg, show l5T1 ≠ l5J by decide, ↓reduceIte, rT1ρ,
            Nat.mod_eq_of_lt heS_w, Nat.mod_eq_of_lt (by omega : j < 2 ^ E.w)]
          exact opv_add (by omega)
        have hW_val : ρ0.arr aL5W (eStart + j) = c (eStart + j) := by rw [show ρ0.arr = τ0.arr from haρ]; exact hc _ hesj
        set ρ1 := ρ0.set l5X (ρ0.reg l5X + c (eStart + j))
        have eAdd : ev E ρ0 (.bin .add (.r l5X) (.ld aL5W (.bin .add (.r l5T1) (.r l5J)))) =
            ρ0.reg l5X + c (eStart + j) := by
          show opv E.w .add (ρ0.reg l5X % 2 ^ E.w) (ρ0.arr aL5W (ev E ρ0 _)) = _
          rw [eIdx, hW_val, Nat.mod_eq_of_lt hX_lt, opv_add hadd_lt]
        have hasg : den E (.asg l5X (.bin .add (.r l5X) (.ld aL5W (.bin .add (.r l5T1) (.r l5J))))) ρ0 =
            (.ok ρ1, 9) := by
          simp only [den, sf, eIdx, hsf_j, decide_true, Bool.and_self, ↓reduceIte, eAdd,
            Nat.mod_eq_of_lt hadd_lt, ecost, ρ1]
        have si := l5_den_ite_t (s2 := .skip) (rfl : sf E ρ0 (.k 0) = true)
          (rfl : sf E ρ0 (.bin .and (.r l5Y) (.k 1)) = true) (by rw [h0, eAnd, if_pos htb]; norm_num) hasg
        have sv := eNextY ρ1 (by simp [ρ1, ρ0, rYρ])
        refine ⟨ρ1.set l5Y (bMask >>> (j + 1)), _, den_seq si sv, by simp only [ecost]; simp [cc],
          by simp [ρ1, ρ0, rT1ρ], by simp [ρ1, ρ0, rT2ρ], ?_, by simp, haρ, hpρ⟩
        rw [range_add_one, filter_insert, if_pos htb, sum_insert (by simp)]
        simp only [St.set_reg, show l5X ≠ l5Y by decide, ↓reduceIte, ρ1, ρ0,
          show l5X ≠ l5J by decide, rXρ]; ring
      · have si := l5_den_ite_f (s1 := .asg l5X (.bin .add (.r l5X) (.ld aL5W (.bin .add (.r l5T1) (.r l5J)))))
          (rfl : sf E ρ0 (.k 0) = true) (rfl : sf E ρ0 (.bin .and (.r l5Y) (.k 1)) = true)
          (by rw [h0, eAnd, if_neg htb]; exact Nat.lt_irrefl 0) (rfl : den E .skip ρ0 = (.ok ρ0, 0))
        have sv := eNextY ρ0 (by simp [ρ0, rYρ])
        refine ⟨ρ0.set l5Y (bMask >>> (j + 1)), _, den_seq si sv, by simp only [ecost]; simp [cc],
          by simp [ρ0, rT1ρ], by simp [ρ0, rT2ρ], ?_, by simp, haρ, hpρ⟩
        rw [range_add_one, filter_insert, if_neg htb]; simp [ρ0, rXρ])
  have rT2_2 : τ2.reg l5T2 = eLen := by simp [τ2, τ1, hrT2]
  rw [rT2_2] at hrep hc3 hIin
  set τ4 := τ3.set l5J eLen
  have hfr_loop : ∀ y, y ≠ l5X → y ≠ l5Y → y ≠ l5J → τ4.reg y = τ0.reg y := by
    intro y h1 h2 h3
    have hnot : y ∉ wr (.rep l5J l5T2 (.seq (.ite (.k 0) (.bin .and (.r l5Y) (.k 1))
        (.asg l5X (.bin .add (.r l5X) (.ld aL5W (.bin .add (.r l5T1) (.r l5J))))) .skip)
        (.asg l5Y (.bin .shr (.r l5Y) (.k 1))))) := by simp [wr, h1, h2, h3]
    rw [den_frame (E := E) _ τ2 τ4 (by rw [hrep]) y hnot]; simp [τ2, τ1, h1, h2]
  have hX4 : τ4.reg l5X = blkMaskSum c eStart eLen bMask := by simp [τ4, hIin.2.2.1, blkMaskSum]
  have hU4 : τ4.reg l5U = uIdx := by rw [hfr_loop l5U (by decide) (by decide) (by decide), rU]
  have hArrSum4 : τ4.arr aSum uIdx = LSum.getD uIdx 0 := by
    rw [show τ4.arr = τ0.arr from hIin.2.2.2.2.1, hArrSum uIdx hu, List.getD_eq_getElem _ _ hu]
  have hsf_u : E.A * (uIdx + 1) ≤ 2 ^ (E.w - 1) := le_trans (Nat.mul_le_mul_left _ (by omega)) hAext
  have hRaw_w : LSum.getD uIdx 0 + blkMaskSum c eStart eLen bMask < 2 ^ E.w := lt_of_le_of_lt hRawLe hW_lt
  set raw := LSum.getD uIdx 0 + blkMaskSum c eStart eLen bMask
  set τ5 := τ4.set l5Z raw
  have s5 : den E (.asg l5Z (.bin .add (.ld aSum (.r l5U)) (.r l5X))) τ4 = (.ok τ5, 7) := by
    have eU4 : ev E τ4 (.r l5U) = uIdx := by simp [ev, hU4, Nat.mod_eq_of_lt hu_w]
    have eX4 : ev E τ4 (.r l5X) = blkMaskSum c eStart eLen bMask := by
      simp [ev, hX4, Nat.mod_eq_of_lt (by omega : blkMaskSum c eStart eLen bMask < 2 ^ E.w)]
    have eAdd : ev E τ4 (.bin .add (.ld aSum (.r l5U)) (.r l5X)) = raw := by
      show opv E.w .add (τ4.arr aSum (ev E τ4 (.r l5U))) (ev E τ4 (.r l5X)) = raw
      rw [eU4, eX4, hArrSum4, opv_add hRaw_w]
    simp only [den, sf, eU4, hsf_u, decide_true, Bool.and_self, ↓reduceIte, eAdd,
      Nat.mod_eq_of_lt hRaw_w, ecost, τ5]
  -- Conditional `W - raw` when `isRight = true`
  have hW5 : τ5.reg l5Wtot = W := by simp [τ5, hfr_loop l5Wtot (by decide) (by decide) (by decide), rW]
  obtain ⟨τ6, c6, s6, hc6, hZ6, hfr6, ha6, hp6⟩ :
      ∃ τ6 c6, den E (if isRight then .asg l5Z (.bin .sub (.r l5Wtot) (.r l5Z)) else .skip) τ5 = (.ok τ6, c6) ∧
        c6 ≤ 4 ∧ τ6.reg l5Z = val ∧ (∀ y, y ≠ l5Z → τ6.reg y = τ5.reg y) ∧ τ6.arr = τ0.arr ∧ τ6.pos = τ0.pos := by
    cases isRight
    · exact ⟨τ5, 0, rfl, by omega, by simp [τ5, hval_eq, raw], fun _ _ => rfl, hIin.2.2.2.2.1, hIin.2.2.2.2.2⟩
    · set τ6 := τ5.set l5Z (W - raw)
      have hs6 : den E (.asg l5Z (.bin .sub (.r l5Wtot) (.r l5Z))) τ5 = (.ok τ6, 4) := by
        simpa [ecost, cc] using al_asg (E := E) (σ := τ5) (x := l5Z)
          (e := .bin .sub (.r l5Wtot) (.r l5Z)) (v := W - raw) rfl (by
            have rZ5 : τ5.reg l5Z = raw := by simp [τ5]
            simp only [ev, hW5, rZ5, Nat.mod_eq_of_lt hW_lt, Nat.mod_eq_of_lt hRaw_w]
            rw [opv_sub hRawLe hW_lt, Nat.mod_eq_of_lt (by omega)])
      exact ⟨τ6, 4, hs6, le_rfl, by simp [τ6, hval_eq, raw], fun y hy => by simp [τ6, hy],
        hIin.2.2.2.2.1, hIin.2.2.2.2.2⟩
  have hU6 : τ6.reg l5U = uIdx := by rw [hfr6 l5U (by decide)]; simp [τ5, hU4]
  have hV6 : τ6.reg l5V = bMask := by rw [hfr6 l5V (by decide)]; simp [τ5, hfr_loop l5V (by decide) (by decide) (by decide), rV]
  have hPE6 : τ6.reg l5PowE = 2 ^ eLen := by rw [hfr6 l5PowE (by decide)]; simp [τ5, hfr_loop l5PowE (by decide) (by decide) (by decide), rPowE]
  have hCap6 : τ6.reg l5ExtCap = extCap := by rw [hfr6 l5ExtCap (by decide)]; simp [τ5, hfr_loop l5ExtCap (by decide) (by decide) (by decide), rCap, extCap, extN]
  have hP6 : τ6.reg l5P = P := by rw [hfr6 l5P (by decide)]; simp [τ5, hfr_loop l5P (by decide) (by decide) (by decide), rP]
  have hA6 : τ6.reg l5A = a := by rw [hfr6 l5A (by decide)]; simp [τ5, hfr_loop l5A (by decide) (by decide) (by decide), rA]
  set τ7 := τ6.set l5C idx
  have s7 : den E (.asg l5C (.bin .add (.bin .mul (.r l5U) (.r l5PowE)) (.r l5V))) τ6 = (.ok τ7, 6) := by
    simpa [ecost, cc] using al_asg (E := E) (σ := τ6) (x := l5C)
      (e := .bin .add (.bin .mul (.r l5U) (.r l5PowE)) (.r l5V)) (v := idx) rfl (by
        simp only [ev, hU6, hPE6, hV6, Nat.mod_eq_of_lt hu_w, Nat.mod_eq_of_lt h2e_w, Nat.mod_eq_of_lt hb_w]
        rw [opv_mul (x := uIdx) (y := 2 ^ eLen) (by omega), opv_add hidx_w, Nat.mod_eq_of_lt hidx_w])
  have hsf_idx : E.A * (idx + 1) ≤ 2 ^ (E.w - 1) := le_trans (Nat.mul_le_mul_left _ (by omega)) hAext
  set τ8 := τ7.setA aL5ExtVal idx val
  have s8 : den E (.sto aL5ExtVal (.r l5C) (.r l5Z)) τ7 = (.ok τ8, 5) := by
    have eC7 : ev E τ7 (.r l5C) = idx := by simp [ev, τ7, Nat.mod_eq_of_lt hidx_w]
    have eZ7 : ev E τ7 (.r l5Z) = val := by simp [ev, τ7, hZ6, Nat.mod_eq_of_lt hval_w]
    simp only [den, sf, eC7, eZ7, hsf_idx, decide_true, Bool.and_self, ↓reduceIte, ecost, τ8]
  have hkey_lt : key < 2 ^ E.w := by
    have hrem : (a * (val % P)) % P < P := Nat.mod_lt _ hP
    have h1 : ((a * (val % P)) % P) * extCap + extCap ≤ P * extCap := by
      have : ((a * (val % P)) % P) + 1 ≤ P := hrem
      calc _ = (((a * (val % P)) % P) + 1) * extCap := by ring
        _ ≤ P * extCap := Nat.mul_le_mul_right extCap this
    have h2 : idx < extCap := by omega
    have h3 : P * extCap < 2 ^ E.w := hPext
    omega
  set τ9 := τ8.setA aL5ExtKey idx key
  have s9 : den E (.sto aL5ExtKey (.r l5C)
      (.bin .add (.bin .mul (.bin .rem (.bin .mul (.r l5A) (.bin .rem (.r l5Z) (.r l5P))) (.r l5P)) (.r l5ExtCap)) (.r l5C))) τ8 =
      (.ok τ9, 15) := by
    have eC8 : ev E τ8 (.r l5C) = idx := by simp [ev, τ8, τ7, Nat.mod_eq_of_lt hidx_w]
    have eKey8 : ev E τ8 (.bin .add (.bin .mul (.bin .rem (.bin .mul (.r l5A) (.bin .rem (.r l5Z) (.r l5P))) (.r l5P))
        (.r l5ExtCap)) (.r l5C)) = key := by
      simp only [ev, τ8, τ7, St.setA_reg, St.set_reg, show l5A ≠ l5C by decide, show l5Z ≠ l5C by decide,
        show l5P ≠ l5C by decide, show l5ExtCap ≠ l5C by decide, ↓reduceIte,
        hA6, hZ6, hP6, hCap6, Nat.mod_eq_of_lt (lt_trans haP hP_w), Nat.mod_eq_of_lt hval_w,
        Nat.mod_eq_of_lt hP_w, Nat.mod_eq_of_lt hExtCap_w, Nat.mod_eq_of_lt hidx_w, opv_rem]
      have hmul_lt : a * (val % P) < 2 ^ E.w := lt_trans (Nat.mul_lt_mul'' haP (Nat.mod_lt _ hP)) hPP
      have hrem_mul : ((a * (val % P)) % P) * extCap < 2 ^ E.w := by
        have : (a * (val % P)) % P < P := Nat.mod_lt _ hP
        exact lt_trans (Nat.mul_lt_mul_of_pos_right this (by omega : 0 < extCap)) hPext
      rw [opv_mul (x := a) (y := val % P) hmul_lt, opv_mul (x := (a * (val % P)) % P) (y := extCap) hrem_mul,
          opv_add hkey_lt]
    simp only [den, sf, eC8, eKey8, hsf_idx, decide_true, Bool.and_self, ↓reduceIte, ecost, τ9]
  have hall : den E (l5ExtOne isRight aSum) τ0 = (.ok τ9, _) :=
    den_seq s1 (den_seq s2 (den_seq hrep (den_seq s5 (den_seq s6 (den_seq s7 (den_seq s8 s9))))))
  refine ⟨τ9, _, hall, by omega,
    by rw [show τ9.arr aL5ExtVal = τ8.arr aL5ExtVal from l5_setA_arr_ne _ _ _ (by decide)]; simp [τ8],
    by simp [τ9],
    fun k hk => by
      rw [show τ9.arr aL5ExtVal = τ8.arr aL5ExtVal from l5_setA_arr_ne _ _ _ (by decide)]
      simp [τ8, hk, show τ7.arr = τ6.arr from rfl, ha6],
    fun k hk => by
      rw [show τ9.arr aL5ExtKey k = τ8.arr aL5ExtKey k by simp [τ9, hk]]
      rw [show τ8.arr aL5ExtKey = τ6.arr aL5ExtKey from l5_setA_arr_ne _ _ _ (by decide), ha6],
    fun y hy => den_frame (E := E) (l5ExtOne isRight aSum) τ0 τ9 (by rw [hall]) y hy,
    fun arr h1 h2 => by
      rw [l5_setA_arr_ne _ _ _ h2, l5_setA_arr_ne _ _ _ h1, show τ7.arr arr = τ6.arr arr from rfl, ha6],
    by rw [show τ9.pos = τ6.pos from rfl, hp6]⟩

/-- Full exterior-table execution theorem for `l5ExtC isRight aSum`: fills `aL5ExtVal` and builds
duplicate-free sorted `aL5ExtKey` matching `l5ExtKeysRaw`. -/
theorem l5ExtC_den (isRight : Bool) (aSum n eStart eLen W P a : ℕ)
    (c : ℕ → ℕ) (LSum : List ℕ) (σ : St)
    (hSum1 : aSum ≠ aL5ExtVal) (hSum2 : aSum ≠ aL5ExtKey) (hSum3 : aSum ≠ aL5Tmp)
    (hA : 1 ≤ E.A) (hw : 1 ≤ E.w) (hP : 0 < P) (haP : a < P) (hLpos : 0 < LSum.length)
    (hPP : P * P < 2 ^ E.w) (hPext : P * (LSum.length * 2 ^ eLen + 1) < 2 ^ E.w)
    (hAext : E.A * (4 * (LSum.length * 2 ^ eLen) + 4) ≤ 2 ^ (E.w - 1))
    (hAn : E.A * (n + 1) ≤ 2 ^ (E.w - 1))
    (heN : eStart + eLen ≤ n) (hW_lt : W < 2 ^ E.w) (hSumW : (∑ j ∈ range n, c j) ≤ W)
    (hRawLe : ∀ u < LSum.length, ∀ bMask < 2 ^ eLen, LSum.getD u 0 + blkMaskSum c eStart eLen bMask ≤ W)
    (hrT0 : σ.reg l5T0 = LSum.length) (hrT1 : σ.reg l5T1 = eStart) (hrT2 : σ.reg l5T2 = eLen)
    (rW : σ.reg l5Wtot = W) (rP : σ.reg l5P = P) (rA : σ.reg l5A = a)
    (hArrSum : ArrL aSum LSum σ) (hc : ∀ j < n, σ.arr aL5W j = c j) :
    let extN := LSum.length * 2 ^ eLen
    ∃ τ c_st K, den E (l5ExtC isRight aSum) σ = (.ok τ, c_st) ∧
      c_st ≤ extN * (26 * eLen + 56) + 300 * (extN * (Nat.log 2 extN + 1) + 1) + 40 ∧
      τ.reg l5PowE = 2 ^ eLen ∧ τ.reg l5ExtN = extN ∧ τ.reg l5ExtCap = extN + 1 ∧
      ArrL aL5ExtKey K τ ∧ K.Perm (l5ExtKeysRaw isRight W P a eStart eLen c LSum) ∧
      K.Pairwise (· ≤ ·) ∧ K.Nodup ∧
      (∀ idx < extN, τ.arr aL5ExtVal idx = l5ExtValFn isRight W eStart eLen c LSum idx) ∧
      (∀ y, y ∉ wr (l5ExtC isRight aSum) → τ.reg y = σ.reg y) ∧
      (∀ arr, arr ≠ aL5ExtVal → arr ≠ aL5ExtKey → arr ≠ aL5Tmp → τ.arr arr = σ.arr arr) ∧
      τ.pos = σ.pos := by
  intro extN
  set extCap := extN + 1
  have h1w : 1 < 2 ^ E.w := lt_of_lt_of_le (by norm_num) (Nat.pow_le_pow_right (by norm_num) hw)
  have hAext1 : E.A * (extN + 1) ≤ 2 ^ (E.w - 1) := le_trans (Nat.mul_le_mul_left _ (by omega)) hAext
  have hExtCap_w : extCap < 2 ^ E.w := by
    have : 4 * extN + 4 ≤ 2 ^ (E.w - 1) := le_trans (Nat.le_mul_of_pos_left _ hA) hAext
    have : 2 ^ (E.w - 1) < 2 ^ E.w := Nat.pow_lt_pow_right (by norm_num) (by omega)
    omega
  have h2e_pos : 0 < 2 ^ eLen := Nat.two_pow_pos eLen
  have h2e_le : 2 ^ eLen ≤ extN := Nat.le_mul_of_pos_left _ hLpos
  have h2e_w : 2 ^ eLen < 2 ^ E.w := by omega
  have hL_le : LSum.length ≤ extN := Nat.le_mul_of_pos_right _ h2e_pos
  have hL_w : LSum.length < 2 ^ E.w := by omega
  have heL_w : eLen < 2 ^ E.w := lt_trans Nat.lt_two_pow_self h2e_w
  set σ1 := σ.set l5PowE (2 ^ eLen)
  have e1 : den E (.asg l5PowE (.bin .shl (.k 1) (.r l5T2))) σ = (.ok σ1, 6) := by
    have := al_asg (E := E) (σ := σ) (x := l5PowE) (e := .bin .shl (.k 1) (.r l5T2)) (v := 2 ^ eLen) rfl (by
      simp only [ev, hrT2, Nat.mod_eq_of_lt h1w, Nat.mod_eq_of_lt heL_w, opv, Nat.shiftLeft_eq, one_mul,
        Nat.mod_eq_of_lt h2e_w])
    simpa [ecost, cc] using this
  set σ2 := σ1.set l5ExtN extN
  have e2 : den E (.asg l5ExtN (.bin .mul (.r l5T0) (.r l5PowE))) σ1 = (.ok σ2, 4) := by
    simpa [ecost, cc] using al_asg (E := E) (σ := σ1) (x := l5ExtN)
      (e := .bin .mul (.r l5T0) (.r l5PowE)) (v := extN) rfl (by
        simp only [ev, σ1, St.set_reg, show l5T0 ≠ l5PowE by decide, ↓reduceIte, hrT0,
          Nat.mod_eq_of_lt hL_w, Nat.mod_eq_of_lt h2e_w]
        rw [opv_mul (by omega), Nat.mod_eq_of_lt (by omega)])
  set σ3 := σ2.set l5ExtCap extCap
  have e3 : den E (.asg l5ExtCap (.bin .add (.r l5ExtN) (.k 1))) σ2 = (.ok σ3, 6) := by
    simpa [ecost, cc] using al_asg (E := E) (σ := σ2) (x := l5ExtCap)
      (e := .bin .add (.r l5ExtN) (.k 1)) (v := extCap) rfl (by
        simp only [ev, σ2, St.set_reg, ↓reduceIte, Nat.mod_eq_of_lt (by omega : extN < 2 ^ E.w),
          Nat.mod_eq_of_lt h1w]
        rw [opv_add hExtCap_w, Nat.mod_eq_of_lt hExtCap_w])
  let rawKey : ℕ → ℕ := fun idx =>
    ((a * (l5ExtValFn isRight W eStart eLen c LSum idx % P)) % P) * extCap + idx
  let Iout : ℕ → St → Prop := fun u τ =>
    τ.reg l5T1 = eStart ∧ τ.reg l5T2 = eLen ∧ τ.reg l5PowE = 2 ^ eLen ∧
    τ.reg l5ExtN = extN ∧ τ.reg l5ExtCap = extCap ∧ τ.reg l5Wtot = W ∧ τ.reg l5P = P ∧ τ.reg l5A = a ∧
    (∀ idx < u * 2 ^ eLen, τ.arr aL5ExtVal idx = l5ExtValFn isRight W eStart eLen c LSum idx ∧
      τ.arr aL5ExtKey idx = rawKey idx) ∧
    (∀ arr, arr ≠ aL5ExtVal → arr ≠ aL5ExtKey → τ.arr arr = σ.arr arr) ∧ τ.pos = σ.pos
  obtain ⟨τ4, c4, hrep4, hc4, hI4⟩ := rep_inv (E := E) (s := .rep l5V l5PowE (l5ExtOne isRight aSum))
    (c := l5U) (n := l5T0) (σ := σ3) (by simp [σ3, σ2, σ1, hrT0, hL_w])
    (2 ^ eLen * (26 * eLen + 50) + 3) Iout
    ⟨by simp [σ3, σ2, σ1, hrT1], by simp [σ3, σ2, σ1, hrT2], by simp [σ3, σ2, σ1],
     by simp [σ3, σ2], by simp [σ3], by simp [σ3, σ2, σ1, rW], by simp [σ3, σ2, σ1, rP],
     by simp [σ3, σ2, σ1, rA], fun _ hi => absurd hi (by simp), fun _ _ _ => rfl, rfl⟩
    (by
      intro u hu τ ⟨rT1t, rT2t, rPEt, rENt, rECt, rWt, rPt, rAt, hprev, hat, hpt⟩
      have huL : u < LSum.length := by simp [σ3, σ2, σ1, hrT0] at hu; exact hu
      set τ0 := τ.set l5U u
      let Iin : ℕ → St → Prop := fun b ρ =>
        ρ.reg l5U = u ∧ ρ.reg l5T1 = eStart ∧ ρ.reg l5T2 = eLen ∧ ρ.reg l5PowE = 2 ^ eLen ∧
        ρ.reg l5ExtN = extN ∧ ρ.reg l5ExtCap = extCap ∧ ρ.reg l5Wtot = W ∧ ρ.reg l5P = P ∧ ρ.reg l5A = a ∧
        (∀ idx < u * 2 ^ eLen + b, ρ.arr aL5ExtVal idx = l5ExtValFn isRight W eStart eLen c LSum idx ∧
          ρ.arr aL5ExtKey idx = rawKey idx) ∧
        (∀ arr, arr ≠ aL5ExtVal → arr ≠ aL5ExtKey → ρ.arr arr = σ.arr arr) ∧ ρ.pos = σ.pos
      obtain ⟨τb, cb, hrin, hcin, hIin⟩ := rep_inv (E := E) (s := l5ExtOne isRight aSum)
        (c := l5V) (n := l5PowE) (σ := τ0) (by simp [τ0, rPEt, h2e_w]) (26 * eLen + 47) Iin
        ⟨by simp [τ0], by simp [τ0, rT1t], by simp [τ0, rT2t], by simp [τ0, rPEt],
         by simp [τ0, rENt], by simp [τ0, rECt], by simp [τ0, rWt], by simp [τ0, rPt], by simp [τ0, rAt],
         by simpa [τ0] using hprev, hat, hpt⟩
        (by
          intro b hb ρ ⟨rUρ, rT1ρ, rT2ρ, rPEρ, rENρ, rECρ, rWρ, rPρ, rAρ, hprρ, haρ, hpρ⟩
          have hb2 : b < 2 ^ eLen := by simp [τ0, rPEt] at hb; exact hb
          set ρ0 := ρ.set l5V b
          obtain ⟨ρ', c', hst, hc', hv', hk', hvo', hko', hfr', ha', hp'⟩ :=
            l5ExtOne_den (E := E) isRight aSum n eStart eLen u b W P a c LSum ρ0
              hSum1 hSum2 (by decide) (by decide) hA hw hP haP hPP hPext hAext1 hAn heN huL hb2 hW_lt hSumW
              (hRawLe u huL b hb2) (by simp [ρ0, rUρ]) (by simp [ρ0]) (by simp [ρ0, rT1ρ]) (by simp [ρ0, rT2ρ])
              (by simp [ρ0, rPEρ]) (by simp [ρ0, rECρ, extCap, extN]) (by simp [ρ0, rWρ]) (by simp [ρ0, rPρ]) (by simp [ρ0, rAρ])
              (fun k hk => by rw [show ρ0.arr aSum = σ.arr aSum from haρ aSum hSum1 hSum2]; exact hArrSum k hk)
              (fun j hj => by rw [show ρ0.arr aL5W = σ.arr aL5W from haρ aL5W (by decide) (by decide)]; exact hc j hj)
          have hwr_eq : wr (l5ExtOne isRight aSum) = wr (l5ExtOne isRight 0) := by cases isRight <;> rfl
          have hnot_wr : ∀ r, r ∈ [l5U, l5T1, l5T2, l5PowE, l5ExtN, l5ExtCap, l5Wtot, l5P, l5A] →
              r ∉ wr (l5ExtOne isRight aSum) := by
            intro r hr; rw [hwr_eq]
            have hall : ([l5U, l5T1, l5T2, l5PowE, l5ExtN, l5ExtCap, l5Wtot, l5P, l5A]).all
                (fun x => decide (x ∉ wr (l5ExtOne isRight 0))) = true := by
              cases isRight <;> decide +kernel
            exact of_decide_eq_true (List.all_eq_true.mp hall r hr)
          refine ⟨ρ', c', hst, hc',
            by rw [hfr' l5U (hnot_wr l5U (by simp))]; simp [ρ0, rUρ],
            by rw [hfr' l5T1 (hnot_wr l5T1 (by simp))]; simp [ρ0, rT1ρ],
            by rw [hfr' l5T2 (hnot_wr l5T2 (by simp))]; simp [ρ0, rT2ρ],
            by rw [hfr' l5PowE (hnot_wr l5PowE (by simp))]; simp [ρ0, rPEρ],
            by rw [hfr' l5ExtN (hnot_wr l5ExtN (by simp))]; simp [ρ0, rENρ],
            by rw [hfr' l5ExtCap (hnot_wr l5ExtCap (by simp))]; simp [ρ0, rECρ],
            by rw [hfr' l5Wtot (hnot_wr l5Wtot (by simp))]; simp [ρ0, rWρ],
            by rw [hfr' l5P (hnot_wr l5P (by simp))]; simp [ρ0, rPρ],
            by rw [hfr' l5A (hnot_wr l5A (by simp))]; simp [ρ0, rAρ], ?_,
            fun arr h1 h2 => by rw [ha' arr h1 h2]; exact haρ arr h1 h2, by rw [hp']; exact hpρ⟩
          intro idx hidx
          rcases Nat.lt_succ_iff_lt_or_eq.mp (show idx < (u * 2 ^ eLen + b) + 1 by omega) with hlt | heq
          · rw [hvo' idx hlt.ne, hko' idx hlt.ne]; exact hprρ idx hlt
          · subst heq; exact ⟨hv', hk'⟩)
      have rPE0 : τ0.reg l5PowE = 2 ^ eLen := by simp [τ0, rPEt]
      rw [rPE0] at hrin hcin hIin
      refine ⟨τb.set l5V (2 ^ eLen), cb, hrin, hcin,
        by simp [hIin.2.1], by simp [hIin.2.2.1], by simp [hIin.2.2.2.1], by simp [hIin.2.2.2.2.1],
        by simp [hIin.2.2.2.2.2.1], by simp [hIin.2.2.2.2.2.2.1], by simp [hIin.2.2.2.2.2.2.2.1],
        by simp [hIin.2.2.2.2.2.2.2.2.1], ?_, hIin.2.2.2.2.2.2.2.2.2.2.1, hIin.2.2.2.2.2.2.2.2.2.2.2⟩
      intro idx hidx
      have hidx' : idx < u * 2 ^ eLen + 2 ^ eLen := by
        have : (u + 1) * 2 ^ eLen = u * 2 ^ eLen + 2 ^ eLen := by ring
        omega
      exact hIin.2.2.2.2.2.2.2.2.2.1 idx hidx')
  have rT0_3 : σ3.reg l5T0 = LSum.length := by simp [σ3, σ2, σ1, hrT0]
  rw [rT0_3] at hrep4 hc4 hI4
  set τ5 := τ4.set l5U LSum.length
  set τ6 := τ5.set oN extN
  have e5 : den E (.asg oN (.r l5ExtN)) τ5 = (.ok τ6, 2) :=
    al_asg rfl (by simp [ev, τ5, hI4.2.2.2.1, Nat.mod_eq_of_lt (by omega : extN < 2 ^ E.w)])
  set rawL := l5ExtKeysRaw isRight W P a eStart eLen c LSum
  have hrawL_len : rawL.length = extN := by simp [rawL, l5ExtKeysRaw, extN]
  have hArrRaw : ArrL aL5ExtKey rawL τ6 := by
    intro idx hidx
    rw [hrawL_len] at hidx
    simp only [rawL, l5ExtKeysRaw, List.getElem_map, List.getElem_range]
    exact (hI4.2.2.2.2.2.2.2.2.1 idx hidx).2
  have hrawL_nd : rawL.Nodup := by
    rw [List.nodup_iff_injective_getElem]
    intro i j hij
    have hi : i.val < extN := by rw [← hrawL_len]; exact i.isLt
    have hj : j.val < extN := by rw [← hrawL_len]; exact j.isLt
    simp only [rawL, l5ExtKeysRaw, List.getElem_map, List.getElem_range] at hij
    have hmod := congrArg (· % extCap) hij
    simp only [extCap, extN, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega : i.val < extN + 1),
      Nat.mod_eq_of_lt (by omega : j.val < extN + 1)] at hmod
    exact Fin.ext hmod
  obtain ⟨τ7, c7, hs7, hc7, ⟨K, hArrK, hKperm, hKsort⟩, hfr7, ha7, hp7⟩ :=
    sort_den (E := E) aL5ExtKey aL5Tmp rawL τ6 (by decide) hA hw (by rwa [hrawL_len]) hArrRaw
      (by simp [τ6, hrawL_len])
  have hall : den E (l5ExtC isRight aSum) σ = (.ok τ7, _) :=
    den_seq e1 (den_seq e2 (den_seq e3 (den_seq hrep4 (den_seq e5 hs7))))
  have hfr7_l5 : ∀ y, oX < y → τ7.reg y = τ6.reg y := fun y hy => hfr7 y (Or.inr hy)
  refine ⟨τ7, _, K, hall, ?_,
    by rw [hfr7_l5 l5PowE (by decide)]; simp [τ6, τ5, hI4.2.2.1],
    by rw [hfr7_l5 l5ExtN (by decide)]; simp [τ6, τ5, hI4.2.2.2.1],
    by rw [hfr7_l5 l5ExtCap (by decide)]; simp [τ6, τ5, hI4.2.2.2.2.1],
    hArrK, hKperm, hKsort, hKperm.nodup_iff.mpr hrawL_nd,
    fun idx hidx => by rw [ha7 aL5ExtVal (by decide) (by decide)]; exact (hI4.2.2.2.2.2.2.2.2.1 idx hidx).1,
    fun y hy => den_frame (E := E) (l5ExtC isRight aSum) σ τ7 (by rw [hall]) y hy,
    fun arr h1 h2 h3 => by rw [ha7 arr h2 h3]; exact hI4.2.2.2.2.2.2.2.2.2.1 arr h1 h2,
    by rw [hp7]; exact hI4.2.2.2.2.2.2.2.2.2.2⟩
  rw [hrawL_len] at hc7
  have hmul : LSum.length * (2 ^ eLen * (26 * eLen + 50) + 3 + 3) =
      extN * (26 * eLen + 50) + 6 * LSum.length := by simp only [extN]; ring
  have h6 : 6 * LSum.length ≤ 6 * extN := Nat.mul_le_mul_left 6 hL_le
  have hmul2 : extN * (26 * eLen + 50) + 6 * extN ≤ extN * (26 * eLen + 56) := by
    have : extN * (26 * eLen + 56) = extN * (26 * eLen + 50) + 6 * extN := by ring
    omega
  omega

/-- Factored single-step body of `l5EmitRangeC` (prevents heartbeat bloat inside `rep_inv`). -/
private theorem l5EmitStep_den (isRight : Bool) (aOutKey aOutDat rLen rLo : ℕ)
    (W Tgt eStart eLen baseM m lo t kVal curLen curTot cap xPos sigW : ℕ)
    (c : ℕ → ℕ) (LSum csX : List ℕ) (curAcc : List (ℕ × ℕ)) (ρ0 : St)
    (hOut : (aOutKey = aL5RLKey ∧ aOutDat = aL5RLDat) ∨ (aOutKey = aL5RRKey ∧ aOutDat = aL5RRDat))
    (hrLen : rLen = l5LenL ∨ rLen = l5LenR) (hrLoEq : rLo = l5Lo1 ∨ rLo = l5Lo2)
    (hA : 1 ≤ E.A) (hw : 1 ≤ E.w) (hmw : m < E.w)
    (hp_lt : lo + t < LSum.length * 2 ^ eLen)
    (heIdx_lt : kVal % (LSum.length * 2 ^ eLen + 1) < LSum.length * 2 ^ eLen)
    (hCurLe : curAcc.length = curLen) (hLenTot : curLen ≤ curTot) (hTotCap : curTot + 1 ≤ cap)
    (hAcap : E.A * (cap + 1) ≤ 2 ^ (E.w - 1))
    (hAext : E.A * (LSum.length * 2 ^ eLen + 1) ≤ 2 ^ (E.w - 1))
    (hKeyW : Tgt + 5 * W < 2 ^ E.w)
    (hDatW : (LSum.length * 2 ^ eLen + 1) * 2 ^ m * 2 ^ m * 2 ^ m < 2 ^ E.w)
    (hRawLe : ∀ u < LSum.length, ∀ bMask < 2 ^ eLen, LSum.getD u 0 + blkMaskSum c eStart eLen bMask ≤ W)
    (hIntLe : sideIntVal isRight W Tgt baseM m c csX xPos sigW ≤ Tgt + 4 * W)
    (hxM_lt : sideXMask csX xPos < 2 ^ m) (hS_lt : sigW / 2 ^ m < 2 ^ m) (hP_lt : sigW % 2 ^ m < 2 ^ m)
    (rLoρ : ρ0.reg rLo = lo) (rIρ : ρ0.reg l5I = t)
    (rECρ : ρ0.reg l5ExtCap = LSum.length * 2 ^ eLen + 1) (rPMρ : ρ0.reg l5PowM = 2 ^ m)
    (r3ρ : ρ0.reg l5J3 = sideIntVal isRight W Tgt baseM m c csX xPos sigW)
    (r4ρ : ρ0.reg l5J4 = sideXMask csX xPos) (r5ρ : ρ0.reg l5J5 = sigW / 2 ^ m) (r6ρ : ρ0.reg l5J6 = sigW % 2 ^ m)
    (rLρ : ρ0.reg rLen = curLen) (rTotρ : ρ0.reg l5Tot = curTot)
    (hK_p : ρ0.arr aL5ExtKey (lo + t) = kVal)
    (hV_g : ρ0.arr aL5ExtVal (kVal % (LSum.length * 2 ^ eLen + 1)) =
      l5ExtValFn isRight W eStart eLen c LSum (kVal % (LSum.length * 2 ^ eLen + 1)))
    (hOK : ArrL aOutKey (curAcc.map Prod.fst) ρ0) (hOD : ArrL aOutDat (curAcc.map Prod.snd) ρ0) :
    let extCap := LSum.length * 2 ^ eLen + 1
    let emRec := sidePackRec isRight W Tgt eStart eLen baseM m extCap c LSum csX xPos sigW kVal
    ∃ ρ' c', den E (.seq (.asg l5E (.bin .add (.r rLo) (.r l5I)))
      (.seq (.asg l5G (.bin .rem (.ld aL5ExtKey (.r l5E)) (.r l5ExtCap)))
      (.seq (.asg l5H (.bin .add (.ld aL5ExtVal (.r l5G)) (.r l5J3)))
      (.seq (.asg l5Q (.bin .add
              (.bin .mul (.bin .add (.bin .mul (.bin .add (.bin .mul (.r l5G) (.r l5PowM)) (.r l5J4))
                (.r l5PowM)) (.r l5J5)) (.r l5PowM)) (.r l5J6)))
      (.seq (.sto aOutKey (.r rLen) (.r l5H))
      (.seq (.sto aOutDat (.r rLen) (.r l5Q))
      (.seq (.asg rLen (.bin .add (.r rLen) (.k 1)))
            (.asg l5Tot (.bin .add (.r l5Tot) (.k 1)))))))))) ρ0 = (.ok ρ', c') ∧
      c' ≤ 57 ∧
      ρ'.reg rLo = lo ∧ ρ'.reg l5ExtCap = extCap ∧ ρ'.reg l5PowM = 2 ^ m ∧
      ρ'.reg l5J3 = sideIntVal isRight W Tgt baseM m c csX xPos sigW ∧
      ρ'.reg l5J4 = sideXMask csX xPos ∧ ρ'.reg l5J5 = sigW / 2 ^ m ∧ ρ'.reg l5J6 = sigW % 2 ^ m ∧
      ρ'.reg rLen = curLen + 1 ∧ ρ'.reg l5Tot = curTot + 1 ∧
      ArrL aOutKey ((curAcc ++ [emRec]).map Prod.fst) ρ' ∧ ArrL aOutDat ((curAcc ++ [emRec]).map Prod.snd) ρ' ∧
      (∀ arr, arr ≠ aOutKey → arr ≠ aOutDat → ρ'.arr arr = ρ0.arr arr) ∧ ρ'.pos = ρ0.pos := by
  intro extCap emRec
  set extN := LSum.length * 2 ^ eLen
  set extIdx := kVal % extCap
  set extVal := l5ExtValFn isRight W eStart eLen c LSum extIdx
  set intVal := sideIntVal isRight W Tgt baseM m c csX xPos sigW
  set xMask := sideXMask csX xPos
  set Sm := sigW / 2 ^ m
  set Pm := sigW % 2 ^ m
  set B := 2 ^ m
  have h1w : 1 < 2 ^ E.w := lt_of_lt_of_le (by norm_num) (Nat.pow_le_pow_right (by norm_num) hw)
  have hB_pos : 0 < B := Nat.two_pow_pos m
  have hB_lt : B < 2 ^ E.w := Nat.pow_lt_pow_right (by norm_num) hmw
  have hCap_w : cap < 2 ^ E.w := by
    have : cap + 1 ≤ 2 ^ (E.w - 1) := le_trans (Nat.le_mul_of_pos_left _ hA) hAcap
    have : 2 ^ (E.w - 1) < 2 ^ E.w := Nat.pow_lt_pow_right (by norm_num) (by omega)
    omega
  have hExtCap_w : extCap < 2 ^ E.w := by
    have : extCap ≤ 2 ^ (E.w - 1) := le_trans (Nat.le_mul_of_pos_left _ hA) hAext
    have : 2 ^ (E.w - 1) < 2 ^ E.w := Nat.pow_lt_pow_right (by norm_num) (by omega)
    omega
  have hOut_ne : aOutKey ≠ aOutDat := by rcases hOut with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  have hrLen_ne : rLen ≠ l5Tot ∧ rLen ≠ l5E ∧ rLen ≠ l5G ∧ rLen ≠ l5H ∧ rLen ≠ l5Q ∧
      rLen ≠ l5ExtCap ∧ rLen ≠ l5PowM ∧ rLen ≠ l5J3 ∧ rLen ≠ l5J4 ∧ rLen ≠ l5J5 ∧ rLen ≠ l5J6 ∧ rLen ≠ rLo := by
    rcases hrLen with rfl | rfl <;> rcases hrLoEq with rfl | rfl <;>
      refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
        by decide, by decide, by decide, by decide⟩
  have hrLo_ne : rLo ≠ l5E ∧ rLo ≠ l5G ∧ rLo ≠ l5H ∧ rLo ≠ l5Q ∧ rLo ≠ l5Tot := by
    rcases hrLoEq with rfl | rfl <;> refine ⟨by decide, by decide, by decide, by decide, by decide⟩
  have heVal_le : extVal ≤ W := by
    unfold extVal l5ExtValFn; dsimp only
    have hu : extIdx / 2 ^ eLen < LSum.length := Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact heIdx_lt)
    have hb : extIdx % 2 ^ eLen < 2 ^ eLen := Nat.mod_lt _ (Nat.two_pow_pos eLen)
    have hraw := hRawLe _ hu _ hb
    split_ifs <;> omega
  have hkey_lt : extVal + intVal < 2 ^ E.w := by omega
  set q1 := extIdx * B + xMask
  set q2 := q1 * B + Sm
  set q3 := q2 * B + Pm
  have hq1_lt : q1 < extCap * B := by
    have h1 : (extIdx + 1) * B ≤ extCap * B := Nat.mul_le_mul_right B (by omega)
    have h2 : (extIdx + 1) * B = extIdx * B + B := by ring
    omega
  have hq2_lt : q2 < extCap * B * B := by
    have h1 : (q1 + 1) * B ≤ (extCap * B) * B := Nat.mul_le_mul_right B hq1_lt
    have h2 : (q1 + 1) * B = q1 * B + B := by ring
    omega
  have hq3_lt : q3 < extCap * B * B * B := by
    have h1 : (q2 + 1) * B ≤ (extCap * B * B) * B := Nat.mul_le_mul_right B hq2_lt
    have h2 : (q2 + 1) * B = q2 * B + B := by ring
    omega
  have hq3_w : q3 < 2 ^ E.w := lt_trans hq3_lt hDatW
  have hq2_w : q2 < 2 ^ E.w := lt_of_le_of_lt (le_trans (Nat.le_mul_of_pos_right q2 hB_pos) (by omega)) hq3_w
  have hq1_w : q1 < 2 ^ E.w := lt_of_le_of_lt (le_trans (Nat.le_mul_of_pos_right q1 hB_pos) (by omega)) hq2_w
  have hsf_p : E.A * (lo + t + 1) ≤ 2 ^ (E.w - 1) := le_trans (Nat.mul_le_mul_left _ (by omega)) hAext
  have hsf_g : E.A * (extIdx + 1) ≤ 2 ^ (E.w - 1) := le_trans (Nat.mul_le_mul_left _ (by omega)) hAext
  have hsf_out : E.A * (curLen + 1) ≤ 2 ^ (E.w - 1) := le_trans (Nat.mul_le_mul_left _ (by omega)) hAcap
  set ρ1 := ρ0.set l5E (lo + t)
  have p1 : den E (.asg l5E (.bin .add (.r rLo) (.r l5I))) ρ0 = (.ok ρ1, 4) := by
    simpa [ecost, cc] using al_asg (E := E) (σ := ρ0) (x := l5E) (e := .bin .add (.r rLo) (.r l5I))
      (v := lo + t) rfl (by
        simp only [ev, rLoρ, rIρ, Nat.mod_eq_of_lt (by omega : lo < 2 ^ E.w), Nat.mod_eq_of_lt (by omega : t < 2 ^ E.w)]
        rw [opv_add (by omega), Nat.mod_eq_of_lt (by omega)])
  set ρ2 := ρ1.set l5G extIdx
  have p2 : den E (.asg l5G (.bin .rem (.ld aL5ExtKey (.r l5E)) (.r l5ExtCap))) ρ1 = (.ok ρ2, 7) := by
    have eE1 : ev E ρ1 (.r l5E) = lo + t := by simp [ev, ρ1, Nat.mod_eq_of_lt (by omega : lo + t < 2 ^ E.w)]
    have eC1 : ev E ρ1 (.r l5ExtCap) = extCap := by simp [ev, ρ1, rECρ, Nat.mod_eq_of_lt hExtCap_w, extCap, extN]
    have eRem : ev E ρ1 (.bin .rem (.ld aL5ExtKey (.r l5E)) (.r l5ExtCap)) = extIdx := by
      show opv E.w .rem (ρ1.arr aL5ExtKey (ev E ρ1 (.r l5E))) (ev E ρ1 (.r l5ExtCap)) = extIdx
      rw [eE1, eC1, show ρ1.arr aL5ExtKey = ρ0.arr aL5ExtKey from rfl, hK_p]; rfl
    simp only [den, sf, eE1, hsf_p, decide_true, Bool.and_self, ↓reduceIte, eRem,
      Nat.mod_eq_of_lt (by omega : extIdx < 2 ^ E.w), ecost, ρ2]
  set ρ3 := ρ2.set l5H (extVal + intVal)
  have p3 : den E (.asg l5H (.bin .add (.ld aL5ExtVal (.r l5G)) (.r l5J3))) ρ2 = (.ok ρ3, 7) := by
    have eG2 : ev E ρ2 (.r l5G) = extIdx := by simp [ev, ρ2, Nat.mod_eq_of_lt (by omega : extIdx < 2 ^ E.w)]
    have e3_2 : ev E ρ2 (.r l5J3) = intVal := by simp [ev, ρ2, ρ1, r3ρ, Nat.mod_eq_of_lt (by omega : intVal < 2 ^ E.w)]
    have eAdd : ev E ρ2 (.bin .add (.ld aL5ExtVal (.r l5G)) (.r l5J3)) = extVal + intVal := by
      show opv E.w .add (ρ2.arr aL5ExtVal (ev E ρ2 (.r l5G))) (ev E ρ2 (.r l5J3)) = _
      rw [eG2, e3_2, show ρ2.arr aL5ExtVal = ρ0.arr aL5ExtVal from rfl, hV_g, opv_add hkey_lt]
    simp only [den, sf, eG2, hsf_g, decide_true, Bool.and_self, ↓reduceIte, eAdd,
      Nat.mod_eq_of_lt hkey_lt, ecost, ρ3]
  set ρ4 := ρ3.set l5Q q3
  have p4 : den E (.asg l5Q (.bin .add
        (.bin .mul (.bin .add (.bin .mul (.bin .add (.bin .mul (.r l5G) (.r l5PowM)) (.r l5J4))
          (.r l5PowM)) (.r l5J5)) (.r l5PowM)) (.r l5J6))) ρ3 = (.ok ρ4, 14) := by
    have rG3 : ρ3.reg l5G = extIdx := by simp [ρ3, ρ2]
    have rP3 : ρ3.reg l5PowM = B := by simp [ρ3, ρ2, ρ1, rPMρ]
    have r4_3 : ρ3.reg l5J4 = xMask := by simp [ρ3, ρ2, ρ1, r4ρ]
    have r5_3 : ρ3.reg l5J5 = Sm := by simp [ρ3, ρ2, ρ1, r5ρ]
    have r6_3 : ρ3.reg l5J6 = Pm := by simp [ρ3, ρ2, ρ1, r6ρ]
    simpa [ecost, cc] using al_asg (E := E) (σ := ρ3) (x := l5Q)
      (e := .bin .add (.bin .mul (.bin .add (.bin .mul (.bin .add (.bin .mul (.r l5G) (.r l5PowM)) (.r l5J4))
        (.r l5PowM)) (.r l5J5)) (.r l5PowM)) (.r l5J6)) (v := q3) rfl (by
        simp only [ev, rG3, rP3, r4_3, r5_3, r6_3, Nat.mod_eq_of_lt (by omega : extIdx < 2 ^ E.w), Nat.mod_eq_of_lt hB_lt,
          Nat.mod_eq_of_lt (lt_trans hxM_lt hB_lt), Nat.mod_eq_of_lt (lt_trans hS_lt hB_lt),
          Nat.mod_eq_of_lt (lt_trans hP_lt hB_lt)]
        rw [opv_mul (x := extIdx) (y := B) (by omega), opv_add (x := extIdx * B) (y := xMask) hq1_w,
            opv_mul (x := q1) (y := B) (by omega), opv_add (x := q1 * B) (y := Sm) hq2_w,
            opv_mul (x := q2) (y := B) (by omega), opv_add (x := q2 * B) (y := Pm) hq3_w,
            Nat.mod_eq_of_lt hq3_w])
  have rLen4 : ρ4.reg rLen = curLen := by
    simp [ρ4, ρ3, ρ2, ρ1, hrLen_ne.2.1, hrLen_ne.2.2.1, hrLen_ne.2.2.2.1, hrLen_ne.2.2.2.2.1, rLρ]
  set ρ5 := ρ4.setA aOutKey curLen (extVal + intVal)
  have p5 : den E (.sto aOutKey (.r rLen) (.r l5H)) ρ4 = (.ok ρ5, 5) := by
    have eL4 : ev E ρ4 (.r rLen) = curLen := by simp [ev, rLen4, Nat.mod_eq_of_lt (by omega : curLen < 2 ^ E.w)]
    have eH4 : ev E ρ4 (.r l5H) = extVal + intVal := by simp [ev, ρ4, ρ3, Nat.mod_eq_of_lt hkey_lt]
    simp only [den, sf, eL4, eH4, hsf_out, decide_true, Bool.and_self, ↓reduceIte, ecost, ρ5]
  set ρ6 := ρ5.setA aOutDat curLen q3
  have p6 : den E (.sto aOutDat (.r rLen) (.r l5Q)) ρ5 = (.ok ρ6, 5) := by
    have eL5 : ev E ρ5 (.r rLen) = curLen := by simp [ev, ρ5, rLen4, Nat.mod_eq_of_lt (by omega : curLen < 2 ^ E.w)]
    have eQ5 : ev E ρ5 (.r l5Q) = q3 := by simp [ev, ρ5, ρ4, Nat.mod_eq_of_lt hq3_w]
    simp only [den, sf, eL5, eQ5, hsf_out, decide_true, Bool.and_self, ↓reduceIte, ecost, ρ6]
  set ρ7 := ρ6.set rLen (curLen + 1)
  have p7 : den E (.asg rLen (.bin .add (.r rLen) (.k 1))) ρ6 = (.ok ρ7, 6) := by
    simpa [ecost, cc] using al_asg (E := E) (σ := ρ6) (x := rLen) (e := .bin .add (.r rLen) (.k 1))
      (v := curLen + 1) rfl (by
        simp only [ev, ρ6, ρ5, St.setA_reg, rLen4, Nat.mod_eq_of_lt (by omega : curLen < 2 ^ E.w), Nat.mod_eq_of_lt h1w]
        rw [opv_add (x := curLen) (y := 1) (by omega), Nat.mod_eq_of_lt (by omega)])
  set ρ8 := ρ7.set l5Tot (curTot + 1)
  have p8 : den E (.asg l5Tot (.bin .add (.r l5Tot) (.k 1))) ρ7 = (.ok ρ8, 6) := by
    have rTot7 : ρ7.reg l5Tot = curTot := by simp [ρ7, hrLen_ne.1.symm, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, rTotρ]
    simpa [ecost, cc] using al_asg (E := E) (σ := ρ7) (x := l5Tot) (e := .bin .add (.r l5Tot) (.k 1))
      (v := curTot + 1) rfl (by
        simp only [ev, rTot7, Nat.mod_eq_of_lt (by omega : curTot < 2 ^ E.w), Nat.mod_eq_of_lt h1w]
        rw [opv_add (x := curTot) (y := 1) (by omega), Nat.mod_eq_of_lt (by omega)])
  have hrec_eq : emRec = (extVal + intVal, q3) := rfl
  refine ⟨ρ8, _, den_seq p1 (den_seq p2 (den_seq p3 (den_seq p4 (den_seq p5 (den_seq p6 (den_seq p7 p8)))))),
    by omega,
    by simp [ρ8, hrLo_ne.2.2.2.2, ρ7, hrLen_ne.2.2.2.2.2.2.2.2.2.2.2.symm, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1,
             hrLo_ne.1, hrLo_ne.2.1, hrLo_ne.2.2.1, hrLo_ne.2.2.2.1, rLoρ],
    by simp [ρ8, ρ7, hrLen_ne.2.2.2.2.2.1.symm, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, rECρ, extCap, extN],
    by simp [ρ8, ρ7, hrLen_ne.2.2.2.2.2.2.1.symm, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, rPMρ],
    by simp [ρ8, ρ7, hrLen_ne.2.2.2.2.2.2.2.1.symm, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, r3ρ],
    by simp [ρ8, ρ7, hrLen_ne.2.2.2.2.2.2.2.2.1.symm, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, r4ρ],
    by simp [ρ8, ρ7, hrLen_ne.2.2.2.2.2.2.2.2.2.1.symm, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, r5ρ],
    by simp [ρ8, ρ7, hrLen_ne.2.2.2.2.2.2.2.2.2.2.1.symm, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, r6ρ],
    by simp [ρ8, hrLen_ne.1, ρ7], by simp [ρ8], ?_, ?_,
    fun arr h1 h2 => by
      rw [show ρ8.arr arr = ρ6.arr arr from rfl, l5_setA_arr_ne _ _ _ h2, l5_setA_arr_ne _ _ _ h1]; rfl, rfl⟩
  · rw [hrec_eq, List.map_append, List.map_cons, List.map_nil]
    have hOK4 : ArrL aOutKey (curAcc.map Prod.fst) ρ4 := hOK
    have hA5 : ArrL aOutKey ((curAcc.map Prod.fst) ++ [extVal + intVal]) ρ5 := by
      have := ArrL.push hOK4 (extVal + intVal)
      rwa [List.length_map, hCurLe] at this
    intro idx hidx
    rw [show ρ8.arr aOutKey = ρ6.arr aOutKey from rfl, l5_setA_arr_ne _ _ _ hOut_ne]; exact hA5 idx hidx
  · rw [hrec_eq, List.map_append, List.map_cons, List.map_nil]
    have hOD5 : ArrL aOutDat (curAcc.map Prod.snd) ρ5 := fun idx hidx => by
      rw [l5_setA_arr_ne _ _ _ hOut_ne.symm]; exact hOD idx hidx
    have hA6 : ArrL aOutDat ((curAcc.map Prod.snd) ++ [q3]) ρ6 := by
      have := ArrL.push hOD5 q3; rwa [List.length_map, hCurLe] at this
    exact ArrL.set (ArrL.set hA6 _ _) _ _

/-- Factored emitted-range loop `l5EmitRangeC`: appends records for `p ∈ [lo, hi)` of `K` into
`(aOutKey, aOutDat)` starting at `acc.length`, advancing `rLen` and `l5Tot` by `hi - lo`. -/
private theorem l5EmitRangeC_den (isRight : Bool) (aOutKey aOutDat rLen rLo rHi : ℕ)
    (W Tgt eStart eLen baseM m lo hi tot cap xPos sigW : ℕ)
    (c : ℕ → ℕ) (LSum csX K : List ℕ) (acc : List (ℕ × ℕ)) (σ : St)
    (hOut : (aOutKey = aL5RLKey ∧ aOutDat = aL5RLDat) ∨ (aOutKey = aL5RRKey ∧ aOutDat = aL5RRDat))
    (hrLen : rLen = l5LenL ∨ rLen = l5LenR)
    (hLoHi : (rLo = l5Lo1 ∧ rHi = l5Hi1) ∨ (rLo = l5Lo2 ∧ rHi = l5Hi2))
    (hA : 1 ≤ E.A) (hw : 1 ≤ E.w) (hmw : m < E.w)
    (hlo_hi : lo ≤ hi) (hhi_K : hi ≤ K.length) (hKlen : K.length = LSum.length * 2 ^ eLen)
    (hKmod : ∀ k ∈ K, k % (LSum.length * 2 ^ eLen + 1) < LSum.length * 2 ^ eLen)
    (hAccLe : acc.length ≤ tot) (hTotCap : tot + (hi - lo) ≤ cap)
    (hAcap : E.A * (cap + 1) ≤ 2 ^ (E.w - 1))
    (hAext : E.A * (LSum.length * 2 ^ eLen + 1) ≤ 2 ^ (E.w - 1))
    (hKeyW : Tgt + 5 * W < 2 ^ E.w)
    (hDatW : (LSum.length * 2 ^ eLen + 1) * 2 ^ m * 2 ^ m * 2 ^ m < 2 ^ E.w)
    (hRawLe : ∀ u < LSum.length, ∀ bMask < 2 ^ eLen, LSum.getD u 0 + blkMaskSum c eStart eLen bMask ≤ W)
    (hIntLe : sideIntVal isRight W Tgt baseM m c csX xPos sigW ≤ Tgt + 4 * W)
    (hxM_lt : sideXMask csX xPos < 2 ^ m)
    (hS_lt : sigW / 2 ^ m < 2 ^ m) (hP_lt : sigW % 2 ^ m < 2 ^ m)
    (hrLo : σ.reg rLo = lo) (hrHi : σ.reg rHi = hi)
    (hrCap : σ.reg l5ExtCap = LSum.length * 2 ^ eLen + 1) (hrPowM : σ.reg l5PowM = 2 ^ m)
    (hrJ3 : σ.reg l5J3 = sideIntVal isRight W Tgt baseM m c csX xPos sigW)
    (hrJ4 : σ.reg l5J4 = sideXMask csX xPos)
    (hrJ5 : σ.reg l5J5 = sigW / 2 ^ m) (hrJ6 : σ.reg l5J6 = sigW % 2 ^ m)
    (hrL : σ.reg rLen = acc.length) (hrTot : σ.reg l5Tot = tot)
    (hArrK : ArrL aL5ExtKey K σ)
    (hArrV : ∀ idx < LSum.length * 2 ^ eLen, σ.arr aL5ExtVal idx = l5ExtValFn isRight W eStart eLen c LSum idx)
    (hOutK : ArrL aOutKey (acc.map Prod.fst) σ) (hOutD : ArrL aOutDat (acc.map Prod.snd) σ) :
    let extCap := LSum.length * 2 ^ eLen + 1
    let slice := (K.drop lo).take (hi - lo)
    let em := slice.map (sidePackRec isRight W Tgt eStart eLen baseM m extCap c LSum csX xPos sigW)
    ∃ τ c', den E (l5EmitRangeC aOutKey aOutDat rLen rLo rHi) σ = (.ok τ, c') ∧
      c' ≤ 60 * (hi - lo) + 12 ∧
      ArrL aOutKey ((acc ++ em).map Prod.fst) τ ∧ ArrL aOutDat ((acc ++ em).map Prod.snd) τ ∧
      τ.reg rLen = acc.length + (hi - lo) ∧ τ.reg l5Tot = tot + (hi - lo) ∧
      (∀ y, y ∉ wr (l5EmitRangeC aOutKey aOutDat rLen rLo rHi) → τ.reg y = σ.reg y) ∧
      (∀ arr, arr ≠ aOutKey → arr ≠ aOutDat → τ.arr arr = σ.arr arr) ∧ τ.pos = σ.pos := by
  intro extCap slice em
  have hExtCap_w : extCap < 2 ^ E.w := by
    have : extCap ≤ 2 ^ (E.w - 1) := le_trans (Nat.le_mul_of_pos_left _ hA) hAext
    have : 2 ^ (E.w - 1) < 2 ^ E.w := Nat.pow_lt_pow_right (by norm_num) (by omega)
    omega
  have hhi_w : hi < 2 ^ E.w := by omega
  have hlo_w : lo < 2 ^ E.w := by omega
  have hdiff_w : hi - lo < 2 ^ E.w := by omega
  have hOut_ne : aL5ExtKey ≠ aOutKey ∧ aL5ExtKey ≠ aOutDat ∧ aL5ExtVal ≠ aOutKey ∧ aL5ExtVal ≠ aOutDat := by
    rcases hOut with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> refine ⟨by decide, by decide, by decide, by decide⟩
  have hrLen_ne : rLen ≠ l5I ∧ rLen ≠ l5D := by rcases hrLen with rfl | rfl <;> refine ⟨by decide, by decide⟩
  have hrLo_neD : rLo ≠ l5D := by rcases hLoHi with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  have hrLoEq : rLo = l5Lo1 ∨ rLo = l5Lo2 := by rcases hLoHi with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact Or.inl rfl; exact Or.inr rfl]
  set σ1 := σ.set l5D (hi - lo)
  have e1 : den E (.asg l5D (.bin .sub (.r rHi) (.r rLo))) σ = (.ok σ1, 4) := by
    simpa [ecost, cc] using al_asg (E := E) (σ := σ) (x := l5D) (e := .bin .sub (.r rHi) (.r rLo))
      (v := hi - lo) rfl (by
        simp only [ev, hrHi, hrLo, Nat.mod_eq_of_lt hhi_w, Nat.mod_eq_of_lt hlo_w]
        rw [opv_sub hlo_hi hhi_w, Nat.mod_eq_of_lt hdiff_w])
  let emTake : ℕ → List (ℕ × ℕ) := fun t =>
    ((K.drop lo).take t).map (sidePackRec isRight W Tgt eStart eLen baseM m extCap c LSum csX xPos sigW)
  let I : ℕ → St → Prop := fun t τ =>
    τ.reg rLo = lo ∧ τ.reg l5ExtCap = extCap ∧ τ.reg l5PowM = 2 ^ m ∧
    τ.reg l5J3 = sideIntVal isRight W Tgt baseM m c csX xPos sigW ∧
    τ.reg l5J4 = sideXMask csX xPos ∧ τ.reg l5J5 = sigW / 2 ^ m ∧ τ.reg l5J6 = sigW % 2 ^ m ∧
    τ.reg rLen = acc.length + t ∧ τ.reg l5Tot = tot + t ∧
    ArrL aOutKey ((acc ++ emTake t).map Prod.fst) τ ∧ ArrL aOutDat ((acc ++ emTake t).map Prod.snd) τ ∧
    (∀ arr, arr ≠ aOutKey → arr ≠ aOutDat → τ.arr arr = σ.arr arr) ∧ τ.pos = σ.pos
  obtain ⟨τ, c2, hrep, hc2, hI⟩ := rep_inv (E := E)
    (s := .seq (.asg l5E (.bin .add (.r rLo) (.r l5I)))
      (.seq (.asg l5G (.bin .rem (.ld aL5ExtKey (.r l5E)) (.r l5ExtCap)))
      (.seq (.asg l5H (.bin .add (.ld aL5ExtVal (.r l5G)) (.r l5J3)))
      (.seq (.asg l5Q (.bin .add
              (.bin .mul (.bin .add (.bin .mul (.bin .add (.bin .mul (.r l5G) (.r l5PowM)) (.r l5J4))
                (.r l5PowM)) (.r l5J5)) (.r l5PowM)) (.r l5J6)))
      (.seq (.sto aOutKey (.r rLen) (.r l5H))
      (.seq (.sto aOutDat (.r rLen) (.r l5Q))
      (.seq (.asg rLen (.bin .add (.r rLen) (.k 1)))
            (.asg l5Tot (.bin .add (.r l5Tot) (.k 1))))))))))
    (c := l5I) (n := l5D) (σ := σ1) (by simp [σ1, hdiff_w]) 57 I
    ⟨by simp [σ1, hrLo_neD, hrLo], by simp [σ1, hrCap, extCap], by simp [σ1, hrPowM],
     by simp [σ1, hrJ3], by simp [σ1, hrJ4], by simp [σ1, hrJ5], by simp [σ1, hrJ6],
     by simp [σ1, hrLen_ne.2, hrL], by simp [σ1, hrTot],
     by simpa [emTake] using ArrL.set hOutK l5D (hi - lo),
     by simpa [emTake] using ArrL.set hOutD l5D (hi - lo), fun _ _ _ => rfl, rfl⟩
    (by
      intro t ht τ ⟨rLoτ, rECτ, rPMτ, r3τ, r4τ, r5τ, r6τ, rLτ, rTotτ, hOKτ, hODτ, haτ, hpτ⟩
      have ht_lt : t < hi - lo := by simp [σ1] at ht; exact ht
      have hp_lt : lo + t < K.length := by omega
      set kVal := K[lo + t]
      set ρ0 := τ.set l5I t
      have hlen_t : (acc ++ emTake t).length = acc.length + t := by
        simp only [emTake, List.length_append, List.length_map, List.length_take, List.length_drop]; omega
      have htake_succ : acc ++ emTake (t + 1) = (acc ++ emTake t) ++
          [sidePackRec isRight W Tgt eStart eLen baseM m extCap c LSum csX xPos sigW kVal] := by
        have hdrop : t < (K.drop lo).length := by rw [List.length_drop]; omega
        simp only [emTake]
        rw [List.take_succ_eq_append_getElem hdrop, List.map_append, List.map_cons, List.map_nil, List.append_assoc]
        congr 2; simp only [List.getElem_drop, kVal]
      obtain ⟨ρ', c', hst, hc', h1, h2, h3, h4, h5, h6, h7, h8, h9, hOK', hOD', ha', hp'⟩ :=
        l5EmitStep_den (E := E) isRight aOutKey aOutDat rLen rLo W Tgt eStart eLen baseM m lo t kVal
          (acc.length + t) (tot + t) cap xPos sigW c LSum csX (acc ++ emTake t) ρ0 hOut hrLen hrLoEq hA hw hmw
          (by omega) (hKmod kVal (List.getElem_mem hp_lt)) hlen_t (by omega) (by omega) hAcap hAext hKeyW hDatW
          hRawLe hIntLe hxM_lt hS_lt hP_lt (by rcases hrLoEq with rfl | rfl <;> simp [ρ0, rLoτ]) (by simp [ρ0])
          (by simp [ρ0, rECτ, extCap]) (by simp [ρ0, rPMτ]) (by simp [ρ0, r3τ]) (by simp [ρ0, r4τ])
          (by simp [ρ0, r5τ]) (by simp [ρ0, r6τ]) (by simp [ρ0, hrLen_ne.1, rLτ]) (by simp [ρ0, rTotτ])
          (by rw [show ρ0.arr aL5ExtKey = σ.arr aL5ExtKey from haτ aL5ExtKey hOut_ne.1 hOut_ne.2.1]; exact hArrK (lo + t) hp_lt)
          (by rw [show ρ0.arr aL5ExtVal = σ.arr aL5ExtVal from haτ aL5ExtVal hOut_ne.2.2.1 hOut_ne.2.2.2]; exact hArrV _ (hKmod kVal (List.getElem_mem hp_lt)))
          (ArrL.set hOKτ _ _) (ArrL.set hODτ _ _)
      refine ⟨ρ', c', hst, hc', h1, h2, h3, h4, h5, h6, h7, by omega, by omega,
        by rw [htake_succ]; exact hOK', by rw [htake_succ]; exact hOD',
        fun arr h1' h2' => by rw [ha' arr h1' h2']; exact haτ arr h1' h2', by rw [hp']; exact hpτ⟩)
  have rD1 : σ1.reg l5D = hi - lo := by simp [σ1]
  rw [rD1] at hrep hc2 hI
  have hall : den E (l5EmitRangeC aOutKey aOutDat rLen rLo rHi) σ = (.ok (τ.set l5I (hi - lo)), _) :=
    den_seq e1 hrep
  refine ⟨τ.set l5I (hi - lo), _, hall, by omega,
    ArrL.set hI.2.2.2.2.2.2.2.2.2.1 _ _, ArrL.set hI.2.2.2.2.2.2.2.2.2.2.1 _ _,
    by simp [hrLen_ne.1, hI.2.2.2.2.2.2.2.1], by simp [hI.2.2.2.2.2.2.2.2.1],
    fun y hy => den_frame (E := E) (l5EmitRangeC aOutKey aOutDat rLen rLo rHi) σ _ (by rw [hall]) y hy,
    hI.2.2.2.2.2.2.2.2.2.2.2.1, hI.2.2.2.2.2.2.2.2.2.2.2.2⟩

/-- Factored `l5SideXSumC` execution proof: computes `l5J4 = sideXMask csX xPos` and
`l5J8 = sideXSum c baseM csX xPos`. -/
private theorem l5SideXSumC_den (aCoordsX n m baseM xPos W : ℕ) (c : ℕ → ℕ) (csX : List ℕ) (σ : St)
    (hA : 1 ≤ E.A) (hw : 1 ≤ E.w) (hmw : m < E.w) (hbm : baseM + m ≤ n)
    (hnd : csX.Nodup) (hlt : ∀ d ∈ csX, d < m) (hxPos : xPos < 2 ^ csX.length)
    (hW_lt : W < 2 ^ E.w) (hSumW : (∑ j ∈ range n, c j) ≤ W)
    (hAn : E.A * (n + 1) ≤ 2 ^ (E.w - 1))
    (hrBase : σ.reg l5Base = baseM) (hrT3 : σ.reg l5T3 = csX.length) (hrJ0 : σ.reg l5J0 = xPos)
    (hArrX : ArrL aCoordsX csX σ) (hc : ∀ j < n, σ.arr aL5W j = c j) :
    ∃ τ c', den E (l5SideXSumC aCoordsX) σ = (.ok τ, c') ∧
      c' ≤ 42 * csX.length + 12 ∧
      τ.reg l5J4 = sideXMask csX xPos ∧ τ.reg l5J8 = sideXSum c baseM csX xPos ∧
      (∀ y, y ∉ wr (l5SideXSumC aCoordsX) → τ.reg y = σ.reg y) ∧
      τ.arr = σ.arr ∧ τ.pos = σ.pos := by
  have h1w : 1 < 2 ^ E.w := lt_of_lt_of_le (by norm_num) (Nat.pow_le_pow_right (by norm_num) hw)
  have h2m_lt : 2 ^ m < 2 ^ E.w := Nat.pow_lt_pow_right (by norm_num) hmw
  have hlen_le : csX.length ≤ m := by
    have h1 := List.toFinset_card_of_nodup hnd
    have hsub : csX.toFinset ⊆ range m := fun d hd => mem_range.mpr (hlt d (List.mem_toFinset.mp hd))
    have := card_le_card hsub; rw [card_range, h1] at this; exact this
  have hnw : n < 2 ^ E.w := by
    have : n + 1 ≤ 2 ^ (E.w - 1) := le_trans (Nat.le_mul_of_pos_left _ hA) hAn
    have : 2 ^ (E.w - 1) < 2 ^ E.w := Nat.pow_lt_pow_right (by norm_num) (by omega)
    omega
  have hxPos_w : xPos < 2 ^ E.w := lt_trans hxPos (lt_of_le_of_lt (Nat.pow_le_pow_right (by norm_num) hlen_le) h2m_lt)
  set σ1 := σ.set l5J4 0
  have e1 : den E (.asg l5J4 (.k 0)) σ = (.ok σ1, 2) := by simp [den, ev, sf, ecost, σ1]
  set σ2 := σ1.set l5J8 0
  have e2 : den E (.asg l5J8 (.k 0)) σ1 = (.ok σ2, 2) := by simp [den, ev, sf, ecost, σ2]
  set σ3 := σ2.set l5Y xPos
  have e3 : den E (.asg l5Y (.r l5J0)) σ2 = (.ok σ3, 2) :=
    al_asg rfl (by simp [ev, σ2, σ1, hrJ0, Nat.mod_eq_of_lt hxPos_w])
  let I : ℕ → St → Prop := fun t τ =>
    τ.reg l5Base = baseM ∧ τ.reg l5T3 = csX.length ∧
    τ.reg l5J4 = ∑ d ∈ (range t).filter (fun d => xPos.testBit d), 2 ^ (csX.getD d 0) ∧
    τ.reg l5J8 = ∑ d ∈ (range t).filter (fun d => xPos.testBit d), c (baseM + csX.getD d 0) ∧
    τ.reg l5Y = xPos >>> t ∧ τ.arr = σ.arr ∧ τ.pos = σ.pos
  obtain ⟨τ, c', hrep, hc', hI⟩ := rep_inv (E := E)
    (s := .seq (.ite (.k 0) (.bin .and (.r l5Y) (.k 1))
        (.seq (.asg l5C (.ld aCoordsX (.r l5I)))
        (.seq (.asg l5J4 (.bin .add (.r l5J4) (.bin .shl (.k 1) (.r l5C))))
              (.asg l5J8 (.bin .add (.r l5J8) (.ld aL5W (.bin .add (.r l5Base) (.r l5C))))))) .skip)
      (.asg l5Y (.bin .shr (.r l5Y) (.k 1))))
    (c := l5I) (n := l5T3) (σ := σ3) (by simp [σ3, σ2, σ1, hrT3]; omega) 39 I
    ⟨by simp [σ3, σ2, σ1, hrBase], by simp [σ3, σ2, σ1, hrT3], by simp [σ3, σ2, σ1],
     by simp [σ3, σ2], by simp [σ3], rfl, rfl⟩
    (by
      intro t ht ρ ⟨rBρ, rT3ρ, r4ρ, r8ρ, rYρ, haρ, hpρ⟩
      have ht_lt : t < csX.length := by simp [σ3, σ2, σ1, hrT3] at ht; exact ht
      set ρ0 := ρ.set l5I t
      have hY_lt : xPos >>> t < 2 ^ E.w := lt_of_le_of_lt (Nat.shiftRight_le xPos t) hxPos_w
      have eAnd : ev E ρ0 (.bin .and (.r l5Y) (.k 1)) = if xPos.testBit t then 1 else 0 := by
        simp only [ev, ρ0, St.set_reg, show l5Y ≠ l5I by decide, ↓reduceIte, rYρ,
          Nat.mod_eq_of_lt hY_lt, Nat.mod_eq_of_lt h1w, opv, l5_shr_and_one]
      have eNextY : ∀ ρ', ρ'.reg l5Y = xPos >>> t →
          den E (.asg l5Y (.bin .shr (.r l5Y) (.k 1))) ρ' = (.ok (ρ'.set l5Y (xPos >>> (t + 1))), 6) := by
        intro ρ' hY'
        simpa [ecost, cc] using al_asg (E := E) (σ := ρ') (x := l5Y)
          (e := .bin .shr (.r l5Y) (.k 1)) (v := xPos >>> (t + 1)) rfl (by
            simp only [ev, hY', Nat.mod_eq_of_lt hY_lt, Nat.mod_eq_of_lt h1w, opv]
            rw [Nat.shiftRight_add, Nat.mod_eq_of_lt (lt_of_le_of_lt (Nat.shiftRight_le _ _) hY_lt)])
      have h0 : ev E ρ0 (.k 0) = 0 := by simp [ev]
      by_cases htb : xPos.testBit t
      · set ct := csX[t]
        have hct_lt : ct < m := hlt ct (List.getElem_mem ht_lt)
        have hgetD_t : csX.getD t 0 = ct := List.getD_eq_getElem _ _ ht_lt
        have hinj : ∀ a ∈ (range (t + 1)).filter (fun d => xPos.testBit d),
            ∀ b ∈ (range (t + 1)).filter (fun d => xPos.testBit d),
            csX.getD a 0 = csX.getD b 0 → a = b := by
          intro a ha b hb heq
          have ha' : a < csX.length := by have := mem_range.mp (mem_filter.mp ha).1; omega
          have hb' : b < csX.length := by have := mem_range.mp (mem_filter.mp hb).1; omega
          rw [List.getD_eq_getElem _ _ ha', List.getD_eq_getElem _ _ hb'] at heq
          exact (List.Nodup.getElem_inj_iff hnd).mp heq
        have h4_add_lt : ρ0.reg l5J4 + 2 ^ ct < 2 ^ m := by
          have hsub : ((range (t + 1)).filter fun d => xPos.testBit d).image (fun d => csX.getD d 0) ⊆ range m := by
            intro x hx; obtain ⟨d, hd, rfl⟩ := mem_image.mp hx
            have hd' : d < csX.length := by have := mem_range.mp (mem_filter.mp hd).1; omega
            rw [List.getD_eq_getElem _ _ hd']; exact mem_range.mpr (hlt _ (List.getElem_mem hd'))
          have hsum_eq : ρ0.reg l5J4 + 2 ^ ct =
              ∑ x ∈ ((range (t + 1)).filter fun d => xPos.testBit d).image (fun d => csX.getD d 0), 2 ^ x := by
            rw [sum_image (fun a ha b hb h => hinj a ha b hb h), range_add_one, filter_insert, if_pos htb,
                sum_insert (by simp), hgetD_t, add_comm]
            simp [ρ0, r4ρ]
          rw [hsum_eq]; exact lt_of_le_of_lt (sum_le_sum_of_subset hsub) (sum_two_pow_lt m)
        have h8_add_le : ρ0.reg l5J8 + c (baseM + ct) ≤ W := by
          have hsub : ((range (t + 1)).filter fun d => xPos.testBit d).image (fun d => baseM + csX.getD d 0) ⊆ range n := by
            intro x hx; obtain ⟨d, hd, rfl⟩ := mem_image.mp hx
            have hd' : d < csX.length := by have := mem_range.mp (mem_filter.mp hd).1; omega
            rw [List.getD_eq_getElem _ _ hd']; have := hlt _ (List.getElem_mem hd'); exact mem_range.mpr (by omega)
          have hsum_eq : ρ0.reg l5J8 + c (baseM + ct) =
              ∑ x ∈ ((range (t + 1)).filter fun d => xPos.testBit d).image (fun d => baseM + csX.getD d 0), c x := by
            rw [sum_image (fun a ha b hb h => hinj a ha b hb (Nat.add_left_cancel h)),
                range_add_one, filter_insert, if_pos htb, sum_insert (by simp), hgetD_t, add_comm]
            simp [ρ0, r8ρ]
          rw [hsum_eq]; exact le_trans (sum_le_sum_of_subset hsub) hSumW
        have hsf_t : E.A * (t + 1) ≤ 2 ^ (E.w - 1) := le_trans (Nat.mul_le_mul_left _ (by omega)) hAn
        have hsf_bc : E.A * (baseM + ct + 1) ≤ 2 ^ (E.w - 1) := le_trans (Nat.mul_le_mul_left _ (by omega)) hAn
        have hX_t : ρ0.arr aCoordsX t = ct := by rw [show ρ0.arr = σ.arr from haρ]; exact hArrX t ht_lt
        have hW_bc : ρ0.arr aL5W (baseM + ct) = c (baseM + ct) := by rw [show ρ0.arr = σ.arr from haρ]; exact hc _ (by omega)
        set ρ1 := ρ0.set l5C ct
        have q1 : den E (.asg l5C (.ld aCoordsX (.r l5I))) ρ0 = (.ok ρ1, 5) := by
          simp only [den, sf, ev, ρ0, St.set_reg, ↓reduceIte, Nat.mod_eq_of_lt (by omega : t < 2 ^ E.w),
            hsf_t, decide_true, Bool.and_self, hX_t, Nat.mod_eq_of_lt (by omega : ct < 2 ^ E.w), ecost, ρ1]
        set ρ2 := ρ1.set l5J4 (ρ0.reg l5J4 + 2 ^ ct)
        have q2 : den E (.asg l5J4 (.bin .add (.r l5J4) (.bin .shl (.k 1) (.r l5C)))) ρ1 = (.ok ρ2, 8) := by
          have h2ct_w : 2 ^ ct < 2 ^ E.w := lt_trans (Nat.pow_lt_pow_right (by norm_num) hct_lt) h2m_lt
          have h4_w : ρ0.reg l5J4 < 2 ^ E.w := lt_trans (lt_of_le_of_lt (Nat.le_add_right _ _) h4_add_lt) h2m_lt
          have := al_asg (E := E) (σ := ρ1) (x := l5J4) (e := .bin .add (.r l5J4) (.bin .shl (.k 1) (.r l5C)))
            (v := ρ0.reg l5J4 + 2 ^ ct) rfl (by
              simp only [ev, ρ1, St.set_reg, show l5J4 ≠ l5C by decide, ↓reduceIte,
                Nat.mod_eq_of_lt h4_w, Nat.mod_eq_of_lt h1w,
                Nat.mod_eq_of_lt (by omega : ct < 2 ^ E.w), opv, Nat.shiftLeft_eq, one_mul,
                Nat.mod_eq_of_lt h2ct_w, Nat.mod_eq_of_lt (lt_trans h4_add_lt h2m_lt)])
          simpa [ecost, cc] using this
        set ρ3 := ρ2.set l5J8 (ρ0.reg l5J8 + c (baseM + ct))
        have q3 : den E (.asg l5J8 (.bin .add (.r l5J8) (.ld aL5W (.bin .add (.r l5Base) (.r l5C))))) ρ2 =
            (.ok ρ3, 9) := by
          have eIdx : ev E ρ2 (.bin .add (.r l5Base) (.r l5C)) = baseM + ct := by
            simp only [ev, ρ2, ρ1, ρ0, St.set_reg, show l5Base ≠ l5J4 by decide, show l5Base ≠ l5C by decide,
              show l5Base ≠ l5I by decide, show l5C ≠ l5J4 by decide, ↓reduceIte, rBρ,
              Nat.mod_eq_of_lt (by omega : baseM < 2 ^ E.w), Nat.mod_eq_of_lt (by omega : ct < 2 ^ E.w)]
            exact opv_add (by omega)
          have eAdd : ev E ρ2 (.bin .add (.r l5J8) (.ld aL5W (.bin .add (.r l5Base) (.r l5C)))) =
              ρ0.reg l5J8 + c (baseM + ct) := by
            show opv E.w .add (ρ2.reg l5J8 % 2 ^ E.w) (ρ2.arr aL5W (ev E ρ2 _)) = _
            rw [eIdx, show ρ2.arr aL5W = ρ0.arr aL5W from rfl, hW_bc,
                show ρ2.reg l5J8 = ρ0.reg l5J8 by simp [ρ2, ρ1],
                Nat.mod_eq_of_lt (lt_of_le_of_lt (by omega : ρ0.reg l5J8 ≤ W) hW_lt),
                opv_add (lt_of_le_of_lt h8_add_le hW_lt)]
          simp only [den, sf, eIdx, hsf_bc, decide_true, Bool.and_self, ↓reduceIte, eAdd,
            Nat.mod_eq_of_lt (lt_of_le_of_lt h8_add_le hW_lt), ecost, ρ3]
        have si := l5_den_ite_t (s2 := .skip) (rfl : sf E ρ0 (.k 0) = true)
          (rfl : sf E ρ0 (.bin .and (.r l5Y) (.k 1)) = true) (by rw [h0, eAnd, if_pos htb]; norm_num)
          (den_seq q1 (den_seq q2 q3))
        have sv := eNextY ρ3 (by simp [ρ3, ρ2, ρ1, ρ0, rYρ])
        refine ⟨ρ3.set l5Y (xPos >>> (t + 1)), _, den_seq si sv, by simp only [ecost]; simp [cc],
          by simp [ρ3, ρ2, ρ1, ρ0, rBρ], by simp [ρ3, ρ2, ρ1, ρ0, rT3ρ], ?_, ?_, by simp, haρ, hpρ⟩
        · rw [range_add_one, filter_insert, if_pos htb, sum_insert (by simp), hgetD_t]
          simp [ρ3, ρ2, ρ0, r4ρ]; ring
        · rw [range_add_one, filter_insert, if_pos htb, sum_insert (by simp), hgetD_t]
          simp [ρ3, ρ0, r8ρ]; ring
      · have si := l5_den_ite_f
          (s1 := .seq (.asg l5C (.ld aCoordsX (.r l5I)))
            (.seq (.asg l5J4 (.bin .add (.r l5J4) (.bin .shl (.k 1) (.r l5C))))
                  (.asg l5J8 (.bin .add (.r l5J8) (.ld aL5W (.bin .add (.r l5Base) (.r l5C)))))))
          (rfl : sf E ρ0 (.k 0) = true) (rfl : sf E ρ0 (.bin .and (.r l5Y) (.k 1)) = true)
          (by rw [h0, eAnd, if_neg htb]; exact Nat.lt_irrefl 0) (rfl : den E .skip ρ0 = (.ok ρ0, 0))
        have sv := eNextY ρ0 (by simp [ρ0, rYρ])
        refine ⟨ρ0.set l5Y (xPos >>> (t + 1)), _, den_seq si sv, by simp only [ecost]; simp [cc],
          by simp [ρ0, rBρ], by simp [ρ0, rT3ρ], ?_, ?_, by simp, haρ, hpρ⟩
        · rw [range_add_one, filter_insert, if_neg htb]; simp [ρ0, r4ρ]
        · rw [range_add_one, filter_insert, if_neg htb]; simp [ρ0, r8ρ])
  have rT3_3 : σ3.reg l5T3 = csX.length := by simp [σ3, σ2, σ1, hrT3]
  rw [rT3_3] at hrep hc' hI
  have hall : den E (l5SideXSumC aCoordsX) σ = (.ok (τ.set l5I csX.length), _) :=
    den_seq e1 (den_seq e2 (den_seq e3 hrep))
  refine ⟨τ.set l5I csX.length, _, hall, by omega,
    by simp [hI.2.2.1, sideXMask], by simp [hI.2.2.2.1, sideXSum],
    fun y hy => den_frame (E := E) (l5SideXSumC aCoordsX) σ _ (by rw [hall]) y hy,
    hI.2.2.2.2.2.1, hI.2.2.2.2.2.2⟩

/-- Factored inner `l5m` loop of `l5SideProbeC`: computes `l5J9 = sidePosSum` and `l5J10 = sideNegSum`. -/
private theorem l5SidePosNeg_den (n m baseM Sm Pm W : ℕ) (c : ℕ → ℕ) (σ : St)
    (hA : 1 ≤ E.A) (hw : 1 ≤ E.w) (hmw : m < E.w) (hbm : baseM + m ≤ n)
    (hSm : Sm < 2 ^ m) (hPm : Pm < 2 ^ m)
    (hW_lt : W < 2 ^ E.w) (hSumW : (∑ j ∈ range n, c j) ≤ W)
    (hAn : E.A * (n + 1) ≤ 2 ^ (E.w - 1))
    (rm : σ.reg l5m = m) (hrBase : σ.reg l5Base = baseM)
    (r9 : σ.reg l5J9 = 0) (r10 : σ.reg l5J10 = 0) (hrX : σ.reg l5X = Sm) (hrY : σ.reg l5Y = Pm)
    (hc : ∀ j < n, σ.arr aL5W j = c j) :
    ∃ τ c', den E (.rep l5I l5m
      (.seq (.ite (.k 0) (.bin .and (.r l5Y) (.k 1))
              (.asg l5J9 (.bin .add (.r l5J9) (.ld aL5W (.bin .add (.r l5Base) (.r l5I)))))
              (.ite (.k 0) (.bin .and (.r l5X) (.k 1))
                (.asg l5J10 (.bin .add (.r l5J10) (.ld aL5W (.bin .add (.r l5Base) (.r l5I)))))
                .skip))
      (.seq (.asg l5X (.bin .shr (.r l5X) (.k 1)))
            (.asg l5Y (.bin .shr (.r l5Y) (.k 1)))))) σ = (.ok τ, c') ∧
      c' ≤ 42 * m + 6 ∧
      τ.reg l5J9 = sidePosSum c baseM m Pm ∧ τ.reg l5J10 = sideNegSum c baseM m Sm Pm ∧
      (∀ y, y ≠ l5I → y ≠ l5J9 → y ≠ l5J10 → y ≠ l5X → y ≠ l5Y → τ.reg y = σ.reg y) ∧
      τ.arr = σ.arr ∧ τ.pos = σ.pos := by
  have h1w : 1 < 2 ^ E.w := lt_of_lt_of_le (by norm_num) (Nat.pow_le_pow_right (by norm_num) hw)
  have h2m_lt : 2 ^ m < 2 ^ E.w := Nat.pow_lt_pow_right (by norm_num) hmw
  have hnw : n < 2 ^ E.w := by
    have : n + 1 ≤ 2 ^ (E.w - 1) := le_trans (Nat.le_mul_of_pos_left _ hA) hAn
    have : 2 ^ (E.w - 1) < 2 ^ E.w := Nat.pow_lt_pow_right (by norm_num) (by omega)
    omega
  have hSm_w : Sm < 2 ^ E.w := lt_trans hSm h2m_lt
  have hPm_w : Pm < 2 ^ E.w := lt_trans hPm h2m_lt
  let I : ℕ → St → Prop := fun t τ =>
    τ.reg l5Base = baseM ∧
    τ.reg l5J9 = ∑ d ∈ (range t).filter (fun d => Pm.testBit d), c (baseM + d) ∧
    τ.reg l5J10 = ∑ d ∈ (range t).filter (fun d => !Pm.testBit d && Sm.testBit d), c (baseM + d) ∧
    τ.reg l5X = Sm >>> t ∧ τ.reg l5Y = Pm >>> t ∧ τ.arr = σ.arr ∧ τ.pos = σ.pos
  obtain ⟨τ, c', hrep, hc', hI⟩ := rep_inv (E := E)
    (s := .seq (.ite (.k 0) (.bin .and (.r l5Y) (.k 1))
            (.asg l5J9 (.bin .add (.r l5J9) (.ld aL5W (.bin .add (.r l5Base) (.r l5I)))))
            (.ite (.k 0) (.bin .and (.r l5X) (.k 1))
              (.asg l5J10 (.bin .add (.r l5J10) (.ld aL5W (.bin .add (.r l5Base) (.r l5I)))))
              .skip))
    (.seq (.asg l5X (.bin .shr (.r l5X) (.k 1)))
          (.asg l5Y (.bin .shr (.r l5Y) (.k 1)))))
    (c := l5I) (n := l5m) (σ := σ) (by rw [rm]; omega) 39 I
    ⟨hrBase, by simp [r9], by simp [r10], by simp [hrX], by simp [hrY], rfl, rfl⟩
    (by
      intro t ht ρ ⟨rBρ, r9ρ, r10ρ, rXρ, rYρ, haρ, hpρ⟩
      have ht_lt : t < m := by rw [rm] at ht; exact ht
      set ρ0 := ρ.set l5I t
      have hX_w : Sm >>> t < 2 ^ E.w := lt_of_le_of_lt (Nat.shiftRight_le Sm t) hSm_w
      have hY_w : Pm >>> t < 2 ^ E.w := lt_of_le_of_lt (Nat.shiftRight_le Pm t) hPm_w
      have h0 : ev E ρ0 (.k 0) = 0 := by simp [ev]
      have eAndX : ev E ρ0 (.bin .and (.r l5X) (.k 1)) = if Sm.testBit t then 1 else 0 := by
        simp only [ev, ρ0, St.set_reg, show l5X ≠ l5I by decide, ↓reduceIte, rXρ,
          Nat.mod_eq_of_lt hX_w, Nat.mod_eq_of_lt h1w, opv, l5_shr_and_one]
      have eAndY : ev E ρ0 (.bin .and (.r l5Y) (.k 1)) = if Pm.testBit t then 1 else 0 := by
        simp only [ev, ρ0, St.set_reg, show l5Y ≠ l5I by decide, ↓reduceIte, rYρ,
          Nat.mod_eq_of_lt hY_w, Nat.mod_eq_of_lt h1w, opv, l5_shr_and_one]
      have hsf_bt : E.A * (baseM + t + 1) ≤ 2 ^ (E.w - 1) := le_trans (Nat.mul_le_mul_left _ (by omega)) hAn
      have eIdx : ev E ρ0 (.bin .add (.r l5Base) (.r l5I)) = baseM + t := by
        simp only [ev, ρ0, St.set_reg, show l5Base ≠ l5I by decide, ↓reduceIte, rBρ,
          Nat.mod_eq_of_lt (by omega : baseM < 2 ^ E.w), Nat.mod_eq_of_lt (by omega : t < 2 ^ E.w)]
        exact opv_add (by omega)
      have hW_bt : ρ0.arr aL5W (baseM + t) = c (baseM + t) := by rw [show ρ0.arr = σ.arr from haρ]; exact hc _ (by omega)
      have hSum_le : ∀ (p : ℕ → Bool), (∑ d ∈ (range t).filter (fun d => p d), c (baseM + d)) + c (baseM + t) ≤ W := by
        intro p
        have hnot : baseM + t ∉ ((range t).filter fun d => p d).image (fun d => baseM + d) := by
          intro hm; obtain ⟨d, hd, heq⟩ := mem_image.mp hm; have := mem_range.mp (mem_filter.mp hd).1; omega
        have hsub : insert (baseM + t) (((range t).filter fun d => p d).image (fun d => baseM + d)) ⊆ range n := by
          refine insert_subset (mem_range.mpr (by omega)) ?_
          intro x hx; obtain ⟨d, hd, rfl⟩ := mem_image.mp hx; have := mem_range.mp (mem_filter.mp hd).1
          exact mem_range.mpr (by omega)
        calc _ = c (baseM + t) + ∑ x ∈ ((range t).filter fun d => p d).image (fun d => baseM + d), c x := by
              rw [add_comm, sum_image]; intro a _ b _ h; exact Nat.add_left_cancel h
          _ = ∑ x ∈ insert (baseM + t) (((range t).filter fun d => p d).image (fun d => baseM + d)), c x :=
              (sum_insert hnot).symm
          _ ≤ ∑ x ∈ range n, c x := sum_le_sum_of_subset hsub
          _ ≤ W := hSumW
      have eShrXY : ∀ ρ', ρ'.reg l5X = Sm >>> t → ρ'.reg l5Y = Pm >>> t →
          den E (.seq (.asg l5X (.bin .shr (.r l5X) (.k 1))) (.asg l5Y (.bin .shr (.r l5Y) (.k 1)))) ρ' =
            (.ok ((ρ'.set l5X (Sm >>> (t + 1))).set l5Y (Pm >>> (t + 1))), 12) := by
        intro ρ' hX' hY'
        have sx : den E (.asg l5X (.bin .shr (.r l5X) (.k 1))) ρ' = (.ok (ρ'.set l5X (Sm >>> (t + 1))), 6) := by
          simpa [ecost, cc] using al_asg (E := E) (σ := ρ') (x := l5X) (e := .bin .shr (.r l5X) (.k 1))
            (v := Sm >>> (t + 1)) rfl (by
              simp only [ev, hX', Nat.mod_eq_of_lt hX_w, Nat.mod_eq_of_lt h1w, opv]
              rw [Nat.shiftRight_add, Nat.mod_eq_of_lt (lt_of_le_of_lt (Nat.shiftRight_le _ _) hX_w)])
        have sy : den E (.asg l5Y (.bin .shr (.r l5Y) (.k 1))) (ρ'.set l5X (Sm >>> (t + 1))) =
            (.ok ((ρ'.set l5X (Sm >>> (t + 1))).set l5Y (Pm >>> (t + 1))), 6) := by
          simpa [ecost, cc] using al_asg (E := E) (σ := ρ'.set l5X (Sm >>> (t + 1))) (x := l5Y)
            (e := .bin .shr (.r l5Y) (.k 1)) (v := Pm >>> (t + 1)) rfl (by
              simp only [ev, St.set_reg, show l5Y ≠ l5X by decide, ↓reduceIte, hY',
                Nat.mod_eq_of_lt hY_w, Nat.mod_eq_of_lt h1w, opv]
              rw [Nat.shiftRight_add, Nat.mod_eq_of_lt (lt_of_le_of_lt (Nat.shiftRight_le _ _) hY_w)])
        exact den_seq sx sy
      by_cases hPtb : Pm.testBit t
      · have h9_add : ρ0.reg l5J9 + c (baseM + t) ≤ W := by simp only [ρ0, St.set_reg, show l5J9 ≠ l5I by decide, ↓reduceIte, r9ρ]; exact hSum_le _
        set ρ1 := ρ0.set l5J9 (ρ0.reg l5J9 + c (baseM + t))
        have h9_asg : den E (.asg l5J9 (.bin .add (.r l5J9) (.ld aL5W (.bin .add (.r l5Base) (.r l5I))))) ρ0 = (.ok ρ1, 9) := by
          have eAdd : ev E ρ0 (.bin .add (.r l5J9) (.ld aL5W (.bin .add (.r l5Base) (.r l5I)))) = ρ0.reg l5J9 + c (baseM + t) := by
            show opv E.w .add (ρ0.reg l5J9 % 2 ^ E.w) (ρ0.arr aL5W (ev E ρ0 _)) = _
            rw [eIdx, hW_bt, Nat.mod_eq_of_lt (by omega : ρ0.reg l5J9 < 2 ^ E.w), opv_add (lt_of_le_of_lt h9_add hW_lt)]
          simp only [den, sf, eIdx, hsf_bt, decide_true, Bool.and_self, ↓reduceIte, eAdd,
            Nat.mod_eq_of_lt (lt_of_le_of_lt h9_add hW_lt), ecost, ρ1]
        have sxy := eShrXY ρ1 (by simp [ρ1, ρ0, rXρ]) (by simp [ρ1, ρ0, rYρ])
        refine ⟨(ρ1.set l5X (Sm >>> (t + 1))).set l5Y (Pm >>> (t + 1)), _,
          den_seq (l5_den_ite_t (rfl : sf E ρ0 (.k 0) = true) (rfl : sf E ρ0 (.bin .and (.r l5Y) (.k 1)) = true)
            (by rw [h0, eAndY, if_pos hPtb]; norm_num) h9_asg) sxy,
          by simp only [ecost]; simp [cc], by simp [ρ1, ρ0, rBρ], ?_, ?_, by simp, by simp, haρ, hpρ⟩
        · rw [range_add_one, filter_insert, if_pos hPtb, sum_insert (by simp)]; simp [ρ1, ρ0, r9ρ]; ring
        · rw [range_add_one, filter_insert, if_neg (by simp [hPtb])]; simp [ρ1, ρ0, r10ρ]
      · by_cases hStb : Sm.testBit t
        · have h10_add : ρ0.reg l5J10 + c (baseM + t) ≤ W := by
            simp only [ρ0, St.set_reg, show l5J10 ≠ l5I by decide, ↓reduceIte, r10ρ]; exact hSum_le _
          set ρ1 := ρ0.set l5J10 (ρ0.reg l5J10 + c (baseM + t))
          have h10_asg : den E (.asg l5J10 (.bin .add (.r l5J10) (.ld aL5W (.bin .add (.r l5Base) (.r l5I))))) ρ0 = (.ok ρ1, 9) := by
            have eAdd : ev E ρ0 (.bin .add (.r l5J10) (.ld aL5W (.bin .add (.r l5Base) (.r l5I)))) = ρ0.reg l5J10 + c (baseM + t) := by
              show opv E.w .add (ρ0.reg l5J10 % 2 ^ E.w) (ρ0.arr aL5W (ev E ρ0 _)) = _
              rw [eIdx, hW_bt, Nat.mod_eq_of_lt (by omega : ρ0.reg l5J10 < 2 ^ E.w), opv_add (lt_of_le_of_lt h10_add hW_lt)]
            simp only [den, sf, eIdx, hsf_bt, decide_true, Bool.and_self, ↓reduceIte, eAdd,
              Nat.mod_eq_of_lt (lt_of_le_of_lt h10_add hW_lt), ecost, ρ1]
          have sxy := eShrXY ρ1 (by simp [ρ1, ρ0, rXρ]) (by simp [ρ1, ρ0, rYρ])
          refine ⟨(ρ1.set l5X (Sm >>> (t + 1))).set l5Y (Pm >>> (t + 1)), _,
            den_seq (l5_den_ite_f (rfl : sf E ρ0 (.k 0) = true) (rfl : sf E ρ0 (.bin .and (.r l5Y) (.k 1)) = true)
              (by rw [h0, eAndY, if_neg hPtb]; exact Nat.lt_irrefl 0)
              (l5_den_ite_t (rfl : sf E ρ0 (.k 0) = true) (rfl : sf E ρ0 (.bin .and (.r l5X) (.k 1)) = true)
                (by rw [h0, eAndX, if_pos hStb]; norm_num) h10_asg)) sxy,
            by simp only [ecost]; simp [cc], by simp [ρ1, ρ0, rBρ], ?_, ?_, by simp, by simp, haρ, hpρ⟩
          · rw [range_add_one, filter_insert, if_neg hPtb]; simp [ρ1, ρ0, r9ρ]
          · rw [range_add_one, filter_insert, if_pos (by simp [hPtb, hStb]), sum_insert (by simp)]
            simp [ρ1, ρ0, r10ρ]; ring
        · have sxy := eShrXY ρ0 (by simp [ρ0, rXρ]) (by simp [ρ0, rYρ])
          refine ⟨(ρ0.set l5X (Sm >>> (t + 1))).set l5Y (Pm >>> (t + 1)), _,
            den_seq (l5_den_ite_f (rfl : sf E ρ0 (.k 0) = true) (rfl : sf E ρ0 (.bin .and (.r l5Y) (.k 1)) = true)
              (by rw [h0, eAndY, if_neg hPtb]; exact Nat.lt_irrefl 0)
              (l5_den_ite_f (rfl : sf E ρ0 (.k 0) = true) (rfl : sf E ρ0 (.bin .and (.r l5X) (.k 1)) = true)
                (by rw [h0, eAndX, if_neg hStb]; exact Nat.lt_irrefl 0) (rfl : den E .skip ρ0 = (.ok ρ0, 0)))) sxy,
            by simp only [ecost]; simp [cc], by simp [ρ0, rBρ], ?_, ?_, by simp, by simp, haρ, hpρ⟩
          · rw [range_add_one, filter_insert, if_neg hPtb]; simp [ρ0, r9ρ]
          · rw [range_add_one, filter_insert, if_neg (by simp [hPtb, hStb])]; simp [ρ0, r10ρ])
  rw [rm] at hrep hc' hI
  refine ⟨τ.set l5I m, c', hrep, by omega, by simp [hI.2.1, sidePosSum], by simp [hI.2.2.1, sideNegSum],
    fun y h1 h2 h3 h4 h5 => den_frame (E := E) _ σ _ (by rw [hrep]) y (by simp [wr, h1, h2, h3, h4, h5]),
    hI.2.2.2.2.2.1, hI.2.2.2.2.2.2⟩

/-- Factored first-half execution `l5SideProbeInt_den` for `l5SideProbeIntC`. -/
private theorem l5SideProbeInt_den (isRight : Bool)
    (n m baseM W Tgt P a s_sh xPos sigIdx sigW : ℕ)
    (c : ℕ → ℕ) (csX : List ℕ) (σ : St)
    (hA : 1 ≤ E.A) (hw : 1 ≤ E.w) (hmw : m < E.w) (hbm : baseM + m ≤ n)
    (hP : 0 < P) (haP : a < P) (hsP : s_sh < P) (hPP : P * P < 2 ^ E.w)
    (h2w : 2 < 2 ^ E.w)
    (hAn : E.A * (n + 1) ≤ 2 ^ (E.w - 1))
    (hAsig : E.A * (sigIdx + 1) ≤ 2 ^ (E.w - 1))
    (hKeyW : Tgt + 5 * W < 2 ^ E.w)
    (hSumW : (∑ j ∈ range n, c j) ≤ W)
    (hXPosLe : sideXSum c baseM csX xPos + sidePosSum c baseM m (sigW % 2 ^ m) ≤ W)
    (hNegLe : sideNegSum c baseM m (sigW / 2 ^ m) (sigW % 2 ^ m) ≤ W)
    (hSigW_lt : sigW < 2 ^ m * 2 ^ m) (hSigW_w : sigW < 2 ^ E.w)
    (hrM : σ.reg l5m = m) (hrBase : σ.reg l5Base = baseM) (hrW : σ.reg l5Wtot = W)
    (hrPowM : σ.reg l5PowM = 2 ^ m) (hrTgt : σ.reg l5Tgt = Tgt)
    (hrP : σ.reg l5P = P) (hrA : σ.reg l5A = a) (hrSsh : σ.reg l5Ssh = s_sh)
    (hrJ1 : σ.reg l5J1 = sigIdx) (hrJ8 : σ.reg l5J8 = sideXSum c baseM csX xPos)
    (hSigArr : σ.arr aL5Sig0 sigIdx = sigW) (hc : ∀ j < n, σ.arr aL5W j = c j) :
    let intVal := sideIntVal isRight W Tgt baseM m c csX xPos sigW
    let base := (a * (intVal % P) + s_sh) % P
    ∃ σ10 c10, den E (l5SideProbeIntC isRight) σ = (.ok σ10, c10) ∧
      c10 ≤ 42 * m + 55 ∧ intVal ≤ Tgt + 4 * W ∧
      σ10.reg l5J3 = intVal ∧ σ10.reg l5J5 = sigW / 2 ^ m ∧ σ10.reg l5J6 = sigW % 2 ^ m ∧
      σ10.reg l5J11 = base ∧
      (∀ y, y ≠ l5C → y ≠ l5J5 → y ≠ l5J6 → y ≠ l5J9 → y ≠ l5J10 → y ≠ l5X → y ≠ l5Y →
        y ≠ l5I → y ≠ l5J3 → y ≠ l5J11 → σ10.reg y = σ.reg y) ∧
      σ10.arr = σ.arr ∧ σ10.pos = σ.pos := by
  intro intVal base
  set B := 2 ^ m
  set Sm := sigW / B
  set Pm := sigW % B
  set xSum := sideXSum c baseM csX xPos
  set posSum := sidePosSum c baseM m Pm
  set negSum := sideNegSum c baseM m Sm Pm
  have h1w : 1 < 2 ^ E.w := lt_of_lt_of_le (by norm_num) (Nat.pow_le_pow_right (by norm_num) hw)
  have hW_lt : W < 2 ^ E.w := by omega
  have hB_pos : 0 < B := Nat.two_pow_pos m
  have hB_lt : B < 2 ^ E.w := Nat.pow_lt_pow_right (by norm_num) hmw
  have hSm_lt : Sm < B := Nat.div_lt_of_lt_mul hSigW_lt
  have hPm_lt : Pm < B := Nat.mod_lt sigW hB_pos
  have hP_w : P < 2 ^ E.w := lt_of_le_of_lt (Nat.le_mul_of_pos_right P hP) hPP
  have hSigIdx_w : sigIdx < 2 ^ E.w := by
    have : sigIdx + 1 ≤ 2 ^ (E.w - 1) := le_trans (Nat.le_mul_of_pos_left _ hA) hAsig
    have : 2 ^ (E.w - 1) < 2 ^ E.w := Nat.pow_lt_pow_right (by norm_num) (by omega)
    omega
  have hIntLe : intVal ≤ Tgt + 4 * W := by
    have h1 : xSum + posSum ≤ W := hXPosLe
    have h2 : negSum ≤ W := hNegLe
    unfold intVal sideIntVal; dsimp only
    change (if isRight then Tgt + W + negSum - (xSum + posSum) else 2 * W + xSum + posSum - negSum) ≤ Tgt + 4 * W
    split_ifs <;> omega
  have hInt_w : intVal < 2 ^ E.w := lt_of_le_of_lt hIntLe (by omega)
  have hbase_lt : base < P := Nat.mod_lt _ hP
  -- Steps 1..7: unpack `sigW = aL5Sig0[l5J1]`, initialize `l5J9, l5J10, l5X, l5Y`
  set σ1 := σ.set l5C sigW
  have e1 : den E (.asg l5C (.ld aL5Sig0 (.r l5J1))) σ = (.ok σ1, 5) := by
    simp only [den, sf, ev, hrJ1, Nat.mod_eq_of_lt hSigIdx_w, hAsig, decide_true, Bool.and_self,
      ↓reduceIte, hSigArr, Nat.mod_eq_of_lt hSigW_w, ecost, σ1]
  set σ2 := σ1.set l5J5 Sm
  have e2 : den E (.asg l5J5 (.bin .div (.r l5C) (.r l5PowM))) σ1 = (.ok σ2, 4) := by
    simpa [ecost, cc] using al_asg (E := E) (σ := σ1) (x := l5J5) (e := .bin .div (.r l5C) (.r l5PowM))
      (v := Sm) rfl (by
        simp only [ev, σ1, St.set_reg, show l5PowM ≠ l5C by decide, ↓reduceIte, hrPowM,
          Nat.mod_eq_of_lt hSigW_w, Nat.mod_eq_of_lt hB_lt]
        rw [opv_div, Nat.mod_eq_of_lt (lt_trans hSm_lt hB_lt)])
  set σ3 := σ2.set l5J6 Pm
  have e3 : den E (.asg l5J6 (.bin .rem (.r l5C) (.r l5PowM))) σ2 = (.ok σ3, 4) := by
    simpa [ecost, cc] using al_asg (E := E) (σ := σ2) (x := l5J6) (e := .bin .rem (.r l5C) (.r l5PowM))
      (v := Pm) rfl (by
        simp only [ev, σ2, σ1, St.set_reg, show l5C ≠ l5J5 by decide, show l5PowM ≠ l5J5 by decide,
          show l5PowM ≠ l5C by decide, ↓reduceIte, hrPowM, Nat.mod_eq_of_lt hSigW_w, Nat.mod_eq_of_lt hB_lt]
        rw [opv_rem, Nat.mod_eq_of_lt (lt_trans hPm_lt hB_lt)])
  set σ4 := σ3.set l5J9 0
  have e4 : den E (.asg l5J9 (.k 0)) σ3 = (.ok σ4, 2) := by simp [den, ev, sf, ecost, σ4]
  set σ5 := σ4.set l5J10 0
  have e5 : den E (.asg l5J10 (.k 0)) σ4 = (.ok σ5, 2) := by simp [den, ev, sf, ecost, σ5]
  set σ6 := σ5.set l5X Sm
  have e6 : den E (.asg l5X (.r l5J5)) σ5 = (.ok σ6, 2) :=
    al_asg rfl (by simp [ev, σ5, σ4, σ3, σ2, Nat.mod_eq_of_lt (lt_trans hSm_lt hB_lt)])
  set σ7 := σ6.set l5Y Pm
  have e7 : den E (.asg l5Y (.r l5J6)) σ6 = (.ok σ7, 2) :=
    al_asg rfl (by simp [ev, σ6, σ5, σ4, σ3, Nat.mod_eq_of_lt (lt_trans hPm_lt hB_lt)])
  -- Step 8: inner `l5m` loop via `l5SidePosNeg_den`
  obtain ⟨σ8, c8, e8, hc8, h9_8, h10_8, hfr8, ha8, hp8⟩ :=
    l5SidePosNeg_den (E := E) n m baseM Sm Pm W c σ7 hA hw hmw hbm hSm_lt hPm_lt hW_lt hSumW hAn
      (by simp [σ7, σ6, σ5, σ4, σ3, σ2, σ1, hrM]) (by simp [σ7, σ6, σ5, σ4, σ3, σ2, σ1, hrBase])
      (by simp [σ7, σ6, σ5, σ4]) (by simp [σ7, σ6, σ5]) (by simp [σ7, σ6]) (by simp [σ7]) hc
  have hpre8 : ∀ y, y ≠ l5C → y ≠ l5J5 → y ≠ l5J6 → y ≠ l5J9 → y ≠ l5J10 → y ≠ l5X → y ≠ l5Y → y ≠ l5I →
      σ8.reg y = σ.reg y := fun y h1 h2 h3 h4 h5 h6 h7 h8 => by
    rw [hfr8 y h8 h4 h5 h6 h7]; simp [σ7, σ6, σ5, σ4, σ3, σ2, σ1, h1, h2, h3, h4, h5, h6, h7]
  -- Step 9: `l5J3 := intVal`
  set σ9 := σ8.set l5J3 intVal
  have e9 : ∃ c9, den E (if isRight
      then .asg l5J3 (.bin .sub (.bin .add (.bin .add (.r l5Tgt) (.r l5Wtot)) (.r l5J10)) (.bin .add (.r l5J8) (.r l5J9)))
      else .asg l5J3 (.bin .sub (.bin .add (.bin .add (.bin .mul (.k 2) (.r l5Wtot)) (.r l5J8)) (.r l5J9)) (.r l5J10))) σ8 =
      (.ok σ9, c9) ∧ c9 ≤ 14 := by
    have rTgt8 : σ8.reg l5Tgt = Tgt := by rw [hpre8 l5Tgt (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hrTgt]
    have rW8 : σ8.reg l5Wtot = W := by rw [hpre8 l5Wtot (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hrW]
    have rJ8_8 : σ8.reg l5J8 = xSum := by rw [hpre8 l5J8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hrJ8]
    have r9_8 : σ8.reg l5J9 = posSum := h9_8
    have r10_8 : σ8.reg l5J10 = negSum := h10_8
    cases isRight
    · refine ⟨_, al_asg (E := E) (σ := σ8) (x := l5J3)
        (e := .bin .sub (.bin .add (.bin .add (.bin .mul (.k 2) (.r l5Wtot)) (.r l5J8)) (.r l5J9)) (.r l5J10))
        (v := intVal) rfl (by
          simp only [ev, rW8, rJ8_8, r9_8, r10_8, Nat.mod_eq_of_lt h2w,
            Nat.mod_eq_of_lt (by omega : W < 2 ^ E.w), Nat.mod_eq_of_lt (by omega : xSum < 2 ^ E.w),
            Nat.mod_eq_of_lt (by omega : posSum < 2 ^ E.w), Nat.mod_eq_of_lt (by omega : negSum < 2 ^ E.w)]
          rw [opv_mul (x := 2) (y := W) (by omega), opv_add (x := 2 * W) (y := xSum) (by omega),
              opv_add (x := 2 * W + xSum) (y := posSum) (by omega),
              opv_sub (x := 2 * W + xSum + posSum) (y := negSum) (by omega) (by omega)]
          exact Nat.mod_eq_of_lt hInt_w), by simp only [ecost]; simp [cc]⟩
    · refine ⟨_, al_asg (E := E) (σ := σ8) (x := l5J3)
        (e := .bin .sub (.bin .add (.bin .add (.r l5Tgt) (.r l5Wtot)) (.r l5J10)) (.bin .add (.r l5J8) (.r l5J9)))
        (v := intVal) rfl (by
          simp only [ev, rTgt8, rW8, rJ8_8, r9_8, r10_8,
            Nat.mod_eq_of_lt (by omega : Tgt < 2 ^ E.w), Nat.mod_eq_of_lt (by omega : W < 2 ^ E.w),
            Nat.mod_eq_of_lt (by omega : xSum < 2 ^ E.w), Nat.mod_eq_of_lt (by omega : posSum < 2 ^ E.w),
            Nat.mod_eq_of_lt (by omega : negSum < 2 ^ E.w)]
          rw [opv_add (x := Tgt) (y := W) (by omega), opv_add (x := Tgt + W) (y := negSum) (by omega),
              opv_add (x := xSum) (y := posSum) (by omega),
              opv_sub (x := Tgt + W + negSum) (y := xSum + posSum) (by omega) (by omega)]
          exact Nat.mod_eq_of_lt hInt_w), by simp only [ecost]; simp [cc]⟩
  obtain ⟨c9, d9, hc9⟩ := e9
  -- Step 10: `l5J11 := base`
  set σ10 := σ9.set l5J11 base
  have e10 : den E (.asg l5J11 (.bin .rem (.bin .add (.bin .mul (.r l5A) (.bin .rem (.r l5J3) (.r l5P))) (.r l5Ssh)) (.r l5P))) σ9 =
      (.ok σ10, 10) := by
    have rA9 : σ9.reg l5A = a := by simp [σ9, hpre8 l5A (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hrA]
    have rP9 : σ9.reg l5P = P := by simp [σ9, hpre8 l5P (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hrP]
    have rS9 : σ9.reg l5Ssh = s_sh := by simp [σ9, hpre8 l5Ssh (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hrSsh]
    have hmul_add : a * (intVal % P) + s_sh < 2 ^ E.w := by
      have h1 : intVal % P < P := Nat.mod_lt _ hP
      have h2 : a * (intVal % P) + s_sh < P * P := by
        have ha1 : a + 1 ≤ P := haP
        have hi1 : intVal % P + 1 ≤ P := h1
        have hprod : a * (intVal % P) ≤ (P - 1) * (P - 1) := Nat.mul_le_mul (by omega) (by omega)
        have hsq : (P - 1) * (P - 1) + (P - 1) = P * (P - 1) := by
          cases P with | zero => omega | succ p => simp; ring
        have hlt : P * (P - 1) < P * P := Nat.mul_lt_mul_of_pos_left (by omega) hP
        omega
      exact lt_trans h2 hPP
    have rJ3_9 : σ9.reg l5J3 = intVal := by simp [σ9]
    simpa [ecost, cc] using al_asg (E := E) (σ := σ9) (x := l5J11)
      (e := .bin .rem (.bin .add (.bin .mul (.r l5A) (.bin .rem (.r l5J3) (.r l5P))) (.r l5Ssh)) (.r l5P))
      (v := base) rfl (by
        simp only [ev, rA9, rJ3_9, rP9, rS9,
          Nat.mod_eq_of_lt (lt_trans haP hP_w), Nat.mod_eq_of_lt hInt_w, Nat.mod_eq_of_lt hP_w,
          Nat.mod_eq_of_lt (lt_trans hsP hP_w)]
        rw [opv_rem, opv_rem, opv_mul (x := a) (y := intVal % P) (by omega),
            opv_add (x := a * (intVal % P)) (y := s_sh) hmul_add,
            Nat.mod_eq_of_lt (lt_trans hbase_lt hP_w)])
  have hpre10 : ∀ y, y ≠ l5C → y ≠ l5J5 → y ≠ l5J6 → y ≠ l5J9 → y ≠ l5J10 → y ≠ l5X → y ≠ l5Y →
      y ≠ l5I → y ≠ l5J3 → y ≠ l5J11 → σ10.reg y = σ.reg y := fun y h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 => by
    simp only [σ10, σ9, St.set_reg, h10, h9, ↓reduceIte]
    exact hpre8 y h1 h2 h3 h4 h5 h6 h7 h8
  have hden10 : den E (l5SideProbeIntC isRight) σ = (.ok σ10, _) :=
    den_seq e1 (den_seq e2 (den_seq e3 (den_seq e4 (den_seq e5 (den_seq e6 (den_seq e7 (den_seq e8 (den_seq d9 e10))))))))
  refine ⟨σ10, _, hden10, by omega, hIntLe, by simp [σ10, σ9],
    by simp only [σ10, σ9, St.set_reg, show l5J5 ≠ l5J11 by decide, show l5J5 ≠ l5J3 by decide, ↓reduceIte]; rw [hfr8 l5J5 (by decide) (by decide) (by decide) (by decide) (by decide)]; simp [σ7, σ6, σ5, σ4, σ3, σ2],
    by simp only [σ10, σ9, St.set_reg, show l5J6 ≠ l5J11 by decide, show l5J6 ≠ l5J3 by decide, ↓reduceIte]; rw [hfr8 l5J6 (by decide) (by decide) (by decide) (by decide) (by decide)]; simp [σ7, σ6, σ5, σ4, σ3],
    by simp [σ10], hpre10, ha8, hp8⟩

/-- Factored prefix execution `l5SideProbePre_den` for `l5SideProbePreC`. -/
private theorem l5SideProbePre_den (isRight : Bool)
    (n m baseM eStart eLen W Tgt P a s_sh L logExt xPos sigIdx sigW : ℕ)
    (c : ℕ → ℕ) (LSum csX K : List ℕ) (σ : St)
    (hA : 1 ≤ E.A) (hw : 1 ≤ E.w) (hmw : m < E.w) (hbm : baseM + m ≤ n)
    (hP : 0 < P) (haP : a < P) (hsP : s_sh < P) (hLP : L ≤ P) (hPP : P * P < 2 ^ E.w)
    (h2Pext : 2 * P * (LSum.length * 2 ^ eLen + 1) < 2 ^ E.w)
    (hKlen : K.length = LSum.length * 2 ^ eLen) (hKsort : K.Pairwise (· ≤ ·)) (hKnd : K.Nodup)
    (hKdiv : ∀ k ∈ K, k / (LSum.length * 2 ^ eLen + 1) < P)
    (hLogExt : K.length < 2 ^ logExt) (hLogW : logExt < 2 ^ E.w)
    (hAext : E.A * (2 * K.length + 2) ≤ 2 ^ (E.w - 1))
    (hAn : E.A * (n + 1) ≤ 2 ^ (E.w - 1))
    (hAsig : E.A * (sigIdx + 1) ≤ 2 ^ (E.w - 1))
    (hKeyW : Tgt + 5 * W < 2 ^ E.w)
    (hSumW : (∑ j ∈ range n, c j) ≤ W)
    (hXPosLe : sideXSum c baseM csX xPos + sidePosSum c baseM m (sigW % 2 ^ m) ≤ W)
    (hNegLe : sideNegSum c baseM m (sigW / 2 ^ m) (sigW % 2 ^ m) ≤ W)
    (hSigW_lt : sigW < 2 ^ m * 2 ^ m) (hSigW_w : sigW < 2 ^ E.w)
    (hrM : σ.reg l5m = m) (hrBase : σ.reg l5Base = baseM) (hrW : σ.reg l5Wtot = W)
    (hrPowM : σ.reg l5PowM = 2 ^ m) (hrTgt : σ.reg l5Tgt = Tgt)
    (hrP : σ.reg l5P = P) (hrA : σ.reg l5A = a) (hrSsh : σ.reg l5Ssh = s_sh) (hrLenL : σ.reg l5Len = L)
    (hrExtN : σ.reg l5ExtN = K.length) (hrExtCap : σ.reg l5ExtCap = K.length + 1)
    (hrLog : σ.reg l5LogExt = logExt)
    (hrJ1 : σ.reg l5J1 = sigIdx) (hrJ8 : σ.reg l5J8 = sideXSum c baseM csX xPos)
    (hSigArr : σ.arr aL5Sig0 sigIdx = sigW) (hArrK : ArrL aL5ExtKey K σ)
    (hc : ∀ j < n, σ.arr aL5W j = c j) :
    let extCap := LSum.length * 2 ^ eLen + 1
    let intVal := sideIntVal isRight W Tgt baseM m c csX xPos sigW
    let base := (a * (intVal % P) + s_sh) % P
    let hi1 := (K.filter (· < (L - base) * extCap)).length
    let lo2 := (K.filter (· < (P - base) * extCap)).length
    let hi2 := (K.filter (· < (P + L - base) * extCap)).length
    let ch := sideProbeRecs isRight W Tgt P a s_sh L eStart eLen baseM m c LSum csX K xPos sigW
    ∃ σ20 c20, den E (l5SideProbePreC isRight) σ = (.ok σ20, c20) ∧
      c20 ≤ 45 * m + 135 * logExt + 125 ∧
      intVal ≤ Tgt + 4 * W ∧ hi1 ≤ lo2 ∧ lo2 ≤ hi2 ∧ hi2 ≤ K.length ∧
      ch.length = hi1 + (hi2 - lo2) ∧
      σ20.reg l5J3 = intVal ∧ σ20.reg l5J5 = sigW / 2 ^ m ∧ σ20.reg l5J6 = sigW % 2 ^ m ∧
      σ20.reg l5Hi1 = hi1 ∧ σ20.reg l5Lo2 = lo2 ∧ σ20.reg l5Hi2 = hi2 ∧ σ20.reg l5J12 = ch.length ∧
      (∀ y, y ∉ wr (l5SideProbePreC isRight) → σ20.reg y = σ.reg y) ∧
      σ20.arr = σ.arr ∧ σ20.pos = σ.pos := by
  intro extCap intVal base hi1 lo2 hi2 ch
  set extN := LSum.length * 2 ^ eLen
  have h2w : 2 < 2 ^ E.w := lt_of_le_of_lt (by
    have h1 : 1 ≤ P * extCap := Nat.mul_pos hP (by omega)
    calc 2 = 2 * 1 := by norm_num
      _ ≤ 2 * (P * extCap) := Nat.mul_le_mul_left 2 h1
      _ = 2 * P * extCap := by ring) h2Pext
  have hP_w : P < 2 ^ E.w := lt_of_le_of_lt (Nat.le_mul_of_pos_right P hP) hPP
  have hExtCap_w : extCap < 2 ^ E.w := by
    have : 2 * K.length + 2 ≤ 2 ^ (E.w - 1) := le_trans (Nat.le_mul_of_pos_left _ hA) hAext
    have : 2 ^ (E.w - 1) < 2 ^ E.w := Nat.pow_lt_pow_right (by norm_num) (by omega)
    omega
  have hbase_lt : base < P := Nat.mod_lt _ hP
  obtain ⟨σ10, c10, hden10, hc10, hIntLe, rJ3_10, rJ5_10, rJ6_10, rJ11_10, hpre10, ha8, hp8⟩ :=
    l5SideProbeInt_den (E := E) isRight n m baseM W Tgt P a s_sh xPos sigIdx sigW c csX σ
      hA hw hmw hbm hP haP hsP hPP h2w hAn hAsig hKeyW hSumW hXPosLe hNegLe hSigW_lt hSigW_w
      hrM hrBase hrW hrPowM hrTgt hrP hrA hrSsh hrJ1 hrJ8 hSigArr hc
  set σ11 := σ10.set bN K.length
  have e11 : den E (.asg bN (.r l5ExtN)) σ10 = (.ok σ11, 2) :=
    al_asg rfl (by
      have h : σ10.reg l5ExtN = K.length := by rw [hpre10 l5ExtN (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hrExtN]
      simp [ev, h, Nat.mod_eq_of_lt (by omega : K.length < 2 ^ E.w)])
  set σ12 := σ11.set bS logExt
  have e12 : den E (.asg bS (.r l5LogExt)) σ11 = (.ok σ12, 2) :=
    al_asg rfl (by
      have h : σ11.reg l5LogExt = logExt := by simp [σ11, hpre10 l5LogExt (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hrLog]
      simp [ev, h, Nat.mod_eq_of_lt hLogW])
  have hSlice := l5SortedSlice_spec hKsort hKnd hP hLP hbase_lt (by omega : 0 < extCap) (by simpa [extCap, extN] using hKdiv)
  have hhi1_le : hi1 ≤ lo2 := hSlice.1
  have hlo2_le : lo2 ≤ hi2 := hSlice.2.1
  have hhi2_le : hi2 ≤ K.length := hSlice.2.2.1
  have hPext_w : ∀ X ≤ 2 * P, X * extCap < 2 ^ E.w := fun X hX =>
    lt_of_le_of_lt (Nat.mul_le_mul_right extCap hX) h2Pext
  -- Query 1 (guarded `base < L`)
  have hArrK12 : ArrL aL5ExtKey K σ12 := fun k hk => by rw [show σ12.arr = σ.arr from ha8]; exact hArrK k hk
  obtain ⟨σ13, c13, e13, hc13, hHi1_13, hfr13, ha13, hp13⟩ :
      ∃ σ13 c13, den E (.ite (.r l5J11) (.r l5Len)
          (.seq (.asg bV (.bin .mul (.bin .sub (.r l5Len) (.r l5J11)) (.r l5ExtCap)))
          (.seq (bsC aL5ExtKey) (.asg l5Hi1 (.r bLo))))
          (.asg l5Hi1 (.k 0))) σ12 = (.ok σ13, c13) ∧ c13 ≤ 43 * logExt + 25 ∧
        σ13.reg l5Hi1 = hi1 ∧
        (∀ y, y ≠ bV → y ≠ bLo → y ≠ bHi → y ≠ bMid → y ≠ bR → y ≠ l5Hi1 → σ13.reg y = σ12.reg y) ∧
        σ13.arr = σ.arr ∧ σ13.pos = σ.pos := by
    have r11_12 : σ12.reg l5J11 = base := by simp [σ12, σ11, rJ11_10, base, intVal]
    have rLen_12 : σ12.reg l5Len = L := by simp [σ12, σ11, hpre10 l5Len (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hrLenL]
    have e11_12 : ev E σ12 (.r l5J11) = base := by simp [ev, r11_12, Nat.mod_eq_of_lt (lt_trans hbase_lt hP_w)]
    have eLen_12 : ev E σ12 (.r l5Len) = L := by simp [ev, rLen_12, Nat.mod_eq_of_lt (by omega : L < 2 ^ E.w)]
    by_cases hbl : base < L
    · have hv1_w : (L - base) * extCap < 2 ^ E.w := hPext_w (L - base) (by omega)
      set τa := σ12.set bV ((L - base) * extCap)
      have da : den E (.asg bV (.bin .mul (.bin .sub (.r l5Len) (.r l5J11)) (.r l5ExtCap))) σ12 = (.ok τa, 6) := by
        have rEC12 : σ12.reg l5ExtCap = extCap := by
          simp [σ12, σ11, hpre10 l5ExtCap (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hrExtCap, hKlen, extCap, extN]
        simpa [ecost, cc] using al_asg (E := E) (σ := σ12) (x := bV)
          (e := .bin .mul (.bin .sub (.r l5Len) (.r l5J11)) (.r l5ExtCap)) (v := (L - base) * extCap) rfl (by
            simp only [ev, rLen_12, r11_12, rEC12, Nat.mod_eq_of_lt (by omega : L < 2 ^ E.w),
              Nat.mod_eq_of_lt (lt_trans hbase_lt hP_w), Nat.mod_eq_of_lt hExtCap_w]
            rw [opv_sub (x := L) (y := base) (by omega) (by omega),
                opv_mul (x := L - base) (y := extCap) hv1_w, Nat.mod_eq_of_lt hv1_w])
      obtain ⟨τb, cb, db, hcb, hLoB, hfrB, haB, hpB⟩ := bs_den (E := E) aL5ExtKey K ((L - base) * extCap) logExt τa
        hA hw hAext (ArrL.set hArrK12 _ _) hKsort (by simp [τa, σ12, σ11]) (by simp [τa]) hv1_w
        (by simp [τa, σ12]) hLogW hLogExt
      set τc := τb.set l5Hi1 hi1
      have dc : den E (.asg l5Hi1 (.r bLo)) τb = (.ok τc, 2) :=
        al_asg rfl (by simp [ev, hLoB, hi1, Nat.mod_eq_of_lt (by omega : hi1 < 2 ^ E.w)])
      have dite := l5_den_ite_t (s2 := .asg l5Hi1 (.k 0)) (rfl : sf E σ12 (.r l5J11) = true)
        (rfl : sf E σ12 (.r l5Len) = true) (by rw [e11_12, eLen_12]; exact hbl) (den_seq da (den_seq db dc))
      refine ⟨τc, _, dite, by simp only [ecost]; omega, by simp [τc],
        fun y h1 h2 h3 h4 h5 h6 => by simp only [τc, St.set_reg, h6, ↓reduceIte]; rw [hfrB y h2 h3 h4 h5]; simp [τa, h1],
        by rw [show τc.arr = τb.arr from rfl, haB]; exact ha8, by rw [show τc.pos = τb.pos from rfl, hpB]; exact hp8⟩
    · have hhi1_0 : hi1 = 0 := by
        have : L - base = 0 := by omega
        simp [hi1, this]
      have dz : den E (.asg l5Hi1 (.k 0)) σ12 = (.ok (σ12.set l5Hi1 0), 2) := by simp [den, ev, sf, ecost]
      have dite := l5_den_ite_f
        (s1 := .seq (.asg bV (.bin .mul (.bin .sub (.r l5Len) (.r l5J11)) (.r l5ExtCap)))
          (.seq (bsC aL5ExtKey) (.asg l5Hi1 (.r bLo))))
        (rfl : sf E σ12 (.r l5J11) = true) (rfl : sf E σ12 (.r l5Len) = true) (by rw [e11_12, eLen_12]; exact hbl) dz
      refine ⟨σ12.set l5Hi1 0, _, dite, by simp only [ecost]; omega, by simp [hhi1_0],
        fun y _ _ _ _ _ h6 => by simp [h6], ha8, hp8⟩
  -- Query 2: `lo2`
  have hv2_w : (P - base) * extCap < 2 ^ E.w := hPext_w (P - base) (by omega)
  set σ14 := σ13.set bV ((P - base) * extCap)
  have e14 : den E (.asg bV (.bin .mul (.bin .sub (.r l5P) (.r l5J11)) (.r l5ExtCap))) σ13 = (.ok σ14, 6) := by
    have rP13 : σ13.reg l5P = P := by rw [hfr13 l5P (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; simp [σ12, σ11, hpre10 l5P (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hrP]
    have r11_13 : σ13.reg l5J11 = base := by rw [hfr13 l5J11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; simp [σ12, σ11, rJ11_10, base, intVal]
    have rEC13 : σ13.reg l5ExtCap = extCap := by rw [hfr13 l5ExtCap (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; simp [σ12, σ11, hpre10 l5ExtCap (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hrExtCap, hKlen, extCap, extN]
    simpa [ecost, cc] using al_asg (E := E) (σ := σ13) (x := bV)
      (e := .bin .mul (.bin .sub (.r l5P) (.r l5J11)) (.r l5ExtCap)) (v := (P - base) * extCap) rfl (by
        simp only [ev, rP13, r11_13, rEC13, Nat.mod_eq_of_lt hP_w, Nat.mod_eq_of_lt (lt_trans hbase_lt hP_w),
          Nat.mod_eq_of_lt hExtCap_w]
        rw [opv_sub (x := P) (y := base) hbase_lt.le hP_w, opv_mul (x := P - base) (y := extCap) hv2_w, Nat.mod_eq_of_lt hv2_w])
  obtain ⟨σ15, c15, e15, hc15, hLo15, hfr15, ha15, hp15⟩ := bs_den (E := E) aL5ExtKey K ((P - base) * extCap) logExt σ14
    hA hw hAext (fun k hk => by rw [show σ14.arr = σ.arr from ha13]; exact hArrK k hk) hKsort
    (by simp [σ14, hfr13 bN (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), σ12, σ11])
    (by simp [σ14]) hv2_w
    (by simp [σ14, hfr13 bS (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), σ12])
    hLogW hLogExt
  set σ16 := σ15.set l5Lo2 lo2
  have e16 : den E (.asg l5Lo2 (.r bLo)) σ15 = (.ok σ16, 2) :=
    al_asg rfl (by simp [ev, hLo15, lo2, Nat.mod_eq_of_lt (by omega : lo2 < 2 ^ E.w)])
  -- Query 3: `hi2`
  have hv3_w : (P + L - base) * extCap < 2 ^ E.w := hPext_w (P + L - base) (by omega)
  have hfr16 : ∀ y, y ≠ bV → y ≠ bLo → y ≠ bHi → y ≠ bMid → y ≠ bR → y ≠ l5Hi1 → y ≠ l5Lo2 → σ16.reg y = σ12.reg y :=
    fun y h1 h2 h3 h4 h5 h6 h7 => by
      simp only [σ16, St.set_reg, h7, ↓reduceIte]
      rw [hfr15 y h2 h3 h4 h5]; simp only [σ14, St.set_reg, h1, ↓reduceIte]; exact hfr13 y h1 h2 h3 h4 h5 h6
  set σ17 := σ16.set bV ((P + L - base) * extCap)
  have e17 : den E (.asg bV (.bin .mul (.bin .sub (.bin .add (.r l5P) (.r l5Len)) (.r l5J11)) (.r l5ExtCap))) σ16 = (.ok σ17, 8) := by
    have rP16 : σ16.reg l5P = P := by rw [hfr16 l5P (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; simp [σ12, σ11, hpre10 l5P (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hrP]
    have rL16 : σ16.reg l5Len = L := by rw [hfr16 l5Len (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; simp [σ12, σ11, hpre10 l5Len (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hrLenL]
    have r11_16 : σ16.reg l5J11 = base := by rw [hfr16 l5J11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; simp [σ12, σ11, rJ11_10, base, intVal]
    have rEC16 : σ16.reg l5ExtCap = extCap := by rw [hfr16 l5ExtCap (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; simp [σ12, σ11, hpre10 l5ExtCap (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hrExtCap, hKlen, extCap, extN]
    have hPL_w : P + L < 2 ^ E.w := lt_of_le_of_lt (le_trans (by omega : P + L ≤ 2 * P)
      (Nat.le_mul_of_pos_right _ (by omega : 0 < extCap))) h2Pext
    simpa [ecost, cc] using al_asg (E := E) (σ := σ16) (x := bV)
      (e := .bin .mul (.bin .sub (.bin .add (.r l5P) (.r l5Len)) (.r l5J11)) (.r l5ExtCap))
      (v := (P + L - base) * extCap) rfl (by
        simp only [ev, rP16, rL16, r11_16, rEC16, Nat.mod_eq_of_lt hP_w, Nat.mod_eq_of_lt (by omega : L < 2 ^ E.w),
          Nat.mod_eq_of_lt (lt_trans hbase_lt hP_w), Nat.mod_eq_of_lt hExtCap_w]
        rw [opv_add (x := P) (y := L) hPL_w, opv_sub (x := P + L) (y := base) (by omega) hPL_w,
            opv_mul (x := P + L - base) (y := extCap) hv3_w, Nat.mod_eq_of_lt hv3_w])
  obtain ⟨σ18, c18, e18, hc18, hLo18, hfr18, ha18, hp18⟩ := bs_den (E := E) aL5ExtKey K ((P + L - base) * extCap) logExt σ17
    hA hw hAext (fun k hk => by rw [show σ17.arr = σ.arr from by rw [show σ17.arr = σ16.arr from rfl, show σ16.arr = σ15.arr from rfl, ha15, show σ14.arr = σ13.arr from rfl, ha13]]; exact hArrK k hk) hKsort
    (by simp [σ17, hfr16 bN (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), σ12, σ11])
    (by simp [σ17]) hv3_w
    (by simp [σ17, hfr16 bS (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), σ12])
    hLogW hLogExt
  set σ19 := σ18.set l5Hi2 hi2
  have e19 : den E (.asg l5Hi2 (.r bLo)) σ18 = (.ok σ19, 2) :=
    al_asg rfl (by simp [ev, hLo18, hi2, Nat.mod_eq_of_lt (by omega : hi2 < 2 ^ E.w)])
  have hch_len : ch.length = hi1 + (hi2 - lo2) := by
    have h1 : ch.length = (K.take hi1).length + ((K.drop lo2).take (hi2 - lo2)).length := by
      simp only [ch, sideProbeRecs, List.length_map, List.length_append, hKlen]; rfl
    rw [h1, List.length_take, List.length_take, List.length_drop]; omega
  have hHi1_19 : σ19.reg l5Hi1 = hi1 := by
    simp only [σ19, St.set_reg, show l5Hi1 ≠ l5Hi2 by decide, ↓reduceIte]
    rw [hfr18 l5Hi1 (by decide) (by decide) (by decide) (by decide)]
    simp only [σ17, σ16, St.set_reg, show l5Hi1 ≠ bV by decide, show l5Hi1 ≠ l5Lo2 by decide, ↓reduceIte]
    rw [hfr15 l5Hi1 (by decide) (by decide) (by decide) (by decide)]; simp [σ14, hHi1_13]
  have hLo2_19 : σ19.reg l5Lo2 = lo2 := by
    simp only [σ19, St.set_reg, show l5Lo2 ≠ l5Hi2 by decide, ↓reduceIte]
    rw [hfr18 l5Lo2 (by decide) (by decide) (by decide) (by decide)]; simp [σ17, σ16]
  have hHi2_19 : σ19.reg l5Hi2 = hi2 := by simp [σ19]
  set σ20 := σ19.set l5J12 ch.length
  have e20 : den E (.asg l5J12 (.bin .add (.r l5Hi1) (.bin .sub (.r l5Hi2) (.r l5Lo2)))) σ19 = (.ok σ20, 6) := by
    simpa [ecost, cc] using al_asg (E := E) (σ := σ19) (x := l5J12)
      (e := .bin .add (.r l5Hi1) (.bin .sub (.r l5Hi2) (.r l5Lo2))) (v := ch.length) rfl (by
        simp only [ev, hHi1_19, hHi2_19, hLo2_19,
          Nat.mod_eq_of_lt (by omega : hi1 < 2 ^ E.w), Nat.mod_eq_of_lt (by omega : hi2 < 2 ^ E.w),
          Nat.mod_eq_of_lt (by omega : lo2 < 2 ^ E.w)]
        rw [opv_sub (x := hi2) (y := lo2) hlo2_le (by omega), opv_add (x := hi1) (y := hi2 - lo2) (by omega),
            ← hch_len, Nat.mod_eq_of_lt (by omega : ch.length < 2 ^ E.w)])
  have ha20 : σ20.arr = σ.arr := by rw [show σ20.arr = σ18.arr from rfl, ha18, show σ17.arr = σ15.arr from rfl, ha15, show σ14.arr = σ13.arr from rfl, ha13]
  have hp20 : σ20.pos = σ.pos := by rw [show σ20.pos = σ18.pos from rfl, hp18, show σ17.pos = σ15.pos from rfl, hp15, show σ14.pos = σ13.pos from rfl, hp13]
  have hden20 : den E (l5SideProbePreC isRight) σ = (.ok σ20, _) :=
    den_seq hden10 (den_seq e11 (den_seq e12 (den_seq e13 (den_seq e14 (den_seq e15
      (den_seq e16 (den_seq e17 (den_seq e18 (den_seq e19 e20)))))))))
  have rJ3_20 : σ20.reg l5J3 = intVal := by
    simp only [σ20, σ19, St.set_reg, show l5J3 ≠ l5J12 by decide, show l5J3 ≠ l5Hi2 by decide, ↓reduceIte]
    rw [hfr18 l5J3 (by decide) (by decide) (by decide) (by decide)]; simp only [σ17, St.set_reg, show l5J3 ≠ bV by decide, ↓reduceIte]
    rw [hfr16 l5J3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; simp [σ12, σ11, rJ3_10, intVal]
  have rJ5_20 : σ20.reg l5J5 = sigW / 2 ^ m := by
    simp only [σ20, σ19, St.set_reg, show l5J5 ≠ l5J12 by decide, show l5J5 ≠ l5Hi2 by decide, ↓reduceIte]
    rw [hfr18 l5J5 (by decide) (by decide) (by decide) (by decide)]; simp only [σ17, St.set_reg, show l5J5 ≠ bV by decide, ↓reduceIte]
    rw [hfr16 l5J5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
    simp [σ12, σ11, rJ5_10]
  have rJ6_20 : σ20.reg l5J6 = sigW % 2 ^ m := by
    simp only [σ20, σ19, St.set_reg, show l5J6 ≠ l5J12 by decide, show l5J6 ≠ l5Hi2 by decide, ↓reduceIte]
    rw [hfr18 l5J6 (by decide) (by decide) (by decide) (by decide)]; simp only [σ17, St.set_reg, show l5J6 ≠ bV by decide, ↓reduceIte]
    rw [hfr16 l5J6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
    simp [σ12, σ11, rJ6_10]
  refine ⟨σ20, _, hden20, by omega, hIntLe, hhi1_le, hlo2_le, hhi2_le, hch_len,
    rJ3_20, rJ5_20, rJ6_20, by simp [σ20, hHi1_19], by simp [σ20, hLo2_19], by simp [σ20, hHi2_19], by simp [σ20],
    fun y hy => den_frame (E := E) (l5SideProbePreC isRight) σ σ20 (by rw [hden20]) y hy, ha20, hp20⟩

/-- Factored single-probe execution `l5SideProbeC_den`: executes `l5SideProbeC` for one `(xPos, sigW)`,
matching one step of `budgetAccum` with amortized cost `≤ 45 * m + 150 * logExt + 160 + 62 * emitted`. -/
private theorem l5SideProbeC_den (isRight : Bool) (aOutKey aOutDat rLenOut : ℕ)
    (n m baseM eStart eLen W Tgt P a s_sh L cap logExt tot xPos sigIdx sigW : ℕ)
    (c : ℕ → ℕ) (LSum csX K : List ℕ) (acc : List (ℕ × ℕ)) (σ : St)
    (hOut : (aOutKey = aL5RLKey ∧ aOutDat = aL5RLDat) ∨ (aOutKey = aL5RRKey ∧ aOutDat = aL5RRDat))
    (hrLen : rLenOut = l5LenL ∨ rLenOut = l5LenR)
    (hA : 1 ≤ E.A) (hw : 1 ≤ E.w) (hmw : m < E.w) (hbm : baseM + m ≤ n)
    (hP : 0 < P) (haP : a < P) (hsP : s_sh < P) (hLP : L ≤ P) (hPP : P * P < 2 ^ E.w)
    (h2Pext : 2 * P * (LSum.length * 2 ^ eLen + 1) < 2 ^ E.w)
    (hKlen : K.length = LSum.length * 2 ^ eLen) (hKsort : K.Pairwise (· ≤ ·)) (hKnd : K.Nodup)
    (hKdiv : ∀ k ∈ K, k / (LSum.length * 2 ^ eLen + 1) < P)
    (hKmod : ∀ k ∈ K, k % (LSum.length * 2 ^ eLen + 1) < LSum.length * 2 ^ eLen)
    (hLogExt : K.length < 2 ^ logExt) (hLogW : logExt < 2 ^ E.w)
    (hAext : E.A * (2 * K.length + 2) ≤ 2 ^ (E.w - 1))
    (hAcap : E.A * (cap + 1) ≤ 2 ^ (E.w - 1))
    (hAn : E.A * (n + 1) ≤ 2 ^ (E.w - 1))
    (hAsig : E.A * (sigIdx + 1) ≤ 2 ^ (E.w - 1))
    (hCapExtW : cap + 1 + K.length < 2 ^ E.w)
    (hKeyW : Tgt + 5 * W < 2 ^ E.w)
    (hDatW : (LSum.length * 2 ^ eLen + 1) * 2 ^ m * 2 ^ m * 2 ^ m < 2 ^ E.w)
    (hSumW : (∑ j ∈ range n, c j) ≤ W)
    (hRawLe : ∀ u < LSum.length, ∀ bMask < 2 ^ eLen, LSum.getD u 0 + blkMaskSum c eStart eLen bMask ≤ W)
    (hXPosLe : sideXSum c baseM csX xPos + sidePosSum c baseM m (sigW % 2 ^ m) ≤ W)
    (hNegLe : sideNegSum c baseM m (sigW / 2 ^ m) (sigW % 2 ^ m) ≤ W)
    (hxM_lt : sideXMask csX xPos < 2 ^ m)
    (hSigW_lt : sigW < 2 ^ m * 2 ^ m) (hSigW_w : sigW < 2 ^ E.w)
    (hAccLe : acc.length ≤ tot) (hTotLe : tot ≤ cap + 1)
    (hrM : σ.reg l5m = m) (hrBase : σ.reg l5Base = baseM) (hrW : σ.reg l5Wtot = W)
    (hrPowM : σ.reg l5PowM = 2 ^ m) (hrTgt : σ.reg l5Tgt = Tgt)
    (hrP : σ.reg l5P = P) (hrA : σ.reg l5A = a) (hrSsh : σ.reg l5Ssh = s_sh) (hrLenL : σ.reg l5Len = L)
    (hrExtN : σ.reg l5ExtN = K.length) (hrExtCap : σ.reg l5ExtCap = K.length + 1)
    (hrLog : σ.reg l5LogExt = logExt) (hrCap : σ.reg l5Cap = cap)
    (hrJ1 : σ.reg l5J1 = sigIdx) (hrJ4 : σ.reg l5J4 = sideXMask csX xPos)
    (hrJ8 : σ.reg l5J8 = sideXSum c baseM csX xPos)
    (hrOutL : σ.reg rLenOut = acc.length) (hrTot : σ.reg l5Tot = tot)
    (hSigArr : σ.arr aL5Sig0 sigIdx = sigW)
    (hArrK : ArrL aL5ExtKey K σ)
    (hArrV : ∀ idx < LSum.length * 2 ^ eLen, σ.arr aL5ExtVal idx = l5ExtValFn isRight W eStart eLen c LSum idx)
    (hOutK : ArrL aOutKey (acc.map Prod.fst) σ) (hOutD : ArrL aOutDat (acc.map Prod.snd) σ)
    (hc : ∀ j < n, σ.arr aL5W j = c j) :
    let ch := sideProbeRecs isRight W Tgt P a s_sh L eStart eLen baseM m c LSum csX K xPos sigW
    let next := if cap < tot + ch.length then (acc, cap + 1) else (acc ++ ch, tot + ch.length)
    ∃ τ c', den E (l5SideProbeC isRight aOutKey aOutDat rLenOut) σ = (.ok τ, c') ∧
      c' ≤ 45 * m + 150 * logExt + 160 + 62 * (next.1.length - acc.length) ∧
      ArrL aOutKey (next.1.map Prod.fst) τ ∧ ArrL aOutDat (next.1.map Prod.snd) τ ∧
      τ.reg rLenOut = next.1.length ∧ τ.reg l5Tot = next.2 ∧
      (∀ y, y ∉ wr (l5SideProbeC isRight aOutKey aOutDat rLenOut) → τ.reg y = σ.reg y) ∧
      (∀ arr, arr ≠ aOutKey → arr ≠ aOutDat → τ.arr arr = σ.arr arr) ∧ τ.pos = σ.pos := by
  intro ch next
  set B := 2 ^ m
  set extN := LSum.length * 2 ^ eLen
  set extCap := extN + 1
  set Sm := sigW / B
  set Pm := sigW % B
  set intVal := sideIntVal isRight W Tgt baseM m c csX xPos sigW
  set base := (a * (intVal % P) + s_sh) % P
  set hi1 := (K.filter (· < (L - base) * extCap)).length
  set lo2 := (K.filter (· < (P - base) * extCap)).length
  set hi2 := (K.filter (· < (P + L - base) * extCap)).length
  have h1w : 1 < 2 ^ E.w := lt_of_lt_of_le (by norm_num) (Nat.pow_le_pow_right (by norm_num) hw)
  have hSm_lt : Sm < B := Nat.div_lt_of_lt_mul hSigW_lt
  have hPm_lt : Pm < B := Nat.mod_lt sigW (Nat.two_pow_pos m)
  have hCap_w : cap + 1 < 2 ^ E.w := by
    have : cap + 1 ≤ 2 ^ (E.w - 1) := le_trans (Nat.le_mul_of_pos_left _ hA) hAcap
    have : 2 ^ (E.w - 1) < 2 ^ E.w := Nat.pow_lt_pow_right (by norm_num) (by omega)
    omega
  obtain ⟨σ20, c20, hden20, hc20, hIntLe, hhi1_le, hlo2_le, hhi2_le, hch_len,
      rJ3_20, rJ5_20, rJ6_20, hHi1_20, hLo2_20, hHi2_20, rJ12_20, hfr20, ha20, hp20⟩ :=
    l5SideProbePre_den (E := E) isRight n m baseM eStart eLen W Tgt P a s_sh L logExt xPos sigIdx sigW
      c LSum csX K σ hA hw hmw hbm hP haP hsP hLP hPP h2Pext hKlen hKsort hKnd hKdiv hLogExt hLogW
      hAext hAn hAsig hKeyW hSumW hXPosLe hNegLe hSigW_lt hSigW_w hrM hrBase hrW hrPowM hrTgt hrP hrA
      hrSsh hrLenL hrExtN hrExtCap hrLog hrJ1 hrJ8 hSigArr hArrK hc
  change hi1 ≤ lo2 at hhi1_le
  change lo2 ≤ hi2 at hlo2_le
  change hi2 ≤ K.length at hhi2_le
  change ch.length = hi1 + (hi2 - lo2) at hch_len
  change σ20.reg l5Hi1 = hi1 at hHi1_20
  change σ20.reg l5Lo2 = lo2 at hLo2_20
  change σ20.reg l5Hi2 = hi2 at hHi2_20
  change σ20.reg l5J12 = ch.length at rJ12_20
  have hfr20_in : ∀ r, r ∈ [l5Cap, l5Tot, l5ExtCap, l5PowM, l5J4, rLenOut] → r ∉ wr (l5SideProbePreC isRight) := by
    intro r hr
    have hall : ([l5Cap, l5Tot, l5ExtCap, l5PowM, l5J4, rLenOut]).all
        (fun x => decide (x ∉ wr (l5SideProbePreC isRight))) = true := by
      cases isRight <;> rcases hrLen with rfl | rfl <;> decide +kernel
    exact of_decide_eq_true (List.all_eq_true.mp hall r hr)
  have rCap20 : σ20.reg l5Cap = cap := by rw [hfr20 l5Cap (hfr20_in l5Cap (by simp)), hrCap]
  have rTot20 : σ20.reg l5Tot = tot := by rw [hfr20 l5Tot (hfr20_in l5Tot (by simp)), hrTot]
  have hrOut20 : σ20.reg rLenOut = acc.length := by rw [hfr20 rLenOut (hfr20_in rLenOut (by simp)), hrOutL]
  have eCap20 : ev E σ20 (.r l5Cap) = cap := by simp [ev, rCap20, Nat.mod_eq_of_lt (by omega : cap < 2 ^ E.w)]
  have eAdd20 : ev E σ20 (.bin .add (.r l5Tot) (.r l5J12)) = tot + ch.length := by
    simp only [ev, rTot20, rJ12_20, Nat.mod_eq_of_lt (by omega : tot < 2 ^ E.w), Nat.mod_eq_of_lt (by omega : ch.length < 2 ^ E.w)]
    exact opv_add (by omega)
  by_cases hov : cap < tot + ch.length
  · set σ21 := σ20.set l5Tot (cap + 1)
    have d21 : den E (.asg l5Tot (.bin .add (.r l5Cap) (.k 1))) σ20 = (.ok σ21, 6) := by
      simpa [ecost, cc] using al_asg (E := E) (σ := σ20) (x := l5Tot) (e := .bin .add (.r l5Cap) (.k 1))
        (v := cap + 1) rfl (by
          simp only [ev, rCap20, Nat.mod_eq_of_lt (by omega : cap < 2 ^ E.w), Nat.mod_eq_of_lt h1w]
          rw [opv_add (x := cap) (y := 1) hCap_w, Nat.mod_eq_of_lt hCap_w])
    have dite := l5_den_ite_t (s2 := .seq (.asg l5Lo1 (.k 0))
        (.seq (l5EmitRangeC aOutKey aOutDat rLenOut l5Lo1 l5Hi1) (l5EmitRangeC aOutKey aOutDat rLenOut l5Lo2 l5Hi2)))
      (rfl : sf E σ20 (.r l5Cap) = true) (rfl : sf E σ20 (.bin .add (.r l5Tot) (.r l5J12)) = true)
      (by rw [eCap20, eAdd20]; exact hov) d21
    have hall : den E (l5SideProbeC isRight aOutKey aOutDat rLenOut) σ = (.ok σ21, _) := den_seq hden20 dite
    refine ⟨σ21, _, hall, by simp only [next, if_pos hov, Nat.sub_self, mul_zero, add_zero, ecost]; omega,
      by simp only [next, if_pos hov]; intro k hk; rw [show σ21.arr = σ.arr from ha20]; exact hOutK k hk,
      by simp only [next, if_pos hov]; intro k hk; rw [show σ21.arr = σ.arr from ha20]; exact hOutD k hk,
      by simp only [next, if_pos hov, σ21, St.set_reg]; rcases hrLen with rfl | rfl <;> simp [hrOut20],
      by simp only [next, if_pos hov, σ21, St.set_reg, ↓reduceIte],
      fun y hy => den_frame (E := E) (l5SideProbeC isRight aOutKey aOutDat rLenOut) σ σ21 (by rw [hall]) y hy,
      fun arr _ _ => by rw [show σ21.arr = σ.arr from ha20], hp20⟩
  · have hAext1 : E.A * (extN + 1) ≤ 2 ^ (E.w - 1) := le_trans (Nat.mul_le_mul_left _ (by omega)) hAext
    set σ21 := σ20.set l5Lo1 0
    have d21 : den E (.asg l5Lo1 (.k 0)) σ20 = (.ok σ21, 2) := by simp [den, ev, sf, ecost, σ21]
    have rEC21 : σ21.reg l5ExtCap = extCap := by simp [σ21, hfr20 l5ExtCap (hfr20_in l5ExtCap (by simp)), hrExtCap, hKlen, extCap, extN]
    have rPM21 : σ21.reg l5PowM = B := by simp [σ21, hfr20 l5PowM (hfr20_in l5PowM (by simp)), hrPowM, B]
    have rJ3_21 : σ21.reg l5J3 = intVal := by simp [σ21, rJ3_20, intVal]
    have rJ4_21 : σ21.reg l5J4 = sideXMask csX xPos := by simp [σ21, hfr20 l5J4 (hfr20_in l5J4 (by simp)), hrJ4]
    have rJ5_21 : σ21.reg l5J5 = Sm := by simp [σ21, rJ5_20, Sm, B]
    have rJ6_21 : σ21.reg l5J6 = Pm := by simp [σ21, rJ6_20, Pm, B]
    obtain ⟨σ22, c22, d22, hc22, hOK22, hOD22, hL22, hT22, hfr22, ha22, hp22⟩ :=
      l5EmitRangeC_den (E := E) isRight aOutKey aOutDat rLenOut l5Lo1 l5Hi1 W Tgt eStart eLen baseM m 0 hi1 tot cap xPos sigW
        c LSum csX K acc σ21 hOut hrLen (Or.inl ⟨rfl, rfl⟩) hA hw hmw (Nat.zero_le hi1) (by omega) hKlen hKmod hAccLe
        (by omega) hAcap hAext1 hKeyW hDatW hRawLe hIntLe hxM_lt hSm_lt hPm_lt
        (by simp [σ21]) (by simp [σ21, hHi1_20]) rEC21 rPM21 rJ3_21 rJ4_21 rJ5_21 rJ6_21
        (by rcases hrLen with rfl | rfl <;> simp [σ21, hrOut20]) (by simp [σ21, rTot20])
        (fun k hk => by rw [show σ21.arr = σ.arr from ha20]; exact hArrK k hk)
        (fun idx hidx => by rw [show σ21.arr = σ.arr from ha20]; exact hArrV idx hidx)
        (fun k hk => by rw [show σ21.arr = σ.arr from ha20]; exact hOutK k hk)
        (fun k hk => by rw [show σ21.arr = σ.arr from ha20]; exact hOutD k hk)
    set emSlice1 := ((K.drop 0).take (hi1 - 0)).map (sidePackRec isRight W Tgt eStart eLen baseM m extCap c LSum csX xPos sigW)
    have hfr22_in : ∀ r, r ∈ [l5Lo2, l5Hi2, l5ExtCap, l5PowM, l5J3, l5J4, l5J5, l5J6] →
        r ∉ wr (l5EmitRangeC aOutKey aOutDat rLenOut l5Lo1 l5Hi1) := by
      intro r hr
      have hwr : wr (l5EmitRangeC aOutKey aOutDat rLenOut l5Lo1 l5Hi1) =
          wr (l5EmitRangeC 0 0 rLenOut l5Lo1 l5Hi1) := rfl
      rw [hwr]
      have hall : ([l5Lo2, l5Hi2, l5ExtCap, l5PowM, l5J3, l5J4, l5J5, l5J6]).all
          (fun x => decide (x ∉ wr (l5EmitRangeC 0 0 rLenOut l5Lo1 l5Hi1))) = true := by
        rcases hrLen with rfl | rfl <;> decide +kernel
      exact of_decide_eq_true (List.all_eq_true.mp hall r hr)
    have hOut_ne_ext : aL5ExtKey ≠ aOutKey ∧ aL5ExtKey ≠ aOutDat ∧ aL5ExtVal ≠ aOutKey ∧ aL5ExtVal ≠ aOutDat := by
      rcases hOut with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> refine ⟨by decide, by decide, by decide, by decide⟩
    have hem1_len : emSlice1.length = hi1 := by simp [emSlice1]; omega
    obtain ⟨σ23, c23, d23, hc23, hOK23, hOD23, hL23, hT23, hfr23, ha23, hp23⟩ :=
      l5EmitRangeC_den (E := E) isRight aOutKey aOutDat rLenOut l5Lo2 l5Hi2 W Tgt eStart eLen baseM m lo2 hi2 (tot + hi1) cap xPos sigW
        c LSum csX K (acc ++ emSlice1) σ22 hOut hrLen (Or.inr ⟨rfl, rfl⟩) hA hw hmw hlo2_le hhi2_le hKlen hKmod
        (by rw [List.length_append, hem1_len]; omega) (by omega) hAcap hAext1 hKeyW hDatW hRawLe hIntLe hxM_lt hSm_lt hPm_lt
        (by rw [hfr22 l5Lo2 (hfr22_in l5Lo2 (by simp))]; simp [σ21, hLo2_20])
        (by rw [hfr22 l5Hi2 (hfr22_in l5Hi2 (by simp))]; simp [σ21, hHi2_20])
        (by rw [hfr22 l5ExtCap (hfr22_in l5ExtCap (by simp))]; exact rEC21)
        (by rw [hfr22 l5PowM (hfr22_in l5PowM (by simp))]; exact rPM21)
        (by rw [hfr22 l5J3 (hfr22_in l5J3 (by simp))]; exact rJ3_21)
        (by rw [hfr22 l5J4 (hfr22_in l5J4 (by simp))]; exact rJ4_21)
        (by rw [hfr22 l5J5 (hfr22_in l5J5 (by simp))]; exact rJ5_21)
        (by rw [hfr22 l5J6 (hfr22_in l5J6 (by simp))]; exact rJ6_21)
        (by rw [List.length_append, hem1_len]; simpa using hL22) (by simpa using hT22)
        (fun k hk => by rw [ha22 aL5ExtKey hOut_ne_ext.1 hOut_ne_ext.2.1, show σ21.arr = σ.arr from ha20]; exact hArrK k hk)
        (fun idx hidx => by rw [ha22 aL5ExtVal hOut_ne_ext.2.2.1 hOut_ne_ext.2.2.2, show σ21.arr = σ.arr from ha20]; exact hArrV idx hidx)
        hOK22 hOD22
    have hch_eq : emSlice1 ++ ((K.drop lo2).take (hi2 - lo2)).map (sidePackRec isRight W Tgt eStart eLen baseM m extCap c LSum csX xPos sigW) = ch := by
      simp only [emSlice1, ch, sideProbeRecs, List.drop_zero, Nat.sub_zero, ← List.map_append, hKlen, extCap, extN,
        intVal, base, hi1, lo2, hi2]
    have dite := l5_den_ite_f (s1 := .asg l5Tot (.bin .add (.r l5Cap) (.k 1)))
      (rfl : sf E σ20 (.r l5Cap) = true) (rfl : sf E σ20 (.bin .add (.r l5Tot) (.r l5J12)) = true)
      (by rw [eCap20, eAdd20]; exact hov) (den_seq d21 (den_seq d22 d23))
    have hall : den E (l5SideProbeC isRight aOutKey aOutDat rLenOut) σ = (.ok σ23, _) := den_seq hden20 dite
    have hnext_eq : next = (acc ++ ch, tot + ch.length) := by simp [next, if_neg hov]
    refine ⟨σ23, _, hall, ?_,
      by rw [hnext_eq, ← hch_eq, ← List.append_assoc]; exact hOK23,
      by rw [hnext_eq, ← hch_eq, ← List.append_assoc]; exact hOD23,
      by rw [hnext_eq, List.length_append, hch_len, hL23, List.length_append, hem1_len]; omega,
      by rw [hnext_eq, hch_len, hT23]; omega,
      fun y hy => den_frame (E := E) (l5SideProbeC isRight aOutKey aOutDat rLenOut) σ σ23 (by rw [hall]) y hy,
      fun arr h1 h2 => by rw [ha23 arr h1 h2, ha22 arr h1 h2, show σ21.arr = σ.arr from ha20],
      by rw [hp23, hp22]; exact hp20⟩
    have hdiff_len : next.1.length - acc.length = hi1 + (hi2 - lo2) := by
      rw [hnext_eq, List.length_append, hch_len]; omega
    rw [hdiff_len]; simp only [ecost]; omega

/-- Full online-budgeted side builder execution theorem `l5SideC_den` with amortized `O(probes * n + cap)` cost. -/
theorem l5SideC_den (isRight : Bool) (aSum aCoordsX aCoordsSig aOutKey aOutDat rLenOut : ℕ)
    (n m blkM eStart eLen jSide W Tgt P a s_sh L cap logExt tot0 : ℕ)
    (c : ℕ → ℕ) (LSum csX csSig : List ℕ) (σ : St)
    (hSum : aSum = aL5SumA ∨ aSum = aL5SumB)
    (hCoords : (aCoordsX = aL5M1 ∧ aCoordsSig = aL5M2) ∨ (aCoordsX = aL5M2 ∧ aCoordsSig = aL5M1))
    (hOut : (aOutKey = aL5RLKey ∧ aOutDat = aL5RLDat) ∨ (aOutKey = aL5RRKey ∧ aOutDat = aL5RRDat))
    (hrLen : rLenOut = l5LenL ∨ rLenOut = l5LenR)
    (hA : 1 ≤ E.A) (hw : 1 ≤ E.w) (hmw : m < E.w) (hblkM_w : blkM < 2 ^ E.w) (hbm : blkM * m + m ≤ n) (heN : eStart + eLen ≤ n)
    (hP : 0 < P) (haP : a < P) (hsP : s_sh < P) (hLP : L ≤ P) (hLpos : 0 < LSum.length)
    (hPP : P * P < 2 ^ E.w) (h2Pext : 2 * P * (LSum.length * 2 ^ eLen + 1) < 2 ^ E.w)
    (hZw : (jSide + 2) * (2 ^ m * 2 ^ m) < 2 ^ E.w)
    (hLogExt : LSum.length * 2 ^ eLen < 2 ^ logExt) (hLogW : logExt < 2 ^ E.w)
    (hAext : E.A * (4 * (LSum.length * 2 ^ eLen) + 4) ≤ 2 ^ (E.w - 1))
    (hAsigMax : E.A * ((∑ r ∈ range (jSide + 1), csSig.length.choose r * 2 ^ r) + 2) ≤ 2 ^ (E.w - 1))
    (hAcap : E.A * (cap + 1) ≤ 2 ^ (E.w - 1))
    (hAn : E.A * (n + 1) ≤ 2 ^ (E.w - 1))
    (hCapExtW : cap + 1 + LSum.length * 2 ^ eLen < 2 ^ E.w)
    (hKeyW : Tgt + 5 * W < 2 ^ E.w)
    (hDatW : (LSum.length * 2 ^ eLen + 1) * 2 ^ m * 2 ^ m * 2 ^ m < 2 ^ E.w)
    (hndX : csX.Nodup) (hltX : ∀ d ∈ csX, d < m)
    (hndSig : csSig.Nodup) (hltSig : ∀ d ∈ csSig, d < m)
    (hDisjXSig : ∀ d, d ∈ csX → d ∈ csSig → False)
    (hSumW : (∑ j ∈ range n, c j) ≤ W)
    (hRawLe : ∀ u < LSum.length, ∀ bMask < 2 ^ eLen, LSum.getD u 0 + blkMaskSum c eStart eLen bMask ≤ W)
    (hTot0 : tot0 ≤ cap + 1)
    (hrM : σ.reg l5m = m) (hrRM : σ.reg l5RM = blkM) (hrW : σ.reg l5Wtot = W)
    (hrPowM : σ.reg l5PowM = 2 ^ m) (hrTgt : σ.reg l5Tgt = Tgt)
    (hrP : σ.reg l5P = P) (hrA : σ.reg l5A = a) (hrSsh : σ.reg l5Ssh = s_sh) (hrLenL : σ.reg l5Len = L)
    (hrLog : σ.reg l5LogExt = logExt) (hrCap : σ.reg l5Cap = cap) (hrTot : σ.reg l5Tot = tot0)
    (hrT0 : σ.reg l5T0 = LSum.length) (hrT1 : σ.reg l5T1 = eStart) (hrT2 : σ.reg l5T2 = eLen)
    (hrT3 : σ.reg l5T3 = csX.length) (hrT4 : σ.reg l5T4 = csSig.length) (hrT5 : σ.reg l5T5 = jSide)
    (hArrSum : ArrL aSum LSum σ) (hArrX : ArrL aCoordsX csX σ) (hArrSig : ArrL aCoordsSig csSig σ)
    (hc : ∀ j < n, σ.arr aL5W j = c j) :
    let extN := LSum.length * 2 ^ eLen
    let maxSig := ∑ r ∈ range (jSide + 1), csSig.length.choose r * 2 ^ r
    ∃ τ c_st K, den E (l5SideC isRight aSum aCoordsX aCoordsSig aOutKey aOutDat rLenOut) σ = (.ok τ, c_st) ∧
      K.Perm (l5ExtKeysRaw isRight W P a eStart eLen c LSum) ∧ K.Pairwise (· ≤ ·) ∧ K.Nodup ∧
      let allRecs := sideAllRecs isRight W Tgt P a s_sh L eStart eLen (blkM * m) m jSide c LSum csX csSig K
      let chunks := (List.range (2 ^ csX.length)).flatMap fun xPos =>
        (sigOut (2 ^ m) jSide csSig).map fun sigW =>
          sideProbeRecs isRight W Tgt P a s_sh L eStart eLen (blkM * m) m c LSum csX K xPos sigW
      let res := budgetAccum cap ([], tot0) chunks
      c_st ≤ extN * (26 * eLen + 56) + 300 * (extN * (Nat.log 2 extN + 1) + 1) +
        (csSig.length + 1) * (100 * maxSig + 40) +
        2 ^ csX.length * (42 * csX.length + 30 + (sigOut (2 ^ m) jSide csSig).length * (45 * m + 150 * logExt + 165)) +
        62 * res.1.length + 160 ∧
      ArrL aOutKey (res.1.map Prod.fst) τ ∧ ArrL aOutDat (res.1.map Prod.snd) τ ∧
      τ.reg rLenOut = res.1.length ∧ τ.reg l5Tot = res.2 ∧
      res.1.length ≤ cap - tot0 ∧ res.2 ≤ cap + 1 ∧
      (∀ rec ∈ res.1, rec ∈ allRecs) ∧
      (tot0 + allRecs.length ≤ cap → res.1 = allRecs ∧ res.2 = tot0 + allRecs.length) ∧
      (cap < tot0 + allRecs.length → res.2 = cap + 1) ∧
      (∀ y, y ∉ wr (l5SideC isRight aSum aCoordsX aCoordsSig aOutKey aOutDat rLenOut) → τ.reg y = σ.reg y) ∧
      (∀ arr, arr ≠ aL5ExtVal → arr ≠ aL5ExtKey → arr ≠ aL5Tmp → arr ≠ aL5Sig0 → arr ≠ aL5Sig1 →
        arr ≠ aOutKey → arr ≠ aOutDat → τ.arr arr = σ.arr arr) ∧ τ.pos = σ.pos := by
  intro extN maxSig
  set B := 2 ^ m
  set baseM := blkM * m
  set sigs := sigOut B jSide csSig
  have h1w : 1 < 2 ^ E.w := lt_of_lt_of_le (by norm_num) (Nat.pow_le_pow_right (by norm_num) hw)
  have hB_lt : B < 2 ^ E.w := Nat.pow_lt_pow_right (by norm_num) hmw
  have hm_w : m < 2 ^ E.w := lt_trans (Nat.lt_two_pow_self (n := m)) hB_lt
  have hW_lt : W < 2 ^ E.w := by omega
  have hnw : n < 2 ^ E.w := by
    have : n + 1 ≤ 2 ^ (E.w - 1) := le_trans (Nat.le_mul_of_pos_left _ hA) hAn
    have : 2 ^ (E.w - 1) < 2 ^ E.w := Nat.pow_lt_pow_right (by norm_num) (by omega)
    omega
  have hcsX_le : csX.length ≤ m := by
    have hsub : csX.toFinset ⊆ range m := fun d hd => mem_range.mpr (hltX d (List.mem_toFinset.mp hd))
    have := card_le_card hsub; rwa [card_range, List.toFinset_card_of_nodup hndX] at this
  have hcsSig_le : csSig.length ≤ m := by
    have hsub : csSig.toFinset ⊆ range m := fun d hd => mem_range.mpr (hltSig d (List.mem_toFinset.mp hd))
    have := card_le_card hsub; rwa [card_range, List.toFinset_card_of_nodup hndSig] at this
  have h2X_lt : 2 ^ csX.length < 2 ^ E.w := lt_of_le_of_lt (Nat.pow_le_pow_right (by norm_num) hcsX_le) hB_lt
  have hPext : P * (extN + 1) < 2 ^ E.w := lt_of_le_of_lt (Nat.mul_le_mul_right _ (by omega : P ≤ 2 * P)) h2Pext
  have hSum_ne : aSum ≠ aL5ExtVal ∧ aSum ≠ aL5ExtKey ∧ aSum ≠ aL5Tmp := by
    rcases hSum with rfl | rfl <;> refine ⟨by decide, by decide, by decide⟩
  have hCoords_ne : aCoordsSig ≠ aL5Sig0 ∧ aCoordsSig ≠ aL5Sig1 ∧ aCoordsSig ≠ aL5ExtVal ∧
      aCoordsSig ≠ aL5ExtKey ∧ aCoordsSig ≠ aL5Tmp ∧ aCoordsX ≠ aL5ExtVal ∧ aCoordsX ≠ aL5ExtKey ∧
      aCoordsX ≠ aL5Tmp ∧ aCoordsX ≠ aL5Sig0 ∧ aCoordsX ≠ aL5Sig1 := by
    rcases hCoords with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩
  -- Step 1: `l5ExtC`
  obtain ⟨σ1, c1, K, e1, hc1, _, hExtN1, hExtCap1, hArrK1, hKperm, hKsort, hKnd, hArrV1, hfr1, ha1, hp1⟩ :=
    l5ExtC_den (E := E) isRight aSum n eStart eLen W P a c LSum σ hSum_ne.1 hSum_ne.2.1 hSum_ne.2.2
      hA hw hP haP hLpos hPP hPext hAext hAn heN hW_lt hSumW hRawLe hrT0 hrT1 hrT2 hrW hrP hrA hArrSum hc
  have hKlen : K.length = extN := by rw [hKperm.length_eq]; simp [l5ExtKeysRaw, extN]
  have hKdiv : ∀ k ∈ K, k / (extN + 1) < P := fun k hk => by
    have hk' := hKperm.subset hk
    simp only [l5ExtKeysRaw, List.mem_map, List.mem_range] at hk'
    obtain ⟨idx, hidx, rfl⟩ := hk'
    have h1 : ((a * (l5ExtValFn isRight W eStart eLen c LSum idx % P)) % P) * (extN + 1) + idx =
        idx + (extN + 1) * ((a * (l5ExtValFn isRight W eStart eLen c LSum idx % P)) % P) := by ring
    rw [h1, Nat.add_mul_div_left _ _ (by omega : 0 < extN + 1), Nat.div_eq_of_lt (by omega : idx < extN + 1), zero_add]
    exact Nat.mod_lt _ hP
  have hKmod : ∀ k ∈ K, k % (extN + 1) < extN := fun k hk => by
    have hk' := hKperm.subset hk
    simp only [l5ExtKeysRaw, List.mem_map, List.mem_range] at hk'
    obtain ⟨idx, hidx, rfl⟩ := hk'
    rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega : idx < extN + 1)]; exact hidx
  have hfr1_in : ∀ r, r ∈ [l5m, l5RM, l5Wtot, l5PowM, l5Tgt, l5P, l5A, l5Ssh, l5Len, l5LogExt, l5Cap, l5Tot,
      l5T3, l5T4, l5T5] → r ∉ wr (l5ExtC isRight aSum) := by
    intro r hr
    have hwr : wr (l5ExtC isRight aSum) = wr (l5ExtC isRight 0) := by cases isRight <;> rfl
    rw [hwr]
    have hall : ([l5m, l5RM, l5Wtot, l5PowM, l5Tgt, l5P, l5A, l5Ssh, l5Len, l5LogExt, l5Cap, l5Tot,
        l5T3, l5T4, l5T5]).all (fun x => decide (x ∉ wr (l5ExtC isRight 0))) = true := by
      cases isRight <;> decide +kernel
    exact of_decide_eq_true (List.all_eq_true.mp hall r hr)
  -- Steps 2..4: `l5U := l5T4; l5V := l5T5; l5SignedC aCoordsSig`
  set σ2 := σ1.set l5U csSig.length
  have e2 : den E (.asg l5U (.r l5T4)) σ1 = (.ok σ2, 2) :=
    al_asg rfl (by simp only [ev, hfr1 l5T4 (hfr1_in l5T4 (by simp)), hrT4, Nat.mod_eq_of_lt (by omega : csSig.length < 2 ^ E.w)])
  set σ3 := σ2.set l5V jSide
  have hjSide_w : jSide < 2 ^ E.w := lt_of_le_of_lt (by
    have hZ0 : 0 < B * B := Nat.mul_pos (Nat.two_pow_pos m) (Nat.two_pow_pos m)
    calc jSide ≤ jSide + 2 := by omega
      _ ≤ (jSide + 2) * (B * B) := Nat.le_mul_of_pos_right _ hZ0) hZw
  have e3 : den E (.asg l5V (.r l5T5)) σ2 = (.ok σ3, 2) :=
    al_asg rfl (by simp only [ev, σ2, St.set_reg, show l5T5 ≠ l5U by decide, ↓reduceIte,
      hfr1 l5T5 (hfr1_in l5T5 (by simp)), hrT5, Nat.mod_eq_of_lt hjSide_w])
  obtain ⟨σ4, c4, e4, hc4, hArrSig4, hSigN4, hfr4, ha4, hp4⟩ :=
    l5SignedC_den (E := E) aCoordsSig m jSide csSig σ3 hCoords_ne.1 hCoords_ne.2.1 hA hw hmw hndSig hltSig
      hZw hAsigMax (le_trans (Nat.mul_le_mul_left _ (by omega)) hAn)
      (by simp [σ3, σ2, hfr1 l5PowM (hfr1_in l5PowM (by simp)), hrPowM, B])
      (by simp [σ3, σ2]) (by simp [σ3])
      (fun k hk => by rw [show σ3.arr aCoordsSig = σ.arr aCoordsSig from ha1 aCoordsSig hCoords_ne.2.2.1 hCoords_ne.2.2.2.1 hCoords_ne.2.2.2.2.1]; exact hArrSig k hk)
  have hfr4_in : ∀ r, r ∈ [l5m, l5RM, l5Wtot, l5PowM, l5Tgt, l5P, l5A, l5Ssh, l5Len, l5LogExt, l5Cap, l5Tot,
      l5T3, l5ExtN, l5ExtCap] → r ∉ wr (l5SignedC aCoordsSig) := by
    intro r hr
    have hall : ([l5m, l5RM, l5Wtot, l5PowM, l5Tgt, l5P, l5A, l5Ssh, l5Len, l5LogExt, l5Cap, l5Tot,
        l5T3, l5ExtN, l5ExtCap]).all (fun x => decide (x ∉ wr (l5SignedC aCoordsSig))) = true := by
      rcases hCoords with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide +kernel
    exact of_decide_eq_true (List.all_eq_true.mp hall r hr)
  -- Steps 5..7: `rLenOut := 0; l5J7 := 2^csX.length; l5Base := rM * m`
  set σ5 := σ4.set rLenOut 0
  have e5 : den E (.asg rLenOut (.k 0)) σ4 = (.ok σ5, 2) := by simp [den, ev, sf, ecost, σ5]
  set σ6 := σ5.set l5J7 (2 ^ csX.length)
  have e6 : den E (.asg l5J7 (.bin .shl (.k 1) (.r l5T3))) σ5 = (.ok σ6, 6) := by
    have rT3_5 : σ5.reg l5T3 = csX.length := by
      have hne : l5T3 ≠ rLenOut := by rcases hrLen with rfl | rfl <;> decide
      simp only [σ5, St.set_reg, hne, ↓reduceIte]; rw [hfr4 l5T3 (hfr4_in l5T3 (by simp))]
      simp only [σ3, σ2, St.set_reg, show l5T3 ≠ l5V by decide, show l5T3 ≠ l5U by decide, ↓reduceIte]
      rw [hfr1 l5T3 (hfr1_in l5T3 (by simp)), hrT3]
    have := al_asg (E := E) (σ := σ5) (x := l5J7) (e := .bin .shl (.k 1) (.r l5T3)) (v := 2 ^ csX.length) rfl (by
      simp only [ev, rT3_5, Nat.mod_eq_of_lt h1w, Nat.mod_eq_of_lt (by omega : csX.length < 2 ^ E.w), opv,
        Nat.shiftLeft_eq, one_mul, Nat.mod_eq_of_lt h2X_lt])
    simpa [ecost, cc] using this
  set σ7 := σ6.set l5Base baseM
  have e7 : den E (.asg l5Base (.bin .mul (.r l5RM) (.r l5m))) σ6 = (.ok σ7, 4) := by
    have rRM6 : σ6.reg l5RM = blkM := by
      have hne : l5RM ≠ rLenOut := by rcases hrLen with rfl | rfl <;> decide
      simp only [σ6, σ5, St.set_reg, show l5RM ≠ l5J7 by decide, hne, ↓reduceIte]; rw [hfr4 l5RM (hfr4_in l5RM (by simp))]
      simp only [σ3, σ2, St.set_reg, show l5RM ≠ l5V by decide, show l5RM ≠ l5U by decide, ↓reduceIte]
      rw [hfr1 l5RM (hfr1_in l5RM (by simp)), hrRM]
    have rM6 : σ6.reg l5m = m := by
      have hne : l5m ≠ rLenOut := by rcases hrLen with rfl | rfl <;> decide
      simp only [σ6, σ5, St.set_reg, show l5m ≠ l5J7 by decide, hne, ↓reduceIte]; rw [hfr4 l5m (hfr4_in l5m (by simp))]
      simp only [σ3, σ2, St.set_reg, show l5m ≠ l5V by decide, show l5m ≠ l5U by decide, ↓reduceIte]
      rw [hfr1 l5m (hfr1_in l5m (by simp)), hrM]
    simpa [ecost, cc] using al_asg (E := E) (σ := σ6) (x := l5Base) (e := .bin .mul (.r l5RM) (.r l5m))
      (v := baseM) rfl (by
        simp only [ev, rRM6, rM6, Nat.mod_eq_of_lt hblkM_w, Nat.mod_eq_of_lt (by omega : m < 2 ^ E.w)]
        rw [opv_mul (by omega), Nat.mod_eq_of_lt (by omega)])
  -- Helper lemmas for `sideXSum + sidePosSum ≤ W` and `sideNegSum ≤ W`
  have hSigSpec := sigOut_spec m jSide csSig hndSig hltSig
  have hSigMem_lt : ∀ sigW ∈ sigs, sigW < B * B ∧
      sideNegSum c baseM m (sigW / B) (sigW % B) ≤ W ∧
      ∀ xPos < 2 ^ csX.length, sideXSum c baseM csX xPos + sidePosSum c baseM m (sigW % B) ≤ W := by
    intro sigW hsigW
    obtain ⟨S, Pset, hSsub, _, hPsub, rfl⟩ := hSigSpec.2 sigW |>.mp hsigW
    have hSm_lt : ∑ x ∈ S, 2 ^ x < B := lt_of_le_of_lt (sum_le_sum_of_subset (fun x hx => mem_range.mpr (hltSig x (List.mem_toFinset.mp (hSsub hx))))) (sum_two_pow_lt m)
    have hPm_lt : ∑ x ∈ Pset, 2 ^ x < B := lt_of_le_of_lt (sum_le_sum_of_subset (fun x hx => mem_range.mpr (hltSig x (List.mem_toFinset.mp (hSsub (hPsub hx)))))) (sum_two_pow_lt m)
    have hB_pos : 0 < B := Nat.two_pow_pos m
    have hdiv : ((∑ x ∈ S, 2 ^ x) * B + ∑ x ∈ Pset, 2 ^ x) / B = ∑ x ∈ S, 2 ^ x := by
      rw [mul_comm, Nat.mul_add_div hB_pos, Nat.div_eq_of_lt hPm_lt, add_zero]
    have hmod : ((∑ x ∈ S, 2 ^ x) * B + ∑ x ∈ Pset, 2 ^ x) % B = ∑ x ∈ Pset, 2 ^ x := by
      rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hPm_lt]
    refine ⟨by
      have h1 : (∑ x ∈ S, 2 ^ x) + 1 ≤ B := hSm_lt
      have h2 : ((∑ x ∈ S, 2 ^ x) + 1) * B ≤ B * B := Nat.mul_le_mul_right B h1
      have h3 : ((∑ x ∈ S, 2 ^ x) + 1) * B = (∑ x ∈ S, 2 ^ x) * B + B := by ring
      change (∑ x ∈ S, 2 ^ x) * B + ∑ x ∈ Pset, 2 ^ x < B * B
      omega, ?_, ?_⟩
    · unfold sideNegSum
      have hsub : ((range m).filter fun d => !(((∑ x ∈ S, 2 ^ x) * B + ∑ x ∈ Pset, 2 ^ x) % B).testBit d &&
          (((∑ x ∈ S, 2 ^ x) * B + ∑ x ∈ Pset, 2 ^ x) / B).testBit d).image (fun d => baseM + d) ⊆ range n := by
        intro x hx; obtain ⟨d, hd, rfl⟩ := mem_image.mp hx; have := mem_range.mp (mem_filter.mp hd).1
        exact mem_range.mpr (by omega)
      calc _ = ∑ x ∈ ((range m).filter _).image (fun d => baseM + d), c x := by
            rw [sum_image]; intro a _ b _ h; exact Nat.add_left_cancel h
        _ ≤ ∑ x ∈ range n, c x := sum_le_sum_of_subset hsub
        _ ≤ W := hSumW
    · intro xPos _
      rw [hmod]
      have hX_img : sideXSum c baseM csX xPos =
          ∑ x ∈ ((range csX.length).filter fun d => xPos.testBit d).image (fun d => baseM + csX.getD d 0), c x := by
        unfold sideXSum; rw [sum_image]
        intro a ha b hb h
        have ha' : a < csX.length := mem_range.mp (mem_filter.mp ha).1
        have hb' : b < csX.length := mem_range.mp (mem_filter.mp hb).1
        have h' := Nat.add_left_cancel h
        rw [List.getD_eq_getElem _ _ ha', List.getD_eq_getElem _ _ hb'] at h'
        exact (List.Nodup.getElem_inj_iff hndX).mp h'
      have hP_img : sidePosSum c baseM m (∑ x ∈ Pset, 2 ^ x) =
          ∑ x ∈ ((range m).filter fun d => (∑ x ∈ Pset, 2 ^ x).testBit d).image (fun d => baseM + d), c x := by
        unfold sidePosSum; rw [sum_image]; intro a _ b _ h; exact Nat.add_left_cancel h
      rw [hX_img, hP_img, ← sum_union]
      · refine le_trans (sum_le_sum_of_subset ?_) hSumW
        refine union_subset ?_ ?_
        · intro x hx; obtain ⟨d, hd, rfl⟩ := mem_image.mp hx
          have hd' : d < csX.length := mem_range.mp (mem_filter.mp hd).1
          rw [List.getD_eq_getElem _ _ hd']; have := hltX _ (List.getElem_mem hd'); exact mem_range.mpr (by omega)
        · intro x hx; obtain ⟨d, hd, rfl⟩ := mem_image.mp hx
          have := mem_range.mp (mem_filter.mp hd).1; exact mem_range.mpr (by omega)
      · rw [disjoint_left]; intro x hx1 hx2
        obtain ⟨d1, hd1, rfl⟩ := mem_image.mp hx1
        obtain ⟨d2, hd2, heq⟩ := mem_image.mp hx2
        have hd1' : d1 < csX.length := mem_range.mp (mem_filter.mp hd1).1
        have hd2_tb : (∑ x ∈ Pset, 2 ^ x).testBit d2 = true := (mem_filter.mp hd2).2
        rw [l5_testBit_sum_two_pow] at hd2_tb
        have hd2_P : d2 ∈ Pset := of_decide_eq_true hd2_tb
        have hdeq : d2 = csX[d1] := by have := Nat.add_left_cancel heq; rw [List.getD_eq_getElem _ _ hd1'] at this; exact this
        rw [hdeq] at hd2_P
        exact hDisjXSig csX[d1] (List.getElem_mem hd1') (List.mem_toFinset.mp (hSsub (hPsub hd2_P)))
  -- Outer `2^csX.length` loop using `rep_invV` with exact telescoping budget!
  let xChunks : ℕ → List (List (ℕ × ℕ)) := fun xPos =>
    sigs.map fun sigW => sideProbeRecs isRight W Tgt P a s_sh L eStart eLen baseM m c LSum csX K xPos sigW
  let allChunks : List (List (ℕ × ℕ)) := (List.range (2 ^ csX.length)).flatMap xChunks
  let stateAt : ℕ → List (ℕ × ℕ) × ℕ := fun xPos =>
    budgetAccum cap ([], tot0) ((List.range xPos).flatMap xChunks)
  let outerEm : ℕ → ℕ := fun xPos => (stateAt (xPos + 1)).1.length - (stateAt xPos).1.length
  have hOuterMono : ∀ xPos < 2 ^ csX.length, (stateAt xPos).1.length ≤ (stateAt (xPos + 1)).1.length := by
    intro xPos _
    simp only [stateAt, List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, budgetAccum_append]
    exact budgetAccum_mono_len cap _ _ _
  have hStateProp : ∀ xPos, (stateAt xPos).1.length ≤ (stateAt xPos).2 ∧ (stateAt xPos).2 ≤ cap + 1 := by
    intro xPos
    have hle : ∀ (cs : List (List (ℕ × ℕ))) (acc : List (ℕ × ℕ)) (tot : ℕ),
        acc.length ≤ tot → tot ≤ cap + 1 →
        (budgetAccum cap (acc, tot) cs).1.length ≤ (budgetAccum cap (acc, tot) cs).2 ∧
          (budgetAccum cap (acc, tot) cs).2 ≤ cap + 1 := by
      intro cs; induction cs with
      | nil => intro acc tot h1 h2; exact ⟨h1, h2⟩
      | cons ch rest ih =>
        intro acc tot h1 h2; rw [budgetAccum_cons]; split_ifs with hov
        · exact ih acc (cap + 1) (by omega) le_rfl
        · exact ih (acc ++ ch) (tot + ch.length) (by rw [List.length_append]; omega) (by omega)
    exact hle _ [] tot0 (Nat.zero_le _) hTot0
  have hfr7_orig : ∀ r, r ∈ [l5m, l5Wtot, l5PowM, l5Tgt, l5P, l5A, l5Ssh, l5Len, l5LogExt, l5Cap, l5T3] →
      σ7.reg r = σ.reg r := by
    intro r hr
    have hrl : r ≠ rLenOut := by
      rcases hrLen with rfl | rfl <;>
        (simp only [List.mem_cons, List.not_mem_nil, or_false] at hr;
         rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
    have hne : r ≠ l5Base ∧ r ≠ l5J7 ∧ r ≠ l5V ∧ r ≠ l5U := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> refine ⟨by decide, by decide, by decide, by decide⟩
    have hr4 : r ∈ [l5m, l5RM, l5Wtot, l5PowM, l5Tgt, l5P, l5A, l5Ssh, l5Len, l5LogExt, l5Cap, l5Tot,
        l5T3, l5ExtN, l5ExtCap] := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp
    have hr1 : r ∈ [l5m, l5RM, l5Wtot, l5PowM, l5Tgt, l5P, l5A, l5Ssh, l5Len, l5LogExt, l5Cap, l5Tot,
        l5T3, l5T4, l5T5] := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp
    simp only [σ7, σ6, σ5, St.set_reg, hne.1, hne.2.1, hrl, ↓reduceIte]
    rw [hfr4 r (hfr4_in r hr4)]
    simp only [σ3, σ2, St.set_reg, hne.2.2.1, hne.2.2.2, ↓reduceIte]
    exact hfr1 r (hfr1_in r hr1)
  have hExtN7 : σ7.reg l5ExtN = extN := by
    have hne : l5ExtN ≠ rLenOut := by rcases hrLen with rfl | rfl <;> decide
    simp only [σ7, σ6, σ5, St.set_reg, hne, show l5ExtN ≠ l5Base by decide, show l5ExtN ≠ l5J7 by decide, ↓reduceIte]
    rw [hfr4 l5ExtN (hfr4_in l5ExtN (by simp))]; simp [σ3, σ2, hExtN1, extN]
  have hExtCap7 : σ7.reg l5ExtCap = extN + 1 := by
    have hne : l5ExtCap ≠ rLenOut := by rcases hrLen with rfl | rfl <;> decide
    simp only [σ7, σ6, σ5, St.set_reg, hne, show l5ExtCap ≠ l5Base by decide, show l5ExtCap ≠ l5J7 by decide, ↓reduceIte]
    rw [hfr4 l5ExtCap (hfr4_in l5ExtCap (by simp))]; simp [σ3, σ2, hExtCap1, extN]
  have hSigN7 : σ7.reg l5SigN = sigs.length := by
    have hne : l5SigN ≠ rLenOut := by rcases hrLen with rfl | rfl <;> decide
    simp only [σ7, σ6, σ5, St.set_reg, hne, show l5SigN ≠ l5Base by decide, show l5SigN ≠ l5J7 by decide, ↓reduceIte]
    exact hSigN4
  have hPers7 : ∀ r, r ∈ [l5m, l5Wtot, l5PowM, l5Tgt, l5P, l5A, l5Ssh, l5Len, l5LogExt, l5Cap,
      l5T3, l5ExtN, l5ExtCap, l5SigN, l5J7, l5Base] →
      σ7.reg r = (if r = l5m then m else if r = l5Wtot then W else if r = l5PowM then B else
        if r = l5Tgt then Tgt else if r = l5P then P else if r = l5A then a else
        if r = l5Ssh then s_sh else if r = l5Len then L else if r = l5LogExt then logExt else
        if r = l5Cap then cap else if r = l5T3 then csX.length else if r = l5ExtN then extN else
        if r = l5ExtCap then extN + 1 else if r = l5SigN then sigs.length else
        if r = l5J7 then 2 ^ csX.length else baseM) := by
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · simpa [hfr7_orig l5m (by simp)] using hrM
    · simpa [hfr7_orig l5Wtot (by simp)] using hrW
    · simpa [hfr7_orig l5PowM (by simp), B] using hrPowM
    · simpa [hfr7_orig l5Tgt (by simp)] using hrTgt
    · simpa [hfr7_orig l5P (by simp)] using hrP
    · simpa [hfr7_orig l5A (by simp)] using hrA
    · simpa [hfr7_orig l5Ssh (by simp)] using hrSsh
    · simpa [hfr7_orig l5Len (by simp)] using hrLenL
    · simpa [hfr7_orig l5LogExt (by simp)] using hrLog
    · simpa [hfr7_orig l5Cap (by simp)] using hrCap
    · simpa [hfr7_orig l5T3 (by simp)] using hrT3
    · simpa using hExtN7
    · simpa using hExtCap7
    · simpa using hSigN7
    · simp [σ7, σ6]
    · simp [σ7]
  have hTot7 : σ7.reg l5Tot = tot0 := by
    have hne : l5Tot ≠ rLenOut := by rcases hrLen with rfl | rfl <;> decide
    simp only [σ7, σ6, σ5, St.set_reg, hne, show l5Tot ≠ l5Base by decide, show l5Tot ≠ l5J7 by decide, ↓reduceIte]
    rw [hfr4 l5Tot (hfr4_in l5Tot (by simp))]; simp only [σ3, σ2, St.set_reg, show l5Tot ≠ l5V by decide, show l5Tot ≠ l5U by decide, ↓reduceIte]
    rw [hfr1 l5Tot (hfr1_in l5Tot (by simp)), hrTot]
  have hLen7 : σ7.reg rLenOut = 0 := by
    rcases hrLen with rfl | rfl <;> simp [σ7, σ6, σ5]
  have hArrK7 : ArrL aL5ExtKey K σ7 := fun k hk => by
    rw [show σ7.arr aL5ExtKey = σ4.arr aL5ExtKey from rfl, ha4 aL5ExtKey (by decide) (by decide)]; exact hArrK1 k hk
  have hArrV7 : ∀ idx < extN, σ7.arr aL5ExtVal idx = l5ExtValFn isRight W eStart eLen c LSum idx := fun idx hidx => by
    rw [show σ7.arr aL5ExtVal = σ4.arr aL5ExtVal from rfl, ha4 aL5ExtVal (by decide) (by decide)]; exact hArrV1 idx hidx
  have hArrX7 : ArrL aCoordsX csX σ7 := fun k hk => by
    rw [show σ7.arr aCoordsX = σ4.arr aCoordsX from rfl, ha4 aCoordsX hCoords_ne.2.2.2.2.2.2.2.2.1 hCoords_ne.2.2.2.2.2.2.2.2.2,
        show σ3.arr aCoordsX = σ1.arr aCoordsX from rfl, ha1 aCoordsX hCoords_ne.2.2.2.2.2.1 hCoords_ne.2.2.2.2.2.2.1 hCoords_ne.2.2.2.2.2.2.2.1]
    exact hArrX k hk
  have hW7 : ∀ j < n, σ7.arr aL5W j = c j := fun j hj => by
    rw [show σ7.arr aL5W = σ4.arr aL5W from rfl, ha4 aL5W (by decide) (by decide),
        show σ3.arr aL5W = σ1.arr aL5W from rfl, ha1 aL5W (by decide) (by decide) (by decide)]
    exact hc j hj
  let Iout : ℕ → St → Prop := fun xPos τ =>
    (∀ r, r ∈ [l5m, l5Wtot, l5PowM, l5Tgt, l5P, l5A, l5Ssh, l5Len, l5LogExt, l5Cap,
        l5T3, l5ExtN, l5ExtCap, l5SigN, l5J7, l5Base] → τ.reg r = σ7.reg r) ∧
    ArrL aOutKey ((stateAt xPos).1.map Prod.fst) τ ∧ ArrL aOutDat ((stateAt xPos).1.map Prod.snd) τ ∧
    τ.reg rLenOut = (stateAt xPos).1.length ∧ τ.reg l5Tot = (stateAt xPos).2 ∧
    (∀ arr, arr ≠ aOutKey → arr ≠ aOutDat → τ.arr arr = σ7.arr arr) ∧ τ.pos = σ.pos
  obtain ⟨τ8, c8, hrep8, hc8, hI8⟩ := rep_invV (E := E)
    (s := .seq (l5SideXSumC aCoordsX) (.rep l5J1 l5SigN (l5SideProbeC isRight aOutKey aOutDat rLenOut)))
    (c := l5J0) (n := l5J7) (σ := σ7) (by simp [σ7, σ6, h2X_lt])
    (fun xPos => 42 * csX.length + 20 + sigs.length * (45 * m + 150 * logExt + 165) + 62 * outerEm xPos) Iout
    ⟨fun _ _ => rfl, fun _ h => by simp [stateAt, budgetAccum] at h,
     fun _ h => by simp [stateAt, budgetAccum] at h, by simp [stateAt, budgetAccum, hLen7],
     by simp [stateAt, budgetAccum, hTot7], fun _ _ _ => rfl, hp4.trans hp1⟩
    (by
      intro xPos hxPos τ ⟨hPersτ, hOKτ, hODτ, hLτ, hTτ, haτ, hpτ⟩
      have hx_lt : xPos < 2 ^ csX.length := by simp [σ7, σ6] at hxPos; exact hxPos
      set τ0 := τ.set l5J0 xPos
      have hOut_ne_misc : aL5W ≠ aOutKey ∧ aL5W ≠ aOutDat ∧ aCoordsX ≠ aOutKey ∧ aCoordsX ≠ aOutDat ∧
          aL5ExtKey ≠ aOutKey ∧ aL5ExtKey ≠ aOutDat ∧ aL5ExtVal ≠ aOutKey ∧ aL5ExtVal ≠ aOutDat ∧
          aL5Sig0 ≠ aOutKey ∧ aL5Sig0 ≠ aOutDat := by
        rcases hOut with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hCoords with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩
      obtain ⟨τ1, costX, dX, hcX, hJ4_1, hJ8_1, hfrX, haX, hpX⟩ :=
        l5SideXSumC_den (E := E) aCoordsX n m baseM xPos W c csX τ0 hA hw hmw hbm hndX hltX hx_lt hW_lt hSumW hAn
          (by simp [τ0, hPersτ l5Base (by simp), hPers7 l5Base (by simp)])
          (by simp [τ0, hPersτ l5T3 (by simp), hPers7 l5T3 (by simp)]) (by simp [τ0])
          (fun k hk => by rw [show τ0.arr aCoordsX = σ7.arr aCoordsX from haτ aCoordsX hOut_ne_misc.2.2.1 hOut_ne_misc.2.2.2.1]; exact hArrX7 k hk)
          (fun j hj => by rw [show τ0.arr aL5W = σ7.arr aL5W from haτ aL5W hOut_ne_misc.1 hOut_ne_misc.2.1]; exact hW7 j hj)
      have hfrX_in : ∀ r, r ∈ [l5m, l5Wtot, l5PowM, l5Tgt, l5P, l5A, l5Ssh, l5Len, l5LogExt, l5Cap,
          l5T3, l5ExtN, l5ExtCap, l5SigN, l5J7, l5Base, l5Tot, rLenOut] → r ∉ wr (l5SideXSumC aCoordsX) := by
        intro r hr
        have hall : ([l5m, l5Wtot, l5PowM, l5Tgt, l5P, l5A, l5Ssh, l5Len, l5LogExt, l5Cap,
            l5T3, l5ExtN, l5ExtCap, l5SigN, l5J7, l5Base, l5Tot, rLenOut]).all
            (fun x => decide (x ∉ wr (l5SideXSumC aCoordsX))) = true := by
          rcases hCoords with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hrLen with rfl | rfl <;> decide +kernel
        exact of_decide_eq_true (List.all_eq_true.mp hall r hr)
      -- Inner `sigs.length` loop via `rep_invV`!
      let inState : ℕ → List (ℕ × ℕ) × ℕ := fun j => budgetAccum cap (stateAt xPos) ((xChunks xPos).take j)
      let inEm : ℕ → ℕ := fun j => (inState (j + 1)).1.length - (inState j).1.length
      have hInMono : ∀ j < sigs.length, (inState j).1.length ≤ (inState (j + 1)).1.length := fun j hj =>
        budgetAccum_take_len_mono cap (stateAt xPos) (xChunks xPos) (by simp [xChunks, hj])
      have hInStateProp : ∀ j, (inState j).1.length ≤ (inState j).2 ∧ (inState j).2 ≤ cap + 1 := by
        intro j
        have hle : ∀ (cs : List (List (ℕ × ℕ))) (acc : List (ℕ × ℕ)) (tot : ℕ),
            acc.length ≤ tot → tot ≤ cap + 1 →
            (budgetAccum cap (acc, tot) cs).1.length ≤ (budgetAccum cap (acc, tot) cs).2 ∧
              (budgetAccum cap (acc, tot) cs).2 ≤ cap + 1 := by
          intro cs; induction cs with
          | nil => intro acc tot h1 h2; exact ⟨h1, h2⟩
          | cons ch rest ih =>
            intro acc tot h1 h2; rw [budgetAccum_cons]; split_ifs with hov
            · exact ih acc (cap + 1) (by omega) le_rfl
            · exact ih (acc ++ ch) (tot + ch.length) (by rw [List.length_append]; omega) (by omega)
        exact hle _ _ _ (hStateProp xPos).1 (hStateProp xPos).2
      have hSigLen_le : sigs.length ≤ maxSig := by
        have h1 : sigs.length ≤ (sigFold B jSide csSig).length := List.length_filterMap_le _ _
        exact h1.trans (sigFold_length_le m jSide csSig hndSig hltSig)
      have hSigLen_w : sigs.length < 2 ^ E.w := by
        have : maxSig + 2 ≤ 2 ^ (E.w - 1) := le_trans (Nat.le_mul_of_pos_left _ hA) hAsigMax
        have : 2 ^ (E.w - 1) < 2 ^ E.w := Nat.pow_lt_pow_right (by norm_num) (by omega)
        omega
      let Iin : ℕ → St → Prop := fun j ρ =>
        (∀ r, r ∈ [l5m, l5Wtot, l5PowM, l5Tgt, l5P, l5A, l5Ssh, l5Len, l5LogExt, l5Cap,
            l5T3, l5ExtN, l5ExtCap, l5SigN, l5J7, l5Base] → ρ.reg r = σ7.reg r) ∧
        ρ.reg l5J4 = sideXMask csX xPos ∧ ρ.reg l5J8 = sideXSum c baseM csX xPos ∧
        ArrL aOutKey ((inState j).1.map Prod.fst) ρ ∧ ArrL aOutDat ((inState j).1.map Prod.snd) ρ ∧
        ρ.reg rLenOut = (inState j).1.length ∧ ρ.reg l5Tot = (inState j).2 ∧
        (∀ arr, arr ≠ aOutKey → arr ≠ aOutDat → ρ.arr arr = σ7.arr arr) ∧ ρ.pos = σ.pos
      have rSigN1 : τ1.reg l5SigN = sigs.length := by
        rw [hfrX l5SigN (hfrX_in l5SigN (by simp))]; simp [τ0, hPersτ l5SigN (by simp), hPers7 l5SigN (by simp)]
      obtain ⟨τ2, cIn, hrepIn, hcIn, hIin⟩ := rep_invV (E := E)
        (s := l5SideProbeC isRight aOutKey aOutDat rLenOut) (c := l5J1) (n := l5SigN) (σ := τ1)
        (by rw [rSigN1]; exact hSigLen_w)
        (fun j => 45 * m + 150 * logExt + 160 + 62 * inEm j) Iin
        ⟨fun r hr => by
          have hr' : r ∈ [l5m, l5Wtot, l5PowM, l5Tgt, l5P, l5A, l5Ssh, l5Len, l5LogExt, l5Cap,
              l5T3, l5ExtN, l5ExtCap, l5SigN, l5J7, l5Base, l5Tot, rLenOut] := by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
            rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp
          have hne0 : r ≠ l5J0 := by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
            rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
          rw [hfrX r (hfrX_in r hr')]; simp [τ0, hne0, hPersτ r hr],
         hJ4_1, hJ8_1,
         by rw [show inState 0 = stateAt xPos from rfl]; intro k hk; rw [haX]; exact hOKτ k hk,
         by rw [show inState 0 = stateAt xPos from rfl]; intro k hk; rw [haX]; exact hODτ k hk,
         by rw [show inState 0 = stateAt xPos from rfl, hfrX rLenOut (hfrX_in rLenOut (by simp))]; rcases hrLen with rfl | rfl <;> simp [τ0, hLτ],
         by rw [show inState 0 = stateAt xPos from rfl, hfrX l5Tot (hfrX_in l5Tot (by simp))]; simp [τ0, hTτ],
         fun arr h1 h2 => by rw [haX]; exact haτ arr h1 h2, hpX.trans hpτ⟩
        (by
          intro j hj ρ ⟨hPersρ, r4ρ, r8ρ, hOKρ, hODρ, hLρ, hTρ, haρ, hpρ⟩
          rw [rSigN1] at hj
          set ρ0 := ρ.set l5J1 j
          set sigW := sigs[j]
          have hmemS := hSigMem_lt sigW (List.getElem_mem hj)
          have hSigW_w : sigW < 2 ^ E.w := lt_trans hmemS.1 (lt_of_le_of_lt (Nat.le_mul_of_pos_left _ (by omega : 0 < jSide + 2)) hZw)
          have hxM_lt : sideXMask csX xPos < B := by
            unfold sideXMask
            have hinj : ∀ a ∈ (range csX.length).filter (fun d => xPos.testBit d),
                ∀ b ∈ (range csX.length).filter (fun d => xPos.testBit d), csX.getD a 0 = csX.getD b 0 → a = b := by
              intro a ha b hb h
              have ha' := mem_range.mp (mem_filter.mp ha).1; have hb' := mem_range.mp (mem_filter.mp hb).1
              rw [List.getD_eq_getElem _ _ ha', List.getD_eq_getElem _ _ hb'] at h
              exact (List.Nodup.getElem_inj_iff hndX).mp h
            have hsub : ((range csX.length).filter fun d => xPos.testBit d).image (fun d => csX.getD d 0) ⊆ range m := by
              intro x hx; obtain ⟨d, hd, rfl⟩ := mem_image.mp hx; have hd' := mem_range.mp (mem_filter.mp hd).1
              rw [List.getD_eq_getElem _ _ hd']; exact mem_range.mpr (hltX _ (List.getElem_mem hd'))
            rw [← sum_image (fun a ha b hb h => hinj a ha b hb h)]
            exact lt_of_le_of_lt (sum_le_sum_of_subset hsub) (sum_two_pow_lt m)
          have hstep_eq : inState (j + 1) =
              (if cap < (inState j).2 + (sideProbeRecs isRight W Tgt P a s_sh L eStart eLen baseM m c LSum csX K xPos sigW).length
               then ((inState j).1, cap + 1)
               else ((inState j).1 ++ sideProbeRecs isRight W Tgt P a s_sh L eStart eLen baseM m c LSum csX K xPos sigW,
                     (inState j).2 + (sideProbeRecs isRight W Tgt P a s_sh L eStart eLen baseM m c LSum csX K xPos sigW).length)) := by
            have hjx : j < (xChunks xPos).length := by simp [xChunks, hj]
            rcases hs : inState j with ⟨accJ, totJ⟩
            have h1 : inState (j + 1) = budgetAccum cap (inState j) [(xChunks xPos)[j]] := by
              simp only [inState]; rw [List.take_succ_eq_append_getElem hjx, budgetAccum_append]
            rw [h1, hs, budgetAccum_cons]
            simp only [budgetAccum, List.foldl_nil, xChunks, List.getElem_map, sigW]
          obtain ⟨ρ', cP, denP, hcP, hOK', hOD', hL', hT', hfrP, haP', hpP⟩ :=
            l5SideProbeC_den (E := E) isRight aOutKey aOutDat rLenOut n m baseM eStart eLen W Tgt P a s_sh L cap
              logExt (inState j).2 xPos j sigW c LSum csX K (inState j).1 ρ0 hOut hrLen hA hw hmw hbm hP haP hsP hLP
              hPP h2Pext hKlen hKsort hKnd hKdiv hKmod (by rwa [hKlen]) hLogW
              (le_trans (Nat.mul_le_mul_left _ (by rw [hKlen]; omega)) hAext) hAcap hAn
              (le_trans (Nat.mul_le_mul_left _ (by omega : j + 1 ≤ maxSig + 2)) hAsigMax)
              (by rwa [hKlen]) hKeyW hDatW hSumW hRawLe (hmemS.2.2 xPos hx_lt) hmemS.2.1 hxM_lt hmemS.1 hSigW_w
              (hInStateProp j).1 (hInStateProp j).2
              (by simp [ρ0, hPersρ l5m (by simp), hPers7 l5m (by simp)])
              (by simp [ρ0, hPersρ l5Base (by simp), hPers7 l5Base (by simp)])
              (by simp [ρ0, hPersρ l5Wtot (by simp), hPers7 l5Wtot (by simp)])
              (by simp [ρ0, hPersρ l5PowM (by simp), hPers7 l5PowM (by simp), B])
              (by simp [ρ0, hPersρ l5Tgt (by simp), hPers7 l5Tgt (by simp)])
              (by simp [ρ0, hPersρ l5P (by simp), hPers7 l5P (by simp)])
              (by simp [ρ0, hPersρ l5A (by simp), hPers7 l5A (by simp)])
              (by simp [ρ0, hPersρ l5Ssh (by simp), hPers7 l5Ssh (by simp)])
              (by simp [ρ0, hPersρ l5Len (by simp), hPers7 l5Len (by simp)])
              (by simp [ρ0, hPersρ l5ExtN (by simp), hPers7 l5ExtN (by simp), hKlen])
              (by simp [ρ0, hPersρ l5ExtCap (by simp), hPers7 l5ExtCap (by simp), hKlen])
              (by simp [ρ0, hPersρ l5LogExt (by simp), hPers7 l5LogExt (by simp)])
              (by simp [ρ0, hPersρ l5Cap (by simp), hPers7 l5Cap (by simp)])
              (by simp [ρ0]) (by simp [ρ0, r4ρ]) (by simp [ρ0, r8ρ])
              (by rcases hrLen with rfl | rfl <;> simp [ρ0, hLρ]) (by simp [ρ0, hTρ])
              (by rw [show ρ0.arr aL5Sig0 = σ7.arr aL5Sig0 from haρ aL5Sig0 hOut_ne_misc.2.2.2.2.2.2.2.2.1 hOut_ne_misc.2.2.2.2.2.2.2.2.2]; exact hArrSig4 j hj)
              (fun k hk => by rw [show ρ0.arr aL5ExtKey = σ7.arr aL5ExtKey from haρ aL5ExtKey hOut_ne_misc.2.2.2.2.1 hOut_ne_misc.2.2.2.2.2.1]; exact hArrK7 k hk)
              (fun idx hidx => by rw [show ρ0.arr aL5ExtVal = σ7.arr aL5ExtVal from haρ aL5ExtVal hOut_ne_misc.2.2.2.2.2.2.1 hOut_ne_misc.2.2.2.2.2.2.2.1]; exact hArrV7 idx hidx)
              (ArrL.set hOKρ _ _) (ArrL.set hODρ _ _)
              (fun idx hidx => by rw [show ρ0.arr aL5W = σ7.arr aL5W from haρ aL5W hOut_ne_misc.1 hOut_ne_misc.2.1]; exact hW7 idx hidx)
          have hfrP_in : ∀ r, r ∈ [l5m, l5Wtot, l5PowM, l5Tgt, l5P, l5A, l5Ssh, l5Len, l5LogExt, l5Cap,
              l5T3, l5ExtN, l5ExtCap, l5SigN, l5J7, l5Base, l5J4, l5J8] →
              r ∉ wr (l5SideProbeC isRight aOutKey aOutDat rLenOut) := by
            intro r hr
            have hwr : wr (l5SideProbeC isRight aOutKey aOutDat rLenOut) =
                wr (l5SideProbeC isRight 0 0 rLenOut) := by cases isRight <;> rfl
            rw [hwr]
            have hall : ([l5m, l5Wtot, l5PowM, l5Tgt, l5P, l5A, l5Ssh, l5Len, l5LogExt, l5Cap,
                l5T3, l5ExtN, l5ExtCap, l5SigN, l5J7, l5Base, l5J4, l5J8]).all
                (fun x => decide (x ∉ wr (l5SideProbeC isRight 0 0 rLenOut))) = true := by
              cases isRight <;> rcases hrLen with rfl | rfl <;> decide +kernel
            exact of_decide_eq_true (List.all_eq_true.mp hall r hr)
          refine ⟨ρ', cP, denP, by simpa only [inEm, hstep_eq] using hcP,
            fun r hr => by
              have hr' : r ∈ [l5m, l5Wtot, l5PowM, l5Tgt, l5P, l5A, l5Ssh, l5Len, l5LogExt, l5Cap,
                  l5T3, l5ExtN, l5ExtCap, l5SigN, l5J7, l5Base, l5J4, l5J8] := by
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
                rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp
              have hne1 : r ≠ l5J1 := by
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
                rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
              rw [hfrP r (hfrP_in r hr')]; simp [ρ0, hne1, hPersρ r hr],
            by rw [hfrP l5J4 (hfrP_in l5J4 (by simp))]; simp [ρ0, r4ρ],
            by rw [hfrP l5J8 (hfrP_in l5J8 (by simp))]; simp [ρ0, r8ρ],
            by rw [hstep_eq]; exact hOK', by rw [hstep_eq]; exact hOD',
            by rw [hstep_eq]; exact hL', by rw [hstep_eq]; exact hT',
            fun arr h1 h2 => by rw [haP' arr h1 h2]; exact haρ arr h1 h2, hpP.trans hpρ⟩)
      rw [rSigN1] at hrepIn hcIn hIin
      have hIn_end : inState sigs.length = stateAt (xPos + 1) := by
        simp only [inState, stateAt, List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
          List.append_nil, budgetAccum_append]
        congr 1; exact List.take_of_length_le (by simp [xChunks])
      have hIn_sum : ∑ j ∈ range sigs.length, (45 * m + 150 * logExt + 160 + 62 * inEm j + 3) =
          sigs.length * (45 * m + 150 * logExt + 163) + 62 * outerEm xPos := by
        have h1 : ∀ j ∈ range sigs.length, 45 * m + 150 * logExt + 160 + 62 * inEm j + 3 =
            (45 * m + 150 * logExt + 163) + 62 * inEm j := fun _ _ => by omega
        rw [sum_congr rfl h1, sum_add_distrib, sum_const, card_range, smul_eq_mul, ← mul_sum]
        have htel := sum_sub_telescope (fun j => (inState j).1.length) sigs.length hInMono
        rw [hIn_end] at htel; change _ = _ + 62 * outerEm xPos; rw [htel]; rfl
      refine ⟨τ2.set l5J1 sigs.length, _, den_seq dX hrepIn, ?_,
        fun r hr => by
          have hne : r ≠ l5J1 := by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
          simp [hne, hIin.1 r hr],
        by rw [← hIn_end]; exact ArrL.set hIin.2.2.2.1 _ _,
        by rw [← hIn_end]; exact ArrL.set hIin.2.2.2.2.1 _ _,
        by rw [← hIn_end]; rcases hrLen with rfl | rfl <;> simp [hIin.2.2.2.2.2.1],
        by rw [← hIn_end]; simp [hIin.2.2.2.2.2.2.1],
        hIin.2.2.2.2.2.2.2.1, hIin.2.2.2.2.2.2.2.2⟩
      rw [hIn_sum] at hcIn
      have : sigs.length * (45 * m + 150 * logExt + 163) ≤ sigs.length * (45 * m + 150 * logExt + 165) :=
        Nat.mul_le_mul_left _ (by omega)
      omega)
  have rJ7_7 : σ7.reg l5J7 = 2 ^ csX.length := by simp [σ7, σ6]
  rw [rJ7_7] at hrep8 hc8 hI8
  have hall : den E (l5SideC isRight aSum aCoordsX aCoordsSig aOutKey aOutDat rLenOut) σ =
      (.ok (τ8.set l5J0 (2 ^ csX.length)), _) :=
    den_seq e1 (den_seq e2 (den_seq e3 (den_seq e4 (den_seq e5 (den_seq e6 (den_seq e7 hrep8))))))
  have hFlat : allChunks.flatten = sideAllRecs isRight W Tgt P a s_sh L eStart eLen baseM m jSide c LSum csX csSig K := by
    have hfm : ∀ (ls : List ℕ) (f : ℕ → List (ℕ × ℕ)), (ls.map f).flatten = ls.flatMap f := by
      intro ls f; induction ls with | nil => rfl | cons a t ih => simp only [List.map_cons, List.flatten_cons, List.flatMap_cons, ih]
    have hfl : ∀ xs : List ℕ, (xs.flatMap xChunks).flatten =
        xs.flatMap fun xPos => sigs.flatMap fun sigW =>
          sideProbeRecs isRight W Tgt P a s_sh L eStart eLen baseM m c LSum csX K xPos sigW := by
      intro xs; induction xs with
      | nil => rfl
      | cons x xs ih =>
        simp only [List.flatMap_cons, List.flatten_append, ih, xChunks, hfm]
    exact hfl (List.range (2 ^ csX.length))
  have hProps := budgetAccum_props cap [] tot0 allChunks hTot0
  rw [hFlat] at hProps
  have hOut_sum : ∑ xPos ∈ range (2 ^ csX.length),
      (42 * csX.length + 20 + sigs.length * (45 * m + 150 * logExt + 165) + 62 * outerEm xPos + 3) =
      2 ^ csX.length * (42 * csX.length + 23 + sigs.length * (45 * m + 150 * logExt + 165)) +
      62 * ((stateAt (2 ^ csX.length)).1.length) := by
    have h1 : ∀ xPos ∈ range (2 ^ csX.length),
        42 * csX.length + 20 + sigs.length * (45 * m + 150 * logExt + 165) + 62 * outerEm xPos + 3 =
        (42 * csX.length + 23 + sigs.length * (45 * m + 150 * logExt + 165)) + 62 * outerEm xPos := fun _ _ => by omega
    rw [sum_congr rfl h1, sum_add_distrib, sum_const, card_range, smul_eq_mul, ← mul_sum]
    have htel := sum_sub_telescope (fun x => (stateAt x).1.length) (2 ^ csX.length) hOuterMono
    have hst0 : (stateAt 0).1.length = 0 := rfl
    rw [hst0, Nat.sub_zero] at htel
    change _ + 62 * (∑ x ∈ range (2 ^ csX.length), ((stateAt (x + 1)).1.length - (stateAt x).1.length)) = _
    rw [htel]
  have hStEnd : stateAt (2 ^ csX.length) = budgetAccum cap ([], tot0) allChunks := rfl
  refine ⟨τ8.set l5J0 (2 ^ csX.length), _, K, hall, hKperm, hKsort, hKnd, ?_,
    by simpa only [hStEnd, allChunks, xChunks, sigs, B, baseM] using ArrL.set hI8.2.1 l5J0 (2 ^ csX.length),
    by simpa only [hStEnd, allChunks, xChunks, sigs, B, baseM] using ArrL.set hI8.2.2.1 l5J0 (2 ^ csX.length),
    by rcases hrLen with rfl | rfl <;> simpa only [hStEnd, allChunks, xChunks, sigs, B, baseM] using
      (by simp [hI8.2.2.2.1] : (τ8.set l5J0 (2 ^ csX.length)).reg _ = (stateAt (2 ^ csX.length)).1.length),
    by simpa only [hStEnd, allChunks, xChunks, sigs, B, baseM] using
      (by simp [hI8.2.2.2.2.1] : (τ8.set l5J0 (2 ^ csX.length)).reg l5Tot = (stateAt (2 ^ csX.length)).2),
    by simpa [allChunks, xChunks, sigs, B, baseM] using hProps.1,
    by simpa [allChunks, xChunks, sigs, B, baseM] using hProps.2.1,
    fun r hr => by
      have h1 := hProps.2.2.1 r (by simpa [allChunks, xChunks, sigs, B, baseM] using hr)
      simp only [List.not_mem_nil, false_or] at h1; exact h1,
    fun hle => by simpa [allChunks, xChunks, sigs, B, baseM] using hProps.2.2.2.1 hle,
    fun hgt => by simpa [allChunks, xChunks, sigs, B, baseM] using hProps.2.2.2.2 hgt,
    fun y hy => den_frame (E := E) (l5SideC isRight aSum aCoordsX aCoordsSig aOutKey aOutDat rLenOut) σ _ (by rw [hall]) y hy,
    fun arr h1 h2 h3 h4 h5 h6 h7 => by
      rw [show (τ8.set l5J0 _).arr arr = τ8.arr arr from rfl, hI8.2.2.2.2.2.1 arr h6 h7,
          show σ7.arr arr = σ4.arr arr from rfl, ha4 arr h4 h5, show σ3.arr arr = σ1.arr arr from rfl, ha1 arr h1 h2 h3],
    hI8.2.2.2.2.2.2⟩
  rw [hOut_sum] at hc8
  have hmul_le : 2 ^ csX.length * (42 * csX.length + 23 + sigs.length * (45 * m + 150 * logExt + 165)) ≤
      2 ^ csX.length * (42 * csX.length + 30 + sigs.length * (45 * m + 150 * logExt + 165)) :=
    Nat.mul_le_mul_left _ (by omega)
  change c1 ≤ extN * (26 * eLen + 56) + 300 * (extN * (Nat.log 2 extN + 1) + 1) + 40 at hc1
  change c4 ≤ (csSig.length + 1) * (100 * maxSig + 40) + 40 at hc4
  change _ ≤ extN * (26 * eLen + 56) + 300 * (extN * (Nat.log 2 extN + 1) + 1) +
    (csSig.length + 1) * (100 * maxSig + 40) +
    2 ^ csX.length * (42 * csX.length + 30 + sigs.length * (45 * m + 150 * logExt + 165)) +
    62 * (stateAt (2 ^ csX.length)).1.length + 160
  omega

end SideExec

end SS.Fast.Impl.HL

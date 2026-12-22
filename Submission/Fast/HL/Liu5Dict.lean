import Submission.Fast.HL.Liu5Draw
import Submission.Fast.HL.Sort

/-!
# Liu §5 Word-RAM Deterministic Split, Pascal Triangle & 3-Block Dictionaries (`HL/Liu5Dict.lean`)

2. `l5BinC`: `O(m²)` Pascal triangle filling `aL5Bin[i * (m + 1) + j] = i.choose j` (`0 ≤ j ≤ i ≤ m`).
3. `l5BlkSumC aOut`: enumerates all `2^m` subset sums of block `r` (`[r*m, (r+1)*m)`) into `aL5Tmp`
   and runs `sortDD aL5Tmp aOut`, yielding sorted deduplicated `sumSet c (blockFin n m r)` in `O(m * 2^m)`.
4. `l5SetupDictC`: builds `aL5Bin`, `aL5B0, aL5B1, aL5B2`, selects `rM = bpMIdx n m c`, copies
   `aL5SumA` and `aL5SumB`, and sets `l5RM, l5RA, l5RB, l5NM, l5NA, l5NB, l5Wtot`.
-/

open Finset SS.Fast SS.Fast.Liu5

namespace SS.Fast.Impl.HL

/-! ## 2. Pascal Triangle `aL5Bin[i * (m + 1) + j] = i.choose j` -/

/-- Inner step for Pascal row `i`: `aL5Bin[i*(m+1) + j]` where `j ∈ [0, m]`. -/
def l5BinCell : Cm :=
  .seq (.asg l5U (.bin .add (.bin .mul (.r l5I) (.r l5G)) (.r l5J)))
  (.ite (.k 0) (.r l5J)
    (.ite (.r l5I) (.r l5J)
      (.sto aL5Bin (.r l5U) (.k 0))
      (.sto aL5Bin (.r l5U)
        (.bin .add
          (.ld aL5Bin (.bin .add (.bin .mul (.bin .sub (.r l5I) (.k 1)) (.r l5G)) (.bin .sub (.r l5J) (.k 1))))
          (.ld aL5Bin (.bin .add (.bin .mul (.bin .sub (.r l5I) (.k 1)) (.r l5G)) (.r l5J))))))
    (.sto aL5Bin (.r l5U) (.k 1)))

/-- Build Pascal's triangle in `aL5Bin` for `0 ≤ i ≤ m`, `0 ≤ j ≤ m`. Reads `l5m`. -/
def l5BinC : Cm :=
  .seq (.asg l5G (.bin .add (.r l5m) (.k 1)))
       (.rep l5I l5G (.rep l5J l5G l5BinCell))

theorem l5BinC_wfB : wfcB 2300 l5BinC = true := by decide +kernel

/-! ## 3. Block Subset-Sum Enumeration + `sortDD` (`l5BlkSumC`) -/

/-- Compute subset sum of `mask = l5I` on block starting at `l5Base = r * m`: stores into `aL5Tmp[l5I]`. -/
def l5BlkSumOne : Cm :=
  .seq (.asg l5U (.k 0))
  (.seq (.asg l5V (.r l5I))
  (.seq (.rep l5J l5m
    (.seq (.ite (.k 0) (.bin .and (.r l5V) (.k 1))
            (.asg l5U (.bin .add (.r l5U) (.ld aL5W (.bin .add (.r l5Base) (.r l5J)))))
            .skip)
          (.asg l5V (.bin .shr (.r l5V) (.k 1)))))
        (.sto aL5Tmp (.r l5I) (.r l5U))))

/-- Enumerate all `2^m` subset sums of block `r` (`l5Base = r * m`, `l5PowM = 2^m`) and deduplicate
into sorted array `aOut` (length left in `oL`). -/
def l5BlkSumC (aOut : ℕ) : Cm :=
  .seq (.rep l5I l5PowM l5BlkSumOne)
  (.seq (.asg oN (.r l5PowM))
        (sortDD aL5Tmp aOut))

theorem l5BlkSumC_wfB_0 : wfcB 2300 (l5BlkSumC aL5B0) = true := by decide +kernel
theorem l5BlkSumC_wfB_1 : wfcB 2300 (l5BlkSumC aL5B1) = true := by decide +kernel
theorem l5BlkSumC_wfB_2 : wfcB 2300 (l5BlkSumC aL5B2) = true := by decide +kernel

/-! ## 4. Array Copy & Full 3-Block Setup (`l5SetupDictC`) -/

/-- Copy `len` (`l5C`) elements from `aSrc` to `aDst`. -/
def l5CopyC (aSrc aDst : ℕ) : Cm :=
  .rep l5I l5C (.sto aDst (.r l5I) (.ld aSrc (.r l5I)))

/-- Compute `l5Wtot := ∑_{j < n} aL5W[j]` and `l5PowM := 2^m`, `l5PowF := 2^(n-3m)`. -/
def l5InitSumsC : Cm :=
  .seq (.asg l5Wtot (.k 0))
  (.seq (.rep l5I l5N (.asg l5Wtot (.bin .add (.r l5Wtot) (.ld aL5W (.r l5I)))))
  (.seq (.asg l5PowM (.bin .shl (.k 1) (.r l5m)))
        (.asg l5PowF (.bin .shl (.k 1) (.r l5f)))))

/-- Full per-tie-vector dictionary setup (runs once in `suCode`, zero per-target cost!):
1. Computes `l5Wtot, l5PowM, l5PowF` and Pascal triangle `aL5Bin`.
2. Builds sorted deduplicated `aL5B0, aL5B1, aL5B2` with sizes `l5N0, l5N1, l5N2`.
3. Selects `rM = bpMIdx` matching `DrawTrial.bpOf`, sets `l5RM, l5RA, l5RB, l5NM, l5NA, l5NB`,
   and copies `Σ(A) → aL5SumA`, `Σ(B) → aL5SumB`. -/
def l5SetupDictC : Cm :=
  .seq l5InitSumsC
  (.seq l5BinC
  (.seq (.asg l5Base (.k 0))
  (.seq (l5BlkSumC aL5B0)
  (.seq (.asg l5N0 (.r oL))
  (.seq (.asg l5Base (.r l5m))
  (.seq (l5BlkSumC aL5B1)
  (.seq (.asg l5N1 (.r oL))
  (.seq (.asg l5Base (.bin .mul (.k 2) (.r l5m)))
  (.seq (l5BlkSumC aL5B2)
  (.seq (.asg l5N2 (.r oL))
    (.ite (.r l5N0) (.r l5N1)
      -- N0 < N1: compare N1 vs N2
      (.ite (.r l5N1) (.r l5N2)
        -- N2 largest (rM = 2, rA = 0, rB = 1)
        (.seq (.asg l5RM (.k 2)) (.seq (.asg l5RA (.k 0)) (.seq (.asg l5RB (.k 1))
         (.seq (.asg l5NM (.r l5N2)) (.seq (.asg l5NA (.r l5N0)) (.seq (.asg l5NB (.r l5N1))
         (.seq (.asg l5C (.r l5N0)) (.seq (l5CopyC aL5B0 aL5SumA)
         (.seq (.asg l5C (.r l5N1)) (l5CopyC aL5B1 aL5SumB))))))))))
        -- N1 largest (rM = 1, rA = 0, rB = 2)
        (.seq (.asg l5RM (.k 1)) (.seq (.asg l5RA (.k 0)) (.seq (.asg l5RB (.k 2))
         (.seq (.asg l5NM (.r l5N1)) (.seq (.asg l5NA (.r l5N0)) (.seq (.asg l5NB (.r l5N2))
         (.seq (.asg l5C (.r l5N0)) (.seq (l5CopyC aL5B0 aL5SumA)
         (.seq (.asg l5C (.r l5N2)) (l5CopyC aL5B2 aL5SumB)))))))))))
      -- N1 ≤ N0: compare N0 vs N2
      (.ite (.r l5N0) (.r l5N2)
        -- N2 largest (rM = 2, rA = 0, rB = 1)
        (.seq (.asg l5RM (.k 2)) (.seq (.asg l5RA (.k 0)) (.seq (.asg l5RB (.k 1))
         (.seq (.asg l5NM (.r l5N2)) (.seq (.asg l5NA (.r l5N0)) (.seq (.asg l5NB (.r l5N1))
         (.seq (.asg l5C (.r l5N0)) (.seq (l5CopyC aL5B0 aL5SumA)
         (.seq (.asg l5C (.r l5N1)) (l5CopyC aL5B1 aL5SumB))))))))))
        -- N0 largest (rM = 0, rA = 1, rB = 2)
        (.seq (.asg l5RM (.k 0)) (.seq (.asg l5RA (.k 1)) (.seq (.asg l5RB (.k 2))
         (.seq (.asg l5NM (.r l5N0)) (.seq (.asg l5NA (.r l5N1)) (.seq (.asg l5NB (.r l5N2))
         (.seq (.asg l5C (.r l5N1)) (.seq (l5CopyC aL5B1 aL5SumA)
         (.seq (.asg l5C (.r l5N2)) (l5CopyC aL5B2 aL5SumB))))))))))))))))))))))

theorem l5SetupDictC_wfB : wfcB 2300 l5SetupDictC = true := by decide +kernel

/-! ## 5. Correctness Proofs -/

section DictProofs
variable {E : Env}

/-- Factored cell step `l5BinCell` for `l5BinC`. -/
private theorem l5BinCell_den (m i j : ℕ) (ρ0 : St)
    (hw : 1 ≤ E.w) (hmw : m < E.w) (hm1 : (m + 1) * (m + 1) < 2 ^ E.w)
    (hAb : E.A * ((m + 1) * (m + 1) + 1) ≤ 2 ^ (E.w - 1))
    (him : i ≤ m) (hjm : j ≤ m)
    (rGρ : ρ0.reg l5G = m + 1) (rIρ : ρ0.reg l5I = i) (rJρ : ρ0.reg l5J = j)
    (hprρ : ∀ i' < i, ∀ j' ≤ m, ρ0.arr aL5Bin (i' * (m + 1) + j') = i'.choose j') :
    ∃ ρ' c', den E l5BinCell ρ0 = (.ok ρ', c') ∧ c' ≤ 50 ∧
      ρ'.reg l5G = m + 1 ∧ ρ'.reg l5I = i ∧
      ρ'.arr aL5Bin (i * (m + 1) + j) = i.choose j ∧
      (∀ k, k ≠ i * (m + 1) + j → ρ'.arr aL5Bin k = ρ0.arr aL5Bin k) ∧
      (∀ a, a ≠ aL5Bin → ρ'.arr a = ρ0.arr a) ∧ ρ'.pos = ρ0.pos := by
  have h1w : 1 < 2 ^ E.w := lt_of_lt_of_le (by norm_num) (Nat.pow_le_pow_right (by norm_num) hw)
  have hm1_lt : m + 1 < 2 ^ E.w := by nlinarith
  have idx_lt : i * (m + 1) + j < (m + 1) * (m + 1) := by nlinarith
  have idx_w : i * (m + 1) + j < 2 ^ E.w := lt_trans idx_lt hm1
  have hsf_idx : E.A * (i * (m + 1) + j + 1) ≤ 2 ^ (E.w - 1) :=
    le_trans (Nat.mul_le_mul_left _ (by omega)) hAb
  set ρ1 := ρ0.set l5U (i * (m + 1) + j)
  have s1 : den E (.asg l5U (.bin .add (.bin .mul (.r l5I) (.r l5G)) (.r l5J))) ρ0 = (.ok ρ1, 6) := by
    simpa [ecost, cc] using al_asg (E := E) (σ := ρ0) (x := l5U)
      (e := .bin .add (.bin .mul (.r l5I) (.r l5G)) (.r l5J)) (v := i * (m + 1) + j) rfl (by
        simp only [ev, rIρ, rGρ, rJρ, Nat.mod_eq_of_lt (by omega : i < 2 ^ E.w), Nat.mod_eq_of_lt hm1_lt,
          Nat.mod_eq_of_lt (by omega : j < 2 ^ E.w)]
        rw [opv_mul (by nlinarith), opv_add idx_w, Nat.mod_eq_of_lt idx_w])
  have hch_lt : i.choose j < 2 ^ E.w := by
    have h1 : i.choose j ≤ 2 ^ i := Nat.choose_le_two_pow i j
    have h2 : 2 ^ i < 2 ^ E.w := Nat.pow_lt_pow_right (by norm_num) (by omega)
    omega
  have e0 : ev E ρ1 (.k 0) = 0 := by simp [ev]
  have heI : ev E ρ1 (.r l5I) = i := by simp [ev, ρ1, rIρ, Nat.mod_eq_of_lt (by omega : i < 2 ^ E.w)]
  have heJ : ev E ρ1 (.r l5J) = j := by simp [ev, ρ1, rJρ, Nat.mod_eq_of_lt (by omega : j < 2 ^ E.w)]
  have eU : ev E ρ1 (.r l5U) = i * (m + 1) + j := by simp [ev, ρ1, Nat.mod_eq_of_lt idx_w]
  have hsf_k : ∀ k : ℕ, sf E ρ1 (.k k) = true := fun _ => rfl
  have hsf_r : ∀ r : ℕ, sf E ρ1 (.r r) = true := fun _ => rfl
  have e1k : ev E ρ1 (.k 1) = 1 := by simp [ev, Nat.mod_eq_of_lt h1w]
  by_cases hj0 : j = 0
  · subst hj0
    have hst : den E (.sto aL5Bin (.r l5U) (.k 1)) ρ1 = (.ok (ρ1.setA aL5Bin (i * (m + 1) + 0) 1), 7) := by
      simp only [den, sf, eU, e1k, hsf_idx, decide_true, Bool.and_self, ↓reduceIte, ecost]; simp [cc]
    refine ⟨ρ1.setA aL5Bin (i * (m + 1) + 0) 1, _,
      den_seq s1 (l5_den_ite_f (hsf_k 0) (hsf_r l5J) (by rw [e0, heJ]; exact Nat.lt_irrefl 0) hst),
      by simp only [ecost]; simp [cc],
      by simp [ρ1, rGρ], by simp [ρ1, rIρ], by simp,
      fun k hk => by simp [show k ≠ i * (m + 1) by omega, ρ1],
      fun a ha => by rw [l5_setA_arr_ne _ _ _ ha]; rfl, rfl⟩
  · have hjpos : 0 < j := Nat.pos_of_ne_zero hj0
    by_cases hij : i < j
    · have hst : den E (.sto aL5Bin (.r l5U) (.k 0)) ρ1 = (.ok (ρ1.setA aL5Bin (i * (m + 1) + j) 0), 5) := by
        simp only [den, sf, eU, e0, hsf_idx, decide_true, Bool.and_self, ↓reduceIte, ecost, cc]
      refine ⟨ρ1.setA aL5Bin (i * (m + 1) + j) 0, _,
        den_seq s1 (l5_den_ite_t (hsf_k 0) (hsf_r l5J) (by rw [e0, heJ]; exact hjpos)
          (l5_den_ite_t (hsf_r l5I) (hsf_r l5J) (by rw [heI, heJ]; exact hij) hst)),
        by simp only [ecost]; simp [cc],
        by simp [ρ1, rGρ], by simp [ρ1, rIρ], by simp [Nat.choose_eq_zero_of_lt hij],
        fun k hk => by simp [hk, ρ1], fun a ha => by rw [l5_setA_arr_ne _ _ _ ha]; rfl, rfl⟩
    · have hipos : 0 < i := by omega
      have hi1m : (i - 1) * (m + 1) ≤ i * (m + 1) := Nat.mul_le_mul_right _ (by omega)
      have idx1_lt : (i - 1) * (m + 1) + (j - 1) < (m + 1) * (m + 1) := by omega
      have idx2_lt : (i - 1) * (m + 1) + j < (m + 1) * (m + 1) := by omega
      have hsf1 : E.A * ((i - 1) * (m + 1) + (j - 1) + 1) ≤ 2 ^ (E.w - 1) :=
        le_trans (Nat.mul_le_mul_left _ (by omega)) hAb
      have hsf2 : E.A * ((i - 1) * (m + 1) + j + 1) ≤ 2 ^ (E.w - 1) :=
        le_trans (Nat.mul_le_mul_left _ (by omega)) hAb
      have hv1 : ρ1.arr aL5Bin ((i - 1) * (m + 1) + (j - 1)) = (i - 1).choose (j - 1) :=
        hprρ (i - 1) (by omega) (j - 1) (by omega)
      have hv2 : ρ1.arr aL5Bin ((i - 1) * (m + 1) + j) = (i - 1).choose j :=
        hprρ (i - 1) (by omega) j hjm
      have hpas : (i - 1).choose (j - 1) + (i - 1).choose j = i.choose j := by
        obtain ⟨i', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hipos.ne'
        obtain ⟨j', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hjpos.ne'
        simp [Nat.choose_succ_succ]
      have eIdx1 : ev E ρ1 (.bin .add (.bin .mul (.bin .sub (.r l5I) (.k 1)) (.r l5G)) (.bin .sub (.r l5J) (.k 1))) =
          (i - 1) * (m + 1) + (j - 1) := by
        simp only [ev, ρ1, St.set_reg, show l5I ≠ l5U by decide, show l5G ≠ l5U by decide,
          show l5J ≠ l5U by decide, ↓reduceIte, rIρ, rGρ, rJρ,
          Nat.mod_eq_of_lt (by omega : i < 2 ^ E.w), Nat.mod_eq_of_lt (by omega : j < 2 ^ E.w),
          Nat.mod_eq_of_lt hm1_lt, Nat.mod_eq_of_lt h1w]
        rw [opv_sub (x := i) (y := 1) (by omega) (by omega),
            opv_sub (x := j) (y := 1) (by omega) (by omega),
            opv_mul (x := i - 1) (y := m + 1) (by omega), opv_add (lt_trans idx1_lt hm1)]
      have eIdx2 : ev E ρ1 (.bin .add (.bin .mul (.bin .sub (.r l5I) (.k 1)) (.r l5G)) (.r l5J)) =
          (i - 1) * (m + 1) + j := by
        simp only [ev, ρ1, St.set_reg, show l5I ≠ l5U by decide, show l5G ≠ l5U by decide,
          show l5J ≠ l5U by decide, ↓reduceIte, rIρ, rGρ, rJρ,
          Nat.mod_eq_of_lt (by omega : i < 2 ^ E.w), Nat.mod_eq_of_lt (by omega : j < 2 ^ E.w),
          Nat.mod_eq_of_lt hm1_lt, Nat.mod_eq_of_lt h1w]
        rw [opv_sub (x := i) (y := 1) (by omega) (by omega),
            opv_mul (x := i - 1) (y := m + 1) (by omega), opv_add (lt_trans idx2_lt hm1)]
      have eSum : ev E ρ1 (.bin .add
          (.ld aL5Bin (.bin .add (.bin .mul (.bin .sub (.r l5I) (.k 1)) (.r l5G)) (.bin .sub (.r l5J) (.k 1))))
          (.ld aL5Bin (.bin .add (.bin .mul (.bin .sub (.r l5I) (.k 1)) (.r l5G)) (.r l5J)))) = i.choose j := by
        show opv E.w .add (ρ1.arr aL5Bin (ev E ρ1 _)) (ρ1.arr aL5Bin (ev E ρ1 _)) = i.choose j
        rw [eIdx1, eIdx2, hv1, hv2, opv_add (by omega), hpas]
      have hst : den E (.sto aL5Bin (.r l5U) (.bin .add
          (.ld aL5Bin (.bin .add (.bin .mul (.bin .sub (.r l5I) (.k 1)) (.r l5G)) (.bin .sub (.r l5J) (.k 1))))
          (.ld aL5Bin (.bin .add (.bin .mul (.bin .sub (.r l5I) (.k 1)) (.r l5G)) (.r l5J))))) ρ1 =
          (.ok (ρ1.setA aL5Bin (i * (m + 1) + j) (i.choose j)),
            ecost (.r l5U) + ecost (.bin .add
              (.ld aL5Bin (.bin .add (.bin .mul (.bin .sub (.r l5I) (.k 1)) (.r l5G)) (.bin .sub (.r l5J) (.k 1))))
              (.ld aL5Bin (.bin .add (.bin .mul (.bin .sub (.r l5I) (.k 1)) (.r l5G)) (.r l5J)))) + 3) := by
        simp only [den, sf, eIdx1, eIdx2, hsf1, hsf2, eU, hsf_idx, decide_true, Bool.and_self, ↓reduceIte, eSum]
      refine ⟨ρ1.setA aL5Bin (i * (m + 1) + j) (i.choose j), _,
        den_seq s1 (l5_den_ite_t (hsf_k 0) (hsf_r l5J) (by rw [e0, heJ]; exact hjpos)
          (l5_den_ite_f (hsf_r l5I) (hsf_r l5J) (by rw [heI, heJ]; exact hij) hst)),
        by simp only [ecost]; simp [cc],
        by simp [ρ1, rGρ], by simp [ρ1, rIρ], by simp, fun k hk => by simp [hk, ρ1],
        fun a ha => by rw [l5_setA_arr_ne _ _ _ ha]; rfl, rfl⟩

/-- `l5BinC` fills `aL5Bin[i * (m + 1) + j] = i.choose j` for all `i, j ≤ m`. -/
theorem l5BinC_den (m : ℕ) (σ : St)
    (hw : 1 ≤ E.w) (hmw : m < E.w) (hm1 : (m + 1) * (m + 1) < 2 ^ E.w)
    (hAb : E.A * ((m + 1) * (m + 1) + 1) ≤ 2 ^ (E.w - 1))
    (rm : σ.reg l5m = m) :
    ∃ τ c, den E l5BinC σ = (.ok τ, c) ∧
      c ≤ 60 * (m + 1) * (m + 1) + 20 ∧
      (∀ i ≤ m, ∀ j ≤ m, τ.arr aL5Bin (i * (m + 1) + j) = i.choose j) ∧
      (∀ y, y ∉ wr l5BinC → τ.reg y = σ.reg y) ∧
      (∀ a, a ≠ aL5Bin → τ.arr a = σ.arr a) ∧ τ.pos = σ.pos := by
  have h1w : 1 < 2 ^ E.w := lt_of_lt_of_le (by norm_num) (Nat.pow_le_pow_right (by norm_num) hw)
  have hm1_lt : m + 1 < 2 ^ E.w := by nlinarith
  set σ1 := σ.set l5G (m + 1)
  have e1 : den E (.asg l5G (.bin .add (.r l5m) (.k 1))) σ = (.ok σ1, 6) := by
    simpa [ecost, cc] using al_asg (E := E) (σ := σ) (x := l5G) (e := .bin .add (.r l5m) (.k 1))
      (v := m + 1) rfl (by
        simp only [ev, rm, Nat.mod_eq_of_lt (by omega : m < 2 ^ E.w), Nat.mod_eq_of_lt h1w]
        rw [opv_add' E.w m 1 hm1_lt, Nat.mod_eq_of_lt hm1_lt])
  let Iout : ℕ → St → Prop := fun i τ =>
    τ.reg l5G = m + 1 ∧
    (∀ i' < i, ∀ j ≤ m, τ.arr aL5Bin (i' * (m + 1) + j) = i'.choose j) ∧
    (∀ a, a ≠ aL5Bin → τ.arr a = σ.arr a) ∧ τ.pos = σ.pos
  obtain ⟨τ, c', hrep, hc', hIend⟩ := rep_inv (E := E) (s := .rep l5J l5G l5BinCell) (c := l5I) (n := l5G) (σ := σ1)
    (by simp [σ1, hm1_lt]) (56 * (m + 1) + 6) Iout
    ⟨by simp [σ1], fun _ hi => absurd hi (Nat.not_lt_zero _), fun _ _ => rfl, rfl⟩
    (by
      intro i hi τ ⟨rGt, hprev, hat, hpt⟩
      have him : i ≤ m := by simp [σ1] at hi; omega
      set τ0 := τ.set l5I i
      let Iin : ℕ → St → Prop := fun j ρ =>
        ρ.reg l5G = m + 1 ∧ ρ.reg l5I = i ∧
        (∀ i' < i, ∀ j' ≤ m, ρ.arr aL5Bin (i' * (m + 1) + j') = i'.choose j') ∧
        (∀ j' < j, ρ.arr aL5Bin (i * (m + 1) + j') = i.choose j') ∧
        (∀ a, a ≠ aL5Bin → ρ.arr a = σ.arr a) ∧ ρ.pos = σ.pos
      obtain ⟨τ1, c1, hrin, hcin, hIin⟩ := rep_inv (E := E) (s := l5BinCell) (c := l5J) (n := l5G) (σ := τ0)
        (by simp [τ0, rGt, hm1_lt]) 52 Iin
        ⟨by simp [τ0, rGt], by simp [τ0], hprev, fun _ hj => absurd hj (Nat.not_lt_zero _), hat, hpt⟩
        (by
          intro j hj ρ ⟨rGρ, rIρ, hprρ, hcurρ, haρ, hpρ⟩
          have hjm : j ≤ m := by simp [τ0, rGt] at hj; omega
          set ρ0 := ρ.set l5J j
          obtain ⟨ρ', c', hcell, hc', rG', rI', hcur', hoth', ha', hp'⟩ :=
            l5BinCell_den (E := E) m i j ρ0 hw hmw hm1 hAb him hjm
              (by simp [ρ0, rGρ]) (by simp [ρ0, rIρ]) (by simp [ρ0]) hprρ
          refine ⟨ρ', c', hcell, by omega, rG', rI', ?_, ?_,
            fun a ha => by rw [ha' a ha]; exact haρ a ha, by rw [hp']; exact hpρ⟩
          · intro i' hi' j' hj'
            have hne : i' * (m + 1) + j' ≠ i * (m + 1) + j := by nlinarith
            rw [hoth' _ hne]; exact hprρ i' hi' j' hj'
          · intro j' hj'
            rcases Nat.lt_succ_iff_lt_or_eq.mp hj' with hlt | hjeq
            · have hne : i * (m + 1) + j' ≠ i * (m + 1) + j := by omega
              rw [hoth' _ hne]; exact hcurρ j' hlt
            · subst hjeq; exact hcur')
      have hG0 : τ0.reg l5G = m + 1 := by simp [τ0, rGt]
      rw [hG0] at hcin hIin
      refine ⟨τ1.set l5J (m + 1), c1, by rw [hG0] at hrin; exact hrin, by omega,
        by simp [hIin.1], ?_, hIin.2.2.2.2.1, hIin.2.2.2.2.2⟩
      intro i' hi' j' hj'
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi' with hlt | hieq
      · exact hIin.2.2.1 i' hlt j' hj'
      · subst hieq; exact hIin.2.2.2.1 j' (by omega))
  have hG1 : σ1.reg l5G = m + 1 := by simp [σ1]
  rw [hG1] at hrep hc' hIend
  have hall : den E l5BinC σ = (.ok (τ.set l5I (m + 1)), 6 + c') := den_seq e1 hrep
  refine ⟨τ.set l5I (m + 1), _, hall, ?_, ?_,
    fun y hy => den_frame (E := E) l5BinC σ _ (by rw [hall]) y hy,
    fun a ha => hIend.2.2.1 a ha, hIend.2.2.2⟩
  · nlinarith
  · intro i hi j hj; exact hIend.2.1 i (by omega) j hj

/-- Bit-mask subset sum of `c[base .. base + m)`. -/
def blkMaskSum (c : ℕ → ℕ) (base m mask : ℕ) : ℕ :=
  ∑ j ∈ (range m).filter (fun j => mask.testBit j), c (base + j)

theorem blkMaskSum_eq_blockFin {n m r : ℕ} (hmr : (r + 1) * m ≤ n) (c : ℕ → ℕ) (mask : ℕ) :
    ((blkMaskSum c (r * m) m mask : ℕ) : ℤ) =
      ∑ i ∈ (blockFin n m r).filter (fun i : Fin n => mask.testBit (i.val - r * m)), (c i.val : ℤ) := by
  rcases Nat.eq_zero_or_pos m with rfl | hmpos
  · simp [blkMaskSum, blockFin]
  have hrm : r * m + m ≤ n := by nlinarith
  have hrm_eq : (r + 1) * m = r * m + m := by ring
  unfold blkMaskSum
  rw [Nat.cast_sum]
  refine sum_nbij' (fun j => if h : j < m then ⟨r * m + j, by omega⟩ else ⟨0, by omega⟩) (fun i : Fin n => i.val - r * m) ?_ ?_ ?_ ?_ ?_
  · intro j hj
    simp only [mem_filter, mem_range] at hj
    simp only [hj.1, ↓reduceDIte, mem_filter, blockFin, mem_univ, true_and, Nat.add_sub_cancel_left, hrm_eq]
    exact ⟨⟨by omega, by omega⟩, hj.2⟩
  · intro i hi
    simp only [mem_filter, blockFin, mem_univ, true_and, hrm_eq] at hi
    simp only [mem_filter, mem_range]
    exact ⟨by omega, hi.2⟩
  · intro j hj
    simp only [mem_filter, mem_range] at hj
    simp [hj.1]
  · intro i hi
    simp only [mem_filter, blockFin, mem_univ, true_and, hrm_eq] at hi
    have hlt : i.val - r * m < m := by omega
    apply Fin.ext; simp [hlt]; omega
  · intro j hj
    simp only [mem_filter, mem_range] at hj
    simp [hj.1]

/-- Factored single-mask body `l5BlkSumOne` for `l5BlkSumC`. -/
private theorem l5BlkSumOne_den (n m r mask : ℕ) (c : ℕ → ℕ) (τ0 : St)
    (hA : 1 ≤ E.A) (hw : 1 ≤ E.w) (hmw : m < E.w) (hmr : (r + 1) * m ≤ n) (hmask : mask < 2 ^ m)
    (hSumW : (∑ j ∈ range n, c j) < 2 ^ E.w)
    (hAn : E.A * (n + 1) ≤ 2 ^ (E.w - 1))
    (hA2m : E.A * (4 * 2 ^ m + 4) ≤ 2 ^ (E.w - 1))
    (rm : τ0.reg l5m = m) (rBase : τ0.reg l5Base = r * m) (hrI : τ0.reg l5I = mask)
    (hc : ∀ j < n, τ0.arr aL5W j = c j) :
    ∃ τ' c', den E l5BlkSumOne τ0 = (.ok τ', c') ∧ c' ≤ 26 * m + 20 ∧
      τ'.arr aL5Tmp mask = blkMaskSum c (r * m) m mask ∧
      (∀ k, k ≠ mask → τ'.arr aL5Tmp k = τ0.arr aL5Tmp k) ∧
      (∀ y, y ∉ wr l5BlkSumOne → τ'.reg y = τ0.reg y) ∧
      (∀ a, a ≠ aL5Tmp → τ'.arr a = τ0.arr a) ∧ τ'.pos = τ0.pos := by
  have h1w : 1 < 2 ^ E.w := lt_of_lt_of_le (by norm_num) (Nat.pow_le_pow_right (by norm_num) hw)
  have hrm_m : r * m + m ≤ n := by nlinarith [hmr]
  have h2m_lt : 2 ^ m < 2 ^ E.w := Nat.pow_lt_pow_right (by norm_num) hmw
  have hmlt : m < 2 ^ E.w := lt_trans hmw Nat.lt_two_pow_self
  have hmask_lt : mask < 2 ^ E.w := lt_trans hmask h2m_lt
  have hnw : n < 2 ^ E.w := by
    have : n + 1 ≤ 2 ^ (E.w - 1) := le_trans (Nat.le_mul_of_pos_left _ hA) hAn
    have : 2 ^ (E.w - 1) < 2 ^ E.w := Nat.pow_lt_pow_right (by norm_num) (by omega)
    omega
  have hrm_lt : r * m < 2 ^ E.w := by omega
  set τa := τ0.set l5U 0
  have s1 : den E (.asg l5U (.k 0)) τ0 = (.ok τa, 2) := by simp [den, ev, sf, ecost, τa]
  set τb := τa.set l5V mask
  have s2 : den E (.asg l5V (.r l5I)) τa = (.ok τb, 2) :=
    al_asg rfl (by simp [ev, τa, hrI, Nat.mod_eq_of_lt hmask_lt])
  let Iin : ℕ → St → Prop := fun j ρ =>
    ρ.reg l5m = m ∧ ρ.reg l5Base = r * m ∧ ρ.reg l5I = mask ∧
    ρ.reg l5U = ∑ k ∈ (range j).filter (fun k => mask.testBit k), c (r * m + k) ∧
    ρ.reg l5V = mask >>> j ∧ ρ.arr = τ0.arr ∧ ρ.pos = τ0.pos
  obtain ⟨τc, c2, hrin, hcin, hIin⟩ := rep_inv (E := E)
    (s := .seq (.ite (.k 0) (.bin .and (.r l5V) (.k 1))
        (.asg l5U (.bin .add (.r l5U) (.ld aL5W (.bin .add (.r l5Base) (.r l5J))))) .skip)
      (.asg l5V (.bin .shr (.r l5V) (.k 1))))
    (c := l5J) (n := l5m) (σ := τb) (by simp [τb, τa, rm, hmlt]) 22 Iin
    ⟨by simp [τb, τa, rm], by simp [τb, τa, rBase], by simp [τb, τa, hrI],
     by simp [τb, τa], by simp [τb], rfl, rfl⟩
    (by
      intro j hj ρ ⟨rmρ, rBρ, rIρ, rUρ, rVρ, haρ, hpρ⟩
      have hjm : j < m := by simp [τb, τa, rm] at hj; exact hj
      set ρ0 := ρ.set l5J j
      have hrmj : r * m + j < n := by omega
      have hsf_j : E.A * (r * m + j + 1) ≤ 2 ^ (E.w - 1) := le_trans (Nat.mul_le_mul_left _ (by omega)) hAn
      have hU_le : ρ0.reg l5U ≤ ∑ k ∈ range n, c k := by
        simp only [ρ0, St.set_reg, show l5U ≠ l5J by decide, ↓reduceIte, rUρ]
        have hsub : ((range j).filter fun k => mask.testBit k).image (fun k => r * m + k) ⊆ range n := by
          intro x hx; obtain ⟨k, hk, rfl⟩ := mem_image.mp hx
          have := mem_range.mp (mem_filter.mp hk).1; exact mem_range.mpr (by omega)
        calc ∑ k ∈ (range j).filter (fun k => mask.testBit k), c (r * m + k)
            = ∑ x ∈ ((range j).filter fun k => mask.testBit k).image (fun k => r * m + k), c x := by
              rw [sum_image]; intro a _ b _ h; exact Nat.add_left_cancel h
          _ ≤ ∑ x ∈ range n, c x := sum_le_sum_of_subset hsub
      have hU_lt : ρ0.reg l5U < 2 ^ E.w := lt_of_le_of_lt hU_le hSumW
      have hV_lt : mask >>> j < 2 ^ E.w := lt_of_le_of_lt (Nat.shiftRight_le mask j) hmask_lt
      have eAnd : ev E ρ0 (.bin .and (.r l5V) (.k 1)) = if mask.testBit j then 1 else 0 := by
        simp only [ev, ρ0, St.set_reg, show l5V ≠ l5J by decide, ↓reduceIte, rVρ,
          Nat.mod_eq_of_lt hV_lt, Nat.mod_eq_of_lt h1w, opv, l5_shr_and_one]
      have eNextV : ∀ ρ', ρ'.reg l5V = mask >>> j →
          den E (.asg l5V (.bin .shr (.r l5V) (.k 1))) ρ' = (.ok (ρ'.set l5V (mask >>> (j + 1))), 6) := by
        intro ρ' hV'
        simpa [ecost, cc] using al_asg (E := E) (σ := ρ') (x := l5V)
          (e := .bin .shr (.r l5V) (.k 1)) (v := mask >>> (j + 1)) rfl (by
            simp only [ev, hV', Nat.mod_eq_of_lt hV_lt, Nat.mod_eq_of_lt h1w, opv]
            rw [Nat.shiftRight_add, Nat.mod_eq_of_lt (lt_of_le_of_lt (Nat.shiftRight_le _ _) hV_lt)])
      have h0 : ev E ρ0 (.k 0) = 0 := by simp [ev]
      have hsf_k0 : sf E ρ0 (.k 0) = true := rfl
      have hsf_and : sf E ρ0 (.bin .and (.r l5V) (.k 1)) = true := rfl
      by_cases htb : mask.testBit j
      · have hadd_le : ρ0.reg l5U + c (r * m + j) ≤ ∑ k ∈ range n, c k := by
          simp only [ρ0, St.set_reg, show l5U ≠ l5J by decide, ↓reduceIte, rUρ]
          have hnot : r * m + j ∉ ((range j).filter fun k => mask.testBit k).image (fun k => r * m + k) := by
            intro hmem; obtain ⟨k, hk, heq⟩ := mem_image.mp hmem
            have := mem_range.mp (mem_filter.mp hk).1; omega
          have hsub : insert (r * m + j) (((range j).filter fun k => mask.testBit k).image (fun k => r * m + k)) ⊆ range n := by
            refine insert_subset (mem_range.mpr hrmj) ?_
            intro x hx; obtain ⟨k, hk, rfl⟩ := mem_image.mp hx
            have := mem_range.mp (mem_filter.mp hk).1; exact mem_range.mpr (by omega)
          calc (∑ k ∈ (range j).filter (fun k => mask.testBit k), c (r * m + k)) + c (r * m + j)
              = c (r * m + j) + ∑ x ∈ ((range j).filter fun k => mask.testBit k).image (fun k => r * m + k), c x := by
                rw [add_comm, sum_image]; intro a _ b _ h; exact Nat.add_left_cancel h
            _ = ∑ x ∈ insert (r * m + j) (((range j).filter fun k => mask.testBit k).image (fun k => r * m + k)), c x :=
                (sum_insert hnot).symm
            _ ≤ ∑ x ∈ range n, c x := sum_le_sum_of_subset hsub
        have hadd_lt : ρ0.reg l5U + c (r * m + j) < 2 ^ E.w := lt_of_le_of_lt hadd_le hSumW
        have eIdx : ev E ρ0 (.bin .add (.r l5Base) (.r l5J)) = r * m + j := by
          simp only [ev, ρ0, St.set_reg, show l5Base ≠ l5J by decide, ↓reduceIte, rBρ,
            Nat.mod_eq_of_lt hrm_lt, Nat.mod_eq_of_lt (by omega : j < 2 ^ E.w)]
          exact opv_add (by omega)
        have hW_val : ρ0.arr aL5W (r * m + j) = c (r * m + j) := by rw [show ρ0.arr = τ0.arr from haρ]; exact hc _ hrmj
        set ρ1 := ρ0.set l5U (ρ0.reg l5U + c (r * m + j))
        have eAdd : ev E ρ0 (.bin .add (.r l5U) (.ld aL5W (.bin .add (.r l5Base) (.r l5J)))) =
            ρ0.reg l5U + c (r * m + j) := by
          show opv E.w .add (ρ0.reg l5U % 2 ^ E.w) (ρ0.arr aL5W (ev E ρ0 _)) = _
          rw [eIdx, hW_val, Nat.mod_eq_of_lt hU_lt, opv_add hadd_lt]
        have hasg : den E (.asg l5U (.bin .add (.r l5U) (.ld aL5W (.bin .add (.r l5Base) (.r l5J))))) ρ0 =
            (.ok ρ1, 9) := by
          simp only [den, sf, eIdx, hsf_j, decide_true, Bool.and_self, ↓reduceIte, eAdd,
            Nat.mod_eq_of_lt hadd_lt, ecost, ρ1]
        have si := l5_den_ite_t (s2 := .skip) hsf_k0 hsf_and (by rw [h0, eAnd, if_pos htb]; norm_num) hasg
        have sv := eNextV ρ1 (by simp [ρ1, ρ0, rVρ])
        refine ⟨ρ1.set l5V (mask >>> (j + 1)), _, den_seq si sv, by simp only [ecost]; simp [cc],
          by simp [ρ1, ρ0, rmρ], by simp [ρ1, ρ0, rBρ], by simp [ρ1, ρ0, rIρ], ?_, by simp, haρ, hpρ⟩
        rw [range_add_one, filter_insert, if_pos htb, sum_insert (by simp)]
        simp only [St.set_reg, show l5U ≠ l5V by decide, ↓reduceIte, ρ1, ρ0,
          show l5U ≠ l5J by decide, rUρ]; ring
      · have hsk : den E .skip ρ0 = (.ok ρ0, 0) := rfl
        have si := l5_den_ite_f (s1 := .asg l5U (.bin .add (.r l5U) (.ld aL5W (.bin .add (.r l5Base) (.r l5J)))))
          hsf_k0 hsf_and (by rw [h0, eAnd, if_neg htb]; exact Nat.lt_irrefl 0) hsk
        have sv := eNextV ρ0 (by simp [ρ0, rVρ])
        refine ⟨ρ0.set l5V (mask >>> (j + 1)), _, den_seq si sv, by simp only [ecost]; simp [cc],
          by simp [ρ0, rmρ], by simp [ρ0, rBρ], by simp [ρ0, rIρ], ?_, by simp, haρ, hpρ⟩
        rw [range_add_one, filter_insert, if_neg htb]; simp [ρ0, rUρ])
  have rm_b : τb.reg l5m = m := by simp [τb, τa, rm]
  rw [rm_b] at hrin hcin hIin
  set τd := τc.set l5J m
  have hsf_m : E.A * (mask + 1) ≤ 2 ^ (E.w - 1) := le_trans (Nat.mul_le_mul_left _ (by omega)) hA2m
  have hU_m : τd.reg l5U = blkMaskSum c (r * m) m mask := by simp [τd, hIin.2.2.2.1, blkMaskSum]
  have hU_lt : blkMaskSum c (r * m) m mask < 2 ^ E.w := by
    have hle : blkMaskSum c (r * m) m mask ≤ ∑ k ∈ range n, c k := by
      unfold blkMaskSum
      have hsub : ((range m).filter fun k => mask.testBit k).image (fun k => r * m + k) ⊆ range n := by
        intro x hx; obtain ⟨k, hk, rfl⟩ := mem_image.mp hx
        have := mem_range.mp (mem_filter.mp hk).1; exact mem_range.mpr (by nlinarith)
      calc _ = ∑ x ∈ ((range m).filter fun k => mask.testBit k).image (fun k => r * m + k), c x := by
            rw [sum_image]; intro a _ b _ h; exact Nat.add_left_cancel h
        _ ≤ _ := sum_le_sum_of_subset hsub
    exact lt_of_le_of_lt hle hSumW
  have s3 : den E (.sto aL5Tmp (.r l5I) (.r l5U)) τd = (.ok (τd.setA aL5Tmp mask (blkMaskSum c (r * m) m mask)), 5) := by
    have hI_d : τd.reg l5I = mask := by simp [τd, hIin.2.2.1]
    simp only [den, sf, ev, hI_d, hU_m, Nat.mod_eq_of_lt hmask_lt, hsf_m, decide_true, Bool.and_self,
      ↓reduceIte, Nat.mod_eq_of_lt hU_lt, ecost]
  have hall1 : den E l5BlkSumOne τ0 = (.ok (τd.setA aL5Tmp mask (blkMaskSum c (r * m) m mask)), 2 + (2 + (c2 + 5))) := by
    unfold l5BlkSumOne; rw [den_seq_ok s1, den_seq_ok s2, den_seq_ok hrin, s3]
  refine ⟨τd.setA aL5Tmp mask (blkMaskSum c (r * m) m mask), _, hall1, by omega,
    by simp, fun k hk => by simp [hk, τd, hIin.2.2.2.2.2.1],
    fun y hy => den_frame (E := E) l5BlkSumOne τ0 _ (by rw [hall1]) y hy,
    fun a ha => by rw [l5_setA_arr_ne _ _ _ ha]; exact congrFun hIin.2.2.2.2.2.1 a,
    by simp [τd, hIin.2.2.2.2.2.2]⟩

/-- `l5BlkSumC aOut` computes sorted deduplicated `sumSet` of block `r` into `aOut`. -/
theorem l5BlkSumC_den (aOut n m r : ℕ) (c : ℕ → ℕ) (σ : St)
    (hne : aL5Tmp ≠ aOut) (hWne1 : aL5W ≠ aL5Tmp) (hWne2 : aL5W ≠ aOut)
    (hA : 1 ≤ E.A) (hw : 1 ≤ E.w) (hmw : m < E.w) (hmr : (r + 1) * m ≤ n)
    (hSumW : (∑ j ∈ range n, c j) < 2 ^ E.w)
    (hAn : E.A * (n + 1) ≤ 2 ^ (E.w - 1))
    (hA2m : E.A * (4 * 2 ^ m + 4) ≤ 2 ^ (E.w - 1))
    (rm : σ.reg l5m = m) (rPow : σ.reg l5PowM = 2 ^ m) (rBase : σ.reg l5Base = r * m)
    (hc : ∀ j < n, σ.arr aL5W j = c j) :
    ∃ τ c_st, den E (l5BlkSumC aOut) σ = (.ok τ, c_st) ∧
      c_st ≤ 2 ^ m * (26 * m + 25) + 350 * (2 ^ m * (m + 1) + 1) + 15 ∧
      (∃ L', ArrL aOut L' τ ∧ τ.reg oL = L'.length ∧ L'.Pairwise (· < ·) ∧
        (∀ x : ℕ, x ∈ L' ↔ (x : ℤ) ∈ sumSet (fun i : Fin n => (c i.val : ℤ)) (blockFin n m r))) ∧
      (∀ y, y ∉ wr (l5BlkSumC aOut) → τ.reg y = σ.reg y) ∧
      (∀ a, a ≠ aL5Tmp → a ≠ aOut → τ.arr a = σ.arr a) ∧ τ.pos = σ.pos := by
  have h2m_lt : 2 ^ m < 2 ^ E.w := Nat.pow_lt_pow_right (by norm_num) hmw
  let rawL : List ℕ := (List.range (2 ^ m)).map (blkMaskSum c (r * m) m)
  let Iout : ℕ → St → Prop := fun t τ =>
    τ.reg l5m = m ∧ τ.reg l5PowM = 2 ^ m ∧ τ.reg l5Base = r * m ∧
    (∀ k < t, τ.arr aL5Tmp k = blkMaskSum c (r * m) m k) ∧
    (∀ a, a ≠ aL5Tmp → τ.arr a = σ.arr a) ∧ τ.pos = σ.pos
  obtain ⟨τ1, c1, hrep, hc1, hI1⟩ := rep_inv (E := E) (s := l5BlkSumOne) (c := l5I) (n := l5PowM) (σ := σ)
    (by rw [rPow]; exact h2m_lt) (26 * m + 20) Iout
    ⟨rm, rPow, rBase, fun _ hk => absurd hk (Nat.not_lt_zero _), fun _ _ => rfl, rfl⟩
    (by
      intro mask hmask τ ⟨rmt, rPt, rBt, hprev, hat, hpt⟩
      rw [rPow] at hmask
      set τ0 := τ.set l5I mask
      obtain ⟨τ', c', hstep, hc', hcur, hkeep, hfr, ha', hp'⟩ :=
        l5BlkSumOne_den (E := E) n m r mask c τ0 hA hw hmw hmr hmask hSumW hAn hA2m
          (by simp [τ0, rmt]) (by simp [τ0, rBt]) (by simp [τ0])
          (fun j hj => by rw [show τ0.arr aL5W = σ.arr aL5W from hat aL5W hWne1]; exact hc j hj)
      refine ⟨τ', c', hstep, hc',
        by rw [hfr l5m (by decide +kernel)]; simp [τ0, rmt],
        by rw [hfr l5PowM (by decide +kernel)]; simp [τ0, rPt],
        by rw [hfr l5Base (by decide +kernel)]; simp [τ0, rBt], ?_,
        fun a ha => by rw [ha' a ha]; exact hat a ha, by rw [hp']; exact hpt⟩
      intro k hk
      rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | rfl
      · rw [hkeep k hlt.ne]; exact hprev k hlt
      · exact hcur)
  rw [rPow] at hrep hc1 hI1
  set τ2 := τ1.set l5I (2 ^ m)
  set τ3 := τ2.set oN (2 ^ m)
  have sN : den E (.asg oN (.r l5PowM)) τ2 = (.ok τ3, 2) :=
    al_asg rfl (by simp [ev, τ2, hI1.2.1, Nat.mod_eq_of_lt h2m_lt])
  have hArr : ArrL aL5Tmp rawL τ3 := by
    intro k hk
    simp only [rawL, List.length_map, List.length_range] at hk
    simp only [τ3, τ2, St.set_arr, hI1.2.2.2.1 k hk, rawL, List.getElem_map, List.getElem_range]
  have hlen : rawL.length = 2 ^ m := by simp [rawL]
  obtain ⟨τ4, c4, hdd, hc4, ⟨L', hArr', hL', hPair, hMem⟩, hfr4, ha4, hp4⟩ :=
    sortDD_den (E := E) aL5Tmp aOut rawL τ3 hne hA hw (by rw [hlen]; exact hA2m) hArr (by simp [τ3, hlen])
  have hall : den E (l5BlkSumC aOut) σ = (.ok τ4, c1 + (2 + c4)) := by
    unfold l5BlkSumC; rw [den_seq_ok hrep, den_seq_ok sN, hdd]
  have hlog : Nat.log 2 (2 ^ m) = m := Nat.log_pow (by norm_num) m
  rw [hlen, hlog] at hc4
  have hrm_eq : (r + 1) * m = r * m + m := by ring
  refine ⟨τ4, _, hall, ?_, ⟨L', hArr', hL', hPair, ?_⟩,
    fun y hy => den_frame (E := E) (l5BlkSumC aOut) σ τ4 (by rw [hall]) y hy,
    fun a ha1 ha2 => by rw [ha4 a ha1 ha2]; simp [τ3, τ2, hI1.2.2.2.2.1 a ha1],
    by rw [hp4]; exact hI1.2.2.2.2.2⟩
  · have h1 : 2 ^ m * (26 * m + 20 + 3) ≤ 2 ^ m * (26 * m + 25) := Nat.mul_le_mul_left _ (by omega)
    omega
  intro x
  rw [hMem]
  clear hrep hc1 hI1 hdd hc4 hfr4 ha4 hp4 hall hArr hArr' hL' hPair hMem
  simp only [rawL, List.mem_map, List.mem_range, mem_sumSet]
  constructor
  · rintro ⟨mask, hmask, rfl⟩
    refine ⟨(blockFin n m r).filter (fun i : Fin n => mask.testBit (i.val - r * m)),
      filter_subset _ _, (blkMaskSum_eq_blockFin hmr c mask).symm⟩
  · rintro ⟨S, hS, hsum⟩
    have hinj : Set.InjOn (fun i : Fin n => i.val - r * m) S := by
      intro i1 h1 i2 h2 heq
      have b1 := hS h1; have b2 := hS h2
      simp only [blockFin, mem_filter, mem_univ, true_and, hrm_eq] at b1 b2
      dsimp only at heq
      exact Fin.ext (by omega)
    set img := S.image (fun i : Fin n => i.val - r * m)
    have hsub : img ⊆ range m := by
      intro k hk; obtain ⟨i, hi, rfl⟩ := mem_image.mp hk
      have hib := hS hi; simp only [blockFin, mem_filter, mem_univ, true_and, hrm_eq] at hib
      exact mem_range.mpr (by omega)
    set mask : ℕ := ∑ k ∈ img, 2 ^ k
    have hmask_lt : mask < 2 ^ m :=
      lt_of_le_of_lt (sum_le_sum_of_subset hsub) (sum_two_pow_lt m)
    have hfilt : (blockFin n m r).filter (fun i : Fin n => mask.testBit (i.val - r * m)) = S := by
      ext i; simp only [mem_filter, mask, l5_testBit_sum_two_pow, decide_eq_true_eq, img, mem_image]
      constructor
      · rintro ⟨hib, j, hjS, heq⟩
        have hjb := hS hjS; simp only [blockFin, mem_filter, mem_univ, true_and, hrm_eq] at hib hjb
        have : i = j := Fin.ext (by omega)
        rwa [this]
      · intro hiS; exact ⟨hS hiS, i, hiS, rfl⟩
    refine ⟨mask, hmask_lt, ?_⟩
    have hZ : ((blkMaskSum c (r * m) m mask : ℕ) : ℤ) = (x : ℤ) := by
      rw [blkMaskSum_eq_blockFin hmr c mask, hfilt, hsum]
    exact_mod_cast hZ

/-- Length of a strictly sorted `ℕ`-list matching `sumSet` of nonnegative weights equals `sumSet.card`. -/
theorem card_sumSet_eq_length {n : ℕ} (c : ℕ → ℕ) (V : Finset (Fin n)) (L' : List ℕ)
    (hPair : L'.Pairwise (· < ·))
    (hMem : ∀ x : ℕ, x ∈ L' ↔ (x : ℤ) ∈ sumSet (fun i : Fin n => (c i.val : ℤ)) V) :
    L'.length = (sumSet (fun i : Fin n => (c i.val : ℤ)) V).card := by
  have hnd : L'.Nodup := hPair.imp fun h => ne_of_lt h
  have hcard : L'.length = L'.toFinset.card := (List.toFinset_card_of_nodup hnd).symm
  rw [hcard]
  have hbij : L'.toFinset.image (fun x : ℕ => (x : ℤ)) = sumSet (fun i : Fin n => (c i.val : ℤ)) V := by
    ext z
    simp only [mem_image, List.mem_toFinset]
    constructor
    · rintro ⟨x, hx, rfl⟩; exact (hMem x).mp hx
    · intro hz
      obtain ⟨S, hS, rfl⟩ := mem_sumSet.mp hz
      refine ⟨∑ i ∈ S, c i.val, (hMem _).mpr ?_, by rw [Nat.cast_sum]⟩
      rw [mem_sumSet]; exact ⟨S, hS, by rw [Nat.cast_sum]⟩
  rw [← hbij, card_image_of_injective _ Nat.cast_injective]

/-- `l5CopyC aSrc aDst` copies `len` elements from `aSrc` to `aDst`. -/
theorem l5CopyC_den (aSrc aDst : ℕ) (L : List ℕ) (σ : St)
    (hne : aSrc ≠ aDst) (hw : 1 ≤ E.w)
    (hAL : E.A * (L.length + 1) ≤ 2 ^ (E.w - 1)) (hA : 1 ≤ E.A)
    (hArr : ArrL aSrc L σ) (hLt : ∀ x ∈ L, x < 2 ^ E.w)
    (rC : σ.reg l5C = L.length) :
    ∃ τ c, den E (l5CopyC aSrc aDst) σ = (.ok τ, c) ∧
      c ≤ 15 * L.length + 10 ∧
      ArrL aDst L τ ∧
      (∀ y, y ≠ l5I → τ.reg y = σ.reg y) ∧
      (∀ a, a ≠ aDst → τ.arr a = σ.arr a) ∧ τ.pos = σ.pos := by
  have hLw : L.length < 2 ^ E.w := by
    have h1 : L.length + 1 ≤ 2 ^ (E.w - 1) := le_trans (Nat.le_mul_of_pos_left _ hA) hAL
    have h2 : 2 ^ (E.w - 1) < 2 ^ E.w := Nat.pow_lt_pow_right (by norm_num) (by omega)
    omega
  let I : ℕ → St → Prop := fun t τ =>
    (∀ k < t, (hk : k < L.length) → τ.arr aDst k = L[k]) ∧
    (∀ y, y ≠ l5I → τ.reg y = σ.reg y) ∧
    (∀ a, a ≠ aDst → τ.arr a = σ.arr a) ∧ τ.pos = σ.pos
  obtain ⟨τ, c', hrep, hc', hI⟩ := rep_inv (E := E) (s := .sto aDst (.r l5I) (.ld aSrc (.r l5I)))
    (c := l5I) (n := l5C) (σ := σ)
    (by rw [rC]; exact hLw) 12 I
    ⟨fun _ hk => absurd hk (Nat.not_lt_zero _), fun _ _ => rfl, fun _ _ => rfl, rfl⟩
    (by
      intro t ht τ ⟨hprev, hreg, hat, hpt⟩
      rw [rC] at ht
      set τ0 := τ.set l5I t
      have ht_lt : t < 2 ^ E.w := lt_trans ht hLw
      have hsf_t : E.A * (t + 1) ≤ 2 ^ (E.w - 1) := le_trans (Nat.mul_le_mul_left _ (by omega)) hAL
      have hval : τ0.arr aSrc t = L[t] := by
        rw [show τ0.arr aSrc = σ.arr aSrc from hat aSrc hne]; exact hArr t ht
      have hval_lt : L[t] < 2 ^ E.w := hLt L[t] (List.getElem_mem ht)
      have hs : den E (.sto aDst (.r l5I) (.ld aSrc (.r l5I))) τ0 = (.ok (τ0.setA aDst t L[t]), 8) := by
        simp only [den, sf, ev, τ0, St.set_reg, ↓reduceIte, Nat.mod_eq_of_lt ht_lt,
          hsf_t, decide_true, Bool.and_self, hval, Nat.mod_eq_of_lt hval_lt, ecost]
      refine ⟨τ0.setA aDst t L[t], 8, hs, by omega, ?_,
        fun y hy => by simp [τ0, hy, hreg y hy],
        fun a ha => by rw [l5_setA_arr_ne _ _ _ ha]; exact hat a ha, by simp [τ0, hpt]⟩
      intro k hk hkl
      rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | rfl
      · simp [hlt.ne, τ0, hprev k hlt hkl]
      · simp)
  rw [rC] at hrep hc' hI
  refine ⟨τ.set l5I L.length, c', hrep, by omega,
    fun k hk => hI.1 k hk hk,
    fun y hy => by simp [hy, hI.2.1 y hy],
    fun a ha => hI.2.2.1 a ha, hI.2.2.2⟩

/-- `l5InitSumsC` sets `l5Wtot = ∑_{j<n} c j`, `l5PowM = 2^m`, `l5PowF = 2^f`. -/
theorem l5InitSumsC_den (n m f : ℕ) (c : ℕ → ℕ) (σ : St)
    (hw : 1 ≤ E.w) (hA : 1 ≤ E.A) (hmw : m < E.w) (hfw : f < E.w)
    (hSumW : (∑ j ∈ range n, c j) < 2 ^ E.w)
    (hAn : E.A * (n + 1) ≤ 2 ^ (E.w - 1))
    (rN : σ.reg l5N = n) (rm : σ.reg l5m = m) (rf : σ.reg l5f = f)
    (hc : ∀ j < n, σ.arr aL5W j = c j) :
    ∃ τ c_st, den E l5InitSumsC σ = (.ok τ, c_st) ∧
      c_st ≤ 20 * n + 30 ∧
      τ.reg l5Wtot = ∑ j ∈ range n, c j ∧
      τ.reg l5PowM = 2 ^ m ∧ τ.reg l5PowF = 2 ^ f ∧
      (∀ y, y ∉ wr l5InitSumsC → τ.reg y = σ.reg y) ∧ τ.arr = σ.arr ∧ τ.pos = σ.pos := by
  have h1w : 1 < 2 ^ E.w := lt_of_lt_of_le (by norm_num) (Nat.pow_le_pow_right (by norm_num) hw)
  have hnw : n < 2 ^ E.w := by
    have h1 : n + 1 ≤ 2 ^ (E.w - 1) := le_trans (Nat.le_mul_of_pos_left _ hA) hAn
    have h2 : 2 ^ (E.w - 1) < 2 ^ E.w := Nat.pow_lt_pow_right (by norm_num) (by omega)
    omega
  set σ1 := σ.set l5Wtot 0
  have e1 : den E (.asg l5Wtot (.k 0)) σ = (.ok σ1, 2) := by simp [den, ev, sf, ecost, cc, σ1]
  let I : ℕ → St → Prop := fun t τ =>
    τ.reg l5Wtot = ∑ j ∈ range t, c j ∧
    (∀ y, y ≠ l5Wtot → y ≠ l5I → τ.reg y = σ.reg y) ∧ τ.arr = σ.arr ∧ τ.pos = σ.pos
  obtain ⟨τ1, c1, hrep, hc1, hI⟩ := rep_inv (E := E)
    (s := .asg l5Wtot (.bin .add (.r l5Wtot) (.ld aL5W (.r l5I))))
    (c := l5I) (n := l5N) (σ := σ1)
    (by simp [σ1, rN, hnw]) 15 I
    ⟨by simp [σ1], fun y hy _ => by simp [σ1, hy], rfl, rfl⟩
    (by
      intro t ht τ ⟨rWt, hreg, ha, hp⟩
      have htn : t < n := by simp [σ1, rN] at ht; exact ht
      set τ0 := τ.set l5I t
      have ht_lt : t < 2 ^ E.w := lt_trans htn hnw
      have hsf_t : E.A * (t + 1) ≤ 2 ^ (E.w - 1) := le_trans (Nat.mul_le_mul_left _ (by omega)) hAn
      have hsum_le : (∑ j ∈ range t, c j) + c t ≤ ∑ j ∈ range n, c j := by
        rw [← sum_range_succ]; exact sum_le_sum_of_subset (range_mono (by omega))
      have hsum_lt : (∑ j ∈ range t, c j) + c t < 2 ^ E.w := lt_of_le_of_lt hsum_le hSumW
      have hprev_lt : ∑ j ∈ range t, c j < 2 ^ E.w := by omega
      have hWt0 : τ0.reg l5Wtot = ∑ j ∈ range t, c j := by simp [τ0, rWt]
      have hct : τ0.arr aL5W t = c t := by rw [show τ0.arr = σ.arr from ha]; exact hc t htn
      have hs : den E (.asg l5Wtot (.bin .add (.r l5Wtot) (.ld aL5W (.r l5I)))) τ0 =
          (.ok (τ0.set l5Wtot ((∑ j ∈ range t, c j) + c t)), 7) := by
        have eAdd : ev E τ0 (.bin .add (.r l5Wtot) (.ld aL5W (.r l5I))) = (∑ j ∈ range t, c j) + c t := by
          simp only [ev, τ0, St.set_reg, show l5Wtot ≠ l5I by decide, ↓reduceIte, rWt,
            Nat.mod_eq_of_lt hprev_lt, Nat.mod_eq_of_lt ht_lt, hct]
          exact opv_add hsum_lt
        simp only [den, sf, ev, τ0, St.set_reg, ↓reduceIte, Nat.mod_eq_of_lt ht_lt,
          hsf_t, decide_true, Bool.and_self, show l5Wtot ≠ l5I by decide, rWt,
          Nat.mod_eq_of_lt hprev_lt, hct, opv_add hsum_lt, Nat.mod_eq_of_lt hsum_lt, ecost]
      refine ⟨τ0.set l5Wtot ((∑ j ∈ range t, c j) + c t), 7, hs, by omega,
        by rw [sum_range_succ]; simp, fun y hy1 hy2 => by simp [hy1, τ0, hy2, hreg y hy1 hy2], ha, hp⟩)
  have hN1 : σ1.reg l5N = n := by simp [σ1, rN]
  rw [hN1] at hrep hc1 hI
  set τ2 := τ1.set l5I n
  have hmlt : m < 2 ^ E.w := lt_trans hmw Nat.lt_two_pow_self
  have hflt : f < 2 ^ E.w := lt_trans hfw Nat.lt_two_pow_self
  have h2m_lt : 2 ^ m < 2 ^ E.w := Nat.pow_lt_pow_right (by norm_num) hmw
  have h2f_lt : 2 ^ f < 2 ^ E.w := Nat.pow_lt_pow_right (by norm_num) hfw
  set τ3 := τ2.set l5PowM (2 ^ m)
  have e3 : den E (.asg l5PowM (.bin .shl (.k 1) (.r l5m))) τ2 = (.ok τ3, 6) := by
    simpa [ecost, cc] using al_asg (E := E) (σ := τ2) (x := l5PowM)
      (e := .bin .shl (.k 1) (.r l5m)) (v := 2 ^ m) rfl (by
        have hm2 : τ2.reg l5m = m := by simp [τ2, hI.2.1 l5m (by decide) (by decide), rm]
        simp only [ev, hm2, Nat.mod_eq_of_lt h1w, Nat.mod_eq_of_lt hmlt, opv, Nat.shiftLeft_eq, one_mul,
          Nat.mod_eq_of_lt h2m_lt])
  set τ4 := τ3.set l5PowF (2 ^ f)
  have e4 : den E (.asg l5PowF (.bin .shl (.k 1) (.r l5f))) τ3 = (.ok τ4, 6) := by
    simpa [ecost, cc] using al_asg (E := E) (σ := τ3) (x := l5PowF)
      (e := .bin .shl (.k 1) (.r l5f)) (v := 2 ^ f) rfl (by
        have hf3 : τ3.reg l5f = f := by simp [τ3, τ2, hI.2.1 l5f (by decide) (by decide), rf]
        simp only [ev, hf3, Nat.mod_eq_of_lt h1w, Nat.mod_eq_of_lt hflt, opv, Nat.shiftLeft_eq, one_mul,
          Nat.mod_eq_of_lt h2f_lt])
  have hall : den E l5InitSumsC σ = (.ok τ4, 2 + (c1 + (6 + 6))) := by
    unfold l5InitSumsC; rw [den_seq_ok e1, den_seq_ok hrep, den_seq_ok e3, e4]
  refine ⟨τ4, _, hall, by omega, by simp [τ4, τ3, τ2, hI.1], by simp [τ4, τ3], by simp [τ4],
    fun y hy => den_frame (E := E) l5InitSumsC σ τ4 (by rw [hall]) y hy,
    by exact hI.2.2.1, by exact hI.2.2.2⟩

/-- Full dictionary setup theorem for `l5SetupDictC`: builds `aL5Bin`, `aL5B0..2`, selects `bpOf n m c`,
copies sorted deduplicated `aL5SumA` and `aL5SumB`, and sets all persistent block registers. -/
theorem l5SetupDictC_den (n m : ℕ) (c : ℕ → ℕ) (σ : St)
    (hA : 1 ≤ E.A) (hw : 1 ≤ E.w) (hm3 : 3 * m ≤ n) (hnw : n < E.w)
    (hm1w : (m + 1) * (m + 1) < 2 ^ E.w)
    (hSumW : (∑ j ∈ range n, c j) < 2 ^ E.w)
    (hAn : E.A * (n + 1) ≤ 2 ^ (E.w - 1))
    (hAb : E.A * ((m + 1) * (m + 1) + 1) ≤ 2 ^ (E.w - 1))
    (hA2m : E.A * (4 * 2 ^ m + 4) ≤ 2 ^ (E.w - 1))
    (rN : σ.reg l5N = n) (rm : σ.reg l5m = m) (rf : σ.reg l5f = n - 3 * m)
    (hc : ∀ j < n, σ.arr aL5W j = c j) :
    let w : Fin n → ℤ := fun i => (c i.val : ℤ)
    let bp := bpOf n m w
    ∃ τ c_st, den E l5SetupDictC σ = (.ok τ, c_st) ∧
      c_st ≤ 20 * n + 60 * (m + 1) * (m + 1) + 3 * (2 ^ m * (26 * m + 25) + 350 * (2 ^ m * (m + 1) + 1)) +
        30 * 2 ^ m + 500 ∧
      τ.reg l5Wtot = ∑ j ∈ range n, c j ∧
      τ.reg l5PowM = 2 ^ m ∧ τ.reg l5PowF = 2 ^ (n - 3 * m) ∧
      τ.reg l5RM = bpMIdx n m w ∧
      τ.reg l5NM = (sumSet w bp.M).card ∧
      τ.reg l5NA = (sumSet w bp.A).card ∧
      τ.reg l5NB = (sumSet w bp.B).card ∧
      (∀ i ≤ m, ∀ j ≤ m, τ.arr aL5Bin (i * (m + 1) + j) = i.choose j) ∧
      (∃ LA LB : List ℕ,
        ArrL aL5SumA LA τ ∧ LA.length = (sumSet w bp.A).card ∧ LA.Pairwise (· < ·) ∧
        (∀ x : ℕ, x ∈ LA ↔ (x : ℤ) ∈ sumSet w bp.A) ∧
        ArrL aL5SumB LB τ ∧ LB.length = (sumSet w bp.B).card ∧ LB.Pairwise (· < ·) ∧
        (∀ x : ℕ, x ∈ LB ↔ (x : ℤ) ∈ sumSet w bp.B)) ∧
      (∀ y, y ∉ wr l5SetupDictC → τ.reg y = σ.reg y) ∧
      (∀ a, a ≠ aL5Bin → a ≠ aL5Tmp → a ≠ aL5B0 → a ≠ aL5B1 → a ≠ aL5B2 →
        a ≠ aL5SumA → a ≠ aL5SumB → τ.arr a = σ.arr a) ∧ τ.pos = σ.pos := by
  intro w bp
  have hmw : m < E.w := by omega
  have hfw : n - 3 * m < E.w := by omega
  have h2m_lt : 2 ^ m < 2 ^ E.w := Nat.pow_lt_pow_right (by norm_num) hmw
  have h1w : 1 < 2 ^ E.w := lt_of_lt_of_le (by norm_num) (Nat.pow_le_pow_right (by norm_num) hw)
  have h2w : 2 < 2 ^ E.w := by
    have h1 : 4 * 2 ^ m + 4 ≤ 2 ^ (E.w - 1) := le_trans (Nat.le_mul_of_pos_left _ hA) hA2m
    have h2 : 2 ^ (E.w - 1) < 2 ^ E.w := Nat.pow_lt_pow_right (by norm_num) (by omega)
    omega
  have hmlt : m < 2 ^ E.w := lt_trans hmw Nat.lt_two_pow_self
  have h2mlt : 2 * m < 2 ^ E.w := by
    have : 2 * m ≤ n := by omega
    have : n < 2 ^ E.w := lt_trans hnw Nat.lt_two_pow_self
    omega
  -- 1. `l5InitSumsC`
  obtain ⟨σ1, c1, e1, hc1, rW1, rPM1, rPF1, hfr1, ha1, hp1⟩ :=
    l5InitSumsC_den (E := E) n m (n - 3 * m) c σ hw hA hmw hfw hSumW hAn rN rm rf hc
  have rm1 : σ1.reg l5m = m := by rw [hfr1 l5m (by decide +kernel), rm]
  -- 2. `l5BinC`
  obtain ⟨σ2, c2, e2, hc2, hBin2, hfr2, ha2, hp2⟩ :=
    l5BinC_den (E := E) m σ1 hw hmw hm1w hAb rm1
  have rm2 : σ2.reg l5m = m := by rw [hfr2 l5m (by decide +kernel), rm1]
  have rPM2 : σ2.reg l5PowM = 2 ^ m := by rw [hfr2 l5PowM (by decide +kernel), rPM1]
  have hc2_arr : ∀ j < n, σ2.arr aL5W j = c j := fun j hj => by
    rw [ha2 aL5W (by decide), ha1]; exact hc j hj
  have hcard_ss : ∀ S : Finset (Fin n), (sumSet w S).card ≤ 2 ^ S.card := fun S =>
    (card_image_le (s := S.powerset)).trans (by rw [card_powerset])
  -- 3. Block 0
  set σ3 := σ2.set l5Base 0
  have e3 : den E (.asg l5Base (.k 0)) σ2 = (.ok σ3, 2) := by simp [den, ev, sf, ecost, σ3]
  obtain ⟨σ4, c4, e4, hc4, ⟨L0, hArr0, hN0_eq, hPair0, hMem0⟩, hfr4, ha4, hp4⟩ :=
    l5BlkSumC_den (E := E) aL5B0 n m 0 c σ3 (by decide) (by decide) (by decide) hA hw hmw (by omega)
      hSumW hAn hA2m (by simp [σ3, rm2]) (by simp [σ3, rPM2]) (by simp [σ3]) hc2_arr
  have hLen0 : L0.length = (sumSet w (blockFin n m 0)).card := card_sumSet_eq_length c _ L0 hPair0 hMem0
  have hLen0_le : L0.length ≤ 2 ^ m := by
    rw [hLen0]; calc (sumSet w (blockFin n m 0)).card ≤ 2 ^ (blockFin n m 0).card := hcard_ss _
      _ = 2 ^ m := by rw [card_blockFin (by omega)]
  have hN0_lt : L0.length < 2 ^ E.w := by
    have : 2 ^ m + 1 ≤ 2 ^ E.w := by
      have h1 : 4 * 2 ^ m + 4 ≤ 2 ^ (E.w - 1) := le_trans (Nat.le_mul_of_pos_left _ hA) hA2m
      have h2 : 2 ^ (E.w - 1) < 2 ^ E.w := Nat.pow_lt_pow_right (by norm_num) (by omega)
      omega
    omega
  set σ5 := σ4.set l5N0 L0.length
  have e5 : den E (.asg l5N0 (.r oL)) σ4 = (.ok σ5, 2) :=
    al_asg rfl (by simp [ev, hN0_eq, Nat.mod_eq_of_lt hN0_lt])
  have hnot_blk : ∀ aOut, (aOut = aL5B0 ∨ aOut = aL5B1 ∨ aOut = aL5B2) →
      ∀ r, (r = l5m ∨ r = l5PowM ∨ r = l5N0 ∨ r = l5N1 ∨ r = l5Wtot ∨ r = l5PowF) →
      r ∉ wr (l5BlkSumC aOut) := by
    intro aOut haOut r hr
    have hall : (wr (l5BlkSumC aOut)).all (fun y =>
        decide (y ≠ l5m ∧ y ≠ l5PowM ∧ y ≠ l5N0 ∧ y ≠ l5N1 ∧ y ≠ l5Wtot ∧ y ≠ l5PowF)) = true := by
      rcases haOut with rfl | rfl | rfl <;> decide +kernel
    intro hm'; have := List.all_eq_true.mp hall r hm'
    simp only [decide_eq_true_eq] at this; rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> tauto
  have rm5 : σ5.reg l5m = m := by simp [σ5, hfr4 l5m (hnot_blk _ (Or.inl rfl) _ (Or.inl rfl)), σ3, rm2]
  have rPM5 : σ5.reg l5PowM = 2 ^ m := by simp [σ5, hfr4 l5PowM (hnot_blk _ (Or.inl rfl) _ (Or.inr (Or.inl rfl))), σ3, rPM2]
  -- 4. Block 1
  set σ6 := σ5.set l5Base m
  have e6 : den E (.asg l5Base (.r l5m)) σ5 = (.ok σ6, 2) :=
    al_asg rfl (by simp [ev, rm5, Nat.mod_eq_of_lt hmlt])
  obtain ⟨σ7, c7, e7, hc7, ⟨L1, hArr1, hN1_eq, hPair1, hMem1⟩, hfr7, ha7, hp7⟩ :=
    l5BlkSumC_den (E := E) aL5B1 n m 1 c σ6 (by decide) (by decide) (by decide) hA hw hmw (by omega)
      hSumW hAn hA2m (by simp [σ6, rm5]) (by simp [σ6, rPM5]) (by simp [σ6])
      (fun j hj => by rw [show σ6.arr aL5W = σ4.arr aL5W from rfl, ha4 aL5W (by decide) (by decide)]; exact hc2_arr j hj)
  have hLen1 : L1.length = (sumSet w (blockFin n m 1)).card := card_sumSet_eq_length c _ L1 hPair1 hMem1
  have hLen1_le : L1.length ≤ 2 ^ m := by
    rw [hLen1]; calc (sumSet w (blockFin n m 1)).card ≤ 2 ^ (blockFin n m 1).card := hcard_ss _
      _ = 2 ^ m := by rw [card_blockFin (by omega)]
  have hN1_lt : L1.length < 2 ^ E.w := by omega
  set σ8 := σ7.set l5N1 L1.length
  have e8 : den E (.asg l5N1 (.r oL)) σ7 = (.ok σ8, 2) :=
    al_asg rfl (by simp [ev, hN1_eq, Nat.mod_eq_of_lt hN1_lt])
  have rm8 : σ8.reg l5m = m := by simp [σ8, hfr7 l5m (hnot_blk _ (Or.inr (Or.inl rfl)) _ (Or.inl rfl)), σ6, rm5]
  have rPM8 : σ8.reg l5PowM = 2 ^ m := by simp [σ8, hfr7 l5PowM (hnot_blk _ (Or.inr (Or.inl rfl)) _ (Or.inr (Or.inl rfl))), σ6, rPM5]
  -- 5. Block 2
  set σ9 := σ8.set l5Base (2 * m)
  have e9 : den E (.asg l5Base (.bin .mul (.k 2) (.r l5m))) σ8 = (.ok σ9, 7) := by
    simpa [ecost, cc] using al_asg (E := E) (σ := σ8) (x := l5Base)
      (e := .bin .mul (.k 2) (.r l5m)) (v := 2 * m) rfl (by
        simp only [ev, rm8, Nat.mod_eq_of_lt h2w, Nat.mod_eq_of_lt hmlt]
        rw [opv_mul h2mlt, Nat.mod_eq_of_lt h2mlt])
  obtain ⟨σ10, c10, e10, hc10, ⟨L2, hArr2, hN2_eq, hPair2, hMem2⟩, hfr10, ha10, hp10⟩ :=
    l5BlkSumC_den (E := E) aL5B2 n m 2 c σ9 (by decide) (by decide) (by decide) hA hw hmw (by omega)
      hSumW hAn hA2m (by simp [σ9, rm8]) (by simp [σ9, rPM8]) (by simp [σ9])
      (fun j hj => by
        rw [show σ9.arr aL5W = σ7.arr aL5W from rfl, ha7 aL5W (by decide) (by decide),
            show σ6.arr aL5W = σ4.arr aL5W from rfl, ha4 aL5W (by decide) (by decide)]
        exact hc2_arr j hj)
  have hLen2 : L2.length = (sumSet w (blockFin n m 2)).card := card_sumSet_eq_length c _ L2 hPair2 hMem2
  have hLen2_le : L2.length ≤ 2 ^ m := by
    rw [hLen2]; calc (sumSet w (blockFin n m 2)).card ≤ 2 ^ (blockFin n m 2).card := hcard_ss _
      _ = 2 ^ m := by rw [card_blockFin (by omega)]
  have hN2_lt : L2.length < 2 ^ E.w := by omega
  set σ11 := σ10.set l5N2 L2.length
  have e11 : den E (.asg l5N2 (.r oL)) σ10 = (.ok σ11, 2) :=
    al_asg rfl (by simp [ev, hN2_eq, Nat.mod_eq_of_lt hN2_lt])
  -- Establish all invariants on `σ11`
  have hN0_11 : σ11.reg l5N0 = L0.length := by
    simp [σ11, hfr10 l5N0 (hnot_blk _ (Or.inr (Or.inr rfl)) _ (Or.inr (Or.inr (Or.inl rfl)))), σ9, σ8,
      hfr7 l5N0 (hnot_blk _ (Or.inr (Or.inl rfl)) _ (Or.inr (Or.inr (Or.inl rfl)))), σ6, σ5]
  have hN1_11 : σ11.reg l5N1 = L1.length := by
    simp [σ11, hfr10 l5N1 (hnot_blk _ (Or.inr (Or.inr rfl)) _ (Or.inr (Or.inr (Or.inr (Or.inl rfl))))), σ9, σ8]
  have hN2_11 : σ11.reg l5N2 = L2.length := by simp [σ11]
  have hWtot_11 : σ11.reg l5Wtot = ∑ j ∈ range n, c j := by
    simp [σ11, hfr10 l5Wtot (hnot_blk _ (Or.inr (Or.inr rfl)) _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))),
      σ9, σ8, hfr7 l5Wtot (hnot_blk _ (Or.inr (Or.inl rfl)) _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))),
      σ6, σ5, hfr4 l5Wtot (hnot_blk _ (Or.inl rfl) _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))),
      σ3, hfr2 l5Wtot (by decide +kernel), rW1]
  have hPowM_11 : σ11.reg l5PowM = 2 ^ m := by
    simp [σ11, hfr10 l5PowM (hnot_blk _ (Or.inr (Or.inr rfl)) _ (Or.inr (Or.inl rfl))), σ9, rPM8]
  have hPowF_11 : σ11.reg l5PowF = 2 ^ (n - 3 * m) := by
    simp [σ11, hfr10 l5PowF (hnot_blk _ (Or.inr (Or.inr rfl)) _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))),
      σ9, σ8, hfr7 l5PowF (hnot_blk _ (Or.inr (Or.inl rfl)) _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))),
      σ6, σ5, hfr4 l5PowF (hnot_blk _ (Or.inl rfl) _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))),
      σ3, hfr2 l5PowF (by decide +kernel), rPF1]
  have hBin_11 : ∀ i ≤ m, ∀ j ≤ m, σ11.arr aL5Bin (i * (m + 1) + j) = i.choose j := fun i hi j hj => by
    rw [show σ11.arr aL5Bin = σ10.arr aL5Bin from rfl, ha10 aL5Bin (by decide) (by decide),
        show σ9.arr aL5Bin = σ7.arr aL5Bin from rfl, ha7 aL5Bin (by decide) (by decide),
        show σ6.arr aL5Bin = σ4.arr aL5Bin from rfl, ha4 aL5Bin (by decide) (by decide)]
    exact hBin2 i hi j hj
  have hArr0_11 : ArrL aL5B0 L0 σ11 := fun k hk => by
    rw [show σ11.arr aL5B0 = σ10.arr aL5B0 from rfl, ha10 aL5B0 (by decide) (by decide),
        show σ9.arr aL5B0 = σ7.arr aL5B0 from rfl, ha7 aL5B0 (by decide) (by decide)]
    exact hArr0 k hk
  have hArr1_11 : ArrL aL5B1 L1 σ11 := fun k hk => by
    rw [show σ11.arr aL5B1 = σ10.arr aL5B1 from rfl, ha10 aL5B1 (by decide) (by decide)]
    exact hArr1 k hk
  have hArr2_11 : ArrL aL5B2 L2 σ11 := hArr2
  have hLt_sum : ∀ r, (r + 1) * m ≤ n → ∀ L' : List ℕ,
      (∀ x : ℕ, x ∈ L' ↔ (x : ℤ) ∈ sumSet w (blockFin n m r)) → ∀ x ∈ L', x < 2 ^ E.w := by
    intro r _ L' hM x hx
    obtain ⟨S, _, hsum⟩ := mem_sumSet.mp ((hM x).mp hx)
    have hx_eq : x = ∑ i ∈ S, c i.val := by
      have : (x : ℤ) = ((∑ i ∈ S, c i.val : ℕ) : ℤ) := by rw [← hsum, Nat.cast_sum]
      exact_mod_cast this
    rw [hx_eq]
    have hle : ∑ i ∈ S, c i.val ≤ ∑ j ∈ range n, c j := by
      calc ∑ i ∈ S, c i.val = ∑ j ∈ S.image Fin.val, c j := by
            rw [sum_image]; intro a _ b _ h; exact Fin.ext h
        _ ≤ ∑ j ∈ range n, c j := sum_le_sum_of_subset fun j hj => by
            obtain ⟨i, _, rfl⟩ := mem_image.mp hj; exact mem_range.mpr i.isLt
    exact lt_of_le_of_lt hle hSumW
  have hLt0 := hLt_sum 0 (by omega) L0 hMem0
  have hLt1 := hLt_sum 1 (by omega) L1 hMem1
  have hLt2 := hLt_sum 2 (by omega) L2 hMem2
  have ha11_other : ∀ a, a ≠ aL5Bin → a ≠ aL5Tmp → a ≠ aL5B0 → a ≠ aL5B1 → a ≠ aL5B2 →
      σ11.arr a = σ.arr a := fun a hB hT h0 h1 h2 => by
    rw [show σ11.arr a = σ10.arr a from rfl, ha10 a hT h2,
        show σ9.arr a = σ7.arr a from rfl, ha7 a hT h1,
        show σ6.arr a = σ4.arr a from rfl, ha4 a hT h0,
        show σ3.arr a = σ2.arr a from rfl, ha2 a hB, ha1]
  have hp11 : σ11.pos = σ.pos := by rw [show σ11.pos = σ10.pos from rfl, hp10, show σ9.pos = σ7.pos from rfl,
    hp7, show σ6.pos = σ4.pos from rfl, hp4, show σ3.pos = σ2.pos from rfl, hp2, hp1]
  -- Helper for executing any of the 3 selection branches
  have hBranch : ∀ (blkM rA rB rNM rNA rNB aA aB : ℕ) (LA LB : List ℕ),
      blkM < 3 → rA < 3 → rB < 3 →
      aA ≠ aL5SumA → aA ≠ aL5SumB → aB ≠ aL5SumA → aB ≠ aL5SumB →
      σ11.reg rNM < 2 ^ E.w → σ11.reg rNA = LA.length → σ11.reg rNB = LB.length →
      LA.length ≤ 2 ^ m → LB.length ≤ 2 ^ m →
      ArrL aA LA σ11 → ArrL aB LB σ11 →
      (∀ x ∈ LA, x < 2 ^ E.w) → (∀ x ∈ LB, x < 2 ^ E.w) →
      rNM ∈ ({l5N0, l5N1, l5N2} : Finset ℕ) → rNA ∈ ({l5N0, l5N1, l5N2} : Finset ℕ) → rNB ∈ ({l5N0, l5N1, l5N2} : Finset ℕ) →
      ∃ τ cb, den E
        (.seq (.asg l5RM (.k blkM)) (.seq (.asg l5RA (.k rA)) (.seq (.asg l5RB (.k rB))
         (.seq (.asg l5NM (.r rNM)) (.seq (.asg l5NA (.r rNA)) (.seq (.asg l5NB (.r rNB))
         (.seq (.asg l5C (.r rNA)) (.seq (l5CopyC aA aL5SumA)
         (.seq (.asg l5C (.r rNB)) (l5CopyC aB aL5SumB)))))))))) σ11 = (.ok τ, cb) ∧
        cb ≤ 30 * 2 ^ m + 70 ∧
        τ.reg l5Wtot = ∑ j ∈ range n, c j ∧ τ.reg l5PowM = 2 ^ m ∧ τ.reg l5PowF = 2 ^ (n - 3 * m) ∧
        τ.reg l5RM = blkM ∧ τ.reg l5NM = σ11.reg rNM ∧ τ.reg l5NA = LA.length ∧ τ.reg l5NB = LB.length ∧
        (∀ i ≤ m, ∀ j ≤ m, τ.arr aL5Bin (i * (m + 1) + j) = i.choose j) ∧
        ArrL aL5SumA LA τ ∧ ArrL aL5SumB LB τ ∧
        (∀ a, a ≠ aL5SumA → a ≠ aL5SumB → τ.arr a = σ11.arr a) ∧ τ.pos = σ.pos := by
    intro blkM rA rB rNM rNA rNB aA aB LA LB hrM hrA hrB haA1 haA2 haB1 haB2 hNMw hNAeq hNBeq hLAle hLBle
      hArrA hArrB hLtA hLtB hrNM hrNA hrNB
    have hrM_lt : blkM < 2 ^ E.w := by omega
    have hrA_lt : rA < 2 ^ E.w := by omega
    have hrB_lt : rB < 2 ^ E.w := by omega
    have hLAlt : LA.length < 2 ^ E.w := by omega
    have hLBlt : LB.length < 2 ^ E.w := by omega
    have hcc3 : ∀ x < 3, cc x ≤ 5 := fun x hx => by interval_cases x <;> simp [cc]
    have hne_set : ∀ r ∈ ({l5N0, l5N1, l5N2} : Finset ℕ),
        r ≠ l5RM ∧ r ≠ l5RA ∧ r ≠ l5RB ∧ r ≠ l5NM ∧ r ≠ l5NA ∧ r ≠ l5NB ∧ r ≠ l5C ∧ r ≠ l5I := by
      intro r hr; simp only [mem_insert, mem_singleton] at hr
      rcases hr with rfl | rfl | rfl <;> decide
    obtain ⟨hNM1, hNM2, hNM3, _, _, _, _, _⟩ := hne_set rNM hrNM
    obtain ⟨hNA1, hNA2, hNA3, hNA4, hNA5, hNA6, _, _⟩ := hne_set rNA hrNA
    obtain ⟨hNB1, hNB2, hNB3, hNB4, hNB5, hNB6, hNB7, hNB8⟩ := hne_set rNB hrNB
    set t1 := σ11.set l5RM blkM
    have d1 : den E (.asg l5RM (.k blkM)) σ11 = (.ok t1, _) := al_asg rfl (by simp [ev, Nat.mod_eq_of_lt hrM_lt])
    set t2 := t1.set l5RA rA
    have d2 : den E (.asg l5RA (.k rA)) t1 = (.ok t2, _) := al_asg rfl (by simp [ev, Nat.mod_eq_of_lt hrA_lt])
    set t3 := t2.set l5RB rB
    have d3 : den E (.asg l5RB (.k rB)) t2 = (.ok t3, _) := al_asg rfl (by simp [ev, Nat.mod_eq_of_lt hrB_lt])
    set t4 := t3.set l5NM (σ11.reg rNM)
    have d4 : den E (.asg l5NM (.r rNM)) t3 = (.ok t4, 2) :=
      al_asg rfl (by simp [ev, t3, t2, t1, hNM1, hNM2, hNM3, Nat.mod_eq_of_lt hNMw])
    set t5 := t4.set l5NA LA.length
    have d5 : den E (.asg l5NA (.r rNA)) t4 = (.ok t5, 2) :=
      al_asg rfl (by simp [ev, t4, t3, t2, t1, hNA1, hNA2, hNA3, hNA4, hNAeq, Nat.mod_eq_of_lt hLAlt])
    set t6 := t5.set l5NB LB.length
    have d6 : den E (.asg l5NB (.r rNB)) t5 = (.ok t6, 2) :=
      al_asg rfl (by simp [ev, t5, t4, t3, t2, t1, hNB1, hNB2, hNB3, hNB4, hNB5, hNBeq, Nat.mod_eq_of_lt hLBlt])
    set t7 := t6.set l5C LA.length
    have d7 : den E (.asg l5C (.r rNA)) t6 = (.ok t7, 2) :=
      al_asg rfl (by simp [ev, t6, t5, t4, t3, t2, t1, hNA1, hNA2, hNA3, hNA4, hNA5, hNA6, hNAeq, Nat.mod_eq_of_lt hLAlt])
    obtain ⟨t8, cA, d8, hcA, hSumA8, hfr8, ha8, hp8⟩ := l5CopyC_den (E := E) aA aL5SumA LA t7 haA1 hw
      (le_trans (Nat.mul_le_mul_left _ (by omega)) hA2m) hA hArrA hLtA (by simp [t7])
    set t9 := t8.set l5C LB.length
    have d9 : den E (.asg l5C (.r rNB)) t8 = (.ok t9, 2) :=
      al_asg rfl (by
        have : t8.reg rNB = LB.length := by
          rw [hfr8 rNB hNB8]; simp [t7, t6, t5, t4, t3, t2, t1, hNB1, hNB2, hNB3, hNB4, hNB5, hNB6, hNB7, hNBeq]
        simp [ev, this, Nat.mod_eq_of_lt hLBlt])
    obtain ⟨t10, cB, d10, hcB, hSumB10, hfr10b, ha10b, hp10b⟩ := l5CopyC_den (E := E) aB aL5SumB LB t9 haB2 hw
      (le_trans (Nat.mul_le_mul_left _ (by omega)) hA2m) hA
      (fun k hk => by rw [show t9.arr aB = t8.arr aB from rfl, ha8 aB haB1]; exact hArrB k hk)
      hLtB (by simp [t9])
    refine ⟨t10, _, by rw [den_seq_ok d1, den_seq_ok d2, den_seq_ok d3, den_seq_ok d4, den_seq_ok d5,
      den_seq_ok d6, den_seq_ok d7, den_seq_ok d8, den_seq_ok d9, d10],
      by have := hcc3 blkM hrM; have := hcc3 rA hrA; have := hcc3 rB hrB; simp only [ecost]; omega,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hSumB10, ?_, ?_⟩
    · rw [hfr10b l5Wtot (by decide)]; simp [t9, hfr8 l5Wtot (by decide), t7, t6, t5, t4, t3, t2, t1, hWtot_11]
    · rw [hfr10b l5PowM (by decide)]; simp [t9, hfr8 l5PowM (by decide), t7, t6, t5, t4, t3, t2, t1, hPowM_11]
    · rw [hfr10b l5PowF (by decide)]; simp [t9, hfr8 l5PowF (by decide), t7, t6, t5, t4, t3, t2, t1, hPowF_11]
    · rw [hfr10b l5RM (by decide)]; simp [t9, hfr8 l5RM (by decide), t7, t6, t5, t4, t3, t2, t1]
    · rw [hfr10b l5NM (by decide)]; simp [t9, hfr8 l5NM (by decide), t7, t6, t5, t4]
    · rw [hfr10b l5NA (by decide)]; simp [t9, hfr8 l5NA (by decide), t7, t6, t5]
    · rw [hfr10b l5NB (by decide)]; simp [t9, hfr8 l5NB (by decide), t7, t6]
    · intro i hi j hj
      rw [ha10b aL5Bin (by decide), show t9.arr aL5Bin = t8.arr aL5Bin from rfl, ha8 aL5Bin (by decide)]
      exact hBin_11 i hi j hj
    · intro k hk; rw [ha10b aL5SumA (by decide)]; exact hSumA8 k hk
    · intro a h1 h2; rw [ha10b a h2, show t9.arr a = t8.arr a from rfl, ha8 a h1]; rfl
    · rw [hp10b, show t9.pos = t8.pos from rfl, hp8]; exact hp11
  -- Evaluate the 2-level nested `ite` matching `bpOf n m w` / `bpMIdx n m w`
  have eN0 : ev E σ11 (.r l5N0) = L0.length := by simp [ev, hN0_11, Nat.mod_eq_of_lt hN0_lt]
  have eN1 : ev E σ11 (.r l5N1) = L1.length := by simp [ev, hN1_11, Nat.mod_eq_of_lt hN1_lt]
  have eN2 : ev E σ11 (.r l5N2) = L2.length := by simp [ev, hN2_11, Nat.mod_eq_of_lt hN2_lt]
  have hsf_r11 : ∀ r : ℕ, sf E σ11 (.r r) = true := fun _ => rfl
  let tailC : Cm :=
    .ite (.r l5N0) (.r l5N1)
      (.ite (.r l5N1) (.r l5N2)
        (.seq (.asg l5RM (.k 2)) (.seq (.asg l5RA (.k 0)) (.seq (.asg l5RB (.k 1))
         (.seq (.asg l5NM (.r l5N2)) (.seq (.asg l5NA (.r l5N0)) (.seq (.asg l5NB (.r l5N1))
         (.seq (.asg l5C (.r l5N0)) (.seq (l5CopyC aL5B0 aL5SumA)
         (.seq (.asg l5C (.r l5N1)) (l5CopyC aL5B1 aL5SumB))))))))))
        (.seq (.asg l5RM (.k 1)) (.seq (.asg l5RA (.k 0)) (.seq (.asg l5RB (.k 2))
         (.seq (.asg l5NM (.r l5N1)) (.seq (.asg l5NA (.r l5N0)) (.seq (.asg l5NB (.r l5N2))
         (.seq (.asg l5C (.r l5N0)) (.seq (l5CopyC aL5B0 aL5SumA)
         (.seq (.asg l5C (.r l5N2)) (l5CopyC aL5B2 aL5SumB)))))))))))
      (.ite (.r l5N0) (.r l5N2)
        (.seq (.asg l5RM (.k 2)) (.seq (.asg l5RA (.k 0)) (.seq (.asg l5RB (.k 1))
         (.seq (.asg l5NM (.r l5N2)) (.seq (.asg l5NA (.r l5N0)) (.seq (.asg l5NB (.r l5N1))
         (.seq (.asg l5C (.r l5N0)) (.seq (l5CopyC aL5B0 aL5SumA)
         (.seq (.asg l5C (.r l5N1)) (l5CopyC aL5B1 aL5SumB))))))))))
        (.seq (.asg l5RM (.k 0)) (.seq (.asg l5RA (.k 1)) (.seq (.asg l5RB (.k 2))
         (.seq (.asg l5NM (.r l5N0)) (.seq (.asg l5NA (.r l5N1)) (.seq (.asg l5NB (.r l5N2))
         (.seq (.asg l5C (.r l5N1)) (.seq (l5CopyC aL5B1 aL5SumA)
         (.seq (.asg l5C (.r l5N2)) (l5CopyC aL5B2 aL5SumB)))))))))))
  have hpre : ∀ τ c_tail, den E tailC σ11 = (.ok τ, c_tail) →
      den E l5SetupDictC σ =
        (.ok τ, c1 + (c2 + (2 + (c4 + (2 + (2 + (c7 + (2 + (7 + (c10 + (2 + c_tail))))))))))) :=
    fun τ c_tail ht =>
      den_seq e1 (den_seq e2 (den_seq e3 (den_seq e4 (den_seq e5 (den_seq e6
        (den_seq e7 (den_seq e8 (den_seq e9 (den_seq e10 (den_seq e11 ht))))))))))
  have hcost_all : ∀ c_tail, c_tail ≤ 30 * 2 ^ m + 100 →
      c1 + (c2 + (2 + (c4 + (2 + (2 + (c7 + (2 + (7 + (c10 + (2 + c_tail)))))))))) ≤
        20 * n + 60 * (m + 1) * (m + 1) + 3 * (2 ^ m * (26 * m + 25) + 350 * (2 ^ m * (m + 1) + 1)) +
        30 * 2 ^ m + 500 := by
    intro c_tail hct; omega
  by_cases h01 : L0.length < L1.length
  · by_cases h12 : L1.length < L2.length
    · -- Case `N0 < N1 < N2`: `M = B2, A = B0, B = B1`
      obtain ⟨τ, cb, db, hcb, hW, hPM, hPF, hRM, hNM, hNA, hNB, hBin, hSA, hSB, haB, hpB⟩ :=
        hBranch 2 0 1 l5N2 l5N0 l5N1 aL5B0 aL5B1 L0 L1 (by omega) (by omega) (by omega)
          (by decide) (by decide) (by decide) (by decide) (by rw [hN2_11]; exact hN2_lt) hN0_11 hN1_11
          hLen0_le hLen1_le hArr0_11 hArr1_11 hLt0 hLt1 (by decide) (by decide) (by decide)
      have dite : den E tailC σ11 = (.ok τ, _) :=
        l5_den_ite_t (hsf_r11 l5N0) (hsf_r11 l5N1) (by rw [eN0, eN1]; exact h01)
          (l5_den_ite_t (hsf_r11 l5N1) (hsf_r11 l5N2) (by rw [eN1, eN2]; exact h12) db)
      have hall := hpre τ _ dite
      have hbp_eq : bpMIdx n m w = 2 ∧ bp.M = blockFin n m 2 ∧ bp.A = blockFin n m 0 ∧ bp.B = blockFin n m 1 := by
        simp only [bp, bpOf, bpMIdx, ← hLen0, ← hLen1, ← hLen2,
          show ¬ (L0.length ≥ L1.length ∧ L0.length ≥ L2.length) by omega,
          show ¬ (L1.length ≥ L2.length) by omega, ↓reduceIte, and_self]
      refine ⟨τ, _, hall, hcost_all _ (by simp only [ecost]; omega), hW, hPM, hPF, hbp_eq.1 ▸ hRM,
        by rw [hbp_eq.2.1, ← hLen2, ← hN2_11]; exact hNM,
        by rw [hbp_eq.2.2.1, ← hLen0]; exact hNA,
        by rw [hbp_eq.2.2.2, ← hLen1]; exact hNB, hBin,
        ⟨L0, L1, hSA, by rw [hbp_eq.2.2.1, hLen0], hPair0, by rw [hbp_eq.2.2.1]; exact hMem0,
         hSB, by rw [hbp_eq.2.2.2, hLen1], hPair1, by rw [hbp_eq.2.2.2]; exact hMem1⟩,
        fun y hy => den_frame (E := E) l5SetupDictC σ τ (by rw [hall]) y hy,
        fun a h1 h2 h3 h4 h5 h6 h7 => by rw [haB a h6 h7]; exact ha11_other a h1 h2 h3 h4 h5, hpB⟩
    · -- Case `N0 < N1` and `N2 ≤ N1`: `M = B1, A = B0, B = B2`
      obtain ⟨τ, cb, db, hcb, hW, hPM, hPF, hRM, hNM, hNA, hNB, hBin, hSA, hSB, haB, hpB⟩ :=
        hBranch 1 0 2 l5N1 l5N0 l5N2 aL5B0 aL5B2 L0 L2 (by omega) (by omega) (by omega)
          (by decide) (by decide) (by decide) (by decide) (by rw [hN1_11]; exact hN1_lt) hN0_11 hN2_11
          hLen0_le hLen2_le hArr0_11 hArr2_11 hLt0 hLt2 (by decide) (by decide) (by decide)
      have dite : den E tailC σ11 = (.ok τ, _) :=
        l5_den_ite_t (hsf_r11 l5N0) (hsf_r11 l5N1) (by rw [eN0, eN1]; exact h01)
          (l5_den_ite_f (hsf_r11 l5N1) (hsf_r11 l5N2) (by rw [eN1, eN2]; exact h12) db)
      have hall := hpre τ _ dite
      have hbp_eq : bpMIdx n m w = 1 ∧ bp.M = blockFin n m 1 ∧ bp.A = blockFin n m 0 ∧ bp.B = blockFin n m 2 := by
        simp only [bp, bpOf, bpMIdx, ← hLen0, ← hLen1, ← hLen2,
          show ¬ (L0.length ≥ L1.length ∧ L0.length ≥ L2.length) by omega,
          show L1.length ≥ L2.length by omega, ↓reduceIte, and_self]
      refine ⟨τ, _, hall, hcost_all _ (by simp only [ecost]; omega), hW, hPM, hPF, hbp_eq.1 ▸ hRM,
        by rw [hbp_eq.2.1, ← hLen1, ← hN1_11]; exact hNM,
        by rw [hbp_eq.2.2.1, ← hLen0]; exact hNA,
        by rw [hbp_eq.2.2.2, ← hLen2]; exact hNB, hBin,
        ⟨L0, L2, hSA, by rw [hbp_eq.2.2.1, hLen0], hPair0, by rw [hbp_eq.2.2.1]; exact hMem0,
         hSB, by rw [hbp_eq.2.2.2, hLen2], hPair2, by rw [hbp_eq.2.2.2]; exact hMem2⟩,
        fun y hy => den_frame (E := E) l5SetupDictC σ τ (by rw [hall]) y hy,
        fun a h1 h2 h3 h4 h5 h6 h7 => by rw [haB a h6 h7]; exact ha11_other a h1 h2 h3 h4 h5, hpB⟩
  · by_cases h02 : L0.length < L2.length
    · -- Case `N1 ≤ N0 < N2`: `M = B2, A = B0, B = B1`
      obtain ⟨τ, cb, db, hcb, hW, hPM, hPF, hRM, hNM, hNA, hNB, hBin, hSA, hSB, haB, hpB⟩ :=
        hBranch 2 0 1 l5N2 l5N0 l5N1 aL5B0 aL5B1 L0 L1 (by omega) (by omega) (by omega)
          (by decide) (by decide) (by decide) (by decide) (by rw [hN2_11]; exact hN2_lt) hN0_11 hN1_11
          hLen0_le hLen1_le hArr0_11 hArr1_11 hLt0 hLt1 (by decide) (by decide) (by decide)
      have dite : den E tailC σ11 = (.ok τ, _) :=
        l5_den_ite_f (hsf_r11 l5N0) (hsf_r11 l5N1) (by rw [eN0, eN1]; exact h01)
          (l5_den_ite_t (hsf_r11 l5N0) (hsf_r11 l5N2) (by rw [eN0, eN2]; exact h02) db)
      have hall := hpre τ _ dite
      have hbp_eq : bpMIdx n m w = 2 ∧ bp.M = blockFin n m 2 ∧ bp.A = blockFin n m 0 ∧ bp.B = blockFin n m 1 := by
        simp only [bp, bpOf, bpMIdx, ← hLen0, ← hLen1, ← hLen2,
          show ¬ (L0.length ≥ L1.length ∧ L0.length ≥ L2.length) by omega,
          show ¬ (L1.length ≥ L2.length) by omega, ↓reduceIte, and_self]
      refine ⟨τ, _, hall, hcost_all _ (by simp only [ecost]; omega), hW, hPM, hPF, hbp_eq.1 ▸ hRM,
        by rw [hbp_eq.2.1, ← hLen2, ← hN2_11]; exact hNM,
        by rw [hbp_eq.2.2.1, ← hLen0]; exact hNA,
        by rw [hbp_eq.2.2.2, ← hLen1]; exact hNB, hBin,
        ⟨L0, L1, hSA, by rw [hbp_eq.2.2.1, hLen0], hPair0, by rw [hbp_eq.2.2.1]; exact hMem0,
         hSB, by rw [hbp_eq.2.2.2, hLen1], hPair1, by rw [hbp_eq.2.2.2]; exact hMem1⟩,
        fun y hy => den_frame (E := E) l5SetupDictC σ τ (by rw [hall]) y hy,
        fun a h1 h2 h3 h4 h5 h6 h7 => by rw [haB a h6 h7]; exact ha11_other a h1 h2 h3 h4 h5, hpB⟩
    · -- Case `N1 ≤ N0` and `N2 ≤ N0`: `M = B0, A = B1, B = B2`
      obtain ⟨τ, cb, db, hcb, hW, hPM, hPF, hRM, hNM, hNA, hNB, hBin, hSA, hSB, haB, hpB⟩ :=
        hBranch 0 1 2 l5N0 l5N1 l5N2 aL5B1 aL5B2 L1 L2 (by omega) (by omega) (by omega)
          (by decide) (by decide) (by decide) (by decide) (by rw [hN0_11]; exact hN0_lt) hN1_11 hN2_11
          hLen1_le hLen2_le hArr1_11 hArr2_11 hLt1 hLt2 (by decide) (by decide) (by decide)
      have dite : den E tailC σ11 = (.ok τ, _) :=
        l5_den_ite_f (hsf_r11 l5N0) (hsf_r11 l5N1) (by rw [eN0, eN1]; exact h01)
          (l5_den_ite_f (hsf_r11 l5N0) (hsf_r11 l5N2) (by rw [eN0, eN2]; exact h02) db)
      have hall := hpre τ _ dite
      have hbp_eq : bpMIdx n m w = 0 ∧ bp.M = blockFin n m 0 ∧ bp.A = blockFin n m 1 ∧ bp.B = blockFin n m 2 := by
        simp only [bp, bpOf, bpMIdx, ← hLen0, ← hLen1, ← hLen2,
          show L0.length ≥ L1.length ∧ L0.length ≥ L2.length by omega, ↓reduceIte, and_self]
      refine ⟨τ, _, hall, hcost_all _ (by simp only [ecost]; omega), hW, hPM, hPF, hbp_eq.1 ▸ hRM,
        by rw [hbp_eq.2.1, ← hLen0, ← hN0_11]; exact hNM,
        by rw [hbp_eq.2.2.1, ← hLen1]; exact hNA,
        by rw [hbp_eq.2.2.2, ← hLen2]; exact hNB, hBin,
        ⟨L1, L2, hSA, by rw [hbp_eq.2.2.1, hLen1], hPair1, by rw [hbp_eq.2.2.1]; exact hMem1,
         hSB, by rw [hbp_eq.2.2.2, hLen2], hPair2, by rw [hbp_eq.2.2.2]; exact hMem2⟩,
        fun y hy => den_frame (E := E) l5SetupDictC σ τ (by rw [hall]) y hy,
        fun a h1 h2 h3 h4 h5 h6 h7 => by rw [haB a h6 h7]; exact ha11_other a h1 h2 h3 h4 h5, hpB⟩

end DictProofs

end SS.Fast.Impl.HL

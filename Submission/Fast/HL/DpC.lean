import Submission.Fast.HL.BfC
import Submission.Fast.HL.WfB
import Submission.Fast.HL.Sqrt

/-!
# The dispatcher: brute force for small `n` or huge inputs, the main command otherwise (`LM08-R3`)

From the state the input reader leaves (`n` in register 2000, `t` in 2005, `a` in array 2200), `dpPre`
computes `M = max(t, a₀, …, a_{n-1})` and sets the flag `dpF` (1952) to 1 exactly when `2^(100 j) ≤ n` and
`M < 2^(2^K)` with `K = n / 2^23` (matching `BmaxR3 n = 32 * n * 2^((1 / 2^23) * n)`).
`dpS s` then runs the main command `s` when the flag is 1 and otherwise copies the inputs into the
layout of `bfC` (registers 2100, 2101, array 2100) and runs the brute force. Registers 1950–1953 only.
-/

open Finset

namespace SS.Fast.Impl.HL

scoped notation "dpM" => (1950 : ℕ)
scoped notation "dpI" => (1951 : ℕ)
scoped notation "dpF" => (1952 : ℕ)
scoped notation "dpJ" => (1953 : ℕ)

/-- Loop body of the maximum: `if M < a[i] then M := a[i]`. -/
def dpMB : Cm := .ite (.r dpM) (.ld 2200 (.r dpI)) (.asg dpM (.ld 2200 (.r dpI))) .skip
/-- `M := t; for i < n: M := max M a[i]`. -/
def dpMx : Cm := .seq (.asg dpM (.r 2005)) (.rep dpI 2000 dpMB)
/-- `n >>> 100j`, as `j` shifts by 100 (each constant fits any word of 7 bits). -/
def shrE : ℕ → Ex
  | 0 => .r 2000
  | j + 1 => .bin .shr (shrE j) (.k 100)
/-- The inner test: flag 1 iff `M >>> 2^(n >>> 23) = 0`. -/
def dpIn : Cm := .ite (.k 0) (.bin .shr (.r dpM) (.bin .shl (.k 1) (.bin .shr (.r 2000) (.k 23)))) .skip (.asg dpF (.k 1))
/-- The flag: 1 iff `2^(100 j) ≤ n` and `M >>> 2^(n >>> 23) = 0`. -/
def dpTs (j : ℕ) : Cm := .seq (.asg dpF (.k 0)) (.ite (.k 0) (shrE j) dpIn .skip)
def dpPre (j : ℕ) : Cm := .seq dpMx (dpTs j)

/-- Copy `n`, `t`, `a` into the brute force's layout. -/
def dpCp : Cm :=
  .seq (.asg bfN (.r 2000)) (.seq (.asg bfT (.r 2005)) (.rep dpJ 2000 (.sto bfA (.r dpJ) (.ld 2200 (.r dpJ)))))
def dpFb : Cm := .seq dpCp bfC

/-- **The dispatcher** around a main command `s`. -/
def dpS (j : ℕ) (s : Stmt) : Stmt := .seq (comp (dpPre j)) (.ite 0 dpF s (comp dpFb))

/-- The running maximum `max(t, a₀, …, a_{k-1})`. -/
def mxL (a : ℕ → ℕ) (t : ℕ) : ℕ → ℕ
  | 0 => t
  | k + 1 => max (mxL a t k) (a k)

theorem mxL_lt {a : ℕ → ℕ} {t B n : ℕ} (ht : t < B) (ha : ∀ j < n, a j < B) : ∀ k ≤ n, mxL a t k < B
  | 0, _ => ht
  | k + 1, hk => by simp only [mxL]; exact max_lt (mxL_lt ht ha k (by omega)) (ha k (by omega))

theorem mxL_congr {a b : ℕ → ℕ} {t : ℕ} : ∀ k, (∀ j < k, a j = b j) → mxL a t k = mxL b t k
  | 0, _ => rfl
  | k + 1, h => by simp only [mxL]; rw [mxL_congr k (fun j hj => h j (by omega)), h k (by omega)]

theorem mxL_ofFn : ∀ (n : ℕ) (f : Fin n → ℕ) (t : ℕ),
    (List.ofFn f).foldl max t = mxL (fun j => if h : j < n then f ⟨j, h⟩ else 0) t n
  | 0, f, t => by simp [mxL]
  | n + 1, f, t => by
    rw [List.ofFn_succ', List.concat_eq_append, List.foldl_append, mxL_ofFn n (fun i => f i.castSucc) t]
    simp only [List.foldl_cons, List.foldl_nil, mxL]
    congr 1
    · apply mxL_congr; intro j hj; simp [hj, show j < n + 1 by omega]
    · simp [Fin.last]

theorem need_shrE : ∀ j, need (shrE j) ≤ 2
  | 0 => by simp [shrE, need]
  | j + 1 => by simp only [shrE, need]; have := need_shrE j; omega

theorem wfeB_shrE (A0 : ℕ) : ∀ j, wfeB A0 (shrE j) = true
  | 0 => by simp [shrE, wfeB, wfRd, isT, tB, nT, bB]
  | j + 1 => by simp only [shrE, wfeB, wfeB_shrE A0 j, Bool.true_and, Bool.and_true]

section
variable {E : Env}

theorem sf_shrE (σ : St) : ∀ j, sf E σ (shrE j) = true
  | 0 => rfl
  | j + 1 => by simp only [shrE, sf, sf_shrE σ j, Bool.and_true]

theorem ev_shrE (σ : St) (hw7 : 7 ≤ E.w) (h : σ.reg 2000 < 2 ^ E.w) :
    ∀ j, ev E σ (shrE j) = σ.reg 2000 / 2 ^ (100 * j)
  | 0 => by simp [shrE, ev, Nat.mod_eq_of_lt h]
  | j + 1 => by
    have h7 : 2 ^ 7 ≤ 2 ^ E.w := Nat.pow_le_pow_right (by norm_num) hw7
    simp only [shrE, ev, ev_shrE σ hw7 h j, Nat.mod_eq_of_lt (show (100 : ℕ) < 2 ^ E.w by omega), opv_shr,
      Nat.div_div_eq_div_mul, ← pow_add]
    ring_nf

theorem ecost_shrE : ∀ j, ecost (shrE j) = 1 + j * (cc 100 + 1)
  | 0 => by simp [shrE]
  | j + 1 => by simp only [shrE, ecost_bin, ecost_k, ecost_shrE j]; ring

/-- The maximum loop alone. -/
theorem dp_mx_den (σ : St) (n t : ℕ) (aN : ℕ → ℕ) (hn : σ.reg 2000 = n) (ht : σ.reg 2005 = t)
    (ha : ∀ j < n, σ.arr 2200 j = aN j) (hw7 : 7 ≤ E.w) (hnw : n < E.w)
    (hA : E.A * n ≤ 2 ^ (E.w - 1)) (htw : t < 2 ^ E.w) (haw : ∀ j < n, aN j < 2 ^ E.w) :
    ∃ τ c, den E dpMx σ = (.ok τ, c) ∧ c ≤ 14 * n + 5 ∧ τ.reg dpM = mxL aN t n ∧
      τ.arr = σ.arr ∧ τ.pos = σ.pos ∧ ∀ y, y ≠ dpM → y ≠ dpI → τ.reg y = σ.reg y := by
  have hnw' : n < 2 ^ E.w := lt_trans hnw Nat.lt_two_pow_self
  have h7 : 2 ^ 7 ≤ 2 ^ E.w := Nat.pow_le_pow_right (by norm_num) hw7
  -- the maximum
  set σ1 := σ.set dpM t with hσ1
  have d1 : den E (.asg dpM (.r 2005)) σ = (.ok σ1, 2) := by
    simp [den, sf, ev, ht, Nat.mod_eq_of_lt htw, hσ1]
  have hstep : ∀ k < σ1.reg 2000, ∀ τ : St,
      (τ.reg dpM = mxL aN t k ∧ τ.arr = σ.arr ∧ τ.pos = σ.pos ∧ ∀ y, y ≠ dpM → y ≠ dpI → τ.reg y = σ.reg y) →
      ∃ τ' c1, den E dpMB (τ.set dpI k) = (.ok τ', c1) ∧ c1 ≤ 11 ∧
        (τ'.reg dpM = mxL aN t (k + 1) ∧ τ'.arr = σ.arr ∧ τ'.pos = σ.pos ∧
          ∀ y, y ≠ dpM → y ≠ dpI → τ'.reg y = σ.reg y) := by
    intro k hk τ ⟨i1, i2, i3, i4⟩
    have hk' : k < n := by rw [hσ1] at hk; simpa [hn] using hk
    have hkw : k < 2 ^ E.w := by omega
    have hmw : mxL aN t k < 2 ^ E.w := mxL_lt htw haw k (by omega)
    have hAk : E.A * (k + 1) ≤ 2 ^ (E.w - 1) := le_trans (Nat.mul_le_mul_left _ (by omega)) hA
    have har : τ.arr 2200 k = aN k := by rw [i2]; exact ha k hk'
    have hakw := haw k hk'
    by_cases hlt : mxL aN t k < aN k
    · refine ⟨(τ.set dpI k).set dpM (aN k), 11, ?_, le_rfl, ?_⟩
      · simp [dpMB, den, sf, ev, Nat.mod_eq_of_lt hkw, i1, Nat.mod_eq_of_lt hmw, hAk, har, hlt,
          Nat.mod_eq_of_lt hakw]
      · refine ⟨by simp [mxL, max_eq_right hlt.le], by simp [i2], by simp [i3], fun y h1 h2 => ?_⟩
        simp [h1, h2, i4 y h1 h2]
    · refine ⟨τ.set dpI k, 7, ?_, by norm_num, ?_⟩
      · simp [dpMB, den, sf, ev, Nat.mod_eq_of_lt hkw, i1, Nat.mod_eq_of_lt hmw, hAk, har, hlt]
      · refine ⟨by simp [mxL, i1, max_eq_left (not_lt.mp hlt)], by simp [i2], by simp [i3], fun y h1 h2 => ?_⟩
        simp [h2, i4 y h1 h2]
  have hN1 : σ1.reg 2000 < 2 ^ E.w := by rw [hσ1]; simpa [hn] using hnw'
  obtain ⟨τ1, c2, d2, hc2, j1, j2, j3, j4⟩ := rep_inv (E := E) (s := dpMB) (c := dpI) (n := 2000) hN1 11 _
    ⟨by simp [hσ1, mxL], rfl, rfl, fun y h1 _ => by simp [hσ1, h1]⟩ hstep
  have hR : σ1.reg 2000 = n := by rw [hσ1]; simpa using hn
  rw [hR] at d2 hc2 j1
  set τ2 := τ1.set dpI n with hτ2
  have dMx : den E dpMx σ = (.ok τ2, 2 + c2) := by
    rw [dpMx, den_seq_ok d1, d2]
  refine ⟨τ2, 2 + c2, dMx, by omega, by rw [hτ2]; simp only [St.set_reg]; rw [if_neg (by norm_num), j1],
    by rw [hτ2]; simp [j2], by rw [hτ2]; simp [j3], fun y h1 h2 => ?_⟩
  rw [hτ2]; simp only [St.set_reg]; rw [if_neg h2, j4 y h1 h2]

theorem dp_pre_den (j0 : ℕ) (σ : St) (n t : ℕ) (aN : ℕ → ℕ) (hn : σ.reg 2000 = n) (ht : σ.reg 2005 = t)
    (ha : ∀ j < n, σ.arr 2200 j = aN j) (hw7 : 7 ≤ E.w) (hnw : n < E.w)
    (hA : E.A * n ≤ 2 ^ (E.w - 1)) (htw : t < 2 ^ E.w) (haw : ∀ j < n, aN j < 2 ^ E.w) :
    ∃ τ c, den E (dpPre j0) σ = (.ok τ, c) ∧ c ≤ 14 * n + 202 * j0 + 400 ∧
      τ.reg dpF = (if 2 ^ (100 * j0) ≤ n ∧ mxL aN t n < 2 ^ (2 ^ (n / 2 ^ 23)) then 1 else 0) ∧
      τ.arr = σ.arr ∧ τ.pos = σ.pos ∧ ∀ y, y ≠ dpM → y ≠ dpI → y ≠ dpF → τ.reg y = σ.reg y := by
  have hnw' : n < 2 ^ E.w := lt_trans hnw Nat.lt_two_pow_self
  have h7 : 2 ^ 7 ≤ 2 ^ E.w := Nat.pow_le_pow_right (by norm_num) hw7
  -- the maximum
  set σ1 := σ.set dpM t with hσ1
  have d1 : den E (.asg dpM (.r 2005)) σ = (.ok σ1, 2) := by
    simp [den, sf, ev, ht, Nat.mod_eq_of_lt htw, hσ1]
  have hstep : ∀ k < σ1.reg 2000, ∀ τ : St,
      (τ.reg dpM = mxL aN t k ∧ τ.arr = σ.arr ∧ τ.pos = σ.pos ∧ ∀ y, y ≠ dpM → y ≠ dpI → τ.reg y = σ.reg y) →
      ∃ τ' c1, den E dpMB (τ.set dpI k) = (.ok τ', c1) ∧ c1 ≤ 11 ∧
        (τ'.reg dpM = mxL aN t (k + 1) ∧ τ'.arr = σ.arr ∧ τ'.pos = σ.pos ∧
          ∀ y, y ≠ dpM → y ≠ dpI → τ'.reg y = σ.reg y) := by
    intro k hk τ ⟨i1, i2, i3, i4⟩
    have hk' : k < n := by rw [hσ1] at hk; simpa [hn] using hk
    have hkw : k < 2 ^ E.w := by omega
    have hmw : mxL aN t k < 2 ^ E.w := mxL_lt htw haw k (by omega)
    have hAk : E.A * (k + 1) ≤ 2 ^ (E.w - 1) := le_trans (Nat.mul_le_mul_left _ (by omega)) hA
    have har : τ.arr 2200 k = aN k := by rw [i2]; exact ha k hk'
    have hakw := haw k hk'
    by_cases hlt : mxL aN t k < aN k
    · refine ⟨(τ.set dpI k).set dpM (aN k), 11, ?_, le_rfl, ?_⟩
      · simp [dpMB, den, sf, ev, Nat.mod_eq_of_lt hkw, i1, Nat.mod_eq_of_lt hmw, hAk, har, hlt,
          Nat.mod_eq_of_lt hakw]
      · refine ⟨by simp [mxL, max_eq_right hlt.le], by simp [i2], by simp [i3], fun y h1 h2 => ?_⟩
        simp [h1, h2, i4 y h1 h2]
    · refine ⟨τ.set dpI k, 7, ?_, by norm_num, ?_⟩
      · simp [dpMB, den, sf, ev, Nat.mod_eq_of_lt hkw, i1, Nat.mod_eq_of_lt hmw, hAk, har, hlt]
      · refine ⟨by simp [mxL, i1, max_eq_left (not_lt.mp hlt)], by simp [i2], by simp [i3], fun y h1 h2 => ?_⟩
        simp [h2, i4 y h1 h2]
  have hN1 : σ1.reg 2000 < 2 ^ E.w := by rw [hσ1]; simpa [hn] using hnw'
  obtain ⟨τ1, c2, d2, hc2, j1, j2, j3, j4⟩ := rep_inv (E := E) (s := dpMB) (c := dpI) (n := 2000) hN1 11 _
    ⟨by simp [hσ1, mxL], rfl, rfl, fun y h1 _ => by simp [hσ1, h1]⟩ hstep
  have hR : σ1.reg 2000 = n := by rw [hσ1]; simpa using hn
  rw [hR] at d2 hc2 j1
  set τ2 := τ1.set dpI n with hτ2
  have dMx : den E dpMx σ = (.ok τ2, 2 + c2) := by
    rw [dpMx, den_seq_ok d1, d2]
  -- the flag
  set M := mxL aN t n with hM
  have hMw : M < 2 ^ E.w := mxL_lt htw haw n le_rfl
  have r2000 : τ2.reg 2000 = n := by rw [hτ2]; simp only [St.set_reg]; rw [if_neg (by norm_num), j4 _ (by norm_num) (by norm_num), hn]
  have rM : τ2.reg dpM = M := by rw [hτ2]; simp only [St.set_reg]; rw [if_neg (by norm_num), j1]
  set K := n / 2 ^ 23 with hK
  have hKw : 2 ^ K < 2 ^ E.w := Nat.pow_lt_pow_right (by norm_num) (by omega)
  have e100 : (100 : ℕ) % 2 ^ E.w = 100 := Nat.mod_eq_of_lt (by omega)
  have e23 : (23 : ℕ) % 2 ^ E.w = 23 := Nat.mod_eq_of_lt (by omega)
  have e1 : (1 : ℕ) % 2 ^ E.w = 1 := Nat.mod_eq_of_lt (by omega)
  have e0 : (0 : ℕ) % 2 ^ E.w = 0 := Nat.zero_mod _
  have eK : opv E.w .shl 1 (n / 2 ^ 23) = 2 ^ K := by
    rw [opv_shl (by rw [one_mul]; exact hKw), one_mul]
  have hc100 := cc_le 100
  have hc23 := cc_le 23
  set τ3 := τ2.set dpF 0 with hτ3
  have d3 : den E (.asg dpF (.k 0)) τ2 = (.ok τ3, 2) := by simp [den, sf, ev, hτ3]
  have t2000 : τ3.reg 2000 = n := by rw [hτ3]; simp [r2000]
  have tM : τ3.reg dpM = M := by rw [hτ3]; simp [rM]
  have hev1 : ev E τ3 (shrE j0) = n / 2 ^ (100 * j0) := by
    rw [ev_shrE τ3 hw7 (by rw [t2000]; exact hnw'), t2000]
  have hev2 : ev E τ3 (.bin .shr (.r dpM) (.bin .shl (.k 1) (.bin .shr (.r 2000) (.k 23)))) = M / 2 ^ (2 ^ K) := by
    simp only [ev, tM, Nat.mod_eq_of_lt hMw, t2000, Nat.mod_eq_of_lt hnw', e23, e1, opv_shr]
    rw [eK]
  have hsf1 : sf E τ3 (shrE j0) = true := sf_shrE τ3 j0
  have hsf2 : sf E τ3 (.bin .shr (.r dpM) (.bin .shl (.k 1) (.bin .shr (.r 2000) (.k 23)))) = true := rfl
  have hsf0 : sf E τ3 (.k 0) = true := rfl
  have hev0 : ev E τ3 (.k 0) = 0 := e0
  have p100 : 0 < n / 2 ^ (100 * j0) ↔ 2 ^ (100 * j0) ≤ n := Nat.div_pos_iff.trans (by simp)
  have pK : 0 < M / 2 ^ (2 ^ K) ↔ 2 ^ (2 ^ K) ≤ M := Nat.div_pos_iff.trans (by simp)
  have hes := ecost_shrE j0
  have hj0 : j0 * (cc 100 + 1) ≤ 202 * j0 := by nlinarith
  obtain ⟨τ4, c4, d4, hc4, f4, k4⟩ : ∃ τ4 c4, den E (.ite (.k 0) (shrE j0) dpIn .skip) τ3 = (.ok τ4, c4) ∧
      c4 ≤ 202 * j0 + 300 ∧
      τ4.reg dpF = (if 2 ^ (100 * j0) ≤ n ∧ M < 2 ^ (2 ^ K) then 1 else 0) ∧
      (τ4 = τ3 ∨ τ4 = τ3.set dpF 1) := by
    by_cases hb : 2 ^ (100 * j0) ≤ n
    · by_cases hm : M < 2 ^ (2 ^ K)
      · refine ⟨τ3.set dpF 1, ecost (.k 0) + ecost (shrE j0) + 1 + (ecost (.k 0) + ecost (Ex.bin .shr (.r dpM) (.bin .shl (.k 1) (.bin .shr (.r 2000) (.k 23)))) + 2 + (ecost (.k 1) + 1)), ?_, ?_, ?_, Or.inr rfl⟩
        · simp only [den, dpIn, hsf0, hsf1, hsf2, Bool.and_self, if_true, hev0, hev1, hev2, p100.mpr hb,
            show ¬ (0 < M / 2 ^ 2 ^ K) from fun h => absurd (pK.mp h) (not_le.mpr hm), if_false]
          simp [den, sf, ev, e1]
        · simp only [ecost_k, ecost_r, ecost_bin, cc_zero, cc_one, hes]; omega
        · rw [if_pos (And.intro hb hm)]; simp
      · refine ⟨τ3, ecost (.k 0) + ecost (shrE j0) + 1 + (ecost (.k 0) + ecost (Ex.bin .shr (.r dpM) (.bin .shl (.k 1) (.bin .shr (.r 2000) (.k 23)))) + 1 + 0), ?_, ?_, ?_, Or.inl rfl⟩
        · simp only [den, dpIn, hsf0, hsf1, hsf2, Bool.and_self, if_true, hev0, hev1, hev2, p100.mpr hb,
            pK.mpr (not_lt.mp hm)]
        · simp only [ecost_k, ecost_r, ecost_bin, cc_zero, cc_one, hes]; omega
        · rw [if_neg (fun h => hm h.2)]; simp [hτ3]
    · refine ⟨τ3, ecost (.k 0) + ecost (shrE j0) + 2 + 0, ?_, ?_, ?_, Or.inl rfl⟩
      · simp only [den, hsf0, hsf1, Bool.and_self, if_true, hev0, hev1,
          show ¬ (0 < n / 2 ^ (100 * j0)) from fun h => hb (p100.mp h), if_false]
      · simp only [ecost_k, ecost_r, ecost_bin, cc_zero, cc_one, hes]; omega
      · rw [if_neg (fun h => hb h.1)]; simp [hτ3]
  refine ⟨τ4, (2 + c2) + (2 + c4), ?_, ?_, f4, ?_, ?_, ?_⟩
  · rw [dpPre, den_seq_ok dMx, dpTs, den_seq_ok d3, d4]
  · have : n * (11 + 3) + 3 = 14 * n + 3 := by ring
    omega
  · rcases k4 with h | h <;> rw [h] <;> simp [hτ3, hτ2, j2]
  · rcases k4 with h | h <;> rw [h] <;> simp [hτ3, hτ2, j3]
  · intro y h1 h2 h3
    rcases k4 with h | h <;> rw [h] <;> simp [hτ3, hτ2, h1, h2, h3, j4 y h1 h2]

theorem dp_fb_den (σ : St) (n t : ℕ) (aN : ℕ → ℕ) (hn : σ.reg 2000 = n) (ht : σ.reg 2005 = t)
    (ha : ∀ j < n, σ.arr 2200 j = aN j) (hw : 1 ≤ E.w) (hnw : n < E.w)
    (hA : E.A * n ≤ 2 ^ (E.w - 1)) (htw : t < 2 ^ E.w) (hsw : ∑ i ∈ range n, aN i < 2 ^ E.w) :
    ∃ v c, den E dpFb σ = (.halt v, c) ∧ c ≤ 11 * n + 7 + (2 ^ n * (23 * n + 17) + 10) ∧
      (v = true ↔ ∃ S : Fin n → Bool, (List.ofFn fun i : Fin n => if S i then aN i else 0).sum = t) ∧
      (v = true ↔ ∃ I : Finset (Fin n), ∑ i ∈ I, aN i = t) := by
  have hnw' : n < 2 ^ E.w := lt_trans hnw Nat.lt_two_pow_self
  set σ1 := (σ.set bfN n).set bfT t with hσ1
  have d1 : den E (.seq (.asg bfN (.r 2000)) (.asg bfT (.r 2005))) σ = (.ok σ1, 2 + 2) := by
    simp [den, sf, ev, hn, ht, Nat.mod_eq_of_lt htw, Nat.mod_eq_of_lt hnw', hσ1]
  have hN1 : σ1.reg 2000 = n := by rw [hσ1]; simpa using hn
  have hstep : ∀ k < σ1.reg 2000, ∀ τ : St,
      (τ.reg bfN = n ∧ τ.reg bfT = t ∧ τ.arr 2200 = σ.arr 2200 ∧ ∀ j < k, τ.arr bfA j = aN j) →
      ∃ τ' c1, den E (.sto bfA (.r dpJ) (.ld 2200 (.r dpJ))) (τ.set dpJ k) = (.ok τ', c1) ∧ c1 ≤ 8 ∧
        (τ'.reg bfN = n ∧ τ'.reg bfT = t ∧ τ'.arr 2200 = σ.arr 2200 ∧ ∀ j < k + 1, τ'.arr bfA j = aN j) := by
    intro k hk τ ⟨i1, i2, i3, i4⟩
    rw [hN1] at hk
    have hkw : k < 2 ^ E.w := by omega
    have hAk : E.A * (k + 1) ≤ 2 ^ (E.w - 1) := le_trans (Nat.mul_le_mul_left _ (by omega)) hA
    have har : τ.arr 2200 k = aN k := by rw [i3]; exact ha k hk
    refine ⟨(τ.set dpJ k).setA bfA k (aN k), 8, ?_, le_rfl, ?_⟩
    · simp [den, sf, ev, Nat.mod_eq_of_lt hkw, hAk, har]
    · refine ⟨by simp [i1], by simp [i2], ?_, fun j hj => ?_⟩
      · funext i; simp [i3]
      · simp only [St.setA_arr, St.set_arr]
        by_cases hjk : j = k
        · simp [hjk]
        · rw [if_neg (fun h => hjk h.2)]; exact i4 j (by omega)
  have hN1w : σ1.reg 2000 < 2 ^ E.w := by rw [hN1]; exact hnw'
  obtain ⟨τ1, c2, d2, hc2, j1, j2, -, j4⟩ := rep_inv (E := E) (s := .sto bfA (.r dpJ) (.ld 2200 (.r dpJ)))
    (c := dpJ) (n := 2000) hN1w 8 _ ⟨by simp [hσ1], by simp [hσ1], by simp [hσ1], fun j hj => absurd hj (by omega)⟩ hstep
  rw [hN1] at d2 hc2 j4
  have dCp : den E dpCp σ = (.ok (τ1.set dpJ n), 2 + (2 + c2)) := by
    simp only [dpCp, den] at d1 ⊢
    simp only [den, sf, ev, hn, ht, Nat.mod_eq_of_lt htw, Nat.mod_eq_of_lt hnw', Bool.true_and,
      if_true] at *
    simp_all
  have hbfN : (τ1.set dpJ n).reg bfN = n := by simp [j1]
  have hbfT : (τ1.set dpJ n).reg bfT = t := by simp [j2]
  have hbfA : ∀ i < n, (τ1.set dpJ n).arr bfA i = aN i := fun i hi => by simp [j4 i hi]
  obtain ⟨v, c3, d3, hc3, hv1, hv2⟩ := bf_den_yes (E := E) aN n t _ hw hnw hA htw hsw hbfN hbfT hbfA
  refine ⟨v, 2 + (2 + c2) + c3, ?_, ?_, hv1, hv2⟩
  · rw [dpFb, den_seq_ok dCp, d3]
  · have : n * (8 + 3) + 3 = 11 * n + 3 := by ring
    omega


theorem dpPre_wfB (j : ℕ) : wfcB 2300 (dpPre j) = true := by
  have h1 : wfcB 2300 dpMx = true := by decide +kernel
  have h2 : wfcB 2300 dpIn = true := by decide +kernel
  have h3 := need_shrE j
  simp only [dpPre, dpTs, wfcB, h1, h2, wfeB_shrE, Bool.true_and, Bool.and_true, decide_eq_true_eq]
  have h4 : decide (1 + need (shrE j) ≤ nT) = true := by unfold nT; simp only [decide_eq_true_eq]; omega
  rw [h4]; decide
theorem dpFb_wfB : wfcB 2300 dpFb = true := by decide +kernel

theorem dpS_wf (j : ℕ) (hT : TLay E) (hA : 2300 ≤ E.A) (hS : bB ≤ E.S) {s : Stmt} (hs : WF E s) : WF E (dpS j s) := by
  have hS' : 100000 ≤ E.S := hS
  refine ⟨comp_wf hT _ (wfcB_ok hA hS _ (dpPre_wfB j)), ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, hs,
    comp_wf hT _ (wfcB_ok hA hS _ dpFb_wfB)⟩

/-- The state after the dispatcher's first part, read back on the machine. -/
theorem dp_pre_Ok (j : ℕ) (hT : TLay E) (hA : 2300 ≤ E.A) (hS : bB ≤ E.S) (m : St) (n t : ℕ) (aN : ℕ → ℕ)
    (m0 : m.reg 0 = 0) (m1 : m.reg 1 = 1) (hn : m.reg 2000 = n) (ht : m.reg 2005 = t)
    (ha : ∀ j < n, m.arr 2200 j = aN j) (hw7 : 7 ≤ E.w) (hnw : n < E.w)
    (hAn : E.A * n ≤ 2 ^ (E.w - 1)) (htw : t < 2 ^ E.w) (haw : ∀ j < n, aN j < 2 ^ E.w) :
    ∃ m' c, Ok E (comp (dpPre j)) m m' c ∧ c ≤ 14 * n + 202 * j + 400 ∧
      m'.reg dpF = (if 2 ^ (100 * j) ≤ n ∧ mxL aN t n < 2 ^ (2 ^ (n / 2 ^ 23)) then 1 else 0) ∧
      m'.reg 0 = 0 ∧ m'.reg 1 = 1 ∧ m'.reg 2000 = n ∧ m'.reg 2005 = t ∧ m'.arr = m.arr ∧ m'.pos = m.pos := by
  obtain ⟨τ, c, d, hc, hF, harr, hpos, hreg⟩ := dp_pre_den j m n t aN hn ht ha hw7 hnw hAn htw haw
  have hw : WFc E (dpPre j) := wfcB_ok hA hS _ (dpPre_wfB j)
  obtain ⟨m', hok, hag⟩ := den_Ok hT hw m0 m1 d
  have R : ∀ y, y < 3000 → m'.reg y = τ.reg y := fun y hy => hag.2.2 y (by unfold isT tB; omega)
  refine ⟨m', c, hok, hc, by rw [R _ (by norm_num), hF], ?_, ?_, ?_, ?_, by rw [hag.1, harr], by rw [hag.2.1, hpos]⟩
  · rw [R _ (by norm_num), hreg _ (by norm_num) (by norm_num) (by norm_num), m0]
  · rw [R _ (by norm_num), hreg _ (by norm_num) (by norm_num) (by norm_num), m1]
  · rw [R _ (by norm_num), hreg _ (by norm_num) (by norm_num) (by norm_num), hn]
  · rw [R _ (by norm_num), hreg _ (by norm_num) (by norm_num) (by norm_num), ht]

/-- **Main case**: when `2^(100 j) ≤ n` and `max(t, a) < 2^(2^(n/2^23))`, `dpS s` does what `s` does from any state
that keeps `n`, `t`, `a`, the position and registers 0, 1. -/
theorem dp_main (j : ℕ) (hT : TLay E) (hA : 2300 ≤ E.A) (hS : bB ≤ E.S) (m : St) (n t : ℕ) (aN : ℕ → ℕ)
    (m0 : m.reg 0 = 0) (m1 : m.reg 1 = 1) (hn : m.reg 2000 = n) (ht : m.reg 2005 = t)
    (ha : ∀ j < n, m.arr 2200 j = aN j) (hw7 : 7 ≤ E.w) (hnw : n < E.w)
    (hAn : E.A * n ≤ 2 ^ (E.w - 1)) (htw : t < 2 ^ E.w) (haw : ∀ j < n, aN j < 2 ^ E.w)
    (hcase : 2 ^ (100 * j) ≤ n ∧ mxL aN t n < 2 ^ (2 ^ (n / 2 ^ 23))) (s : Stmt) (v : Bool) (C : ℕ)
    (hs : ∀ m' : St, m'.reg 0 = 0 → m'.reg 1 = 1 → m'.reg 2000 = n → m'.reg 2005 = t →
      (∀ j < n, m'.arr 2200 j = aN j) → m'.pos = m.pos → Hl E s m' v C) :
    Hl E (dpS j s) m v (14 * n + 202 * j + 400 + (C + 2)) := by
  obtain ⟨m', c, hok, hc, hF, r0, r1, rn, rt, harr, hpos⟩ :=
    dp_pre_Ok j hT hA hS m n t aN m0 m1 hn ht ha hw7 hnw hAn htw haw
  rw [if_pos hcase] at hF
  have hl : Hl E s m' v C := hs m' r0 r1 rn rt (fun j hj => by rw [harr]; exact ha j hj) hpos
  exact Hl.seq_ok (hok.mono hc) (Hl.iteT (by rw [r0, hF]; norm_num) hl)

/-- **Fallback case**: otherwise `dpS s` runs the brute force, whatever `s` is. -/
theorem dp_fall (j : ℕ) (hT : TLay E) (hA : 2300 ≤ E.A) (hS : bB ≤ E.S) (m : St) (n t : ℕ) (aN : ℕ → ℕ)
    (m0 : m.reg 0 = 0) (m1 : m.reg 1 = 1) (hn : m.reg 2000 = n) (ht : m.reg 2005 = t)
    (ha : ∀ j < n, m.arr 2200 j = aN j) (hw7 : 7 ≤ E.w) (hnw : n < E.w)
    (hAn : E.A * n ≤ 2 ^ (E.w - 1)) (htw : t < 2 ^ E.w) (haw : ∀ j < n, aN j < 2 ^ E.w)
    (hsw : ∑ i ∈ range n, aN i < 2 ^ E.w)
    (hcase : ¬ (2 ^ (100 * j) ≤ n ∧ mxL aN t n < 2 ^ (2 ^ (n / 2 ^ 23)))) (s : Stmt) :
    ∃ v, Hl E (dpS j s) m v (14 * n + 202 * j + 400 + (11 * n + 7 + (2 ^ n * (23 * n + 17) + 10) + 2)) ∧
      (v = true ↔ ∃ S : Fin n → Bool, (List.ofFn fun i : Fin n => if S i then aN i else 0).sum = t) ∧
      (v = true ↔ ∃ I : Finset (Fin n), ∑ i ∈ I, aN i = t) := by
  obtain ⟨m', c, hok, hc, hF, r0, r1, rn, rt, harr, hpos⟩ :=
    dp_pre_Ok j hT hA hS m n t aN m0 m1 hn ht ha hw7 hnw hAn htw haw
  rw [if_neg hcase] at hF
  obtain ⟨v, c2, d2, hc2, hv1, hv2⟩ := dp_fb_den m' n t aN rn rt (fun j hj => by rw [harr]; exact ha j hj)
    (by omega) hnw hAn htw hsw
  have hl := den_Hl hT (wfcB_ok hA hS _ dpFb_wfB) r0 r1 d2
  exact ⟨v, Hl.seq_ok (hok.mono hc) (Hl.iteF (by rw [r0, hF]; norm_num) (hl.mono hc2)), hv1, hv2⟩

end

end SS.Fast.Impl.HL

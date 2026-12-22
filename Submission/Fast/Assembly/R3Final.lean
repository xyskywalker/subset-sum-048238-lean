import Submission.Fast.HL.DpC
import Submission.Fast.HL.Dp2
import Submission.Fast.HL.DkC
import Submission.Fast.Assembly.R3Err

/-!
# Final Assembly for LM08-R3: `SolvedInTime ((24119 : Rat) / 50000)` (`= 0.48238`)

Self-contained top-level assembly for the two-pillar Harmonic Sketch + Oriented-Join solver:
- `r3DkS := comp dpkC`: exact 0/1-knapsack DP for small inputs (`25 * x.bits < 12 * n`,
  rate `12/25 = 0.48 < 0.48238`).
- `r3MainS`: Liu (Dec 2026) Harmonic Sketch Estimator (`Harmonic/*`, `HL/Hs*`) paired with
  Liu §5 Oriented Join (`Liu5/*`, `HL/Liu5*`) for large inputs (`12 * n ≤ 25 * x.bits`,
  giving `wordLength n x.bits ≥ 5.92 * n + 7`, rate `r3AC = 4823796 / 10000000 < 24119 / 50000`).
- `dpS j (dpSplit r3MainS r3DkS)`: wrapped in the brute-force dispatcher for `n < 2^(100*j)` or
  `x.bits > 2^(n/2^23)` (where `n < N(c)` for any polynomial bit bound `x.bits ≤ n^c`).
- `r3_solved : BigOSpeedrun.SubsetSum.SolvedInTime ((24119 : Rat) / 50000)`.
-/

open BigOSpeedrun.SubsetSum SS.Prob SS.Prob.Prog Finset Filter Topology
open SS.Fast SS.Fast.Impl SS.Fast.Numbers SS.Fast.Liu5

namespace SS.Fast.Impl.HL

/-- The inputs as a function on `ℕ`. -/
def r3DpaN {n : ℕ} (x : Instance n) : ℕ → ℕ := fun j => if h : j < n then x.a ⟨j, h⟩ else 0

private theorem r3_dp_max {n : ℕ} (x : Instance n) : mxL (r3DpaN x) x.t n = x.maxValue := by
  unfold Instance.maxValue; rw [mxL_ofFn n x.a x.t]; rfl

private theorem r3_dp_bits_le {n : ℕ} (x : Instance n) (Q : ℕ) (hQ : 1 ≤ Q) :
    x.bits ≤ Q ↔ x.maxValue < 2 ^ Q := by
  unfold Instance.bits
  rcases Nat.eq_zero_or_pos x.maxValue with h | h
  · rw [h]; simp only [Nat.log2_zero, zero_add]
    exact ⟨fun _ => Nat.two_pow_pos _, fun _ => hQ⟩
  · rw [← Nat.log2_lt h.ne']; omega

private theorem r3_dp_cond {n : ℕ} (x : Instance n) (j : ℕ) :
    (2 ^ (100 * j) ≤ n ∧ mxL (r3DpaN x) x.t n < 2 ^ (2 ^ (n / 2 ^ 23))) ↔
      (2 ^ (100 * j) ≤ n ∧ x.bits ≤ 2 ^ (n / 2 ^ 23)) := by
  rw [r3_dp_max, r3_dp_bits_le x _ Nat.one_le_two_pow]

private theorem r3_dp_yes {n : ℕ} (x : Instance n) :
    (∃ S : Fin n → Bool, (List.ofFn fun i : Fin n => if S i then r3DpaN x i else 0).sum = x.t) ↔ x.yes := by
  have e : ∀ i : Fin n, r3DpaN x i = x.a i := fun i => by simp [r3DpaN, i.isLt]
  unfold Instance.yes; simp only [e]

private theorem r3_dp_big_iff {n : ℕ} (x : Instance n) (hn : 1 ≤ n) :
    2 ^ ((12 * n + 24) / 25 - 1) ≤ mxL (r3DpaN x) x.t n ↔ 12 * n ≤ 25 * x.bits := by
  rw [r3_dp_max]
  have hM : x.maxValue ≠ 0 := by
    have h0 := x.pos ⟨0, hn⟩
    have := (br_foldl_max (List.ofFn x.a) x.t).2 _ (List.mem_ofFn.mpr ⟨⟨0, hn⟩, rfl⟩)
    unfold Instance.maxValue; omega
  rw [← Nat.le_log2 hM]; unfold Instance.bits; omega

private theorem r3_dp_words {n : ℕ} (x : Instance n) (hn : 2 ≤ n) :
    7 ≤ wordLength n x.bits ∧ n < wordLength n x.bits ∧ brA * n ≤ 2 ^ (wordLength n x.bits - 1) ∧
      x.t < 2 ^ wordLength n x.bits ∧ (∀ k < n, r3DpaN x k < 2 ^ wordLength n x.bits) ∧
      ∑ i ∈ range n, r3DpaN x i < 2 ^ wordLength n x.bits := by
  have hwl := r3_wl n x.bits (by omega)
  have hb : x.maxValue < 2 ^ x.bits := Nat.lt_log2_self
  have haB : ∀ k < n, r3DpaN x k < 2 ^ x.bits := fun k hk => by
    simp only [r3DpaN, hk, ↓reduceDIte]
    exact lt_of_le_of_lt ((br_foldl_max _ _).2 _ (List.mem_ofFn.mpr ⟨⟨k, hk⟩, rfl⟩)) hb
  have ht_lt_b : x.t < 2 ^ x.bits := lt_of_le_of_lt (br_foldl_max _ _).1 hb
  have hbw : 2 ^ x.bits ≤ 2 ^ wordLength n x.bits := Nat.pow_le_pow_right (by norm_num) (by omega)
  obtain ⟨-, h2, h3, h4, h5⟩ := r3_bf (n := n) hn x.bits (w := wordLength n x.bits) (A := brA) hwl
    (by rw [brA_eq]; norm_num) (r3DpaN x) haB x.t ht_lt_b
  exact ⟨by omega, h2, h3, h4, fun k hk => lt_of_lt_of_le (haB k hk) hbw, h5⟩

private theorem r3_dp_post {n : ℕ} (x : Instance n) (hn : 2 ≤ n) (τ m : St)
    (hp : BrPost x 2200 (brσ (brMi x)) τ) (hag : Agree m τ) :
    m.reg 2000 = n ∧ m.reg 2005 = x.t ∧ (∀ k < n, m.arr 2200 k = r3DpaN x k) ∧ m.pos = 0 := by
  have R : ∀ y, y < 3000 → m.reg y = τ.reg y := fun y hy => hag.2.2 y (by unfold isT tB; omega)
  refine ⟨?_, by rw [R 2005 (by norm_num)]; exact hp.t, fun k hk => ?_, by rw [hag.2.1, hp.pos]⟩
  · rw [R 2000 (by norm_num), hp.reg 2000 (by decide) (by decide) (by decide)]
    exact (br_out (br_sz x hn)).rn
  · rw [hag.1, hp.arr k hk]; simp [r3DpaN, hk]

private theorem r3_dp_wrong {n : ℕ} (x : Instance n) (v : Bool) :
    wrongInd (fun i : Fin n => ((r3DpaN x i : ℕ) : ℤ)) (x.t : ℤ) v =
      (open Classical in if (v = true ↔ x.yes) then 0 else 1) := by
  have h : (∃ I : Finset (Fin n), ∑ i ∈ I, ((r3DpaN x i : ℕ) : ℤ) = (x.t : ℤ)) ↔ x.yes := by
    rw [← r3_dp_yes, ← bf_exists_yes, bf_exists_finset]
    constructor <;> rintro ⟨I, hI⟩ <;> exact ⟨I, by exact_mod_cast hI⟩
  classical
  unfold wrongInd
  exact ite_congr (propext (iff_congr Iff.rfl h)) (fun _ => rfl) (fun _ => rfl)

private theorem r3_dp_poly (c : ℕ) : ∃ N, ∀ n ≥ N, n ^ c ≤ 2 ^ (n / 2 ^ 23) := by
  have h := r3_tm_pow_ev c (ε := 1 / 2 ^ 24) (by positivity)
  obtain ⟨N0, hN0⟩ := eventually_atTop.mp h
  refine ⟨max N0 (2 ^ 24), fun n hn => ?_⟩
  have h1 := hN0 n (le_of_max_le_left hn)
  have hn24 : 2 ^ 24 ≤ n := le_of_max_le_right hn
  set q := n / 2 ^ 23 with hq
  have hq1 : n ≤ 2 ^ 23 * (q + 1) := by rw [hq]; omega
  have r1 : (n : ℝ) ≤ 2 ^ 23 * ((q : ℝ) + 1) := by exact_mod_cast hq1
  have hq2 : 1 ≤ q := by rw [hq]; omega
  have r2 : (1 : ℝ) ≤ q := by exact_mod_cast hq2
  have h2 : (1 / 2 ^ 24 : ℝ) * n ≤ (q : ℝ) := by
    have : (1 / 2 ^ 24 : ℝ) * n ≤ (1 / 2 ^ 24) * (2 ^ 23 * ((q : ℝ) + 1)) :=
      mul_le_mul_of_nonneg_left r1 (by positivity)
    linarith
  have h3 : (2 : ℝ) ^ ((1 / 2 ^ 24 : ℝ) * n) ≤ (2 : ℝ) ^ ((q : ℕ) : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) h2
  rw [Real.rpow_natCast] at h3
  exact_mod_cast h1.trans h3

private def r3TmFB (n : ℕ) : ℕ := 2 ^ n * (23 * n + 17) + 10

private theorem r3_tmFB_mono {n N : ℕ} (h : n ≤ N) : r3TmFB n ≤ r3TmFB N := by
  unfold r3TmFB
  exact Nat.add_le_add_right (Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) h) (by omega)) 10

/-- Exact 0/1-knapsack DP command for small numbers (`25 * x.bits < 12 * n`). -/
def r3DkS : Stmt := comp dpkC
def r3DkP (n : ℕ) : ℕ := 2 ^ ((12 * n - 1) / 25)
def r3DkCd (n : ℕ) : ℕ := n * (r3DkP n * 29 + 11) + r3DkP n * 8 + 40

private theorem r3_dk_wf (n : ℕ) (x : Instance n) (ρ : ℕ → BitVec (wordLength n x.bits)) :
    WF (brE (wordLength n x.bits) (brMi x) ρ) r3DkS :=
  comp_wf br_tlay _ (wfcB_ok (by show 2300 ≤ brA; rw [brA_eq]) (by show bB ≤ brS; rw [brS_eq, bB_eq]; omega) _ dpkC_wfB)

private theorem r3_dk_hl (n : ℕ) (x : Instance n) (hn : 2 ^ 100 ≤ n) (hsmall : 25 * x.bits < 12 * n)
    (ρ : ℕ → BitVec (wordLength n x.bits)) (m : St) (m0 : m.reg 0 = 0) (m1 : m.reg 1 = 1)
    (mn : m.reg 2000 = n) (mt : m.reg 2005 = x.t) (ma : ∀ k < n, m.arr 2200 k = r3DpaN x k) :
    ∃ v : Bool, (v = true ↔ x.yes) ∧ Hl (brE (wordLength n x.bits) (brMi x) ρ) r3DkS m v (r3DkCd n) := by
  have hn2 : 2 ≤ n := le_trans (by norm_num) hn
  obtain ⟨-, wn, wA, -, wa, -⟩ := r3_dp_words x hn2
  have hwl := r3_wl n x.bits (by omega)
  have hb : x.maxValue < 2 ^ x.bits := Nat.lt_log2_self
  have ht_lt_b : x.t < 2 ^ x.bits := lt_of_le_of_lt (br_foldl_max _ _).1 hb
  have hP : x.t + 1 ≤ r3DkP n :=
    le_trans ht_lt_b (Nat.pow_le_pow_right (by norm_num) (by omega))
  have h12 : 2300 * 2 ^ x.bits ≤ 2 ^ (wordLength n x.bits - 1) := by
    calc 2300 * 2 ^ x.bits ≤ 2 ^ 12 * 2 ^ x.bits := Nat.mul_le_mul_right _ (by norm_num)
      _ = 2 ^ (x.bits + 12) := by rw [pow_add]; ring
      _ ≤ _ := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hw1 : 2 ^ (wordLength n x.bits - 1) < 2 ^ wordLength n x.bits :=
    Nat.pow_lt_pow_right (by norm_num) (by omega)
  have hEA : (brE (wordLength n x.bits) (brMi x) ρ).A = 2300 := by show brA = 2300; rw [brA_eq]
  have htw : x.t + 1 < 2 ^ wordLength n x.bits := by omega
  have hAt : (brE (wordLength n x.bits) (brMi x) ρ).A * (x.t + 1) ≤ 2 ^ (wordLength n x.bits - 1) := by
    rw [hEA]; omega
  have hnw : n < 2 ^ wordLength n x.bits := lt_trans wn Nat.lt_two_pow_self
  obtain ⟨c, hd, hc⟩ := dpkC_den (E := brE (wordLength n x.bits) (brMi x) ρ) m (r3DpaN x) n x.t htw hAt wA hnw
    (fun i hi => by simp only [r3DpaN, hi, ↓reduceDIte]; exact x.pos _) wa mn mt ma
  refine ⟨dkF (r3DpaN x) n x.t, by rw [dk_yes, r3_dp_yes], ?_⟩
  have hl := den_Hl br_tlay (wfcB_ok (by rw [hEA]) (by show bB ≤ brS; rw [brS_eq, bB_eq]; omega) _ dpkC_wfB) m0 m1 hd
  refine hl.mono ?_
  have hm : n * ((x.t + 1) * 29 + 8 + 3) ≤ n * (r3DkP n * 29 + 11) := Nat.mul_le_mul_left _ (by omega)
  unfold r3DkCd; omega

private theorem r3TmN_dkCd : r3TmN r3DkCd r3AC := by
  have hP : r3TmN r3DkP ((12 : ℝ) / 25) :=
    r3TmN_two_pow_lin (fun n => (12 * n - 1) / 25) 25 12 0 0 (by norm_num) (fun n => by omega)
  have h1225 : (12 : ℝ) / 25 ≤ r3AC := by unfold r3AC; norm_num
  have h0 : (0 : ℝ) ≤ r3AC := by unfold r3AC; norm_num
  unfold r3DkCd
  exact r3TmN_add_le _
    (r3TmN_add_le _
      (r3TmN_mul_le _ r3TmN_id (r3TmN_add_le _ (r3TmN_mul_le _ hP (r3TmN_c 29) (by linarith)) (r3TmN_c 11) le_rfl h0) (by linarith))
      (r3TmN_mul_le _ hP (r3TmN_c 8) (by linarith)) le_rfl le_rfl)
    (r3TmN_c 40) le_rfl h0

/-- The split probabilistic program: `r3FullRun` on large numbers (`12*n ≤ 25*bits`),
exact answer on small numbers (`25*bits < 12*n`). -/
noncomputable def r3SplitProg (n : ℕ) (x : Instance n) : Prog (BitVec (wordLength n x.bits)) Bool := by
  classical
  exact if 12 * n ≤ 25 * x.bits then
    r3FullRun (w := wordLength n x.bits) (n := n) (r3DpaN x) x.t
  else .ret (decide x.yes)

/-- Combined step bound of `dpSplit r3MainS r3DkS`. -/
def r3SplitCost (n : ℕ) : ℕ := 14 * n + 200 + (r3MainCost n + r3DkCd n + 2)

private theorem r3TmN_splitCost : r3TmN r3SplitCost r3AC := by
  have hR : (0 : ℝ) ≤ r3AC := by unfold r3AC; norm_num
  unfold r3SplitCost
  exact r3TmN_add_le _
    (r3TmN_add_le 0 (r3TmN_mul_le 0 (r3TmN_c 14) r3TmN_id (by norm_num)) (r3TmN_c 200) le_rfl le_rfl)
    (r3TmN_add_le _ (r3TmN_add_le _ r3TmN_mainCost r3TmN_dkCd le_rfl le_rfl) (r3TmN_c 2) le_rfl hR)
    hR le_rfl

open Classical in
/-- Generic dispatcher wrapper (`s : Stmt` and `D : ℕ` kept opaque to avoid kernel AST expansion). -/
private theorem r3_final_of (j : ℕ) (s : Stmt) (C : ℕ → ℕ)
    (p : ∀ (n : ℕ) (x : Instance n), Prog (BitVec (wordLength n x.bits)) Bool)
    (hwf : ∀ (n : ℕ) (x : Instance n) ρ, WF (brE (wordLength n x.bits) (brMi x) ρ) s)
    (hs : ∀ (n : ℕ) (x : Instance n), 2 ^ (100 * j) ≤ n → x.bits ≤ 2 ^ (n / 2 ^ 23) →
      ∀ ρ (m : St), m.reg 0 = 0 → m.reg 1 = 1 → m.reg 2000 = n → m.reg 2005 = x.t →
        (∀ k < n, m.arr 2200 k = r3DpaN x k) → m.pos = 0 →
        Hl (brE (wordLength n x.bits) (brMi x) ρ) s m (runP (p n x) ρ 0).1 (C n))
    (herr : ∀ (n : ℕ) (x : Instance n), 2 ^ (100 * j) ≤ n → x.bits ≤ 2 ^ (n / 2 ^ 23) →
      E (p n x) (fun v => if (v = true ↔ x.yes) then 0 else 1) ≤ 1 / 3)
    (hbig : ∀ D, BigO (fun n => D * (n + 1) + (if n < 2 ^ (100 * j) then r3TmFB n else C n)) ((24119 : Rat) / 50000)) :
    BigOSpeedrun.SubsetSum.SolvedInTime ((24119 : Rat) / 50000) := by
  classical
  have haIn : 2200 < brA := by rw [brA_eq]; norm_num
  have hEA : (2300 : ℕ) ≤ brA := by rw [brA_eq]
  have hES : bB ≤ brS := by rw [brS_eq, bB_eq]; omega
  have hdp_hs : ∀ {n : ℕ} (x : Instance n), 2 ≤ n →
      ∀ ρ τ m, BrPost x 2200 (brσ (brMi x)) τ → Agree m τ → m.reg 0 = 0 → m.reg 1 = 1 →
      (2 ^ (100 * j) ≤ n ∧ x.bits ≤ 2 ^ (n / 2 ^ 23) →
        Hl (brE (wordLength n x.bits) (brMi x) ρ) (dpS j s) m (runP (p n x) ρ 0).1
          (14 * n + 202 * j + 400 + (C n + 2))) ∧
      (¬ (2 ^ (100 * j) ≤ n ∧ x.bits ≤ 2 ^ (n / 2 ^ 23)) →
        ∃ v : Bool, (v = true ↔ x.yes) ∧ Hl (brE (wordLength n x.bits) (brMi x) ρ) (dpS j s) m v
          (14 * n + 202 * j + 400 + (11 * n + 7 + r3TmFB n + 2))) := by
    intro n x hn ρ τ m hp hag m0 m1
    obtain ⟨rn, rt, ra, rp⟩ := r3_dp_post x hn τ m hp hag
    obtain ⟨w7, wn, wA, wt, wa, wsum⟩ := r3_dp_words x hn
    refine ⟨fun hc => ?_, fun hc => ?_⟩
    · exact dp_main (E := brE (wordLength n x.bits) (brMi x) ρ) j br_tlay hEA hES m n x.t (r3DpaN x)
        m0 m1 rn rt ra w7 wn wA wt wa ((r3_dp_cond x j).mpr hc) s _ (C n)
        (fun m' a0 a1 an a5 aa ap => hs n x hc.1 hc.2 ρ m' a0 a1 an a5 aa (by rw [ap, rp]))
    · obtain ⟨v, hl, hv, -⟩ := dp_fall (E := brE (wordLength n x.bits) (brMi x) ρ) j br_tlay hEA hES
        m n x.t (r3DpaN x) m0 m1 rn rt ra w7 wn wA wt wa wsum (fun h => hc ((r3_dp_cond x j).mp h)) s
      rw [r3_dp_yes] at hv; exact ⟨v, hv, hl⟩
  refine ⟨brProg 2200 (dpS j s), fun n x hn => ?_, fun c => ?_⟩
  · have hwf_dp : ∀ ρ, WF (brE (wordLength n x.bits) (brMi x) ρ) (dpS j s) := fun ρ =>
      dpS_wf j br_tlay hEA hES (hwf n x ρ)
    by_cases hc : 2 ^ (100 * j) ≤ n ∧ x.bits ≤ 2 ^ (n / 2 ^ 23)
    · exact br_main_correct x hn 2200 haIn (dpS j s) (p n x) _ hwf_dp
        (fun ρ τ m hp hag m0 m1 => (hdp_hs x hn ρ τ m hp hag m0 m1).1 hc) (herr n x hc.1 hc.2)
    · exact br_main_correct x hn 2200 haIn (dpS j s) (.ret (decide x.yes)) _ hwf_dp
        (fun ρ τ m hp hag m0 m1 => by
          obtain ⟨v, hv, hl⟩ := (hdp_hs x hn ρ τ m hp hag m0 m1).2 hc
          have e : v = decide x.yes := by
            cases v
            · simp only [Bool.false_eq_true, false_iff] at hv; simp [hv]
            · simp only [true_iff] at hv; simp [hv]
          simpa [runP_ret, ← e] using hl)
        (by rw [E_ret]; simp)
  · obtain ⟨N, hN⟩ := r3_dp_poly c
    obtain ⟨D, hD⟩ : ∃ D, D = brPL + cc brS + 202 * j + 450 + r3TmFB N + 50 := ⟨_, rfl⟩
    refine ⟨fun n => D * (n + 1) + (if n < 2 ^ (100 * j) then r3TmFB n else C n), hbig D,
      fun n x hn hb ρ => ?_⟩
    have hD1 : D * (n + 1) = D + D * n := by ring
    have hD2 : 50 * n ≤ D * n := Nat.mul_le_mul_right n (by rw [hD]; exact Nat.le_add_left 50 _)
    have hwf_dp : WF (brE (wordLength n x.bits) (brMi x) ρ) (dpS j s) :=
      dpS_wf j br_tlay hEA hES (hwf n x ρ)
    by_cases hc : 2 ^ (100 * j) ≤ n ∧ x.bits ≤ 2 ^ (n / 2 ^ 23)
    · have key := br_main x hn ρ 2200 haIn (dpS j s) hwf_dp _ _
        (fun τ m hp hag m0 m1 => (hdp_hs x hn ρ τ m hp hag m0 m1).1 hc)
        (D * (n + 1) + (if n < 2 ^ (100 * j) then r3TmFB n else C n)) (by
          have hnot : ¬ n < 2 ^ (100 * j) := by omega
          simp only [hnot, ↓reduceIte, brT]
          generalize brPL = a1 at hD ⊢
          generalize cc brS = a2 at hD ⊢
          generalize D * n = q at hD1 hD2 ⊢
          omega)
      simp only [key, Option.isSome_some]
    · have key := br_main x hn ρ 2200 haIn (dpS j s) hwf_dp (decide x.yes) _
        (fun τ m hp hag m0 m1 => by
          obtain ⟨v, hv, hl⟩ := (hdp_hs x hn ρ τ m hp hag m0 m1).2 hc
          have e : v = decide x.yes := by
            cases v
            · simp only [Bool.false_eq_true, false_iff] at hv; simp [hv]
            · simp only [true_iff] at hv; simp [hv]
          rw [← e]; exact hl)
        (D * (n + 1) + (if n < 2 ^ (100 * j) then r3TmFB n else C n)) (by
          rw [brT]
          by_cases hs0 : n < 2 ^ (100 * j)
          · simp only [hs0, ↓reduceIte]
            generalize brPL = a1 at hD ⊢
            generalize cc brS = a2 at hD ⊢
            generalize D * n = q at hD1 hD2 ⊢
            omega
          · simp only [hs0, ↓reduceIte]
            have hnN : n < N := by
              by_contra hge
              exact hc ⟨by omega, le_trans hb (hN n (by omega))⟩
            have htm := r3_tmFB_mono hnN.le
            generalize brPL = a1 at hD ⊢
            generalize cc brS = a2 at hD ⊢
            generalize D * n = q at hD1 hD2 ⊢
            generalize r3TmFB n = f1 at htm ⊢
            generalize r3TmFB N = f2 at htm hD ⊢
            omega)
      simp only [key, Option.isSome_some]

/-- **`LM08-R3` Main Theorem: `BigOSpeedrun.SubsetSum.SolvedInTime ((24119 : Rat) / 50000)` (`= 0.48238`)**. -/
theorem r3_solved : BigOSpeedrun.SubsetSum.SolvedInTime ((24119 : Rat) / 50000) := by
  classical
  obtain ⟨N1, hN1⟩ := r3_er_main
  obtain ⟨N_env, hNenv100, hEnv_all⟩ := r3_hsEnv_ev
  set j := max N1 N_env + 1
  have hj1 : N1 ≤ 2 ^ (100 * j) :=
    le_trans (le_trans (le_max_left N1 N_env) (by omega : max N1 N_env ≤ j))
      (le_trans Nat.lt_two_pow_self.le (Nat.pow_le_pow_right (by norm_num) (by omega)))
  have hjE : N_env ≤ 2 ^ (100 * j) :=
    le_trans (le_trans (le_max_right N1 N_env) (by omega : max N1 N_env ≤ j))
      (le_trans Nat.lt_two_pow_self.le (Nat.pow_le_pow_right (by norm_num) (by omega)))
  have hj2 : 2 ^ 100 ≤ 2 ^ (100 * j) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hEA : (2300 : ℕ) ≤ brA := by rw [brA_eq]
  have hES : bB ≤ brS := by rw [brS_eq, bB_eq]; omega
  refine r3_final_of j (dpSplit r3MainS r3DkS) r3SplitCost r3SplitProg
    (fun n x ρ => dpSplit_wf br_tlay hEA hES (r3MainS_wf hEA hES br_tlay) (r3_dk_wf n x ρ))
    (fun n x hn _ ρ m m0 m1 mn mt ma mp => ?_) (fun n x hn hb => ?_) (fun D => ?_)
  · have hn100 : 2 ^ 100 ≤ n := le_trans hj2 hn
    have hn2 : 2 ≤ n := le_trans (by norm_num) hn100
    obtain ⟨w7, wn, wA, wt, wa, -⟩ := r3_dp_words x hn2
    have hwl := r3_wl n x.bits (by omega)
    have h12n : 12 * n + 24 < 2 ^ wordLength n x.bits := by
      have h1 : 12 * n + 24 ≤ 16 * n := by omega
      have h2 : 16 * n ≤ 2 ^ (n + 4) := by
        calc 16 * n ≤ 2 ^ 4 * 2 ^ n := Nat.mul_le_mul_left 16 Nat.lt_two_pow_self.le
          _ = 2 ^ (n + 4) := by rw [← pow_add, add_comm]
      exact lt_of_le_of_lt (h1.trans h2) (Nat.pow_lt_pow_right (by norm_num) (by omega))
    have hspl := dp_split (E := brE (wordLength n x.bits) (brMi x) ρ) br_tlay hEA hES m n x.t (r3DpaN x)
      m0 m1 mn mt ma w7 h12n wn (by omega) wA wt wa r3MainS r3DkS
      (runP (r3FullRun (w := wordLength n x.bits) (n := n) (r3DpaN x) x.t) ρ 0).1 (decide x.yes)
      (r3MainCost n) (r3DkCd n)
      (fun hbig m' a0 a1 an a5 aa ap => by
        have hbig' : 12 * n ≤ 25 * x.bits := (r3_dp_big_iff x (by omega)).mp hbig
        have hb : x.maxValue < 2 ^ x.bits := Nat.lt_log2_self
        have haB : ∀ i < n, r3DpaN x i < 2 ^ x.bits := fun i hi => by
          simp only [r3DpaN, hi, ↓reduceDIte]
          exact lt_of_le_of_lt ((br_foldl_max _ _).2 _ (List.mem_ofFn.mpr ⟨⟨i, hi⟩, rfl⟩)) hb
        have ht_lt_b : x.t < 2 ^ x.bits := lt_of_le_of_lt (br_foldl_max _ _).1 hb
        have hA_ub : (brE (wordLength n x.bits) (brMi x) ρ).A ≤ 2 ^ 12 := by
          show brA ≤ 2 ^ 12; rw [brA_eq]; norm_num
        have hA1 : 1 ≤ (brE (wordLength n x.bits) (brMi x) ρ).A := by
          show 1 ≤ brA; rw [brA_eq]; norm_num
        have hEnv : ∀ P ∈ primeSet (r3L0 n) (r3k0 n),
            HsEnv (brE (wordLength n x.bits) (brMi x) ρ) n P (r3Rm n) ∧
              R3EnvExtra (brE (wordLength n x.bits) (brMi x) ρ) n P := fun P hPm =>
          hEnv_all n (le_trans hjE hn) x.bits (brE (wordLength n x.bits) (brMi x) ρ) P hbig' hwl
            hA1 hA_ub (fun p => (ρ p).isLt) hPm
        exact r3MainS_hl (E := brE (wordLength n x.bits) (brMi x) ρ) ρ (fun _ => rfl)
          br_tlay hEA hA_ub hES hn100 hwl hbig' hEnv
          (r3DpaN x) haB ht_lt_b m' a0 a1 an a5 aa (by rw [ap, mp]))
      (fun hsm m' a0 a1 an a5 aa _ => by
        have hsm' : 25 * x.bits < 12 * n := by
          have := (r3_dp_big_iff x (by omega)).not.mp hsm; omega
        obtain ⟨v, hv, hl⟩ := r3_dk_hl n x hn100 hsm' ρ m' a0 a1 an a5 aa
        have e : v = decide x.yes := by
          cases v
          · simp only [Bool.false_eq_true, false_iff] at hv; simp [hv]
          · simp only [true_iff] at hv; simp [hv]
        rw [← e]; exact hl)
    have hEq : (if 2 ^ ((12 * n + 24) / 25 - 1) ≤ mxL (r3DpaN x) x.t n then
        (runP (r3FullRun (w := wordLength n x.bits) (n := n) (r3DpaN x) x.t) ρ 0).1 else decide x.yes) =
        (runP (r3SplitProg n x) ρ 0).1 := by
      unfold r3SplitProg
      by_cases hbig : 12 * n ≤ 25 * x.bits
      · simp [hbig, (r3_dp_big_iff x (by omega)).mpr hbig]
      · have hneg : ¬ (2 ^ ((12 * n + 24) / 25 - 1) ≤ mxL (r3DpaN x) x.t n) :=
          fun h => hbig ((r3_dp_big_iff x (by omega)).mp h)
        simp [hbig, hneg, runP_ret]
    rw [hEq] at hspl; exact hspl
  · unfold r3SplitProg
    by_cases hbig : 12 * n ≤ 25 * x.bits
    · simp only [hbig, ↓reduceIte]
      have hmax : x.maxValue < 2 ^ x.bits := Nat.lt_log2_self
      have haB : ∀ i : Fin n, r3DpaN x i < 2 ^ x.bits := fun i => by
        simp only [r3DpaN, i.isLt, ↓reduceDIte]
        exact lt_of_le_of_lt ((br_foldl_max _ _).2 _ (List.mem_ofFn.mpr ⟨i, rfl⟩)) hmax
      have ht_lt_b : x.t < 2 ^ x.bits := lt_of_le_of_lt (br_foldl_max _ _).1 hmax
      have h1 := hN1 n (le_trans hj1 hn) hb (r3DpaN x) x.t haB ht_lt_b
      have e : wrongInd (fun i : Fin n => ((r3DpaN x i : ℕ) : ℤ)) (x.t : ℤ) =
          fun v => if (v = true ↔ x.yes) then 0 else 1 := funext (r3_dp_wrong x)
      rw [e] at h1; exact h1
    · simp only [hbig, ↓reduceIte, E_ret]; simp
  · have hR : (0 : ℝ) ≤ r3AC := by unfold r3AC; norm_num
    have h1 : r3TmN (fun n => D * (n + 1)) r3AC :=
      r3TmN_mul_le _ (r3TmN_c D) (r3TmN_add_le 0 r3TmN_id (r3TmN_c 1) le_rfl le_rfl) (by linarith)
    have h2 : r3TmN (fun n => if n < 2 ^ (100 * j) then r3TmFB n else r3SplitCost n) r3AC :=
      r3TmN_mono_ev (by
        filter_upwards [eventually_ge_atTop (2 ^ (100 * j))] with n hn
        have hnot : ¬ n < 2 ^ (100 * j) := by omega
        simp only [hnot, ↓reduceIte, le_rfl]) r3TmN_splitCost
    exact r3_bigO_of (r3TmN_add_le _ h1 h2 le_rfl le_rfl) r3AC_lt

end SS.Fast.Impl.HL

import Submission.Statement
import Submission.Fast.Numbers.Asym
import Submission.Fast.Liu5.BoundsR3
import Submission.Fast.HL.HsTop
import Submission.Fast.HL.Liu5Dec
import Submission.Fast.HL.Liu5Mitm

/-!
# LM08-R3 Parameters, Word-Size Bounds, `HsEnv` Construction, and Time Rates (`24119 / 50000 = 0.48238`)

Self-contained numerics module for the modular `LM08-R3` (`0.48238`) assembly combining:
- Pillar A (`Harmonic/*`, `HL/Hs*`): Harmonic Sketch Estimator (`hsEstProg`, `hsChkC`) with
  `F_hs n = 11*n/5`, `Qmod n = 2^(4*(log2 n + 1))`, `LmR3 n = 4823796*n/10000000`, `TRecR3 n = 3*n`,
  and single-target error `U_hs n = 2^(-1e-8 n)`.
- Pillar B (`Liu5/*`, `HL/Liu5*`): Liu §5 Oriented Join + Factored Decision (`cfgR3`:
  `m = 31909*n/100000`, `L0 = 52325745*n/100000000 + 1`, `capR3 n = 2^(4823794*n/10000000 + 1)`,
  high-deficiency MITM threshold `l5CapMitm n = 2^(m - 18*n/1000)`).
- Dispatcher split `12 * n ≤ 25 * x.bits` (`0.48 < 0.48238` for DP, `w ≥ 5.92 * n + 7` for main).
-/

open Filter Topology Finset BigOSpeedrun.SubsetSum
open SS.Prob SS.Prob.Prog SS.Fast SS.Fast.Det SS.Fast.Liu5 SS.Fast.Harmonic
open SS.Fast.Impl SS.Fast.Impl.HL

namespace SS.Fast.Numbers

/-! ## 1. Parameter Definitions for `LM08-R3` -/

def r3Nv (n : ℕ) : ℕ := 30 * n
def r3Lv (n : ℕ) : ℕ := Nat.log2 (30 * n) + 1
def r3Kv (n : ℕ) : ℕ := n
def r3L0 (n : ℕ) : ℕ := Liu5.L0R3 n
def r3k0 (n : ℕ) : ℕ := Harmonic.k0R3 n
def r3K0 (n : ℕ) : ℕ := n ^ 2
def r3R0 (n : ℕ) : ℕ := 2 ^ ((r3L0 n + r3k0 n) / 2 + 1)
def r3Rm (n : ℕ) : ℕ := 2 ^ ((LmR3 n + kmR3 n) / 2 + 1)
def r3LogCapN (n : ℕ) : ℕ := 4823794 * n / 10000000 + 2
def r3LogExtN (n : ℕ) : ℕ := mBlock cfgR3 n + (n - 3 * mBlock cfgR3 n) + 1
def r3CapMitm (n : ℕ) : ℕ := l5CapMitm n
def r3ErB (n b : ℕ) : ℕ := n / 1000 + b + Nat.log2 n + 5

theorem r3L0_eq_harm (n : ℕ) : r3L0 n = Harmonic.L0R3 n := rfl
theorem r3L0_eq_liu5 (n : ℕ) : r3L0 n = Liu5.L0R3 n := rfl

/-! ## 2. Basic Power & Bit-Width Helpers -/

theorem r3_pw {x e w : ℕ} (h : x ≤ 2 ^ e) (he : e < w) : x < 2 ^ w :=
  lt_of_le_of_lt h (Nat.pow_lt_pow_right (by norm_num) he)
theorem r3_pw2 {x e w : ℕ} (h : x ≤ 2 ^ e) (he : e + 2 < w) : x < 2 ^ (w - 2) := r3_pw h (by omega)
theorem r3_pwA {A x e w : ℕ} (hA : A ≤ 2 ^ 12) (h : x ≤ 2 ^ e) (he : e + 13 ≤ w) : A * x ≤ 2 ^ (w - 1) := by
  calc A * x ≤ 2 ^ 12 * 2 ^ e := Nat.mul_le_mul hA h
    _ = 2 ^ (12 + e) := by rw [pow_add]
    _ ≤ 2 ^ (w - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
theorem r3_mul {x y a b : ℕ} (hx : x ≤ 2 ^ a) (hy : y ≤ 2 ^ b) : x * y ≤ 2 ^ (a + b) := by
  rw [pow_add]; exact Nat.mul_le_mul hx hy
theorem r3_add {x y a : ℕ} (hx : x ≤ 2 ^ a) (hy : y ≤ 2 ^ a) : x + y ≤ 2 ^ (a + 1) := by rw [pow_succ]; omega
theorem r3_succ {x a : ℕ} (hx : x ≤ 2 ^ a) : x + 1 ≤ 2 ^ (a + 1) := r3_add hx Nat.one_le_two_pow
theorem r3_mono {x a b : ℕ} (hx : x ≤ 2 ^ a) (h : a ≤ b) : x ≤ 2 ^ b :=
  le_trans hx (Nat.pow_le_pow_right (by norm_num) h)

theorem r3_wl (n b : ℕ) (hn : 1 ≤ n) : 4 * n + 4 * b + 7 ≤ wordLength n b := by
  unfold wordLength
  have h80 : 2 ^ 6 ≤ (n + 2) ^ 4 - 1 := by
    have : 3 ^ 4 ≤ (n + 2) ^ 4 := Nat.pow_le_pow_left (by omega) 4
    norm_num at this ⊢; omega
  have := (Nat.le_log2 (by omega)).mpr h80; omega

theorem r3_bitsFor_le {c k : ℕ} (hk : 1 ≤ k) (h : c ≤ 2 ^ k) : bitsFor c ≤ k := by
  unfold bitsFor
  rcases Nat.eq_zero_or_pos (c - 1) with h0 | h0
  · rw [h0]; simp [Nat.log2]; omega
  · have : (c - 1).log2 < k := (Nat.log2_lt (by omega)).mpr (by omega)
    omega

theorem r3_log2_small (n : ℕ) (hn : 2 ^ 20 ≤ n) : Nat.log2 n + 10 ≤ n / 20000 := by
  have h : 20000 * (Nat.log2 n + 10) ≤ n := by
    have hlg : 2 ^ Nat.log2 n ≤ n := Nat.log2_self_le (by omega)
    have h20 : 20 ≤ Nat.log2 n := (Nat.le_log2 (by omega)).mpr hn
    have hlin : ∀ k, 20 ≤ k → 20000 * (k + 10) ≤ 2 ^ k := by
      intro k hk
      induction k, hk using Nat.le_induction with
      | base => norm_num
      | succ k hk ih => rw [pow_succ]; omega
    exact (hlin _ h20).trans hlg
  omega

theorem r3_logn (n : ℕ) (hn : 2 ^ 100 ≤ n) : Nat.log2 n + 20 ≤ n / 2 ^ 20 := by
  have hlg : 2 ^ Nat.log2 n ≤ n := Nat.log2_self_le (by omega)
  have h100 : 100 ≤ Nat.log2 n := (Nat.le_log2 (by omega)).mpr hn
  have hlin : ∀ k, 100 ≤ k → 2 ^ 20 * (k + 20) ≤ 2 ^ k := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => norm_num
    | succ k hk ih => rw [pow_succ]; omega
  have := (hlin _ h100).trans hlg
  omega

theorem r3_hNL (n : ℕ) : r3Nv n + 1 ≤ 2 ^ r3Lv n := by
  unfold r3Nv r3Lv; have := @Nat.lt_log2_self (30 * n); omega

theorem r3_hL2 (n : ℕ) (hn : n ≠ 0) : 2 ^ r3Lv n ≤ 2 * (r3Nv n + 1) := by
  unfold r3Nv r3Lv; rw [pow_succ]; have := Nat.log2_self_le (show 30 * n ≠ 0 by omega); omega

theorem r3_hk0 (n : ℕ) (hn : 2 ^ 20 ≤ n) : 2 * (r3L0 n + r3k0 n) ≤ 2 ^ r3k0 n := by
  have h1 : n < 2 ^ (Nat.log2 n + 1) := Nat.lt_log2_self
  have h2 : 2 ^ r3k0 n = 8 * 2 ^ (Nat.log2 n + 1) := by
    unfold r3k0 k0R3; rw [show Nat.log2 n + 4 = (Nat.log2 n + 1) + 3 by omega, pow_add]; ring
  have h3 := r3_log2_small n hn
  rw [h2]; unfold r3L0 Liu5.L0R3 r3k0 k0R3; omega

theorem r3_hw0 (n : ℕ) (hn : 2 ^ 20 ≤ n) (w : ℕ) (hw : 4 * n ≤ w) : r3L0 n + r3k0 n ≤ w := by
  have := r3_log2_small n hn; unfold r3L0 Liu5.L0R3 r3k0 k0R3; omega

theorem r3_hLw (n : ℕ) (hn : 2 ^ 20 ≤ n) (w : ℕ) (hw : 4 * n ≤ w) : r3Lv n ≤ w := by
  unfold r3Lv
  have h1 : n < 2 ^ (Nat.log2 n + 1) := Nat.lt_log2_self
  have h2 : Nat.log2 (30 * n) < Nat.log2 n + 6 :=
    (Nat.log2_lt (by omega)).mpr (by rw [show Nat.log2 n + 6 = Nat.log2 n + 1 + 5 by ring, pow_add]; omega)
  have := r3_log2_small n hn; omega

theorem r3_hwP (n : ℕ) (hn : 2 ^ 20 ≤ n) (w : ℕ) (hw : 4 * n ≤ w) :
    ∀ P ∈ primeSet (r3L0 n) (r3k0 n), bitsFor P ≤ w := fun P hP => by
  have hb := r3_bitsFor_le (by unfold r3L0 Liu5.L0R3; omega) (mem_primeSet hP).2.2
  have := r3_log2_small n hn; unfold r3L0 Liu5.L0R3 r3k0 k0R3 at hb; omega

theorem r3_hwn (n : ℕ) (hn : 1 ≤ n) (w : ℕ) (hw : 4 * n ≤ w) : ∀ c, c ≤ n → bitsFor c ≤ w := fun c hc => by
  have := r3_bitsFor_le hn (le_trans hc Nat.lt_two_pow_self.le); omega

theorem r3_P_le (n : ℕ) (hn : 2 ^ 20 ≤ n) {P : ℕ} (hP : P ∈ primeSet (r3L0 n) (r3k0 n)) :
    P ≤ 2 ^ (5234 * n / 10000) := by
  refine r3_mono (mem_primeSet hP).2.2 ?_
  have := r3_log2_small n hn; unfold r3L0 Liu5.L0R3 r3k0 k0R3; omega

theorem r3_bf {n : ℕ} (hn : 2 ≤ n) (b : ℕ) {w A : ℕ} (hw : 4 * n + 4 * b + 7 ≤ w) (hA : A ≤ 2 ^ 12)
    (a : ℕ → ℕ) (ha : ∀ i < n, a i < 2 ^ b) (t : ℕ) (ht : t < 2 ^ b) :
    1 ≤ w ∧ n < w ∧ A * n ≤ 2 ^ (w - 1) ∧ t < 2 ^ w ∧ ∑ i ∈ range n, a i < 2 ^ w := by
  have hnn : n ≤ 2 ^ n := Nat.lt_two_pow_self.le
  have hs : ∑ i ∈ range n, a i ≤ n * 2 ^ b := by
    calc ∑ i ∈ range n, a i ≤ ∑ _i ∈ range n, 2 ^ b := sum_le_sum fun i hi => (ha i (mem_range.mp hi)).le
      _ = n * 2 ^ b := by simp
  refine ⟨by omega, by omega, r3_pwA hA hnn (by omega),
    lt_of_lt_of_le ht (Nat.pow_le_pow_right (by norm_num) (by omega)),
    r3_pw (le_trans hs (r3_mul hnn le_rfl)) (by omega)⟩

/-! ## 3. Unconditional Quantized Weight Bounds (`wJ_tot`, `zOneF`) -/

/-- Unconditional bound `2 * wJ_tot F n ≤ 2 ^ F` for ALL `F, n`. -/
theorem two_mul_wJ_tot_le (F n : ℕ) : 2 * wJ_tot F n ≤ 2 ^ F := by
  have h1 : 2 * ∑' j : ℕ, |rHs (j + 1)| = 1 := by
    have h := two_mul_tsum_abs_rSeq (a := αR3 / 2) (by unfold αR3; norm_num) (by unfold αR3; norm_num)
    simpa only [rHs, show (αR3 / 2) / 2 = αR3 / 4 by ring] using h
  have hs : Summable (fun j : ℕ => |rHs (j + 1)|) :=
    ((summable_nat_add_iff 1).mpr (summable_rSeq (b := αR3 / 4) (by unfold αR3; norm_num) (by unfold αR3; norm_num))).abs
  have hIcc : ∑ j ∈ Icc 1 n, |rSeq (αR3 / 4) j| = ∑ j ∈ range n, |rHs (j + 1)| := by
    induction n with
    | zero => simp
    | succ k ih =>
      have h1 : Icc 1 (k + 1) = insert (k + 1) (Icc 1 k) := by ext x; simp; omega
      rw [h1, Finset.sum_insert (by simp), ih, Finset.sum_range_succ, add_comm]; rfl
  have hsum_le : ∑ j ∈ range n, |rHs (j + 1)| ≤ 1 / 2 := by
    have := hs.sum_le_tsum (range n) (fun _ _ => abs_nonneg _); linarith
  have hwR : (wJ_tot F n : ℝ) ≤ (2 : ℝ) ^ F * (1 / 2) := by
    unfold wJ_tot; rw [Nat.cast_sum]
    calc ∑ j ∈ Icc 1 n, (wJ F j : ℝ)
        ≤ ∑ j ∈ Icc 1 n, ((2 : ℝ) ^ F * |rSeq (αR3 / 4) j|) :=
          sum_le_sum fun j hj => by linarith [(wJ_err F j (mem_Icc.mp hj).1).1]
      _ = (2 : ℝ) ^ F * ∑ j ∈ Icc 1 n, |rSeq (αR3 / 4) j| := (mul_sum _ _ _).symm
      _ ≤ (2 : ℝ) ^ F * (1 / 2) := mul_le_mul_of_nonneg_left (hIcc ▸ hsum_le) (by positivity)
  have h2R : ((2 * wJ_tot F n : ℕ) : ℝ) ≤ ((2 ^ F : ℕ) : ℝ) := by push_cast; linarith
  exact_mod_cast h2R

/-- Unconditional bound `zOneF F n ≤ 2 * 2 ^ F` for ALL `F, n`. -/
theorem zOneF_le_two (F n : ℕ) : zOneF F n ≤ 2 * 2 ^ F := by
  have hW := two_mul_wJ_tot_le F n
  have hsum : (List.range n).foldl (fun acc j0 => acc + (wJ F (j0 + 1)) ^ 2 / 2 ^ F) 0 ≤ wJ_tot F n := by
    have hgen : ∀ m, (List.range m).foldl (fun acc j0 => acc + (wJ F (j0 + 1)) ^ 2 / 2 ^ F) 0 ≤ wJPref F m := by
      intro m; induction m with
      | zero => simp [wJPref]
      | succ k ih =>
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, wJPref]
        have hsq : (wJ F (k + 1)) ^ 2 / 2 ^ F ≤ wJ F (k + 1) := by
          rw [sq]; exact Nat.div_le_of_le_mul (Nat.mul_le_mul_right _ (wJ_le_two_pow F (k + 1)))
        omega
    exact (hgen n).trans (le_of_eq (wJPref_eq_wJ_tot F n))
  unfold zOneF; dsimp only
  have hdiv : (2 * epsDen n ^ 2 * (List.range n).foldl (fun acc j0 => acc + (wJ F (j0 + 1)) ^ 2 / 2 ^ F) 0) /
      (epsDen n + 1) ^ 2 ≤ 2 ^ F := by
    refine Nat.div_le_of_le_mul ?_
    have h1 : epsDen n ^ 2 ≤ (epsDen n + 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    have h2 : 2 * (List.range n).foldl (fun acc j0 => acc + (wJ F (j0 + 1)) ^ 2 / 2 ^ F) 0 ≤ 2 ^ F := by omega
    calc 2 * epsDen n ^ 2 * (List.range n).foldl (fun acc j0 => acc + (wJ F (j0 + 1)) ^ 2 / 2 ^ F) 0
        = epsDen n ^ 2 * (2 * (List.range n).foldl (fun acc j0 => acc + (wJ F (j0 + 1)) ^ 2 / 2 ^ F) 0) := by ring
      _ ≤ (epsDen n + 1) ^ 2 * 2 ^ F := Nat.mul_le_mul h1 h2
  omega

/-! ## 4. Bit Budget `r3ErB` & Low-Deficiency Total Error `≤ 1 / 3` -/

theorem r3_erB_spec {n b : ℕ} (hn : 2 ^ 100 ≤ n) (hb : b ≤ 2 ^ (n / 2 ^ 23))
    (aN : ℕ → ℕ) (t : ℕ) (ha : ∀ i : Fin n, aN i < 2 ^ b) (ht : t < 2 ^ b) :
    (r3ErB n b : ℝ) ≤ BmaxR3 n ∧
    ∀ (u : Fin n → Fin (r3Nv n + 1)) (j : ℕ), j ≤ n * r3Nv n →
      2 * (∑ i : Fin n, |cOf (r3Nv n) (fun k : Fin n => (aN k : ℤ)) u i|) +
        |tOf n (r3Nv n) (t : ℤ) j| < (2 : ℤ) ^ r3ErB n b := by
  have hlog := r3_logn n hn
  have hNv : n * r3Nv n + 1 ≤ 2 ^ (n / 1000) := by
    unfold r3Nv
    have hn2 : n ≤ 2 ^ (Nat.log2 n + 1) := Nat.lt_log2_self.le
    have h30 : n * (30 * n) + 1 ≤ 32 * (n * n) := by nlinarith
    have h1 : n * (30 * n) + 1 ≤ 2 ^ (2 * Nat.log2 n + 7) := by
      calc n * (30 * n) + 1 ≤ 32 * (n * n) := h30
        _ ≤ 32 * (2 ^ (Nat.log2 n + 1) * 2 ^ (Nat.log2 n + 1)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul hn2 hn2)
        _ = 2 ^ (2 * Nat.log2 n + 7) := by
          rw [← pow_add, show (32 : ℕ) = 2 ^ 5 by norm_num, ← pow_add]; congr 1; omega
    exact r3_mono h1 (by omega)
  constructor
  · unfold BmaxR3 r3ErB
    have h1 : n / 1000 + b + Nat.log2 n + 5 ≤ 2 * n * 2 ^ (n / 2 ^ 23) := by
      have hY : 1 ≤ 2 ^ (n / 2 ^ 23) := Nat.one_le_two_pow
      have h5 : n ≤ n * 2 ^ (n / 2 ^ 23) := Nat.le_mul_of_pos_right _ hY
      have h6 : 2 ^ (n / 2 ^ 23) ≤ n * 2 ^ (n / 2 ^ 23) := Nat.le_mul_of_pos_left _ (by omega)
      have h7 : 2 * n * 2 ^ (n / 2 ^ 23) = n * 2 ^ (n / 2 ^ 23) + n * 2 ^ (n / 2 ^ 23) := by ring
      norm_num at hlog; omega
    have h1' : ((n / 1000 + b + Nat.log2 n + 5 : ℕ) : ℝ) ≤ 2 * n * ((2 ^ (n / 2 ^ 23) : ℕ) : ℝ) := by exact_mod_cast h1
    have h2 : ((2 ^ (n / 2 ^ 23) : ℕ) : ℝ) ≤ (2 : ℝ) ^ ((1 / 2 ^ 23 : ℝ) * (n : ℝ)) := by
      push_cast; rw [← Real.rpow_natCast]
      refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
      have : ((n / 2 ^ 23 : ℕ) : ℝ) ≤ (n : ℝ) / ((2 ^ 23 : ℕ) : ℝ) := Nat.cast_div_le
      have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      norm_num at *; linarith
    calc ((n / 1000 + b + Nat.log2 n + 5 : ℕ) : ℝ) ≤ 2 * n * ((2 ^ (n / 2 ^ 23) : ℕ) : ℝ) := h1'
      _ ≤ 2 * n * (2 : ℝ) ^ ((1 / 2 ^ 23 : ℝ) * (n : ℝ)) := by gcongr
      _ ≤ 32 * n * (2 : ℝ) ^ ((1 / 2 ^ 23 : ℝ) * (n : ℝ)) := by
          have : (0 : ℝ) ≤ (2 : ℝ) ^ ((1 / 2 ^ 23 : ℝ) * (n : ℝ)) := by positivity
          have : (0 : ℝ) ≤ n := Nat.cast_nonneg n; nlinarith
  · intro u j hj
    set C : ℕ := (n * r3Nv n + 1) * 2 ^ b
    have hc : ∀ i : Fin n, |cOf (r3Nv n) (fun k : Fin n => (aN k : ℤ)) u i| ≤ (C : ℤ) := fun i => by
      unfold cOf Cw; dsimp only
      rw [abs_of_nonneg (by positivity)]
      have hai : (aN i : ℤ) + 1 ≤ (2 : ℤ) ^ b := by exact_mod_cast ha i
      have hui : ((u i).val : ℤ) ≤ n * r3Nv n := by
        have := (u i).isLt; have : (u i).val ≤ n * r3Nv n := by
          have : r3Nv n ≤ n * r3Nv n := Nat.le_mul_of_pos_left _ (by omega); omega
        exact_mod_cast this
      push_cast [C]; nlinarith
    have ht' : |tOf n (r3Nv n) (t : ℤ) j| ≤ (C : ℤ) := by
      unfold tOf Cw
      rw [abs_of_nonneg (by positivity)]
      have hti : (t : ℤ) + 1 ≤ (2 : ℤ) ^ b := by exact_mod_cast ht
      have hji : (j : ℤ) ≤ n * r3Nv n := by exact_mod_cast hj
      push_cast [C]; nlinarith
    have hsum : ∑ i : Fin n, |cOf (r3Nv n) (fun k : Fin n => (aN k : ℤ)) u i| ≤ n * (C : ℤ) :=
      (sum_le_sum fun i _ => hc i).trans (by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul])
    have hCw : C ≤ 2 ^ (n / 1000 + b) := r3_mul hNv le_rfl
    have h1 : (2 * n + 1) * C < 2 ^ r3ErB n b := by
      have hlg : n ≤ 2 ^ (Nat.log2 n + 1) := Nat.lt_log2_self.le
      have h2n : 2 * n + 1 ≤ 2 ^ (Nat.log2 n + 4) := by rw [pow_add]; omega
      calc (2 * n + 1) * C ≤ 2 ^ (Nat.log2 n + 4) * 2 ^ (n / 1000 + b) := Nat.mul_le_mul h2n hCw
        _ = 2 ^ (Nat.log2 n + 4 + (n / 1000 + b)) := (pow_add _ _ _).symm
        _ < 2 ^ r3ErB n b := Nat.pow_lt_pow_right (by norm_num) (by unfold r3ErB; omega)
    have h2 : ((2 * n + 1 : ℕ) : ℤ) * (C : ℤ) < (2 : ℤ) ^ r3ErB n b := by exact_mod_cast h1
    push_cast at h2; nlinarith

theorem r3_exp_neg_le_two (y : ℝ) (hy : 0 ≤ y) : Real.exp (-y) ≤ (2 : ℝ) ^ (-y) := by
  rw [Real.rpow_def_of_pos (by norm_num)]
  apply Real.exp_le_exp.mpr
  have : Real.log 2 < 1 := by
    have := Real.log_lt_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num) (by norm_num); linarith
  nlinarith [Real.log_pos (show (1 : ℝ) < 2 by norm_num)]

theorem r3_rho_pow_le (L k K : ℕ) (hL : 2 ≤ L) (hk : 2 * (L + k) ≤ 2 ^ k) :
    ((2 ^ (L + k) - (primeSet L k).card : ℝ) / 2 ^ (L + k)) ^ K ≤ Real.exp (-(K * (1 / (2 * (2 : ℝ) ^ k)))) := by
  set c := ((primeSet L k).card : ℝ)
  have hc := card_primeSet L k (by omega) hk
  have hcR : (2 : ℝ) ^ L - 2 ≤ c := by
    have : ((2 ^ L : ℕ) : ℝ) ≤ ((primeSet L k).card + 2 : ℕ) := by exact_mod_cast hc
    push_cast at this; linarith
  have hcU : c ≤ 2 ^ (L + k) := by
    have hsub : primeSet L k ⊆ Finset.Ioc (2 ^ L) (2 ^ (L + k)) := fun p hp =>
      mem_Ioc.mpr ⟨(mem_primeSet hp).2.1, (mem_primeSet hp).2.2⟩
    have h1 := card_le_card hsub
    rw [Nat.card_Ioc] at h1
    have h2 := h1.trans (Nat.sub_le _ _)
    simp only [c]; exact_mod_cast h2
  have h4 : (4 : ℝ) ≤ 2 ^ L := by have : (2 : ℝ) ^ 2 ≤ 2 ^ L := pow_le_pow_right₀ (by norm_num) hL; linarith
  have hT : (0 : ℝ) < 2 ^ (L + k) := by positivity
  have hTe : (2 : ℝ) ^ (L + k) = 2 ^ L * 2 ^ k := pow_add _ _ _
  set z := 1 / (2 * (2 : ℝ) ^ k) with hz
  have hz0 : 0 ≤ z := by positivity
  have hz1 : z ≤ 1 := by rw [hz, div_le_one (by positivity)]; have : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num); linarith
  have hρ : (2 ^ (L + k) - c) / 2 ^ (L + k) ≤ 1 - z := by rw [div_le_iff₀ hT, hz, hTe]; field_simp; nlinarith
  have hρ0 : 0 ≤ (2 ^ (L + k) - c) / 2 ^ (L + k) := div_nonneg (by linarith) hT.le
  exact (pow_le_pow_left₀ hρ0 hρ K).trans (one_sub_pow_le_exp hz0 hz1 K)

theorem r3_low_total : ∀ᶠ n : ℕ in atTop,
    (1 - (1 - (1 / 2 : ℝ) ^ r3Kv n) ^ n) + n / ((r3Nv n : ℝ) + 1) +
      ((2 ^ (r3L0 n + r3k0 n) - (primeSet (r3L0 n) (r3k0 n)).card : ℝ) / 2 ^ (r3L0 n + r3k0 n)) ^ r3K0 n +
      ((n * r3Nv n + 1 : ℕ) : ℝ) * (U_hs n + UES_R3 n) ≤ 1 / 3 := by
  have sIso : Small (fun n => 1 - (1 - (1 / 2 : ℝ) ^ n) ^ n) :=
    small_of_le 1 1 (r := 1 / 2) (by norm_num) (by norm_num) (Eventually.of_forall fun n => by
      simpa using one_sub_one_sub_pow_le (x := (1 / 2 : ℝ) ^ n) (by positivity) (pow_le_one₀ (by norm_num) (by norm_num)) n)
  have sPr : Small (fun n => ((2 ^ (r3L0 n + r3k0 n) - (primeSet (r3L0 n) (r3k0 n)).card : ℝ) /
      2 ^ (r3L0 n + r3k0 n)) ^ r3K0 n) := by
    refine small_exp 1 0 (c := 1 / 32) (by norm_num) ?_
    filter_upwards [eventually_ge_atTop (2 ^ 20)] with n hn
    have hL2 : 2 ≤ r3L0 n := by unfold r3L0 Liu5.L0R3; omega
    have h := r3_rho_pow_le _ _ (r3K0 n) hL2 (r3_hk0 n hn)
    have hk : (2 : ℝ) ^ r3k0 n ≤ 16 * n := by
      have : 2 ^ r3k0 n = 16 * 2 ^ Nat.log2 n := by unfold r3k0 k0R3; rw [pow_add]; ring
      have hle : 2 ^ Nat.log2 n ≤ n := Nat.log2_self_le (by omega)
      have : ((2 ^ r3k0 n : ℕ) : ℝ) ≤ 16 * (n : ℝ) := by exact_mod_cast (by omega : 2 ^ r3k0 n ≤ 16 * n)
      simpa using this
    have hnR : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
    have hKz : (n : ℝ) / 32 ≤ (r3K0 n : ℝ) * (1 / (2 * (2 : ℝ) ^ r3k0 n)) := by
      unfold r3K0; push_cast; rw [mul_one_div, le_div_iff₀ (by positivity)]; nlinarith
    have h2a : Real.exp (-((r3K0 n : ℝ) * (1 / (2 * (2 : ℝ) ^ r3k0 n)))) ≤ Real.exp (-((n : ℝ) / 32)) :=
      Real.exp_le_exp.mpr (by linarith)
    have h2b : Real.exp (-((n : ℝ) / 32)) ≤ (2 : ℝ) ^ (-(1 / 32 * (n : ℝ))) := by
      have := r3_exp_neg_le_two ((n : ℝ) / 32) (by positivity)
      rwa [show -((n : ℝ) / 32) = -(1 / 32 * (n : ℝ)) by ring] at this ⊢
    simpa using h.trans (h2a.trans h2b)
  have sHs : Small (fun n => ((30 * n ^ 2 + 1 : ℕ) : ℝ) * U_hs n) :=
    small_exp 31 2 (c := 1 / 100000000) (by norm_num) (by
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
      have hle : ((30 * n ^ 2 + 1 : ℕ) : ℝ) ≤ 31 * (n : ℝ) ^ 2 := by push_cast; nlinarith
      unfold U_hs; rw [show -(1 / 100000000 * (n : ℝ)) = -(1 / 100000000 : ℝ) * (n : ℝ) by ring]
      exact mul_le_mul_of_nonneg_right hle (by positivity))
  have sChk : Small (fun n => ((n * r3Nv n + 1 : ℕ) : ℝ) * (U_hs n + UES_R3 n)) := by
    refine (sHs.add small_UES_R3).mono ?_
    filter_upwards with n
    unfold r3Nv
    have h30 : ((n * (30 * n) + 1 : ℕ) : ℝ) = ((30 * n ^ 2 + 1 : ℕ) : ℝ) := by push_cast; ring
    rw [h30, mul_add]
  have hs := ((sIso.add sPr).add sChk).eventually_le (show (0 : ℝ) < 1 / 4 by norm_num)
  filter_upwards [hs] with n h
  unfold r3Kv
  have hN : (n : ℝ) / ((r3Nv n : ℝ) + 1) ≤ 1 / 30 := by
    unfold r3Nv; push_cast; rw [div_le_iff₀ (by positivity)]; linarith [show (0 : ℝ) ≤ n from Nat.cast_nonneg _]
  linarith

/-! ## 5. Static Pillar A Environment Bundle `r3_hsEnv_ev` -/

/-- Combined static conditions for `LM08-R3` Word-RAM execution (`R3Ini` + `HsTop` + `R3Top`). -/
structure R3EnvExtra (E : Env) (n P : ℕ) : Prop where
  hRsTop : 2 ^ n * n ^ 30 * 10000 ^ (sMaxR3 n + 1) + 137 ^ (sMaxR3 n + 1) < 2 ^ E.w
  hEps_w2 : 2 * (epsDen n * epsDen n) * 2 ^ F_hs n < 2 ^ E.w
  hN4000 : 4000 * (n + 2) * 2 ^ F_hs n < 2 ^ E.w
  h3Fn : 3 * F_hs n - n + 20 ≤ E.w
  hDCls_le : DClass n P ≤ n
  hRPh_le : RPhR3 P ≤ n

set_option maxHeartbeats 800000 in
/-- Eventually for all `n ≥ N_env`, every `b` with `12 * n ≤ 25 * b`, every machine env `E` with
`4 * n + 4 * b + 7 ≤ E.w` (`⇒ 5.92 n + 7 ≤ E.w`), `1 ≤ E.A ≤ 2^12`, and every prime
`P ∈ primeSet (r3L0 n) (r3k0 n)` satisfies both `HsEnv E n P (r3Rm n)` and `R3EnvExtra E n P`. -/
theorem r3_hsEnv_ev :
    ∃ N_env, 2 ^ 100 ≤ N_env ∧
      ∀ n ≥ N_env, ∀ (b : ℕ) (E : Env) (P : ℕ),
        12 * n ≤ 25 * b → 4 * n + 4 * b + 7 ≤ E.w →
        1 ≤ E.A → E.A ≤ 2 ^ 12 → (∀ p, E.ρ p < 2 ^ E.w) →
        P ∈ primeSet (r3L0 n) (r3k0 n) →
        HsEnv E n P (r3Rm n) ∧ R3EnvExtra E n P := by
  have hSk_ev : ∀ᶠ n : ℕ in atTop, hsSkTotVal n ≤ 2 ^ (4724 * n / 10000) := by
    filter_upwards [sketch_sparse_eventually, eventually_ge_atTop (2 ^ 20)] with n hsp hn
    have hfl : sMaxR3 n = Nat.floor (dpR3 * (n : ℝ)) := sMaxR3_eq_floor n
    unfold hsSkTotVal; rw [hfl]
    have hpow : (2 : ℝ) ^ ((TR3 - 1 / 100) * (n : ℝ)) ≤ (2 : ℝ) ^ ((4724 * n / 10000 : ℕ) : ℝ) := by
      refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
      have hdiv : (4724 * (n : ℝ)) / 10000 - 1 ≤ ((4724 * n / 10000 : ℕ) : ℝ) := by
        have hlt := Nat.lt_div_mul_add (a := 4724 * n) (show 0 < 10000 by norm_num)
        have hR : ((4724 * n : ℕ) : ℝ) < ((4724 * n / 10000 : ℕ) : ℝ) * 10000 + 10000 := by exact_mod_cast hlt
        push_cast at hR; linarith
      have hnR : (2 ^ 20 : ℝ) ≤ n := by exact_mod_cast hn
      unfold TR3; linarith
    rw [Real.rpow_natCast] at hpow
    exact_mod_cast hsp.trans hpow
  obtain ⟨N0, hN0⟩ := eventually_atTop.mp
    ((hSk_ev.and (DClass_le_beta_eventually.and vFun_bounds_eventually)).and (eventually_ge_atTop (2 ^ 100)))
  refine ⟨max N0 (2 ^ 100), le_max_right _ _, fun n hn b E P hbig hw hA1 hA_ub hρw hPm => ?_⟩
  obtain ⟨⟨hSkTot, hDbeta, hvLo, hvHi⟩, hn100⟩ := hN0 n (le_trans (le_max_left _ _) hn)
  have hn20 : 2 ^ 20 ≤ n := le_trans (by norm_num) hn100
  have hlog := r3_logn n hn100
  have hlog2 := r3_log2_small n hn20
  have hnn : n ≤ 2 ^ n := Nat.lt_two_pow_self.le
  have hnlg : n ≤ 2 ^ (Nat.log2 n + 1) := Nat.lt_log2_self.le
  -- `w ≥ 5.92 n + 7` (`592 * n / 100 + 7 ≤ E.w`)
  have hw592 : 592 * n / 100 + 7 ≤ E.w := by omega
  have hpw : ∀ k, k ≤ 592 * n / 100 + 6 → 2 ^ k < 2 ^ E.w := fun k hk =>
    Nat.pow_lt_pow_right (by norm_num) (by omega)
  have hpw2 : ∀ k, k ≤ 592 * n / 100 + 4 → 2 ^ k < 2 ^ (E.w - 2) := fun k hk =>
    Nat.pow_lt_pow_right (by norm_num) (by omega)
  have hF_eq : F_hs n = 11 * n / 5 := rfl
  have hP2 : 2 ≤ P := (mem_primeSet hPm).1.two_le
  have hP_le : P ≤ 2 ^ (5234 * n / 10000) := r3_P_le n hn20 hPm
  have hLmKm_le : LmR3 n + kmR3 n ≤ 4825 * n / 10000 := by unfold LmR3 kmR3; omega
  have hκ_le : fftExpR3 n ≤ 4826 * n / 10000 := by unfold fftExpR3; omega
  have hqmax_le : P / 2 ^ LmR3 n ≤ 2 ^ (412 * n / 10000) := by
    have h1 : P / 2 ^ LmR3 n ≤ 2 ^ (5234 * n / 10000) / 2 ^ LmR3 n := Nat.div_le_div_right hP_le
    rw [Nat.pow_div (by unfold LmR3; omega) (by norm_num)] at h1
    exact r3_mono h1 (by unfold LmR3; omega)
  have hRPh_le : RPhR3 P ≤ 5235 * n / 10000 := by
    unfold RPhR3
    have h1 : Nat.log2 P ≤ 5234 * n / 10000 := by
      by_contra h; push Not at h
      have h2 := Nat.log2_self_le (show P ≠ 0 by omega)
      have h3 : 2 ^ (5234 * n / 10000 + 1) ≤ 2 ^ Nat.log2 P := Nat.pow_le_pow_right (by norm_num) h
      rw [pow_succ'] at h3
      have h4 : 0 < 2 ^ (5234 * n / 10000) := by positivity
      omega
    omega
  have hDCls_beta : (DClass n P : ℝ) ≤ βR3 * (n : ℝ) :=
    hDbeta P ((mem_primeSet hPm).2.2.trans (Nat.pow_le_pow_right (by norm_num) (by unfold r3L0 Liu5.L0R3 Harmonic.L0R3 r3k0 k0R3; omega)))
  have hDCls_le : DClass n P ≤ n / 20 := by
    have h1 : (DClass n P : ℝ) ≤ (n : ℝ) / 20 := hDCls_beta.trans (by unfold βR3; linarith [show (0 : ℝ) ≤ n from Nat.cast_nonneg n])
    have h2 : (DClass n P : ℝ) * 20 ≤ (n : ℝ) := by linarith
    have h3 : DClass n P * 20 ≤ n := by exact_mod_cast h2
    omega
  -- `n^k ≤ 2^(k * (log2 n + 1))`
  have hN_pow : ∀ k, n ^ k ≤ 2 ^ (k * (Nat.log2 n + 1)) := fun k => by
    rw [mul_comm, pow_mul]; exact Nat.pow_le_pow_left hnlg k
  have hEps_le : epsDen n ≤ 2 * n := by
    unfold epsDen
    have h1 : Nat.log2 n / 100 ≤ Nat.log2 n := Nat.div_le_self _ _
    have h2 : 2 ^ (Nat.log2 n / 100) ≤ 2 ^ Nat.log2 n := Nat.pow_le_pow_right (by norm_num) h1
    have h3 : 2 ^ Nat.log2 n ≤ n := Nat.log2_self_le (by omega)
    rw [pow_succ]; omega
  -- `ZpowF` bounds via `ZpowF_spec`
  have hF3 : 200 * n ^ 3 ≤ 2 ^ F_hs n := by
    have h1 : 200 * n ^ 3 ≤ 2 ^ (8 + 3 * (Nat.log2 n + 1)) := by
      rw [pow_add]; exact Nat.mul_le_mul (by norm_num) (hN_pow 3)
    exact r3_mono h1 (by omega)
  have hF2n : 80 * n ≤ 2 ^ (2 * F_hs n - 2 * n) := by
    have h1 : 80 * n ≤ 2 ^ (7 + (Nat.log2 n + 1)) := by
      rw [pow_add]; exact Nat.mul_le_mul (by norm_num) hnlg
    exact r3_mono h1 (by omega)
  have hZsp := ZpowF_spec (F := F_hs n) (n := n) (by omega) (by omega) hF3 hF2n
  have hZpow16 : 16 ≤ ZpowF (F_hs n) n := by
    have hZ1 : (1 : ℝ) ≤ (ZFun n) ^ n := one_le_pow₀ (by unfold ZFun; linarith [vFun_nonneg n])
    have h2_ge : (32 : ℝ) ≤ (2 : ℝ) ^ (2 * F_hs n - 2 * n) := by
      have : (2 : ℝ) ^ (5 : ℕ) ≤ (2 : ℝ) ^ (2 * F_hs n - 2 * n) := pow_le_pow_right₀ (by norm_num) (by omega)
      norm_num at this; exact this
    have hR : (16 : ℝ) ≤ (ZpowF (F_hs n) n : ℝ) := by nlinarith [hZsp.1]
    exact_mod_cast hR
  have hZpow_le : ZpowF (F_hs n) n ≤ 2 ^ (2 * F_hs n - n + 2) := by
    have hZ2 : ZFun n ≤ 2 := by unfold ZFun; unfold vHiR3 at hvHi; linarith
    have hZn : (ZFun n) ^ n ≤ (2 : ℝ) ^ n := pow_le_pow_left₀ (by unfold ZFun; linarith [vFun_nonneg n]) hZ2 n
    have hR : (ZpowF (F_hs n) n : ℝ) ≤ (2 : ℝ) ^ (2 * F_hs n - n + 2) := by
      have h1 : (11 / 10 : ℝ) * (2 : ℝ) ^ (2 * F_hs n - 2 * n) * (ZFun n) ^ n ≤
          4 * ((2 : ℝ) ^ (2 * F_hs n - 2 * n) * (2 : ℝ) ^ n) := by
        have h2p : (0 : ℝ) ≤ (2 : ℝ) ^ (2 * F_hs n - 2 * n) := by positivity
        nlinarith [mul_le_mul_of_nonneg_left hZn h2p]
      have h2 : (4 : ℝ) * ((2 : ℝ) ^ (2 * F_hs n - 2 * n) * (2 : ℝ) ^ n) = (2 : ℝ) ^ (2 * F_hs n - n + 2) := by
        rw [← pow_add, show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, ← pow_add]; congr 1; omega
      linarith [hZsp.2]
    exact_mod_cast hR
  -- `hsCandCap n` bound
  have hCand_le : hsCandCap n ≤ 2 ^ (4830 * n / 10000) := by
    unfold hsCandCap TRecR3 sMaxR3
    have h1 : 3 * n * (366 * n / 10000 + 1) ≤ 2 ^ (2 + 2 * (Nat.log2 n + 1)) := by
      have ha : 3 * n * (366 * n / 10000 + 1) ≤ 4 * (n * n) := by
        calc 3 * n * (366 * n / 10000 + 1) ≤ 3 * n * n := Nat.mul_le_mul_left _ (by omega)
          _ = 3 * (n * n) := by ring
          _ ≤ 4 * (n * n) := Nat.mul_le_mul_right _ (by omega)
      calc 3 * n * (366 * n / 10000 + 1) ≤ 4 * (n * n) := ha
        _ ≤ 2 ^ 2 * (2 ^ (Nat.log2 n + 1) * 2 ^ (Nat.log2 n + 1)) := Nat.mul_le_mul (by norm_num) (Nat.mul_le_mul hnlg hnlg)
        _ = 2 ^ (2 + 2 * (Nat.log2 n + 1)) := by rw [← pow_add, ← pow_add]; congr 1; ring
    exact r3_mono (r3_mul h1 (Nat.pow_le_pow_right (by norm_num) hLmKm_le)) (by omega)
  -- Clear unused real/filter hypotheses before constructing `HsEnv` & `R3EnvExtra`
  -- so `omega` never scans irrelevant terms.
  clear hSk_ev hN0 hDbeta hvLo hvHi hZsp hDCls_beta
  -- Local helper proof of `hsBktMagBound n P ≤ 2 ^ (F_hs n + 5140 * n / 10000)`
  have hBkt_proof : ∀ (_ : True), hsBktMagBound n P ≤ (2 : ℤ) ^ (F_hs n + 5140 * n / 10000) := fun _ => by
    unfold hsBktMagBound tayDegR3; dsimp only
    have hq1 : ((P / 2 ^ LmR3 n : ℕ) : ℤ) + 1 ≤ (2 : ℤ) ^ (412 * n / 10000 + 1) := by
      exact_mod_cast r3_succ hqmax_le
    have hBin : 8 * (((P / 2 ^ LmR3 n : ℕ) : ℤ) + 1) * (2 : ℤ) ^ F_hs n ≤ (2 : ℤ) ^ (F_hs n + 412 * n / 10000 + 4) := by
      have h1 : 8 * (((P / 2 ^ LmR3 n : ℕ) : ℤ) + 1) ≤ (2 : ℤ) ^ (412 * n / 10000 + 4) := by
        rw [show (412 * n / 10000 + 4 : ℕ) = 3 + (412 * n / 10000 + 1) by omega, pow_add,
          show (2 : ℤ) ^ 3 = 8 by norm_num]
        linarith only [hq1]
      calc 8 * (((P / 2 ^ LmR3 n : ℕ) : ℤ) + 1) * (2 : ℤ) ^ F_hs n
          ≤ (2 : ℤ) ^ (412 * n / 10000 + 4) * (2 : ℤ) ^ F_hs n := mul_le_mul_of_nonneg_right h1 (by positivity)
        _ = (2 : ℤ) ^ (F_hs n + 412 * n / 10000 + 4) := by rw [← pow_add]; congr 1; omega
    have h2n_le : ((2 * n : ℕ) : ℤ) ≤ (2 : ℤ) ^ (F_hs n + 412 * n / 10000 + 4) := by
      have : 2 * n ≤ 2 ^ (n + 1) := by rw [pow_succ']; omega
      exact_mod_cast r3_mono this (by omega)
    have hinner : 2 * (2 * (8 * (((P / 2 ^ LmR3 n : ℕ) : ℤ) + 1) * (2 : ℤ) ^ F_hs n) + ((2 * n : ℕ) : ℤ)) ≤
        (2 : ℤ) ^ (F_hs n + 412 * n / 10000 + 7) := by
      have hpow : (2 : ℤ) ^ (F_hs n + 412 * n / 10000 + 7) = 8 * (2 : ℤ) ^ (F_hs n + 412 * n / 10000 + 4) := by
        rw [show F_hs n + 412 * n / 10000 + 7 = (F_hs n + 412 * n / 10000 + 4) + 3 by omega, pow_add]; ring
      linarith only [hBin, h2n_le, hpow]
    have hRtotZ : (hsSkTotVal n : ℤ) ≤ (2 : ℤ) ^ (4724 * n / 10000) := by exact_mod_cast hSkTot
    have hS : (hsSkTotVal n : ℤ) * (2 * (2 * (8 * (((P / 2 ^ LmR3 n : ℕ) : ℤ) + 1) * (2 : ℤ) ^ F_hs n) + ((2 * n : ℕ) : ℤ))) ≤
        (2 : ℤ) ^ (F_hs n + 5136 * n / 10000 + 7) := by
      calc _ ≤ (2 : ℤ) ^ (4724 * n / 10000) * (2 : ℤ) ^ (F_hs n + 412 * n / 10000 + 7) :=
            mul_le_mul hRtotZ hinner (by positivity) (by positivity)
        _ = (2 : ℤ) ^ (4724 * n / 10000 + (F_hs n + 412 * n / 10000 + 7)) := (pow_add _ _ _).symm
        _ ≤ (2 : ℤ) ^ (F_hs n + 5136 * n / 10000 + 7) := pow_le_pow_right₀ (by norm_num) (by omega)
    have hκ_leZ : (4 * (2 : ℤ) ^ fftExpR3 n + 1) ≤ (2 : ℤ) ^ (F_hs n + 5136 * n / 10000 + 7) := by
      have h1 : 4 * 2 ^ fftExpR3 n + 1 ≤ 2 ^ (fftExpR3 n + 3) := by
        rw [pow_add]; have := Nat.one_le_two_pow (n := fftExpR3 n); omega
      exact_mod_cast r3_mono h1 (by omega)
    have hM2 : 2 * ((2 * n : ℕ) : ℤ) ≤ (2 : ℤ) ^ (Nat.log2 n + 3) := by
      have hNat : 4 * n ≤ 2 ^ (Nat.log2 n + 3) := by
        rw [show Nat.log2 n + 3 = 2 + (Nat.log2 n + 1) by omega, pow_add]; omega
      have hZ : ((4 * n : ℕ) : ℤ) ≤ (2 : ℤ) ^ (Nat.log2 n + 3) := by exact_mod_cast hNat
      push_cast at hZ ⊢; linarith only [hZ]
    have h2S : 2 * ((hsSkTotVal n : ℤ) * (2 * (2 * (8 * (((P / 2 ^ LmR3 n : ℕ) : ℤ) + 1) * (2 : ℤ) ^ F_hs n) + ((2 * n : ℕ) : ℤ)))) +
        4 * (2 : ℤ) ^ fftExpR3 n + 1 ≤ (2 : ℤ) ^ (F_hs n + 5136 * n / 10000 + 9) := by
      have hpow : (2 : ℤ) ^ (F_hs n + 5136 * n / 10000 + 9) = 4 * (2 : ℤ) ^ (F_hs n + 5136 * n / 10000 + 7) := by
        rw [show F_hs n + 5136 * n / 10000 + 9 = (F_hs n + 5136 * n / 10000 + 7) + 2 by omega, pow_add]; ring
      have hpos : (0 : ℤ) ≤ (2 : ℤ) ^ (F_hs n + 5136 * n / 10000 + 7) := by positivity
      linarith only [hS, hκ_leZ, hpow, hpos]
    calc _ ≤ (2 : ℤ) ^ (Nat.log2 n + 3) * (2 : ℤ) ^ (F_hs n + 5136 * n / 10000 + 9) :=
          mul_le_mul hM2 h2S (by positivity) (by positivity)
      _ = (2 : ℤ) ^ (Nat.log2 n + 3 + (F_hs n + 5136 * n / 10000 + 9)) := (pow_add _ _ _).symm
      _ ≤ (2 : ℤ) ^ (F_hs n + 5140 * n / 10000) := pow_le_pow_right₀ (by norm_num) (by omega)
  -- Construct `HsEnv` and `R3EnvExtra`!
  refine ⟨?_, ?_⟩
  · refine {
      hn := by omega
      hF16 := by omega
      h30F := by
        have h1 : 30 * F_hs n ≤ 2 ^ (Nat.log2 n + 8) := by
          have : 30 * F_hs n ≤ 128 * n := by omega
          calc 30 * F_hs n ≤ 128 * n := this
            _ ≤ 2 ^ 7 * 2 ^ (Nat.log2 n + 1) := Nat.mul_le_mul (by norm_num) hnlg
            _ = 2 ^ (Nat.log2 n + 8) := by rw [← pow_add]; congr 1; omega
        exact r3_mono h1 (by omega)
      h8n := r3_mono (r3_mul (show 8 ≤ 2 ^ 3 by norm_num) hnn) (by omega)
      hFn20 := by omega
      hw := by omega
      hnw := by omega
      hP2 := hP2
      hQdiv := Nat.pow_dvd_pow 2 (by omega)
      hκF := by omega
      h60κ := by
        have h1 : 60 * fftExpR3 n * fftExpR3 n ≤ 2 ^ (6 + 2 * (Nat.log2 n + 1)) := by
          have hκn : fftExpR3 n ≤ n := by omega
          have ha : 60 * fftExpR3 n * fftExpR3 n ≤ 64 * (n * n) := by
            calc 60 * fftExpR3 n * fftExpR3 n ≤ 60 * n * n := Nat.mul_le_mul (Nat.mul_le_mul_left 60 hκn) hκn
              _ = 60 * (n * n) := by ring
              _ ≤ 64 * (n * n) := Nat.mul_le_mul_right _ (by norm_num)
          calc 60 * fftExpR3 n * fftExpR3 n ≤ 64 * (n * n) := ha
            _ ≤ 2 ^ 6 * (2 ^ (Nat.log2 n + 1) * 2 ^ (Nat.log2 n + 1)) := Nat.mul_le_mul (by norm_num) (Nat.mul_le_mul hnlg hnlg)
            _ = 2 ^ (6 + 2 * (Nat.log2 n + 1)) := by rw [← pow_add, ← pow_add]; congr 1; ring
        exact r3_mono h1 (by omega)
      hWle := by have := two_mul_wJ_tot_le (F_hs n) n; omega
      hEps_le := hEps_le
      hZpow16 := hZpow16
      hZpow_w := r3_pw hZpow_le (by omega)
      hEps_err := by
        have h1 : 2 * P * (30 * F_hs n + 7) ≤ 2 ^ F_hs n := by
          have ha : 30 * F_hs n + 7 ≤ 2 ^ (Nat.log2 n + 8) := by
            have : 30 * F_hs n + 7 ≤ 128 * n := by omega
            calc 30 * F_hs n + 7 ≤ 128 * n := this
              _ ≤ 2 ^ 7 * 2 ^ (Nat.log2 n + 1) := Nat.mul_le_mul (by norm_num) hnlg
              _ = 2 ^ (Nat.log2 n + 8) := by rw [← pow_add]; congr 1; omega
          exact r3_mono (r3_mul (r3_mul (show 2 ≤ 2 ^ 1 by norm_num) hP_le) ha) (by omega)
        have h1R : 2 * (P : ℝ) * (30 * (F_hs n : ℝ) + 7) ≤ (2 : ℝ) ^ F_hs n := by exact_mod_cast h1
        have h2F : (0 : ℝ) < (2 : ℝ) ^ F_hs n := by positivity
        have hP0 : (0 : ℝ) < P := by exact_mod_cast (show 0 < P by omega)
        rw [← add_div, div_le_div_iff₀ h2F (by positivity)]; linarith only [h1R]
      hFNorm_err := by
        have h1 : 4 * n * n * (2 * n * (30 * F_hs n + 10 * n) + 4) ≤ 2 ^ F_hs n := by
          have h30F : 30 * F_hs n + 10 * n ≤ 80 * n := by omega
          have ha : 2 * n * (30 * F_hs n + 10 * n) + 4 ≤ 256 * (n * n) := by
            have h0 := Nat.mul_le_mul_left (2 * n) h30F
            have h0' : 2 * n * (80 * n) = 160 * (n * n) := by ring
            have h2n : 2 ≤ n := by omega
            have h4 : 4 ≤ n * n := Nat.mul_le_mul h2n h2n
            linarith only [h0, h0', h4]
          have hb : 4 * n * n * (2 * n * (30 * F_hs n + 10 * n) + 4) ≤ 1024 * n ^ 4 := by
            have h0 := Nat.mul_le_mul_left (4 * n * n) ha
            have hring : 4 * n * n * (256 * (n * n)) = 1024 * n ^ 4 := by ring
            linarith only [h0, hring]
          exact r3_mono (hb.trans (r3_mul (show 1024 ≤ 2 ^ 10 by norm_num) (hN_pow 4))) (by omega)
        have h1R : 4 * (n : ℝ) * (n : ℝ) * (2 * (n : ℝ) * (30 * (F_hs n : ℝ) + 10 * (n : ℝ)) + 4) ≤ (2 : ℝ) ^ F_hs n := by
          exact_mod_cast h1
        have h2F : (0 : ℝ) < (2 : ℝ) ^ F_hs n := by positivity
        have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
        have heq : (n : ℝ) * (2 * (n : ℝ) * (30 * (F_hs n : ℝ) / 2 ^ F_hs n +
            7 * (n : ℝ) / 2 ^ F_hs n + 3 * (n : ℝ) / 2 ^ F_hs n) + 4 / 2 ^ F_hs n) =
            (n : ℝ) * (2 * (n : ℝ) * (30 * (F_hs n : ℝ) + 10 * (n : ℝ)) + 4) / 2 ^ F_hs n := by
          field_simp [h2F.ne']; ring
        rw [heq, div_le_div_iff₀ h2F (by positivity)]; linarith only [h1R]
      hA1 := hA1
      hAF := r3_pwA hA_ub (by
        have : F_hs n + 2 ≤ 4 * n := by omega
        exact this.trans (r3_mul (show 4 ≤ 2 ^ 2 by norm_num) hnn)) (by omega)
      hAn := r3_pwA hA_ub (r3_succ (r3_succ hnn)) (by omega)
      hAκ := r3_pwA hA_ub (r3_succ (Nat.pow_le_pow_right (by norm_num) hκ_le)) (by omega)
      hASk := r3_pwA hA_ub (r3_succ (r3_succ hSkTot)) (by omega)
      hATr := r3_pwA hA_ub (by unfold TRecR3; exact (show 3 * n + 1 ≤ 4 * n by omega).trans (r3_mul (show 4 ≤ 2 ^ 2 by norm_num) hnn)) (by omega)
      hAU := r3_pwA hA_ub (r3_succ (r3_mul (by
        have : RPhR3 P + 2 ≤ n := by omega
        exact this.trans hnn) (Nat.pow_le_pow_right (by norm_num) hLmKm_le))) (by omega)
      hACand := r3_pwA hA_ub (by
        have : 4 * hsCandCap n + 4 = 4 * (hsCandCap n + 1) := by ring
        rw [this]; exact r3_mul (show 4 ≤ 2 ^ 2 by norm_num) (r3_succ hCand_le)) (by omega)
      hSkTot_w := r3_pw hSkTot (by omega)
      hCand_w := r3_pw (r3_succ (r3_succ hCand_le)) (by omega)
      hKa_w := r3_pw (by unfold KaR3; exact hN_pow 2) (by omega)
      hTRec_w := r3_pw (by unfold TRecR3; exact (show 3 * n + 1 ≤ 4 * n by omega).trans (r3_mul (show 4 ≤ 2 ^ 2 by norm_num) hnn)) (by omega)
      hKpr_w := r3_pw (by unfold KprimeR3; exact r3_mul (show 128 ≤ 2 ^ 7 by norm_num) hnn) (by omega)
      hRm_w := by
        have h1 : r3Rm n + 2 ≤ 2 ^ ((LmR3 n + kmR3 n) / 2 + 2) := by
          unfold r3Rm
          have h2 : 2 ≤ 2 ^ ((LmR3 n + kmR3 n) / 2 + 1) := by
            simpa using Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) (by omega : 1 ≤ (LmR3 n + kmR3 n) / 2 + 1)
          have hpow : 2 ^ ((LmR3 n + kmR3 n) / 2 + 2) = 2 * 2 ^ ((LmR3 n + kmR3 n) / 2 + 1) := by
            rw [show (LmR3 n + kmR3 n) / 2 + 2 = ((LmR3 n + kmR3 n) / 2 + 1) + 1 by omega, pow_succ']
          omega
        exact r3_pw (r3_mul h1 h1) (by omega)
      hRm_B := by
        unfold r3Rm
        have h1 : 2 ^ (LmR3 n + kmR3 n) < 2 ^ ((LmR3 n + kmR3 n) / 2 + 1) * 2 ^ ((LmR3 n + kmR3 n) / 2 + 1) := by
          rw [← pow_add]; exact Nat.pow_lt_pow_right (by norm_num) (by omega)
        have h2 : 2 ^ ((LmR3 n + kmR3 n) / 2 + 1) * 2 ^ ((LmR3 n + kmR3 n) / 2 + 1) ≤
            (2 ^ ((LmR3 n + kmR3 n) / 2 + 1) + 2) * (2 ^ ((LmR3 n + kmR3 n) / 2 + 1) + 2) :=
          Nat.mul_le_mul (by omega) (by omega)
        omega
      hLmKm_w := r3_pw (r3_succ (r3_succ (Nat.pow_le_pow_right (by norm_num) hLmKm_le))) (by omega)
      hP2_lt := lt_of_le_of_lt (r3_bitsFor_le (by omega) hP_le) (by omega)
      hPm1P2_lt := lt_of_le_of_lt (r3_bitsFor_le (by omega) ((Nat.sub_le P 1).trans hP_le)) (by omega)
      hWJP2_lt := lt_of_le_of_lt (r3_bitsFor_le (k := F_hs n) (by omega) (by have := two_mul_wJ_tot_le (F_hs n) n; omega)) (by omega)
      hDCls_w := r3_pw ((show DClass n P + 1 ≤ n by omega).trans hnn) (by omega)
      hWBase_pow := by
        have h1 : WBase n * 2 ^ (DClass n P + 1) ≤ 2 ^ (4824 * n / 10000 + n / 20 + 1) := by
          unfold WBase; rw [← pow_add]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
        exact r3_pw h1 (by omega)
      hPP := by
        have h1 : 2 * (P * P) + P + 2 ^ RPhR3 P ≤ 2 ^ (5234 * n / 10000 + 5234 * n / 10000 + 3) := by
          have ha : P * P ≤ 2 ^ (5234 * n / 10000 + 5234 * n / 10000) := r3_mul hP_le hP_le
          have hb : P ≤ 2 ^ (5234 * n / 10000 + 5234 * n / 10000) := r3_mono hP_le (by omega)
          have hc : 2 ^ RPhR3 P ≤ 2 ^ (5234 * n / 10000 + 5234 * n / 10000) := Nat.pow_le_pow_right (by norm_num) (by omega)
          rw [pow_add]; norm_num; omega
        exact r3_pw h1 (by omega)
      hPR_w := by
        have h1 : P * 2 ^ (RPhR3 P + 3) + 2 ^ (RPhR3 P + 2) ≤ 2 ^ (5234 * n / 10000 + 5235 * n / 10000 + 4) := by
          have ha : P * 2 ^ (RPhR3 P + 3) ≤ 2 ^ (5234 * n / 10000 + (5235 * n / 10000 + 3)) :=
            r3_mul hP_le (Nat.pow_le_pow_right (by norm_num) (by omega))
          have hb : 2 ^ (RPhR3 P + 2) ≤ 2 ^ (5234 * n / 10000 + (5235 * n / 10000 + 3)) :=
            Nat.pow_le_pow_right (by norm_num) (by omega)
          exact r3_mono (r3_add ha hb) (by omega)
        exact r3_pw h1 (by omega)
      hRM_w := r3_pw (r3_mul ((show RPhR3 P + 2 ≤ n by omega).trans hnn) (Nat.pow_le_pow_right (by norm_num) hLmKm_le)) (by omega)
      hP2κ := r3_pw2 (r3_mul hP_le (Nat.pow_le_pow_right (by norm_num) hκ_le)) (by omega)
      h2PF := r3_pw (r3_mul (r3_mul (show 2 ≤ 2 ^ 1 by norm_num) hP_le) le_rfl) (by omega)
      hPF2 := by
        have : P * 2 ^ (F_hs n + 1) < 2 ^ (E.w - 2) := r3_pw2 (r3_mul hP_le le_rfl) (by omega)
        exact_mod_cast this
      hQ2 := hpw2 (F_hs n) (by omega)
      hF2 := hpw2 (2 * F_hs n + 5) (by omega)
      h2nF := r3_pw2 (r3_mul (r3_mul (show 4 ≤ 2 ^ 2 by norm_num) (r3_succ (r3_succ hnn))) le_rfl) (by omega)
      hMT2 := r3_pw2 (r3_mul (by unfold tayDegR3; exact (show 2 * n + 1 ≤ 4 * n by omega).trans (r3_mul (show 4 ≤ 2 ^ 2 by norm_num) hnn)) le_rfl) (by omega)
      hLPW := by
        have h1 : (2 * P + 1) * 2 ^ (2 * F_hs n + 2) < 2 ^ (E.w - 2) :=
          r3_pw2 (r3_mul (r3_succ (r3_mul (show 2 ≤ 2 ^ 1 by norm_num) hP_le)) le_rfl) (by omega)
        exact_mod_cast h1
      hUProd := by
        have h1 : 8 * 2 ^ F_hs n * 2 ^ (LmR3 n + kmR3 n) * P < 2 ^ (E.w - 2) :=
          r3_pw2 (r3_mul (r3_mul (r3_mul (show 8 ≤ 2 ^ 3 by norm_num) le_rfl) (Nat.pow_le_pow_right (by norm_num) hLmKm_le)) hP_le) (by omega)
        exact_mod_cast h1
      hCmulBd := by
        have h1 : 2 * (2 ^ (F_hs n + 1) * ((2 * (P / 2 ^ LmR3 n) + 3) * 2 ^ F_hs n)) < 2 ^ (E.w - 2) := by
          have hq : 2 * (P / 2 ^ LmR3 n) + 3 ≤ 2 ^ (412 * n / 10000 + 3) := by
            have : 2 * (P / 2 ^ LmR3 n) ≤ 2 ^ (412 * n / 10000 + 1) := by rw [pow_succ']; exact Nat.mul_le_mul_left 2 hqmax_le
            have : 3 ≤ 2 ^ (412 * n / 10000 + 1) := by
              have := Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) (show 2 ≤ 412 * n / 10000 + 1 by omega); omega
            exact r3_mono (r3_add (by omega) (by omega)) (by omega)
          exact r3_pw2 (r3_mul (show 2 ≤ 2 ^ 1 by norm_num) (r3_mul le_rfl (r3_mul hq le_rfl))) (by omega)
        exact_mod_cast h1
      hBM := by
        have h2S : 2 * ((hsSkTotVal n : ℤ) * (2 * (2 * (8 * (((P / 2 ^ LmR3 n : ℕ) : ℤ) + 1) * (2 : ℤ) ^ F_hs n) + (tayDegR3 n : ℤ)))) +
            4 * (2 : ℤ) ^ fftExpR3 n ≤ hsBktMagBound n P := by
          unfold hsBktMagBound; dsimp only
          have hM1 : (1 : ℤ) ≤ 2 * (tayDegR3 n : ℤ) := by unfold tayDegR3; omega
          have hpos : (0 : ℤ) ≤ 2 * ((hsSkTotVal n : ℤ) * (2 * (2 * (8 * (((P / 2 ^ LmR3 n : ℕ) : ℤ) + 1) * (2 : ℤ) ^ F_hs n) + (tayDegR3 n : ℤ)))) +
              4 * (2 : ℤ) ^ fftExpR3 n := by positivity
          have hmul1 := mul_le_mul_of_nonneg_right hM1 (show (0 : ℤ) ≤ 2 * ((hsSkTotVal n : ℤ) * (2 * (2 * (8 * (((P / 2 ^ LmR3 n : ℕ) : ℤ) + 1) * (2 : ℤ) ^ F_hs n) + (tayDegR3 n : ℤ)))) + 4 * (2 : ℤ) ^ fftExpR3 n + 1 by linarith only [hpos])
          linarith only [hmul1]
        have hmul : 2 * ((2 * ((hsSkTotVal n : ℤ) * (2 * (2 * (8 * (((P / 2 ^ LmR3 n : ℕ) : ℤ) + 1) * (2 : ℤ) ^ F_hs n) + (tayDegR3 n : ℤ)))) +
            4 * (2 : ℤ) ^ fftExpR3 n) * (2 : ℤ) ^ (F_hs n + 1)) ≤ (2 : ℤ) ^ (2 * F_hs n + 5140 * n / 10000 + 2) := by
          calc _ ≤ 2 * ((2 : ℤ) ^ (F_hs n + 5140 * n / 10000) * (2 : ℤ) ^ (F_hs n + 1)) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (h2S.trans (hBkt_proof trivial)) (by positivity)) (by norm_num)
            _ = (2 : ℤ) ^ (2 * F_hs n + 5140 * n / 10000 + 2) := by
                rw [← pow_add, ← pow_succ']; congr 1; omega
        exact lt_of_le_of_lt hmul (by exact_mod_cast hpw2 (2 * F_hs n + 5140 * n / 10000 + 2) (by omega))
      hStepBd := by
        have h1 : (2 * (8 * (P / 2 ^ LmR3 n + 1) * 2 ^ F_hs n) + tayDegR3 n) * (2 * 2 ^ F_hs n) < 2 ^ (E.w - 2) := by
          have ha : 2 * (8 * (P / 2 ^ LmR3 n + 1) * 2 ^ F_hs n) ≤ 2 ^ (F_hs n + 412 * n / 10000 + 5) := by
            have := r3_mul (show 16 ≤ 2 ^ 4 by norm_num) (r3_mul (r3_succ hqmax_le) (le_refl (2 ^ F_hs n)))
            rw [show 2 * (8 * (P / 2 ^ LmR3 n + 1) * 2 ^ F_hs n) = 16 * ((P / 2 ^ LmR3 n + 1) * 2 ^ F_hs n) by ring]
            exact r3_mono this (by omega)
          have hb : tayDegR3 n ≤ 2 ^ (F_hs n + 412 * n / 10000 + 5) := by
            unfold tayDegR3; exact r3_mono (r3_mul (show 2 ≤ 2 ^ 1 by norm_num) hnn) (by omega)
          exact r3_pw2 (r3_mul (r3_add ha hb) (r3_mul (show 2 ≤ 2 ^ 1 by norm_num) le_rfl)) (by omega)
        exact_mod_cast h1
      hHPowBd := by
        have h1 : 2 ^ F_hs n * 2 ^ (LmR3 n + kmR3 n) < 2 ^ (E.w - 2) :=
          r3_pw2 (r3_mul le_rfl (Nat.pow_le_pow_right (by norm_num) hLmKm_le)) (by omega)
        exact_mod_cast h1
      hBktBd := lt_of_le_of_lt (hBkt_proof trivial) (by exact_mod_cast hpw2 (F_hs n + 5140 * n / 10000) (by omega))
      hPhaseM_bd := by
        have hBkt_le := hBkt_proof trivial
        have hPhase_le : hsPhaseMagBound n P ≤ (2 : ℤ) ^ (5140 * n / 10000 + 1) := by
          unfold hsPhaseMagBound
          have hdiv : hsBktMagBound n P / (2 : ℤ) ^ F_hs n ≤ (2 : ℤ) ^ (5140 * n / 10000) := by
            refine Int.ediv_le_of_le_mul (by positivity) ?_
            rw [← pow_add, add_comm]; exact hBkt_le
          have h1 : (1 : ℤ) ≤ (2 : ℤ) ^ (5140 * n / 10000) := one_le_pow₀ (by norm_num)
          rw [pow_succ']; linarith only [hdiv, h1]
        have hPhase_nn : 0 ≤ hsPhaseMagBound n P := by
          unfold hsPhaseMagBound hsBktMagBound
          have h1 : (0 : ℤ) ≤ 2 * (tayDegR3 n : ℤ) * (2 * ((hsSkTotVal n : ℤ) * (2 * (2 * (8 * (((P / 2 ^ LmR3 n : ℕ) : ℤ) + 1) * (2 : ℤ) ^ F_hs n) + (tayDegR3 n : ℤ)))) + 4 * (2 : ℤ) ^ fftExpR3 n + 1) := by positivity
          have h2 : (0 : ℤ) ≤ _ / (2 : ℤ) ^ F_hs n := Int.ediv_nonneg h1 (by positivity)
          linarith only [h2]
        have h1 : 327680 * hsPhaseMagBound n P ≤ (2 : ℤ) ^ (19 + (5140 * n / 10000 + 1)) := by
          rw [pow_add]; exact mul_le_mul (by norm_num) hPhase_le hPhase_nn (by positivity)
        have hsq : 2 * (327680 * hsPhaseMagBound n P) ^ 2 ≤ (2 : ℤ) ^ (1 + 2 * (19 + (5140 * n / 10000 + 1))) := by
          have hs := pow_le_pow_left₀ (by positivity) h1 2
          rw [← pow_mul, mul_comm _ 2] at hs
          rw [pow_add, pow_one]; exact mul_le_mul_of_nonneg_left hs (by norm_num)
        exact lt_of_le_of_lt hsq (by exact_mod_cast Nat.pow_lt_pow_right (by norm_num : 1 < 2) (by omega : 1 + 2 * (19 + (5140 * n / 10000 + 1)) < E.w - 1))
      hRawBd := by
        have h1 : (DClass n P + 1) * (2 ^ (F_hs n + 1) + 1) < 2 ^ (E.w - 2) :=
          r3_pw2 (r3_mul ((show DClass n P + 1 ≤ n by omega).trans hnn) (r3_succ le_rfl)) (by omega)
        exact_mod_cast h1
      hNPw := r3_pw (r3_mul (r3_succ hnn) hP_le) (by omega)
      hNQw := r3_pw (r3_mul (r3_succ hnn) (by unfold Qmod; exact le_rfl)) (by omega)
      hρw := hρw }
  · refine {
      hRsTop := by
        have h10k : 10000 ^ (sMaxR3 n + 1) ≤ 2 ^ (14 * (sMaxR3 n + 1)) := by
          rw [pow_mul]; exact Nat.pow_le_pow_left (by norm_num) _
        have h137 : 137 ^ (sMaxR3 n + 1) ≤ 2 ^ (8 * (sMaxR3 n + 1)) := by
          rw [pow_mul]; exact Nat.pow_le_pow_left (by norm_num) _
        have hA : 2 ^ n * n ^ 30 * 10000 ^ (sMaxR3 n + 1) ≤ 2 ^ (n + 30 * (Nat.log2 n + 1) + 14 * (sMaxR3 n + 1)) :=
          r3_mul (r3_mul le_rfl (hN_pow 30)) h10k
        have hB : 137 ^ (sMaxR3 n + 1) ≤ 2 ^ (n + 30 * (Nat.log2 n + 1) + 14 * (sMaxR3 n + 1)) :=
          r3_mono h137 (by omega)
        exact r3_pw (r3_add hA hB) (by unfold sMaxR3; omega)
      hEps_w2 := r3_pw (r3_mul (r3_mul (show 2 ≤ 2 ^ 1 by norm_num) (r3_mul (hEps_le.trans (r3_mul (show 2 ≤ 2 ^ 1 by norm_num) hnlg))
        (hEps_le.trans (r3_mul (show 2 ≤ 2 ^ 1 by norm_num) hnlg)))) le_rfl) (by omega)
      hN4000 := r3_pw (r3_mul (r3_mul (show 4000 ≤ 2 ^ 12 by norm_num) (r3_succ (r3_succ hnn))) le_rfl) (by omega)
      h3Fn := by omega
      hDCls_le := by omega
      hRPh_le := by omega }

/-! ## 6. Asymptotic Time Rate Calculus for `24119 / 50000` (`= 0.48238`) -/

def r3TmE (f : ℕ → ℝ) (a : ℝ) : Prop := ∀ ε > 0, ∀ᶠ n : ℕ in atTop, f n ≤ (2 : ℝ) ^ ((a + ε) * n)
def r3TmN (f : ℕ → ℕ) (a : ℝ) : Prop := r3TmE (fun n => (f n : ℝ)) a

theorem r3_tm_pow_ev (k : ℕ) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ k ≤ (2 : ℝ) ^ (ε * n) := by
  have hb : 0 < ε * Real.log 2 := mul_pos hε (Real.log_pos (by norm_num))
  have h := tendsto_natCast_atTop_atTop.eventually ((isLittleO_pow_exp_pos_mul_atTop k hb).bound one_pos)
  filter_upwards [h] with n hn
  simp only [Real.norm_eq_abs, one_mul] at hn
  rw [Real.rpow_def_of_pos (by norm_num), show Real.log 2 * (ε * n) = ε * Real.log 2 * n by ring]
  exact (le_abs_self _).trans (hn.trans (le_of_eq (abs_of_pos (Real.exp_pos _))))

theorem r3_tm_cpow_ev (c : ℝ) (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, c * (n : ℝ) ^ k ≤ (2 : ℝ) ^ (ε * n) := by
  filter_upwards [r3_tm_pow_ev (k + 1) hε, eventually_ge_atTop (⌈|c|⌉₊ + 1)] with n hn hn2
  have hc : c ≤ n := by
    have : (((⌈|c|⌉₊ + 1 : ℕ)) : ℝ) ≤ n := by exact_mod_cast hn2
    push_cast at this; linarith [Nat.le_ceil |c|, le_abs_self c]
  have hn0 : (0 : ℝ) ≤ n := by positivity
  calc c * (n : ℝ) ^ k ≤ n * (n : ℝ) ^ k := mul_le_mul_of_nonneg_right hc (by positivity)
    _ = (n : ℝ) ^ (k + 1) := by ring
    _ ≤ _ := hn

theorem r3TmN_c (c : ℕ) : r3TmN (fun _ => c) 0 := fun _ hε => by
  filter_upwards [r3_tm_cpow_ev c 0 hε] with n hn; simpa using hn

theorem r3TmN_id : r3TmN (fun n => n) 0 := fun _ hε => by
  filter_upwards [r3_tm_pow_ev 1 hε] with n hn; simpa using hn

theorem r3TmN_npow (k : ℕ) : r3TmN (fun n => n ^ k) 0 := fun _ hε => by
  filter_upwards [r3_tm_pow_ev k hε] with n hn; simpa using hn

theorem r3TmN_mono_ev {f g : ℕ → ℕ} {a : ℝ} (h : ∀ᶠ n in atTop, f n ≤ g n) (hg : r3TmN g a) : r3TmN f a :=
  fun ε hε => by filter_upwards [h, hg ε hε] with n h1 h2; exact (Nat.cast_le.mpr h1).trans h2

theorem r3TmN_mono {f g : ℕ → ℕ} {a : ℝ} (h : ∀ n, f n ≤ g n) (hg : r3TmN g a) : r3TmN f a :=
  r3TmN_mono_ev (Eventually.of_forall h) hg

theorem r3TmN_le {f : ℕ → ℕ} {a b : ℝ} (hab : a ≤ b) (hf : r3TmN f a) : r3TmN f b := fun ε hε => by
  filter_upwards [hf ε hε] with n hn
  exact hn.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg n)))

theorem r3TmN_add {f g : ℕ → ℕ} {a b : ℝ} (hf : r3TmN f a) (hg : r3TmN g b) :
    r3TmN (fun n => f n + g n) (max a b) := fun ε hε => by
  filter_upwards [hf (ε / 2) (half_pos hε), hg (ε / 2) (half_pos hε), r3_tm_cpow_ev 2 0 (half_pos hε)] with n h1 h2 h3
  simp only [pow_zero, mul_one] at h3
  have ha : (2 : ℝ) ^ ((a + ε / 2) * n) ≤ (2 : ℝ) ^ ((max a b + ε / 2) * n) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (mul_le_mul_of_nonneg_right (by linarith [le_max_left a b]) (Nat.cast_nonneg n))
  have hb : (2 : ℝ) ^ ((b + ε / 2) * n) ≤ (2 : ℝ) ^ ((max a b + ε / 2) * n) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (mul_le_mul_of_nonneg_right (by linarith [le_max_right a b]) (Nat.cast_nonneg n))
  have e : (2 : ℝ) ^ ((max a b + ε) * n) = (2 : ℝ) ^ (ε / 2 * n) * (2 : ℝ) ^ ((max a b + ε / 2) * n) := by
    rw [← Real.rpow_add (by norm_num)]; ring_nf
  push_cast; rw [e]
  have hp : (0 : ℝ) ≤ (2 : ℝ) ^ ((max a b + ε / 2) * n) := by positivity
  nlinarith

theorem r3TmN_mul {f g : ℕ → ℕ} {a b : ℝ} (hf : r3TmN f a) (hg : r3TmN g b) :
    r3TmN (fun n => f n * g n) (a + b) := fun ε hε => by
  filter_upwards [hf (ε / 2) (half_pos hε), hg (ε / 2) (half_pos hε)] with n h1 h2
  have e : (2 : ℝ) ^ ((a + b + ε) * n) = (2 : ℝ) ^ ((a + ε / 2) * n) * (2 : ℝ) ^ ((b + ε / 2) * n) := by
    rw [← Real.rpow_add (by norm_num)]; ring_nf
  push_cast; rw [e]; exact mul_le_mul h1 h2 (Nat.cast_nonneg _) (by positivity)

theorem r3TmN_add_le {f g : ℕ → ℕ} {a b : ℝ} (c : ℝ) (hf : r3TmN f a) (hg : r3TmN g b) (ha : a ≤ c) (hb : b ≤ c) :
    r3TmN (fun n => f n + g n) c := r3TmN_le (max_le ha hb) (r3TmN_add hf hg)

theorem r3TmN_mul_le {f g : ℕ → ℕ} {a b : ℝ} (c : ℝ) (hf : r3TmN f a) (hg : r3TmN g b) (hab : a + b ≤ c) :
    r3TmN (fun n => f n * g n) c := r3TmN_le hab (r3TmN_mul hf hg)

theorem r3TmN_log {X : ℕ → ℕ} {a : ℝ} (ha : 0 ≤ a) (hX : r3TmN X a) : r3TmN (fun n => Nat.log 2 (X n)) 0 :=
  fun ε hε => by
    filter_upwards [hX 1 one_pos, r3_tm_cpow_ev (a + 1) 1 hε] with n h1 h2
    have hL : (Nat.log 2 (X n) : ℝ) ≤ (a + 1) * n := by
      rcases Nat.eq_zero_or_pos (X n) with h0 | hpos
      · rw [h0, Nat.log_zero_right, Nat.cast_zero]; positivity
      · have hp : (2 : ℝ) ^ (Nat.log 2 (X n) : ℝ) ≤ (2 : ℝ) ^ ((a + 1) * n) := by
          rw [Real.rpow_natCast]
          have hpow : ((2 ^ Nat.log 2 (X n) : ℕ) : ℝ) ≤ X n := by exact_mod_cast Nat.pow_log_le_self 2 hpos.ne'
          push_cast at hpow; exact hpow.trans h1
        exact (Real.rpow_le_rpow_left_iff (by norm_num : (1 : ℝ) < 2)).mp hp
    simp only [zero_add]
    exact hL.trans (by simpa [pow_one] using h2)

theorem r3TmN_two_pow_lin (x : ℕ → ℕ) (K A B C : ℕ) (hK : 0 < K)
    (h : ∀ n, K * x n ≤ A * n + B * Nat.log2 n + C) : r3TmN (fun n => 2 ^ x n) ((A : ℝ) / K) := by
  intro ε hε
  have hK' : (0 : ℝ) < K := by exact_mod_cast hK
  have hc : 0 < ε * K / (2 * (B + 1)) := by positivity
  have hlg : ∀ᶠ n : ℕ in atTop, (Nat.log2 n : ℝ) ≤ ε * K / (2 * (B + 1)) * n := by
    filter_upwards [r3_tm_pow_ev 1 hc, eventually_ge_atTop 1] with n h1 h2
    have hp : (2 : ℝ) ^ ((Nat.log2 n : ℕ) : ℝ) ≤ (2 : ℝ) ^ (ε * K / (2 * (B + 1)) * n) := by
      rw [Real.rpow_natCast]
      have hpow : ((2 ^ Nat.log2 n : ℕ) : ℝ) ≤ n := by exact_mod_cast Nat.log2_self_le (by omega)
      push_cast at hpow; exact hpow.trans (by simpa [pow_one] using h1)
    exact (Real.rpow_le_rpow_left_iff (by norm_num : (1 : ℝ) < 2)).mp hp
  filter_upwards [hlg, r3_tm_cpow_ev ((2 : ℝ) ^ ((C : ℝ) / K)) 0 (half_pos hε)] with n h1 h2
  simp only [pow_zero, mul_one] at h2
  have h1' : ((K * x n : ℕ) : ℝ) ≤ ((A * n + B * Nat.log2 n + C : ℕ) : ℝ) := by exact_mod_cast h n
  push_cast at h1'
  have hBl : (B : ℝ) * Nat.log2 n ≤ ε / 2 * K * n := by
    calc (B : ℝ) * Nat.log2 n ≤ B * (ε * K / (2 * (B + 1)) * n) := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = ε / 2 * K * n * (B / (B + 1)) := by field_simp
      _ ≤ ε / 2 * K * n * 1 := mul_le_mul_of_nonneg_left ((div_le_one (by positivity)).mpr (by linarith)) (by positivity)
      _ = _ := by ring
  have hx : (x n : ℝ) ≤ ((A : ℝ) / K + ε / 2) * n + C / K := by
    rw [show ((A : ℝ) / K + ε / 2) * n + C / K = (A * n + ε / 2 * K * n + C) / K by field_simp, le_div_iff₀ hK']
    linarith
  calc ((2 ^ x n : ℕ) : ℝ) = (2 : ℝ) ^ (x n : ℝ) := by rw [Real.rpow_natCast]; push_cast; rfl
    _ ≤ (2 : ℝ) ^ (((A : ℝ) / K + ε / 2) * n + C / K) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hx
    _ = (2 : ℝ) ^ (((A : ℝ) / K + ε / 2) * n) * (2 : ℝ) ^ ((C : ℝ) / K) := Real.rpow_add (by norm_num) _ _
    _ ≤ (2 : ℝ) ^ (((A : ℝ) / K + ε / 2) * n) * (2 : ℝ) ^ (ε / 2 * n) := by gcongr
    _ = (2 : ℝ) ^ (((A : ℝ) / K + ε) * n) := by rw [← Real.rpow_add (by norm_num)]; ring_nf

/-- Target rate ceiling for `LM08-R3`: `4823796 / 10000000 < 24119 / 50000 = 0.48238`. -/
noncomputable def r3AC : ℝ := 4823796 / 10000000

theorem r3AC_lt : r3AC < 24119 / 50000 := by unfold r3AC; norm_num

theorem r3_bigO_of {T : ℕ → ℕ} {a : ℝ} (hT : r3TmN T a) (ha : a < 24119 / 50000) :
    BigOSpeedrun.SubsetSum.BigO T ((24119 : Rat) / 50000) := by
  have hε : 0 < (24119 : ℝ) / 50000 - a := by linarith
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hT _ hε)
  refine ⟨1 + ∑ i ∈ Finset.range N, T i ^ 50000, fun n _ => ?_⟩
  have hnum : ((24119 : ℚ) / 50000).num.toNat = 24119 := by norm_num
  have hden : ((24119 : ℚ) / 50000).den = 50000 := by norm_num
  rw [hnum, hden]
  by_cases hn : n < N
  · have h1 : T n ^ 50000 ≤ ∑ i ∈ Finset.range N, T i ^ 50000 :=
      Finset.single_le_sum (f := fun i => T i ^ 50000) (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hn)
    have h2 : 1 ≤ 2 ^ (24119 * n) := Nat.one_le_two_pow
    calc T n ^ 50000 ≤ (1 + ∑ i ∈ Finset.range N, T i ^ 50000) * 1 := by omega
      _ ≤ _ := Nat.mul_le_mul_left _ h2
  · have h := hN n (by omega)
    rw [show a + ((24119 : ℝ) / 50000 - a) = 24119 / 50000 by ring] at h
    have hpow : (T n : ℝ) ^ 50000 ≤ ((2 : ℝ) ^ ((24119 : ℝ) / 50000 * n)) ^ 50000 := pow_le_pow_left₀ (by positivity) h 50000
    rw [← Real.rpow_natCast ((2 : ℝ) ^ _), ← Real.rpow_mul (by norm_num)] at hpow
    have e : (24119 : ℝ) / 50000 * n * (50000 : ℕ) = ((24119 * n : ℕ) : ℝ) := by push_cast; field_simp
    rw [e, Real.rpow_natCast] at hpow
    have : T n ^ 50000 ≤ 2 ^ (24119 * n) := by exact_mod_cast hpow
    calc T n ^ 50000 ≤ 1 * 2 ^ (24119 * n) := by omega
      _ ≤ _ := Nat.mul_le_mul_right _ (by omega)

/-! ## 7. Rate Bounds for All `LM08-R3` Subroutines (`≤ r3AC < 24119 / 50000`) -/

theorem r3TmN_capR3 : r3TmN capR3 r3AC :=
  r3TmN_le (by unfold r3AC; norm_num)
    (r3TmN_two_pow_lin (fun n => 4823794 * n / 10000000 + 1) 10000000 4823794 0 10000000 (by norm_num) (fun n => by omega))

theorem r3TmN_R0 : r3TmN r3R0 r3AC :=
  r3TmN_le (by unfold r3AC; norm_num)
    (r3TmN_two_pow_lin (fun n => (r3L0 n + r3k0 n) / 2 + 1) 200000000 52325745 100000000 800000000 (by norm_num)
      (fun n => by unfold r3L0 Liu5.L0R3 r3k0 k0R3; omega))

theorem r3TmN_Rm : r3TmN r3Rm r3AC :=
  r3TmN_le (by unfold r3AC; norm_num)
    (r3TmN_two_pow_lin (fun n => (LmR3 n + kmR3 n) / 2 + 1) 20000000 4823796 10000000 80000000 (by norm_num)
      (fun n => by unfold LmR3 kmR3; omega))

theorem r3TmN_2m : r3TmN (fun n => 2 ^ mBlock cfgR3 n) r3AC :=
  r3TmN_le (by unfold r3AC; norm_num)
    (r3TmN_two_pow_lin (fun n => mBlock cfgR3 n) 100000 31909 0 0 (by norm_num)
      (fun n => by unfold mBlock cfgR3; dsimp only; omega))

theorem r3TmN_WBase : r3TmN WBase r3AC :=
  r3TmN_le (by unfold r3AC; norm_num)
    (r3TmN_two_pow_lin (fun n => 4823794 * n / 10000000) 10000000 4823794 0 0 (by norm_num) (fun n => by omega))

theorem r3TmN_LmKm : r3TmN (fun n => 2 ^ (LmR3 n + kmR3 n)) r3AC :=
  r3TmN_le (by unfold r3AC; norm_num)
    (r3TmN_two_pow_lin (fun n => LmR3 n + kmR3 n) 10000000 4823796 10000000 40000000 (by norm_num)
      (fun n => by unfold LmR3 kmR3; omega))

theorem r3TmN_fftN : r3TmN (fun n => 2 ^ fftExpR3 n) r3AC :=
  r3TmN_le (by unfold r3AC; norm_num)
    (r3TmN_two_pow_lin fftExpR3 10000000 4823796 10000000 60000000 (by norm_num)
      (fun n => by unfold fftExpR3 LmR3 kmR3; omega))

theorem r3TmN_skTot : r3TmN hsSkTotVal r3AC := by
  have hlin := r3TmN_two_pow_lin (fun n => 4724 * n / 10000) 10000 4724 0 0 (by norm_num) (fun n => by omega)
  refine r3TmN_le (by unfold r3AC; norm_num) (r3TmN_mono_ev ?_ hlin)
  filter_upwards [sketch_sparse_eventually, eventually_ge_atTop (2 ^ 20)] with n hsp hn
  have hfl : sMaxR3 n = Nat.floor (dpR3 * (n : ℝ)) := sMaxR3_eq_floor n
  unfold hsSkTotVal; rw [hfl]
  have hpow : (2 : ℝ) ^ ((TR3 - 1 / 100) * (n : ℝ)) ≤ (2 : ℝ) ^ ((4724 * n / 10000 : ℕ) : ℝ) := by
    refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
    have hdiv : (4724 * (n : ℝ)) / 10000 - 1 ≤ ((4724 * n / 10000 : ℕ) : ℝ) := by
      have hlt := Nat.lt_div_mul_add (a := 4724 * n) (show 0 < 10000 by norm_num)
      have hR : ((4724 * n : ℕ) : ℝ) < ((4724 * n / 10000 : ℕ) : ℝ) * 10000 + 10000 := by exact_mod_cast hlt
      push_cast at hR; linarith
    have hnR : (2 ^ 20 : ℝ) ≤ n := by exact_mod_cast hn
    unfold TR3; linarith
  rw [Real.rpow_natCast] at hpow
  exact_mod_cast hsp.trans hpow

theorem r3TmN_candCap : r3TmN hsCandCap r3AC := by
  have hAC0 : (0 : ℝ) ≤ r3AC := by unfold r3AC; norm_num
  have hT : r3TmN TRecR3 0 := r3TmN_mul_le 0 (r3TmN_c 3) r3TmN_id (by norm_num)
  have hS : r3TmN (fun n => sMaxR3 n + 1) 0 :=
    r3TmN_mono (fun n => by unfold sMaxR3; omega : ∀ n, sMaxR3 n + 1 ≤ n + 1)
      (r3TmN_add_le 0 r3TmN_id (r3TmN_c 1) le_rfl le_rfl)
  unfold hsCandCap
  exact r3TmN_mul_le r3AC (r3TmN_mul_le 0 hT hS (by norm_num)) r3TmN_LmKm (by linarith)

/-- Uniform `P`-independent upper bound on `hsChkCost n P (r3Rm n)` for `DClass n P ≤ n` and `RPhR3 P ≤ n`. -/
def hsChkCostMax (n : ℕ) : ℕ :=
  let mmax := 2 ^ (LmR3 n + kmR3 n)
  let B := hsCandCap n
  let recMax := TRecR3 n * ((sMaxR3 n + 1) *
    ((n + 1) * (hsNufftBktMaxCost n + 40) + mmax * (2600 * n + 4550) + 120) + 60) + 40
  let clsMax := recMax + 350 * (B * (Nat.log 2 B + 1) + 1) + (WBase n + B) * (hsEvalOneCandCost n + 20) + 160
  20 * n + hsSkTotVal n * (n * (50 * KaR3 n + 90 * n + 420) + 200) + 30 * (sMaxR3 n + 1) +
    50 * KaR3 n + hsDrawTrialsCost n (r3Rm n) + (n + 1) * (clsMax + 60) + 300

theorem hsChkCost_le_max {n P : ℕ} (hD : DClass n P ≤ n) (hR : RPhR3 P ≤ n) :
    hsChkCost n P (r3Rm n) ≤ hsChkCostMax n := by
  unfold hsChkCost hsChkCostMax hsClassEvalCost hsRecoverClassCost
  dsimp only
  have h1 : (RPhR3 P + 1) * (hsNufftBktMaxCost n + 40) ≤ (n + 1) * (hsNufftBktMaxCost n + 40) :=
    Nat.mul_le_mul_right _ (Nat.add_le_add_right hR 1)
  have h2 : 2 ^ (LmR3 n + kmR3 n) * (2600 * RPhR3 P + 4550) ≤ 2 ^ (LmR3 n + kmR3 n) * (2600 * n + 4550) :=
    Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.mul_le_mul_left 2600 hR) 4550)
  have h3 : (sMaxR3 n + 1) * ((RPhR3 P + 1) * (hsNufftBktMaxCost n + 40) + 2 ^ (LmR3 n + kmR3 n) * (2600 * RPhR3 P + 4550) + 120) ≤
      (sMaxR3 n + 1) * ((n + 1) * (hsNufftBktMaxCost n + 40) + 2 ^ (LmR3 n + kmR3 n) * (2600 * n + 4550) + 120) :=
    Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.add_le_add h1 h2) 120)
  have h4 : TRecR3 n * ((sMaxR3 n + 1) * ((RPhR3 P + 1) * (hsNufftBktMaxCost n + 40) + 2 ^ (LmR3 n + kmR3 n) * (2600 * RPhR3 P + 4550) + 120) + 60) ≤
      TRecR3 n * ((sMaxR3 n + 1) * ((n + 1) * (hsNufftBktMaxCost n + 40) + 2 ^ (LmR3 n + kmR3 n) * (2600 * n + 4550) + 120) + 60) :=
    Nat.mul_le_mul_left _ (Nat.add_le_add_right h3 60)
  have h5 : (DClass n P + 1) * (TRecR3 n * ((sMaxR3 n + 1) * ((RPhR3 P + 1) * (hsNufftBktMaxCost n + 40) + 2 ^ (LmR3 n + kmR3 n) * (2600 * RPhR3 P + 4550) + 120) + 60) + 40 +
        350 * (hsCandCap n * (Nat.log 2 (hsCandCap n) + 1) + 1) + (WBase n + hsCandCap n) * (hsEvalOneCandCost n + 20) + 160 + 60) ≤
      (n + 1) * (TRecR3 n * ((sMaxR3 n + 1) * ((n + 1) * (hsNufftBktMaxCost n + 40) + 2 ^ (LmR3 n + kmR3 n) * (2600 * n + 4550) + 120) + 60) + 40 +
        350 * (hsCandCap n * (Nat.log 2 (hsCandCap n) + 1) + 1) + (WBase n + hsCandCap n) * (hsEvalOneCandCost n + 20) + 160 + 60) :=
    Nat.mul_le_mul (Nat.add_le_add_right hD 1)
      (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right h4 40) _) _) 160) 60)
  exact Nat.add_le_add_right (Nat.add_le_add_left h5 _) 300

theorem r3TmN_hsChkCostMax : r3TmN hsChkCostMax r3AC := by
  have hAC0 : (0 : ℝ) ≤ r3AC := by unfold r3AC; norm_num
  have hId := r3TmN_id
  have hN1 : r3TmN (fun n => n + 1) 0 := r3TmN_add_le 0 hId (r3TmN_c 1) le_rfl le_rfl
  have hF : r3TmN F_hs 0 := r3TmN_mono (fun n => by unfold F_hs; omega : ∀ n, F_hs n ≤ 3 * n)
    (r3TmN_mul_le 0 (r3TmN_c 3) hId (by norm_num))
  have hκ : r3TmN fftExpR3 0 := r3TmN_mono (fun n => by unfold fftExpR3 LmR3 kmR3; have := Nat.log2_le_self n; omega : ∀ n, fftExpR3 n ≤ 2 * n + 6)
    (r3TmN_add_le 0 (r3TmN_mul_le 0 (r3TmN_c 2) hId (by norm_num)) (r3TmN_c 6) le_rfl le_rfl)
  have hM : r3TmN tayDegR3 0 := r3TmN_mul_le 0 (r3TmN_c 2) hId (by norm_num)
  have hKa : r3TmN KaR3 0 := r3TmN_npow 2
  have hTR : r3TmN TRecR3 0 := r3TmN_mul_le 0 (r3TmN_c 3) hId (by norm_num)
  have hKp : r3TmN KprimeR3 0 := r3TmN_mul_le 0 (r3TmN_c 128) hId (by norm_num)
  have hSM1 : r3TmN (fun n => sMaxR3 n + 1) 0 := r3TmN_mono (fun n => by unfold sMaxR3; omega) hN1
  have hBkt : r3TmN hsNufftBktMaxCost r3AC := by
    unfold hsNufftBktMaxCost; dsimp only
    have t1 := r3TmN_mul_le r3AC r3TmN_skTot (r3TmN_add_le 0 (r3TmN_mul_le 0 (r3TmN_c 580) hF (by norm_num)) (r3TmN_c 700) le_rfl le_rfl) (by linarith)
    have t2a := r3TmN_mul_le r3AC hκ (r3TmN_add_le r3AC (r3TmN_mul_le r3AC r3TmN_fftN
      (r3TmN_add_le 0 (r3TmN_mul_le 0 (r3TmN_c 105) hκ (by norm_num)) (r3TmN_c 420) le_rfl le_rfl) (by linarith))
      (r3TmN_c 80) le_rfl hAC0) (by linarith)
    have t2b := r3TmN_mul_le r3AC (r3TmN_c 25) r3TmN_fftN (by linarith)
    have t2c := r3TmN_mul_le r3AC (r3TmN_c 150) r3TmN_LmKm (by linarith)
    have t2d := r3TmN_mul_le r3AC (r3TmN_c 160) r3TmN_skTot (by linarith)
    have t2 := r3TmN_mul_le r3AC (r3TmN_mul_le 0 (r3TmN_c 2) hM (by norm_num))
      (r3TmN_add_le r3AC (r3TmN_add_le r3AC (r3TmN_add_le r3AC (r3TmN_add_le r3AC t2a t2b le_rfl le_rfl) t2c le_rfl le_rfl) t2d le_rfl le_rfl)
        (r3TmN_c 120) le_rfl hAC0) (by linarith)
    have t3 := r3TmN_mul_le r3AC (r3TmN_c 200) r3TmN_LmKm (by linarith)
    exact r3TmN_add_le r3AC (r3TmN_add_le r3AC (r3TmN_add_le r3AC t1 t2 le_rfl le_rfl) t3 le_rfl le_rfl) (r3TmN_c 200) le_rfl hAC0
  have hOC : r3TmN hsEvalOneCandCost 0 := by
    unfold hsEvalOneCandCost; dsimp only
    have s1 := r3TmN_mul_le 0 hId (r3TmN_add_le 0 (r3TmN_mul_le 0 (r3TmN_c 120) hF (by norm_num)) (r3TmN_c 200) le_rfl le_rfl) (by norm_num)
    have s2 := r3TmN_mul_le 0 hN1 (r3TmN_add_le 0 (r3TmN_add_le 0 s1 (r3TmN_mul_le 0 (r3TmN_c 120) hF (by norm_num)) le_rfl le_rfl) (r3TmN_c 420) le_rfl le_rfl) (by norm_num)
    exact r3TmN_add_le 0 (r3TmN_add_le 0 s2 (r3TmN_mul_le 0 (r3TmN_c 40) hF (by norm_num)) le_rfl le_rfl) (r3TmN_c 150) le_rfl le_rfl
  have hDT : r3TmN (fun n => hsDrawTrialsCost n (r3Rm n)) r3AC := by
    unfold hsDrawTrialsCost
    have a1 := r3TmN_mul_le r3AC hKp (r3TmN_add_le r3AC (r3TmN_mul_le r3AC (r3TmN_c 40) r3TmN_Rm (by linarith)) (r3TmN_c 63) le_rfl hAC0) (by linarith)
    have a2 := r3TmN_mul_le 0 (r3TmN_c 25) hKa (by norm_num)
    exact r3TmN_add_le r3AC (r3TmN_mul_le r3AC hTR (r3TmN_add_le r3AC (r3TmN_add_le r3AC a1 a2 le_rfl hAC0) (r3TmN_c 120) le_rfl hAC0) (by linarith))
      (r3TmN_c 10) le_rfl hAC0
  have hRec : r3TmN (fun n => TRecR3 n * ((sMaxR3 n + 1) *
      ((n + 1) * (hsNufftBktMaxCost n + 40) + 2 ^ (LmR3 n + kmR3 n) * (2600 * n + 4550) + 120) + 60) + 40) r3AC := by
    have a1 := r3TmN_mul_le r3AC hN1 (r3TmN_add_le r3AC hBkt (r3TmN_c 40) le_rfl hAC0) (by linarith)
    have a2 := r3TmN_mul_le r3AC r3TmN_LmKm (r3TmN_add_le 0 (r3TmN_mul_le 0 (r3TmN_c 2600) hId (by norm_num)) (r3TmN_c 4550) le_rfl le_rfl) (by linarith)
    have a3 := r3TmN_mul_le r3AC hSM1 (r3TmN_add_le r3AC (r3TmN_add_le r3AC a1 a2 le_rfl le_rfl) (r3TmN_c 120) le_rfl hAC0) (by linarith)
    exact r3TmN_add_le r3AC (r3TmN_mul_le r3AC hTR (r3TmN_add_le r3AC a3 (r3TmN_c 60) le_rfl hAC0) (by linarith)) (r3TmN_c 40) le_rfl hAC0
  have hLogB : r3TmN (fun n => Nat.log 2 (hsCandCap n)) 0 := r3TmN_log hAC0 r3TmN_candCap
  have hCls : r3TmN (fun n => (TRecR3 n * ((sMaxR3 n + 1) *
      ((n + 1) * (hsNufftBktMaxCost n + 40) + 2 ^ (LmR3 n + kmR3 n) * (2600 * n + 4550) + 120) + 60) + 40) +
      350 * (hsCandCap n * (Nat.log 2 (hsCandCap n) + 1) + 1) +
      (WBase n + hsCandCap n) * (hsEvalOneCandCost n + 20) + 160) r3AC := by
    have b1 := r3TmN_mul_le r3AC (r3TmN_c 350) (r3TmN_add_le r3AC
      (r3TmN_mul_le r3AC r3TmN_candCap (r3TmN_add_le 0 hLogB (r3TmN_c 1) le_rfl le_rfl) (by linarith))
      (r3TmN_c 1) le_rfl hAC0) (by linarith)
    have b2 := r3TmN_mul_le r3AC (r3TmN_add_le r3AC r3TmN_WBase r3TmN_candCap le_rfl le_rfl)
      (r3TmN_add_le 0 hOC (r3TmN_c 20) le_rfl le_rfl) (by linarith)
    exact r3TmN_add_le r3AC (r3TmN_add_le r3AC (r3TmN_add_le r3AC hRec b1 le_rfl le_rfl) b2 le_rfl le_rfl) (r3TmN_c 160) le_rfl hAC0
  unfold hsChkCostMax; dsimp only
  have p1 := r3TmN_mul_le 0 (r3TmN_c 20) hId (by norm_num)
  have p2 := r3TmN_mul_le r3AC r3TmN_skTot (r3TmN_add_le 0 (r3TmN_mul_le 0 hId
    (r3TmN_add_le 0 (r3TmN_add_le 0 (r3TmN_mul_le 0 (r3TmN_c 50) hKa (by norm_num))
      (r3TmN_mul_le 0 (r3TmN_c 90) hId (by norm_num)) le_rfl le_rfl) (r3TmN_c 420) le_rfl le_rfl) (by norm_num))
    (r3TmN_c 200) le_rfl le_rfl) (by linarith)
  have p3 := r3TmN_mul_le 0 (r3TmN_c 30) hSM1 (by norm_num)
  have p4 := r3TmN_mul_le 0 (r3TmN_c 50) hKa (by norm_num)
  have p6 := r3TmN_mul_le r3AC hN1 (r3TmN_add_le r3AC hCls (r3TmN_c 60) le_rfl hAC0) (by linarith)
  exact r3TmN_add_le r3AC (r3TmN_add_le r3AC (r3TmN_add_le r3AC (r3TmN_add_le r3AC
    (r3TmN_add_le r3AC (r3TmN_add_le r3AC p1 p2 hAC0 le_rfl) p3 le_rfl hAC0) p4 le_rfl hAC0) hDT le_rfl le_rfl)
    p6 le_rfl le_rfl) (r3TmN_c 300) le_rfl hAC0

theorem r3TmN_mitmCost : r3TmN l5MitmCost r3AC := by
  have hAC0 : (0 : ℝ) ≤ r3AC := by unfold r3AC; norm_num
  have hId := r3TmN_id
  have hm : r3TmN (fun n => mBlock cfgR3 n) 0 :=
    r3TmN_mono (fun n => by unfold mBlock cfgR3; dsimp only; omega) hId
  have hm1 : r3TmN (fun n => mBlock cfgR3 n + 1) 0 := r3TmN_add_le 0 hm (r3TmN_c 1) le_rfl le_rfl
  have hk2 : r3TmN (fun n => (n - 2 * mBlock cfgR3 n) / 2 + 2) 0 :=
    r3TmN_mono (fun n => by omega : ∀ n, (n - 2 * mBlock cfgR3 n) / 2 + 2 ≤ n + 2)
      (r3TmN_add_le 0 hId (r3TmN_c 2) le_rfl le_rfl)
  have hk2_1 : r3TmN (fun n => (n - 2 * mBlock cfgR3 n) / 2 + 2 + 1) 0 := r3TmN_add_le 0 hk2 (r3TmN_c 1) le_rfl le_rfl
  have h2k2 : r3TmN (fun n => 2 ^ ((n - 2 * mBlock cfgR3 n) / 2 + 2)) (18092 / 100000) :=
    r3TmN_two_pow_lin (fun n => (n - 2 * mBlock cfgR3 n) / 2 + 2) 100000 18092 0 400000 (by norm_num)
      (fun n => by unfold mBlock cfgR3; dsimp only; omega)
  have hCapM : r3TmN l5CapMitm (30109 / 100000) :=
    r3TmN_two_pow_lin (fun n => mBlock cfgR3 n - 18 * n / 1000) 100000 30109 0 100000 (by norm_num)
      (fun n => by unfold mBlock cfgR3; dsimp only; omega)
  have hM : r3TmN (fun n => l5CapMitm n * 2 ^ ((n - 2 * mBlock cfgR3 n) / 2 + 2)) r3AC :=
    r3TmN_mul_le r3AC hCapM h2k2 (by unfold r3AC; norm_num)
  have hChk : r3TmN l5MitmChkCost r3AC := by
    unfold l5MitmChkCost; dsimp only
    have c1 := r3TmN_mul_le 0 (r3TmN_c 25) hId (by norm_num)
    have c2a := r3TmN_mul_le r3AC r3TmN_2m (r3TmN_add_le 0 (r3TmN_mul_le 0 (r3TmN_c 26) hm (by norm_num)) (r3TmN_c 25) le_rfl le_rfl) (by linarith)
    have c2b := r3TmN_mul_le r3AC (r3TmN_c 350) (r3TmN_add_le r3AC (r3TmN_mul_le r3AC r3TmN_2m hm1 (by linarith)) (r3TmN_c 1) le_rfl hAC0) (by linarith)
    have c2 := r3TmN_mul_le r3AC (r3TmN_c 2) (r3TmN_add_le r3AC (r3TmN_add_le r3AC c2a c2b le_rfl le_rfl) (r3TmN_c 15) le_rfl hAC0) (by linarith)
    exact r3TmN_add_le r3AC (r3TmN_add_le r3AC c1 c2 hAC0 le_rfl) (r3TmN_c 100) le_rfl hAC0
  unfold l5MitmCost; dsimp only
  have hN1 := r3TmN_add_le 0 hId (r3TmN_c 1) le_rfl le_rfl
  have t1 := r3TmN_mul_le 0 (r3TmN_c 50) hId (by norm_num)
  have t2a := r3TmN_mul_le r3AC h2k2 (r3TmN_add_le 0 (r3TmN_mul_le 0 (r3TmN_c 26) hk2 (by norm_num)) (r3TmN_c 25) le_rfl le_rfl) (by unfold r3AC; norm_num)
  have t2b := r3TmN_mul_le r3AC (r3TmN_c 350) (r3TmN_add_le r3AC (r3TmN_mul_le r3AC h2k2 hk2_1 (by unfold r3AC; norm_num)) (r3TmN_c 1) le_rfl hAC0) (by linarith)
  have t2 := r3TmN_mul_le r3AC (r3TmN_c 2) (r3TmN_add_le r3AC (r3TmN_add_le r3AC t2a t2b le_rfl le_rfl) (r3TmN_c 15) le_rfl hAC0) (by linarith)
  have t3 := r3TmN_mul_le r3AC (r3TmN_c 2) (r3TmN_add_le r3AC (r3TmN_add_le r3AC (r3TmN_mul_le r3AC (r3TmN_c 20) hM (by linarith))
    (r3TmN_mul_le r3AC (r3TmN_c 15) hCapM (by unfold r3AC; norm_num)) le_rfl le_rfl) (r3TmN_c 20) le_rfl hAC0) (by linarith)
  have t4 := r3TmN_mul_le r3AC (r3TmN_c 350) (r3TmN_add_le r3AC (r3TmN_mul_le r3AC hM hN1 (by linarith)) (r3TmN_c 1) le_rfl hAC0) (by linarith)
  have t5 := r3TmN_mul_le r3AC hM (r3TmN_add_le 0 (r3TmN_mul_le 0 (r3TmN_c 43) hId (by norm_num)) (r3TmN_c 60) le_rfl le_rfl) (by linarith)
  exact r3TmN_add_le r3AC (r3TmN_add_le r3AC (r3TmN_add_le r3AC (r3TmN_add_le r3AC
    (r3TmN_add_le r3AC (r3TmN_add_le r3AC hChk t1 le_rfl hAC0) t2 le_rfl le_rfl) t3 le_rfl le_rfl) t4 le_rfl le_rfl)
    t5 le_rfl le_rfl) (r3TmN_c 200) le_rfl hAC0

end SS.Fast.Numbers

import Submission.Fast.Harmonic.ProgEst

/-!
# Discrete Fixed-Point NUFFT & 16th-Root Phase Recovery (`Harmonic/HsNufft.lean`)

Provides the exact integer-arithmetic mirror of the Word-RAM Pillar A FFT/NUFFT and 16th-root
phase recovery engines (`HL/HsFft.lean`, `HL/HsRec.lean`), with bit-exact equality and tight
error bounds:

1. Global `LM08-R3` Pillar A parameters (`F_hs`, `LmR3`, `kmR3`, `k0R3`, `sMaxR3`, `TRecR3`,
   `KaR3`, `fftExpR3`, `RPhR3`, `tayDegR3`, `dGR3`, `crPh`).
2. 16-bit 16th-root table `e16Tab k = expA 16 4 (k % 16)` and exact integer `phaseRecF`
   satisfying `phaseRecF P R U = phaseRecIdx (fun k => toC 16 (e16Tab k.val)) P R (fun r => toC 0 (U r))`
   identically (zero rounding inside `sqDist16`, 4.8 `n` bits of word-size headroom!).
3. Discrete `2n`-term Taylor NUFFT `nufft1DF` and bucket evaluator `nufftBucketsF` matching
   `ProgEst.bucketSum` on the unscaled harmonic sketch `unscaledSketch` to error `< 1 / 2`
   (actually `≤ 2^{-0.4 n}`), so right-shifting by `2^F` incurs total error `≤ 3 ≪ B_raw / 400`.
-/

open Real Complex Finset Filter SS.Fast SS.Fast.Det
open scoped Topology

namespace SS.Fast.Harmonic

/-! ## 1. Global `LM08-R3` Pillar A Parameters -/

/-- Fixed-point fractional precision `F_hs n = ⌊11 n / 5⌋ = 2.2 n`. -/
def F_hs (n : ℕ) : ℕ := 11 * n / 5

/-- Bucket-prime bit-width `LmR3 n = ⌊0.4823796 n⌋` (strictly between `TR3 = 0.4823794` and `0.48238`). -/
def LmR3 (n : ℕ) : ℕ := 4823796 * n / 10000000

/-- Bucket-prime dyadic window exponent `kmR3 n = ⌊log₂ n⌋ + 4`. -/
def kmR3 (n : ℕ) : ℕ := Nat.log2 n + 4

/-- Outer-prime dyadic window exponent `k0R3 n = ⌊log₂ n⌋ + 4`. -/
def k0R3 (n : ℕ) : ℕ := Nat.log2 n + 4

/-- Maximum harmonic degree `sMaxR3 n = ⌊0.0366 n⌋ = ⌊dpR3 * n⌋`. -/
def sMaxR3 (n : ℕ) : ℕ := 366 * n / 10000

/-- Bucket recovery trials per class `TRecR3 n = 3 * n`. -/
def TRecR3 (n : ℕ) : ℕ := 3 * n

/-- Capped rejection trials `KaR3 n = n^2`. -/
def KaR3 (n : ℕ) : ℕ := n ^ 2

/-- Fixed FFT size exponent `fftExpR3 n = LmR3 n + kmR3 n + 2` (`2^(fftExpR3 n) ≥ 4 * m`, so `|u_a| < π / 2 < 2`). -/
def fftExpR3 (n : ℕ) : ℕ := LmR3 n + kmR3 n + 2

/-- Phase-recovery bit-doubling steps `RPhR3 P = ⌊log₂ P⌋ + 2` (`P ≤ 2^(RPhR3 P + 1)`). -/
def RPhR3 (P : ℕ) : ℕ := Nat.log2 P + 2

/-- NUFFT Taylor expansion degree `tayDegR3 n = 2 * n`. -/
def tayDegR3 (n : ℕ) : ℕ := 2 * n

/-- Final output scale for `l5DecC 3`: `dGR3 n = (n + 20) - 4 * (Nat.log2 n + 1)`. -/
def dGR3 (n : ℕ) : ℕ := (n + 20) - 4 * (Nat.log2 n + 1)

/-- Phase-recovery modulation schedule `crPh 0 = 0`, `crPh (r + 1) = 2 ^ r`. -/
def crPh (r : ℕ) : ℕ := if r = 0 then 0 else 2 ^ (r - 1)

theorem sMaxR3_eq_floor (n : ℕ) : sMaxR3 n = Nat.floor (dpR3 * (n : ℝ)) := by
  unfold sMaxR3 dpR3
  symm
  rw [Nat.floor_eq_iff (by positivity)]
  have hdm := Nat.div_add_mod (366 * n) 10000
  have hml := Nat.mod_lt (366 * n) (by norm_num : 0 < 10000)
  have h1 : 10000 * ((366 * n / 10000 : ℕ) : ℝ) + ((366 * n % 10000 : ℕ) : ℝ) = 366 * (n : ℝ) := by
    exact_mod_cast hdm
  have h2 : ((366 * n % 10000 : ℕ) : ℝ) < 10000 := by exact_mod_cast hml
  have h0 : (0 : ℝ) ≤ ((366 * n % 10000 : ℕ) : ℝ) := Nat.cast_nonneg _
  constructor <;> linarith

theorem P_le_two_pow_RPhR3_succ (P : ℕ) : P ≤ 2 ^ (RPhR3 P + 1) := by
  unfold RPhR3
  have h1 : P < 2 ^ (Nat.log2 P + 1) := by
    by_cases hP : P = 0
    · subst hP; simp
    · exact Nat.lt_log2_self
  have h2 : 2 ^ (Nat.log2 P + 1) ≤ 2 ^ (Nat.log2 P + 2 + 1) :=
    Nat.pow_le_pow_right (by norm_num) (by omega)
  omega

theorem RPhR3_ge_one (P : ℕ) : 1 ≤ RPhR3 P := by unfold RPhR3; omega

/-! ## 2. 16-Bit 16th-Root Table & Exact Integer `phaseRecF` -/

/-- Precomputed 16-bit fixed-point 16th roots of unity `expA 16 4 (k % 16)`. -/
def e16Tab (k : ℕ) : ℤ × ℤ := expA 16 4 (k % 16)

theorem e16Tab_err (k : Fin 16) :
    ‖toC 16 (e16Tab k.val) - cis1 ((k.val : ℝ) / 16)‖ ≤ 1 / 100 := by
  unfold e16Tab
  rw [Nat.mod_eq_of_lt k.isLt]
  have h := expA_err 16 (by norm_num) 4 k.val (by norm_num)
  norm_num at h ⊢
  linarith

/-- Exact scaled squared distance `|2^16 ur - w * u0|^2` (zero rounding inside!). -/
def sqDist16 (w u0 ur : ℤ × ℤ) : ℕ :=
  ((65536 * ur.1 - (w.1 * u0.1 - w.2 * u0.2)).natAbs) ^ 2 +
  ((65536 * ur.2 - (w.1 * u0.2 + w.2 * u0.1)).natAbs) ^ 2

theorem sqDist16_cast (w u0 ur : ℤ × ℤ) :
    (sqDist16 w u0 ur : ℝ) = (65536 : ℝ) ^ 2 * ‖toC 0 ur - toC 16 w * toC 0 u0‖ ^ 2 := by
  have hnorm : ‖toC 0 ur - toC 16 w * toC 0 u0‖ ^ 2 =
      ((ur.1 : ℝ) - ((w.1 : ℝ) / 65536 * (u0.1 : ℝ) - (w.2 : ℝ) / 65536 * (u0.2 : ℝ))) ^ 2 +
      ((ur.2 : ℝ) - ((w.1 : ℝ) / 65536 * (u0.2 : ℝ) + (w.2 : ℝ) / 65536 * (u0.1 : ℝ))) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [toC, pow_zero, div_one, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im]
    norm_num; ring
  have ha1 : ((65536 * ur.1 - (w.1 * u0.1 - w.2 * u0.2)).natAbs : ℝ) ^ 2 =
      (65536 * (ur.1 : ℝ) - ((w.1 : ℝ) * (u0.1 : ℝ) - (w.2 : ℝ) * (u0.2 : ℝ))) ^ 2 := by
    rw [← Int.cast_natCast, ← Int.cast_pow, Int.natAbs_sq, Int.cast_pow]; push_cast; ring
  have ha2 : ((65536 * ur.2 - (w.1 * u0.2 + w.2 * u0.1)).natAbs : ℝ) ^ 2 =
      (65536 * (ur.2 : ℝ) - ((w.1 : ℝ) * (u0.2 : ℝ) + (w.2 : ℝ) * (u0.1 : ℝ))) ^ 2 := by
    rw [← Int.cast_natCast, ← Int.cast_pow, Int.natAbs_sq, Int.cast_pow]; push_cast; ring
  unfold sqDist16; push_cast; rw [ha1, ha2, hnorm]; ring

/-- Concrete computable `argMin` on `ℕ → ℕ` matching `PhaseRec.argMinNat`. -/
def argMinNatInt (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | m + 1 =>
    if m = 0 then 0
    else
      let best := argMinNatInt f m
      if f m < f best then m else best

theorem argMinNatInt_eq_argMinNat (f : ℕ → ℕ) (g : ℕ → ℝ) {c : ℝ} (hc : 0 < c)
    (hfg : ∀ k, (f k : ℝ) = c * g k) : ∀ m, argMinNatInt f m = argMinNat g m
  | 0 => rfl
  | m + 1 => by
    unfold argMinNatInt argMinNat
    dsimp only
    by_cases h0 : m = 0
    · simp only [h0, ↓reduceIte]
    · simp only [h0, ↓reduceIte]
      rw [argMinNatInt_eq_argMinNat f g hc hfg m]
      set best := argMinNat g m
      have hiff : f m < f best ↔ g m < g best := by
        constructor
        · intro h
          have hR : (f m : ℝ) < (f best : ℝ) := by exact_mod_cast h
          rw [hfg m, hfg best] at hR
          exact lt_of_mul_lt_mul_left hR hc.le
        · intro h
          have hR : (f m : ℝ) < (f best : ℝ) := by
            rw [hfg m, hfg best]; exact mul_lt_mul_of_pos_left h hc
          exact_mod_cast hR
      by_cases hlt : f m < f best
      · rw [if_pos hlt, if_pos (hiff.mp hlt)]
      · rw [if_neg hlt, if_neg (fun h => hlt (hiff.mpr h))]

/-- Exact integer Step 1 (`r = 1`) of 16th-root phase recovery. -/
def phaseRecInitF (u0 u1 : ℤ × ℤ) : ℕ :=
  argMinNatInt (fun k => sqDist16 (e16Tab k) u0 u1) 16

/-- Exact integer inductive step (`r → r + 1`) of 16th-root phase recovery. -/
def phaseRecStepF (u0 ur1 : ℤ × ℤ) (r q : ℕ) : ℕ :=
  let t := argMinNatInt (fun j => sqDist16 (e16Tab ((2 * q + j + 12) % 16)) u0 ur1) 9
  (2 * q + t + 2 ^ (r + 4) - 4) % 2 ^ (r + 4)

/-- Exact integer `R`-step recovery returning `q_R ∈ [0, 2^(R + 3))`. -/
def phaseRecQF (U : ℕ → ℤ × ℤ) : ℕ → ℕ
  | 0 => 0
  | 1 => phaseRecInitF (U 0) (U 1)
  | r + 2 => phaseRecStepF (U 0) (U (r + 2)) (r + 1) (phaseRecQF U (r + 1))

/-- Exact integer final index recovery `phaseRecF P R U ∈ [0, P)`. -/
def phaseRecF (P R : ℕ) (U : ℕ → ℤ × ℤ) : ℕ :=
  ((P * phaseRecQF U R + 2 ^ (R + 2)) / 2 ^ (R + 3)) % P

theorem phaseRecF_eq_phaseRecIdx (P R : ℕ) (U : ℕ → ℤ × ℤ) :
    phaseRecF P R U =
      phaseRecIdx (fun k : Fin 16 => toC 16 (e16Tab k.val)) P R (fun r => toC 0 (U r)) := by
  have hQ : ∀ r, phaseRecQF U r = phaseRecQ (fun k : Fin 16 => toC 16 (e16Tab k.val)) (fun i => toC 0 (U i)) r := by
    intro r
    induction r with
    | zero => rfl
    | succ m ih =>
      cases m with
      | zero =>
        unfold phaseRecQF phaseRecQ phaseRecInitF phaseRecInit
        exact argMinNatInt_eq_argMinNat _ _ (by norm_num : (0 : ℝ) < 65536 ^ 2) (fun k => by
          simpa [e16Tab, Nat.mod_mod] using sqDist16_cast (e16Tab k) (U 0) (U 1)) 16
      | succ k =>
        unfold phaseRecQF phaseRecQ phaseRecStepF phaseRecStep
        rw [ih]
        set q := phaseRecQ (fun k : Fin 16 => toC 16 (e16Tab k.val)) (fun i => toC 0 (U i)) (k + 1)
        have harg : argMinNatInt (fun j => sqDist16 (e16Tab ((2 * q + j + 12) % 16)) (U 0) (U (k + 2))) 9 =
            argMinNat (fun j => ‖toC 0 (U (k + 2)) -
              toC 16 (e16Tab ((2 * q + j + 12) % 16)) * toC 0 (U 0)‖ ^ 2) 9 :=
          argMinNatInt_eq_argMinNat _ _ (by norm_num : (0 : ℝ) < 65536 ^ 2) (fun j => by
            exact sqDist16_cast (e16Tab ((2 * q + j + 12) % 16)) (U 0) (U (k + 2))) 9
        dsimp only
        rw [harg]
  unfold phaseRecF phaseRecIdx
  rw [hQ R]

/-- **Integer Phase Recovery Soundness** (direct corollary of `phaseRecIdx_eq`):
if `‖toC 0 (U r) - e((c0 + crPh r) l / P) * H‖ ≤ ‖H‖ / 20` for all `r ≤ R`,
then `phaseRecF P R U = l` EXACTLY! -/
theorem phaseRecF_sound {P R l : ℕ} {H : ℂ} {c0 : ZMod P} {U : ℕ → ℤ × ℤ}
    (hP : 2 ≤ P) (hl : l < P) (hR : 1 ≤ R) (hPR : P ≤ 2 ^ (R + 1)) (hH : 0 < ‖H‖)
    (hErr : ∀ r ≤ R, ‖toC 0 (U r) - H * cis1 ((((c0.val + crPh r) * l : ℕ) : ℝ) / (P : ℝ))‖ ≤ ‖H‖ / 20) :
    phaseRecF P R U = l := by
  have hP0 : (0 : ℝ) < P := by exact_mod_cast (show 0 < P by omega)
  rw [phaseRecF_eq_phaseRecIdx]
  set H' : ℂ := H * cis1 (((c0.val * l : ℕ) : ℝ) / (P : ℝ))
  have hH'_norm : ‖H'‖ = ‖H‖ := by dsimp only [H']; rw [norm_mul, norm_cis1, mul_one]
  refine phaseRecIdx_eq hP hl hR hPR (hH'_norm ▸ hH) e16Tab_err ?_ ?_
  · have h0 := hErr 0 (Nat.zero_le R)
    simpa [H', crPh, hH'_norm, norm_cis1] using h0
  · intro r hr1 hr2
    have hr := hErr r hr2
    have hcr : crPh r = 2 ^ (r - 1) := by unfold crPh; rw [if_neg (by omega)]
    rw [hcr] at hr
    have hcis : H * cis1 ((((c0.val + 2 ^ (r - 1)) * l : ℕ) : ℝ) / (P : ℝ)) =
        cis1 ((((2 ^ (r - 1) % P) * l : ℕ) : ℝ) / (P : ℝ)) * H' := by
      dsimp only [H']
      have hdm := (Nat.div_add_mod (2 ^ (r - 1)) P).symm
      have hcast : ((2 ^ (r - 1) : ℕ) : ℝ) = (P : ℝ) * ((2 ^ (r - 1) / P : ℕ) : ℝ) + ((2 ^ (r - 1) % P : ℕ) : ℝ) := by
        exact_mod_cast hdm
      have heq : (((c0.val + 2 ^ (r - 1)) * l : ℕ) : ℝ) / (P : ℝ) =
          (((2 ^ (r - 1) % P) * l : ℕ) : ℝ) / (P : ℝ) + ((c0.val * l : ℕ) : ℝ) / (P : ℝ) +
            ((((2 ^ (r - 1) / P) * l : ℕ) : ℤ) : ℝ) := by
        rw [Nat.cast_mul, Nat.cast_add, hcast, Int.cast_natCast, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul]
        field_simp [hP0.ne']; ring
      rw [heq, cis1_add_int, cis1_add]; ring
    rw [← hcis, hH'_norm]
    exact hr

/-! ## 3. Discrete `2n`-Term Taylor NUFFT (`nufft1DF`) & Tight Error Analysis -/

/-- One Taylor-coefficient advance `(re, im) ↦ (i * u / (d + 1)) * (re, im)` at scale `2^F`. -/
def nufftTermStep (F d : ℕ) (t : ℕ × ℤ × ℤ × ℤ) : ℕ × ℤ × ℤ × ℤ :=
  let den : ℤ := (((d + 1 : ℕ) : ℤ) * (2 ^ F : ℤ))
  (t.1, t.2.1, (-t.2.2.2 * t.2.1) / den, (t.2.2.1 * t.2.1) / den)

/-- Bin a list of `(p, u, re, im)` terms into a `2^κ` complex array. -/
def nufftBin (κ : ℕ) (cur : List (ℕ × ℤ × ℤ × ℤ)) : Fin (2 ^ κ) → ℤ × ℤ :=
  fun p => cur.foldl (fun acc t => if t.1 = p.val then (acc.1 + t.2.2.1, acc.2 + t.2.2.2) else acc) (0, 0)

/-- One Taylor degree iteration of `nufft1DF`. -/
def nufftIter (F κ m : ℕ) (hm : m ≤ 2 ^ κ)
    (st : List (ℕ × ℤ × ℤ × ℤ) × (Fin m → ℤ × ℤ) × (Fin m → ℤ)) (d : ℕ) :
    List (ℕ × ℤ × ℤ × ℤ) × (Fin m → ℤ × ℤ) × (Fin m → ℤ) :=
  let cur := st.1
  let out := st.2.1
  let hPow := st.2.2
  let Y := fftF F κ (nufftBin κ cur)
  let out' : Fin m → ℤ × ℤ := fun h =>
    let yh := Y ⟨h.val, lt_of_lt_of_le h.isLt hm⟩
    ((out h).1 + (yh.1 * hPow h) / (2 ^ F : ℤ), (out h).2 + (yh.2 * hPow h) / (2 ^ F : ℤ))
  let hPow' : Fin m → ℤ := fun h => (hPow h * (h.val : ℤ)) / (m : ℤ)
  let cur' := cur.map (nufftTermStep F d)
  (cur', out', hPow')

/-- Complete fixed-point `M_tay`-term Taylor NUFFT (`nufft1DF`). -/
def nufft1DF (F κ m M_tay : ℕ) (hm : m ≤ 2 ^ κ) (terms : List (ℕ × ℤ × ℤ × ℤ)) : Fin m → ℤ × ℤ :=
  ((List.range M_tay).foldl (nufftIter F κ m hm) (terms, fun _ => (0, 0), fun _ => (2 ^ F : ℤ))).2.1

private lemma int_ediv_err_hs (a : ℤ) {d : ℤ} (hd : 0 < d) :
    |((a / d : ℤ) : ℝ) - (a : ℝ) / (d : ℝ)| ≤ 1 := by
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hdm : d * (a / d) + a % d = a := Int.mul_ediv_add_emod a d
  have hdmR : (d : ℝ) * ((a / d : ℤ) : ℝ) + ((a % d : ℤ) : ℝ) = (a : ℝ) := by exact_mod_cast hdm
  have hnn : (0 : ℝ) ≤ ((a % d : ℤ) : ℝ) := by exact_mod_cast Int.emod_nonneg a (ne_of_gt hd)
  have hlt : ((a % d : ℤ) : ℝ) < (d : ℝ) := by exact_mod_cast Int.emod_lt_of_pos a hd
  have heq : ((a / d : ℤ) : ℝ) - (a : ℝ) / (d : ℝ) = -(((a % d : ℤ) : ℝ) / (d : ℝ)) := by
    field_simp [hdR.ne']; linarith
  rw [heq, abs_neg, abs_of_nonneg (div_nonneg hnn hdR.le), div_le_one hdR]
  exact hlt.le

private lemma toC_nufftBin (F κ : ℕ) (cur : List (ℕ × ℤ × ℤ × ℤ)) (p : Fin (2 ^ κ)) :
    toC F (nufftBin κ cur p) = (cur.map fun t => if t.1 = p.val then toC F (t.2.2.1, t.2.2.2) else 0).sum := by
  have hgen : ∀ (l : List (ℕ × ℤ × ℤ × ℤ)) (acc : ℤ × ℤ),
      toC F (l.foldl (fun a t => if t.1 = p.val then (a.1 + t.2.2.1, a.2 + t.2.2.2) else a) acc) =
      toC F acc + (l.map fun t => if t.1 = p.val then toC F (t.2.2.1, t.2.2.2) else 0).sum := by
    intro l; induction l with
    | nil => intro acc; simp
    | cons t rest ih =>
      intro acc; simp only [List.foldl_cons, List.map_cons, List.sum_cons]
      split_ifs with hp
      · rw [ih]
        have hadd : toC F (acc.1 + t.2.2.1, acc.2 + t.2.2.2) = toC F acc + toC F (t.2.2.1, t.2.2.2) := by
          apply Complex.ext <;> simp [toC, add_div]
        rw [hadd]; ring
      · rw [ih]; ring
  have h0 : toC F (0, 0) = 0 := by apply Complex.ext <;> simp [toC]
  simpa [nufftBin, h0] using hgen cur (0, 0)

private lemma dft_bin_eq_list_sum {κ : ℕ} {α : Type} (l : List α) (pf : α → ℕ) (hf : α → ℂ)
    (hplt : ∀ a ∈ l, pf a < 2 ^ κ) (h : Fin (2 ^ κ)) :
    dft κ (fun p => (l.map fun a => if pf a = p.val then hf a else 0).sum) h =
      (l.map fun a => hf a * cis1 (((pf a * h.val : ℕ) : ℝ) / 2 ^ κ)).sum := by
  induction l with
  | nil => simp [dft]
  | cons a rest ih =>
    simp only [List.map_cons, List.sum_cons]
    have ha_lt : pf a < 2 ^ κ := hplt a List.mem_cons_self
    have hrest_lt : ∀ b ∈ rest, pf b < 2 ^ κ := fun b hb => hplt b (List.mem_cons_of_mem _ hb)
    unfold dft at ih ⊢
    have hsplit : ∑ p : Fin (2 ^ κ),
        ((if pf a = p.val then hf a else 0) + (rest.map fun b => if pf b = p.val then hf b else 0).sum) *
          cis1 (((p.val * h.val : ℕ) : ℝ) / 2 ^ κ) =
        (∑ p : Fin (2 ^ κ), (if pf a = p.val then hf a else 0) * cis1 (((p.val * h.val : ℕ) : ℝ) / 2 ^ κ)) +
        (∑ p : Fin (2 ^ κ), (rest.map fun b => if pf b = p.val then hf b else 0).sum *
          cis1 (((p.val * h.val : ℕ) : ℝ) / 2 ^ κ)) := by
      rw [← sum_add_distrib]; refine sum_congr rfl fun p _ => add_mul _ _ _
    rw [hsplit, ih hrest_lt]
    congr 1
    let p0 : Fin (2 ^ κ) := ⟨pf a, ha_lt⟩
    rw [Finset.sum_eq_single p0]
    · simp [p0]
    · intro p _ hne
      have hne' : pf a ≠ p.val := fun heq => hne (Fin.ext heq.symm)
      simp [hne']
    · intro hnot; exact absurd (mem_univ p0) hnot

/-- `hPow` exact fixed-point induction: at step `d`, `|hPow_d(h) / 2^F - (h / m)^d| ≤ d / 2^F`
and `0 ≤ hPow_d(h) ≤ 2^F`. -/
private lemma hPow_step_err (F m : ℕ) (hm : 0 < m) (h : Fin m) :
    ∀ d : ℕ,
      let v := (List.range d).foldl (fun acc _ => (acc * (h.val : ℤ)) / (m : ℤ)) (2 ^ F : ℤ)
      0 ≤ v ∧ v ≤ (2 ^ F : ℤ) ∧ |((v : ℝ) / 2 ^ F) - ((h.val : ℝ) / (m : ℝ)) ^ d| ≤ (d : ℝ) / 2 ^ F := by
  have h2F : (0 : ℝ) < 2 ^ F := by positivity
  have hmZ : (0 : ℤ) < m := by exact_mod_cast hm
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hlt1 : (h.val : ℝ) / (m : ℝ) ≤ 1 := (div_le_one hmR).mpr (by exact_mod_cast h.isLt.le)
  intro d; induction d with
  | zero =>
    simp only [List.range_zero, List.foldl_nil, pow_zero, Nat.cast_zero, zero_div]
    refine ⟨by positivity, le_rfl, ?_⟩
    rw [Int.cast_pow, Int.cast_ofNat, div_self h2F.ne', sub_self, abs_zero]
  | succ d ih =>
    obtain ⟨hv0, hvle, herr⟩ := ih
    set v := (List.range d).foldl (fun acc _ => (acc * (h.val : ℤ)) / (m : ℤ)) (2 ^ F : ℤ)
    have hfold : (List.range (d + 1)).foldl (fun acc _ => (acc * (h.val : ℤ)) / (m : ℤ)) (2 ^ F : ℤ) =
        (v * (h.val : ℤ)) / (m : ℤ) := by
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    rw [hfold]
    refine ⟨Int.ediv_nonneg (mul_nonneg hv0 (Int.natCast_nonneg _)) hmZ.le, ?_, ?_⟩
    · have hhm : (h.val : ℤ) ≤ (m : ℤ) := by exact_mod_cast h.isLt.le
      have hmul : v * (h.val : ℤ) ≤ (2 ^ F : ℤ) * (m : ℤ) := mul_le_mul hvle hhm (Int.natCast_nonneg _) (by positivity)
      have hdm := Int.mul_ediv_add_emod (v * (h.val : ℤ)) (m : ℤ)
      have hnn := Int.emod_nonneg (v * (h.val : ℤ)) hmZ.ne'
      nlinarith only [hmul, hdm, hnn, hmZ]
    · have hdiv := int_ediv_err_hs (v * (h.val : ℤ)) hmZ
      have h1 : |(((v * (h.val : ℤ)) / (m : ℤ) : ℤ) : ℝ) / 2 ^ F -
          ((v : ℝ) / 2 ^ F) * ((h.val : ℝ) / (m : ℝ))| ≤ 1 / 2 ^ F := by
        have heq : (((v * (h.val : ℤ)) / (m : ℤ) : ℤ) : ℝ) / 2 ^ F -
            ((v : ℝ) / 2 ^ F) * ((h.val : ℝ) / (m : ℝ)) =
            ((((v * (h.val : ℤ)) / (m : ℤ) : ℤ) : ℝ) - ((v * (h.val : ℤ) : ℤ) : ℝ) / (m : ℝ)) / 2 ^ F := by
          push_cast; field_simp [h2F.ne', hmR.ne']
        rw [heq, abs_div, abs_of_pos h2F]
        exact div_le_div_of_nonneg_right hdiv h2F.le
      have h2 : |((v : ℝ) / 2 ^ F) * ((h.val : ℝ) / (m : ℝ)) - ((h.val : ℝ) / (m : ℝ)) ^ (d + 1)| ≤ (d : ℝ) / 2 ^ F := by
        rw [pow_succ, ← sub_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (h.val : ℝ) / (m : ℝ))]
        exact (mul_le_mul_of_nonneg_left hlt1 (abs_nonneg _)).trans (by linarith)
      have htri := abs_add_le
        ((((v * (h.val : ℤ)) / (m : ℤ) : ℤ) : ℝ) / 2 ^ F - ((v : ℝ) / 2 ^ F) * ((h.val : ℝ) / (m : ℝ)))
        (((v : ℝ) / 2 ^ F) * ((h.val : ℝ) / (m : ℝ)) - ((h.val : ℝ) / (m : ℝ)) ^ (d + 1))
      have hcomb : (((v * (h.val : ℤ)) / (m : ℤ) : ℤ) : ℝ) / 2 ^ F - ((h.val : ℝ) / (m : ℝ)) ^ (d + 1) =
          ((((v * (h.val : ℤ)) / (m : ℤ) : ℤ) : ℝ) / 2 ^ F - ((v : ℝ) / 2 ^ F) * ((h.val : ℝ) / (m : ℝ))) +
          (((v : ℝ) / 2 ^ F) * ((h.val : ℝ) / (m : ℝ)) - ((h.val : ℝ) / (m : ℝ)) ^ (d + 1)) := by ring
      rw [hcomb, Nat.cast_add, Nat.cast_one, add_div]
      linarith

/-- Single-term Taylor recurrence error induction when `|uEx| ≤ 2` and `δu ≤ 1`:
`‖toC F cur_d - βEx * (i * uEx)^d / d!‖ ≤ 5 δ_β + (d + 1) (2 B_β δ_u + 2 / 2^F)` for all `d`! -/
private lemma nufftTermStep_err {F : ℕ} {t0 : ℕ × ℤ × ℤ × ℤ} {βEx : ℂ} {uEx Bβ δβ δu : ℝ}
    (hBβ : ‖βEx‖ ≤ Bβ) (hBβ0 : 0 ≤ Bβ) (hδβ0 : 0 ≤ δβ) (hδu0 : 0 ≤ δu) (hδu1 : δu ≤ 1)
    (hu_bd : |uEx| ≤ 2) (hu_err : |(t0.2.1 : ℝ) / 2 ^ F - uEx| ≤ δu)
    (h0_err : ‖toC F (t0.2.2.1, t0.2.2.2) - βEx‖ ≤ δβ) :
    ∀ d : ℕ,
      let td := (List.range d).foldl (fun acc j => nufftTermStep F j acc) t0
      td.1 = t0.1 ∧ td.2.1 = t0.2.1 ∧
      ‖toC F (td.2.2.1, td.2.2.2) - βEx * (Complex.I * (uEx : ℂ)) ^ d / (d.factorial : ℂ)‖ ≤
        5 * δβ + ((d : ℝ) + 1) * (2 * Bβ * δu + 2 / 2 ^ F) := by
  have h2F : (0 : ℝ) < 2 ^ F := by positivity
  set δstep : ℝ := 2 * Bβ * δu + 2 / 2 ^ F
  have hδstep0 : 0 ≤ δstep := by positivity
  have hu_t_bd : |(t0.2.1 : ℝ) / 2 ^ F| ≤ 3 := by
    have h1 := abs_sub_abs_le_abs_sub ((t0.2.1 : ℝ) / 2 ^ F) uEx
    linarith
  have hpow_fac : ∀ d : ℕ, (2 : ℝ) ^ d / (d.factorial : ℝ) ≤ 2 := by
    intro d; induction d with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, Nat.factorial_succ, Nat.cast_mul, mul_comm ((k + 1 : ℕ) : ℝ), mul_div_mul_comm]
      by_cases hk0 : k = 0
      · subst hk0; norm_num
      · have hk1 : (2 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast (show 2 ≤ k + 1 by omega)
        have hstep : (2 : ℝ) / ((k + 1 : ℕ) : ℝ) ≤ 1 := (div_le_one (by positivity)).mpr hk1
        exact (mul_le_mul ih hstep (by positivity) (by norm_num)).trans (by norm_num)
  let eb : ℕ → ℝ
    | 0 => δβ
    | 1 => 3 * δβ + δstep
    | k + 2 => 5 * δβ + ((k + 3 : ℕ) : ℝ) * δstep
  have hstr : ∀ d : ℕ,
      let td := (List.range d).foldl (fun acc j => nufftTermStep F j acc) t0
      td.1 = t0.1 ∧ td.2.1 = t0.2.1 ∧
      ‖toC F (td.2.2.1, td.2.2.2) - βEx * (Complex.I * (uEx : ℂ)) ^ d / (d.factorial : ℂ)‖ ≤ eb d := by
    intro d; induction d with
    | zero =>
      refine ⟨rfl, rfl, ?_⟩
      simpa [eb] using h0_err
    | succ d ih =>
      obtain ⟨hp, hu, herr⟩ := ih
      set td := (List.range d).foldl (fun acc j => nufftTermStep F j acc) t0
      have hfold : (List.range (d + 1)).foldl (fun acc j => nufftTermStep F j acc) t0 = nufftTermStep F d td := by
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      rw [hfold]
      refine ⟨by simpa [nufftTermStep] using hp, by simpa [nufftTermStep] using hu, ?_⟩
      set curEx : ℂ := βEx * (Complex.I * (uEx : ℂ)) ^ d / (d.factorial : ℂ)
      set nextEx : ℂ := βEx * (Complex.I * (uEx : ℂ)) ^ (d + 1) / ((d + 1).factorial : ℂ)
      have hnext_eq : nextEx = ((Complex.I * (uEx : ℂ)) / ((d + 1 : ℕ) : ℂ)) * curEx := by
        dsimp only [nextEx, curEx]
        rw [pow_succ, Nat.factorial_succ, Nat.cast_mul]; ring
      have hcurEx_bd : ‖curEx‖ ≤ 2 * Bβ := by
        dsimp only [curEx]
        rw [norm_div, norm_mul, norm_pow, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
          Real.norm_eq_abs, Complex.norm_natCast]
        calc ‖βEx‖ * |uEx| ^ d / (d.factorial : ℝ)
            ≤ Bβ * (2 : ℝ) ^ d / (d.factorial : ℝ) := by
              refine div_le_div_of_nonneg_right (mul_le_mul hBβ (pow_le_pow_left₀ (abs_nonneg _) hu_bd d)
                (by positivity) hBβ0) (by positivity)
          _ = Bβ * ((2 : ℝ) ^ d / (d.factorial : ℝ)) := by ring
          _ ≤ Bβ * 2 := mul_le_mul_of_nonneg_left (hpow_fac d) hBβ0
          _ = 2 * Bβ := by ring
      set denZ : ℤ := ((d + 1 : ℕ) : ℤ) * (2 ^ F : ℤ)
      have hdenZ : 0 < denZ := by dsimp only [denZ]; positivity
      have hd1_pos : (0 : ℝ) < ((d + 1 : ℕ) : ℝ) := by positivity
      have hd1_ge1 : (1 : ℝ) ≤ ((d + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos d
      have hfl_err : ‖toC F ((nufftTermStep F d td).2.2.1, (nufftTermStep F d td).2.2.2) -
          (Complex.I * (((t0.2.1 : ℝ) / 2 ^ F : ℝ) : ℂ) / ((d + 1 : ℕ) : ℂ)) *
            toC F (td.2.2.1, td.2.2.2)‖ ≤ 2 / 2 ^ F := by
        refine (toC_sub_norm F _ _).trans (div_le_div_of_nonneg_right ?_ h2F.le)
        have hre : 2 ^ F * ((Complex.I * (((t0.2.1 : ℝ) / 2 ^ F : ℝ) : ℂ) / ((d + 1 : ℕ) : ℂ)) *
            toC F (td.2.2.1, td.2.2.2)).re = ((-td.2.2.2 * t0.2.1 : ℤ) : ℝ) / (denZ : ℝ) := by
          rw [← Complex.ofReal_natCast (d + 1)]
          simp only [toC, Complex.mul_re, Complex.mul_im, Complex.div_ofReal_re, Complex.div_ofReal_im,
            Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
          dsimp only [denZ]; push_cast; field_simp [h2F.ne', hd1_pos.ne']; ring
        have him : 2 ^ F * ((Complex.I * (((t0.2.1 : ℝ) / 2 ^ F : ℝ) : ℂ) / ((d + 1 : ℕ) : ℂ)) *
            toC F (td.2.2.1, td.2.2.2)).im = ((td.2.2.1 * t0.2.1 : ℤ) : ℝ) / (denZ : ℝ) := by
          rw [← Complex.ofReal_natCast (d + 1)]
          simp only [toC, Complex.mul_re, Complex.mul_im, Complex.div_ofReal_re, Complex.div_ofReal_im,
            Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
          dsimp only [denZ]; push_cast; field_simp [h2F.ne', hd1_pos.ne']; ring
        rw [hre, him]
        dsimp only [nufftTermStep]; rw [hu]
        have hf1 := int_ediv_err_hs (-td.2.2.2 * t0.2.1) hdenZ
        have hf2 := int_ediv_err_hs (td.2.2.1 * t0.2.1) hdenZ
        linarith
      -- Triangle decomposition into floor error + propagated error + `u` quantization error
      have hdecomp : toC F ((nufftTermStep F d td).2.2.1, (nufftTermStep F d td).2.2.2) - nextEx =
          (toC F ((nufftTermStep F d td).2.2.1, (nufftTermStep F d td).2.2.2) -
            (Complex.I * (((t0.2.1 : ℝ) / 2 ^ F : ℝ) : ℂ) / ((d + 1 : ℕ) : ℂ)) * toC F (td.2.2.1, td.2.2.2)) +
          ((Complex.I * (((t0.2.1 : ℝ) / 2 ^ F : ℝ) : ℂ) / ((d + 1 : ℕ) : ℂ)) * (toC F (td.2.2.1, td.2.2.2) - curEx) +
           (Complex.I * ((((t0.2.1 : ℝ) / 2 ^ F - uEx : ℝ) : ℂ)) / ((d + 1 : ℕ) : ℂ)) * curEx) := by
        rw [hnext_eq]; push_cast; ring
      have ht1 : ‖(Complex.I * (((t0.2.1 : ℝ) / 2 ^ F : ℝ) : ℂ) / ((d + 1 : ℕ) : ℂ)) *
          (toC F (td.2.2.1, td.2.2.2) - curEx)‖ ≤ (3 / ((d + 1 : ℕ) : ℝ)) * eb d := by
        rw [norm_mul, norm_div, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
          Complex.norm_natCast]
        exact mul_le_mul (div_le_div_of_nonneg_right hu_t_bd hd1_pos.le) herr (norm_nonneg _) (by positivity)
      have ht2 : ‖(Complex.I * ((((t0.2.1 : ℝ) / 2 ^ F - uEx : ℝ) : ℂ)) / ((d + 1 : ℕ) : ℂ)) * curEx‖ ≤
          2 * Bβ * δu := by
        rw [norm_mul, norm_div, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
          Complex.norm_natCast]
        calc |(t0.2.1 : ℝ) / 2 ^ F - uEx| / ((d + 1 : ℕ) : ℝ) * ‖curEx‖
            ≤ δu * (2 * Bβ) :=
              mul_le_mul ((div_le_div_of_nonneg_right hu_err hd1_pos.le).trans (div_le_self hδu0 hd1_ge1))
                hcurEx_bd (norm_nonneg _) hδu0
          _ = 2 * Bβ * δu := by ring
      have htot : ‖toC F ((nufftTermStep F d td).2.2.1, (nufftTermStep F d td).2.2.2) - nextEx‖ ≤
          (3 / ((d + 1 : ℕ) : ℝ)) * eb d + δstep := by
        rw [hdecomp]
        refine (norm_add_le _ _).trans ?_
        refine (add_le_add hfl_err (norm_add_le _ _)).trans ?_
        dsimp only [δstep]; linarith only [ht1, ht2]
      refine htot.trans ?_
      cases d with
      | zero =>
        simp only [Nat.cast_zero, zero_add, div_one, eb]; linarith
      | succ k =>
        cases k with
        | zero =>
          simp only [eb]; norm_num; linarith
        | succ m =>
          have hle1 : 3 / ((m + 2 + 1 : ℕ) : ℝ) ≤ 1 :=
            (div_le_one (by positivity)).mpr (by exact_mod_cast (show 3 ≤ m + 2 + 1 by omega))
          have heb_nn : 0 ≤ eb (m + 2) := by dsimp only [eb]; positivity
          have h1 : (3 / ((m + 2 + 1 : ℕ) : ℝ)) * eb (m + 2) ≤ 1 * eb (m + 2) :=
            mul_le_mul_of_nonneg_right hle1 heb_nn
          have h2 : eb (m + 2) + δstep = eb (m + 3) := by dsimp only [eb]; push_cast; ring
          linarith only [h1, h2]
  intro d
  obtain ⟨h1, h2, h3⟩ := hstr d
  refine ⟨h1, h2, h3.trans ?_⟩
  cases d with
  | zero => simp only [eb, Nat.cast_zero, zero_add, one_mul]; linarith only [hδβ0, hδstep0]
  | succ k =>
    cases k with
    | zero =>
      simp only [eb, Nat.cast_one]
      dsimp only [δstep]; linarith only [hδβ0, hδstep0]
    | succ m =>
      have heq : eb (m + 2) = 5 * δβ + (((m + 2 : ℕ) : ℝ) + 1) * δstep := by
        dsimp only [eb]; push_cast; ring
      rw [heq]

/-- Exact NUFFT evaluation target for `nufft1DF`. -/
noncomputable def nufftExact {α : Type} (κ m : ℕ) (raw : List α)
    (pEx : α → ℕ) (uEx : α → ℝ) (βEx : α → ℂ) (h : Fin m) : ℂ :=
  (raw.map fun a =>
    βEx a * cis1 (((pEx a * h.val : ℕ) : ℝ) / 2 ^ κ) *
      Complex.exp (Complex.I * (uEx a : ℂ) * (((h.val : ℝ) / (m : ℝ) : ℝ) : ℂ))).sum

private lemma exp_two_le_sixteen : Real.exp 2 ≤ 16 := by
  have h1 : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) := by
    linarith [Real.add_one_le_exp (-(1 / 2 : ℝ))]
  have h2 : Real.exp (1 / 2 : ℝ) ≤ 2 := by
    have hm := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (1 / 2 : ℝ)).le
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at hm
    linarith
  have h4 := pow_le_pow_left₀ (Real.exp_pos _).le h2 4
  rw [← Real.exp_nat_mul] at h4
  norm_num at h4; exact h4

/-- **Complete Fixed-Point NUFFT Error Bound (`nufft1DF_err`)**:
Combines `nufftTermStep_err`, `fftF_err`, `hPow_step_err`, `norm_exp_sub_taylor_le`,
and `pow_div_factorial_le`. -/
theorem nufft1DF_err {α : Type} {F κ m M_tay : ℕ}
    (hF : 8 ≤ F) (hκ : 60 * κ * κ ≤ 2 ^ F) (hm_pos : 0 < m) (hm_le : m ≤ 2 ^ κ)
    (raw : List α) (toTerm : α → ℕ × ℤ × ℤ × ℤ)
    (pEx : α → ℕ) (uEx : α → ℝ) (βEx : α → ℂ)
    {Bβ δβ δu : ℝ} (hBβ0 : 0 ≤ Bβ) (hδβ0 : 0 ≤ δβ) (hδu0 : 0 ≤ δu) (hδu1 : δu ≤ 1)
    (hp : ∀ a ∈ raw, (toTerm a).1 = pEx a ∧ pEx a < 2 ^ κ)
    (hBβ : ∀ a ∈ raw, ‖βEx a‖ ≤ Bβ)
    (hu_bd : ∀ a ∈ raw, |uEx a| ≤ 2)
    (hu_err : ∀ a ∈ raw, |((toTerm a).2.1 : ℝ) / 2 ^ F - uEx a| ≤ δu)
    (hβ_err : ∀ a ∈ raw, ‖toC F ((toTerm a).2.2.1, (toTerm a).2.2.2) - βEx a‖ ≤ δβ)
    (h : Fin m) :
    let R : ℝ := (raw.length : ℝ)
    let E_term : ℝ := 5 * δβ + (M_tay : ℝ) * (2 * Bβ * δu + 2 / 2 ^ F)
    ‖toC F (nufft1DF F κ m M_tay hm_le (raw.map toTerm) h) - nufftExact κ m raw pEx uEx βEx h‖ ≤
      (M_tay : ℝ) * (2 * R * E_term + (60 * (κ : ℝ) ^ 2 / 2 ^ F) * (2 * R * Bβ) +
        4 * (2 : ℝ) ^ κ / 2 ^ F + (2 * R * Bβ) * ((M_tay : ℝ) / 2 ^ F) + 2 / 2 ^ F) +
      R * Bβ * 16 * ((1 / 2 : ℝ) ^ M_tay * 2 ^ 24) := by
  intro R E_term
  have h2F : (0 : ℝ) < 2 ^ F := by positivity
  have h2Fz : (0 : ℤ) < 2 ^ F := by positivity
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm_pos
  have hh_le1 : (h.val : ℝ) / (m : ℝ) ≤ 1 := (div_le_one hmR).mpr (by exact_mod_cast h.isLt.le)
  have hpow_fac : ∀ d : ℕ, (2 : ℝ) ^ d / (d.factorial : ℝ) ≤ 2 := by
    intro d; induction d with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, Nat.factorial_succ, Nat.cast_mul, mul_comm ((k + 1 : ℕ) : ℝ), mul_div_mul_comm]
      by_cases hk0 : k = 0
      · subst hk0; norm_num
      · have hk1 : (2 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast (show 2 ≤ k + 1 by omega)
        have hstep : (2 : ℝ) / ((k + 1 : ℕ) : ℝ) ≤ 1 := (div_le_one (by positivity)).mpr hk1
        exact (mul_le_mul ih hstep (by positivity) (by norm_num)).trans (by norm_num)
  let stepN (d : ℕ) (t : ℕ × ℤ × ℤ × ℤ) : ℕ × ℤ × ℤ × ℤ :=
    (List.range d).foldl (fun acc j => nufftTermStep F j acc) t
  let hPowN (d : ℕ) (h' : Fin m) : ℤ :=
    (List.range d).foldl (fun acc _ => (acc * (h'.val : ℤ)) / (m : ℤ)) (2 ^ F : ℤ)
  let init : List (ℕ × ℤ × ℤ × ℤ) × (Fin m → ℤ × ℤ) × (Fin m → ℤ) :=
    (raw.map toTerm, fun _ => (0, 0), fun _ => (2 ^ F : ℤ))
  let stK (k : ℕ) := (List.range k).foldl (nufftIter F κ m hm_le) init
  let S_d (d : ℕ) : ℂ :=
    (raw.map fun a =>
      (βEx a * (Complex.I * (uEx a : ℂ)) ^ d / (d.factorial : ℂ)) *
        cis1 (((pEx a * h.val : ℕ) : ℝ) / 2 ^ κ)).sum
  set E_step : ℝ := 2 * R * E_term + (60 * (κ : ℝ) ^ 2 / 2 ^ F) * (2 * R * Bβ) +
    4 * (2 : ℝ) ^ κ / 2 ^ F + (2 * R * Bβ) * ((M_tay : ℝ) / 2 ^ F) + 2 / 2 ^ F
  have hst_inv : ∀ k ≤ M_tay,
      (stK k).1 = raw.map (fun a => stepN k (toTerm a)) ∧
      (∀ h', (stK k).2.2 h' = hPowN k h') ∧
      ‖toC F ((stK k).2.1 h) - ∑ d ∈ range k, S_d d * ((((h.val : ℝ) / (m : ℝ) : ℝ) : ℂ) ^ d)‖ ≤
        (k : ℝ) * E_step := by
    intro k; induction k with
    | zero =>
      intro _
      refine ⟨by simp [stK, init, stepN], fun h' => by simp [stK, init, hPowN], ?_⟩
      simp only [stK, init, List.range_zero, List.foldl_nil, range_zero, sum_empty, sub_zero,
        Nat.cast_zero, zero_mul]
      have h0 : toC F (0, 0) = 0 := by apply Complex.ext <;> simp [toC]
      rw [h0, norm_zero]
    | succ k ih =>
      intro hkM
      obtain ⟨hcur, hpow, hout⟩ := ih (by omega)
      have hst_succ : stK (k + 1) = nufftIter F κ m hm_le (stK k) k := by
        dsimp only [stK]; rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      rw [hst_succ]
      refine ⟨?_, ?_, ?_⟩
      · simp only [nufftIter, hcur, List.map_map]
        refine List.map_congr_left fun a _ => ?_
        dsimp only [Function.comp_def, stepN]
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      · intro h'
        simp only [nufftIter, hpow h']
        dsimp only [hPowN]
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      · -- Error of single iteration `d = k < M_tay`
        simp only [nufftIter, hcur, hpow h, sum_range_succ]
        set Xk : Fin (2 ^ κ) → ℂ := fun p =>
          (raw.map fun a => if pEx a = p.val then βEx a * (Complex.I * (uEx a : ℂ)) ^ k / (k.factorial : ℂ) else 0).sum
        set Yk := fftF F κ (nufftBin κ (raw.map fun a => stepN k (toTerm a)))
        set h' : Fin (2 ^ κ) := ⟨h.val, lt_of_lt_of_le h.isLt hm_le⟩
        have hdft_eq : dft κ Xk h' = S_d k :=
          dft_bin_eq_list_sum raw pEx (fun a => βEx a * (Complex.I * (uEx a : ℂ)) ^ k / (k.factorial : ℂ))
            (fun a ha => (hp a ha).2) h'
        -- Sum of input errors over `p : Fin (2^κ)` is `≤ R * E_term`
        have hbin_err : ∑ p : Fin (2 ^ κ), ‖toC F (nufftBin κ (raw.map fun a => stepN k (toTerm a)) p) - Xk p‖ ≤
            R * E_term := by
          have hpt : ∀ p : Fin (2 ^ κ),
              ‖toC F (nufftBin κ (raw.map fun a => stepN k (toTerm a)) p) - Xk p‖ ≤
              (raw.map fun a => if pEx a = p.val then
                ‖toC F ((stepN k (toTerm a)).2.2.1, (stepN k (toTerm a)).2.2.2) -
                  βEx a * (Complex.I * (uEx a : ℂ)) ^ k / (k.factorial : ℂ)‖ else 0).sum := by
            intro p
            rw [toC_nufftBin, List.map_map]
            dsimp only [Xk]
            have hsub_list : ∀ (l : List α) (f g : α → ℂ), (l.map f).sum - (l.map g).sum = (l.map fun a => f a - g a).sum := by
              intro l f g; induction l with
              | nil => simp
              | cons a r ihr => simp only [List.map_cons, List.sum_cons, ← ihr]; ring
            have hnorm_list : ∀ (l : List α) (f : α → ℂ), ‖(l.map f).sum‖ ≤ (l.map fun a => ‖f a‖).sum := by
              intro l f; induction l with
              | nil => simp
              | cons a r ihr => simp only [List.map_cons, List.sum_cons]; exact (norm_add_le _ _).trans (add_le_add le_rfl ihr)
            rw [hsub_list]
            refine (hnorm_list raw _).trans (le_of_eq ?_)
            congr 1; refine List.map_congr_left fun a ha => ?_
            dsimp only [Function.comp_def]
            have hpa : (stepN k (toTerm a)).1 = pEx a := by
              have hte := nufftTermStep_err (hBβ a ha) hBβ0 hδβ0 hδu0 hδu1 (hu_bd a ha) (hu_err a ha) (hβ_err a ha) k
              exact hte.1.trans (hp a ha).1
            rw [hpa]; split_ifs <;> simp
          have hswap : ∀ (l : List α) (g : α → Fin (2 ^ κ) → ℝ),
              ∑ p : Fin (2 ^ κ), (l.map fun a => g a p).sum = (l.map fun a => ∑ p : Fin (2 ^ κ), g a p).sum := by
            intro l g; induction l with
            | nil => simp
            | cons a r ihr => simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib, ihr]
          calc ∑ p : Fin (2 ^ κ), ‖toC F (nufftBin κ (raw.map fun a => stepN k (toTerm a)) p) - Xk p‖
              ≤ ∑ p : Fin (2 ^ κ), (raw.map fun a => if pEx a = p.val then
                  ‖toC F ((stepN k (toTerm a)).2.2.1, (stepN k (toTerm a)).2.2.2) -
                    βEx a * (Complex.I * (uEx a : ℂ)) ^ k / (k.factorial : ℂ)‖ else 0).sum := sum_le_sum fun p _ => hpt p
            _ = (raw.map fun a => ∑ p : Fin (2 ^ κ), if pEx a = p.val then
                  ‖toC F ((stepN k (toTerm a)).2.2.1, (stepN k (toTerm a)).2.2.2) -
                    βEx a * (Complex.I * (uEx a : ℂ)) ^ k / (k.factorial : ℂ)‖ else 0).sum := hswap raw _
            _ ≤ (raw.map fun _ => E_term).sum := by
                have hlm : ∀ (l : List α) (f g : α → ℝ), (∀ a ∈ l, f a ≤ g a) → (l.map f).sum ≤ (l.map g).sum := by
                  intro l f g hfg; induction l with
                  | nil => simp
                  | cons a r ihr =>
                    simp only [List.map_cons, List.sum_cons]
                    exact add_le_add (hfg a List.mem_cons_self) (ihr fun b hb => hfg b (List.mem_cons_of_mem _ hb))
                refine hlm raw _ _ fun a ha => ?_
                let p0 : Fin (2 ^ κ) := ⟨pEx a, (hp a ha).2⟩
                rw [Finset.sum_eq_single p0]
                · simp only [p0, ↓reduceIte]
                  have hte := (nufftTermStep_err (hBβ a ha) hBβ0 hδβ0 hδu0 hδu1 (hu_bd a ha) (hu_err a ha) (hβ_err a ha) k).2.2
                  have hk1_le : ((k : ℝ) + 1) ≤ (M_tay : ℝ) := by exact_mod_cast hkM
                  refine hte.trans ?_
                  dsimp only [E_term]
                  have := mul_le_mul_of_nonneg_right hk1_le (by positivity : 0 ≤ 2 * Bβ * δu + 2 / 2 ^ F)
                  linarith
                · intro p _ hne; rw [if_neg (fun heq => hne (Fin.ext heq.symm))]
                · intro hnot; exact absurd (mem_univ p0) hnot
            _ = R * E_term := by rw [List.map_const', List.sum_replicate, nsmul_eq_mul]
        -- Sum of `‖Xk p‖` is `≤ 2 * R * Bβ` (and `‖S_d k‖ ≤ 2 * R * Bβ`)
        have hterm_bd : ∀ a ∈ raw, ‖βEx a * (Complex.I * (uEx a : ℂ)) ^ k / (k.factorial : ℂ)‖ ≤ 2 * Bβ := by
          intro a ha
          rw [norm_div, norm_mul, norm_pow, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
            Real.norm_eq_abs, Complex.norm_natCast]
          calc ‖βEx a‖ * |uEx a| ^ k / (k.factorial : ℝ)
              ≤ Bβ * (2 : ℝ) ^ k / (k.factorial : ℝ) :=
                div_le_div_of_nonneg_right (mul_le_mul (hBβ a ha) (pow_le_pow_left₀ (abs_nonneg _) (hu_bd a ha) k)
                  (by positivity) hBβ0) (by positivity)
            _ = Bβ * ((2 : ℝ) ^ k / (k.factorial : ℝ)) := by ring
            _ ≤ Bβ * 2 := mul_le_mul_of_nonneg_left (hpow_fac k) hBβ0
            _ = 2 * Bβ := by ring
        have hXk_sum : ∑ p : Fin (2 ^ κ), ‖Xk p‖ ≤ 2 * R * Bβ := by
          have hnorm_list : ∀ (l : List α) (f : α → ℂ), ‖(l.map f).sum‖ ≤ (l.map fun a => ‖f a‖).sum := by
            intro l f; induction l with
            | nil => simp
            | cons a r ihr => simp only [List.map_cons, List.sum_cons]; exact (norm_add_le _ _).trans (add_le_add le_rfl ihr)
          have hswap : ∀ (l : List α) (g : α → Fin (2 ^ κ) → ℝ),
              ∑ p : Fin (2 ^ κ), (l.map fun a => g a p).sum = (l.map fun a => ∑ p : Fin (2 ^ κ), g a p).sum := by
            intro l g; induction l with
            | nil => simp
            | cons a r ihr => simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib, ihr]
          calc ∑ p : Fin (2 ^ κ), ‖Xk p‖
              ≤ ∑ p : Fin (2 ^ κ), (raw.map fun a => ‖if pEx a = p.val then βEx a * (Complex.I * (uEx a : ℂ)) ^ k / (k.factorial : ℂ) else 0‖).sum :=
                sum_le_sum fun p _ => hnorm_list raw _
            _ = (raw.map fun a => ∑ p : Fin (2 ^ κ), ‖if pEx a = p.val then βEx a * (Complex.I * (uEx a : ℂ)) ^ k / (k.factorial : ℂ) else 0‖).sum :=
                hswap raw _
            _ ≤ (raw.map fun _ => 2 * Bβ).sum := by
                have hlm : ∀ (l : List α) (f g : α → ℝ), (∀ a ∈ l, f a ≤ g a) → (l.map f).sum ≤ (l.map g).sum := by
                  intro l f g hfg; induction l with
                  | nil => simp
                  | cons a r ihr =>
                    simp only [List.map_cons, List.sum_cons]
                    exact add_le_add (hfg a List.mem_cons_self) (ihr fun b hb => hfg b (List.mem_cons_of_mem _ hb))
                refine hlm raw _ _ fun a ha => ?_
                let p0 : Fin (2 ^ κ) := ⟨pEx a, (hp a ha).2⟩
                rw [Finset.sum_eq_single p0]
                · simpa [p0] using hterm_bd a ha
                · intro p _ hne; simp [show pEx a ≠ p.val from fun heq => hne (Fin.ext heq.symm)]
                · intro hnot; exact absurd (mem_univ p0) hnot
            _ = 2 * R * Bβ := by rw [List.map_const', List.sum_replicate, nsmul_eq_mul]; ring
        have hSd_bd : ‖S_d k‖ ≤ 2 * R * Bβ := by
          rw [← hdft_eq]; unfold dft
          calc ‖∑ p : Fin (2 ^ κ), Xk p * cis1 _‖
              ≤ ∑ p : Fin (2 ^ κ), ‖Xk p * cis1 _‖ := norm_sum_le _ _
            _ = ∑ p : Fin (2 ^ κ), ‖Xk p‖ := sum_congr rfl fun p _ => by rw [norm_mul, norm_cis1, mul_one]
            _ ≤ 2 * R * Bβ := hXk_sum
        -- Apply `fftF_err`
        have hfft := fftF_err F κ hF hκ (nufftBin κ (raw.map fun a => stepN k (toTerm a))) Xk h'
        rw [hdft_eq] at hfft
        have hfft_bd : ‖toC F (Yk h') - S_d k‖ ≤
            2 * R * E_term + (60 * (κ : ℝ) ^ 2 / 2 ^ F) * (2 * R * Bβ) + 4 * (2 : ℝ) ^ κ / 2 ^ F := by
          have ht1 := mul_le_mul_of_nonneg_left hbin_err (by norm_num : (0 : ℝ) ≤ 2)
          have ht2 := mul_le_mul_of_nonneg_left hXk_sum (by positivity : (0 : ℝ) ≤ 60 * (κ : ℝ) ^ 2 / 2 ^ F)
          linarith
        -- Apply `hPow_step_err` + integer division error for `(yh * hPow) / 2^F`
        obtain ⟨hhp0, hhpLe, hhpErr⟩ := hPow_step_err F m hm_pos h k
        have hhp_01 : 0 ≤ (hPowN k h : ℝ) / 2 ^ F ∧ (hPowN k h : ℝ) / 2 ^ F ≤ 1 :=
          ⟨div_nonneg (by exact_mod_cast hhp0) h2F.le,
            (div_le_one h2F).mpr (by exact_mod_cast hhpLe)⟩
        have hfl_mul : ‖toC F (((Yk h').1 * hPowN k h) / (2 ^ F : ℤ), ((Yk h').2 * hPowN k h) / (2 ^ F : ℤ)) -
            toC F (Yk h') * (((hPowN k h : ℝ) / 2 ^ F : ℝ) : ℂ)‖ ≤ 2 / 2 ^ F := by
          refine (toC_sub_norm F _ _).trans (div_le_div_of_nonneg_right ?_ h2F.le)
          have hre : 2 ^ F * (toC F (Yk h') * (((hPowN k h : ℝ) / 2 ^ F : ℝ) : ℂ)).re =
              (((Yk h').1 * hPowN k h : ℤ) : ℝ) / ((2 ^ F : ℤ) : ℝ) := by
            simp only [toC, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
            push_cast; field_simp [h2F.ne']
          have him : 2 ^ F * (toC F (Yk h') * (((hPowN k h : ℝ) / 2 ^ F : ℝ) : ℂ)).im =
              (((Yk h').2 * hPowN k h : ℤ) : ℝ) / ((2 ^ F : ℤ) : ℝ) := by
            simp only [toC, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add]
            push_cast; field_simp [h2F.ne']
          rw [hre, him]
          have hf1 := int_ediv_err_hs ((Yk h').1 * hPowN k h) h2Fz
          have hf2 := int_ediv_err_hs ((Yk h').2 * hPowN k h) h2Fz
          linarith
        have hterm_step : ‖toC F (((Yk h').1 * hPowN k h) / (2 ^ F : ℤ), ((Yk h').2 * hPowN k h) / (2 ^ F : ℤ)) -
            S_d k * ((((h.val : ℝ) / (m : ℝ) : ℝ) : ℂ) ^ k)‖ ≤ E_step := by
          have hsp : toC F (((Yk h').1 * hPowN k h) / (2 ^ F : ℤ), ((Yk h').2 * hPowN k h) / (2 ^ F : ℤ)) -
              S_d k * ((((h.val : ℝ) / (m : ℝ) : ℝ) : ℂ) ^ k) =
              (toC F (((Yk h').1 * hPowN k h) / (2 ^ F : ℤ), ((Yk h').2 * hPowN k h) / (2 ^ F : ℤ)) -
                toC F (Yk h') * (((hPowN k h : ℝ) / 2 ^ F : ℝ) : ℂ)) +
              ((toC F (Yk h') - S_d k) * (((hPowN k h : ℝ) / 2 ^ F : ℝ) : ℂ) +
               S_d k * (((((hPowN k h : ℝ) / 2 ^ F) - ((h.val : ℝ) / (m : ℝ)) ^ k : ℝ) : ℂ))) := by
            push_cast; ring
          rw [hsp]
          refine (norm_add_le _ _).trans ?_
          refine (add_le_add hfl_mul (norm_add_le _ _)).trans ?_
          have hm1 : ‖(toC F (Yk h') - S_d k) * (((hPowN k h : ℝ) / 2 ^ F : ℝ) : ℂ)‖ ≤
              2 * R * E_term + (60 * (κ : ℝ) ^ 2 / 2 ^ F) * (2 * R * Bβ) + 4 * (2 : ℝ) ^ κ / 2 ^ F := by
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hhp_01.1]
            exact (mul_le_of_le_one_right (norm_nonneg _) hhp_01.2).trans hfft_bd
          have hm2 : ‖S_d k * (((((hPowN k h : ℝ) / 2 ^ F) - ((h.val : ℝ) / (m : ℝ)) ^ k : ℝ) : ℂ))‖ ≤
              (2 * R * Bβ) * ((M_tay : ℝ) / 2 ^ F) := by
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
            have hkM_R : (k : ℝ) / 2 ^ F ≤ (M_tay : ℝ) / 2 ^ F :=
              div_le_div_of_nonneg_right (by exact_mod_cast (show k ≤ M_tay by omega)) h2F.le
            exact mul_le_mul hSd_bd (hhpErr.trans hkM_R) (abs_nonneg _) (by positivity)
          dsimp only [E_step]; linarith only [hm1, hm2]
        have hadd_toC : toC F (((stK k).2.1 h).1 + ((Yk h').1 * hPowN k h) / (2 ^ F : ℤ),
            ((stK k).2.1 h).2 + ((Yk h').2 * hPowN k h) / (2 ^ F : ℤ)) =
            toC F ((stK k).2.1 h) +
            toC F (((Yk h').1 * hPowN k h) / (2 ^ F : ℤ), ((Yk h').2 * hPowN k h) / (2 ^ F : ℤ)) := by
          apply Complex.ext <;> simp [toC, add_div]
        change ‖toC F (((stK k).2.1 h).1 + ((Yk h').1 * hPowN k h) / (2 ^ F : ℤ),
            ((stK k).2.1 h).2 + ((Yk h').2 * hPowN k h) / (2 ^ F : ℤ)) - _‖ ≤ _
        rw [hadd_toC]
        have hre : toC F ((stK k).2.1 h) +
            toC F (((Yk h').1 * hPowN k h) / (2 ^ F : ℤ), ((Yk h').2 * hPowN k h) / (2 ^ F : ℤ)) -
            ((∑ d ∈ range k, S_d d * ((((h.val : ℝ) / (m : ℝ) : ℝ) : ℂ) ^ d)) +
              S_d k * ((((h.val : ℝ) / (m : ℝ) : ℝ) : ℂ) ^ k)) =
            (toC F ((stK k).2.1 h) - ∑ d ∈ range k, S_d d * ((((h.val : ℝ) / (m : ℝ) : ℝ) : ℂ) ^ d)) +
            (toC F (((Yk h').1 * hPowN k h) / (2 ^ F : ℤ), ((Yk h').2 * hPowN k h) / (2 ^ F : ℤ)) -
              S_d k * ((((h.val : ℝ) / (m : ℝ) : ℝ) : ℂ) ^ k)) := by ring
        rw [hre]
        have htri := (norm_add_le _ _).trans (add_le_add hout hterm_step)
        have hcast : ((k + 1 : ℕ) : ℝ) * E_step = (k : ℝ) * E_step + E_step := by push_cast; ring
        linarith only [htri, hcast]
  -- Combine numerical error at `k = M_tay` with Taylor truncation remainder!
  have hnum := (hst_inv M_tay le_rfl).2.2
  have hswap_tay : ∑ d ∈ range M_tay, S_d d * ((((h.val : ℝ) / (m : ℝ) : ℝ) : ℂ) ^ d) =
      (raw.map fun a =>
        βEx a * cis1 (((pEx a * h.val : ℕ) : ℝ) / 2 ^ κ) *
          ∑ d ∈ range M_tay, (Complex.I * (uEx a : ℂ) * (((h.val : ℝ) / (m : ℝ) : ℝ) : ℂ)) ^ d / (d.factorial : ℂ)).sum := by
    have hgen : ∀ (l : List α),
        ∑ d ∈ range M_tay,
          (l.map fun a => (βEx a * (Complex.I * (uEx a : ℂ)) ^ d / (d.factorial : ℂ)) *
            cis1 (((pEx a * h.val : ℕ) : ℝ) / 2 ^ κ)).sum * ((((h.val : ℝ) / (m : ℝ) : ℝ) : ℂ) ^ d) =
        (l.map fun a =>
          βEx a * cis1 (((pEx a * h.val : ℕ) : ℝ) / 2 ^ κ) *
            ∑ d ∈ range M_tay, (Complex.I * (uEx a : ℂ) * (((h.val : ℝ) / (m : ℝ) : ℝ) : ℂ)) ^ d / (d.factorial : ℂ)).sum := by
      intro l; induction l with
      | nil => simp
      | cons a r ihr =>
        simp only [List.map_cons, List.sum_cons, add_mul, Finset.sum_add_distrib, ihr]
        congr 1; rw [Finset.mul_sum]; refine sum_congr rfl fun d _ => ?_
        rw [mul_pow]; ring
    exact hgen raw
  have htay_err : ‖(∑ d ∈ range M_tay, S_d d * ((((h.val : ℝ) / (m : ℝ) : ℝ) : ℂ) ^ d)) -
      nufftExact κ m raw pEx uEx βEx h‖ ≤ R * Bβ * 16 * ((1 / 2 : ℝ) ^ M_tay * 2 ^ 24) := by
    rw [hswap_tay]; unfold nufftExact
    have hsub_list : ∀ (l : List α) (f g : α → ℂ), (l.map f).sum - (l.map g).sum = (l.map fun a => f a - g a).sum := by
      intro l f g; induction l with
      | nil => simp
      | cons a r ihr => simp only [List.map_cons, List.sum_cons, ← ihr]; ring
    have hnorm_list : ∀ (l : List α) (f : α → ℂ), ‖(l.map f).sum‖ ≤ (l.map fun a => ‖f a‖).sum := by
      intro l f; induction l with
      | nil => simp
      | cons a r ihr => simp only [List.map_cons, List.sum_cons]; exact (norm_add_le _ _).trans (add_le_add le_rfl ihr)
    have hlm : ∀ (l : List α) (f g : α → ℝ), (∀ a ∈ l, f a ≤ g a) → (l.map f).sum ≤ (l.map g).sum := by
      intro l f g hfg; induction l with
      | nil => simp
      | cons a r ihr =>
        simp only [List.map_cons, List.sum_cons]
        exact add_le_add (hfg a List.mem_cons_self) (ihr fun b hb => hfg b (List.mem_cons_of_mem _ hb))
    rw [hsub_list]
    refine (hnorm_list raw _).trans ?_
    calc (raw.map fun a => ‖_‖).sum
        ≤ (raw.map fun _ => Bβ * 16 * ((1 / 2 : ℝ) ^ M_tay * 2 ^ 24)).sum := by
          refine hlm raw _ _ fun a ha => ?_
          set z : ℂ := Complex.I * (uEx a : ℂ) * (((h.val : ℝ) / (m : ℝ) : ℝ) : ℂ)
          have hz_bd : ‖z‖ ≤ 2 := by
            dsimp only [z]
            rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real,
              Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (h.val : ℝ) / (m : ℝ))]
            exact (mul_le_of_le_one_right (abs_nonneg _) hh_le1).trans (hu_bd a ha)
          have hfac : βEx a * cis1 (((pEx a * h.val : ℕ) : ℝ) / 2 ^ κ) *
                (∑ d ∈ range M_tay, z ^ d / (d.factorial : ℂ)) -
              βEx a * cis1 (((pEx a * h.val : ℕ) : ℝ) / 2 ^ κ) * Complex.exp z =
              -(βEx a * cis1 (((pEx a * h.val : ℕ) : ℝ) / 2 ^ κ) *
                (Complex.exp z - ∑ d ∈ range M_tay, z ^ d / (d.factorial : ℂ))) := by ring
          rw [hfac, norm_neg, norm_mul, norm_mul, norm_cis1, mul_one]
          have hrem : ‖Complex.exp z - ∑ d ∈ range M_tay, z ^ d / (d.factorial : ℂ)‖ ≤
              16 * ((1 / 2 : ℝ) ^ M_tay * 2 ^ 24) := by
            calc ‖Complex.exp z - ∑ d ∈ range M_tay, z ^ d / (d.factorial : ℂ)‖
                ≤ Real.exp ‖z‖ * ‖z‖ ^ M_tay / (M_tay.factorial : ℝ) := norm_exp_sub_taylor_le z M_tay
              _ = Real.exp ‖z‖ * (‖z‖ ^ M_tay / (M_tay.factorial : ℝ)) := by ring
              _ ≤ 16 * ((1 / 2 : ℝ) ^ M_tay * 2 ^ 24) :=
                  mul_le_mul ((Real.exp_le_exp.mpr hz_bd).trans exp_two_le_sixteen)
                    (pow_div_factorial_le (norm_nonneg z) (hz_bd.trans (by norm_num)) M_tay)
                    (by positivity) (by norm_num)
          calc ‖βEx a‖ * ‖Complex.exp z - ∑ d ∈ range M_tay, z ^ d / (d.factorial : ℂ)‖
              ≤ Bβ * (16 * ((1 / 2 : ℝ) ^ M_tay * 2 ^ 24)) :=
                mul_le_mul (hBβ a ha) hrem (norm_nonneg _) hBβ0
            _ = Bβ * 16 * ((1 / 2 : ℝ) ^ M_tay * 2 ^ 24) := by ring
      _ = R * Bβ * 16 * ((1 / 2 : ℝ) ^ M_tay * 2 ^ 24) := by
          rw [List.map_const', List.sum_replicate, nsmul_eq_mul]; ring
  have hcomb : toC F (nufft1DF F κ m M_tay hm_le (raw.map toTerm) h) - nufftExact κ m raw pEx uEx βEx h =
      (toC F ((stK M_tay).2.1 h) - ∑ d ∈ range M_tay, S_d d * ((((h.val : ℝ) / (m : ℝ) : ℝ) : ℂ) ^ d)) +
      ((∑ d ∈ range M_tay, S_d d * ((((h.val : ℝ) / (m : ℝ) : ℝ) : ℂ) ^ d)) - nufftExact κ m raw pEx uEx βEx h) := by
    unfold nufft1DF; ring
  rw [hcomb]
  exact (norm_add_le _ _).trans (add_le_add hnum htay_err)

/-! ## 4. Unscaled Harmonic Sketch & `nufftBucketsF` -/

/-- Exact complex value of one unscaled sketch entry `(sg, W, Φ)` at index `k`:
`sg = 0 ↦ +e(Φ/Q + k W / P)`, `sg = 1 ↦ -e(Φ/Q + k W / P)`, `sg ≥ 2 ↦ 0` (rejected sample). -/
noncomputable def sketchElemC (P Q k : ℕ) (e : ℕ × ℕ × ℕ) : ℂ :=
  if e.1 = 0 then cis1 ((e.2.2 : ℝ) / (Q : ℝ) + ((k * e.2.1 : ℕ) : ℝ) / (P : ℝ))
  else if e.1 = 1 then -cis1 ((e.2.2 : ℝ) / (Q : ℝ) + ((k * e.2.1 : ℕ) : ℝ) / (P : ℝ))
  else 0

/-- Unscaled harmonic sketch evaluated along the progression `k_l = a * l + b`:
`unscaledSketch P Q a b sk l = ∑_{e ∈ sk} sketchElemC P Q (a * l + b) e`. -/
noncomputable def unscaledSketch (P Q a b : ℕ) (sk : List (ℕ × ℕ × ℕ)) (l : ℕ) : ℂ :=
  (sk.map fun e => sketchElemC P Q (a * l + b) e).sum

/-- Main-block (`q < K / m`) NUFFT term from a single sketch entry `(sg, W, Φ)`. -/
def makeTermMain (F κ P Q m q0 a b c0 cr : ℕ) (e : ℕ × ℕ × ℕ) : ℕ × ℤ × ℤ × ℤ :=
  if e.1 = 0 ∨ e.1 = 1 then
    let W := e.2.1
    let Φ := e.2.2
    let g := (a * W + c0 + cr) % P
    let p := (g * 2 ^ κ) / P
    let rem := (g * 2 ^ κ) % P
    let uF : ℤ := (twopiF F * (m : ℤ) * (rem : ℤ)) / ((P : ℤ) * (2 ^ κ : ℤ))
    let ang := (Φ % Q) * (2 ^ F / Q) + ((b * W) % P) * 2 ^ F / P
    let α0 := expA F F (ang % 2 ^ F)
    let α : ℤ × ℤ := if e.1 = 0 then α0 else (-α0.1, -α0.2)
    let gs := geomSumF F F P q0 ((g * m) % P)
    let β := cmulF F α gs
    (p, uF, β.1, β.2)
  else (0, 0, 0, 0)

/-- Remainder-slice (`q = K / m`, for `h < K % m`) NUFFT term from a single sketch entry `(sg, W, Φ)`. -/
def makeTermRem (F κ P Q m q0 a b c0 cr : ℕ) (e : ℕ × ℕ × ℕ) : ℕ × ℤ × ℤ × ℤ :=
  if e.1 = 0 ∨ e.1 = 1 then
    let W := e.2.1
    let Φ := e.2.2
    let g := (a * W + c0 + cr) % P
    let p := (g * 2 ^ κ) / P
    let rem := (g * 2 ^ κ) % P
    let uF : ℤ := (twopiF F * (m : ℤ) * (rem : ℤ)) / ((P : ℤ) * (2 ^ κ : ℤ))
    let ang := (Φ % Q) * (2 ^ F / Q) + ((b * W + g * (q0 * m)) % P) * 2 ^ F / P
    let β0 := expA F F (ang % 2 ^ F)
    let β : ℤ × ℤ := if e.1 = 0 then β0 else (-β0.1, -β0.2)
    (p, uF, β.1, β.2)
  else (0, 0, 0, 0)

/-- Complete fixed-point bucket evaluator returning `2^F`-scaled approximations of
`bucketSum P K m (unscaledSketch P Q a b sk) c0 cr h` for all `h : Fin m`. -/
def nufftBucketsF (F κ P Q K m M_tay a b c0 cr : ℕ) (hm : m ≤ 2 ^ κ)
    (sk : List (ℕ × ℕ × ℕ)) : Fin m → ℤ × ℤ :=
  let q0 := K / m
  let r0 := K % m
  let Y1 := nufft1DF F κ m M_tay hm (sk.map (makeTermMain F κ P Q m q0 a b c0 cr))
  let Y2 := nufft1DF F κ m M_tay hm (sk.map (makeTermRem F κ P Q m q0 a b c0 cr))
  fun h => if h.val < r0 then ((Y1 h).1 + (Y2 h).1, (Y1 h).2 + (Y2 h).2) else Y1 h

/-- Integer right-shift by `2^F` feeding `nufftBucketsF` into `phaseRecF`. -/
def shiftDivF (F : ℕ) (z : ℤ × ℤ) : ℤ × ℤ := (z.1 / (2 ^ F : ℤ), z.2 / (2 ^ F : ℤ))

theorem norm_shiftDivF_sub_toC (F : ℕ) (z : ℤ × ℤ) :
    ‖toC 0 (shiftDivF F z) - toC F z‖ ≤ 2 := by
  have h2Fz : (0 : ℤ) < 2 ^ F := by positivity
  have h1 := int_ediv_err_hs z.1 h2Fz
  have h2 := int_ediv_err_hs z.2 h2Fz
  have hle := Complex.norm_le_abs_re_add_abs_im (toC 0 (shiftDivF F z) - toC F z)
  simp only [toC, shiftDivF, pow_zero, div_one, Complex.sub_re, Complex.sub_im,
    Int.cast_pow, Int.cast_ofNat] at hle h1 h2 ⊢
  linarith

/-- Exact algebraic decomposition of `bucketSum` on `unscaledSketch` into main-block + remainder-slice
`nufftExact` sums! -/
private lemma bucketSum_unscaledSketch_eq {P Q K m a b cr : ℕ} [NeZero P]
    (hQ : 0 < Q) (hm : 0 < m) (κ : ℕ) (sk : List (ℕ × ℕ × ℕ)) (c0 : ZMod P) (h : Fin m) :
    let q0 := K / m
    let r0 := K % m
    let pOf (e : ℕ × ℕ × ℕ) : ℕ := if e.1 = 0 ∨ e.1 = 1 then (((a * e.2.1 + c0.val + cr) % P) * 2 ^ κ) / P else 0
    let uOf (e : ℕ × ℕ × ℕ) : ℝ :=
      if e.1 = 0 ∨ e.1 = 1 then
        2 * π * (m : ℝ) * (((((a * e.2.1 + c0.val + cr) % P) * 2 ^ κ) % P : ℕ) : ℝ) / ((P : ℝ) * (2 : ℝ) ^ κ)
      else 0
    let β1Of (e : ℕ × ℕ × ℕ) : ℂ :=
      if e.1 = 0 ∨ e.1 = 1 then
        (if e.1 = 0 then (1 : ℂ) else -1) *
          cis1 ((e.2.2 : ℝ) / (Q : ℝ) + ((b * e.2.1 : ℕ) : ℝ) / (P : ℝ)) *
          geomSum q0 (((((a * e.2.1 + c0.val + cr) % P) * m : ℕ) : ℝ) / (P : ℝ))
      else 0
    let β2Of (e : ℕ × ℕ × ℕ) : ℂ :=
      if e.1 = 0 ∨ e.1 = 1 then
        (if e.1 = 0 then (1 : ℂ) else -1) *
          cis1 ((e.2.2 : ℝ) / (Q : ℝ) + ((b * e.2.1 + ((a * e.2.1 + c0.val + cr) % P) * (q0 * m) : ℕ) : ℝ) / (P : ℝ))
      else 0
    bucketSum P K m (unscaledSketch P Q a b sk) c0 cr h.val =
      if h.val < r0 then nufftExact κ m sk pOf uOf β1Of h + nufftExact κ m sk pOf uOf β2Of h
      else nufftExact κ m sk pOf uOf β1Of h := by
  intro q0 r0 pOf uOf β1Of β2Of
  have hP0 : (0 : ℝ) < P := by exact_mod_cast NeZero.pos P
  have hQ0 : (0 : ℝ) < Q := by exact_mod_cast hQ
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have h2κ : (0 : ℝ) < 2 ^ κ := by positivity
  -- Identify `{(l < K) | l % m = h.val}` with `{q * m + h.val | q < Lh}`
  set Lh : ℕ := if h.val < r0 then q0 + 1 else q0
  have hfilt : (range K).filter (fun l => l % m = h.val) = (range Lh).image (fun q => q * m + h.val) := by
    have hK_eq : K = q0 * m + r0 := by
      have := (Nat.div_add_mod K m).symm; rw [Nat.mul_comm] at this; exact this
    have hr0_lt : r0 < m := Nat.mod_lt K hm
    ext l; simp only [mem_filter, mem_range, mem_image]
    constructor
    · rintro ⟨hlK, hlm⟩
      refine ⟨l / m, ?_, ?_⟩
      · have hl_eq : l = (l / m) * m + h.val := by
          have := (Nat.div_add_mod l m).symm; rw [Nat.mul_comm, hlm] at this; exact this
        dsimp only [Lh]; split_ifs with hlt
        · have : (l / m) * m < (q0 + 1) * m := by nlinarith
          exact Nat.lt_of_mul_lt_mul_right this
        · have : (l / m) * m < q0 * m := by nlinarith
          exact Nat.lt_of_mul_lt_mul_right this
      · have := Nat.div_add_mod l m; rw [Nat.mul_comm, hlm] at this; exact this
    · rintro ⟨q, hq, rfl⟩
      refine ⟨?_, ?_⟩
      · dsimp only [Lh] at hq; split_ifs at hq with hlt
        · have hqm : q * m ≤ q0 * m := Nat.mul_le_mul_right m (by omega)
          omega
        · have hqm : (q + 1) * m ≤ q0 * m := Nat.mul_le_mul_right m (by omega)
          have hadd : (q + 1) * m = q * m + m := by ring
          omega
      · rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt h.isLt]
  have hinj : Set.InjOn (fun q => q * m + h.val) (range Lh) := fun q1 _ q2 _ heq =>
    Nat.eq_of_mul_eq_mul_right hm (Nat.add_right_cancel heq)
  unfold bucketSum unscaledSketch
  rw [hfilt, sum_image hinj]
  -- Swap finite sum over `q ∈ range Lh` with list sum over `sk`
  have hswap : ∀ (l : List (ℕ × ℕ × ℕ)),
      ∑ q ∈ range Lh, (l.map fun e => sketchElemC P Q (a * (q * m + h.val) + b) e).sum *
        cis1 ((((c0.val + cr) * (q * m + h.val) : ℕ) : ℝ) / (P : ℝ)) =
      (l.map fun e => ∑ q ∈ range Lh, sketchElemC P Q (a * (q * m + h.val) + b) e *
        cis1 ((((c0.val + cr) * (q * m + h.val) : ℕ) : ℝ) / (P : ℝ))).sum := by
    intro l; induction l with
    | nil => simp
    | cons e r ihr =>
      simp only [List.map_cons, List.sum_cons, ← ihr, ← Finset.sum_add_distrib]
      refine sum_congr rfl fun q _ => add_mul _ _ _
  rw [hswap]
  -- Factor each `e ∈ sk` cleanly!
  have hper_e : ∀ e : ℕ × ℕ × ℕ,
      ∑ q ∈ range Lh, sketchElemC P Q (a * (q * m + h.val) + b) e *
        cis1 ((((c0.val + cr) * (q * m + h.val) : ℕ) : ℝ) / (P : ℝ)) =
      (if h.val < r0 then
        β1Of e * cis1 (((pOf e * h.val : ℕ) : ℝ) / 2 ^ κ) *
          Complex.exp (Complex.I * (uOf e : ℂ) * (((h.val : ℝ) / (m : ℝ) : ℝ) : ℂ)) +
        β2Of e * cis1 (((pOf e * h.val : ℕ) : ℝ) / 2 ^ κ) *
          Complex.exp (Complex.I * (uOf e : ℂ) * (((h.val : ℝ) / (m : ℝ) : ℝ) : ℂ))
      else
        β1Of e * cis1 (((pOf e * h.val : ℕ) : ℝ) / 2 ^ κ) *
          Complex.exp (Complex.I * (uOf e : ℂ) * (((h.val : ℝ) / (m : ℝ) : ℝ) : ℂ))) := by
    intro e
    by_cases hsg : e.1 = 0 ∨ e.1 = 1
    · set W := e.2.1; set Φ := e.2.2
      set g := (a * W + c0.val + cr) % P
      set sgC : ℂ := if e.1 = 0 then 1 else -1
      have hphase_h : cis1 (((pOf e * h.val : ℕ) : ℝ) / 2 ^ κ) *
          Complex.exp (Complex.I * (uOf e : ℂ) * (((h.val : ℝ) / (m : ℝ) : ℝ) : ℂ)) =
          cis1 (((g * h.val : ℕ) : ℝ) / (P : ℝ)) := by
        have hp_eq : pOf e = (g * 2 ^ κ) / P := by dsimp only [pOf]; rw [if_pos hsg]
        have hu_eq : uOf e = 2 * π * (m : ℝ) * (((g * 2 ^ κ) % P : ℕ) : ℝ) / ((P : ℝ) * (2 : ℝ) ^ κ) := by
          dsimp only [uOf]; rw [if_pos hsg]
        rw [hp_eq, hu_eq]
        have hdm := (Nat.div_add_mod (g * 2 ^ κ) P).symm
        have hdmR : (g : ℝ) * (2 : ℝ) ^ κ = (P : ℝ) * (((g * 2 ^ κ) / P : ℕ) : ℝ) + (((g * 2 ^ κ) % P : ℕ) : ℝ) := by
          exact_mod_cast hdm
        unfold cis1; rw [← Complex.exp_add]; congr 1
        have hreal : 2 * π * ((((g * 2 ^ κ) / P : ℕ) : ℝ) * (h.val : ℝ) / (2 : ℝ) ^ κ) +
            (2 * π * (m : ℝ) * (((g * 2 ^ κ) % P : ℕ) : ℝ) / ((P : ℝ) * (2 : ℝ) ^ κ)) * ((h.val : ℝ) / (m : ℝ)) =
            2 * π * ((g : ℝ) * (h.val : ℝ) / (P : ℝ)) := by
          field_simp [hP0.ne', hm0.ne', h2κ.ne']
          linear_combination -((h.val : ℝ) * hdmR)
        have hrealC : ((2 * π * ((((g * 2 ^ κ) / P : ℕ) : ℝ) * (h.val : ℝ) / (2 : ℝ) ^ κ) +
            (2 * π * (m : ℝ) * (((g * 2 ^ κ) % P : ℕ) : ℝ) / ((P : ℝ) * (2 : ℝ) ^ κ)) * ((h.val : ℝ) / (m : ℝ)) : ℝ) : ℂ) =
            ((2 * π * ((g : ℝ) * (h.val : ℝ) / (P : ℝ)) : ℝ) : ℂ) := congrArg Complex.ofReal hreal
        push_cast at hrealC ⊢
        linear_combination Complex.I * hrealC
      have hterm_q : ∀ q : ℕ,
          sketchElemC P Q (a * (q * m + h.val) + b) e *
            cis1 ((((c0.val + cr) * (q * m + h.val) : ℕ) : ℝ) / (P : ℝ)) =
          sgC * cis1 ((Φ : ℝ) / (Q : ℝ) + ((b * W : ℕ) : ℝ) / (P : ℝ)) *
            cis1 (((g * h.val : ℕ) : ℝ) / (P : ℝ)) *
            cis1 (((g * m : ℕ) : ℝ) / (P : ℝ) * (q : ℝ)) := fun q => by
        have hsk : sketchElemC P Q (a * (q * m + h.val) + b) e =
            sgC * cis1 ((Φ : ℝ) / (Q : ℝ) + (((a * (q * m + h.val) + b) * W : ℕ) : ℝ) / (P : ℝ)) := by
          unfold sketchElemC; dsimp only [sgC, Φ, W]
          rcases hsg with h0 | h1
          · simp [h0]
          · simp [h1]
        rw [hsk, mul_assoc, ← cis1_add, mul_assoc, mul_assoc, ← cis1_add, ← cis1_add]
        congr 1
        set qg := (a * W + c0.val + cr) / P
        have hdm : a * W + c0.val + cr = P * qg + g := (Nat.div_add_mod (a * W + c0.val + cr) P).symm
        have hdmR : (a : ℝ) * (W : ℝ) + (c0.val : ℝ) + (cr : ℝ) = (P : ℝ) * (qg : ℝ) + (g : ℝ) := by exact_mod_cast hdm
        have heq : ((Φ : ℝ) / (Q : ℝ) + (((a * (q * m + h.val) + b) * W : ℕ) : ℝ) / (P : ℝ)) +
            (((c0.val + cr) * (q * m + h.val) : ℕ) : ℝ) / (P : ℝ) =
            (((Φ : ℝ) / (Q : ℝ) + ((b * W : ℕ) : ℝ) / (P : ℝ)) +
              (((g * h.val : ℕ) : ℝ) / (P : ℝ) + ((g * m : ℕ) : ℝ) / (P : ℝ) * (q : ℝ))) +
              (((qg * (q * m + h.val) : ℕ) : ℤ) : ℝ) := by
          push_cast; field_simp [hP0.ne', hQ0.ne']
          linear_combination (Q : ℝ) * ((q : ℝ) * (m : ℝ) + (h.val : ℝ)) * hdmR
        rw [heq, cis1_add_int]
      simp_rw [hterm_q, ← mul_sum]
      have hβ1 : β1Of e = sgC * cis1 ((Φ : ℝ) / (Q : ℝ) + ((b * W : ℕ) : ℝ) / (P : ℝ)) *
          geomSum q0 (((g * m : ℕ) : ℝ) / (P : ℝ)) := by dsimp only [β1Of]; rw [if_pos hsg]
      have hβ2 : β2Of e = sgC * cis1 ((Φ : ℝ) / (Q : ℝ) + ((b * W : ℕ) : ℝ) / (P : ℝ)) *
          cis1 (((g * m : ℕ) : ℝ) / (P : ℝ) * (q0 : ℝ)) := by
        dsimp only [β2Of]; rw [if_pos hsg, mul_assoc, ← cis1_add]
        congr 2; push_cast; ring
      rw [mul_assoc (β1Of e), mul_assoc (β2Of e), hphase_h, hβ1, hβ2]
      dsimp only [Lh]; split_ifs with hlt
      · unfold geomSum; rw [sum_range_succ]; ring
      · unfold geomSum; ring
    · have h0 : ∀ k, sketchElemC P Q k e = 0 := fun k => by
        unfold sketchElemC; push Not at hsg; rw [if_neg hsg.1, if_neg hsg.2]
      simp [h0, β1Of, β2Of, hsg]
  simp_rw [hper_e]
  split_ifs with hlt
  · unfold nufftExact
    have hadd_list : ∀ (l : List (ℕ × ℕ × ℕ)) (f g : ℕ × ℕ × ℕ → ℂ),
        (l.map fun e => f e + g e).sum = (l.map f).sum + (l.map g).sum := by
      intro l f g; induction l with | nil => simp | cons e r ihr => simp [ihr]; ring
    exact hadd_list sk _ _
  · rfl

/-- Phase-evaluation accuracy of `expA F F` for `Φ / Q + num / P` when `Q ∣ 2^F`. -/
private lemma expA_phase_err {F P Q : ℕ} (hF8 : 8 ≤ F) (h30F : 30 * F ≤ 2 ^ F)
    (hP_pos : 0 < P) (hQ_pos : 0 < Q) (hQL : Q ∣ 2 ^ F) (Φ num : ℕ) :
    ‖toC F (expA F F ((((Φ % Q) * (2 ^ F / Q) + (num % P) * 2 ^ F / P) % 2 ^ F))) -
      cis1 ((Φ : ℝ) / (Q : ℝ) + (num : ℝ) / (P : ℝ))‖ ≤ (30 * (F : ℝ) + 7) / 2 ^ F := by
  have hP0 : (0 : ℝ) < P := by exact_mod_cast hP_pos
  have hQ0 : (0 : ℝ) < Q := by exact_mod_cast hQ_pos
  have h2F : (0 : ℝ) < 2 ^ F := by positivity
  set ang := (Φ % Q) * (2 ^ F / Q) + (num % P) * 2 ^ F / P
  have h1 := expA_err F hF8 F (ang % 2 ^ F) h30F
  have hcis_m : cis1 (((ang % 2 ^ F : ℕ) : ℝ) / 2 ^ F) = cis1 ((ang : ℝ) / 2 ^ F) := by
    have hdm := (Nat.div_add_mod ang (2 ^ F)).symm
    have hcast : (ang : ℝ) = (2 : ℝ) ^ F * ((ang / 2 ^ F : ℕ) : ℝ) + ((ang % 2 ^ F : ℕ) : ℝ) := by exact_mod_cast hdm
    have heq : (ang : ℝ) / 2 ^ F = ((ang % 2 ^ F : ℕ) : ℝ) / 2 ^ F + (((ang / 2 ^ F : ℕ) : ℤ) : ℝ) := by
      rw [hcast, Int.cast_natCast]; field_simp [h2F.ne']; ring
    rw [heq, cis1_add_int]
  rw [hcis_m] at h1
  have hcis_mod : cis1 ((Φ : ℝ) / (Q : ℝ) + (num : ℝ) / (P : ℝ)) =
      cis1 (((Φ % Q : ℕ) : ℝ) / (Q : ℝ) + ((num % P : ℕ) : ℝ) / (P : ℝ)) := by
    have hdm1 : (Φ : ℝ) = (Q : ℝ) * ((Φ / Q : ℕ) : ℝ) + ((Φ % Q : ℕ) : ℝ) := by exact_mod_cast (Nat.div_add_mod Φ Q).symm
    have hdm2 : (num : ℝ) = (P : ℝ) * ((num / P : ℕ) : ℝ) + ((num % P : ℕ) : ℝ) := by exact_mod_cast (Nat.div_add_mod num P).symm
    have heq : (Φ : ℝ) / (Q : ℝ) + (num : ℝ) / (P : ℝ) =
        (((Φ % Q : ℕ) : ℝ) / (Q : ℝ) + ((num % P : ℕ) : ℝ) / (P : ℝ)) +
          (((Φ / Q + num / P : ℕ) : ℤ) : ℝ) := by
      rw [hdm1, hdm2, Int.cast_natCast, Nat.cast_add]; field_simp [hQ0.ne', hP0.ne']; ring
    rw [heq, cis1_add_int]
  rw [hcis_mod]
  have hQ_ex : (((Φ % Q) * (2 ^ F / Q) : ℕ) : ℝ) / 2 ^ F = ((Φ % Q : ℕ) : ℝ) / (Q : ℝ) := by
    have hmul : (Q : ℝ) * ((2 ^ F / Q : ℕ) : ℝ) = (2 : ℝ) ^ F := by exact_mod_cast Nat.mul_div_cancel' hQL
    rw [Nat.cast_mul]; field_simp [hQ0.ne', h2F.ne']
    linear_combination ((Φ % Q : ℕ) : ℝ) * hmul
  have hx_err : |(((num % P) * 2 ^ F / P : ℕ) : ℝ) / 2 ^ F - ((num % P : ℕ) : ℝ) / (P : ℝ)| ≤ 1 / 2 ^ F := by
    have hy1 : (((num % P) * 2 ^ F / P : ℕ) : ℝ) * P ≤ ((num % P : ℕ) : ℝ) * 2 ^ F := by
      exact_mod_cast Nat.div_mul_le_self ((num % P) * 2 ^ F) P
    have hy2 : ((num % P : ℕ) : ℝ) * 2 ^ F < ((((num % P) * 2 ^ F / P : ℕ) : ℝ) + 1) * P := by
      have hlt := Nat.lt_div_mul_add (a := (num % P) * 2 ^ F) hP_pos
      have hlt' : (num % P) * 2 ^ F < ((num % P) * 2 ^ F / P + 1) * P := by rw [add_mul, one_mul]; exact hlt
      exact_mod_cast hlt'
    rw [abs_sub_comm]
    have heq : ((num % P : ℕ) : ℝ) / P - (((num % P) * 2 ^ F / P : ℕ) : ℝ) / 2 ^ F =
        (((num % P : ℕ) : ℝ) * 2 ^ F - (((num % P) * 2 ^ F / P : ℕ) : ℝ) * P) / (P * 2 ^ F) := by field_simp
    rw [heq, abs_of_nonneg (div_nonneg (by linarith only [hy1]) (by positivity)), div_le_div_iff₀ (by positivity) h2F]
    nlinarith only [hy1, hy2, hP0, h2F]
  have hang_diff : |(ang : ℝ) / 2 ^ F - (((Φ % Q : ℕ) : ℝ) / (Q : ℝ) + ((num % P : ℕ) : ℝ) / (P : ℝ))| ≤ 1 / 2 ^ F := by
    have heq : (ang : ℝ) / 2 ^ F - (((Φ % Q : ℕ) : ℝ) / (Q : ℝ) + ((num % P : ℕ) : ℝ) / (P : ℝ)) =
        (((num % P) * 2 ^ F / P : ℕ) : ℝ) / 2 ^ F - ((num % P : ℕ) : ℝ) / (P : ℝ) := by
      dsimp only [ang]; rw [Nat.cast_add, add_div, hQ_ex]; ring
    rw [heq]; exact hx_err
  have h2 := (cis1_sub_le ((ang : ℝ) / 2 ^ F) (((Φ % Q : ℕ) : ℝ) / (Q : ℝ) + ((num % P : ℕ) : ℝ) / (P : ℝ))).trans
    (mul_le_mul_of_nonneg_left hang_diff (by positivity))
  have h2pi : 2 * π * (1 / (2 : ℝ) ^ F) ≤ 7 / (2 : ℝ) ^ F := by
    rw [mul_one_div]; exact div_le_div_of_nonneg_right (by linarith [Real.pi_lt_d2]) h2F.le
  have htri := norm_add_le (toC F (expA F F (ang % 2 ^ F)) - cis1 ((ang : ℝ) / 2 ^ F))
    (cis1 ((ang : ℝ) / 2 ^ F) - cis1 (((Φ % Q : ℕ) : ℝ) / (Q : ℝ) + ((num % P : ℕ) : ℝ) / (P : ℝ)))
  rw [sub_add_sub_cancel] at htri
  rw [add_div]
  linarith only [htri, h1, h2, h2pi]

/-- Fixed-point approximation error of `uF = (twopiF F * m * rem) / (P * 2^κ)` vs `2π m rem / (P 2^κ)`. -/
private lemma uF_approx_err {F κ P m rem : ℕ} (hF8 : 8 ≤ F) (hP_pos : 0 < P)
    (hm4 : 4 * m ≤ 2 ^ κ) (hrem_le : rem ≤ P) :
    |((((twopiF F * (m : ℤ) * (rem : ℤ)) / ((P : ℤ) * (2 ^ κ : ℤ)) : ℤ) : ℝ) / 2 ^ F) -
      2 * π * (m : ℝ) * (rem : ℝ) / ((P : ℝ) * (2 : ℝ) ^ κ)| ≤ 26 / (2 : ℝ) ^ (F / 2) := by
  have h2F : (0 : ℝ) < 2 ^ F := by positivity
  have hP0 : (0 : ℝ) < P := by exact_mod_cast hP_pos
  have hdenZ : (0 : ℤ) < (P : ℤ) * (2 ^ κ : ℤ) := by positivity
  have hdiv := int_ediv_err_hs (twopiF F * (m : ℤ) * (rem : ℤ)) hdenZ
  have htp := twopiF_err F hF8
  have hfac_le : (m : ℝ) * (rem : ℝ) / ((P : ℝ) * (2 : ℝ) ^ κ) ≤ 1 / 4 := by
    have hremR : (rem : ℝ) ≤ P := by exact_mod_cast hrem_le
    have hm4R : 4 * (m : ℝ) ≤ (2 : ℝ) ^ κ := by exact_mod_cast hm4
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith only [hremR, hm4R, hP0, Nat.cast_nonneg (α := ℝ) m]
  have h1 : |(((twopiF F * (m : ℤ) * (rem : ℤ)) / ((P : ℤ) * (2 ^ κ : ℤ)) : ℤ) : ℝ) / 2 ^ F -
      ((twopiF F : ℝ) / 2 ^ F) * ((m : ℝ) * (rem : ℝ) / ((P : ℝ) * (2 : ℝ) ^ κ))| ≤ 1 / 2 ^ F := by
    have heq : (((twopiF F * (m : ℤ) * (rem : ℤ)) / ((P : ℤ) * (2 ^ κ : ℤ)) : ℤ) : ℝ) / 2 ^ F -
        ((twopiF F : ℝ) / 2 ^ F) * ((m : ℝ) * (rem : ℝ) / ((P : ℝ) * (2 : ℝ) ^ κ)) =
        ((((twopiF F * (m : ℤ) * (rem : ℤ)) / ((P : ℤ) * (2 ^ κ : ℤ)) : ℤ) : ℝ) -
          ((twopiF F * (m : ℤ) * (rem : ℤ) : ℤ) : ℝ) / (((P : ℤ) * (2 ^ κ : ℤ) : ℤ) : ℝ)) / 2 ^ F := by
      push_cast; field_simp [h2F.ne', hP0.ne', (show (2 : ℝ) ^ κ ≠ 0 by positivity)]
    rw [heq, abs_div, abs_of_pos h2F]
    exact div_le_div_of_nonneg_right hdiv h2F.le
  have h2 : |((twopiF F : ℝ) / 2 ^ F) * ((m : ℝ) * (rem : ℝ) / ((P : ℝ) * (2 : ℝ) ^ κ)) -
      2 * π * (m : ℝ) * (rem : ℝ) / ((P : ℝ) * (2 : ℝ) ^ κ)| ≤ 25 / (2 : ℝ) ^ (F / 2) := by
    have heq : ((twopiF F : ℝ) / 2 ^ F) * ((m : ℝ) * (rem : ℝ) / ((P : ℝ) * (2 : ℝ) ^ κ)) -
        2 * π * (m : ℝ) * (rem : ℝ) / ((P : ℝ) * (2 : ℝ) ^ κ) =
        ((twopiF F : ℝ) / 2 ^ F - 2 * π) * ((m : ℝ) * (rem : ℝ) / ((P : ℝ) * (2 : ℝ) ^ κ)) := by ring
    rw [heq, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (m : ℝ) * (rem : ℝ) / ((P : ℝ) * (2 : ℝ) ^ κ))]
    calc |(twopiF F : ℝ) / 2 ^ F - 2 * π| * ((m : ℝ) * (rem : ℝ) / ((P : ℝ) * (2 : ℝ) ^ κ))
        ≤ (100 / (2 : ℝ) ^ (F / 2)) * (1 / 4) := mul_le_mul htp hfac_le (by positivity) (by positivity)
      _ = 25 / (2 : ℝ) ^ (F / 2) := by ring
  have hF_half : 1 / (2 : ℝ) ^ F ≤ 1 / (2 : ℝ) ^ (F / 2) :=
    div_le_div_of_nonneg_left zero_le_one (by positivity) (pow_le_pow_right₀ (by norm_num) (Nat.div_le_self F 2))
  have htri := abs_add_le
    ((((twopiF F * (m : ℤ) * (rem : ℤ)) / ((P : ℤ) * (2 ^ κ : ℤ)) : ℤ) : ℝ) / 2 ^ F -
      ((twopiF F : ℝ) / 2 ^ F) * ((m : ℝ) * (rem : ℝ) / ((P : ℝ) * (2 : ℝ) ^ κ)))
    (((twopiF F : ℝ) / 2 ^ F) * ((m : ℝ) * (rem : ℝ) / ((P : ℝ) * (2 : ℝ) ^ κ)) -
      2 * π * (m : ℝ) * (rem : ℝ) / ((P : ℝ) * (2 : ℝ) ^ κ))
  rw [sub_add_sub_cancel] at htri
  have h26 : 1 / (2 : ℝ) ^ (F / 2) + 25 / (2 : ℝ) ^ (F / 2) = 26 / (2 : ℝ) ^ (F / 2) := by ring
  linarith only [htri, h1, h2, hF_half, h26]

/-- Shared numerical + Taylor tail bound `≤ 1 / 4` for both `Y1` (`makeTermMain`) and `Y2` (`makeTermRem`). -/
private lemma nufft_quarter_bound {n κ R_len : ℕ} {Bβ δβ : ℝ}
    (hn : 1000 ≤ n) (hκ_ub : κ ≤ 6 * n / 10)
    (h2n4 : (2 : ℝ) ^ 40 * ((n : ℝ) + 1) ^ 4 ≤ (2 : ℝ) ^ (n / 4))
    (hR_ub : (R_len : ℝ) ≤ (2 : ℝ) ^ (48 * n / 100))
    (hB0 : 0 ≤ Bβ) (hBle : Bβ ≤ (2 : ℝ) ^ (12 * n / 100))
    (hδ0 : 0 ≤ δβ) (hδle : δβ ≤ 1 / (2 : ℝ) ^ (F_hs n / 2)) :
    let F := F_hs n
    let M := tayDegR3 n
    let δu : ℝ := 26 / (2 : ℝ) ^ (F / 2)
    (M : ℝ) * (2 * (R_len : ℝ) * (5 * δβ + (M : ℝ) * (2 * Bβ * δu + 2 / 2 ^ F)) +
      (60 * (κ : ℝ) ^ 2 / 2 ^ F) * (2 * (R_len : ℝ) * Bβ) + 4 * (2 : ℝ) ^ κ / 2 ^ F +
      (2 * (R_len : ℝ) * Bβ) * ((M : ℝ) / 2 ^ F) + 2 / 2 ^ F) +
    (R_len : ℝ) * Bβ * 16 * ((1 / 2 : ℝ) ^ M * 2 ^ 24) ≤ 1 / 4 := by
  intro F M δu
  have hF_half_le : (1 : ℝ) / (2 : ℝ) ^ F ≤ 1 / (2 : ℝ) ^ (F / 2) :=
    div_le_div_of_nonneg_left zero_le_one (by positivity) (pow_le_pow_right₀ (by norm_num) (Nat.div_le_self F 2))
  have h1n : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have h1_le_B : (1 : ℝ) ≤ (2 : ℝ) ^ (12 * n / 100) := one_le_pow₀ (by norm_num)
  have h1_le_60 : (1 : ℝ) ≤ (2 : ℝ) ^ (60 * n / 100) := one_le_pow₀ (by norm_num)
  have hRB : (R_len : ℝ) * Bβ ≤ (2 : ℝ) ^ (60 * n / 100) := by
    calc (R_len : ℝ) * Bβ ≤ (2 : ℝ) ^ (48 * n / 100) * (2 : ℝ) ^ (12 * n / 100) :=
          mul_le_mul hR_ub hBle hB0 (by positivity)
      _ = (2 : ℝ) ^ (48 * n / 100 + 12 * n / 100) := by rw [← pow_add]
      _ ≤ (2 : ℝ) ^ (60 * n / 100) := pow_le_pow_right₀ (by norm_num) (by omega)
  have hR12 : (R_len : ℝ) * (2 : ℝ) ^ (12 * n / 100) ≤ (2 : ℝ) ^ (60 * n / 100) := by
    calc (R_len : ℝ) * (2 : ℝ) ^ (12 * n / 100) ≤ (2 : ℝ) ^ (48 * n / 100) * (2 : ℝ) ^ (12 * n / 100) :=
          mul_le_mul_of_nonneg_right hR_ub (by positivity)
      _ = (2 : ℝ) ^ (48 * n / 100 + 12 * n / 100) := by rw [← pow_add]
      _ ≤ (2 : ℝ) ^ (60 * n / 100) := pow_le_pow_right₀ (by norm_num) (by omega)
  have hM_le : (M : ℝ) ≤ 2 * ((n : ℝ) + 1) := by dsimp only [M]; unfold tayDegR3; push_cast; linarith
  have hκ_leR : (κ : ℝ) ≤ (n : ℝ) + 1 := by exact_mod_cast (show κ ≤ n + 1 by omega)
  have hEterm : 5 * δβ + (M : ℝ) * (2 * Bβ * δu + 2 / (2 : ℝ) ^ F) ≤
      120 * ((n : ℝ) + 1) * (2 : ℝ) ^ (12 * n / 100) / (2 : ℝ) ^ (F / 2) := by
    have h5 : 5 * δβ ≤ 5 * (2 : ℝ) ^ (12 * n / 100) / (2 : ℝ) ^ (F / 2) := by
      have h1 := mul_le_mul_of_nonneg_left hδle (by norm_num : (0 : ℝ) ≤ 5)
      have h2 := mul_le_mul_of_nonneg_right h1_le_B (by positivity : (0 : ℝ) ≤ 5 / (2 : ℝ) ^ (F / 2))
      have he1 : 5 * (1 / (2 : ℝ) ^ (F / 2)) = 5 / (2 : ℝ) ^ (F / 2) := by ring
      have he2 : (2 : ℝ) ^ (12 * n / 100) * (5 / (2 : ℝ) ^ (F / 2)) = 5 * (2 : ℝ) ^ (12 * n / 100) / (2 : ℝ) ^ (F / 2) := by ring
      linarith only [h1, h2, he1, he2]
    have hin : 2 * Bβ * δu + 2 / (2 : ℝ) ^ F ≤ 54 * (2 : ℝ) ^ (12 * n / 100) / (2 : ℝ) ^ (F / 2) := by
      have ht1 : 2 * Bβ * δu ≤ 52 * (2 : ℝ) ^ (12 * n / 100) / (2 : ℝ) ^ (F / 2) := by
        dsimp only [δu]
        have h1 := mul_le_mul_of_nonneg_right hBle (by positivity : (0 : ℝ) ≤ 2 * (26 / (2 : ℝ) ^ (F / 2)))
        have he1 : 2 * Bβ * (26 / (2 : ℝ) ^ (F / 2)) = Bβ * (2 * (26 / (2 : ℝ) ^ (F / 2))) := by ring
        have he2 : (2 : ℝ) ^ (12 * n / 100) * (2 * (26 / (2 : ℝ) ^ (F / 2))) = 52 * (2 : ℝ) ^ (12 * n / 100) / (2 : ℝ) ^ (F / 2) := by ring
        linarith only [h1, he1, he2]
      have ht2 : 2 / (2 : ℝ) ^ F ≤ 2 * (2 : ℝ) ^ (12 * n / 100) / (2 : ℝ) ^ (F / 2) := by
        have h1 := mul_le_mul_of_nonneg_left hF_half_le (by norm_num : (0 : ℝ) ≤ 2)
        have h2 := mul_le_mul_of_nonneg_right h1_le_B (by positivity : (0 : ℝ) ≤ 2 / (2 : ℝ) ^ (F / 2))
        have he1 : 2 * (1 / (2 : ℝ) ^ F) = 2 / (2 : ℝ) ^ F := by ring
        have he2 : 2 * (1 / (2 : ℝ) ^ (F / 2)) = 2 / (2 : ℝ) ^ (F / 2) := by ring
        have he3 : (2 : ℝ) ^ (12 * n / 100) * (2 / (2 : ℝ) ^ (F / 2)) = 2 * (2 : ℝ) ^ (12 * n / 100) / (2 : ℝ) ^ (F / 2) := by ring
        linarith only [h1, h2, he1, he2, he3]
      have h54 : 52 * (2 : ℝ) ^ (12 * n / 100) / (2 : ℝ) ^ (F / 2) + 2 * (2 : ℝ) ^ (12 * n / 100) / (2 : ℝ) ^ (F / 2) =
          54 * (2 : ℝ) ^ (12 * n / 100) / (2 : ℝ) ^ (F / 2) := by ring
      linarith only [ht1, ht2, h54]
    have hMm : (M : ℝ) * (2 * Bβ * δu + 2 / (2 : ℝ) ^ F) ≤
        108 * ((n : ℝ) + 1) * (2 : ℝ) ^ (12 * n / 100) / (2 : ℝ) ^ (F / 2) := by
      calc (M : ℝ) * (2 * Bβ * δu + 2 / (2 : ℝ) ^ F)
          ≤ (2 * ((n : ℝ) + 1)) * (54 * (2 : ℝ) ^ (12 * n / 100) / (2 : ℝ) ^ (F / 2)) :=
            mul_le_mul hM_le hin (by positivity) (by positivity)
        _ = 108 * ((n : ℝ) + 1) * (2 : ℝ) ^ (12 * n / 100) / (2 : ℝ) ^ (F / 2) := by ring
    have h5n : 5 * (2 : ℝ) ^ (12 * n / 100) / (2 : ℝ) ^ (F / 2) ≤
        12 * ((n : ℝ) + 1) * (2 : ℝ) ^ (12 * n / 100) / (2 : ℝ) ^ (F / 2) := by
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      exact mul_le_mul_of_nonneg_right (by linarith only [h1n]) (by positivity)
    have h120 : 12 * ((n : ℝ) + 1) * (2 : ℝ) ^ (12 * n / 100) / (2 : ℝ) ^ (F / 2) +
        108 * ((n : ℝ) + 1) * (2 : ℝ) ^ (12 * n / 100) / (2 : ℝ) ^ (F / 2) =
        120 * ((n : ℝ) + 1) * (2 : ℝ) ^ (12 * n / 100) / (2 : ℝ) ^ (F / 2) := by ring
    linarith only [h5, h5n, hMm, h120]
  have hn1_sq : (n : ℝ) + 1 ≤ ((n : ℝ) + 1) ^ 2 := by nlinarith only [h1n]
  have h1_sq : (1 : ℝ) ≤ ((n : ℝ) + 1) ^ 2 := by nlinarith only [h1n]
  set U : ℝ := ((n : ℝ) + 1) ^ 2 * (2 : ℝ) ^ (60 * n / 100) / (2 : ℝ) ^ (F / 2)
  have hU0 : 0 ≤ U := by positivity
  have ha1 : 2 * (R_len : ℝ) * (5 * δβ + (M : ℝ) * (2 * Bβ * δu + 2 / (2 : ℝ) ^ F)) ≤ 240 * U := by
    calc _ ≤ 2 * (R_len : ℝ) * (120 * ((n : ℝ) + 1) * (2 : ℝ) ^ (12 * n / 100) / (2 : ℝ) ^ (F / 2)) :=
          mul_le_mul_of_nonneg_left hEterm (by positivity)
      _ = 240 * (((n : ℝ) + 1) * ((R_len : ℝ) * (2 : ℝ) ^ (12 * n / 100)) / (2 : ℝ) ^ (F / 2)) := by ring
      _ ≤ 240 * U :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
            (mul_le_mul hn1_sq hR12 (by positivity) (by positivity)) (by positivity)) (by norm_num)
  have ha2 : (60 * (κ : ℝ) ^ 2 / (2 : ℝ) ^ F) * (2 * (R_len : ℝ) * Bβ) ≤ 120 * U := by
    have hκ2 : (κ : ℝ) ^ 2 ≤ ((n : ℝ) + 1) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hκ_leR 2
    have hrew1 : (60 * (κ : ℝ) ^ 2 / (2 : ℝ) ^ F) * (2 * (R_len : ℝ) * Bβ) =
        (120 * ((κ : ℝ) ^ 2 * ((R_len : ℝ) * Bβ))) / (2 : ℝ) ^ F := by ring
    have hrew2 : (120 * (((n : ℝ) + 1) ^ 2 * (2 : ℝ) ^ (60 * n / 100))) / (2 : ℝ) ^ (F / 2) = 120 * U := by
      dsimp only [U]; ring
    rw [hrew1, ← hrew2]
    have h1 := mul_le_mul_of_nonneg_left (mul_le_mul hκ2 hRB (by positivity) (by positivity)) (by norm_num : (0 : ℝ) ≤ 120)
    calc _ ≤ (120 * (((n : ℝ) + 1) ^ 2 * (2 : ℝ) ^ (60 * n / 100))) / (2 : ℝ) ^ F :=
          div_le_div_of_nonneg_right h1 (by positivity)
      _ ≤ _ := div_le_div_of_nonneg_left (by positivity) (by positivity)
          (pow_le_pow_right₀ (by norm_num) (Nat.div_le_self F 2))
  have ha3 : 4 * (2 : ℝ) ^ κ / (2 : ℝ) ^ F ≤ 4 * U := by
    have hκ60 : (2 : ℝ) ^ κ ≤ (2 : ℝ) ^ (60 * n / 100) := pow_le_pow_right₀ (by norm_num) (by omega)
    calc 4 * (2 : ℝ) ^ κ / (2 : ℝ) ^ F
        ≤ 4 * (2 : ℝ) ^ (60 * n / 100) / (2 : ℝ) ^ (F / 2) := by
          calc _ ≤ 4 * (2 : ℝ) ^ (60 * n / 100) / (2 : ℝ) ^ F :=
                div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hκ60 (by norm_num)) (by positivity)
            _ ≤ _ := div_le_div_of_nonneg_left (by positivity) (by positivity)
                (pow_le_pow_right₀ (by norm_num) (Nat.div_le_self F 2))
      _ ≤ 4 * U := by
          dsimp only [U]; rw [show 4 * (((n : ℝ) + 1) ^ 2 * (2 : ℝ) ^ (60 * n / 100) / (2 : ℝ) ^ (F / 2)) =
            4 * (((n : ℝ) + 1) ^ 2 * (2 : ℝ) ^ (60 * n / 100)) / (2 : ℝ) ^ (F / 2) by ring]
          refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (by norm_num)) (by positivity)
          nlinarith only [h1_sq, show (0 : ℝ) ≤ (2 : ℝ) ^ (60 * n / 100) by positivity]
  have ha4 : (2 * (R_len : ℝ) * Bβ) * ((M : ℝ) / (2 : ℝ) ^ F) ≤ 4 * U := by
    have h1 : (M : ℝ) * ((R_len : ℝ) * Bβ) ≤ 2 * (((n : ℝ) + 1) ^ 2 * (2 : ℝ) ^ (60 * n / 100)) := by
      calc (M : ℝ) * ((R_len : ℝ) * Bβ)
          ≤ (2 * ((n : ℝ) + 1)) * (2 : ℝ) ^ (60 * n / 100) := mul_le_mul hM_le hRB (by positivity) (by positivity)
        _ = 2 * (((n : ℝ) + 1) * (2 : ℝ) ^ (60 * n / 100)) := by ring
        _ ≤ 2 * (((n : ℝ) + 1) ^ 2 * (2 : ℝ) ^ (60 * n / 100)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hn1_sq (by positivity)) (by norm_num)
    rw [show (2 * (R_len : ℝ) * Bβ) * ((M : ℝ) / (2 : ℝ) ^ F) =
      (2 * ((M : ℝ) * ((R_len : ℝ) * Bβ))) / (2 : ℝ) ^ F by ring]
    calc _ ≤ (4 * (((n : ℝ) + 1) ^ 2 * (2 : ℝ) ^ (60 * n / 100))) / (2 : ℝ) ^ F :=
          div_le_div_of_nonneg_right (by linarith only [h1]) (by positivity)
      _ ≤ (4 * (((n : ℝ) + 1) ^ 2 * (2 : ℝ) ^ (60 * n / 100))) / (2 : ℝ) ^ (F / 2) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity)
            (pow_le_pow_right₀ (by norm_num) (Nat.div_le_self F 2))
      _ = 4 * U := by dsimp only [U]; ring
  have ha5 : 2 / (2 : ℝ) ^ F ≤ 2 * U := by
    have h1 : (2 : ℝ) ≤ 2 * (((n : ℝ) + 1) ^ 2 * (2 : ℝ) ^ (60 * n / 100)) := by
      nlinarith only [h1_sq, h1_le_60]
    calc 2 / (2 : ℝ) ^ F
        ≤ (2 * (((n : ℝ) + 1) ^ 2 * (2 : ℝ) ^ (60 * n / 100))) / (2 : ℝ) ^ F :=
          div_le_div_of_nonneg_right h1 (by positivity)
      _ ≤ (2 * (((n : ℝ) + 1) ^ 2 * (2 : ℝ) ^ (60 * n / 100))) / (2 : ℝ) ^ (F / 2) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity)
            (pow_le_pow_right₀ (by norm_num) (Nat.div_le_self F 2))
      _ = 2 * U := by dsimp only [U]; ring
  have hnum_le : (M : ℝ) * (2 * (R_len : ℝ) * (5 * δβ + (M : ℝ) * (2 * Bβ * δu + 2 / 2 ^ F)) +
      (60 * (κ : ℝ) ^ 2 / 2 ^ F) * (2 * (R_len : ℝ) * Bβ) + 4 * (2 : ℝ) ^ κ / 2 ^ F +
      (2 * (R_len : ℝ) * Bβ) * ((M : ℝ) / 2 ^ F) + 2 / 2 ^ F) ≤ 1 / 8 := by
    have hinner : 2 * (R_len : ℝ) * (5 * δβ + (M : ℝ) * (2 * Bβ * δu + 2 / 2 ^ F)) +
        (60 * (κ : ℝ) ^ 2 / 2 ^ F) * (2 * (R_len : ℝ) * Bβ) + 4 * (2 : ℝ) ^ κ / 2 ^ F +
        (2 * (R_len : ℝ) * Bβ) * ((M : ℝ) / 2 ^ F) + 2 / 2 ^ F ≤ 400 * U := by
      linarith only [ha1, ha2, ha3, ha4, ha5, hU0]
    calc _ ≤ (2 * ((n : ℝ) + 1)) * (400 * U) := mul_le_mul hM_le hinner (by positivity) (by positivity)
      _ = (800 * ((n : ℝ) + 1) ^ 3 * (2 : ℝ) ^ (60 * n / 100)) / (2 : ℝ) ^ (F / 2) := by dsimp only [U]; ring
      _ ≤ 1 / 8 := by
          rw [div_le_div_iff₀ (by positivity) (by norm_num), one_mul]
          have h34 : ((n : ℝ) + 1) ^ 3 ≤ ((n : ℝ) + 1) ^ 4 := pow_le_pow_right₀ h1n (by norm_num)
          have h800 : 800 * ((n : ℝ) + 1) ^ 3 * 8 ≤ (2 : ℝ) ^ (n / 4) := by
            have h64 : 800 * ((n : ℝ) + 1) ^ 3 * 8 ≤ (2 : ℝ) ^ 40 * ((n : ℝ) + 1) ^ 4 := by
              nlinarith only [h34, show (6400 : ℝ) ≤ (2 : ℝ) ^ 40 by norm_num,
                show (0 : ℝ) ≤ ((n : ℝ) + 1) ^ 3 by positivity]
            linarith only [h64, h2n4]
          calc 800 * ((n : ℝ) + 1) ^ 3 * (2 : ℝ) ^ (60 * n / 100) * 8
              = (800 * ((n : ℝ) + 1) ^ 3 * 8) * (2 : ℝ) ^ (60 * n / 100) := by ring
            _ ≤ (2 : ℝ) ^ (n / 4) * (2 : ℝ) ^ (60 * n / 100) :=
                mul_le_mul_of_nonneg_right h800 (by positivity)
            _ = (2 : ℝ) ^ (n / 4 + 60 * n / 100) := by rw [← pow_add]
            _ ≤ (2 : ℝ) ^ (F / 2) := pow_le_pow_right₀ (by norm_num) (by dsimp only [F]; unfold F_hs; omega)
  have htay_le : (R_len : ℝ) * Bβ * 16 * ((1 / 2 : ℝ) ^ M * 2 ^ 24) ≤ 1 / 8 := by
    have h2 : (1 / 2 : ℝ) ^ M = 1 / (2 : ℝ) ^ M := one_div_pow 2 M
    rw [h2, show (R_len : ℝ) * Bβ * 16 * (1 / (2 : ℝ) ^ M * 2 ^ 24) =
      ((R_len : ℝ) * Bβ * (2 : ℝ) ^ 28) / (2 : ℝ) ^ M by ring]
    rw [div_le_div_iff₀ (by positivity) (by norm_num), one_mul]
    calc (R_len : ℝ) * Bβ * (2 : ℝ) ^ 28 * 8
        ≤ (2 : ℝ) ^ (60 * n / 100) * (2 : ℝ) ^ 31 := by
          have h1 := mul_le_mul_of_nonneg_right hRB (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ 31)
          have h31 : (2 : ℝ) ^ 28 * 8 = (2 : ℝ) ^ 31 := by norm_num
          linarith only [h1, h31]
      _ = (2 : ℝ) ^ (60 * n / 100 + 31) := by rw [← pow_add]
      _ ≤ (2 : ℝ) ^ M := pow_le_pow_right₀ (by norm_num) (by dsimp only [M]; unfold tayDegR3; omega)
  linarith only [hnum_le, htay_le]

/-- **Master `nufftBucketsF` Accuracy Theorem**:
Eventually in `n`, for every outer prime `P ∈ (2^{L0R3 n}, 2^{L0R3 n + k0R3 n}]`,
bucket prime `m ∈ primeSet (LmR3 n) (kmR3 n)`, `K ≤ P`, sketch `sk` of length `≤ 2^(48 n / 100)`,
and any `(a, b, c0, cr)` and `h : Fin m`:
1. `‖toC (F_hs n) (nufftBucketsF ...) - bucketSum ...‖ ≤ 1 / 2`, AND
2. `‖toC 0 (shiftDivF (F_hs n) (nufftBucketsF ...)) - bucketSum ...‖ ≤ 3`! -/
theorem nufftBucketsF_err_eventually :
    ∀ᶠ n : ℕ in atTop,
      ∀ (P K m a b cr : ℕ) [NeZero P],
        2 ^ L0R3 n < P → P ≤ 2 ^ (L0R3 n + k0R3 n) →
        K ≤ P →
        (hm_mem : m ∈ primeSet (LmR3 n) (kmR3 n)) →
        ∀ (sk : List (ℕ × ℕ × ℕ)), sk.length ≤ 2 ^ (48 * n / 100) →
        ∀ (c0 : ZMod P) (h : Fin m),
          have hm : m ≤ 2 ^ fftExpR3 n :=
            (mem_primeSet hm_mem).2.2.trans
              (Nat.pow_le_pow_right (by norm_num) (by unfold fftExpR3; omega))
          ‖toC (F_hs n) (nufftBucketsF (F_hs n) (fftExpR3 n) P (Qmod n) K m (tayDegR3 n) a b c0.val cr hm sk h) -
            bucketSum P K m (unscaledSketch P (Qmod n) a b sk) c0 cr h.val‖ ≤ 1 / 2 ∧
          ‖toC 0 (shiftDivF (F_hs n) (nufftBucketsF (F_hs n) (fftExpR3 n) P (Qmod n) K m (tayDegR3 n) a b c0.val cr hm sk h)) -
            bucketSum P K m (unscaledSketch P (Qmod n) a b sk) c0 cr h.val‖ ≤ 3 := by
  have hdom : ∀ᶠ n : ℕ in atTop,
      1000 ≤ n ∧
      4 * (Nat.log2 n + 1) ≤ F_hs n ∧
      60 * fftExpR3 n * fftExpR3 n ≤ 2 ^ F_hs n ∧
      (2 : ℝ) ^ 40 * ((n : ℝ) + 1) ^ 4 ≤ (2 : ℝ) ^ (n / 4) ∧
      Nat.log2 n ≤ n / 20 := by
    have ht : Tendsto (fun n : ℕ => ((n : ℝ) + 1) ^ 4 / (2 : ℝ) ^ (n / 4)) atTop (𝓝 0) := by
      have hr : (1 : ℝ) < (2 : ℝ) ^ (1 / 4 : ℝ) := Real.one_lt_rpow (by norm_num) (by norm_num)
      have hpow := tendsto_pow_const_div_const_pow_of_one_lt 4 hr
      refine squeeze_zero' (Eventually.of_forall fun _ => by positivity) ?_ (by simpa using hpow.const_mul 32)
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
      have hnum : ((n : ℝ) + 1) ^ 4 ≤ 16 * (n : ℝ) ^ 4 := by
        have h1 := pow_le_pow_left₀ (by positivity) (show (n : ℝ) + 1 ≤ 2 * (n : ℝ) by linarith only [hn1]) 4
        linarith only [h1, show (2 * (n : ℝ)) ^ 4 = 16 * (n : ℝ) ^ 4 by ring]
      have hexp : (n : ℝ) / 4 - 1 ≤ ((n / 4 : ℕ) : ℝ) := by
        have h1R : 4 * ((n / 4 : ℕ) : ℝ) + ((n % 4 : ℕ) : ℝ) = (n : ℝ) := by exact_mod_cast Nat.div_add_mod n 4
        have h2R : ((n % 4 : ℕ) : ℝ) < 4 := by exact_mod_cast Nat.mod_lt n (by norm_num : 0 < 4)
        linarith only [h1R, h2R]
      have hden : ((2 : ℝ) ^ (1 / 4 : ℝ)) ^ n / 2 ≤ (2 : ℝ) ^ (n / 4) := by
        calc ((2 : ℝ) ^ (1 / 4 : ℝ)) ^ n / 2
            = (2 : ℝ) ^ ((n : ℝ) / 4 - 1) := by
              rw [← Real.rpow_natCast ((2 : ℝ) ^ (1 / 4 : ℝ)), ← Real.rpow_mul (by norm_num),
                Real.rpow_sub (by norm_num), Real.rpow_one]; congr 2; ring
          _ ≤ (2 : ℝ) ^ (n / 4) := by
              rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
      calc ((n : ℝ) + 1) ^ 4 / (2 : ℝ) ^ (n / 4)
          ≤ (16 * (n : ℝ) ^ 4) / (((2 : ℝ) ^ (1 / 4 : ℝ)) ^ n / 2) :=
            div_le_div₀ (by positivity) hnum (by positivity) hden
        _ = 32 * ((n : ℝ) ^ 4 / ((2 : ℝ) ^ (4⁻¹ : ℝ)) ^ n) := by norm_num; ring
    filter_upwards [eventually_ge_atTop 1000, (tendsto_order.mp ht).2 ((2 : ℝ) ^ (-40 : ℤ)) (by positivity)] with n hn hlt
    have hlog_le : Nat.log2 n ≤ n / 20 := by
      by_contra hgt; push Not at hgt
      have hpow : 2 ^ (n / 20) ≤ n :=
        (Nat.pow_le_pow_right (by norm_num) (by omega)).trans (Nat.log2_self_le (by omega))
      have hlin : ∀ m' : ℕ, 10 ≤ m' → 25 * m' < 2 ^ m' := by
        intro m' hm'; induction m', hm' using Nat.le_induction with
        | base => norm_num
        | succ k hk ih => rw [pow_succ]; omega
      have hbig := hlin (n / 20) (by omega)
      omega
    have h2n4 : (2 : ℝ) ^ 40 * ((n : ℝ) + 1) ^ 4 ≤ (2 : ℝ) ^ (n / 4) := by
      have h1 := (div_lt_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ (n / 4))).mp hlt
      rw [zpow_neg, show (2 : ℝ) ^ (40 : ℤ) = (2 : ℝ) ^ (40 : ℕ) by rfl] at h1
      have h2 := mul_le_mul_of_nonneg_left h1.le (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ 40)
      field_simp [(show (2 : ℝ) ^ 40 ≠ 0 by positivity)] at h2
      linarith only [h2]
    have hκ_le : fftExpR3 n ≤ n := by unfold fftExpR3 LmR3 kmR3; omega
    have h60κ : 60 * fftExpR3 n * fftExpR3 n ≤ 2 ^ F_hs n := by
      have hκR : (fftExpR3 n : ℝ) ≤ (n : ℝ) + 1 := by exact_mod_cast (show fftExpR3 n ≤ n + 1 by omega)
      have h1n : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
      have hsq : (fftExpR3 n : ℝ) ^ 2 ≤ ((n : ℝ) + 1) ^ 4 :=
        (pow_le_pow_left₀ (Nat.cast_nonneg _) hκR 2).trans (pow_le_pow_right₀ h1n (by norm_num))
      have h1 : (60 * (fftExpR3 n : ℝ) * (fftExpR3 n : ℝ)) ≤ (2 : ℝ) ^ 40 * ((n : ℝ) + 1) ^ 4 := by
        nlinarith only [hsq, show (60 : ℝ) ≤ (2 : ℝ) ^ 40 by norm_num, show (0 : ℝ) ≤ (fftExpR3 n : ℝ) ^ 2 by positivity]
      have h2 : (2 : ℝ) ^ (n / 4) ≤ (2 : ℝ) ^ F_hs n :=
        pow_le_pow_right₀ (by norm_num) (by unfold F_hs; omega)
      exact_mod_cast (h1.trans (h2n4.trans h2))
    exact ⟨hn, by unfold F_hs; omega, h60κ, h2n4, hlog_le⟩
  filter_upwards [hdom] with n ⟨hn, hQexp, h60κ, h2n4, hlog_le⟩
  intro P K m a b cr _ _hPlo hPhi hKP hm_mem sk hsk_len c0 h
  set F := F_hs n; set κ := fftExpR3 n; set Q := Qmod n; set M := tayDegR3 n
  have hm_props := mem_primeSet hm_mem
  have hm_pos : 0 < m := hm_props.1.pos
  have hP_pos : 0 < P := NeZero.pos P
  have hQ_pos : 0 < Q := by unfold Q Qmod; positivity
  have hQL : Q ∣ 2 ^ F := Nat.pow_dvd_pow 2 hQexp
  have hm4 : 4 * m ≤ 2 ^ κ := by
    have h1 := hm_props.2.2
    have h2 : 2 ^ κ = 4 * 2 ^ (LmR3 n + kmR3 n) := by dsimp only [κ]; unfold fftExpR3; rw [pow_add]; ring
    omega
  have hm_le : m ≤ 2 ^ κ := by omega
  have hF8 : 8 ≤ F := by dsimp only [F]; unfold F_hs; omega
  have hF3 : (F : ℝ) ≤ 3 * (n : ℝ) := by exact_mod_cast (show F ≤ 3 * n by dsimp only [F]; unfold F_hs; omega)
  have h1n : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have h4n : (n : ℝ) + 1 ≤ ((n : ℝ) + 1) ^ 4 := le_self_pow₀ h1n (by norm_num)
  have h30F : 30 * F ≤ 2 ^ F := by
    have h1 : (30 * (F : ℝ)) ≤ (2 : ℝ) ^ 40 * ((n : ℝ) + 1) ^ 4 := by
      nlinarith only [hF3, h1n, h4n, show (90 : ℝ) ≤ (2 : ℝ) ^ 40 by norm_num]
    have h2 : (2 : ℝ) ^ (n / 4) ≤ (2 : ℝ) ^ F := pow_le_pow_right₀ (by norm_num) (by dsimp only [F]; unfold F_hs; omega)
    exact_mod_cast (h1.trans (h2n4.trans h2))
  have hP_ub : (P : ℝ) ≤ (2 : ℝ) ^ (6 * n / 10) := by
    have hexp : L0R3 n + k0R3 n ≤ 6 * n / 10 := by unfold L0R3 k0R3; omega
    exact_mod_cast hPhi.trans (Nat.pow_le_pow_right (by norm_num) hexp)
  have hq0_ub : ((K / m : ℕ) : ℝ) ≤ (2 : ℝ) ^ (12 * n / 100) := by
    have h1 : K / m ≤ P / 2 ^ LmR3 n :=
      (Nat.div_le_div_right hKP).trans (Nat.div_le_div_left hm_props.2.1.le (by positivity))
    have h2 : P / 2 ^ LmR3 n ≤ 2 ^ (L0R3 n + k0R3 n - LmR3 n) := by
      have heq : 2 ^ (L0R3 n + k0R3 n) = 2 ^ (L0R3 n + k0R3 n - LmR3 n) * 2 ^ LmR3 n := by
        rw [← pow_add, Nat.sub_add_cancel (by unfold L0R3 k0R3 LmR3; omega)]
      exact (Nat.div_le_iff_le_mul_add_pred (by positivity)).mpr (by rw [Nat.mul_comm, ← heq]; omega)
    have h3 : L0R3 n + k0R3 n - LmR3 n ≤ 12 * n / 100 := by unfold L0R3 k0R3 LmR3; omega
    exact_mod_cast h1.trans (h2.trans (Nat.pow_le_pow_right (by norm_num) h3))
  have hκ_ub : κ ≤ 6 * n / 10 := by dsimp only [κ]; unfold fftExpR3 LmR3 kmR3; omega
  have hR_ub : (sk.length : ℝ) ≤ (2 : ℝ) ^ (48 * n / 100) := by exact_mod_cast hsk_len
  set q0 := K / m
  set pOf : ℕ × ℕ × ℕ → ℕ := fun e =>
    if e.1 = 0 ∨ e.1 = 1 then (((a * e.2.1 + c0.val + cr) % P) * 2 ^ κ) / P else 0
  set uOf : ℕ × ℕ × ℕ → ℝ := fun e =>
    if e.1 = 0 ∨ e.1 = 1 then
      2 * π * (m : ℝ) * (((((a * e.2.1 + c0.val + cr) % P) * 2 ^ κ) % P : ℕ) : ℝ) / ((P : ℝ) * (2 : ℝ) ^ κ)
    else 0
  set β1Of : ℕ × ℕ × ℕ → ℂ := fun e =>
    if e.1 = 0 ∨ e.1 = 1 then
      (if e.1 = 0 then (1 : ℂ) else -1) *
        cis1 ((e.2.2 : ℝ) / (Q : ℝ) + ((b * e.2.1 : ℕ) : ℝ) / (P : ℝ)) *
        geomSum q0 (((((a * e.2.1 + c0.val + cr) % P) * m : ℕ) : ℝ) / (P : ℝ))
    else 0
  set β2Of : ℕ × ℕ × ℕ → ℂ := fun e =>
    if e.1 = 0 ∨ e.1 = 1 then
      (if e.1 = 0 then (1 : ℂ) else -1) *
        cis1 ((e.2.2 : ℝ) / (Q : ℝ) + ((b * e.2.1 + ((a * e.2.1 + c0.val + cr) % P) * (q0 * m) : ℕ) : ℝ) / (P : ℝ))
    else 0
  have hp_lt : ∀ e : ℕ × ℕ × ℕ, pOf e < 2 ^ κ := fun e => by
    dsimp only [pOf]; split_ifs
    · have hlt : (a * e.2.1 + c0.val + cr) % P < P := Nat.mod_lt _ hP_pos
      exact (Nat.div_lt_iff_lt_mul hP_pos).mpr (by
        simpa [Nat.mul_comm] using Nat.mul_lt_mul_of_pos_right hlt (by positivity : 0 < 2 ^ κ))
    · positivity
  have hu_bd : ∀ e : ℕ × ℕ × ℕ, |uOf e| ≤ 2 := fun e => by
    dsimp only [uOf]; split_ifs
    · have hP0 : (0 : ℝ) < P := by exact_mod_cast hP_pos
      have hrem : ((((a * e.2.1 + c0.val + cr) % P) * 2 ^ κ % P : ℕ) : ℝ) ≤ P :=
        by exact_mod_cast (Nat.mod_lt _ hP_pos).le
      have hm4R : 4 * (m : ℝ) ≤ (2 : ℝ) ^ κ := by exact_mod_cast hm4
      rw [abs_of_nonneg (by positivity), div_le_iff₀ (by positivity)]
      have hpi : 2 * π ≤ 8 := by linarith [Real.pi_lt_d2]
      calc 2 * π * (m : ℝ) * ((((a * e.2.1 + c0.val + cr) % P) * 2 ^ κ % P : ℕ) : ℝ)
          ≤ 8 * (m : ℝ) * (P : ℝ) := mul_le_mul (mul_le_mul_of_nonneg_right hpi (Nat.cast_nonneg _)) hrem (Nat.cast_nonneg _) (by positivity)
        _ = 2 * ((P : ℝ) * (4 * (m : ℝ))) := by ring
        _ ≤ 2 * ((P : ℝ) * (2 : ℝ) ^ κ) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hm4R hP0.le) (by norm_num)
    · simp
  set δu : ℝ := 26 / (2 : ℝ) ^ (F / 2)
  have hδu1 : δu ≤ 1 := by
    dsimp only [δu]; rw [div_le_one (by positivity)]
    have h1 : (2 : ℝ) ^ 5 ≤ (2 : ℝ) ^ (F / 2) := pow_le_pow_right₀ (by norm_num) (by dsimp only [F]; unfold F_hs; omega)
    linarith only [h1, show (26 : ℝ) ≤ (2 : ℝ) ^ 5 by norm_num]
  set εα : ℝ := (30 * (F : ℝ) + 7) / 2 ^ F
  have hεα_bd : εα ≤ (2 : ℝ) ^ (n / 4) / (2 : ℝ) ^ F := by
    dsimp only [εα]; refine div_le_div_of_nonneg_right ?_ (by positivity)
    have h1 : 30 * (F : ℝ) + 7 ≤ (2 : ℝ) ^ 40 * ((n : ℝ) + 1) ^ 4 := by
      nlinarith only [hF3, h1n, h4n, show (200 : ℝ) ≤ (2 : ℝ) ^ 40 by norm_num]
    linarith only [h1, h2n4]
  have hε_geom : 30 * (F : ℝ) / 2 ^ F + 7 / 2 ^ F ≤ 1 / (2 * (P : ℝ)) := by
    rw [← add_div, div_le_div_iff₀ (by positivity) (by exact_mod_cast (show 0 < 2 * P by omega))]
    have h307 : 2 * (30 * (F : ℝ) + 7) ≤ (2 : ℝ) ^ (n / 4) := by
      have h1 : 2 * (30 * (F : ℝ) + 7) ≤ (2 : ℝ) ^ 40 * ((n : ℝ) + 1) ^ 4 := by
        nlinarith only [hF3, h1n, h4n, show (400 : ℝ) ≤ (2 : ℝ) ^ 40 by norm_num]
      linarith only [h1, h2n4]
    have h1 : (30 * (F : ℝ) + 7) * (2 * (P : ℝ)) ≤ (2 : ℝ) ^ (n / 4) * (2 : ℝ) ^ (6 * n / 10) := by
      calc (30 * (F : ℝ) + 7) * (2 * (P : ℝ)) = (2 * (30 * (F : ℝ) + 7)) * (P : ℝ) := by ring
        _ ≤ (2 : ℝ) ^ (n / 4) * (2 : ℝ) ^ (6 * n / 10) := mul_le_mul h307 hP_ub (Nat.cast_nonneg _) (by positivity)
    have h2 : (2 : ℝ) ^ (n / 4) * (2 : ℝ) ^ (6 * n / 10) ≤ (2 : ℝ) ^ F := by
      rw [← pow_add]; exact pow_le_pow_right₀ (by norm_num) (by dsimp only [F]; unfold F_hs; omega)
    linarith only [h1, h2]
  set B1 : ℝ := (q0 : ℝ)
  set δβ1 : ℝ := (5 * B1 + 8) * (P : ℝ) * εα + 14 / 2 ^ F
  have hδβ1_h : δβ1 ≤ 1 / (2 : ℝ) ^ (F / 2) := by
    have h1_le_12 : (1 : ℝ) ≤ (2 : ℝ) ^ (12 * n / 100) := one_le_pow₀ (by norm_num)
    have hB1P : (5 * B1 + 8) * (P : ℝ) ≤ 13 * (2 : ℝ) ^ (12 * n / 100) * (2 : ℝ) ^ (6 * n / 10) :=
      mul_le_mul (by linarith only [hq0_ub, h1_le_12]) hP_ub (Nat.cast_nonneg _) (by positivity)
    have hterm1 : (5 * B1 + 8) * (P : ℝ) * εα ≤ 13 * (2 : ℝ) ^ (97 * n / 100) / (2 : ℝ) ^ F := by
      calc (5 * B1 + 8) * (P : ℝ) * εα
          ≤ (13 * (2 : ℝ) ^ (12 * n / 100) * (2 : ℝ) ^ (6 * n / 10)) * ((2 : ℝ) ^ (n / 4) / (2 : ℝ) ^ F) :=
            mul_le_mul hB1P hεα_bd (by positivity) (by positivity)
        _ = 13 * ((2 : ℝ) ^ (12 * n / 100) * (2 : ℝ) ^ (6 * n / 10) * (2 : ℝ) ^ (n / 4)) / (2 : ℝ) ^ F := by ring
        _ ≤ 13 * (2 : ℝ) ^ (97 * n / 100) / (2 : ℝ) ^ F := by
            rw [← pow_add, ← pow_add]
            exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
              (pow_le_pow_right₀ (by norm_num) (by omega)) (by norm_num)) (by positivity)
    have h14 : (14 : ℝ) / (2 : ℝ) ^ F ≤ (2 : ℝ) ^ (97 * n / 100) / (2 : ℝ) ^ F :=
      div_le_div_of_nonneg_right ((show (14 : ℝ) ≤ (2 : ℝ) ^ 4 by norm_num).trans
        (pow_le_pow_right₀ (by norm_num) (by omega))) (by positivity)
    have h14x : 14 * (2 : ℝ) ^ (97 * n / 100) ≤ (2 : ℝ) ^ (100 * n / 100) := by
      calc 14 * (2 : ℝ) ^ (97 * n / 100) ≤ (2 : ℝ) ^ 4 * (2 : ℝ) ^ (97 * n / 100) :=
            mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
        _ = (2 : ℝ) ^ (4 + 97 * n / 100) := by rw [← pow_add]
        _ ≤ (2 : ℝ) ^ (100 * n / 100) := pow_le_pow_right₀ (by norm_num) (by omega)
    have hδβ1_bd : δβ1 ≤ (2 : ℝ) ^ (100 * n / 100) / (2 : ℝ) ^ F := by
      have hadd := add_le_add hterm1 h14
      have h14div : 13 * (2 : ℝ) ^ (97 * n / 100) / (2 : ℝ) ^ F + (2 : ℝ) ^ (97 * n / 100) / (2 : ℝ) ^ F =
          14 * (2 : ℝ) ^ (97 * n / 100) / (2 : ℝ) ^ F := by ring
      rw [h14div] at hadd
      exact hadd.trans (div_le_div_of_nonneg_right h14x (by positivity))
    refine hδβ1_bd.trans ?_
    rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul, ← pow_add]
    exact pow_le_pow_right₀ (by norm_num) (by dsimp only [F]; unfold F_hs; omega)
  have hεα_h : εα ≤ 1 / (2 : ℝ) ^ (F / 2) := by
    refine hεα_bd.trans ?_
    rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul, ← pow_add]
    exact pow_le_pow_right₀ (by norm_num) (by dsimp only [F]; unfold F_hs; omega)
  have hY1_err : ‖toC F (nufft1DF F κ m M hm_le (sk.map (makeTermMain F κ P Q m q0 a b c0.val cr)) h) -
      nufftExact κ m sk pOf uOf β1Of h‖ ≤ 1 / 4 := by
    have hne := nufft1DF_err (M_tay := M) (Bβ := B1) (δβ := δβ1) (δu := δu)
      hF8 h60κ hm_pos hm_le sk (makeTermMain F κ P Q m q0 a b c0.val cr) pOf uOf β1Of
      (Nat.cast_nonneg q0) (by positivity) (by positivity) hδu1
      (fun e _ => ⟨by dsimp only [makeTermMain, pOf]; split_ifs <;> rfl, hp_lt e⟩)
      (fun e _ => by
        dsimp only [β1Of]; by_cases hsg : e.1 = 0 ∨ e.1 = 1
        · rw [if_pos hsg, norm_mul, norm_mul, norm_cis1, mul_one,
            show ‖(if e.1 = 0 then (1 : ℂ) else -1)‖ = 1 by split_ifs <;> simp, one_mul]
          exact geomSum_norm_le q0 _
        · rw [if_neg hsg, norm_zero]; exact Nat.cast_nonneg q0)
      (fun e _ => hu_bd e)
      (fun e _ => by
        dsimp only [makeTermMain, uOf]; by_cases hsg : e.1 = 0 ∨ e.1 = 1
        · rw [if_pos hsg, if_pos hsg]; exact uF_approx_err hF8 hP_pos hm4 (Nat.mod_lt _ hP_pos).le
        · rw [if_neg hsg, if_neg hsg]; simp only [Int.cast_zero, zero_div, sub_zero, abs_zero]; positivity)
      (fun e _ => by
        dsimp only [makeTermMain, β1Of]; by_cases hsg : e.1 = 0 ∨ e.1 = 1
        · rw [if_pos hsg, if_pos hsg]
          set W := e.2.1; set Φ := e.2.2; set g := (a * W + c0.val + cr) % P
          set α0 := expA F F (((Φ % Q) * (2 ^ F / Q) + (b * W % P) * 2 ^ F / P) % 2 ^ F)
          set α : ℤ × ℤ := if e.1 = 0 then α0 else (-α0.1, -α0.2)
          set αEx : ℂ := (if e.1 = 0 then (1 : ℂ) else -1) * cis1 ((Φ : ℝ) / (Q : ℝ) + ((b * W : ℕ) : ℝ) / (P : ℝ))
          set gs := geomSumF F F P q0 ((g * m) % P)
          set gsEx : ℂ := geomSum q0 (((g * m : ℕ) : ℝ) / (P : ℝ))
          have hαe : ‖toC F α - αEx‖ ≤ εα := by
            have h0 := expA_phase_err hF8 h30F hP_pos hQ_pos hQL Φ (b * W)
            dsimp only [α, αEx]; split_ifs
            · simpa using h0
            · have hneg : toC F (-α0.1, -α0.2) = -toC F α0 := by apply Complex.ext <;> simp [toC, neg_div]
              rw [hneg, show -toC F α0 - (-1) * cis1 _ = -(toC F α0 - cis1 _) by ring, norm_neg]
              exact h0
          have hα_n : ‖toC F α‖ ≤ 2 := by
            have h1 : ‖αEx‖ = 1 := by dsimp only [αEx]; rw [norm_mul, norm_cis1, mul_one]; split_ifs <;> simp
            have hε1 : εα ≤ 1 := hεα_h.trans ((div_le_one (by positivity)).mpr (one_le_pow₀ (by norm_num)))
            have htr := norm_add_le (toC F α - αEx) αEx
            rw [sub_add_cancel, h1] at htr; linarith only [htr, hαe, hε1]
          have hgs_eq : geomSum q0 ((((g * m) % P : ℕ) : ℝ) / (P : ℝ)) = gsEx := by
            dsimp only [gsEx]; unfold geomSum; refine sum_congr rfl fun d _ => ?_
            have hP0 : (0 : ℝ) < P := by exact_mod_cast hP_pos
            have hdm : ((g * m : ℕ) : ℝ) = (P : ℝ) * (((g * m) / P : ℕ) : ℝ) + (((g * m) % P : ℕ) : ℝ) := by
              exact_mod_cast (Nat.div_add_mod (g * m) P).symm
            have heq : ((g * m : ℕ) : ℝ) / (P : ℝ) * (d : ℝ) =
                (((g * m) % P : ℕ) : ℝ) / (P : ℝ) * (d : ℝ) + ((((g * m / P) * d : ℕ) : ℤ) : ℝ) := by
              rw [hdm, Int.cast_natCast, Nat.cast_mul]; field_simp [hP0.ne']; ring
            rw [heq, cis1_add_int]
          have hgse : ‖toC F gs - gsEx‖ ≤ (2 * B1 + 4) * (P : ℝ) * εα + 6 / 2 ^ F := by
            rw [← hgs_eq]
            have h := geomSumF_err F F P q0 ((g * m) % P) hF8 h30F hP_pos hε_geom
            dsimp only [εα, B1]; rw [add_div]; exact h
          have hcm := cmulF_err F α gs
          change ‖toC F (cmulF F α gs) - αEx * gsEx‖ ≤ δβ1
          have hsp : toC F (cmulF F α gs) - αEx * gsEx =
              (toC F (cmulF F α gs) - toC F α * toC F gs) +
              (toC F α * (toC F gs - gsEx) + (toC F α - αEx) * gsEx) := by ring
          rw [hsp]
          refine (norm_add_le _ _).trans ?_
          refine (add_le_add hcm (norm_add_le _ _)).trans ?_
          have ht1 : ‖toC F α * (toC F gs - gsEx)‖ ≤ 2 * ((2 * B1 + 4) * (P : ℝ) * εα + 6 / 2 ^ F) := by
            rw [norm_mul]; exact mul_le_mul hα_n hgse (norm_nonneg _) (by norm_num)
          have ht2 : ‖(toC F α - αEx) * gsEx‖ ≤ εα * B1 := by
            rw [norm_mul]; exact mul_le_mul hαe (geomSum_norm_le q0 _) (norm_nonneg _) (by positivity)
          have hεB1 : εα * B1 ≤ B1 * (P : ℝ) * εα := by
            have h1 := mul_le_mul_of_nonneg_left (by exact_mod_cast hP_pos : (1 : ℝ) ≤ P) (by positivity : 0 ≤ B1 * εα)
            linarith only [h1, show B1 * εα * (P : ℝ) = B1 * (P : ℝ) * εα by ring, show B1 * εα * 1 = εα * B1 by ring]
          dsimp only [δβ1]
          have h14e : 2 / (2 : ℝ) ^ F + 2 * (6 / (2 : ℝ) ^ F) = 14 / (2 : ℝ) ^ F := by ring
          linarith only [ht1, ht2, hεB1, h14e]
        · rw [if_neg hsg, if_neg hsg]
          have h0 : toC F (0, 0) = 0 := by apply Complex.ext <;> simp [toC]
          change ‖toC F (0, 0) - 0‖ ≤ δβ1
          rw [h0, sub_zero, norm_zero]; positivity) h
    exact hne.trans (nufft_quarter_bound hn hκ_ub h2n4 hR_ub (Nat.cast_nonneg q0) hq0_ub (by positivity) hδβ1_h)
  have hY2_err : ‖toC F (nufft1DF F κ m M hm_le (sk.map (makeTermRem F κ P Q m q0 a b c0.val cr)) h) -
      nufftExact κ m sk pOf uOf β2Of h‖ ≤ 1 / 4 := by
    have hne := nufft1DF_err (M_tay := M) (Bβ := 1) (δβ := εα) (δu := δu)
      hF8 h60κ hm_pos hm_le sk (makeTermRem F κ P Q m q0 a b c0.val cr) pOf uOf β2Of
      zero_le_one (by positivity) (by positivity) hδu1
      (fun e _ => ⟨by dsimp only [makeTermRem, pOf]; split_ifs <;> rfl, hp_lt e⟩)
      (fun e _ => by
        dsimp only [β2Of]; by_cases hsg : e.1 = 0 ∨ e.1 = 1
        · rw [if_pos hsg, norm_mul, norm_cis1, mul_one,
            show ‖(if e.1 = 0 then (1 : ℂ) else -1)‖ = 1 by split_ifs <;> simp]
        · rw [if_neg hsg, norm_zero]; exact zero_le_one)
      (fun e _ => hu_bd e)
      (fun e _ => by
        dsimp only [makeTermRem, uOf]; by_cases hsg : e.1 = 0 ∨ e.1 = 1
        · rw [if_pos hsg, if_pos hsg]; exact uF_approx_err hF8 hP_pos hm4 (Nat.mod_lt _ hP_pos).le
        · rw [if_neg hsg, if_neg hsg]; simp only [Int.cast_zero, zero_div, sub_zero, abs_zero]; positivity)
      (fun e _ => by
        dsimp only [makeTermRem, β2Of]; by_cases hsg : e.1 = 0 ∨ e.1 = 1
        · rw [if_pos hsg, if_pos hsg]
          set W := e.2.1; set Φ := e.2.2; set g := (a * W + c0.val + cr) % P
          set β0 := expA F F (((Φ % Q) * (2 ^ F / Q) + ((b * W + g * (q0 * m)) % P) * 2 ^ F / P) % 2 ^ F)
          have h0 := expA_phase_err hF8 h30F hP_pos hQ_pos hQL Φ (b * W + g * (q0 * m))
          change ‖toC F (if e.1 = 0 then β0 else (-β0.1, -β0.2)) -
            (if e.1 = 0 then (1 : ℂ) else -1) * cis1 ((Φ : ℝ) / (Q : ℝ) + ((b * W + g * (q0 * m) : ℕ) : ℝ) / (P : ℝ))‖ ≤ εα
          by_cases he0 : e.1 = 0
          · rw [if_pos he0, if_pos he0, one_mul]; exact h0
          · rw [if_neg he0, if_neg he0]
            have hneg : toC F (-β0.1, -β0.2) = -toC F β0 := by apply Complex.ext <;> simp [toC, neg_div]
            rw [hneg, show -toC F β0 - (-1) * cis1 _ = -(toC F β0 - cis1 _) by ring, norm_neg]
            exact h0
        · rw [if_neg hsg, if_neg hsg]
          have h0 : toC F (0, 0) = 0 := by apply Complex.ext <;> simp [toC]
          change ‖toC F (0, 0) - 0‖ ≤ εα
          rw [h0, sub_zero, norm_zero]; positivity) h
    exact hne.trans (nufft_quarter_bound hn hκ_ub h2n4 hR_ub zero_le_one (one_le_pow₀ (by norm_num)) (by positivity) hεα_h)
  have hmain : ‖toC F (nufftBucketsF F κ P Q K m M a b c0.val cr hm_le sk h) -
      bucketSum P K m (unscaledSketch P Q a b sk) c0 cr h.val‖ ≤ 1 / 2 := by
    rw [bucketSum_unscaledSketch_eq hQ_pos hm_pos κ sk c0 h]
    unfold nufftBucketsF
    split_ifs
    · set z1 := toC F (nufft1DF F κ m M hm_le (sk.map (makeTermMain F κ P Q m q0 a b c0.val cr)) h)
      set z2 := toC F (nufft1DF F κ m M hm_le (sk.map (makeTermRem F κ P Q m q0 a b c0.val cr)) h)
      have hadd : toC F ((nufft1DF F κ m M hm_le (sk.map (makeTermMain F κ P Q m q0 a b c0.val cr)) h).1 +
          (nufft1DF F κ m M hm_le (sk.map (makeTermRem F κ P Q m q0 a b c0.val cr)) h).1,
          (nufft1DF F κ m M hm_le (sk.map (makeTermMain F κ P Q m q0 a b c0.val cr)) h).2 +
          (nufft1DF F κ m M hm_le (sk.map (makeTermRem F κ P Q m q0 a b c0.val cr)) h).2) = z1 + z2 := by
        apply Complex.ext <;> simp [z1, z2, toC, add_div]
      rw [hadd, show z1 + z2 - (nufftExact κ m sk pOf uOf β1Of h + nufftExact κ m sk pOf uOf β2Of h) =
        (z1 - nufftExact κ m sk pOf uOf β1Of h) + (z2 - nufftExact κ m sk pOf uOf β2Of h) by ring]
      exact (norm_add_le _ _).trans (by linarith only [hY1_err, hY2_err])
    · linarith only [hY1_err]
  refine ⟨hmain, ?_⟩
  have hsh := norm_shiftDivF_sub_toC F (nufftBucketsF F κ P Q K m M a b c0.val cr hm_le sk h)
  have htri := norm_add_le
    (toC 0 (shiftDivF F (nufftBucketsF F κ P Q K m M a b c0.val cr hm_le sk h)) -
      toC F (nufftBucketsF F κ P Q K m M a b c0.val cr hm_le sk h))
    (toC F (nufftBucketsF F κ P Q K m M a b c0.val cr hm_le sk h) -
      bucketSum P K m (unscaledSketch P Q a b sk) c0 cr h.val)
  rw [sub_add_sub_cancel] at htri
  linarith only [htri, hsh, hmain]

end SS.Fast.Harmonic

import Submission.Fast.HL.HsMath

/-!
# Pillar A Word-RAM Stockham FFT & Taylor NUFFT Bucket Engine (`HL/HsFft.lean`)

Implements and proves bit-for-bit execution equivalence for:
1. `hsFftC` ↔ `Nufft.fftF F κ` (zero bit-reversal Stockham autosort radix-2 FFT,
   using `fftF_err`-derived linear `L¹` magnitude bound `2 * S + 4 * 2^κ` — zero `5^κ` blowup!).
2. `hsNufft1DC` ↔ `HsNufft.nufft1DF F κ m M_tay hm terms` (2n-term Taylor NUFFT).
3. `hsNufftBucketsC` ↔ `fun h => shiftDivF F (nufftBucketsF F κ P Q K m M_tay a b c0 cr hm sk h)`
   (writes `aHsURe/Im[ubase + h]` for `h < m` while preserving all earlier `r' < r` slices).
-/

open Finset Real SS.Fast SS.Fast.Det SS.Fast.Harmonic

namespace SS.Fast.Impl.HL

/-! ## 1. Pure-Math Magnitude Bounds for `fftF`, `nufftTermStep`, `nufftBin`, `geomSumF` -/

/-- Tight `L¹` magnitude bound on `fftF F s y j` derived directly from `fftF_err`
with `X p = toC F (y p)` (linear in `∑ (|y.1| + |y.2|)`, NO `5^s` blowup!). -/
theorem fftF_abs_le {F s : ℕ} (hF : 8 ≤ F) (hs : 60 * s * s ≤ 2 ^ F)
    (y : Fin (2 ^ s) → ℤ × ℤ) (j : Fin (2 ^ s)) :
    |(fftF F s y j).1| ≤ 2 * (∑ p : Fin (2 ^ s), (|(y p).1| + |(y p).2|)) + 4 * (2 : ℤ) ^ s ∧
    |(fftF F s y j).2| ≤ 2 * (∑ p : Fin (2 ^ s), (|(y p).1| + |(y p).2|)) + 4 * (2 : ℤ) ^ s := by
  set X : Fin (2 ^ s) → ℂ := fun p => toC F (y p)
  have herr := fftF_err F s hF hs y X j
  have hzero : ∑ p : Fin (2 ^ s), ‖toC F (y p) - X p‖ = 0 := by
    simp [X]
  rw [hzero, mul_zero, zero_add] at herr
  have h2F : (0 : ℝ) < 2 ^ F := by positivity
  have hcoeff : 60 * (s : ℝ) ^ 2 / 2 ^ F ≤ 1 := by
    rw [div_le_one h2F]
    have : (60 * s * s : ℝ) ≤ (2 : ℝ) ^ F := by exact_mod_cast hs
    linarith [show 60 * (s : ℝ) ^ 2 = 60 * (s : ℝ) * (s : ℝ) by ring]
  have hdft_le : ‖dft s X j‖ ≤ ∑ p : Fin (2 ^ s), ‖X p‖ := by
    unfold dft
    calc ‖∑ p : Fin (2 ^ s), X p * cis1 _‖
        ≤ ∑ p : Fin (2 ^ s), ‖X p * cis1 _‖ := norm_sum_le _ _
      _ = ∑ p : Fin (2 ^ s), ‖X p‖ := sum_congr rfl fun p _ => by rw [norm_mul, norm_cis1, mul_one]
  have hnorm_le : ‖toC F (fftF F s y j)‖ ≤ 2 * (∑ p : Fin (2 ^ s), ‖X p‖) + 4 * (2 : ℝ) ^ s / 2 ^ F := by
    have htri := norm_add_le (toC F (fftF F s y j) - dft s X j) (dft s X j)
    rw [sub_add_cancel] at htri
    have hmul : 60 * (s : ℝ) ^ 2 / 2 ^ F * (∑ p : Fin (2 ^ s), ‖X p‖) ≤ ∑ p : Fin (2 ^ s), ‖X p‖ :=
      mul_le_of_le_one_left (sum_nonneg fun _ _ => norm_nonneg _) hcoeff
    linarith only [htri, herr, hdft_le, hmul]
  have hX_le : ∀ p : Fin (2 ^ s), ‖X p‖ ≤ ((|(y p).1| + |(y p).2| : ℤ) : ℝ) / 2 ^ F := fun p => by
    have h := Complex.norm_le_abs_re_add_abs_im (toC F (y p))
    simp only [X, toC, abs_div, abs_of_pos h2F] at h ⊢
    rw [Int.cast_add, Int.cast_abs, Int.cast_abs, add_div]; exact h
  have hsumX : ∑ p : Fin (2 ^ s), ‖X p‖ ≤ ((∑ p : Fin (2 ^ s), (|(y p).1| + |(y p).2|) : ℤ) : ℝ) / 2 ^ F := by
    calc ∑ p : Fin (2 ^ s), ‖X p‖
        ≤ ∑ p : Fin (2 ^ s), ((|(y p).1| + |(y p).2| : ℤ) : ℝ) / 2 ^ F := sum_le_sum fun p _ => hX_le p
      _ = (∑ p : Fin (2 ^ s), ((|(y p).1| + |(y p).2| : ℤ) : ℝ)) / 2 ^ F := by rw [← sum_div]
      _ = ((∑ p : Fin (2 ^ s), (|(y p).1| + |(y p).2|) : ℤ) : ℝ) / 2 ^ F := by push_cast; rfl
  have hmul2F : 2 ^ F * ‖toC F (fftF F s y j)‖ ≤
      ((2 * (∑ p : Fin (2 ^ s), (|(y p).1| + |(y p).2|)) + 4 * (2 : ℤ) ^ s : ℤ) : ℝ) := by
    have h1 := mul_le_mul_of_nonneg_left hnorm_le h2F.le
    have h2 : 2 ^ F * (2 * (∑ p : Fin (2 ^ s), ‖X p‖) + 4 * (2 : ℝ) ^ s / 2 ^ F) ≤
        2 ^ F * (2 * (((∑ p : Fin (2 ^ s), (|(y p).1| + |(y p).2|) : ℤ) : ℝ) / 2 ^ F) + 4 * (2 : ℝ) ^ s / 2 ^ F) :=
      mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left hsumX (by norm_num)) le_rfl) h2F.le
    have h3 : 2 ^ F * (2 * (((∑ p : Fin (2 ^ s), (|(y p).1| + |(y p).2|) : ℤ) : ℝ) / 2 ^ F) + 4 * (2 : ℝ) ^ s / 2 ^ F) =
        ((2 * (∑ p : Fin (2 ^ s), (|(y p).1| + |(y p).2|)) + 4 * (2 : ℤ) ^ s : ℤ) : ℝ) := by
      push_cast; field_simp [h2F.ne']
    linarith only [h1, h2, h3]
  have hre : (|(fftF F s y j).1| : ℝ) ≤ 2 ^ F * ‖toC F (fftF F s y j)‖ := by
    have h1 := Complex.abs_re_le_norm (toC F (fftF F s y j))
    simp only [toC, abs_div, abs_of_pos h2F] at h1
    rw [div_le_iff₀ h2F] at h1; rw [mul_comm] at h1
    have hcast : (|(fftF F s y j).1| : ℝ) = |((fftF F s y j).1 : ℝ)| := by exact_mod_cast rfl
    exact hcast.trans_le h1
  have him : (|(fftF F s y j).2| : ℝ) ≤ 2 ^ F * ‖toC F (fftF F s y j)‖ := by
    have h1 := Complex.abs_im_le_norm (toC F (fftF F s y j))
    simp only [toC, abs_div, abs_of_pos h2F] at h1
    rw [div_le_iff₀ h2F] at h1; rw [mul_comm] at h1
    have hcast : (|(fftF F s y j).2| : ℝ) = |((fftF F s y j).2 : ℝ)| := by exact_mod_cast rfl
    exact hcast.trans_le h1
  exact ⟨by exact_mod_cast hre.trans hmul2F, by exact_mod_cast him.trans hmul2F⟩

/-- Signed integer division magnitude bound `|a / b| ≤ |a| / b + 1` for `0 < b`. -/
theorem abs_ediv_le_add_one (a : ℤ) {b : ℤ} (hb : 0 < b) :
    |a / b| ≤ |a| / b + 1 := by
  by_cases ha : 0 ≤ a
  · rw [abs_of_nonneg ha, abs_of_nonneg (Int.ediv_nonneg ha hb.le)]; omega
  · push Not at ha
    have hdm : b * (a / b) + a % b = a := Int.mul_ediv_add_emod a b
    have hmod0 : 0 ≤ a % b := Int.emod_nonneg a (ne_of_gt hb)
    have hmodb : a % b < b := Int.emod_lt_of_pos a hb
    have hqle : a / b ≤ 0 := by
      by_contra hgt; push Not at hgt
      have : 0 < b * (a / b) := mul_pos hb hgt
      linarith only [hdm, hmod0, ha, this]
    rw [abs_of_neg ha, abs_of_nonpos hqle]
    have hle : -(a / b) - 1 ≤ (-a) / b := (Int.le_ediv_iff_mul_le hb).mpr (by linarith only [hdm, hmodb])
    linarith only [hle]

/-- Pure `ℤ` induction bound on iterated `nufftTermStep`: if `|u| ≤ 2 * 2^F` and
`|re|, |im| ≤ B` (`0 ≤ B`), then after `d` steps `|re|, |im| ≤ 2 * B + d + 1`. -/
theorem nufftTermStep_iter_abs_le (F : ℕ) {B : ℤ} (hB : 0 ≤ B)
    (t : ℕ × ℤ × ℤ × ℤ) (hu : |t.2.1| ≤ 2 * (2 : ℤ) ^ F)
    (hre : |t.2.2.1| ≤ B) (him : |t.2.2.2| ≤ B) :
    ∀ d : ℕ,
      let td := (List.range d).foldl (fun acc r => nufftTermStep F r acc) t
      td.1 = t.1 ∧ td.2.1 = t.2.1 ∧
      |td.2.2.1| ≤ 2 * B + (d : ℤ) ∧ |td.2.2.2| ≤ 2 * B + (d : ℤ) := by
  intro d; induction d with
  | zero =>
    simp only [List.range_zero, List.foldl_nil, Nat.cast_zero, add_zero]
    exact ⟨trivial, trivial, by linarith, by linarith⟩
  | succ k ih =>
    rcases ih with ⟨h1, h2, h3, h4⟩
    set tk := (List.range k).foldl (fun acc r => nufftTermStep F r acc) t
    have hstep : (List.range (k + 1)).foldl (fun acc r => nufftTermStep F r acc) t =
        nufftTermStep F k tk := by
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    rw [hstep]
    dsimp only
    refine ⟨by simpa [nufftTermStep] using h1, by simpa [nufftTermStep] using h2, ?_, ?_⟩
    · simp only [nufftTermStep, h2]
      set den : ℤ := ((k + 1 : ℕ) : ℤ) * (2 : ℤ) ^ F
      have hden : 0 < den := by dsimp only [den]; positivity
      have hdiv := abs_ediv_le_add_one (-tk.2.2.2 * t.2.1) hden
      have habs : |-tk.2.2.2 * t.2.1| = |tk.2.2.2| * |t.2.1| := by rw [abs_mul, abs_neg]
      rw [habs] at hdiv
      have hq : |tk.2.2.2| * |t.2.1| / den ≤ 2 * B + (k : ℤ) := by
        refine Int.ediv_le_of_le_mul hden ?_
        rcases k with _ | k'
        · have htk : tk = t := rfl
          rw [htk]
          have hd1 : den = (2 : ℤ) ^ F := by dsimp only [den]; simp
          rw [hd1]
          calc |t.2.2.2| * |t.2.1| ≤ B * (2 * (2 : ℤ) ^ F) :=
                mul_le_mul him hu (abs_nonneg _) hB
            _ = (2 * B + (0 : ℕ)) * (2 : ℤ) ^ F := by simp; ring
        · have h2le : 2 * (2 : ℤ) ^ F ≤ den := by
            dsimp only [den]; push_cast
            have : (2 : ℤ) ≤ ((k' : ℤ) + 1 + 1) := by omega
            exact mul_le_mul_of_nonneg_right this (by positivity)
          exact mul_le_mul h4 (hu.trans h2le) (abs_nonneg _) (by positivity)
      push_cast; linarith only [hdiv, hq]
    · simp only [nufftTermStep, h2]
      set den : ℤ := ((k + 1 : ℕ) : ℤ) * (2 : ℤ) ^ F
      have hden : 0 < den := by dsimp only [den]; positivity
      have hdiv := abs_ediv_le_add_one (tk.2.2.1 * t.2.1) hden
      rw [abs_mul] at hdiv
      have hq : |tk.2.2.1| * |t.2.1| / den ≤ 2 * B + (k : ℤ) := by
        refine Int.ediv_le_of_le_mul hden ?_
        rcases k with _ | k'
        · have htk : tk = t := rfl
          rw [htk]
          have hd1 : den = (2 : ℤ) ^ F := by dsimp only [den]; simp
          rw [hd1]
          calc |t.2.2.1| * |t.2.1| ≤ B * (2 * (2 : ℤ) ^ F) :=
                mul_le_mul hre hu (abs_nonneg _) hB
            _ = (2 * B + (0 : ℕ)) * (2 : ℤ) ^ F := by simp; ring
        · have h2le : 2 * (2 : ℤ) ^ F ≤ den := by
            dsimp only [den]; push_cast
            have : (2 : ℤ) ≤ ((k' : ℤ) + 1 + 1) := by omega
            exact mul_le_mul_of_nonneg_right this (by positivity)
          exact mul_le_mul h3 (hu.trans h2le) (abs_nonneg _) (by positivity)
      push_cast; linarith only [hdiv, hq]

/-- `L¹` sum of `nufftBin κ cur` is bounded by the `L¹` sum over `cur`. -/
theorem nufftBin_sum_abs_le (κ : ℕ) (cur : List (ℕ × ℤ × ℤ × ℤ)) :
    ∑ p : Fin (2 ^ κ), (|(nufftBin κ cur p).1| + |(nufftBin κ cur p).2|) ≤
      (cur.map fun t => |t.2.2.1| + |t.2.2.2|).sum := by
  have hgen : ∀ (l : List (ℕ × ℤ × ℤ × ℤ)) (acc : Fin (2 ^ κ) → ℤ × ℤ),
      ∑ p : Fin (2 ^ κ),
        (|(l.foldl (fun a t => if t.1 = p.val then (a.1 + t.2.2.1, a.2 + t.2.2.2) else a) (acc p)).1| +
         |(l.foldl (fun a t => if t.1 = p.val then (a.1 + t.2.2.1, a.2 + t.2.2.2) else a) (acc p)).2|) ≤
      (∑ p : Fin (2 ^ κ), (|(acc p).1| + |(acc p).2|)) + (l.map fun t => |t.2.2.1| + |t.2.2.2|).sum := by
    intro l; induction l with
    | nil => intro acc; simp
    | cons t rest ih =>
      intro acc
      let acc' : Fin (2 ^ κ) → ℤ × ℤ := fun p =>
        if t.1 = p.val then ((acc p).1 + t.2.2.1, (acc p).2 + t.2.2.2) else acc p
      have hfold : ∀ p, (t :: rest).foldl (fun a s => if s.1 = p.val then (a.1 + s.2.2.1, a.2 + s.2.2.2) else a) (acc p) =
          rest.foldl (fun a s => if s.1 = p.val then (a.1 + s.2.2.1, a.2 + s.2.2.2) else a) (acc' p) :=
        fun _ => rfl
      simp_rw [hfold]
      refine (ih acc').trans ?_
      simp only [List.map_cons, List.sum_cons]
      have hstep : ∑ p : Fin (2 ^ κ), (|(acc' p).1| + |(acc' p).2|) ≤
          (∑ p : Fin (2 ^ κ), (|(acc p).1| + |(acc p).2|)) + (|t.2.2.1| + |t.2.2.2|) := by
        by_cases ht : t.1 < 2 ^ κ
        · let p0 : Fin (2 ^ κ) := ⟨t.1, ht⟩
          have h1 : ∀ p : Fin (2 ^ κ), |(acc' p).1| + |(acc' p).2| ≤
              (|(acc p).1| + |(acc p).2|) + (if p = p0 then |t.2.2.1| + |t.2.2.2| else 0) := fun p => by
            dsimp only [acc']
            by_cases hp : t.1 = p.val
            · have hp0 : p = p0 := Fin.ext hp.symm
              rw [if_pos hp, if_pos hp0]
              have := abs_add_le (acc p).1 t.2.2.1
              have := abs_add_le (acc p).2 t.2.2.2
              linarith
            · have hp0 : p ≠ p0 := fun h => hp (congrArg Fin.val h).symm
              rw [if_neg hp, if_neg hp0, add_zero]
          calc ∑ p : Fin (2 ^ κ), (|(acc' p).1| + |(acc' p).2|)
              ≤ ∑ p : Fin (2 ^ κ), ((|(acc p).1| + |(acc p).2|) + (if p = p0 then |t.2.2.1| + |t.2.2.2| else 0)) :=
                sum_le_sum fun p _ => h1 p
            _ = (∑ p : Fin (2 ^ κ), (|(acc p).1| + |(acc p).2|)) + (|t.2.2.1| + |t.2.2.2|) := by
                rw [sum_add_distrib, Finset.sum_ite_eq' univ p0]; simp
        · have h1 : ∀ p : Fin (2 ^ κ), acc' p = acc p := fun p => by
            dsimp only [acc']; rw [if_neg (by omega)]
          simp_rw [h1]
          have : 0 ≤ |t.2.2.1| + |t.2.2.2| := by positivity
          linarith
      linarith only [hstep]
  simpa [nufftBin] using hgen cur (fun _ => (0, 0))

/-- Linear `L¹`-based magnitude bound on `nufft1DF` outputs for `hBktBd` and `hU_bd`. -/
theorem nufft1DF_abs_le {F κ m M_tay : ℕ} {B_in : ℤ} (hF : 8 ≤ F) (h60κ : 60 * κ * κ ≤ 2 ^ F)
    (hm_pos : 0 < m) (hm_le : m ≤ 2 ^ κ) (hB0 : 0 ≤ B_in)
    (terms : List (ℕ × ℤ × ℤ × ℤ))
    (hTerms : ∀ t ∈ terms, t.1 < 2 ^ κ ∧ |t.2.1| ≤ 2 * (2 : ℤ) ^ F ∧ |t.2.2.1| ≤ B_in ∧ |t.2.2.2| ≤ B_in)
    (h : Fin m) :
    let S : ℤ := (terms.length : ℤ) * (2 * (2 * B_in + (M_tay : ℤ)))
    |(nufft1DF F κ m M_tay hm_le terms h).1| ≤ (M_tay : ℤ) * (2 * S + 4 * (2 : ℤ) ^ κ + 1) ∧
    |(nufft1DF F κ m M_tay hm_le terms h).2| ≤ (M_tay : ℤ) * (2 * S + 4 * (2 : ℤ) ^ κ + 1) := by
  dsimp only
  set S : ℤ := (terms.length : ℤ) * (2 * (2 * B_in + (M_tay : ℤ)))
  let stOf : ℕ → List (ℕ × ℤ × ℤ × ℤ) × (Fin m → ℤ × ℤ) × (Fin m → ℤ) := fun d =>
    (List.range d).foldl (nufftIter F κ m hm_le) (terms, fun _ => (0, 0), fun _ => (2 ^ F : ℤ))
  have hst_cur : ∀ d, (stOf d).1 = terms.map (fun t => (List.range d).foldl (fun acc r => nufftTermStep F r acc) t) := by
    intro d; induction d with
    | zero => simp [stOf]
    | succ k ih =>
      dsimp only [stOf] at ih ⊢
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      simp only [nufftIter, ih, List.map_map]
      refine List.map_congr_left fun t _ => ?_
      dsimp only [Function.comp_def]
      simp only [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
  have hst_hpow : ∀ d, 0 ≤ (stOf d).2.2 h ∧ (stOf d).2.2 h ≤ 2 ^ F := by
    intro d; induction d with
    | zero => simp [stOf]
    | succ k ih =>
      dsimp only [stOf] at ih ⊢
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      simp only [nufftIter]
      refine ⟨Int.ediv_nonneg (mul_nonneg ih.1 (Int.natCast_nonneg _)) (Int.natCast_nonneg _), ?_⟩
      refine Int.ediv_le_of_le_mul (by exact_mod_cast hm_pos) ?_
      have hh : (h.val : ℤ) ≤ (m : ℤ) := by exact_mod_cast h.isLt.le
      exact mul_le_mul ih.2 hh (Int.natCast_nonneg _) (by positivity)
  have hmain : ∀ d ≤ M_tay,
      |((stOf d).2.1 h).1| ≤ (d : ℤ) * (2 * S + 4 * (2 : ℤ) ^ κ + 1) ∧
      |((stOf d).2.1 h).2| ≤ (d : ℤ) * (2 * S + 4 * (2 : ℤ) ^ κ + 1) := by
    intro d; induction d with
    | zero => intro _; simp [stOf]
    | succ k ih =>
      intro hkM
      obtain ⟨ih1, ih2⟩ := ih (by omega)
      have hstep : stOf (k + 1) = nufftIter F κ m hm_le (stOf k) k := by
        dsimp only [stOf]; rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      rw [hstep]; simp only [nufftIter]
      set cur := (stOf k).1
      have hcur_len : cur.length = terms.length := by rw [show cur = (stOf k).1 from rfl, hst_cur]; simp
      have hS_cur : ∑ p : Fin (2 ^ κ), (|(nufftBin κ cur p).1| + |(nufftBin κ cur p).2|) ≤ S := by
        refine (nufftBin_sum_abs_le κ cur).trans ?_
        have hlm : ∀ (l : List (ℕ × ℤ × ℤ × ℤ)),
            (∀ t ∈ l, |t.2.2.1| + |t.2.2.2| ≤ 2 * (2 * B_in + (M_tay : ℤ))) →
            (l.map fun t => |t.2.2.1| + |t.2.2.2|).sum ≤ (l.length : ℤ) * (2 * (2 * B_in + (M_tay : ℤ))) := by
          intro l; induction l with
          | nil => intro _; simp
          | cons a r ihr =>
            intro ha; simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
            linarith [ha a List.mem_cons_self, ihr fun b hb => ha b (List.mem_cons_of_mem _ hb)]
        have hlen := hlm cur fun t ht => by
          rw [show cur = (stOf k).1 from rfl, hst_cur, List.mem_map] at ht
          rcases ht with ⟨t0, ht0, rfl⟩
          have h0 := hTerms t0 ht0
          have hb := nufftTermStep_iter_abs_le F hB0 t0 h0.2.1 h0.2.2.1 h0.2.2.2 k
          have hkZ : (k : ℤ) ≤ (M_tay : ℤ) := by exact_mod_cast (show k ≤ M_tay by omega)
          linarith only [hb.2.2.1, hb.2.2.2, hkZ]
        rwa [hcur_len] at hlen
      let hκ : Fin (2 ^ κ) := ⟨h.val, lt_of_lt_of_le h.isLt hm_le⟩
      have hY := fftF_abs_le hF h60κ (nufftBin κ cur) hκ
      have hY1 : |(fftF F κ (nufftBin κ cur) hκ).1| ≤ 2 * S + 4 * (2 : ℤ) ^ κ := by linarith only [hY.1, hS_cur]
      have hY2 : |(fftF F κ (nufftBin κ cur) hκ).2| ≤ 2 * S + 4 * (2 : ℤ) ^ κ := by linarith only [hY.2, hS_cur]
      have hhp := hst_hpow k
      have h2Fp : (0 : ℤ) < 2 ^ F := by positivity
      have hd1 : |((fftF F κ (nufftBin κ cur) hκ).1 * (stOf k).2.2 h) / (2 ^ F : ℤ)| ≤ 2 * S + 4 * (2 : ℤ) ^ κ + 1 := by
        have h1 := abs_ediv_le_add_one ((fftF F κ (nufftBin κ cur) hκ).1 * (stOf k).2.2 h) h2Fp
        have h2 : |(fftF F κ (nufftBin κ cur) hκ).1 * (stOf k).2.2 h| / (2 ^ F : ℤ) ≤ 2 * S + 4 * (2 : ℤ) ^ κ := by
          refine Int.ediv_le_of_le_mul h2Fp ?_
          rw [abs_mul, abs_of_nonneg hhp.1]
          exact mul_le_mul hY1 hhp.2 hhp.1 (by positivity)
        linarith only [h1, h2]
      have hd2 : |((fftF F κ (nufftBin κ cur) hκ).2 * (stOf k).2.2 h) / (2 ^ F : ℤ)| ≤ 2 * S + 4 * (2 : ℤ) ^ κ + 1 := by
        have h1 := abs_ediv_le_add_one ((fftF F κ (nufftBin κ cur) hκ).2 * (stOf k).2.2 h) h2Fp
        have h2 : |(fftF F κ (nufftBin κ cur) hκ).2 * (stOf k).2.2 h| / (2 ^ F : ℤ) ≤ 2 * S + 4 * (2 : ℤ) ^ κ := by
          refine Int.ediv_le_of_le_mul h2Fp ?_
          rw [abs_mul, abs_of_nonneg hhp.1]
          exact mul_le_mul hY2 hhp.2 hhp.1 (by positivity)
        linarith only [h1, h2]
      refine ⟨?_, ?_⟩
      · have htri := abs_add_le ((stOf k).2.1 h).1 (((fftF F κ (nufftBin κ cur) hκ).1 * (stOf k).2.2 h) / (2 ^ F : ℤ))
        push_cast; linarith only [htri, ih1, hd1]
      · have htri := abs_add_le ((stOf k).2.1 h).2 (((fftF F κ (nufftBin κ cur) hκ).2 * (stOf k).2.2 h) / (2 ^ F : ℤ))
        push_cast; linarith only [htri, ih2, hd2]
  exact hmain M_tay le_rfl

/-- Nonnegativity and upper bound `0 ≤ twopiF F ≤ 8 * 2^F` for `F ≥ 16`. -/
theorem twopiF_nonneg_and_le {F : ℕ} (hF : 16 ≤ F) :
    0 ≤ twopiF F ∧ twopiF F ≤ 8 * (2 : ℤ) ^ F := by
  have hnn : 0 ≤ twopiF F := by
    unfold twopiF; rw [hv_eq]
    exact mul_nonneg (Int.natCast_nonneg _) (by positivity)
  have herr := twopiF_err F (by omega)
  rw [abs_le] at herr
  have h2F : (0 : ℝ) < 2 ^ F := by positivity
  have h100 : (100 : ℝ) / (2 : ℝ) ^ (F / 2) ≤ 1 := by
    rw [div_le_one (by positivity)]
    have h1 : (2 : ℝ) ^ 8 ≤ (2 : ℝ) ^ (F / 2) := pow_le_pow_right₀ (by norm_num) (by omega)
    linarith only [h1, show (100 : ℝ) ≤ (2 : ℝ) ^ 8 by norm_num]
  have hleR : ((twopiF F : ℤ) : ℝ) / 2 ^ F ≤ 8 := by linarith [herr.2, h100, Real.pi_lt_d2]
  have hle2 : ((twopiF F : ℤ) : ℝ) ≤ ((8 * (2 : ℤ) ^ F : ℤ) : ℝ) := by
    have := (div_le_iff₀ h2F).mp hleR
    push_cast; linarith only [this]
  exact ⟨hnn, by exact_mod_cast hle2⟩

/-- Helper supplying `hsGeomSumC_den`'s `hDen` hypothesis directly from `geomSumF_err` preconditions! -/
theorem geomSumF_hDen_of_err {F P L a W_b : ℕ} (hF : 8 ≤ F) (h30F : 30 * F ≤ 2 ^ F)
    (hP : 0 < P) (hε : 30 * (F : ℝ) / 2 ^ F + 7 / 2 ^ F ≤ 1 / (2 * (P : ℝ)))
    (hLPW : (2 * (P : ℤ) + 1) * (2 : ℤ) ^ (2 * F + 2) < (2 : ℤ) ^ W_b) :
    L ≠ 0 → a % P ≠ 0 →
      0 < (eeF F F (2 * P) (a % P)).2 ∧
      |((eeF F F (2 * P) ((L * (a % P)) % (2 * P))).2 * (2 ^ F : ℤ)) / (eeF F F (2 * P) (a % P)).2| *
        2 ^ (F + 1) < (2 : ℤ) ^ W_b := by
  intro _ hr0
  set r := a % P
  have hr1 : 1 ≤ r := by omega
  have hrP : r < P := Nat.mod_lt a hP
  have hP0 : (0 : ℝ) < P := by exact_mod_cast hP
  have h2F : (0 : ℝ) < 2 ^ F := by positivity
  have hsin_ge : 2 / (P : ℝ) ≤ Real.sin (π * (r : ℝ) / P) := sin_pi_div_ge hr1 hrP
  have herr_den := eeF_err F F (2 * P) r hF h30F (by omega)
  have hden_im : |((eeF F F (2 * P) r).2 : ℝ) / 2 ^ F - Real.sin (π * (r : ℝ) / P)| ≤
      30 * (F : ℝ) / 2 ^ F + 7 / 2 ^ F := by
    have h1 := (Complex.abs_im_le_norm (toC F (eeF F F (2 * P) r) - cis1 ((r : ℝ) / ((2 * P : ℕ) : ℝ)))).trans herr_den
    have harg : 2 * π * ((r : ℝ) / ((2 * P : ℕ) : ℝ)) = π * (r : ℝ) / P := by
      push_cast; field_simp [hP0.ne']
    rw [Complex.sub_im, cis1_im, harg] at h1
    simpa [toC] using h1
  have hden_lo : 1 / (P : ℝ) ≤ ((eeF F F (2 * P) r).2 : ℝ) / 2 ^ F := by
    rw [abs_le] at hden_im
    have h2 : (1 / (P : ℝ)) + 1 / (2 * (P : ℝ)) ≤ 2 / (P : ℝ) := by
      field_simp [hP0.ne']; linarith
    linarith only [hsin_ge, hden_im.1, hε, h2]
  have hden_posR : (0 : ℝ) < ((eeF F F (2 * P) r).2 : ℝ) := by
    have := (le_div_iff₀ h2F).mp hden_lo
    have h1 : (0 : ℝ) < 1 / (P : ℝ) * 2 ^ F := by positivity
    linarith only [this, h1]
  have hden_pos : 0 < (eeF F F (2 * P) r).2 := by exact_mod_cast hden_posR
  refine ⟨hden_pos, ?_⟩
  set denZ := (eeF F F (2 * P) r).2
  set numZ := (eeF F F (2 * P) ((L * r) % (2 * P))).2
  have hnum_bd : |numZ| ≤ 2 ^ (F + 1) := (expA_bd F hF F ((L * r) % (2 * P) * 2 ^ F / (2 * P)) h30F).2
  have hden_ge_int : (2 : ℤ) ^ F ≤ (P : ℤ) * denZ := by
    have h1 : (2 : ℝ) ^ F ≤ (P : ℝ) * (denZ : ℝ) := by
      have h2 := (le_div_iff₀ h2F).mp hden_lo
      have h3 := mul_le_mul_of_nonneg_left h2 hP0.le
      field_simp [hP0.ne'] at h3
      linarith only [h3]
    exact_mod_cast h1
  have hrat_le : |(numZ * (2 ^ F : ℤ)) / denZ| ≤ (2 * (P : ℤ) + 1) * (2 : ℤ) ^ F := by
    have h1 := abs_ediv_le_add_one (numZ * (2 ^ F : ℤ)) hden_pos
    have h2 : |numZ * (2 ^ F : ℤ)| / denZ ≤ 2 * (P : ℤ) * (2 : ℤ) ^ F := by
      refine Int.ediv_le_of_le_mul hden_pos ?_
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℤ) < 2 ^ F)]
      calc |numZ| * (2 : ℤ) ^ F ≤ 2 ^ (F + 1) * (2 : ℤ) ^ F :=
            mul_le_mul_of_nonneg_right hnum_bd (by positivity)
        _ = 2 * (2 : ℤ) ^ F * (2 : ℤ) ^ F := by rw [pow_succ']
        _ ≤ 2 * ((P : ℤ) * denZ) * (2 : ℤ) ^ F :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hden_ge_int (by norm_num)) (by positivity)
        _ = (2 * (P : ℤ) * (2 : ℤ) ^ F) * denZ := by ring
    have h1F : (1 : ℤ) ≤ (2 : ℤ) ^ F := one_le_pow₀ (by norm_num)
    linarith only [h1, h2, h1F]
  have hmul := mul_le_mul_of_nonneg_right hrat_le (by positivity : (0 : ℤ) ≤ 2 ^ (F + 1))
  have heq : (2 * (P : ℤ) + 1) * (2 : ℤ) ^ F * (2 : ℤ) ^ (F + 1) ≤ (2 * (P : ℤ) + 1) * (2 : ℤ) ^ (2 * F + 2) := by
    rw [mul_assoc, ← pow_add]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) (by omega)) (by positivity)
  linarith only [hmul, heq, hLPW]

/-! ## 2. Stockham Autosort Radix-2 FFT (`hsFftC`) -/

/-- Stockham autosort radix-2 FFT: transforms `aHsFft0Re/Im[0 .. 2^hfK - 1]` in-place
to match `fftF F hfK` bit-for-bit (preserving `fL` via `hfSavL`). -/
def hsFftC : Cm :=
  .seq (.asg hfSavL (.r fL))
  (.seq (.asg hfN (.bin .shl (.k 1) (.r hfK)))
  (.seq (.asg hfLen (.k 1))
  (.seq (.asg hfStr (.r hfN))
  (.seq (.rep hfS hfK
          (.seq (.asg hfStr2 (.r hfStr))
          (.seq (.asg hfStr (.bin .div (.r hfStr) (.k 2)))
          (.seq (.asg fL (.bin .add (.r hfS) (.k 1)))
          (.seq (.rep hfJ hfLen
                  (.seq (.asg ey (.r hfJ))
                  (.seq (expC 9 10)
                  (.seq (.asg hfTw1 (.r ez1))
                  (.seq (.asg hfTw2 (.r ez2))
                        (.rep hfQ hfStr
                          (.seq (.asg hfIdxE (.bin .add (.bin .mul (.r hfJ) (.r hfStr2)) (.r hfQ)))
                          (.seq (.asg hfIdxO (.bin .add (.r hfIdxE) (.r hfStr)))
                          (.seq (.asg hfE1 (.ld aHsFft0Re (.r hfIdxE)))
                          (.seq (.asg hfE2 (.ld aHsFft0Im (.r hfIdxE)))
                          (.seq (.asg hfO1 (.ld aHsFft0Re (.r hfIdxO)))
                          (.seq (.asg hfO2 (.ld aHsFft0Im (.r hfIdxO)))
                          (.seq (cmulC hfO1 hfO2 hfTw1 hfTw2 hfM1 hfM2)
                          (.seq (.asg hfIdx1 (.bin .add (.bin .mul (.r hfJ) (.r hfStr)) (.r hfQ)))
                          (.seq (.asg hfIdx2 (.bin .add (.bin .mul (.bin .add (.r hfJ) (.r hfLen)) (.r hfStr)) (.r hfQ)))
                          (.seq (.sto aHsFft1Re (.r hfIdx1) (.bin .add (.r hfE1) (.r hfO1)))
                          (.seq (.sto aHsFft1Im (.r hfIdx1) (.bin .add (.r hfE2) (.r hfO2)))
                          (.seq (.sto aHsFft1Re (.r hfIdx2) (.bin .sub (.r hfE1) (.r hfO1)))
                                (.sto aHsFft1Im (.r hfIdx2) (.bin .sub (.r hfE2) (.r hfO2)))))))))))))))))))))
          (.seq (.rep hfI hfN
                  (.seq (.sto aHsFft0Re (.r hfI) (.ld aHsFft1Re (.r hfI)))
                        (.sto aHsFft0Im (.r hfI) (.ld aHsFft1Im (.r hfI)))))
                (.asg hfLen (.bin .mul (.r hfLen) (.k 2)))))))))
        (.asg fL (.r hfSavL))))))

theorem hsFftC_wfB : wfcB 2300 hsFftC = true := by decide +kernel

section
variable (E : Env)

/-- Stockham slice helper: `slice x s q p = x (p * 2^(κ - s) + q)`. -/
private def stSlice {κ : ℕ} (x : Fin (2 ^ κ) → ℤ × ℤ) (s : ℕ) (hs : s ≤ κ) (q : ℕ) (hq : q < 2 ^ (κ - s)) :
    Fin (2 ^ s) → ℤ × ℤ := fun p =>
  x ⟨p.val * 2 ^ (κ - s) + q, by
    have h1 : (p.val + 1) * 2 ^ (κ - s) ≤ 2 ^ s * 2 ^ (κ - s) := Nat.mul_le_mul_right _ p.isLt
    rw [← pow_add, Nat.add_sub_of_le hs] at h1
    rw [add_mul, one_mul] at h1; omega⟩

private lemma stSlice_sum_abs_le {κ : ℕ} (x : Fin (2 ^ κ) → ℤ × ℤ) (s : ℕ) (hs : s ≤ κ)
    (q : ℕ) (hq : q < 2 ^ (κ - s)) :
    ∑ p : Fin (2 ^ s), (|(stSlice x s hs q hq p).1| + |(stSlice x s hs q hq p).2|) ≤
      ∑ r : Fin (2 ^ κ), (|(x r).1| + |(x r).2|) := by
  let idx : Fin (2 ^ s) → Fin (2 ^ κ) := fun p =>
    ⟨p.val * 2 ^ (κ - s) + q, by
      have h1 : (p.val + 1) * 2 ^ (κ - s) ≤ 2 ^ s * 2 ^ (κ - s) := Nat.mul_le_mul_right _ p.isLt
      rw [← pow_add, Nat.add_sub_of_le hs] at h1
      rw [add_mul, one_mul] at h1; omega⟩
  have hinj : Function.Injective idx := fun p1 p2 heq => by
    have hval := congrArg Fin.val heq
    dsimp only [idx] at hval
    have hmul : p1.val * 2 ^ (κ - s) = p2.val * 2 ^ (κ - s) := Nat.add_right_cancel hval
    exact Fin.ext (Nat.eq_of_mul_eq_mul_right (by positivity) hmul)
  have heq : ∑ p : Fin (2 ^ s), (|(stSlice x s hs q hq p).1| + |(stSlice x s hs q hq p).2|) =
      ∑ r ∈ univ.image idx, (|(x r).1| + |(x r).2|) := by
    rw [sum_image (fun a _ b _ h => hinj h)]; rfl
  rw [heq]
  exact sum_le_univ_sum_of_nonneg fun r => by positivity

set_option maxHeartbeats 400000 in
theorem hsFftC_den (σ : St) (F κ : ℕ) (S : ℤ) (x : Fin (2 ^ κ) → ℤ × ℤ)
    (hx : FixH E σ F F) (hT : TabP E 9 10 F F σ)
    (hκF : κ ≤ F) (h60κ : 60 * κ * κ ≤ 2 ^ F)
    (hAF : E.A * (F + 2) ≤ 2 ^ (E.w - 1)) (hAκ : E.A * (2 ^ κ + 1) ≤ 2 ^ (E.w - 1))
    (h2κw : 2 ^ κ < 2 ^ E.w) (hQ2 : 2 ^ F < 2 ^ (E.w - 2))
    (hS0 : 0 ≤ S) (hS : ∑ p : Fin (2 ^ κ), (|(x p).1| + |(x p).2|) ≤ S)
    (hBM : 2 * ((2 * S + 4 * (2 : ℤ) ^ κ) * 2 ^ (F + 1)) < 2 ^ (E.w - 2))
    (rK : σ.reg hfK = κ)
    (hIn : ∀ p : Fin (2 ^ κ), σ.arr aHsFft0Re p.val = zenc E.w (x p).1 ∧
      σ.arr aHsFft0Im p.val = zenc E.w (x p).2) :
    ∃ τ c, den E hsFftC σ = (.ok τ, c) ∧ c ≤ κ * (2 ^ κ * (105 * κ + 420) + 80) + 60 ∧
      (∀ h : Fin (2 ^ κ), τ.arr aHsFft0Re h.val = zenc E.w (fftF F κ x h).1 ∧
        τ.arr aHsFft0Im h.val = zenc E.w (fftF F κ x h).2) ∧
      (∀ y, y ∉ wr hsFftC → τ.reg y = σ.reg y) ∧
      (∀ a, a ≠ aHsFft0Re → a ≠ aHsFft0Im → a ≠ aHsFft1Re → a ≠ aHsFft1Im → τ.arr a = σ.arr a) ∧
      τ.reg fL = F ∧ τ.reg hfN = 2 ^ κ ∧ τ.pos = σ.pos := by
  have hw := hx.hw
  have hF8 := hx.hF
  have h1w : 1 < 2 ^ E.w := Nat.one_lt_two_pow (by omega)
  have h2w : 2 < 2 ^ E.w := lt_of_lt_of_le (by norm_num : 2 < 2 ^ 2) (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hQlt : 2 ^ F < 2 ^ E.w := Nat.pow_lt_pow_right (by norm_num) (by omega)
  have hFlt : F < 2 ^ E.w := lt_trans Nat.lt_two_pow_self hQlt
  have hκlt : κ < 2 ^ E.w := lt_of_le_of_lt hκF hFlt
  -- Preamble: save fL, compute hfN = 2^κ, hfLen = 1, hfStr = 2^κ
  have d0 := den_asg_eq (E := E) (σ := σ) (x := hfSavL) (e := .r fL) (by simp [sf]) (ev_r' hx.rL hFlt) hFlt
  set σ0 := σ.set hfSavL F
  have eN : ev E σ0 (.bin .shl (.k 1) (.r hfK)) = 2 ^ κ := by
    have h1 := ev_shl (ev_k h1w) (ev_r' (show σ0.reg hfK = κ by simp [σ0, rK]) hκlt) (by rw [one_mul]; exact h2κw)
    rwa [one_mul] at h1
  have d1 := den_asg_eq (E := E) (σ := σ0) (x := hfN) (by simp [sf]) eN h2κw
  set σ1 := σ0.set hfN (2 ^ κ)
  have d2 := den_asg_eq (E := E) (σ := σ1) (x := hfLen) (e := .k 1) (by simp [sf]) (ev_k h1w) h1w
  set σ2 := σ1.set hfLen 1
  have d3 := den_asg_eq (E := E) (σ := σ2) (x := hfStr) (e := .r hfN) (by simp [sf]) (ev_r' (by simp [σ2, σ1]) h2κw) h2κw
  set σ3 := σ2.set hfStr (2 ^ κ)
  -- Outer stage loop `s = 0 .. κ - 1`
  let bQ : Cm :=
    .seq (.asg hfIdxE (.bin .add (.bin .mul (.r hfJ) (.r hfStr2)) (.r hfQ)))
    (.seq (.asg hfIdxO (.bin .add (.r hfIdxE) (.r hfStr)))
    (.seq (.asg hfE1 (.ld aHsFft0Re (.r hfIdxE)))
    (.seq (.asg hfE2 (.ld aHsFft0Im (.r hfIdxE)))
    (.seq (.asg hfO1 (.ld aHsFft0Re (.r hfIdxO)))
    (.seq (.asg hfO2 (.ld aHsFft0Im (.r hfIdxO)))
    (.seq (cmulC hfO1 hfO2 hfTw1 hfTw2 hfM1 hfM2)
    (.seq (.asg hfIdx1 (.bin .add (.bin .mul (.r hfJ) (.r hfStr)) (.r hfQ)))
    (.seq (.asg hfIdx2 (.bin .add (.bin .mul (.bin .add (.r hfJ) (.r hfLen)) (.r hfStr)) (.r hfQ)))
    (.seq (.sto aHsFft1Re (.r hfIdx1) (.bin .add (.r hfE1) (.r hfO1)))
    (.seq (.sto aHsFft1Im (.r hfIdx1) (.bin .add (.r hfE2) (.r hfO2)))
    (.seq (.sto aHsFft1Re (.r hfIdx2) (.bin .sub (.r hfE1) (.r hfO1)))
          (.sto aHsFft1Im (.r hfIdx2) (.bin .sub (.r hfE2) (.r hfO2))))))))))))))
  let bJ : Cm :=
    .seq (.asg ey (.r hfJ))
    (.seq (expC 9 10)
    (.seq (.asg hfTw1 (.r ez1))
    (.seq (.asg hfTw2 (.r ez2))
          (.rep hfQ hfStr bQ))))
  let bCpy : Cm :=
    .seq (.sto aHsFft0Re (.r hfI) (.ld aHsFft1Re (.r hfI)))
         (.sto aHsFft0Im (.r hfI) (.ld aHsFft1Im (.r hfI)))
  let bS : Cm :=
    .seq (.asg hfStr2 (.r hfStr))
    (.seq (.asg hfStr (.bin .div (.r hfStr) (.k 2)))
    (.seq (.asg fL (.bin .add (.r hfS) (.k 1)))
    (.seq (.rep hfJ hfLen bJ)
    (.seq (.rep hfI hfN bCpy)
          (.asg hfLen (.bin .mul (.r hfLen) (.k 2)))))))
  let IS : ℕ → St → Prop := fun s τ =>
    ∃ hs : s ≤ κ, τ.reg fF = F ∧ τ.reg fQ = 2 ^ F ∧ τ.reg fH = 2 ^ (E.w - 1) ∧
    τ.reg hfSavL = F ∧ τ.reg hfK = κ ∧ τ.reg hfN = 2 ^ κ ∧
    τ.reg hfLen = 2 ^ s ∧ τ.reg hfStr = 2 ^ (κ - s) ∧
    (∀ (j : Fin (2 ^ s)) (q : ℕ) (hq : q < 2 ^ (κ - s)),
      τ.arr aHsFft0Re (j.val * 2 ^ (κ - s) + q) = zenc E.w (fftF F s (stSlice x s hs q hq) j).1 ∧
      τ.arr aHsFft0Im (j.val * 2 ^ (κ - s) + q) = zenc E.w (fftF F s (stSlice x s hs q hq) j).2) ∧
    (∀ a, a ≠ aHsFft0Re → a ≠ aHsFft0Im → a ≠ aHsFft1Re → a ≠ aHsFft1Im → τ.arr a = σ.arr a) ∧
    τ.pos = σ.pos
  have hIS0 : IS 0 σ3 := by
    refine ⟨Nat.zero_le κ, by simp [σ3, σ2, σ1, σ0, hx.rF], by simp [σ3, σ2, σ1, σ0, hx.rQ],
      by simp [σ3, σ2, σ1, σ0, hx.rH], by simp [σ3, σ2, σ1, σ0], by simp [σ3, σ2, σ1, σ0, rK],
      by simp [σ3, σ2, σ1], by simp [σ3, σ2], by simp [σ3], ?_, fun _ _ _ _ _ => rfl, rfl⟩
    intro j q hq
    have hj0 : j.val = 0 := by omega
    have hqκ : q < 2 ^ κ := by simpa using hq
    have hst : fftF F 0 (stSlice x 0 (Nat.zero_le κ) q hq) j = x ⟨q, hqκ⟩ := by
      simp [fftF, stSlice, hj0]
    rw [hst, hj0, zero_mul, zero_add]
    exact hIn ⟨q, hqκ⟩
  have hK3 : σ3.reg hfK = κ := by simp [σ3, σ2, σ1, σ0, rK]
  obtain ⟨τ4, c4, d4, hc4, hIS4⟩ := rep_inv (E := E) (s := bS) (c := hfS) (n := hfK) (σ := σ3)
    (by rw [hK3]; exact hκlt) (2 ^ κ * (105 * κ + 420) + 70) IS hIS0 (by
      intro s hs τ ⟨_, rFτ, rQτ, rHτ, rSavτ, rKτ, rNτ, rLenτ, rStrτ, hBuf0, hArrτ, hPosτ⟩
      rw [hK3] at hs
      set τ0 := τ.set hfS s
      have hstr_eq : 2 ^ (κ - s) = 2 * 2 ^ (κ - (s + 1)) := by
        rw [show κ - s = (κ - (s + 1)) + 1 by omega, pow_succ']
      have hstr2_lt : 2 ^ (κ - s) < 2 ^ E.w := lt_of_le_of_lt (Nat.pow_le_pow_right (by norm_num) (by omega)) h2κw
      have hstr_lt : 2 ^ (κ - (s + 1)) < 2 ^ E.w := lt_of_le_of_lt (Nat.pow_le_pow_right (by norm_num) (by omega)) h2κw
      have hlen_lt : 2 ^ s < 2 ^ E.w := lt_of_le_of_lt (Nat.pow_le_pow_right (by norm_num) (by omega)) h2κw
      have hlen1_lt : 2 ^ (s + 1) < 2 ^ E.w := lt_of_le_of_lt (Nat.pow_le_pow_right (by norm_num) (by omega)) h2κw
      have hs1_lt : s + 1 < 2 ^ E.w := by omega
      have p0 := den_asg_eq (E := E) (σ := τ0) (x := hfStr2) (e := .r hfStr) (by simp [sf])
        (ev_r' (by simp [τ0, rStrτ]) hstr2_lt) hstr2_lt
      set τ1 := τ0.set hfStr2 (2 ^ (κ - s))
      have ediv : ev E τ1 (.bin .div (.r hfStr) (.k 2)) = 2 ^ (κ - (s + 1)) := by
        have h1 := ev_div (ev_r' (show τ1.reg hfStr = 2 ^ (κ - s) by simp [τ1, τ0, rStrτ]) hstr2_lt) (ev_k h2w)
        rw [hstr_eq, Nat.mul_div_right _ (by norm_num)] at h1; exact h1
      have p1 := den_asg_eq (E := E) (σ := τ1) (x := hfStr) (by simp [sf]) ediv hstr_lt
      set τ2 := τ1.set hfStr (2 ^ (κ - (s + 1)))
      have p2 := den_asg_eq (E := E) (σ := τ2) (x := fL) (e := .bin .add (.r hfS) (.k 1)) (by simp [sf])
        (ev_add (ev_r' (by simp [τ2, τ1, τ0]) (by omega)) (ev_k h1w) hs1_lt) hs1_lt
      set τ3 := τ2.set fL (s + 1)
      -- Invariant for loop over `j = 0 .. 2^s - 1`
      let IJ : ℕ → St → Prop := fun jLim υ =>
        FixH E υ F (s + 1) ∧ υ.reg hfSavL = F ∧ υ.reg hfK = κ ∧ υ.reg hfN = 2 ^ κ ∧
        υ.reg hfLen = 2 ^ s ∧ υ.reg hfStr = 2 ^ (κ - (s + 1)) ∧ υ.reg hfStr2 = 2 ^ (κ - s) ∧
        (∀ p, υ.arr aHsFft0Re p = τ.arr aHsFft0Re p ∧ υ.arr aHsFft0Im p = τ.arr aHsFft0Im p) ∧
        (∀ (j : Fin (2 ^ s)), j.val < jLim → ∀ (q : ℕ) (hq : q < 2 ^ (κ - (s + 1))),
          let hlo : Fin (2 ^ (s + 1)) := ⟨j.val, lt_trans j.isLt (Nat.pow_lt_pow_right (by norm_num) (by omega))⟩
          let hhi : Fin (2 ^ (s + 1)) := ⟨j.val + 2 ^ s, by rw [pow_succ']; omega⟩
          υ.arr aHsFft1Re (j.val * 2 ^ (κ - (s + 1)) + q) = zenc E.w (fftF F (s + 1) (stSlice x (s + 1) hs q hq) hlo).1 ∧
          υ.arr aHsFft1Im (j.val * 2 ^ (κ - (s + 1)) + q) = zenc E.w (fftF F (s + 1) (stSlice x (s + 1) hs q hq) hlo).2 ∧
          υ.arr aHsFft1Re ((j.val + 2 ^ s) * 2 ^ (κ - (s + 1)) + q) = zenc E.w (fftF F (s + 1) (stSlice x (s + 1) hs q hq) hhi).1 ∧
          υ.arr aHsFft1Im ((j.val + 2 ^ s) * 2 ^ (κ - (s + 1)) + q) = zenc E.w (fftF F (s + 1) (stSlice x (s + 1) hs q hq) hhi).2) ∧
        (∀ a, a ≠ aHsFft0Re → a ≠ aHsFft0Im → a ≠ aHsFft1Re → a ≠ aHsFft1Im → υ.arr a = σ.arr a) ∧
        υ.pos = σ.pos
      have hx3 : FixH E τ3 F (s + 1) :=
        ⟨hF8, le_trans (Nat.mul_le_mul_left 30 (show s + 1 ≤ F by omega)) hx.hL, by omega, hw,
          by simp [τ3, τ2, τ1, τ0, rFτ], by simp [τ3, τ2, τ1, τ0, rQτ], by simp [τ3, τ2, τ1, τ0, rHτ], by simp [τ3]⟩
      have hLen3 : τ3.reg hfLen = 2 ^ s := by simp [τ3, τ2, τ1, τ0, rLenτ]
      have hIJ0 : IJ 0 τ3 := ⟨hx3, by simp [τ3, τ2, τ1, τ0, rSavτ], by simp [τ3, τ2, τ1, τ0, rKτ],
        by simp [τ3, τ2, τ1, τ0, rNτ], hLen3, by simp [τ3, τ2], by simp [τ3, τ2, τ1],
        fun _ => ⟨rfl, rfl⟩, fun _ hj => absurd hj (Nat.not_lt_zero _), hArrτ, hPosτ⟩
      let hPerJ : ℕ := 105 * κ + 40 + 2 ^ (κ - (s + 1)) * 280
      obtain ⟨τJ, cJ, pJ, hcJ, hIJ⟩ := rep_inv (E := E) (s := bJ) (c := hfJ) (n := hfLen) (σ := τ3)
        (by rw [hLen3]; exact hlen_lt) hPerJ IJ hIJ0 (by
          intro j hj υ ⟨hxυ, rSavυ, rKυ, rNυ, rLenυ, rStrυ, rStr2υ, h0υ, h1υ, hArrυ, hPosυ⟩
          rw [hLen3] at hj
          set υ0 := υ.set hfJ j
          have hj_lt : j < 2 ^ E.w := by omega
          have q0 := den_asg_eq (E := E) (σ := υ0) (x := ey) (e := .r hfJ) (by simp [sf]) (ev_r' (by simp [υ0]) hj_lt) hj_lt
          set υ1 := υ0.set ey j
          have hx1 : FixH E υ1 F (s + 1) := hxυ.of (by simp [υ1, υ0]) (by simp [υ1, υ0]) (by simp [υ1, υ0]) (by simp [υ1, υ0])
          have hT1 : TabP E 9 10 F (s + 1) υ1 := fun m hm => by
            have hmF : m ≤ F + 1 := by omega
            have h9 := hArrυ 9 (by decide) (by decide) (by decide) (by decide)
            have h10 := hArrυ 10 (by decide) (by decide) (by decide) (by decide)
            simpa [υ1, υ0, h9, h10] using hT m hmF
          have hAs1 : E.A * (s + 1 + 2) ≤ 2 ^ (E.w - 1) := le_trans (Nat.mul_le_mul_left _ (by omega)) hAF
          obtain ⟨υ2, cE, q1, hcE, hE1, hE2, hFrE, hArrE, hPosE⟩ :=
            expC_den E υ1 9 10 F (s + 1) j hx1 hT1 hAs1 (by simp [υ1]) hj_lt
          have hKeepE : ∀ v ∈ [fF, fQ, fH, fL, hfSavL, hfK, hfN, hfLen, hfStr, hfStr2, hfJ],
              v ∉ wr (expC 9 10) := by simp [wr, expC, expB, cmulC, sdivC]
          have fE : ∀ v ∈ [fF, fQ, fH, fL, hfSavL, hfK, hfN, hfLen, hfStr, hfStr2, hfJ], υ2.reg v = υ1.reg v :=
            fun v hv => hFrE v (hKeepE v hv)
          set tw := expA F (s + 1) j
          have q2 := den_asg_eq (E := E) (σ := υ2) (x := hfTw1) (e := .r ez1) (by simp [sf]) (ev_zr hE1) (zenc_lt _ _)
          set υ3 := υ2.set hfTw1 (zenc E.w tw.1)
          have q3 := den_asg_eq (E := E) (σ := υ3) (x := hfTw2) (e := .r ez2) (by simp [sf])
            (ev_zr (z := tw.2) (by simp [υ3, hE2, tw])) (zenc_lt _ _)
          set υ4 := υ3.set hfTw2 (zenc E.w tw.2)
          have hx4 : FixH E υ4 F (s + 1) := hx1.of (by simp [υ4, υ3, fE fF (by simp)]) (by simp [υ4, υ3, fE fQ (by simp)])
            (by simp [υ4, υ3, fE fH (by simp)]) (by simp [υ4, υ3, fE fL (by simp)])
          have hStr4 : υ4.reg hfStr = 2 ^ (κ - (s + 1)) := by simp [υ4, υ3, fE hfStr (by simp), υ1, υ0, rStrυ]
          -- Inner loop over `q = 0 .. 2^(κ - (s + 1)) - 1`
          let IQ : ℕ → St → Prop := fun qLim ω =>
            FixH E ω F (s + 1) ∧ ω.reg hfSavL = F ∧ ω.reg hfK = κ ∧ ω.reg hfN = 2 ^ κ ∧
            ω.reg hfLen = 2 ^ s ∧ ω.reg hfStr = 2 ^ (κ - (s + 1)) ∧ ω.reg hfStr2 = 2 ^ (κ - s) ∧
            ω.reg hfJ = j ∧ ω.reg hfTw1 = zenc E.w tw.1 ∧ ω.reg hfTw2 = zenc E.w tw.2 ∧
            (∀ p, ω.arr aHsFft0Re p = τ.arr aHsFft0Re p ∧ ω.arr aHsFft0Im p = τ.arr aHsFft0Im p) ∧
            (∀ (j' : Fin (2 ^ s)), j'.val < j → ∀ (q : ℕ) (hq : q < 2 ^ (κ - (s + 1))),
              let hlo : Fin (2 ^ (s + 1)) := ⟨j'.val, lt_trans j'.isLt (Nat.pow_lt_pow_right (by norm_num) (by omega))⟩
              let hhi : Fin (2 ^ (s + 1)) := ⟨j'.val + 2 ^ s, by rw [pow_succ']; omega⟩
              ω.arr aHsFft1Re (j'.val * 2 ^ (κ - (s + 1)) + q) = zenc E.w (fftF F (s + 1) (stSlice x (s + 1) hs q hq) hlo).1 ∧
              ω.arr aHsFft1Im (j'.val * 2 ^ (κ - (s + 1)) + q) = zenc E.w (fftF F (s + 1) (stSlice x (s + 1) hs q hq) hlo).2 ∧
              ω.arr aHsFft1Re ((j'.val + 2 ^ s) * 2 ^ (κ - (s + 1)) + q) = zenc E.w (fftF F (s + 1) (stSlice x (s + 1) hs q hq) hhi).1 ∧
              ω.arr aHsFft1Im ((j'.val + 2 ^ s) * 2 ^ (κ - (s + 1)) + q) = zenc E.w (fftF F (s + 1) (stSlice x (s + 1) hs q hq) hhi).2) ∧
            (∀ (q : ℕ) (hq : q < 2 ^ (κ - (s + 1))), q < qLim →
              let hlo : Fin (2 ^ (s + 1)) := ⟨j, lt_trans hj (Nat.pow_lt_pow_right (by norm_num) (by omega))⟩
              let hhi : Fin (2 ^ (s + 1)) := ⟨j + 2 ^ s, by rw [pow_succ']; omega⟩
              ω.arr aHsFft1Re (j * 2 ^ (κ - (s + 1)) + q) = zenc E.w (fftF F (s + 1) (stSlice x (s + 1) hs q hq) hlo).1 ∧
              ω.arr aHsFft1Im (j * 2 ^ (κ - (s + 1)) + q) = zenc E.w (fftF F (s + 1) (stSlice x (s + 1) hs q hq) hlo).2 ∧
              ω.arr aHsFft1Re ((j + 2 ^ s) * 2 ^ (κ - (s + 1)) + q) = zenc E.w (fftF F (s + 1) (stSlice x (s + 1) hs q hq) hhi).1 ∧
              ω.arr aHsFft1Im ((j + 2 ^ s) * 2 ^ (κ - (s + 1)) + q) = zenc E.w (fftF F (s + 1) (stSlice x (s + 1) hs q hq) hhi).2) ∧
            (∀ a, a ≠ aHsFft0Re → a ≠ aHsFft0Im → a ≠ aHsFft1Re → a ≠ aHsFft1Im → ω.arr a = σ.arr a) ∧
            ω.pos = σ.pos
          have hArr4 : υ4.arr = υ.arr := by simp [υ4, υ3, hArrE, υ1, υ0]
          have hIQ0 : IQ 0 υ4 := ⟨hx4, by simp [υ4, υ3, fE hfSavL (by simp), υ1, υ0, rSavυ],
            by simp [υ4, υ3, fE hfK (by simp), υ1, υ0, rKυ], by simp [υ4, υ3, fE hfN (by simp), υ1, υ0, rNυ],
            by simp [υ4, υ3, fE hfLen (by simp), υ1, υ0, rLenυ], hStr4,
            by simp [υ4, υ3, fE hfStr2 (by simp), υ1, υ0, rStr2υ],
            by simp [υ4, υ3, fE hfJ (by simp), υ1, υ0], by simp [υ4, υ3], by simp [υ4],
            fun p => by rw [hArr4]; exact h0υ p,
            fun j' hj' q hq => by rw [hArr4]; exact h1υ j' hj' q hq,
            fun _ _ h => absurd h (Nat.not_lt_zero _),
            fun a h1 h2 h3 h4 => by rw [hArr4]; exact hArrυ a h1 h2 h3 h4,
            by simp [υ4, υ3, hPosE, υ1, υ0, hPosυ]⟩
          obtain ⟨υQ, cQ, q4, hcQ, hIQ⟩ := rep_inv (E := E) (s := bQ) (c := hfQ) (n := hfStr) (σ := υ4)
            (by rw [hStr4]; exact hstr_lt) 275 IQ hIQ0 (by
              intro q hq ω hIQω
              obtain ⟨hxω, rSavω, rKω, rNω, rLenω, rStrω, rStr2ω, rJω, rTw1ω, rTw2ω, h0ω, h1ω, hQω, hArrω, hPosω⟩ := hIQω
              rw [hStr4] at hq
              set ω0 := ω.set hfQ q
              have hq_str2 : q < 2 ^ (κ - s) := by omega
              have hq_add : q + 2 ^ (κ - (s + 1)) < 2 ^ (κ - s) := by omega
              have hj_str2 : j * 2 ^ (κ - s) < 2 ^ κ := by
                have h1 : (j + 1) * 2 ^ (κ - s) ≤ 2 ^ s * 2 ^ (κ - s) := Nat.mul_le_mul_right _ hj
                rw [← pow_add, Nat.add_sub_of_le (by omega)] at h1; rw [add_mul, one_mul] at h1; omega
              have hidxE_lt : j * 2 ^ (κ - s) + q < 2 ^ κ := by
                have h1 : (j + 1) * 2 ^ (κ - s) ≤ 2 ^ s * 2 ^ (κ - s) := Nat.mul_le_mul_right _ hj
                rw [← pow_add, Nat.add_sub_of_le (by omega)] at h1; rw [add_mul, one_mul] at h1; omega
              have hidxO_lt : j * 2 ^ (κ - s) + q + 2 ^ (κ - (s + 1)) < 2 ^ κ := by
                have h1 : (j + 1) * 2 ^ (κ - s) ≤ 2 ^ s * 2 ^ (κ - s) := Nat.mul_le_mul_right _ hj
                rw [← pow_add, Nat.add_sub_of_le (by omega)] at h1; rw [add_mul, one_mul] at h1; omega
              have hidx1_lt : j * 2 ^ (κ - (s + 1)) + q < 2 ^ κ := by
                have h1 : (j + 1) * 2 ^ (κ - (s + 1)) ≤ 2 ^ (s + 1) * 2 ^ (κ - (s + 1)) :=
                  Nat.mul_le_mul_right _ (by rw [pow_succ']; omega)
                rw [← pow_add, Nat.add_sub_of_le hs] at h1; rw [add_mul, one_mul] at h1; omega
              have hidx2_lt : (j + 2 ^ s) * 2 ^ (κ - (s + 1)) + q < 2 ^ κ := by
                have h1 : (j + 2 ^ s + 1) * 2 ^ (κ - (s + 1)) ≤ 2 ^ (s + 1) * 2 ^ (κ - (s + 1)) :=
                  Nat.mul_le_mul_right _ (by rw [pow_succ']; omega)
                rw [← pow_add, Nat.add_sub_of_le hs] at h1; rw [add_mul, one_mul] at h1; omega
              set idxE := j * 2 ^ (κ - s) + q
              set idxO := idxE + 2 ^ (κ - (s + 1))
              set idx1 := j * 2 ^ (κ - (s + 1)) + q
              set idx2 := (j + 2 ^ s) * 2 ^ (κ - (s + 1)) + q
              have hA_idx : ∀ z < 2 ^ κ, E.A * (z + 1) ≤ 2 ^ (E.w - 1) := fun z hz =>
                le_trans (Nat.mul_le_mul_left _ (by omega)) hAκ
              -- Compute `idxE`, `idxO`
              have b0 := den_asg_eq (E := E) (σ := ω0) (x := hfIdxE)
                (e := .bin .add (.bin .mul (.r hfJ) (.r hfStr2)) (.r hfQ)) (by simp [sf])
                (ev_add (ev_mul (ev_r' (by simp [ω0, rJω]) hj_lt) (ev_r' (by simp [ω0, rStr2ω]) hstr2_lt) (by omega))
                  (ev_r' (show ω0.reg hfQ = q by simp [ω0]) (by omega)) (by omega)) (by omega)
              set ω1 := ω0.set hfIdxE idxE
              have b1 := den_asg_eq (E := E) (σ := ω1) (x := hfIdxO)
                (e := .bin .add (.r hfIdxE) (.r hfStr)) (by simp [sf])
                (ev_add (ev_r' (show ω1.reg hfIdxE = idxE by simp [ω1]) (by omega)) (ev_r' (by simp [ω1, ω0, rStrω]) hstr_lt) (by omega)) (by omega)
              set ω2 := ω1.set hfIdxO idxO
              -- Load `E = fftF F s (stSlice x s q) j`, `O = fftF F s (stSlice x s (q + stride)) j`
              let jF : Fin (2 ^ s) := ⟨j, hj⟩
              set Ev := fftF F s (stSlice x s (by omega) q hq_str2) jF
              set Od := fftF F s (stSlice x s (by omega) (q + 2 ^ (κ - (s + 1))) hq_add) jF
              have hEv_arr : ω2.arr aHsFft0Re idxE = zenc E.w Ev.1 ∧ ω2.arr aHsFft0Im idxE = zenc E.w Ev.2 := by
                have h0 := h0ω idxE; have hb := hBuf0 jF q hq_str2
                exact ⟨by simpa [ω2, ω1, ω0, h0.1, idxE, jF] using hb.1,
                  by simpa [ω2, ω1, ω0, h0.2, idxE, jF] using hb.2⟩
              have hOd_arr : ω2.arr aHsFft0Re idxO = zenc E.w Od.1 ∧ ω2.arr aHsFft0Im idxO = zenc E.w Od.2 := by
                have h0 := h0ω idxO; have hb := hBuf0 jF (q + 2 ^ (κ - (s + 1))) hq_add
                have hio : j * 2 ^ (κ - s) + (q + 2 ^ (κ - (s + 1))) = idxO := by dsimp only [idxO, idxE]; omega
                rw [hio] at hb
                exact ⟨by simpa [ω2, ω1, ω0, h0.1, jF] using hb.1,
                  by simpa [ω2, ω1, ω0, h0.2, jF] using hb.2⟩
              have eIdxE : ev E ω2 (.r hfIdxE) = idxE := ev_r' (by simp [ω2, ω1]) (by omega)
              have eIdxO : ev E ω2 (.r hfIdxO) = idxO := ev_r' (by simp [ω2]) (by omega)
              have b2 := den_asg_eq (E := E) (σ := ω2) (x := hfE1) (e := .ld aHsFft0Re (.r hfIdxE))
                (by simp [sf, eIdxE, hA_idx idxE hidxE_lt]) (by rw [ev_ld eIdxE, hEv_arr.1]) (zenc_lt _ _)
              set ω3 := ω2.set hfE1 (zenc E.w Ev.1)
              have eIdxE3 : ev E ω3 (.r hfIdxE) = idxE := ev_r' (by simp [ω3, ω2, ω1]) (by omega)
              have b3 := den_asg_eq (E := E) (σ := ω3) (x := hfE2) (e := .ld aHsFft0Im (.r hfIdxE))
                (by simp [sf, eIdxE3, hA_idx idxE hidxE_lt])
                (by rw [ev_ld eIdxE3]; exact hEv_arr.2) (zenc_lt _ _)
              set ω4 := ω3.set hfE2 (zenc E.w Ev.2)
              have eIdxO4 : ev E ω4 (.r hfIdxO) = idxO := ev_r' (by simp [ω4, ω3, ω2]) (by omega)
              have b4 := den_asg_eq (E := E) (σ := ω4) (x := hfO1) (e := .ld aHsFft0Re (.r hfIdxO))
                (by simp [sf, eIdxO4, hA_idx idxO hidxO_lt])
                (by rw [ev_ld eIdxO4]; exact hOd_arr.1) (zenc_lt _ _)
              set ω5 := ω4.set hfO1 (zenc E.w Od.1)
              have eIdxO5 : ev E ω5 (.r hfIdxO) = idxO := ev_r' (by simp [ω5, ω4, ω3, ω2]) (by omega)
              have b5 := den_asg_eq (E := E) (σ := ω5) (x := hfO2) (e := .ld aHsFft0Im (.r hfIdxO))
                (by simp [sf, eIdxO5, hA_idx idxO hidxO_lt])
                (by rw [ev_ld eIdxO5]; exact hOd_arr.2) (zenc_lt _ _)
              set ω6 := ω5.set hfO2 (zenc E.w Od.2)
              -- Complex multiply `Od * tw` via `hsCmulWide_den` using `fftF_abs_le`!
              have h60s : 60 * s * s ≤ 2 ^ F := le_trans (Nat.mul_le_mul (Nat.mul_le_mul_left 60 (by omega)) (by omega)) h60κ
              have hOd_bd := fftF_abs_le hF8 h60s (stSlice x s (by omega) (q + 2 ^ (κ - (s + 1))) hq_add) jF
              have hSl_le := (stSlice_sum_abs_le x s (by omega) (q + 2 ^ (κ - (s + 1))) hq_add).trans hS
              have h2s_le : (2 : ℤ) ^ s ≤ 2 ^ κ := pow_le_pow_right₀ (by norm_num) (by omega)
              have hMa1 : |Od.1| ≤ 2 * S + 4 * (2 : ℤ) ^ κ := by linarith only [hOd_bd.1, hSl_le, h2s_le]
              have hMa2 : |Od.2| ≤ 2 * S + 4 * (2 : ℤ) ^ κ := by linarith only [hOd_bd.2, hSl_le, h2s_le]
              have hTw_bd := expA_bd F hF8 (s + 1) j hx4.hL
              obtain ⟨cM, b6, hcM⟩ := hsCmulWide_den E ω6 hfO1 hfO2 hfTw1 hfTw2 hfM1 hfM2 F
                (2 * S + 4 * (2 : ℤ) ^ κ) (2 ^ (F + 1)) Od tw (by omega)
                (by simp [ω6, ω5, ω4, ω3, ω2, ω1, ω0, hxω.rQ])
                (by simp [ω6, ω5, ω4, ω3, ω2, ω1, ω0, hxω.rH])
                hQ2 hBM (by simp [ω6, ω5]) (by simp [ω6])
                (by simp [ω6, ω5, ω4, ω3, ω2, ω1, ω0, rTw1ω])
                (by simp [ω6, ω5, ω4, ω3, ω2, ω1, ω0, rTw2ω])
                hMa1 hMa2 hTw_bd.1 hTw_bd.2
                (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
                (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
              set tVal := cmulF F Od tw
              set ω7 := (((ω6.set hfM1 (zenc E.w (Od.1 * tw.1 - Od.2 * tw.2))).set hfM2 (zenc E.w (Od.1 * tw.2 + Od.2 * tw.1))).set hfO1 (zenc E.w tVal.1)).set hfO2 (zenc E.w tVal.2)
              -- Compute `idx1`, `idx2` and store `Ev ± tVal` into `aHsFft1Re/Im`
              have b7 := den_asg_eq (E := E) (σ := ω7) (x := hfIdx1)
                (e := .bin .add (.bin .mul (.r hfJ) (.r hfStr)) (.r hfQ)) (by simp [sf])
                (ev_add (ev_mul (ev_r' (by simp [ω7, ω6, ω5, ω4, ω3, ω2, ω1, ω0, rJω]) hj_lt)
                  (ev_r' (by simp [ω7, ω6, ω5, ω4, ω3, ω2, ω1, ω0, rStrω]) hstr_lt) (by omega))
                  (ev_r' (show ω7.reg hfQ = q by simp [ω7, ω6, ω5, ω4, ω3, ω2, ω1, ω0]) (by omega)) (by omega)) (by omega)
              set ω8 := ω7.set hfIdx1 idx1
              have b8 := den_asg_eq (E := E) (σ := ω8) (x := hfIdx2)
                (e := .bin .add (.bin .mul (.bin .add (.r hfJ) (.r hfLen)) (.r hfStr)) (.r hfQ)) (by simp [sf])
                (ev_add (ev_mul (ev_add (ev_r' (by simp [ω8, ω7, ω6, ω5, ω4, ω3, ω2, ω1, ω0, rJω]) hj_lt)
                  (ev_r' (by simp [ω8, ω7, ω6, ω5, ω4, ω3, ω2, ω1, ω0, rLenω]) hlen_lt) (by rw [pow_succ'] at hlen1_lt; omega))
                  (ev_r' (by simp [ω8, ω7, ω6, ω5, ω4, ω3, ω2, ω1, ω0, rStrω]) hstr_lt) (by omega))
                  (ev_r' (show ω8.reg hfQ = q by simp [ω8, ω7, ω6, ω5, ω4, ω3, ω2, ω1, ω0]) (by omega)) (by omega)) (by omega)
              set ω9 := ω8.set hfIdx2 idx2
              have b9 := den_sto_eq (E := E) (σ := ω9) (a := aHsFft1Re) (i := .r hfIdx1)
                (v := .bin .add (.r hfE1) (.r hfO1)) (by simp [sf]) (by simp [sf])
                (ev_r' (show ω9.reg hfIdx1 = idx1 by simp [ω9, ω8]) (by omega))
                (ev_zadd (ev_zr (z := Ev.1) (by simp [ω9, ω8, ω7, ω6, ω5, ω4, ω3]))
                  (ev_zr (z := tVal.1) (by simp [ω9, ω8, ω7]))) (hA_idx idx1 hidx1_lt)
              set ω10 := ω9.setA aHsFft1Re idx1 (zenc E.w (Ev.1 + tVal.1))
              have b10 := den_sto_eq (E := E) (σ := ω10) (a := aHsFft1Im) (i := .r hfIdx1)
                (v := .bin .add (.r hfE2) (.r hfO2)) (by simp [sf]) (by simp [sf])
                (ev_r' (by simp [ω10, ω9, ω8]) (by omega))
                (ev_zadd (ev_zr (z := Ev.2) (by simp [ω10, ω9, ω8, ω7, ω6, ω5, ω4]))
                  (ev_zr (z := tVal.2) (by simp [ω10, ω9, ω8, ω7]))) (hA_idx idx1 hidx1_lt)
              set ω11 := ω10.setA aHsFft1Im idx1 (zenc E.w (Ev.2 + tVal.2))
              have b11 := den_sto_eq (E := E) (σ := ω11) (a := aHsFft1Re) (i := .r hfIdx2)
                (v := .bin .sub (.r hfE1) (.r hfO1)) (by simp [sf]) (by simp [sf])
                (ev_r' (by simp [ω11, ω10, ω9]) (by omega))
                (ev_zsub (ev_zr (z := Ev.1) (by simp [ω11, ω10, ω9, ω8, ω7, ω6, ω5, ω4, ω3]))
                  (ev_zr (z := tVal.1) (by simp [ω11, ω10, ω9, ω8, ω7]))) (hA_idx idx2 hidx2_lt)
              set ω12 := ω11.setA aHsFft1Re idx2 (zenc E.w (Ev.1 - tVal.1))
              have b12 := den_sto_eq (E := E) (σ := ω12) (a := aHsFft1Im) (i := .r hfIdx2)
                (v := .bin .sub (.r hfE2) (.r hfO2)) (by simp [sf]) (by simp [sf])
                (ev_r' (by simp [ω12, ω11, ω10, ω9]) (by omega))
                (ev_zsub (ev_zr (z := Ev.2) (by simp [ω12, ω11, ω10, ω9, ω8, ω7, ω6, ω5, ω4]))
                  (ev_zr (z := tVal.2) (by simp [ω12, ω11, ω10, ω9, ω8, ω7]))) (hA_idx idx2 hidx2_lt)
              set ω13 := ω12.setA aHsFft1Im idx2 (zenc E.w (Ev.2 - tVal.2))
              -- Exact Stockham algebraic identity: `fftF F (s+1) (stSlice x (s+1) q) hlo/hhi = Ev ± tVal`!
              have hxe : (fun p : Fin (2 ^ s) => stSlice x (s + 1) hs q hq ⟨2 * p.val, by rw [pow_succ']; omega⟩) =
                  stSlice x s (by omega) q hq_str2 := by
                funext p; unfold stSlice; congr 1; apply Fin.ext; dsimp only
                rw [hstr_eq]; ring
              have hxo : (fun p : Fin (2 ^ s) => stSlice x (s + 1) hs q hq ⟨2 * p.val + 1, by rw [pow_succ']; omega⟩) =
                  stSlice x s (by omega) (q + 2 ^ (κ - (s + 1))) hq_add := by
                funext p; unfold stSlice; congr 1; apply Fin.ext; dsimp only
                rw [hstr_eq]; ring
              have hlo_eq : fftF F (s + 1) (stSlice x (s + 1) hs q hq)
                  ⟨j, lt_trans hj (Nat.pow_lt_pow_right (by norm_num) (by omega))⟩ =
                  (Ev.1 + tVal.1, Ev.2 + tVal.2) := by
                simp only [fftF, hxe, hxo, Nat.mod_eq_of_lt hj, hj, ↓reduceIte]; rfl
              have hhi_eq : fftF F (s + 1) (stSlice x (s + 1) hs q hq)
                  ⟨j + 2 ^ s, by rw [pow_succ']; omega⟩ =
                  (Ev.1 - tVal.1, Ev.2 - tVal.2) := by
                have hmod : (j + 2 ^ s) % 2 ^ s = j := by rw [Nat.add_mod_right, Nat.mod_eq_of_lt hj]
                have hge : ¬ (j + 2 ^ s < 2 ^ s) := by omega
                simp only [fftF, hxe, hxo, hmod, hge, ↓reduceIte]; rfl
              have hidx_ne : idx1 ≠ idx2 := by
                dsimp only [idx1, idx2]
                have : 0 < 2 ^ s * 2 ^ (κ - (s + 1)) := by positivity
                rw [add_mul]; omega
              have hpair_ne : ∀ (a b q' : ℕ), q' < 2 ^ (κ - (s + 1)) → (a ≠ b ∨ q' ≠ q) →
                  a * 2 ^ (κ - (s + 1)) + q' ≠ b * 2 ^ (κ - (s + 1)) + q := fun a b q' hq' hne heq => by
                have hdiv1 : (a * 2 ^ (κ - (s + 1)) + q') / 2 ^ (κ - (s + 1)) = a := by
                  rw [Nat.mul_comm a, Nat.mul_add_div (by positivity), Nat.div_eq_of_lt hq', add_zero]
                have hdiv2 : (b * 2 ^ (κ - (s + 1)) + q) / 2 ^ (κ - (s + 1)) = b := by
                  rw [Nat.mul_comm b, Nat.mul_add_div (by positivity), Nat.div_eq_of_lt hq, add_zero]
                have hab : a = b := by rw [← hdiv1, ← hdiv2, heq]
                subst hab; omega
              refine ⟨ω13, _, den_seq b0 (den_seq b1 (den_seq b2 (den_seq b3 (den_seq b4 (den_seq b5
                (den_seq b6 (den_seq b7 (den_seq b8 (den_seq b9 (den_seq b10 (den_seq b11 b12))))))))))), ?_,
                hxω.of (by simp [ω13, ω12, ω11, ω10, ω9, ω8, ω7, ω6, ω5, ω4, ω3, ω2, ω1, ω0])
                  (by simp [ω13, ω12, ω11, ω10, ω9, ω8, ω7, ω6, ω5, ω4, ω3, ω2, ω1, ω0])
                  (by simp [ω13, ω12, ω11, ω10, ω9, ω8, ω7, ω6, ω5, ω4, ω3, ω2, ω1, ω0])
                  (by simp [ω13, ω12, ω11, ω10, ω9, ω8, ω7, ω6, ω5, ω4, ω3, ω2, ω1, ω0]),
                by simp [ω13, ω12, ω11, ω10, ω9, ω8, ω7, ω6, ω5, ω4, ω3, ω2, ω1, ω0, rSavω],
                by simp [ω13, ω12, ω11, ω10, ω9, ω8, ω7, ω6, ω5, ω4, ω3, ω2, ω1, ω0, rKω],
                by simp [ω13, ω12, ω11, ω10, ω9, ω8, ω7, ω6, ω5, ω4, ω3, ω2, ω1, ω0, rNω],
                by simp [ω13, ω12, ω11, ω10, ω9, ω8, ω7, ω6, ω5, ω4, ω3, ω2, ω1, ω0, rLenω],
                by simp [ω13, ω12, ω11, ω10, ω9, ω8, ω7, ω6, ω5, ω4, ω3, ω2, ω1, ω0, rStrω],
                by simp [ω13, ω12, ω11, ω10, ω9, ω8, ω7, ω6, ω5, ω4, ω3, ω2, ω1, ω0, rStr2ω],
                by simp [ω13, ω12, ω11, ω10, ω9, ω8, ω7, ω6, ω5, ω4, ω3, ω2, ω1, ω0, rJω],
                by simp [ω13, ω12, ω11, ω10, ω9, ω8, ω7, ω6, ω5, ω4, ω3, ω2, ω1, ω0, rTw1ω],
                by simp [ω13, ω12, ω11, ω10, ω9, ω8, ω7, ω6, ω5, ω4, ω3, ω2, ω1, ω0, rTw2ω],
                fun p => by simp [ω13, ω12, ω11, ω10, ω9, ω8, ω7, ω6, ω5, ω4, ω3, ω2, ω1, ω0, St.setA_arr, h0ω p],
                ?_, ?_,
                fun a h1 h2 h3 h4 => by funext p; simp [ω13, ω12, ω11, ω10, ω9, ω8, ω7, ω6, ω5, ω4, ω3, ω2, ω1, ω0, St.setA_arr, h1, h2, h3, h4, congrFun (hArrω a h1 h2 h3 h4) p],
                by simp [ω13, ω12, ω11, ω10, ω9, ω8, ω7, ω6, ω5, ω4, ω3, ω2, ω1, ω0, hPosω]⟩
              · simp only [ecost_bin, ecost_ld, ecost_r]; omega
              · intro j' hj' q' hq'
                have hn1 := hpair_ne j'.val j q' hq' (Or.inl (by omega))
                have hn2 := hpair_ne j'.val (j + 2 ^ s) q' hq' (Or.inl (by omega))
                have hn3 := hpair_ne (j'.val + 2 ^ s) j q' hq' (Or.inl (by omega))
                have hn4 := hpair_ne (j'.val + 2 ^ s) (j + 2 ^ s) q' hq' (Or.inl (by omega))
                have hp := h1ω j' hj' q' hq'
                simp [ω13, ω12, ω11, ω10, ω9, ω8, ω7, ω6, ω5, ω4, ω3, ω2, ω1, ω0, St.setA_arr,
                  idx1, idx2, hn1, hn2, hn3, hn4, hp]
              · intro q' hq' hq'lim
                by_cases hqq' : q' = q
                · subst q'
                  dsimp only
                  rw [hlo_eq, hhi_eq]
                  simp [ω13, ω12, ω11, ω10, St.setA_arr, idx1, idx2, hidx_ne]
                · have hn1 := hpair_ne j j q' hq' (Or.inr hqq')
                  have hn2 := hpair_ne j (j + 2 ^ s) q' hq' (Or.inr hqq')
                  have hn3 := hpair_ne (j + 2 ^ s) j q' hq' (Or.inr hqq')
                  have hn4 := hpair_ne (j + 2 ^ s) (j + 2 ^ s) q' hq' (Or.inr hqq')
                  have hp := hQω q' hq' (by omega)
                  simp [ω13, ω12, ω11, ω10, ω9, ω8, ω7, ω6, ω5, ω4, ω3, ω2, ω1, ω0, St.setA_arr,
                    idx1, idx2, hqq', hn1, hn2, hn3, hn4, hp])
          rw [hStr4] at q4 hcQ hIQ
          set υ5 := υQ.set hfQ (2 ^ (κ - (s + 1)))
          refine ⟨υ5, _, den_seq q0 (den_seq q1 (den_seq q2 (den_seq q3 q4))), ?_,
            hIQ.1.of (by simp [υ5]) (by simp [υ5]) (by simp [υ5]) (by simp [υ5]),
            by simp [υ5, hIQ.2.1], by simp [υ5, hIQ.2.2.1], by simp [υ5, hIQ.2.2.2.1],
            by simp [υ5, hIQ.2.2.2.2.1], by simp [υ5, hIQ.2.2.2.2.2.1], by simp [υ5, hIQ.2.2.2.2.2.2.1],
            fun p => by simpa [υ5] using hIQ.2.2.2.2.2.2.2.2.2.2.1 p, ?_,
            fun a h1 h2 h3 h4 => by simpa [υ5] using hIQ.2.2.2.2.2.2.2.2.2.2.2.2.2.1 a h1 h2 h3 h4,
            by simp [υ5, hIQ.2.2.2.2.2.2.2.2.2.2.2.2.2.2]⟩
          · simp only [ecost_r, hPerJ]; nlinarith only [hcE, hcQ, hs]
          · intro j' hj' q hq
            by_cases hjj : j'.val = j
            · have h1 := hIQ.2.2.2.2.2.2.2.2.2.2.2.2.1 q hq hq
              simpa [υ5, hjj] using h1
            · exact hIQ.2.2.2.2.2.2.2.2.2.2.2.1 j' (by omega) q hq)
      rw [hLen3] at pJ hcJ hIJ
      set τ4s := τJ.set hfJ (2 ^ s)
      -- Copy `aHsFft1Re/Im[0 .. 2^κ - 1]` -> `aHsFft0Re/Im[0 .. 2^κ - 1]`
      have hN4 : τ4s.reg hfN = 2 ^ κ := by simp [τ4s, hIJ.2.2.2.1]
      let IC : ℕ → St → Prop := fun m υ =>
        υ.reg fF = F ∧ υ.reg fQ = 2 ^ F ∧ υ.reg fH = 2 ^ (E.w - 1) ∧
        υ.reg hfSavL = F ∧ υ.reg hfK = κ ∧ υ.reg hfN = 2 ^ κ ∧
        υ.reg hfLen = 2 ^ s ∧ υ.reg hfStr = 2 ^ (κ - (s + 1)) ∧
        (∀ p < m, υ.arr aHsFft0Re p = τ4s.arr aHsFft1Re p ∧ υ.arr aHsFft0Im p = τ4s.arr aHsFft1Im p) ∧
        (∀ p, υ.arr aHsFft1Re p = τ4s.arr aHsFft1Re p ∧ υ.arr aHsFft1Im p = τ4s.arr aHsFft1Im p) ∧
        (∀ a, a ≠ aHsFft0Re → a ≠ aHsFft0Im → a ≠ aHsFft1Re → a ≠ aHsFft1Im → υ.arr a = σ.arr a) ∧
        υ.pos = σ.pos
      have hIC0 : IC 0 τ4s := ⟨by simp [τ4s, hIJ.1.rF], by simp [τ4s, hIJ.1.rQ], by simp [τ4s, hIJ.1.rH],
        by simp [τ4s, hIJ.2.1], by simp [τ4s, hIJ.2.2.1], hN4, by simp [τ4s, hIJ.2.2.2.2.1],
        by simp [τ4s, hIJ.2.2.2.2.2.1], fun _ h => absurd h (Nat.not_lt_zero _),
        fun _ => ⟨rfl, rfl⟩, hIJ.2.2.2.2.2.2.2.2.2.1, hIJ.2.2.2.2.2.2.2.2.2.2⟩
      obtain ⟨τC, cC, pC, hcC, hIC⟩ := rep_inv (E := E) (s := bCpy) (c := hfI) (n := hfN) (σ := τ4s)
        (by rw [hN4]; exact h2κw) 20 IC hIC0 (by
          intro i hi υ ⟨rFυ, rQυ, rHυ, rSavυ, rKυ, rNυ, rLenυ, rStrυ, h0υ, h1υ, hArrυ, hPosυ⟩
          rw [hN4] at hi
          set υ0 := υ.set hfI i
          have hAi : E.A * (i + 1) ≤ 2 ^ (E.w - 1) := le_trans (Nat.mul_le_mul_left _ (by omega)) hAκ
          have ei : ev E υ0 (.r hfI) = i := ev_r' (by simp [υ0]) (by omega)
          have h1v := h1υ i
          have c0 := den_sto_eq (E := E) (σ := υ0) (a := aHsFft0Re) (i := .r hfI) (v := .ld aHsFft1Re (.r hfI))
            (by simp [sf]) (by simp [sf, ei, hAi]) ei
            (show ev E υ0 (.ld aHsFft1Re (.r hfI)) = τ4s.arr aHsFft1Re i by rw [ev_ld ei]; exact h1v.1) hAi
          set υ1 := υ0.setA aHsFft0Re i (τ4s.arr aHsFft1Re i)
          have ei1 : ev E υ1 (.r hfI) = i := ev_r' (by simp [υ1, υ0]) (by omega)
          have c1 := den_sto_eq (E := E) (σ := υ1) (a := aHsFft0Im) (i := .r hfI) (v := .ld aHsFft1Im (.r hfI))
            (by simp [sf]) (by simp [sf, ei1, hAi]) ei1
            (show ev E υ1 (.ld aHsFft1Im (.r hfI)) = τ4s.arr aHsFft1Im i by rw [ev_ld ei1]; simp [υ1, υ0, h1v.2]) hAi
          set υ2 := υ1.setA aHsFft0Im i (τ4s.arr aHsFft1Im i)
          refine ⟨υ2, _, den_seq c0 c1, by simp [ecost_ld, ecost_r],
            by simp [υ2, υ1, υ0, rFυ], by simp [υ2, υ1, υ0, rQυ], by simp [υ2, υ1, υ0, rHυ],
            by simp [υ2, υ1, υ0, rSavυ], by simp [υ2, υ1, υ0, rKυ], by simp [υ2, υ1, υ0, rNυ],
            by simp [υ2, υ1, υ0, rLenυ], by simp [υ2, υ1, υ0, rStrυ], ?_,
            fun p => by simp [υ2, υ1, υ0, St.setA_arr, h1υ p],
            fun a h1 h2 h3 h4 => by funext p; simp [υ2, υ1, υ0, St.setA_arr, h1, h2, h3, h4, congrFun (hArrυ a h1 h2 h3 h4) p],
            by simp [υ2, υ1, υ0, hPosυ]⟩
          intro p hp
          by_cases hpi : p = i
          · subst hpi; simp [υ2, υ1, St.setA_arr]
          · simp [υ2, υ1, υ0, St.setA_arr, hpi, h0υ p (by omega)])
      rw [hN4] at pC hcC hIC
      set τ5 := τC.set hfI (2 ^ κ)
      -- Double `hfLen`: `2^s * 2 = 2^(s + 1)`
      have p3 := den_asg_eq (E := E) (σ := τ5) (x := hfLen) (e := .bin .mul (.r hfLen) (.k 2)) (by simp [sf])
        (ev_mul (ev_r' (by simp [τ5, hIC.2.2.2.2.2.2.1]) hlen_lt) (ev_k h2w) (by rw [← pow_succ]; exact hlen1_lt))
        (by rw [← pow_succ]; exact hlen1_lt)
      set τ6 := τ5.set hfLen (2 ^ (s + 1))
      have p3' : den E (.asg hfLen (.bin .mul (.r hfLen) (.k 2))) τ5 =
          (.ok τ6, ecost (.bin .mul (.r hfLen) (.k 2)) + 1) := by
        rw [← pow_succ] at p3; exact p3
      refine ⟨τ6, _, den_seq p0 (den_seq p1 (den_seq p2 (den_seq pJ (den_seq pC p3')))), ?_,
        hs, by simp [τ6, τ5, hIC.1], by simp [τ6, τ5, hIC.2.1], by simp [τ6, τ5, hIC.2.2.1],
        by simp [τ6, τ5, hIC.2.2.2.1], by simp [τ6, τ5, hIC.2.2.2.2.1], by simp [τ6, τ5, hIC.2.2.2.2.2.1],
        by simp [τ6], by simp [τ6, τ5, hIC.2.2.2.2.2.2.2.1], ?_,
        fun a h1 h2 h3 h4 => by simpa [τ6, τ5] using hIC.2.2.2.2.2.2.2.2.2.2.1 a h1 h2 h3 h4,
        by simp [τ6, τ5, hIC.2.2.2.2.2.2.2.2.2.2.2]⟩
      · simp only [ecost_bin, ecost_r, ecost_k, cc_one, cc_two, hPerJ]
        have hpow_mul : 2 ^ s * 2 ^ (κ - (s + 1)) = 2 ^ (κ - 1) := by
          rw [← pow_add]; congr 1; omega
        have h2s_le : 2 ^ s ≤ 2 ^ κ := Nat.pow_le_pow_right (by norm_num) (by omega)
        have h2km1 : 2 ^ (κ - 1) ≤ 2 ^ κ := Nat.pow_le_pow_right (by norm_num) (by omega)
        have hmul_bd : 2 ^ s * (105 * κ + 40 + 2 ^ (κ - (s + 1)) * 280 + 3) ≤ 2 ^ κ * (105 * κ + 350) := by
          have heq1 : 2 ^ s * (105 * κ + 40 + 2 ^ (κ - (s + 1)) * 280 + 3) =
              2 ^ s * (105 * κ + 43) + (2 ^ s * 2 ^ (κ - (s + 1))) * 280 := by ring
          rw [heq1, hpow_mul]
          have h1 := Nat.mul_le_mul_right (105 * κ + 43) h2s_le
          have h2 := Nat.mul_le_mul_right 280 h2km1
          have h3 : 2 ^ κ * (105 * κ + 43) + 2 ^ κ * 280 = 2 ^ κ * (105 * κ + 323) := by ring
          have h4 : 2 ^ κ * (105 * κ + 323) ≤ 2 ^ κ * (105 * κ + 350) := Nat.mul_le_mul_left _ (by omega)
          omega
        have htot : 2 ^ κ * (105 * κ + 350) + 2 ^ κ * 23 ≤ 2 ^ κ * (105 * κ + 420) :=
          calc 2 ^ κ * (105 * κ + 350) + 2 ^ κ * 23 = 2 ^ κ * (105 * κ + 373) := by ring
            _ ≤ 2 ^ κ * (105 * κ + 420) := Nat.mul_le_mul_left _ (by omega)
        have hcJ' : cJ ≤ 2 ^ κ * (105 * κ + 350) + 3 := le_trans hcJ (Nat.add_le_add_right hmul_bd 3)
        omega
      · intro h q hq
        have hidx_lt : h.val * 2 ^ (κ - (s + 1)) + q < 2 ^ κ := by
          have h1 : (h.val + 1) * 2 ^ (κ - (s + 1)) ≤ 2 ^ (s + 1) * 2 ^ (κ - (s + 1)) := Nat.mul_le_mul_right _ h.isLt
          rw [← pow_add, Nat.add_sub_of_le hs] at h1; rw [add_mul, one_mul] at h1; omega
        have hcp := hIC.2.2.2.2.2.2.2.2.1 (h.val * 2 ^ (κ - (s + 1)) + q) hidx_lt
        rw [show τ6.arr aHsFft0Re _ = τC.arr aHsFft0Re _ from rfl,
            show τ6.arr aHsFft0Im _ = τC.arr aHsFft0Im _ from rfl, hcp.1, hcp.2]
        by_cases hlt : h.val < 2 ^ s
        · have h1 := hIJ.2.2.2.2.2.2.2.2.1 ⟨h.val, hlt⟩ hlt q hq
          exact ⟨by simpa [τ4s] using h1.1, by simpa [τ4s] using h1.2.1⟩
        · have hsub : h.val - 2 ^ s < 2 ^ s := by rw [pow_succ'] at h; omega
          have h1 := hIJ.2.2.2.2.2.2.2.2.1 ⟨h.val - 2 ^ s, hsub⟩ hsub q hq
          dsimp only at h1
          have hadd : h.val - 2 ^ s + 2 ^ s = h.val := Nat.sub_add_cancel (by omega)
          have hfin : (⟨h.val - 2 ^ s + 2 ^ s, by have := h.isLt; omega⟩ : Fin (2 ^ (s + 1))) = h := Fin.ext hadd
          have hidx_eq : (h.val - 2 ^ s + 2 ^ s) * 2 ^ (κ - (s + 1)) + q = h.val * 2 ^ (κ - (s + 1)) + q := by rw [hadd]
          rw [hfin, hidx_eq] at h1
          exact ⟨by simpa [τ4s] using h1.2.2.1, by simpa [τ4s] using h1.2.2.2⟩)
  rw [hK3] at d4 hc4 hIS4
  rcases hIS4 with ⟨_, _, _, _, rSav4, _, rN4, _, _, hBuf4, hArr4, hPos4⟩
  set τ5 := τ4.set hfS κ
  have d5 := den_asg_eq (E := E) (σ := τ5) (x := fL) (e := .r hfSavL) (by simp [sf])
    (ev_r' (by simp [τ5, rSav4]) hFlt) hFlt
  set τ6 := τ5.set fL F
  have hd : den E hsFftC σ = (.ok τ6, _) :=
    den_seq d0 (den_seq d1 (den_seq d2 (den_seq d3 (den_seq d4 d5))))
  refine ⟨τ6, _, hd, ?_, ?_,
    fun y hy => den_frame hsFftC σ _ (by rw [hd]) y hy,
    fun a h1 h2 h3 h4 => by simpa [τ6, τ5] using hArr4 a h1 h2 h3 h4,
    by simp [τ6], by simp [τ6, τ5, rN4], by simp [τ6, τ5, hPos4]⟩
  · simp only [ecost_bin, ecost_r, ecost_k, cc_one]
    nlinarith only [hc4]
  · intro h
    have h0 := hBuf4 h 0 (by simp)
    have hsl : stSlice x κ le_rfl 0 (by simp) = x := by
      funext p; unfold stSlice; congr 1; apply Fin.ext; simp
    rw [hsl] at h0
    simpa [τ6, τ5] using h0

end

/-! ## 3. Taylor NUFFT Engine (`hsNufft1DC` ↔ `nufft1DF`) -/

/-- `M_tay`-term fixed-point Taylor NUFFT reading `hfR` terms from `aHsTermP/U/Re/Im`
and writing `nufft1DF F κ m M_tay hm terms` into `aHsOutRe/Im[0 .. m - 1]`. -/
def hsNufft1DC : Cm :=
  .seq (.rep hfI hfM
          (.seq (.sto aHsOutRe (.r hfI) (.k 0))
          (.seq (.sto aHsOutIm (.r hfI) (.k 0))
                (.sto aHsHPow (.r hfI) (.r fQ)))))
  (.rep hfD hfMTay
    (.seq (.rep hfI hfN
            (.seq (.sto aHsFft0Re (.r hfI) (.k 0))
                  (.sto aHsFft0Im (.r hfI) (.k 0))))
    (.seq (.rep hfI hfR
            (.seq (.asg hfPbin (.ld aHsTermP (.r hfI)))
            (.seq (.sto aHsFft0Re (.r hfPbin) (.bin .add (.ld aHsFft0Re (.r hfPbin)) (.ld aHsTermRe (.r hfI))))
                  (.sto aHsFft0Im (.r hfPbin) (.bin .add (.ld aHsFft0Im (.r hfPbin)) (.ld aHsTermIm (.r hfI)))))))
    (.seq hsFftC
    (.seq (.rep hfI hfM
            (.seq (.asg hfT1 (.bin .mul (.ld aHsFft0Re (.r hfI)) (.ld aHsHPow (.r hfI))))
            (.seq (sdivC hfT2 hfT1 fQ fH)
            (.seq (.sto aHsOutRe (.r hfI) (.bin .add (.ld aHsOutRe (.r hfI)) (.r hfT2)))
            (.seq (.asg hfT1 (.bin .mul (.ld aHsFft0Im (.r hfI)) (.ld aHsHPow (.r hfI))))
            (.seq (sdivC hfT2 hfT1 fQ fH)
            (.seq (.sto aHsOutIm (.r hfI) (.bin .add (.ld aHsOutIm (.r hfI)) (.r hfT2)))
            (.seq (.asg hfT1 (.bin .mul (.ld aHsHPow (.r hfI)) (.r hfI)))
            (.seq (sdivC hfT2 hfT1 hfM fH)
                  (.sto aHsHPow (.r hfI) (.r hfT2)))))))))))
    (.seq (.asg hfDen (.bin .mul (.bin .add (.r hfD) (.k 1)) (.r fQ)))
          (.rep hfI hfR
            (.seq (.asg hfT1 (.ld aHsTermRe (.r hfI)))
            (.seq (.asg hfT2 (.ld aHsTermIm (.r hfI)))
            (.seq (.asg hfU (.ld aHsTermU (.r hfI)))
            (.seq (.asg hfT3 (.bin .mul (.bin .sub (.k 0) (.r hfT2)) (.r hfU)))
            (.seq (sdivC hfT4 hfT3 hfDen fH)
            (.seq (.sto aHsTermRe (.r hfI) (.r hfT4))
            (.seq (.asg hfT3 (.bin .mul (.r hfT1) (.r hfU)))
            (.seq (sdivC hfT4 hfT3 hfDen fH)
                  (.sto aHsTermIm (.r hfI) (.r hfT4)))))))))))))))))

theorem hsNufft1DC_wfB : wfcB 2300 hsNufft1DC = true := by decide +kernel

section
variable (E : Env)

set_option maxHeartbeats 500000 in
theorem hsNufft1DC_den (σ : St) (F κ m M_tay : ℕ) (B_in : ℤ)
    (hm_pos : 0 < m) (hm_le : m ≤ 2 ^ κ) (terms : List (ℕ × ℤ × ℤ × ℤ))
    (hx : FixH E σ F F) (hT : TabP E 9 10 F F σ)
    (hκF : κ ≤ F) (h60κ : 60 * κ * κ ≤ 2 ^ F)
    (hAF : E.A * (F + 2) ≤ 2 ^ (E.w - 1))
    (hAκ : E.A * (2 ^ κ + 1) ≤ 2 ^ (E.w - 1))
    (hAR : E.A * (terms.length + 1) ≤ 2 ^ (E.w - 1))
    (h2κw : 2 ^ κ < 2 ^ E.w) (hRw : terms.length < 2 ^ E.w)
    (hQ2 : 2 ^ F < 2 ^ (E.w - 2)) (hm2 : m < 2 ^ (E.w - 2))
    (hMT2 : (M_tay + 1) * 2 ^ F < 2 ^ (E.w - 2))
    (hB0 : 0 ≤ B_in)
    (hTerms : ∀ t ∈ terms, t.1 < 2 ^ κ ∧ |t.2.1| ≤ 2 * (2 : ℤ) ^ F ∧ |t.2.2.1| ≤ B_in ∧ |t.2.2.2| ≤ B_in)
    (hBM : 2 * ((2 * ((terms.length : ℤ) * (2 * (2 * B_in + (M_tay : ℤ)))) + 4 * (2 : ℤ) ^ κ) * 2 ^ (F + 1)) < 2 ^ (E.w - 2))
    (hStepBd : (2 * B_in + (M_tay : ℤ)) * (2 * (2 : ℤ) ^ F) < 2 ^ (E.w - 2))
    (hHPowBd : (2 : ℤ) ^ F * (m : ℤ) < 2 ^ (E.w - 2))
    (rK : σ.reg hfK = κ) (rN : σ.reg hfN = 2 ^ κ) (rM : σ.reg hfM = m)
    (rMT : σ.reg hfMTay = M_tay) (rR : σ.reg hfR = terms.length)
    (hArrIn : ∀ (i : ℕ) (hi : i < terms.length),
      σ.arr aHsTermP i = (terms[i]).1 ∧
      σ.arr aHsTermU i = zenc E.w (terms[i]).2.1 ∧
      σ.arr aHsTermRe i = zenc E.w (terms[i]).2.2.1 ∧
      σ.arr aHsTermIm i = zenc E.w (terms[i]).2.2.2) :
    ∃ τ c, den E hsNufft1DC σ = (.ok τ, c) ∧
      c ≤ 30 * m + M_tay * (κ * (2 ^ κ * (105 * κ + 420) + 80) + 25 * 2 ^ κ + 150 * m + 160 * terms.length + 120) + 40 ∧
      (∀ h : Fin m,
        τ.arr aHsOutRe h.val = zenc E.w (nufft1DF F κ m M_tay hm_le terms h).1 ∧
        τ.arr aHsOutIm h.val = zenc E.w (nufft1DF F κ m M_tay hm_le terms h).2) ∧
      FixH E τ F F ∧ τ.reg hfN = 2 ^ κ ∧
      (∀ y, y ∉ wr hsNufft1DC → τ.reg y = σ.reg y) ∧
      (∀ a, a ≠ aHsTermRe → a ≠ aHsTermIm → a ≠ aHsFft0Re → a ≠ aHsFft0Im →
        a ≠ aHsFft1Re → a ≠ aHsFft1Im → a ≠ aHsOutRe → a ≠ aHsOutIm → a ≠ aHsHPow → τ.arr a = σ.arr a) ∧
      τ.pos = σ.pos := by
  have hw := hx.hw
  have hF8 := hx.hF
  have h1w : 1 < 2 ^ E.w := Nat.one_lt_two_pow (by omega)
  have hQlt : 2 ^ F < 2 ^ E.w := Nat.pow_lt_pow_right (by norm_num) (by omega)
  have hmlt : m < 2 ^ E.w := lt_of_le_of_lt hm_le h2κw
  have hMTlt : M_tay < 2 ^ E.w := by
    have h1 : M_tay < (M_tay + 1) * 2 ^ F := by nlinarith [Nat.one_le_two_pow (n := F)]
    have h2 : 2 ^ (E.w - 2) < 2 ^ E.w := Nat.pow_lt_pow_right (by norm_num) (by omega)
    omega
  have hAm : E.A * (m + 1) ≤ 2 ^ (E.w - 1) := le_trans (Nat.mul_le_mul_left _ (by omega)) hAκ
  have hAw : ∀ z < 2 ^ κ, E.A * (z + 1) ≤ 2 ^ (E.w - 1) := fun z hz =>
    le_trans (Nat.mul_le_mul_left _ (by omega)) hAκ
  have hAwR : ∀ z < terms.length, E.A * (z + 1) ≤ 2 ^ (E.w - 1) := fun z hz =>
    le_trans (Nat.mul_le_mul_left _ (by omega)) hAR
  -- Step 1: init `aHsOutRe/Im[0..m-1] := 0`, `aHsHPow[0..m-1] := 2^F`
  let bInit : Cm :=
    .seq (.sto aHsOutRe (.r hfI) (.k 0))
    (.seq (.sto aHsOutIm (.r hfI) (.k 0))
          (.sto aHsHPow (.r hfI) (.r fQ)))
  let I0 : ℕ → St → Prop := fun j τ =>
    (∀ y, y ≠ hfI → τ.reg y = σ.reg y) ∧
    (∀ h < j, τ.arr aHsOutRe h = zenc E.w 0 ∧ τ.arr aHsOutIm h = zenc E.w 0 ∧
      τ.arr aHsHPow h = zenc E.w (2 ^ F : ℤ)) ∧
    (∀ a, a ≠ aHsOutRe → a ≠ aHsOutIm → a ≠ aHsHPow → τ.arr a = σ.arr a) ∧ τ.pos = σ.pos
  obtain ⟨σ1, c1, d1, hc1, hI1⟩ := rep_inv (E := E) (s := bInit) (c := hfI) (n := hfM) (σ := σ)
    (by rw [rM]; exact hmlt) 25 I0
    ⟨fun _ _ => rfl, fun _ h => absurd h (Nat.not_lt_zero _), fun _ _ _ _ => rfl, rfl⟩ (by
      intro i hi τ ⟨hFr, hArr, hOth, hPos⟩
      rw [rM] at hi
      set τ0 := τ.set hfI i
      have ei : ev E τ0 (.r hfI) = i := ev_r' (by simp [τ0]) (by omega)
      have hAi : E.A * (i + 1) ≤ 2 ^ (E.w - 1) := le_trans (Nat.mul_le_mul_left _ (by omega)) hAm
      have s0 := den_sto_eq (E := E) (σ := τ0) (a := aHsOutRe) (i := .r hfI) (v := .k 0)
        (by simp [sf]) (by simp [sf]) ei (ev_k (by omega)) hAi
      set τ1 := τ0.setA aHsOutRe i 0
      have s1 := den_sto_eq (E := E) (σ := τ1) (a := aHsOutIm) (i := .r hfI) (v := .k 0)
        (by simp [sf]) (by simp [sf]) (ev_r' (by simp [τ1, τ0]) (by omega)) (ev_k (by omega)) hAi
      set τ2 := τ1.setA aHsOutIm i 0
      have eQ2 : ev E τ2 (.r fQ) = zenc E.w (2 ^ F : ℤ) := by
        rw [ev_r' (by simp [τ2, τ1, τ0, hFr fQ (by decide), hx.rQ]) hQlt]
        exact_mod_cast (zenc_natCast E.w (2 ^ F) hQlt).symm
      have s2 := den_sto_eq (E := E) (σ := τ2) (a := aHsHPow) (i := .r hfI) (v := .r fQ)
        (by simp [sf]) (by simp [sf]) (ev_r' (by simp [τ2, τ1, τ0]) (by omega)) eQ2 hAi
      set τ3 := τ2.setA aHsHPow i (zenc E.w (2 ^ F : ℤ))
      refine ⟨τ3, _, den_seq s0 (den_seq s1 s2), by simp [ecost_r, ecost_k, cc_zero],
        fun y hy => by simp [τ3, τ2, τ1, τ0, hy, hFr y hy], ?_,
        fun a h1 h2 h3 => by funext p; simp [τ3, τ2, τ1, τ0, St.setA_arr, h1, h2, h3, congrFun (hOth a h1 h2 h3) p],
        by simp [τ3, τ2, τ1, τ0, hPos]⟩
      intro h hh
      by_cases hhi : h = i
      · subst hhi; simp [τ3, τ2, τ1, St.setA_arr, zenc]
      · simp [τ3, τ2, τ1, τ0, St.setA_arr, hhi, hArr h (by omega)])
  rw [rM] at d1 hc1 hI1
  set σ1s := σ1.set hfI m
  -- Step 2: Taylor loop `d = 0 .. M_tay - 1`
  let stOf : ℕ → List (ℕ × ℤ × ℤ × ℤ) × (Fin m → ℤ × ℤ) × (Fin m → ℤ) := fun d =>
    (List.range d).foldl (nufftIter F κ m hm_le) (terms, fun _ => (0, 0), fun _ => (2 ^ F : ℤ))
  have hst_cur : ∀ d, (stOf d).1 = terms.map (fun t => (List.range d).foldl (fun acc r => nufftTermStep F r acc) t) := by
    intro d; induction d with
    | zero => simp [stOf]
    | succ k ih =>
      dsimp only [stOf] at ih ⊢
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      simp only [nufftIter, ih, List.map_map]
      refine List.map_congr_left fun t _ => ?_
      dsimp only [Function.comp_def]
      simp only [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
  have hst_hpow : ∀ d (h : Fin m), 0 ≤ (stOf d).2.2 h ∧ (stOf d).2.2 h ≤ 2 ^ F := by
    intro d h; induction d with
    | zero => simp [stOf]
    | succ k ih =>
      dsimp only [stOf] at ih ⊢
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      simp only [nufftIter]
      refine ⟨Int.ediv_nonneg (mul_nonneg ih.1 (Int.natCast_nonneg _)) (Int.natCast_nonneg _), ?_⟩
      refine Int.ediv_le_of_le_mul (by exact_mod_cast hm_pos) ?_
      have hh : (h.val : ℤ) ≤ (m : ℤ) := by exact_mod_cast h.isLt.le
      exact mul_le_mul ih.2 hh (Int.natCast_nonneg _) (by positivity)
  let bZero : Cm :=
    .seq (.sto aHsFft0Re (.r hfI) (.k 0)) (.sto aHsFft0Im (.r hfI) (.k 0))
  let bBin : Cm :=
    .seq (.asg hfPbin (.ld aHsTermP (.r hfI)))
    (.seq (.sto aHsFft0Re (.r hfPbin) (.bin .add (.ld aHsFft0Re (.r hfPbin)) (.ld aHsTermRe (.r hfI))))
          (.sto aHsFft0Im (.r hfPbin) (.bin .add (.ld aHsFft0Im (.r hfPbin)) (.ld aHsTermIm (.r hfI)))))
  let bOut : Cm :=
    .seq (.asg hfT1 (.bin .mul (.ld aHsFft0Re (.r hfI)) (.ld aHsHPow (.r hfI))))
    (.seq (sdivC hfT2 hfT1 fQ fH)
    (.seq (.sto aHsOutRe (.r hfI) (.bin .add (.ld aHsOutRe (.r hfI)) (.r hfT2)))
    (.seq (.asg hfT1 (.bin .mul (.ld aHsFft0Im (.r hfI)) (.ld aHsHPow (.r hfI))))
    (.seq (sdivC hfT2 hfT1 fQ fH)
    (.seq (.sto aHsOutIm (.r hfI) (.bin .add (.ld aHsOutIm (.r hfI)) (.r hfT2)))
    (.seq (.asg hfT1 (.bin .mul (.ld aHsHPow (.r hfI)) (.r hfI)))
    (.seq (sdivC hfT2 hfT1 hfM fH)
          (.sto aHsHPow (.r hfI) (.r hfT2)))))))))
  let bAdv : Cm :=
    .seq (.asg hfT1 (.ld aHsTermRe (.r hfI)))
    (.seq (.asg hfT2 (.ld aHsTermIm (.r hfI)))
    (.seq (.asg hfU (.ld aHsTermU (.r hfI)))
    (.seq (.asg hfT3 (.bin .mul (.bin .sub (.k 0) (.r hfT2)) (.r hfU)))
    (.seq (sdivC hfT4 hfT3 hfDen fH)
    (.seq (.sto aHsTermRe (.r hfI) (.r hfT4))
    (.seq (.asg hfT3 (.bin .mul (.r hfT1) (.r hfU)))
    (.seq (sdivC hfT4 hfT3 hfDen fH)
          (.sto aHsTermIm (.r hfI) (.r hfT4)))))))))
  let bD : Cm :=
    .seq (.rep hfI hfN bZero)
    (.seq (.rep hfI hfR bBin)
    (.seq hsFftC
    (.seq (.rep hfI hfM bOut)
    (.seq (.asg hfDen (.bin .mul (.bin .add (.r hfD) (.k 1)) (.r fQ)))
          (.rep hfI hfR bAdv)))))
  let ID : ℕ → St → Prop := fun d τ =>
    d ≤ M_tay ∧ FixH E τ F F ∧
    τ.reg hfK = κ ∧ τ.reg hfN = 2 ^ κ ∧ τ.reg hfM = m ∧ τ.reg hfMTay = M_tay ∧ τ.reg hfR = terms.length ∧
    (∀ (i : ℕ) (hi : i < (stOf d).1.length),
      τ.arr aHsTermP i = ((stOf d).1[i]).1 ∧
      τ.arr aHsTermU i = zenc E.w ((stOf d).1[i]).2.1 ∧
      τ.arr aHsTermRe i = zenc E.w ((stOf d).1[i]).2.2.1 ∧
      τ.arr aHsTermIm i = zenc E.w ((stOf d).1[i]).2.2.2) ∧
    (∀ h : Fin m,
      τ.arr aHsOutRe h.val = zenc E.w ((stOf d).2.1 h).1 ∧
      τ.arr aHsOutIm h.val = zenc E.w ((stOf d).2.1 h).2 ∧
      τ.arr aHsHPow h.val = zenc E.w ((stOf d).2.2 h)) ∧
    (∀ a, a ≠ aHsTermRe → a ≠ aHsTermIm → a ≠ aHsFft0Re → a ≠ aHsFft0Im →
      a ≠ aHsFft1Re → a ≠ aHsFft1Im → a ≠ aHsOutRe → a ≠ aHsOutIm → a ≠ aHsHPow → τ.arr a = σ.arr a) ∧
    τ.pos = σ.pos
  have rMT1 : σ1s.reg hfMTay = M_tay := by simp [σ1s, hI1.1 hfMTay (by decide), rMT]
  have hID0 : ID 0 σ1s := by
    refine ⟨Nat.zero_le _, hx.of (by simp [σ1s, hI1.1 fF (by decide)]) (by simp [σ1s, hI1.1 fQ (by decide)])
        (by simp [σ1s, hI1.1 fH (by decide)]) (by simp [σ1s, hI1.1 fL (by decide)]),
      by simp [σ1s, hI1.1 hfK (by decide), rK], by simp [σ1s, hI1.1 hfN (by decide), rN],
      by simp [σ1s, hI1.1 hfM (by decide), rM], rMT1, by simp [σ1s, hI1.1 hfR (by decide), rR],
      fun i hi => by
        simp only [stOf, List.range_zero, List.foldl_nil] at hi ⊢
        have hP := hI1.2.2.1 aHsTermP (by decide) (by decide) (by decide)
        have hU := hI1.2.2.1 aHsTermU (by decide) (by decide) (by decide)
        have hRe := hI1.2.2.1 aHsTermRe (by decide) (by decide) (by decide)
        have hIm := hI1.2.2.1 aHsTermIm (by decide) (by decide) (by decide)
        simpa [σ1s, hP, hU, hRe, hIm] using hArrIn i hi,
      fun h => by simpa [σ1s, stOf] using hI1.2.1 h.val h.isLt,
      fun a _ _ _ _ _ _ h7 h8 h9 => by simpa [σ1s] using hI1.2.2.1 a h7 h8 h9,
      by simp [σ1s, hI1.2.2.2]⟩
  let hPerD : ℕ := κ * (2 ^ κ * (105 * κ + 420) + 80) + 25 * 2 ^ κ + 150 * m + 160 * terms.length + 115
  obtain ⟨τ2, c2, d2, hc2, hID2⟩ := rep_inv (E := E) (s := bD) (c := hfD) (n := hfMTay) (σ := σ1s)
    (by rw [rMT1]; exact hMTlt) hPerD ID hID0 (by
      intro d hd τ ⟨_, hxτ, rKτ, rNτ, rMτ, rMTτ, rRτ, hTτ, hOτ, hArrτ, hPosτ⟩
      rw [rMT1] at hd
      set τ0 := τ.set hfD d
      set cur := (stOf d).1
      have hcur_len : cur.length = terms.length := by rw [show cur = (stOf d).1 from rfl, hst_cur]; simp
      have hcur_bd : ∀ t ∈ cur, t.1 < 2 ^ κ ∧ |t.2.1| ≤ 2 * (2 : ℤ) ^ F ∧
          |t.2.2.1| ≤ 2 * B_in + (d : ℤ) ∧ |t.2.2.2| ≤ 2 * B_in + (d : ℤ) := by
        intro t ht
        rw [show cur = (stOf d).1 from rfl, hst_cur, List.mem_map] at ht
        rcases ht with ⟨t0, ht0, rfl⟩
        have h0 := hTerms t0 ht0
        have hb := nufftTermStep_iter_abs_le F hB0 t0 h0.2.1 h0.2.2.1 h0.2.2.2 d
        exact ⟨by rw [hb.1]; exact h0.1, by rw [hb.2.1]; exact h0.2.1, hb.2.2.1, hb.2.2.2⟩
      -- Sub-loop 1: zero `aHsFft0Re/Im[0 .. 2^κ - 1]`
      have rN0 : τ0.reg hfN = 2 ^ κ := by simp [τ0, rNτ]
      let IZ : ℕ → St → Prop := fun j υ =>
        (∀ y, y ≠ hfI → υ.reg y = τ0.reg y) ∧
        (∀ p < j, υ.arr aHsFft0Re p = zenc E.w 0 ∧ υ.arr aHsFft0Im p = zenc E.w 0) ∧
        (∀ a, a ≠ aHsFft0Re → a ≠ aHsFft0Im → υ.arr a = τ.arr a) ∧ υ.pos = σ.pos
      obtain ⟨τZ, cZ, pZ, hcZ, hIZ⟩ := rep_inv (E := E) (s := bZero) (c := hfI) (n := hfN) (σ := τ0)
        (by rw [rN0]; exact h2κw) 18 IZ ⟨fun _ _ => rfl, fun _ h => absurd h (Nat.not_lt_zero _), fun _ _ _ => rfl, hPosτ⟩ (by
          intro i hi υ ⟨hFr, hZ, hOth, hPos⟩
          rw [rN0] at hi
          set υ0 := υ.set hfI i
          have ei : ev E υ0 (.r hfI) = i := ev_r' (by simp [υ0]) (by omega)
          have hAi := hAw i hi
          have q0 := den_sto_eq (E := E) (σ := υ0) (a := aHsFft0Re) (i := .r hfI) (v := .k 0)
            (by simp [sf]) (by simp [sf]) ei (ev_k (by omega)) hAi
          set υ1 := υ0.setA aHsFft0Re i 0
          have q1 := den_sto_eq (E := E) (σ := υ1) (a := aHsFft0Im) (i := .r hfI) (v := .k 0)
            (by simp [sf]) (by simp [sf]) (ev_r' (by simp [υ1, υ0]) (by omega)) (ev_k (by omega)) hAi
          set υ2 := υ1.setA aHsFft0Im i 0
          refine ⟨υ2, _, den_seq q0 q1, by simp [ecost_r, ecost_k, cc_zero],
            fun y hy => by simp [υ2, υ1, υ0, hy, hFr y hy], ?_,
            fun a h1 h2 => by funext p; simp [υ2, υ1, υ0, St.setA_arr, h1, h2, congrFun (hOth a h1 h2) p],
            by simp [υ2, υ1, υ0, hPos]⟩
          intro p hp
          by_cases hpi : p = i
          · subst hpi; simp [υ2, υ1, St.setA_arr, zenc]
          · simp [υ2, υ1, υ0, St.setA_arr, hpi, hZ p (by omega)])
      rw [rN0] at pZ hcZ hIZ
      set τ1 := τZ.set hfI (2 ^ κ)
      -- Sub-loop 2: bin `cur` into `aHsFft0Re/Im` -> exact `nufftBin κ cur`
      have rR1 : τ1.reg hfR = terms.length := by simp [τ1, hIZ.1 hfR (by decide), τ0, rRτ]
      let IB : ℕ → St → Prop := fun j υ =>
        (∀ y, y ≠ hfI → y ≠ hfPbin → υ.reg y = τ0.reg y) ∧
        (∀ p : Fin (2 ^ κ),
          υ.arr aHsFft0Re p.val = zenc E.w (nufftBin κ (cur.take j) p).1 ∧
          υ.arr aHsFft0Im p.val = zenc E.w (nufftBin κ (cur.take j) p).2) ∧
        (∀ a, a ≠ aHsFft0Re → a ≠ aHsFft0Im → υ.arr a = τ.arr a) ∧ υ.pos = σ.pos
      have hIB0 : IB 0 τ1 := ⟨fun y h1 _ => by simp [τ1, h1, hIZ.1 y h1],
        fun p => by simpa [τ1, nufftBin] using hIZ.2.1 p.val p.isLt,
        fun a h1 h2 => by simpa [τ1] using hIZ.2.2.1 a h1 h2, by simp [τ1, hIZ.2.2.2]⟩
      obtain ⟨τB, cB, pB, hcB, hIB⟩ := rep_inv (E := E) (s := bBin) (c := hfI) (n := hfR) (σ := τ1)
        (by rw [rR1]; exact hRw) 35 IB hIB0 (by
          intro i hi υ ⟨hFr, hBin, hOth, hPos⟩
          rw [rR1] at hi
          have hiC : i < cur.length := by omega
          set υ0 := υ.set hfI i
          have ei : ev E υ0 (.r hfI) = i := ev_r' (by simp [υ0]) (by omega)
          have hAi := hAwR i hi
          set ti := cur[i]
          have hti_mem : ti ∈ cur := List.getElem_mem hiC
          have hti_lt : ti.1 < 2 ^ κ := (hcur_bd ti hti_mem).1
          have hti_arr := hTτ i hiC
          have hTP : υ0.arr aHsTermP i = ti.1 := by rw [show υ0.arr = υ.arr from rfl, hOth aHsTermP (by decide) (by decide)]; exact hti_arr.1
          have hTRe : υ0.arr aHsTermRe i = zenc E.w ti.2.2.1 := by rw [show υ0.arr = υ.arr from rfl, hOth aHsTermRe (by decide) (by decide)]; exact hti_arr.2.2.1
          have hTIm : υ0.arr aHsTermIm i = zenc E.w ti.2.2.2 := by rw [show υ0.arr = υ.arr from rfl, hOth aHsTermIm (by decide) (by decide)]; exact hti_arr.2.2.2
          have q0 := den_asg_eq (E := E) (σ := υ0) (x := hfPbin) (e := .ld aHsTermP (.r hfI))
            (by simp [sf, ei, hAi]) (by rw [ev_ld ei, hTP]) (by omega)
          set υ1 := υ0.set hfPbin ti.1
          have hAp : E.A * (ti.1 + 1) ≤ 2 ^ (E.w - 1) := hAw ti.1 hti_lt
          have ep : ev E υ1 (.r hfPbin) = ti.1 := ev_r' (by simp [υ1]) (by omega)
          have ei1 : ev E υ1 (.r hfI) = i := ev_r' (by simp [υ1, υ0]) (by omega)
          let p0 : Fin (2 ^ κ) := ⟨ti.1, hti_lt⟩
          have hprev := hBin p0
          have q1 := den_sto_eq (E := E) (σ := υ1) (a := aHsFft0Re) (i := .r hfPbin)
            (v := .bin .add (.ld aHsFft0Re (.r hfPbin)) (.ld aHsTermRe (.r hfI)))
            (by simp [sf]) (by simp [sf, ep, ei1, hAp, hAi]) ep
            (ev_zadd (by rw [ev_ld ep]; exact hprev.1) (by rw [ev_ld ei1]; exact hTRe)) hAp
          set υ2 := υ1.setA aHsFft0Re ti.1 (zenc E.w ((nufftBin κ (cur.take i) p0).1 + ti.2.2.1))
          have ep2 : ev E υ2 (.r hfPbin) = ti.1 := ev_r' (by simp [υ2, υ1]) (by omega)
          have ei2 : ev E υ2 (.r hfI) = i := ev_r' (by simp [υ2, υ1, υ0]) (by omega)
          have q2 := den_sto_eq (E := E) (σ := υ2) (a := aHsFft0Im) (i := .r hfPbin)
            (v := .bin .add (.ld aHsFft0Im (.r hfPbin)) (.ld aHsTermIm (.r hfI)))
            (by simp [sf]) (by simp [sf, ep2, ei2, hAp, hAi]) ep2
            (ev_zadd (show ev E υ2 (.ld aHsFft0Im (.r hfPbin)) = zenc E.w (nufftBin κ (cur.take i) p0).2 by
                rw [ev_ld ep2]; simp [υ2, υ1, υ0, St.setA_arr, p0, hprev.2])
              (show ev E υ2 (.ld aHsTermIm (.r hfI)) = zenc E.w ti.2.2.2 by
                rw [ev_ld ei2]; simp [υ2, υ1, St.setA_arr, hTIm])) hAp
          set υ3 := υ2.setA aHsFft0Im ti.1 (zenc E.w ((nufftBin κ (cur.take i) p0).2 + ti.2.2.2))
          refine ⟨υ3, _, den_seq q0 (den_seq q1 q2), by simp [ecost_bin, ecost_ld, ecost_r],
            fun y h1 h2 => by simp [υ3, υ2, υ1, υ0, h1, h2, hFr y h1 h2], ?_,
            fun a h1 h2 => by funext p; simp [υ3, υ2, υ1, υ0, St.setA_arr, h1, h2, congrFun (hOth a h1 h2) p],
            by simp [υ3, υ2, υ1, υ0, hPos]⟩
          intro p
          have htake : nufftBin κ (cur.take (i + 1)) p =
              if ti.1 = p.val then ((nufftBin κ (cur.take i) p).1 + ti.2.2.1, (nufftBin κ (cur.take i) p).2 + ti.2.2.2)
              else nufftBin κ (cur.take i) p := by
            unfold nufftBin
            rw [List.take_add_one, List.getElem?_eq_getElem hiC, Option.toList_some, List.foldl_append]
            simp only [List.foldl_cons, List.foldl_nil]; rfl
          rw [htake]
          by_cases hpeq : ti.1 = p.val
          · have hp0 : p = p0 := Fin.ext hpeq.symm
            subst hp0; simp [υ3, υ2, St.setA_arr, p0]
          · have hne : p.val ≠ ti.1 := Ne.symm hpeq
            simp [υ3, υ2, υ1, υ0, St.setA_arr, hpeq, hne, hBin p])
      rw [rR1] at pB hcB hIB
      set τ2 := τB.set hfI terms.length
      have htake_cur : cur.take terms.length = cur := by rw [List.take_of_length_le]; omega
      -- Sub-step 3: run `hsFftC`
      set S_cur : ℤ := (terms.length : ℤ) * (2 * (2 * B_in + (M_tay : ℤ)))
      have hS_cur : ∑ p : Fin (2 ^ κ), (|(nufftBin κ cur p).1| + |(nufftBin κ cur p).2|) ≤ S_cur := by
        refine (nufftBin_sum_abs_le κ cur).trans ?_
        have hlm : ∀ (l : List (ℕ × ℤ × ℤ × ℤ)),
            (∀ t ∈ l, |t.2.2.1| + |t.2.2.2| ≤ 2 * (2 * B_in + (M_tay : ℤ))) →
            (l.map fun t => |t.2.2.1| + |t.2.2.2|).sum ≤ (l.length : ℤ) * (2 * (2 * B_in + (M_tay : ℤ))) := by
          intro l; induction l with
          | nil => intro _; simp
          | cons a r ihr =>
            intro h; simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
            have h1 := h a List.mem_cons_self
            have h2 := ihr fun b hb => h b (List.mem_cons_of_mem _ hb)
            linarith
        have hlen := hlm cur (fun t ht => by
          have hb := hcur_bd t ht
          have hdM : (d : ℤ) ≤ (M_tay : ℤ) := by exact_mod_cast (show d ≤ M_tay by omega)
          linarith only [hb.2.2.1, hb.2.2.2, hdM])
        rwa [hcur_len] at hlen
      have hx2 : FixH E τ2 F F := hxτ.of (by simp [τ2, hIB.1 fF (by decide) (by decide), τ0])
        (by simp [τ2, hIB.1 fQ (by decide) (by decide), τ0])
        (by simp [τ2, hIB.1 fH (by decide) (by decide), τ0])
        (by simp [τ2, hIB.1 fL (by decide) (by decide), τ0])
      have hT2 : TabP E 9 10 F F τ2 := fun m hm => by
        have h9 : τ2.arr 9 = σ.arr 9 := by
          rw [show τ2.arr 9 = τB.arr 9 from rfl, hIB.2.2.1 9 (by decide) (by decide)]
          exact hArrτ 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        have h10 : τ2.arr 10 = σ.arr 10 := by
          rw [show τ2.arr 10 = τB.arr 10 from rfl, hIB.2.2.1 10 (by decide) (by decide)]
          exact hArrτ 10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        rw [h9, h10]; exact hT m hm
      obtain ⟨τ3, cF, pF, hcF, hFft3, hFrF, hArrF, rL3, rN3, hPos3⟩ :=
        hsFftC_den E τ2 F κ S_cur (nufftBin κ cur) hx2 hT2 hκF h60κ hAF hAκ h2κw hQ2 (by positivity) hS_cur hBM
          (by simp [τ2, hIB.1 hfK (by decide) (by decide), τ0, rKτ])
          (fun p => by simpa [τ2, htake_cur] using hIB.2.1 p)
      set Y := fftF F κ (nufftBin κ cur)
      have hKeepF : ∀ v ∈ [fF, fQ, fH, hfK, hfM, hfMTay, hfR, hfD], v ∉ wr hsFftC := by decide +kernel
      have fF3 : ∀ v ∈ [fF, fQ, fH, hfK, hfM, hfMTay, hfR, hfD], τ3.reg v = τ0.reg v := fun v hv => by
        rw [hFrF v (hKeepF v hv)]
        have h1 : v ≠ hfI := by rcases (by simpa using hv : v = fF ∨ v = fQ ∨ v = fH ∨ v = hfK ∨ v = hfM ∨ v = hfMTay ∨ v = hfR ∨ v = hfD) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
        have h2 : v ≠ hfPbin := by rcases (by simpa using hv : v = fF ∨ v = fQ ∨ v = fH ∨ v = hfK ∨ v = hfM ∨ v = hfMTay ∨ v = hfR ∨ v = hfD) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
        simp [τ2, h1, hIB.1 v h1 h2]
      have hx3 : FixH E τ3 F F := ⟨hF8, hx.hL, le_rfl, hw, by rw [fF3 fF (by simp)]; simp [τ0, hxτ.rF],
        by rw [fF3 fQ (by simp)]; simp [τ0, hxτ.rQ], by rw [fF3 fH (by simp)]; simp [τ0, hxτ.rH], rL3⟩
      have hArr3_eq : ∀ a, a ≠ aHsFft0Re → a ≠ aHsFft0Im → a ≠ aHsFft1Re → a ≠ aHsFft1Im → τ3.arr a = τ.arr a :=
        fun a h1 h2 h3 h4 => by rw [hArrF a h1 h2 h3 h4]; exact hIB.2.2.1 a h1 h2
      -- Sub-loop 4: update `aHsOutRe/Im` and `aHsHPow` for `h = 0 .. m - 1`
      have rM3 : τ3.reg hfM = m := by rw [fF3 hfM (by simp)]; simp [τ0, rMτ]
      let IO : ℕ → St → Prop := fun j υ =>
        (∀ y, y ≠ hfI → y ≠ hfT1 → y ≠ hfT2 → υ.reg y = τ3.reg y) ∧
        (∀ h : Fin m,
          if h.val < j then
            υ.arr aHsOutRe h.val = zenc E.w ((nufftIter F κ m hm_le (stOf d) d).2.1 h).1 ∧
            υ.arr aHsOutIm h.val = zenc E.w ((nufftIter F κ m hm_le (stOf d) d).2.1 h).2 ∧
            υ.arr aHsHPow h.val = zenc E.w ((nufftIter F κ m hm_le (stOf d) d).2.2 h)
          else
            υ.arr aHsOutRe h.val = zenc E.w ((stOf d).2.1 h).1 ∧
            υ.arr aHsOutIm h.val = zenc E.w ((stOf d).2.1 h).2 ∧
            υ.arr aHsHPow h.val = zenc E.w ((stOf d).2.2 h)) ∧
        (∀ a, a ≠ aHsOutRe → a ≠ aHsOutIm → a ≠ aHsHPow → υ.arr a = τ3.arr a) ∧ υ.pos = σ.pos
      have hIO0 : IO 0 τ3 := ⟨fun _ _ _ _ => rfl, fun h => by
        simp only [Nat.not_lt_zero, ↓reduceIte]
        rw [hArr3_eq aHsOutRe (by decide) (by decide) (by decide) (by decide),
            hArr3_eq aHsOutIm (by decide) (by decide) (by decide) (by decide),
            hArr3_eq aHsHPow (by decide) (by decide) (by decide) (by decide)]
        exact hOτ h,
        fun _ _ _ _ => rfl, by rw [hPos3]; simp [τ2, hIB.2.2.2]⟩
      obtain ⟨τO, cO, pO, hcO, hIO⟩ := rep_inv (E := E) (s := bOut) (c := hfI) (n := hfM) (σ := τ3)
        (by rw [rM3]; exact hmlt) 140 IO hIO0 (by
          intro i hi υ ⟨hFr, hO, hOth, hPos⟩
          rw [rM3] at hi
          set υ0 := υ.set hfI i
          let hF : Fin m := ⟨i, hi⟩
          let hκ : Fin (2 ^ κ) := ⟨i, lt_of_lt_of_le hi hm_le⟩
          have hAi : E.A * (i + 1) ≤ 2 ^ (E.w - 1) := le_trans (Nat.mul_le_mul_left _ (by omega)) hAm
          have ei : ev E υ0 (.r hfI) = i := ev_r' (by simp [υ0]) (by omega)
          have hY_bd := fftF_abs_le hF8 h60κ (nufftBin κ cur) hκ
          have hY_le1 : |(Y hκ).1| ≤ 2 * S_cur + 4 * (2 : ℤ) ^ κ := by linarith only [hY_bd.1, hS_cur]
          have hY_le2 : |(Y hκ).2| ≤ 2 * S_cur + 4 * (2 : ℤ) ^ κ := by linarith only [hY_bd.2, hS_cur]
          have hhp := hst_hpow d hF
          have hprod1_bd : |(Y hκ).1 * (stOf d).2.2 hF| < 2 ^ (E.w - 2) := by
            rw [abs_mul, abs_of_nonneg hhp.1]
            have h1 := mul_le_mul hY_le1 hhp.2 hhp.1 (by positivity)
            have h2 : (2 * S_cur + 4 * (2 : ℤ) ^ κ) * 2 ^ F ≤ 2 * ((2 * S_cur + 4 * (2 : ℤ) ^ κ) * 2 ^ (F + 1)) := by
              have hnn : (0 : ℤ) ≤ (2 * S_cur + 4 * (2 : ℤ) ^ κ) * 2 ^ F := by positivity
              have heq : 2 * ((2 * S_cur + 4 * (2 : ℤ) ^ κ) * 2 ^ (F + 1)) = 4 * ((2 * S_cur + 4 * (2 : ℤ) ^ κ) * 2 ^ F) := by
                rw [pow_succ']; ring
              linarith only [hnn, heq]
            linarith only [h1, h2, hBM]
          have hprod2_bd : |(Y hκ).2 * (stOf d).2.2 hF| < 2 ^ (E.w - 2) := by
            rw [abs_mul, abs_of_nonneg hhp.1]
            have h1 := mul_le_mul hY_le2 hhp.2 hhp.1 (by positivity)
            have h2 : (2 * S_cur + 4 * (2 : ℤ) ^ κ) * 2 ^ F ≤ 2 * ((2 * S_cur + 4 * (2 : ℤ) ^ κ) * 2 ^ (F + 1)) := by
              have hnn : (0 : ℤ) ≤ (2 * S_cur + 4 * (2 : ℤ) ^ κ) * 2 ^ F := by positivity
              have heq : 2 * ((2 * S_cur + 4 * (2 : ℤ) ^ κ) * 2 ^ (F + 1)) = 4 * ((2 * S_cur + 4 * (2 : ℤ) ^ κ) * 2 ^ F) := by
                rw [pow_succ']; ring
              linarith only [hnn, heq]
            linarith only [h1, h2, hBM]
          have hO_i := hO hF; simp only [hF, lt_irrefl, ↓reduceIte] at hO_i
          have hF0Re : υ0.arr aHsFft0Re i = zenc E.w (Y hκ).1 := by
            rw [show υ0.arr = υ.arr from rfl, hOth aHsFft0Re (by decide) (by decide) (by decide)]; exact (hFft3 hκ).1
          have hF0Im : υ0.arr aHsFft0Im i = zenc E.w (Y hκ).2 := by
            rw [show υ0.arr = υ.arr from rfl, hOth aHsFft0Im (by decide) (by decide) (by decide)]; exact (hFft3 hκ).2
          -- Real part
          have q0 := den_asg_eq (E := E) (σ := υ0) (x := hfT1)
            (e := .bin .mul (.ld aHsFft0Re (.r hfI)) (.ld aHsHPow (.r hfI)))
            (by simp [sf, ei, hAi]) (ev_zmul (by rw [ev_ld ei, hF0Re]) (by rw [ev_ld ei]; exact hO_i.2.2)) (zenc_lt _ _)
          set υ1 := υ0.set hfT1 (zenc E.w ((Y hκ).1 * (stOf d).2.2 hF))
          obtain ⟨cq1, q1, hcq1⟩ := sdivC_den E (by omega) hfT2 hfT1 fQ fH υ1 ((Y hκ).1 * (stOf d).2.2 hF) (2 ^ F)
            (by simp [υ1]) (by simp [υ1, υ0, hFr fQ (by decide) (by decide) (by decide), hx3.rQ]) (by positivity) hQ2
            (by simp [υ1, υ0, hFr fH (by decide) (by decide) (by decide), hx3.rH])
            (by rw [abs_lt] at hprod1_bd; linarith) (by rw [abs_lt] at hprod1_bd; linarith)
          set υ2 := υ1.set hfT2 (zenc E.w (((Y hκ).1 * (stOf d).2.2 hF) / (2 ^ F : ℤ)))
          have ei2 : ev E υ2 (.r hfI) = i := ev_r' (by simp [υ2, υ1, υ0]) (by omega)
          have q2 := den_sto_eq (E := E) (σ := υ2) (a := aHsOutRe) (i := .r hfI)
            (v := .bin .add (.ld aHsOutRe (.r hfI)) (.r hfT2))
            (by simp [sf]) (by simp [sf, ei2, hAi]) ei2
            (ev_zadd (by rw [ev_ld ei2]; exact hO_i.1) (ev_zr (z := ((Y hκ).1 * (stOf d).2.2 hF) / (2 ^ F : ℤ)) (by simp [υ2]))) hAi
          set υ3 := υ2.setA aHsOutRe i (zenc E.w (((stOf d).2.1 hF).1 + ((Y hκ).1 * (stOf d).2.2 hF) / (2 ^ F : ℤ)))
          -- Imag part
          have ei3 : ev E υ3 (.r hfI) = i := ev_r' (by simp [υ3, υ2, υ1, υ0]) (by omega)
          have q3 := den_asg_eq (E := E) (σ := υ3) (x := hfT1)
            (e := .bin .mul (.ld aHsFft0Im (.r hfI)) (.ld aHsHPow (.r hfI)))
            (by simp [sf, ei3, hAi])
            (ev_zmul (show ev E υ3 (.ld aHsFft0Im (.r hfI)) = zenc E.w (Y hκ).2 by
                rw [ev_ld ei3]; simp [υ3, υ2, υ1, St.setA_arr, hF0Im])
              (show ev E υ3 (.ld aHsHPow (.r hfI)) = zenc E.w ((stOf d).2.2 hF) by
                rw [ev_ld ei3]; simp only [υ3, υ2, υ1, υ0, St.setA_arr, show aHsHPow ≠ aHsOutRe from by decide, false_and, ite_false]; exact hO_i.2.2)) (zenc_lt _ _)
          set υ4 := υ3.set hfT1 (zenc E.w ((Y hκ).2 * (stOf d).2.2 hF))
          obtain ⟨cq4, q4, hcq4⟩ := sdivC_den E (by omega) hfT2 hfT1 fQ fH υ4 ((Y hκ).2 * (stOf d).2.2 hF) (2 ^ F)
            (by simp [υ4]) (by simp [υ4, υ3, υ2, υ1, υ0, hFr fQ (by decide) (by decide) (by decide), hx3.rQ]) (by positivity) hQ2
            (by simp [υ4, υ3, υ2, υ1, υ0, hFr fH (by decide) (by decide) (by decide), hx3.rH])
            (by rw [abs_lt] at hprod2_bd; linarith) (by rw [abs_lt] at hprod2_bd; linarith)
          set υ5 := υ4.set hfT2 (zenc E.w (((Y hκ).2 * (stOf d).2.2 hF) / (2 ^ F : ℤ)))
          have ei5 : ev E υ5 (.r hfI) = i := ev_r' (by simp [υ5, υ4, υ3, υ2, υ1, υ0]) (by omega)
          have q5 := den_sto_eq (E := E) (σ := υ5) (a := aHsOutIm) (i := .r hfI)
            (v := .bin .add (.ld aHsOutIm (.r hfI)) (.r hfT2))
            (by simp [sf]) (by simp [sf, ei5, hAi]) ei5
            (ev_zadd (show ev E υ5 (.ld aHsOutIm (.r hfI)) = zenc E.w ((stOf d).2.1 hF).2 by
                rw [ev_ld ei5]; simp only [υ5, υ4, υ3, υ2, υ1, υ0, St.setA_arr, show aHsOutIm ≠ aHsOutRe from by decide, false_and, ite_false]; exact hO_i.2.1)
              (ev_zr (z := ((Y hκ).2 * (stOf d).2.2 hF) / (2 ^ F : ℤ)) (by simp [υ5]))) hAi
          set υ6 := υ5.setA aHsOutIm i (zenc E.w (((stOf d).2.1 hF).2 + ((Y hκ).2 * (stOf d).2.2 hF) / (2 ^ F : ℤ)))
          -- Advance `hPow`: `(hPow * i) / m`
          have ei6 : ev E υ6 (.r hfI) = i := ev_r' (by simp [υ6, υ5, υ4, υ3, υ2, υ1, υ0]) (by omega)
          have eI6z : ev E υ6 (.r hfI) = zenc E.w (i : ℤ) := by rw [ei6, zenc_natCast E.w i (by omega)]
          have q6 := den_asg_eq (E := E) (σ := υ6) (x := hfT1)
            (e := .bin .mul (.ld aHsHPow (.r hfI)) (.r hfI))
            (by simp [sf, ei6, hAi])
            (ev_zmul (show ev E υ6 (.ld aHsHPow (.r hfI)) = zenc E.w ((stOf d).2.2 hF) by
                rw [ev_ld ei6]; simp only [υ6, υ5, υ4, υ3, υ2, υ1, υ0, St.setA_arr,
                  show aHsHPow ≠ aHsOutIm from by decide, show aHsHPow ≠ aHsOutRe from by decide, false_and, ite_false]; exact hO_i.2.2) eI6z) (zenc_lt _ _)
          set υ7 := υ6.set hfT1 (zenc E.w ((stOf d).2.2 hF * (i : ℤ)))
          have hhp_i_bd : |(stOf d).2.2 hF * (i : ℤ)| < 2 ^ (E.w - 2) := by
            rw [abs_of_nonneg (mul_nonneg hhp.1 (Int.natCast_nonneg _))]
            have h1 := mul_le_mul hhp.2 (by exact_mod_cast hi.le : (i : ℤ) ≤ (m : ℤ)) (Int.natCast_nonneg _) (by positivity)
            linarith only [h1, hHPowBd]
          obtain ⟨cq7, q7, hcq7⟩ := sdivC_den E (by omega) hfT2 hfT1 hfM fH υ7 ((stOf d).2.2 hF * (i : ℤ)) m
            (by simp [υ7]) (by simp [υ7, υ6, υ5, υ4, υ3, υ2, υ1, υ0, hFr hfM (by decide) (by decide) (by decide), rM3])
            hm_pos hm2 (by simp [υ7, υ6, υ5, υ4, υ3, υ2, υ1, υ0, hFr fH (by decide) (by decide) (by decide), hx3.rH])
            (by rw [abs_lt] at hhp_i_bd; linarith) (by rw [abs_lt] at hhp_i_bd; linarith)
          set υ8 := υ7.set hfT2 (zenc E.w (((stOf d).2.2 hF * (i : ℤ)) / (m : ℤ)))
          have ei8 : ev E υ8 (.r hfI) = i := ev_r' (by simp [υ8, υ7, υ6, υ5, υ4, υ3, υ2, υ1, υ0]) (by omega)
          have q8 := den_sto_eq (E := E) (σ := υ8) (a := aHsHPow) (i := .r hfI) (v := .r hfT2)
            (by simp [sf]) (by simp [sf]) ei8 (ev_zr (z := ((stOf d).2.2 hF * (i : ℤ)) / (m : ℤ)) (by simp [υ8])) hAi
          set υ9 := υ8.setA aHsHPow i (zenc E.w (((stOf d).2.2 hF * (i : ℤ)) / (m : ℤ)))
          refine ⟨υ9, _, den_seq q0 (den_seq q1 (den_seq q2 (den_seq q3 (den_seq q4 (den_seq q5 (den_seq q6 (den_seq q7 q8))))))),
            by simp only [ecost_bin, ecost_ld, ecost_r]; omega,
            fun y h1 h2 h3 => by simp [υ9, υ8, υ7, υ6, υ5, υ4, υ3, υ2, υ1, υ0, h1, h2, h3, hFr y h1 h2 h3], ?_,
            fun a h1 h2 h3 => by funext p; simp [υ9, υ8, υ7, υ6, υ5, υ4, υ3, υ2, υ1, υ0, St.setA_arr, h1, h2, h3, congrFun (hOth a h1 h2 h3) p],
            by simp [υ9, υ8, υ7, υ6, υ5, υ4, υ3, υ2, υ1, υ0, hPos]⟩
          intro h
          by_cases hhi : h.val = i
          · have hheq : h = hF := Fin.ext hhi
            subst hheq
            simp only [hF, Nat.lt_add_one, ↓reduceIte, nufftIter]
            simp [υ9, υ8, υ7, υ6, υ5, υ4, υ3, St.setA_arr, Y, cur, hκ, hF]
          · have hprev := hO h
            by_cases hlt : h.val < i
            · have hlt1 : h.val < i + 1 := by omega
              simp only [hlt, ↓reduceIte] at hprev
              simp only [hlt1, ↓reduceIte]
              simp [υ9, υ8, υ7, υ6, υ5, υ4, υ3, υ2, υ1, υ0, St.setA_arr, hhi, hprev]
            · have hlt1 : ¬ h.val < i + 1 := by omega
              simp only [hlt, ↓reduceIte] at hprev
              simp only [hlt1, ↓reduceIte]
              simp [υ9, υ8, υ7, υ6, υ5, υ4, υ3, υ2, υ1, υ0, St.setA_arr, hhi, hprev])
      rw [rM3] at pO hcO hIO
      set τ4 := τO.set hfI m
      -- Sub-step 5: `hfDen := (d + 1) * 2^F`, advance all terms via `nufftTermStep F d`
      have hden_lt : (d + 1) * 2 ^ F < 2 ^ (E.w - 2) :=
        lt_of_le_of_lt (Nat.mul_le_mul_right _ (by omega : d + 1 ≤ M_tay + 1)) hMT2
      have hden_w : (d + 1) * 2 ^ F < 2 ^ E.w := lt_trans hden_lt (Nat.pow_lt_pow_right (by norm_num) (by omega))
      have pDen := den_asg_eq (E := E) (σ := τ4) (x := hfDen) (e := .bin .mul (.bin .add (.r hfD) (.k 1)) (.r fQ)) (by simp [sf])
        (ev_mul (ev_add (ev_r' (by simp [τ4, hIO.1 hfD (by decide) (by decide) (by decide), fF3 hfD (by simp), τ0]) (by omega))
          (ev_k h1w) (by omega))
          (ev_r' (by simp [τ4, hIO.1 fQ (by decide) (by decide) (by decide), hx3.rQ]) hQlt) hden_w) hden_w
      set τ5 := τ4.set hfDen ((d + 1) * 2 ^ F)
      have rR5 : τ5.reg hfR = terms.length := by
        simp [τ5, τ4, hIO.1 hfR (by decide) (by decide) (by decide), fF3 hfR (by simp), τ0, rRτ]
      let IA : ℕ → St → Prop := fun j υ =>
        (∀ y, y ≠ hfI → y ≠ hfT1 → y ≠ hfT2 → y ≠ hfT3 → y ≠ hfT4 → y ≠ hfU → υ.reg y = τ5.reg y) ∧
        (∀ (i : ℕ) (hi : i < cur.length),
          υ.arr aHsTermP i = (cur[i]).1 ∧ υ.arr aHsTermU i = zenc E.w (cur[i]).2.1 ∧
          if i < j then
            υ.arr aHsTermRe i = zenc E.w (nufftTermStep F d cur[i]).2.2.1 ∧
            υ.arr aHsTermIm i = zenc E.w (nufftTermStep F d cur[i]).2.2.2
          else
            υ.arr aHsTermRe i = zenc E.w (cur[i]).2.2.1 ∧
            υ.arr aHsTermIm i = zenc E.w (cur[i]).2.2.2) ∧
        (∀ a, a ≠ aHsTermRe → a ≠ aHsTermIm → υ.arr a = τ4.arr a) ∧ υ.pos = σ.pos
      have hArr4_T : ∀ a ∈ [aHsTermP, aHsTermU, aHsTermRe, aHsTermIm], τ4.arr a = τ.arr a := fun a ha => by
        have h1 : a ≠ aHsOutRe ∧ a ≠ aHsOutIm ∧ a ≠ aHsHPow ∧ a ≠ aHsFft0Re ∧ a ≠ aHsFft0Im ∧ a ≠ aHsFft1Re ∧ a ≠ aHsFft1Im := by
          rcases (by simpa using ha : a = aHsTermP ∨ a = aHsTermU ∨ a = aHsTermRe ∨ a = aHsTermIm) with rfl | rfl | rfl | rfl <;> decide
        rw [show τ4.arr a = τO.arr a from rfl, hIO.2.2.1 a h1.1 h1.2.1 h1.2.2.1]
        exact hArr3_eq a h1.2.2.2.1 h1.2.2.2.2.1 h1.2.2.2.2.2.1 h1.2.2.2.2.2.2
      have hIA0 : IA 0 τ5 := ⟨fun _ _ _ _ _ _ _ => rfl, fun i hi => by
        simp only [Nat.not_lt_zero, ↓reduceIte]
        have h0 := hTτ i hi
        rw [show τ5.arr aHsTermP = τ.arr aHsTermP from hArr4_T aHsTermP (by simp),
            show τ5.arr aHsTermU = τ.arr aHsTermU from hArr4_T aHsTermU (by simp),
            show τ5.arr aHsTermRe = τ.arr aHsTermRe from hArr4_T aHsTermRe (by simp),
            show τ5.arr aHsTermIm = τ.arr aHsTermIm from hArr4_T aHsTermIm (by simp)]
        exact h0,
        fun _ _ _ => rfl, by simp [τ5, τ4, hIO.2.2.2]⟩
      obtain ⟨τA, cA, pA, hcA, hIA⟩ := rep_inv (E := E) (s := bAdv) (c := hfI) (n := hfR) (σ := τ5)
        (by rw [rR5]; exact hRw) 115 IA hIA0 (by
          intro i hi υ ⟨hFr, hTA, hOth, hPos⟩
          rw [rR5] at hi
          have hiC : i < cur.length := by omega
          set υ0 := υ.set hfI i
          have hAi := hAwR i hi
          have ei : ev E υ0 (.r hfI) = i := ev_r' (by simp [υ0]) (by omega)
          set ti := cur[i]
          have hti_bd := hcur_bd ti (List.getElem_mem hiC)
          have hTAi := hTA i hiC; simp only [lt_irrefl, ↓reduceIte] at hTAi
          have q0 := den_asg_eq (E := E) (σ := υ0) (x := hfT1) (e := .ld aHsTermRe (.r hfI))
            (by simp [sf, ei, hAi]) (by rw [ev_ld ei]; exact hTAi.2.2.1) (zenc_lt _ _)
          set υ1 := υ0.set hfT1 (zenc E.w ti.2.2.1)
          have ei1 : ev E υ1 (.r hfI) = i := ev_r' (by simp [υ1, υ0]) (by omega)
          have q1 := den_asg_eq (E := E) (σ := υ1) (x := hfT2) (e := .ld aHsTermIm (.r hfI))
            (by simp [sf, ei1, hAi]) (by rw [ev_ld ei1]; exact hTAi.2.2.2) (zenc_lt _ _)
          set υ2 := υ1.set hfT2 (zenc E.w ti.2.2.2)
          have ei2 : ev E υ2 (.r hfI) = i := ev_r' (by simp [υ2, υ1, υ0]) (by omega)
          have q2 := den_asg_eq (E := E) (σ := υ2) (x := hfU) (e := .ld aHsTermU (.r hfI))
            (by simp [sf, ei2, hAi]) (by rw [ev_ld ei2]; exact hTAi.2.1) (zenc_lt _ _)
          set υ3 := υ2.set hfU (zenc E.w ti.2.1)
          have eNeg : ev E υ3 (.bin .sub (.k 0) (.r hfT2)) = zenc E.w (-ti.2.2.2) := by
            have h1 := ev_zsub (E := E) (σ := υ3) (a := .k 0) (b := .r hfT2)
              (by rw [ev_k (by omega)]; exact (zenc_natCast E.w 0 (by omega)).symm)
              (ev_zr (z := ti.2.2.2) (by simp [υ3, υ2]))
            simpa using h1
          have q3 := den_asg_eq (E := E) (σ := υ3) (x := hfT3) (e := .bin .mul (.bin .sub (.k 0) (.r hfT2)) (.r hfU))
            (by simp [sf]) (ev_zmul eNeg (ev_zr (z := ti.2.1) (by simp [υ3]))) (zenc_lt _ _)
          set υ4 := υ3.set hfT3 (zenc E.w (-ti.2.2.2 * ti.2.1))
          have hdM : (d : ℤ) ≤ (M_tay : ℤ) := by exact_mod_cast (show d ≤ M_tay by omega)
          have hpRe_bd : |-ti.2.2.2 * ti.2.1| < 2 ^ (E.w - 2) := by
            rw [abs_mul, abs_neg]
            have h1 := mul_le_mul (by linarith only [hti_bd.2.2.2, hdM] : |ti.2.2.2| ≤ 2 * B_in + (M_tay : ℤ))
              hti_bd.2.1 (abs_nonneg _) (by positivity)
            linarith only [h1, hStepBd]
          have hpIm_bd : |ti.2.2.1 * ti.2.1| < 2 ^ (E.w - 2) := by
            rw [abs_mul]
            have h1 := mul_le_mul (by linarith only [hti_bd.2.2.1, hdM] : |ti.2.2.1| ≤ 2 * B_in + (M_tay : ℤ))
              hti_bd.2.1 (abs_nonneg _) (by positivity)
            linarith only [h1, hStepBd]
          have rDen4 : υ4.reg hfDen = (d + 1) * 2 ^ F := by
            simp [υ4, υ3, υ2, υ1, υ0, hFr hfDen (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), τ5]
          have rH4 : υ4.reg fH = 2 ^ (E.w - 1) := by
            simp [υ4, υ3, υ2, υ1, υ0, hFr fH (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
              τ5, τ4, hIO.1 fH (by decide) (by decide) (by decide), hx3.rH]
          obtain ⟨cq4, q4, hcq4⟩ := sdivC_den E (by omega) hfT4 hfT3 hfDen fH υ4 (-ti.2.2.2 * ti.2.1) ((d + 1) * 2 ^ F)
            (by simp [υ4]) rDen4 (by positivity) hden_lt rH4
            (by rw [abs_lt] at hpRe_bd; linarith) (by rw [abs_lt] at hpRe_bd; linarith)
          set nRe := (-ti.2.2.2 * ti.2.1) / ((((d + 1) * 2 ^ F : ℕ) : ℤ))
          set υ5 := υ4.set hfT4 (zenc E.w nRe)
          have ei5 : ev E υ5 (.r hfI) = i := ev_r' (by simp [υ5, υ4, υ3, υ2, υ1, υ0]) (by omega)
          have q5 := den_sto_eq (E := E) (σ := υ5) (a := aHsTermRe) (i := .r hfI) (v := .r hfT4)
            (by simp [sf]) (by simp [sf]) ei5 (ev_zr (z := nRe) (by simp [υ5])) hAi
          set υ6 := υ5.setA aHsTermRe i (zenc E.w nRe)
          have q6 := den_asg_eq (E := E) (σ := υ6) (x := hfT3) (e := .bin .mul (.r hfT1) (.r hfU))
            (by simp [sf]) (ev_zmul (ev_zr (z := ti.2.2.1) (by simp [υ6, υ5, υ4, υ3, υ2, υ1]))
              (ev_zr (z := ti.2.1) (by simp [υ6, υ5, υ4, υ3]))) (zenc_lt _ _)
          set υ7 := υ6.set hfT3 (zenc E.w (ti.2.2.1 * ti.2.1))
          obtain ⟨cq7, q7, hcq7⟩ := sdivC_den E (by omega) hfT4 hfT3 hfDen fH υ7 (ti.2.2.1 * ti.2.1) ((d + 1) * 2 ^ F)
            (by simp [υ7]) (by simp [υ7, υ6, υ5, rDen4]) (by positivity) hden_lt (by simp [υ7, υ6, υ5, rH4])
            (by rw [abs_lt] at hpIm_bd; linarith) (by rw [abs_lt] at hpIm_bd; linarith)
          set nIm := (ti.2.2.1 * ti.2.1) / ((((d + 1) * 2 ^ F : ℕ) : ℤ))
          set υ8 := υ7.set hfT4 (zenc E.w nIm)
          have ei8 : ev E υ8 (.r hfI) = i := ev_r' (by simp [υ8, υ7, υ6, υ5, υ4, υ3, υ2, υ1, υ0]) (by omega)
          have q8 := den_sto_eq (E := E) (σ := υ8) (a := aHsTermIm) (i := .r hfI) (v := .r hfT4)
            (by simp [sf]) (by simp [sf]) ei8 (ev_zr (z := nIm) (by simp [υ8])) hAi
          set υ9 := υ8.setA aHsTermIm i (zenc E.w nIm)
          refine ⟨υ9, _, den_seq q0 (den_seq q1 (den_seq q2 (den_seq q3 (den_seq q4 (den_seq q5 (den_seq q6 (den_seq q7 q8))))))),
            by simp only [ecost_bin, ecost_ld, ecost_r, ecost_k, cc_zero]; omega,
            fun y h1 h2 h3 h4 h5 h6 => by simp [υ9, υ8, υ7, υ6, υ5, υ4, υ3, υ2, υ1, υ0, h1, h2, h3, h4, h5, h6, hFr y h1 h2 h3 h4 h5 h6],
            ?_,
            fun a h1 h2 => by funext p; simp [υ9, υ8, υ7, υ6, υ5, υ4, υ3, υ2, υ1, υ0, St.setA_arr, h1, h2, congrFun (hOth a h1 h2) p],
            by simp [υ9, υ8, υ7, υ6, υ5, υ4, υ3, υ2, υ1, υ0, hPos]⟩
          intro i' hi'
          have hprev := hTA i' hi'
          have hPU : υ9.arr aHsTermP i' = (cur[i']).1 ∧ υ9.arr aHsTermU i' = zenc E.w (cur[i']).2.1 :=
            ⟨by simp [υ9, υ8, υ7, υ6, υ5, υ4, υ3, υ2, υ1, υ0, St.setA_arr, hprev.1],
             by simp [υ9, υ8, υ7, υ6, υ5, υ4, υ3, υ2, υ1, υ0, St.setA_arr, hprev.2.1]⟩
          refine ⟨hPU.1, hPU.2, ?_⟩
          by_cases hii : i' = i
          · subst hii
            have hcast : ((((d + 1) * 2 ^ F : ℕ) : ℤ)) = ((d + 1 : ℕ) : ℤ) * (2 : ℤ) ^ F := by push_cast; rfl
            simp only [Nat.lt_add_one, ↓reduceIte, nufftTermStep, ← hcast]
            simp [υ9, υ8, υ7, υ6, St.setA_arr, nRe, nIm, ti]
          · by_cases hlt : i' < i
            · have hlt1 : i' < i + 1 := by omega
              simp only [hlt, ↓reduceIte] at hprev
              simp only [hlt1, ↓reduceIte]
              simp [υ9, υ8, υ7, υ6, υ5, υ4, υ3, υ2, υ1, υ0, St.setA_arr, hii, hprev.2.2]
            · have hlt1 : ¬ i' < i + 1 := by omega
              simp only [hlt, ↓reduceIte] at hprev
              simp only [hlt1, ↓reduceIte]
              simp [υ9, υ8, υ7, υ6, υ5, υ4, υ3, υ2, υ1, υ0, St.setA_arr, hii, hprev.2.2])
      rw [rR5] at pA hcA hIA
      set τ6 := τA.set hfI terms.length
      have hst_succ : stOf (d + 1) = nufftIter F κ m hm_le (stOf d) d := by
        dsimp only [stOf]; rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      refine ⟨τ6, _, den_seq pZ (den_seq pB (den_seq pF (den_seq pO (den_seq pDen pA)))), ?_,
        hd,
        hx3.of (by simp [τ6, hIA.1 fF (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), τ5, τ4, hIO.1 fF (by decide) (by decide) (by decide)])
          (by simp [τ6, hIA.1 fQ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), τ5, τ4, hIO.1 fQ (by decide) (by decide) (by decide)])
          (by simp [τ6, hIA.1 fH (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), τ5, τ4, hIO.1 fH (by decide) (by decide) (by decide)])
          (by simp [τ6, hIA.1 fL (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), τ5, τ4, hIO.1 fL (by decide) (by decide) (by decide)]),
        by simp [τ6, hIA.1 hfK (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), τ5, τ4, hIO.1 hfK (by decide) (by decide) (by decide), fF3 hfK (by simp), τ0, rKτ],
        by simp [τ6, hIA.1 hfN (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), τ5, τ4, hIO.1 hfN (by decide) (by decide) (by decide), rN3],
        by simp [τ6, hIA.1 hfM (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), τ5, τ4, hIO.1 hfM (by decide) (by decide) (by decide), rM3],
        by simp [τ6, hIA.1 hfMTay (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), τ5, τ4, hIO.1 hfMTay (by decide) (by decide) (by decide), fF3 hfMTay (by simp), τ0, rMTτ],
        by simp [τ6, hIA.1 hfR (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), rR5],
        ?_, ?_,
        fun a h1 h2 h3 h4 h5 h6 h7 h8 h9 => by
          rw [show τ6.arr a = τA.arr a from rfl, hIA.2.2.1 a h1 h2,
              show τ4.arr a = τO.arr a from rfl, hIO.2.2.1 a h7 h8 h9, hArr3_eq a h3 h4 h5 h6]
          exact hArrτ a h1 h2 h3 h4 h5 h6 h7 h8 h9,
        by simp [τ6, hIA.2.2.2]⟩
      · simp only [ecost_bin, ecost_r, ecost_k, cc_one, hPerD]; nlinarith only [hcZ, hcB, hcF, hcO, hcA]
      · intro i hi
        revert hi; rw [hst_succ]; intro hi
        simp only [nufftIter, List.length_map] at hi ⊢
        have h1 := hIA.2.1 i hi
        have hlt : i < terms.length := by rw [← hcur_len]; exact hi
        simp only [hlt, ↓reduceIte] at h1
        rw [List.getElem_map]
        exact ⟨by simpa [τ6, nufftTermStep] using h1.1, by simpa [τ6, nufftTermStep] using h1.2.1,
          by simpa [τ6] using h1.2.2.1, by simpa [τ6] using h1.2.2.2⟩
      · intro h
        rw [hst_succ]
        have h1 := hIO.2.1 h; simp only [h.isLt, ↓reduceIte] at h1
        rw [show τ6.arr aHsOutRe = τ4.arr aHsOutRe from hIA.2.2.1 aHsOutRe (by decide) (by decide),
            show τ6.arr aHsOutIm = τ4.arr aHsOutIm from hIA.2.2.1 aHsOutIm (by decide) (by decide),
            show τ6.arr aHsHPow = τ4.arr aHsHPow from hIA.2.2.1 aHsHPow (by decide) (by decide)]
        exact h1)
  rw [rMT1] at d2 hc2 hID2
  set τ3 := τ2.set hfD M_tay
  have hd : den E hsNufft1DC σ = (.ok τ3, _) := den_seq d1 d2
  refine ⟨τ3, _, hd, ?_,
    fun h => by
      have h1 := hID2.2.2.2.2.2.2.2.2.1 h
      exact ⟨by simpa [τ3, nufft1DF, stOf] using h1.1, by simpa [τ3, nufft1DF, stOf] using h1.2.1⟩,
    hID2.2.1.of (by simp [τ3]) (by simp [τ3]) (by simp [τ3]) (by simp [τ3]),
    by simp [τ3, hID2.2.2.2.1],
    fun y hy => den_frame hsNufft1DC σ _ (by rw [hd]) y hy,
    fun a h1 h2 h3 h4 h5 h6 h7 h8 h9 => by simpa [τ3] using hID2.2.2.2.2.2.2.2.2.2.1 a h1 h2 h3 h4 h5 h6 h7 h8 h9,
    by simp [τ3, hID2.2.2.2.2.2.2.2.2.2.2]⟩
  · simp only [hPerD] at hc2; nlinarith only [hc1, hc2]

end

/-! ## 4. Complete Fixed-Point Bucket Evaluator (`hsNufftBucketsC` ↔ `shiftDivF F ∘ nufftBucketsF`) -/

/-- Build `makeTermMain` into `aHsTermP/U/Re/Im[0 .. hfR - 1]`. -/
def hsBuildMainC : Cm :=
  .rep hfI hfR
    (.seq (.asg hfSg (.ld aHsSkSg (.bin .add (.r hfOff) (.r hfI))))
    (.ite (.r hfSg) (.k 2)
      (.seq (.asg hfW (.ld aHsSkW (.bin .add (.r hfOff) (.r hfI))))
      (.seq (.asg hfPh (.ld aHsSkPh (.bin .add (.r hfOff) (.r hfI))))
      (.seq (.asg hfG (.bin .rem (.bin .add (.bin .add (.bin .mul (.r hfA) (.r hfW)) (.r hfC0)) (.r hfCr)) (.r hsP)))
      (.seq (.asg hfPbin (.bin .div (.bin .mul (.r hfG) (.r hfP2K)) (.r hsP)))
      (.seq (.asg hfRem (.bin .rem (.bin .mul (.r hfG) (.r hfP2K)) (.r hsP)))
      (.seq (.asg hfT1 (.bin .mul (.bin .mul (.r hsTwopi) (.r hfM)) (.r hfRem)))
      (.seq (.asg hfDen (.bin .mul (.r hsP) (.r hfP2K)))
      (.seq (sdivC hfU hfT1 hfDen fH)
      (.seq (.asg hfAng (.bin .rem
              (.bin .add (.bin .mul (.bin .rem (.r hfPh) (.r hsQmod)) (.r hsQShift))
                (.bin .div (.bin .mul (.bin .rem (.bin .mul (.r hfB) (.r hfW)) (.r hsP)) (.r fQ)) (.r hsP)))
              (.r fQ)))
      (.seq (.asg ey (.r hfAng))
      (.seq (expC 9 10)
      (.seq (.ite (.r hfSg) (.k 1)
              (.seq (.asg hfB1 (.r ez1)) (.asg hfB2 (.r ez2)))
              (.seq (.asg hfB1 (.bin .sub (.k 0) (.r ez1))) (.asg hfB2 (.bin .sub (.k 0) (.r ez2)))))
      (.seq (.asg hmP (.r hsP))
      (.seq (.asg hmL (.r hfQ0))
      (.seq (.asg hmA (.bin .rem (.bin .mul (.r hfG) (.r hfM)) (.r hsP)))
      (.seq hsGeomSumC
      (.seq (cmulC hfB1 hfB2 hmR1 hmR2 hfM1 hfM2)
      (.seq (.sto aHsTermP (.r hfI) (.r hfPbin))
      (.seq (.sto aHsTermU (.r hfI) (.r hfU))
      (.seq (.sto aHsTermRe (.r hfI) (.r hfB1))
            (.sto aHsTermIm (.r hfI) (.r hfB2))))))))))))))))))))))
      (.seq (.sto aHsTermP (.r hfI) (.k 0))
      (.seq (.sto aHsTermU (.r hfI) (.k 0))
      (.seq (.sto aHsTermRe (.r hfI) (.k 0))
            (.sto aHsTermIm (.r hfI) (.k 0)))))))

/-- Build `makeTermRem` into `aHsTermP/U/Re/Im[0 .. hfR - 1]`. -/
def hsBuildRemC : Cm :=
  .rep hfI hfR
    (.seq (.asg hfSg (.ld aHsSkSg (.bin .add (.r hfOff) (.r hfI))))
    (.ite (.r hfSg) (.k 2)
      (.seq (.asg hfW (.ld aHsSkW (.bin .add (.r hfOff) (.r hfI))))
      (.seq (.asg hfPh (.ld aHsSkPh (.bin .add (.r hfOff) (.r hfI))))
      (.seq (.asg hfG (.bin .rem (.bin .add (.bin .add (.bin .mul (.r hfA) (.r hfW)) (.r hfC0)) (.r hfCr)) (.r hsP)))
      (.seq (.asg hfPbin (.bin .div (.bin .mul (.r hfG) (.r hfP2K)) (.r hsP)))
      (.seq (.asg hfRem (.bin .rem (.bin .mul (.r hfG) (.r hfP2K)) (.r hsP)))
      (.seq (.asg hfT1 (.bin .mul (.bin .mul (.r hsTwopi) (.r hfM)) (.r hfRem)))
      (.seq (.asg hfDen (.bin .mul (.r hsP) (.r hfP2K)))
      (.seq (sdivC hfU hfT1 hfDen fH)
      (.seq (.asg hfAng (.bin .rem
              (.bin .add (.bin .mul (.bin .rem (.r hfPh) (.r hsQmod)) (.r hsQShift))
                (.bin .div (.bin .mul (.bin .rem
                  (.bin .add (.bin .mul (.r hfB) (.r hfW))
                    (.bin .mul (.r hfG) (.bin .mul (.r hfQ0) (.r hfM)))) (.r hsP)) (.r fQ)) (.r hsP)))
              (.r fQ)))
      (.seq (.asg ey (.r hfAng))
      (.seq (expC 9 10)
      (.seq (.ite (.r hfSg) (.k 1)
              (.seq (.asg hfB1 (.r ez1)) (.asg hfB2 (.r ez2)))
              (.seq (.asg hfB1 (.bin .sub (.k 0) (.r ez1))) (.asg hfB2 (.bin .sub (.k 0) (.r ez2)))))
      (.seq (.sto aHsTermP (.r hfI) (.r hfPbin))
      (.seq (.sto aHsTermU (.r hfI) (.r hfU))
      (.seq (.sto aHsTermRe (.r hfI) (.r hfB1))
            (.sto aHsTermIm (.r hfI) (.r hfB2)))))))))))))))))
      (.seq (.sto aHsTermP (.r hfI) (.k 0))
      (.seq (.sto aHsTermU (.r hfI) (.k 0))
      (.seq (.sto aHsTermRe (.r hfI) (.k 0))
            (.sto aHsTermIm (.r hfI) (.k 0)))))))

/-- Complete Word-RAM bucket evaluator writing `shiftDivF F (nufftBucketsF ... h)` into
`aHsURe/Im[hfUBase + h]` for all `h < m`, preserving all earlier `r' < r` slices! -/
def hsNufftBucketsC : Cm :=
  .seq (.asg hfQ0 (.bin .div (.r hfKlen) (.r hfM)))
  (.seq (.asg hfR0 (.bin .rem (.r hfKlen) (.r hfM)))
  (.seq (.asg hfP2K (.bin .shl (.k 1) (.r hfK)))
  (.seq (.asg hfN (.r hfP2K))
  (.seq hsBuildMainC
  (.seq hsNufft1DC
  (.seq (.rep hfI hfM
          (.seq (.sto aHsBktRe (.r hfI) (.ld aHsOutRe (.r hfI)))
                (.sto aHsBktIm (.r hfI) (.ld aHsOutIm (.r hfI)))))
  (.seq hsBuildRemC
  (.seq hsNufft1DC
        (.rep hfI hfM
          (.seq (.asg hfT1 (.ld aHsBktRe (.r hfI)))
          (.seq (.asg hfT2 (.ld aHsBktIm (.r hfI)))
          (.seq (.ite (.r hfI) (.r hfR0)
                  (.seq (.asg hfT1 (.bin .add (.r hfT1) (.ld aHsOutRe (.r hfI))))
                        (.asg hfT2 (.bin .add (.r hfT2) (.ld aHsOutIm (.r hfI)))))
                  .skip)
          (.seq (sdivC hfT3 hfT1 fQ fH)
          (.seq (sdivC hfT4 hfT2 fQ fH)
          (.seq (.sto aHsURe (.bin .add (.r hfUBase) (.r hfI)) (.r hfT3))
                (.sto aHsUIm (.bin .add (.r hfUBase) (.r hfI)) (.r hfT4)))))))))))))))))

theorem hsBuildMainC_wfB : wfcB 2300 hsBuildMainC = true := by decide +kernel
theorem hsBuildRemC_wfB : wfcB 2300 hsBuildRemC = true := by decide +kernel
theorem hsNufftBucketsC_wfB : wfcB 2300 hsNufftBucketsC = true := by decide +kernel

section
variable (E : Env)

/-- Helper: `makeTermMain` satisfies the `hTerms` bounds of `hsNufft1DC_den` with `B_in = 8 * (q0 + 1) * 2^F`. -/
theorem makeTermMain_bounds {F κ P Q m q0 a b c0 cr : ℕ}
    (hF16 : 16 ≤ F) (h30F : 30 * F ≤ 2 ^ F) (hP : 0 < P) (hm4 : 4 * m ≤ 2 ^ κ)
    (hε : 30 * (F : ℝ) / 2 ^ F + 7 / 2 ^ F ≤ 1 / (2 * (P : ℝ))) (e : ℕ × ℕ × ℕ) :
    let t := makeTermMain F κ P Q m q0 a b c0 cr e
    t.1 < 2 ^ κ ∧ |t.2.1| ≤ 2 * (2 : ℤ) ^ F ∧
    |t.2.2.1| ≤ 8 * ((q0 : ℤ) + 1) * (2 : ℤ) ^ F ∧ |t.2.2.2| ≤ 8 * ((q0 : ℤ) + 1) * (2 : ℤ) ^ F := by
  dsimp only [makeTermMain]
  by_cases hsg : e.1 = 0 ∨ e.1 = 1
  · rw [if_pos hsg]
    set W := e.2.1; set Φ := e.2.2; set g := (a * W + c0 + cr) % P
    have hgP : g < P := Nat.mod_lt _ hP
    have hp : (g * 2 ^ κ) / P < 2 ^ κ :=
      (Nat.div_lt_iff_lt_mul hP).mpr (by simpa [Nat.mul_comm] using Nat.mul_lt_mul_of_pos_right hgP (by positivity : 0 < 2 ^ κ))
    have htp := twopiF_nonneg_and_le hF16
    have hrem : ((g * 2 ^ κ) % P : ℤ) ≤ (P : ℤ) := by exact_mod_cast (Nat.mod_lt _ hP).le
    have hden_pos : (0 : ℤ) < (P : ℤ) * (2 : ℤ) ^ κ := by positivity
    have hu_nn : 0 ≤ (twopiF F * (m : ℤ) * (((g * 2 ^ κ) % P : ℕ) : ℤ)) / ((P : ℤ) * (2 : ℤ) ^ κ) :=
      Int.ediv_nonneg (mul_nonneg (mul_nonneg htp.1 (Int.natCast_nonneg _)) (Int.natCast_nonneg _)) hden_pos.le
    have hu_le : (twopiF F * (m : ℤ) * (((g * 2 ^ κ) % P : ℕ) : ℤ)) / ((P : ℤ) * (2 : ℤ) ^ κ) ≤ 2 * (2 : ℤ) ^ F := by
      refine Int.ediv_le_of_le_mul hden_pos ?_
      have hm4Z : 4 * (m : ℤ) ≤ (2 : ℤ) ^ κ := by exact_mod_cast hm4
      calc twopiF F * (m : ℤ) * (((g * 2 ^ κ) % P : ℕ) : ℤ)
          ≤ (8 * (2 : ℤ) ^ F) * (m : ℤ) * (P : ℤ) :=
            mul_le_mul (mul_le_mul_of_nonneg_right htp.2 (Int.natCast_nonneg m)) hrem (Int.natCast_nonneg _) (by positivity)
        _ = (P : ℤ) * (4 * (m : ℤ)) * (2 * (2 : ℤ) ^ F) := by ring
        _ ≤ (P : ℤ) * (2 : ℤ) ^ κ * (2 * (2 : ℤ) ^ F) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm4Z (Int.natCast_nonneg P)) (by positivity)
        _ = (2 * (2 : ℤ) ^ F) * ((P : ℤ) * (2 : ℤ) ^ κ) := by ring
    -- Bound `geomSumF` via `geomSumF_err` + `geomSum_norm_le`
    set gs := geomSumF F F P q0 ((g * m) % P)
    have hgs_err := geomSumF_err F F P q0 ((g * m) % P) (by omega) h30F hP hε
    have hgs_norm : ‖toC F gs‖ ≤ 2 * (q0 : ℝ) + 3 := by
      have h1 := norm_add_le (toC F gs - geomSum q0 ((((g * m) % P : ℕ) : ℝ) / P)) (geomSum q0 ((((g * m) % P : ℕ) : ℝ) / P))
      rw [sub_add_cancel] at h1
      have h2 := geomSum_norm_le q0 ((((g * m) % P : ℕ) : ℝ) / P)
      have hP0 : (0 : ℝ) < P := by exact_mod_cast hP
      have h3 : (2 * (q0 : ℝ) + 4) * (P : ℝ) * (30 * (F : ℝ) / 2 ^ F + 7 / 2 ^ F) ≤ (q0 : ℝ) + 2 := by
        have hm := mul_le_mul_of_nonneg_left hε (by positivity : 0 ≤ (2 * (q0 : ℝ) + 4) * (P : ℝ))
        have heq : (2 * (q0 : ℝ) + 4) * (P : ℝ) * (1 / (2 * (P : ℝ))) = (q0 : ℝ) + 2 := by field_simp [hP0.ne']; ring
        linarith only [hm, heq]
      have h6 : (6 : ℝ) / 2 ^ F ≤ 1 := by
        rw [div_le_one (by positivity)]
        have : (2 : ℝ) ^ 16 ≤ (2 : ℝ) ^ F := pow_le_pow_right₀ (by norm_num) hF16
        linarith only [this, show (6 : ℝ) ≤ (2 : ℝ) ^ 16 by norm_num]
      linarith only [h1, hgs_err, h2, h3, h6]
    have h2F : (0 : ℝ) < 2 ^ F := by positivity
    have hgs_re : |gs.1| ≤ (2 * (q0 : ℤ) + 3) * (2 : ℤ) ^ F := by
      have h1 := (Complex.abs_re_le_norm (toC F gs)).trans hgs_norm
      simp only [toC, abs_div, abs_of_pos h2F] at h1
      have h2 := (div_le_iff₀ h2F).mp h1
      have h3 : (|gs.1| : ℝ) ≤ (((2 * (q0 : ℤ) + 3) * (2 : ℤ) ^ F : ℤ) : ℝ) := by
        have hc : (|gs.1| : ℝ) = |(gs.1 : ℝ)| := by exact_mod_cast rfl
        push_cast; linarith only [h2, hc]
      exact_mod_cast h3
    have hgs_im : |gs.2| ≤ (2 * (q0 : ℤ) + 3) * (2 : ℤ) ^ F := by
      have h1 := (Complex.abs_im_le_norm (toC F gs)).trans hgs_norm
      simp only [toC, abs_div, abs_of_pos h2F] at h1
      have h2 := (div_le_iff₀ h2F).mp h1
      have h3 : (|gs.2| : ℝ) ≤ (((2 * (q0 : ℤ) + 3) * (2 : ℤ) ^ F : ℤ) : ℝ) := by
        have hc : (|gs.2| : ℝ) = |(gs.2 : ℝ)| := by exact_mod_cast rfl
        push_cast; linarith only [h2, hc]
      exact_mod_cast h3
    set α0 := expA F F (((Φ % Q) * (2 ^ F / Q) + ((b * W) % P) * 2 ^ F / P) % 2 ^ F)
    set α : ℤ × ℤ := if e.1 = 0 then α0 else (-α0.1, -α0.2)
    set θ : ℝ := ((((Φ % Q) * (2 ^ F / Q) + ((b * W) % P) * 2 ^ F / P) % 2 ^ F : ℕ) : ℝ) / 2 ^ F
    have hα_err := expA_err F (by omega) F (((Φ % Q) * (2 ^ F / Q) + ((b * W) % P) * 2 ^ F / P) % 2 ^ F) h30F
    have hα_norm : ‖toC F α‖ ≤ 3 / 2 := by
      have h0 : ‖toC F α0‖ ≤ 3 / 2 := by
        have h1 := norm_add_le (toC F α0 - cis1 θ) (cis1 θ)
        rw [sub_add_cancel, norm_cis1] at h1
        have h30 : 30 * (F : ℝ) / 2 ^ F ≤ 1 / 2 := by
          have : 30 * (F : ℝ) / 2 ^ F ≤ 1 / (2 * (P : ℝ)) := by linarith only [hε, show (0 : ℝ) ≤ 7 / 2 ^ F by positivity]
          have hP1 : (1 : ℝ) ≤ P := by exact_mod_cast hP
          have h2 : 1 / (2 * (P : ℝ)) ≤ 1 / 2 := by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
          linarith only [this, h2]
        linarith only [h1, hα_err, h30]
      dsimp only [α]; split_ifs
      · exact h0
      · have hneg : toC F (-α0.1, -α0.2) = -toC F α0 := by apply Complex.ext <;> simp [toC, neg_div]
        rw [hneg, norm_neg]; exact h0
    have hcm := cmulF_err F α gs
    have hβ_norm : ‖toC F (cmulF F α gs)‖ ≤ 8 * ((q0 : ℝ) + 1) := by
      have h1 := norm_add_le (toC F (cmulF F α gs) - toC F α * toC F gs) (toC F α * toC F gs)
      rw [sub_add_cancel, norm_mul] at h1
      have h2 := mul_le_mul hα_norm hgs_norm (norm_nonneg _) (by norm_num)
      have h3 : (2 : ℝ) / 2 ^ F ≤ 1 := by
        rw [div_le_one h2F]
        have : (2 : ℝ) ^ 16 ≤ (2 : ℝ) ^ F := pow_le_pow_right₀ (by norm_num) hF16
        linarith only [this, show (2 : ℝ) ≤ (2 : ℝ) ^ 16 by norm_num]
      linarith only [h1, hcm, h2, h3, show (0 : ℝ) ≤ (q0 : ℝ) by positivity]
    have hβ_re : |(cmulF F α gs).1| ≤ 8 * ((q0 : ℤ) + 1) * (2 : ℤ) ^ F := by
      have h1 := (Complex.abs_re_le_norm (toC F (cmulF F α gs))).trans hβ_norm
      simp only [toC, abs_div, abs_of_pos h2F] at h1
      have h2 := (div_le_iff₀ h2F).mp h1
      have h3 : (|(cmulF F α gs).1| : ℝ) ≤ ((8 * ((q0 : ℤ) + 1) * (2 : ℤ) ^ F : ℤ) : ℝ) := by
        have hc : (|(cmulF F α gs).1| : ℝ) = |((cmulF F α gs).1 : ℝ)| := by exact_mod_cast rfl
        push_cast; linarith only [h2, hc]
      exact_mod_cast h3
    have hβ_im : |(cmulF F α gs).2| ≤ 8 * ((q0 : ℤ) + 1) * (2 : ℤ) ^ F := by
      have h1 := (Complex.abs_im_le_norm (toC F (cmulF F α gs))).trans hβ_norm
      simp only [toC, abs_div, abs_of_pos h2F] at h1
      have h2 := (div_le_iff₀ h2F).mp h1
      have h3 : (|(cmulF F α gs).2| : ℝ) ≤ ((8 * ((q0 : ℤ) + 1) * (2 : ℤ) ^ F : ℤ) : ℝ) := by
        have hc : (|(cmulF F α gs).2| : ℝ) = |((cmulF F α gs).2 : ℝ)| := by exact_mod_cast rfl
        push_cast; linarith only [h2, hc]
      exact_mod_cast h3
    exact ⟨hp, by rw [abs_of_nonneg hu_nn]; exact hu_le, hβ_re, hβ_im⟩
  · rw [if_neg hsg]
    refine ⟨by positivity, by simp only [abs_zero]; positivity, by simp only [abs_zero]; positivity, by simp only [abs_zero]; positivity⟩

/-- Helper: `makeTermRem` satisfies the `hTerms` bounds with `B_in = 2^(F + 1)`. -/
theorem makeTermRem_bounds {F κ P Q m q0 a b c0 cr : ℕ}
    (hF16 : 16 ≤ F) (h30F : 30 * F ≤ 2 ^ F) (hP : 0 < P) (hm4 : 4 * m ≤ 2 ^ κ) (e : ℕ × ℕ × ℕ) :
    let t := makeTermRem F κ P Q m q0 a b c0 cr e
    t.1 < 2 ^ κ ∧ |t.2.1| ≤ 2 * (2 : ℤ) ^ F ∧
    |t.2.2.1| ≤ 2 ^ (F + 1) ∧ |t.2.2.2| ≤ 2 ^ (F + 1) := by
  dsimp only [makeTermRem]
  by_cases hsg : e.1 = 0 ∨ e.1 = 1
  · rw [if_pos hsg]
    set W := e.2.1; set Φ := e.2.2; set g := (a * W + c0 + cr) % P
    have hgP : g < P := Nat.mod_lt _ hP
    have hp : (g * 2 ^ κ) / P < 2 ^ κ :=
      (Nat.div_lt_iff_lt_mul hP).mpr (by simpa [Nat.mul_comm] using Nat.mul_lt_mul_of_pos_right hgP (by positivity : 0 < 2 ^ κ))
    have htp := twopiF_nonneg_and_le hF16
    have hrem : ((g * 2 ^ κ) % P : ℤ) ≤ (P : ℤ) := by exact_mod_cast (Nat.mod_lt _ hP).le
    have hden_pos : (0 : ℤ) < (P : ℤ) * (2 : ℤ) ^ κ := by positivity
    have hu_nn : 0 ≤ (twopiF F * (m : ℤ) * (((g * 2 ^ κ) % P : ℕ) : ℤ)) / ((P : ℤ) * (2 : ℤ) ^ κ) :=
      Int.ediv_nonneg (mul_nonneg (mul_nonneg htp.1 (Int.natCast_nonneg _)) (Int.natCast_nonneg _)) hden_pos.le
    have hu_le : (twopiF F * (m : ℤ) * (((g * 2 ^ κ) % P : ℕ) : ℤ)) / ((P : ℤ) * (2 : ℤ) ^ κ) ≤ 2 * (2 : ℤ) ^ F := by
      refine Int.ediv_le_of_le_mul hden_pos ?_
      have hm4Z : 4 * (m : ℤ) ≤ (2 : ℤ) ^ κ := by exact_mod_cast hm4
      calc twopiF F * (m : ℤ) * (((g * 2 ^ κ) % P : ℕ) : ℤ)
          ≤ (8 * (2 : ℤ) ^ F) * (m : ℤ) * (P : ℤ) :=
            mul_le_mul (mul_le_mul_of_nonneg_right htp.2 (Int.natCast_nonneg m)) hrem (Int.natCast_nonneg _) (by positivity)
        _ = (P : ℤ) * (4 * (m : ℤ)) * (2 * (2 : ℤ) ^ F) := by ring
        _ ≤ (P : ℤ) * (2 : ℤ) ^ κ * (2 * (2 : ℤ) ^ F) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm4Z (Int.natCast_nonneg P)) (by positivity)
        _ = (2 * (2 : ℤ) ^ F) * ((P : ℤ) * (2 : ℤ) ^ κ) := by ring
    have hbd := expA_bd F (by omega) F (((Φ % Q) * (2 ^ F / Q) + ((b * W + g * (q0 * m)) % P) * 2 ^ F / P) % 2 ^ F) h30F
    refine ⟨hp, by rw [abs_of_nonneg hu_nn]; exact hu_le, ?_, ?_⟩
    · dsimp only; split_ifs <;> simp [hbd.1]
    · dsimp only; split_ifs <;> simp [hbd.2]
  · rw [if_neg hsg]
    refine ⟨by positivity, by simp only [abs_zero]; positivity, by simp only [abs_zero]; positivity, by simp only [abs_zero]; positivity⟩

set_option maxHeartbeats 1000000 in
theorem hsBuildMainC_den (σ : St) (F κ P Q m q0 a b c0 cr off : ℕ) (sk : List (ℕ × ℕ × ℕ))
    (hx : FixH E σ F F) (hT : TabP E 9 10 F F σ)
    (hF16 : 16 ≤ F) (hP : 0 < P) (hQ : 0 < Q) (hQdiv : Q ∣ 2 ^ F) (hm4 : 4 * m ≤ 2 ^ κ)
    (hε : 30 * (F : ℝ) / 2 ^ F + 7 / 2 ^ F ≤ 1 / (2 * (P : ℝ)))
    (hAF : E.A * (F + 2) ≤ 2 ^ (E.w - 1))
    (hASk : E.A * (off + sk.length + 1) ≤ 2 ^ (E.w - 1))
    (hAR : E.A * (sk.length + 1) ≤ 2 ^ (E.w - 1))
    (hPP : P * P + P + cr < 2 ^ E.w) (hP2κ : P * 2 ^ κ < 2 ^ (E.w - 2))
    (h2PF : 2 * P * 2 ^ F < 2 ^ E.w) (hQ0P : q0 * P < 2 ^ E.w) (hQ0F : q0 * 2 ^ F < 2 ^ E.w)
    (hQ2 : 2 ^ F < 2 ^ (E.w - 2)) (hF2 : 2 ^ (2 * F + 4) < 2 ^ (E.w - 2))
    (hLPW : (2 * (P : ℤ) + 1) * (2 : ℤ) ^ (2 * F + 2) < 2 ^ (E.w - 2))
    (hUProd : 8 * (2 : ℤ) ^ F * (m : ℤ) * (P : ℤ) < 2 ^ (E.w - 2))
    (hCmulBd : 2 * (2 ^ (F + 1) * ((2 * (q0 : ℤ) + 3) * 2 ^ F)) < 2 ^ (E.w - 2))
    (hOffR : off + sk.length < 2 ^ E.w) (hcrw : cr < 2 ^ E.w)
    (haP : a < P) (hbP : b < P) (hc0P : c0 < P)
    (hSkBd : ∀ e ∈ sk, e.1 < 2 ^ E.w ∧ e.2.1 < P ∧ e.2.2 < Q)
    (rP : σ.reg hsP = P) (rQ : σ.reg hsQmod = Q) (rQSh : σ.reg hsQShift = 2 ^ F / Q)
    (rTwoPi : σ.reg hsTwopi = zenc E.w (twopiF F))
    (rOff : σ.reg hfOff = off) (rR : σ.reg hfR = sk.length)
    (rM : σ.reg hfM = m) (rQ0 : σ.reg hfQ0 = q0) (rP2K : σ.reg hfP2K = 2 ^ κ)
    (rA : σ.reg hfA = a) (rB : σ.reg hfB = b) (rC0 : σ.reg hfC0 = c0) (rCr : σ.reg hfCr = cr)
    (hSkArr : ∀ (i : ℕ) (hi : i < sk.length),
      σ.arr aHsSkSg (off + i) = (sk[i]).1 ∧ σ.arr aHsSkW (off + i) = (sk[i]).2.1 ∧
      σ.arr aHsSkPh (off + i) = (sk[i]).2.2) :
    ∃ τ c, den E hsBuildMainC σ = (.ok τ, c) ∧ c ≤ sk.length * (450 * F + 500) + 10 ∧
      (∀ (i : ℕ) (hi : i < sk.length),
        let t := makeTermMain F κ P Q m q0 a b c0 cr sk[i]
        τ.arr aHsTermP i = t.1 ∧ τ.arr aHsTermU i = zenc E.w t.2.1 ∧
        τ.arr aHsTermRe i = zenc E.w t.2.2.1 ∧ τ.arr aHsTermIm i = zenc E.w t.2.2.2) ∧
      FixH E τ F F ∧
      (∀ y, y ∉ wr hsBuildMainC → τ.reg y = σ.reg y) ∧
      (∀ ar, ar ≠ aHsTermP → ar ≠ aHsTermU → ar ≠ aHsTermRe → ar ≠ aHsTermIm → τ.arr ar = σ.arr ar) ∧
      τ.pos = σ.pos := by
  have hw := hx.hw
  have hF8 := hx.hF
  have h1w : 1 < 2 ^ E.w := Nat.one_lt_two_pow (by omega)
  have h2w : 2 < 2 ^ E.w := lt_of_lt_of_le (by norm_num : 2 < 2 ^ 2) (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hQlt : 2 ^ F < 2 ^ E.w := Nat.pow_lt_pow_right (by norm_num) (by omega)
  have hPw : P < 2 ^ E.w := by nlinarith [Nat.one_le_two_pow (n := F)]
  have h2κw : 2 ^ κ < 2 ^ E.w := by
    have h1 : 2 ^ κ ≤ P * 2 ^ κ := Nat.le_mul_of_pos_left _ hP
    have h2 : 2 ^ (E.w - 2) < 2 ^ E.w := Nat.pow_lt_pow_right (by norm_num) (by omega)
    omega
  have hmw : m < 2 ^ E.w := by omega
  have hQw : Q < 2 ^ E.w := lt_of_le_of_lt (Nat.le_of_dvd (by positivity) hQdiv) hQlt
  have hQShw : 2 ^ F / Q < 2 ^ E.w := lt_of_le_of_lt (Nat.div_le_self _ _) hQlt
  have hRw : sk.length < 2 ^ E.w := by omega
  have hQ0w : q0 < 2 ^ E.w := by nlinarith [Nat.one_le_two_pow (n := F)]
  have hP2κw : P * 2 ^ κ < 2 ^ E.w := lt_trans hP2κ (Nat.pow_lt_pow_right (by norm_num) (by omega))
  let tMain : Cm :=
    .seq (.asg hfW (.ld aHsSkW (.bin .add (.r hfOff) (.r hfI))))
    (.seq (.asg hfPh (.ld aHsSkPh (.bin .add (.r hfOff) (.r hfI))))
    (.seq (.asg hfG (.bin .rem (.bin .add (.bin .add (.bin .mul (.r hfA) (.r hfW)) (.r hfC0)) (.r hfCr)) (.r hsP)))
    (.seq (.asg hfPbin (.bin .div (.bin .mul (.r hfG) (.r hfP2K)) (.r hsP)))
    (.seq (.asg hfRem (.bin .rem (.bin .mul (.r hfG) (.r hfP2K)) (.r hsP)))
    (.seq (.asg hfT1 (.bin .mul (.bin .mul (.r hsTwopi) (.r hfM)) (.r hfRem)))
    (.seq (.asg hfDen (.bin .mul (.r hsP) (.r hfP2K)))
    (.seq (sdivC hfU hfT1 hfDen fH)
    (.seq (.asg hfAng (.bin .rem
            (.bin .add (.bin .mul (.bin .rem (.r hfPh) (.r hsQmod)) (.r hsQShift))
              (.bin .div (.bin .mul (.bin .rem (.bin .mul (.r hfB) (.r hfW)) (.r hsP)) (.r fQ)) (.r hsP)))
            (.r fQ)))
    (.seq (.asg ey (.r hfAng))
    (.seq (expC 9 10)
    (.seq (.ite (.r hfSg) (.k 1)
            (.seq (.asg hfB1 (.r ez1)) (.asg hfB2 (.r ez2)))
            (.seq (.asg hfB1 (.bin .sub (.k 0) (.r ez1))) (.asg hfB2 (.bin .sub (.k 0) (.r ez2)))))
    (.seq (.asg hmP (.r hsP))
    (.seq (.asg hmL (.r hfQ0))
    (.seq (.asg hmA (.bin .rem (.bin .mul (.r hfG) (.r hfM)) (.r hsP)))
    (.seq hsGeomSumC
    (.seq (cmulC hfB1 hfB2 hmR1 hmR2 hfM1 hfM2)
    (.seq (.sto aHsTermP (.r hfI) (.r hfPbin))
    (.seq (.sto aHsTermU (.r hfI) (.r hfU))
    (.seq (.sto aHsTermRe (.r hfI) (.r hfB1))
          (.sto aHsTermIm (.r hfI) (.r hfB2)))))))))))))))))))))
  let tZero : Cm :=
    .seq (.sto aHsTermP (.r hfI) (.k 0))
    (.seq (.sto aHsTermU (.r hfI) (.k 0))
    (.seq (.sto aHsTermRe (.r hfI) (.k 0))
          (.sto aHsTermIm (.r hfI) (.k 0))))
  let body : Cm :=
    .seq (.asg hfSg (.ld aHsSkSg (.bin .add (.r hfOff) (.r hfI))))
      (.ite (.r hfSg) (.k 2) tMain tZero)
  let IM : ℕ → St → Prop := fun j τ =>
    FixH E τ F F ∧ τ.reg hsP = P ∧ τ.reg hsQmod = Q ∧ τ.reg hsQShift = 2 ^ F / Q ∧
    τ.reg hsTwopi = zenc E.w (twopiF F) ∧ τ.reg hfOff = off ∧ τ.reg hfR = sk.length ∧
    τ.reg hfM = m ∧ τ.reg hfQ0 = q0 ∧ τ.reg hfP2K = 2 ^ κ ∧
    τ.reg hfA = a ∧ τ.reg hfB = b ∧ τ.reg hfC0 = c0 ∧ τ.reg hfCr = cr ∧
    (∀ (i : ℕ) (hi : i < sk.length), i < j →
      let t := makeTermMain F κ P Q m q0 a b c0 cr sk[i]
      τ.arr aHsTermP i = t.1 ∧ τ.arr aHsTermU i = zenc E.w t.2.1 ∧
      τ.arr aHsTermRe i = zenc E.w t.2.2.1 ∧ τ.arr aHsTermIm i = zenc E.w t.2.2.2) ∧
    (∀ ar, ar ≠ aHsTermP → ar ≠ aHsTermU → ar ≠ aHsTermRe → ar ≠ aHsTermIm → τ.arr ar = σ.arr ar) ∧
    τ.pos = σ.pos
  have hIM0 : IM 0 σ := ⟨hx, rP, rQ, rQSh, rTwoPi, rOff, rR, rM, rQ0, rP2K, rA, rB, rC0, rCr,
    fun _ _ h => absurd h (Nat.not_lt_zero _), fun _ _ _ _ _ => rfl, rfl⟩
  obtain ⟨τ1, c1, d1, hc1, hIM1⟩ := rep_inv (E := E) (s := body) (c := hfI) (n := hfR) (σ := σ)
    (by rw [rR]; exact hRw) (450 * F + 495) IM hIM0 (by
      intro i hi τ ⟨hxτ, rPτ, rQτ, rQShτ, rTPτ, rOffτ, rRτ, rMτ, rQ0τ, rP2Kτ, rAτ, rBτ, rC0τ, rCrτ, hPrev, hArrτ, hPosτ⟩
      rw [rR] at hi
      set τ0 := τ.set hfI i
      have hAi : E.A * (i + 1) ≤ 2 ^ (E.w - 1) := le_trans (Nat.mul_le_mul_left _ (by omega)) hAR
      have hAoff : E.A * (off + i + 1) ≤ 2 ^ (E.w - 1) := le_trans (Nat.mul_le_mul_left _ (by omega)) hASk
      have eOffI : ev E τ0 (.bin .add (.r hfOff) (.r hfI)) = off + i :=
        ev_add (ev_r' (by simp [τ0, rOffτ]) (by omega)) (ev_r' (by simp [τ0]) (by omega)) (by omega)
      set e := sk[i]
      have he_bd := hSkBd e (List.getElem_mem hi)
      have he_arr := hSkArr i hi
      have hSgArr : τ0.arr aHsSkSg (off + i) = e.1 := by
        rw [show τ0.arr = τ.arr from rfl, hArrτ aHsSkSg (by decide) (by decide) (by decide) (by decide)]; exact he_arr.1
      have s0 := den_asg_eq (E := E) (σ := τ0) (x := hfSg) (e := .ld aHsSkSg (.bin .add (.r hfOff) (.r hfI)))
        (by simp [sf, eOffI, hAoff]) (by rw [ev_ld eOffI, hSgArr]) he_bd.1
      set τ1 := τ0.set hfSg e.1
      by_cases hsg : e.1 < 2
      · -- Active sketch entry `e.1 = 0 ∨ e.1 = 1`
        have hsg_or : e.1 = 0 ∨ e.1 = 1 := by omega
        have eOffI1 : ev E τ1 (.bin .add (.r hfOff) (.r hfI)) = off + i :=
          ev_add (ev_r' (by simp [τ1, τ0, rOffτ]) (by omega)) (ev_r' (by simp [τ1, τ0]) (by omega)) (by omega)
        have hWArr : τ1.arr aHsSkW (off + i) = e.2.1 := by
          rw [show τ1.arr = τ.arr from rfl, hArrτ aHsSkW (by decide) (by decide) (by decide) (by decide)]; exact he_arr.2.1
        have hPhArr : τ1.arr aHsSkPh (off + i) = e.2.2 := by
          rw [show τ1.arr = τ.arr from rfl, hArrτ aHsSkPh (by decide) (by decide) (by decide) (by decide)]; exact he_arr.2.2
        have s1 := den_asg_eq (E := E) (σ := τ1) (x := hfW) (e := .ld aHsSkW (.bin .add (.r hfOff) (.r hfI)))
          (by simp [sf, eOffI1, hAoff]) (by rw [ev_ld eOffI1, hWArr]) (by omega)
        set τ2 := τ1.set hfW e.2.1
        have eOffI2 : ev E τ2 (.bin .add (.r hfOff) (.r hfI)) = off + i :=
          ev_add (ev_r' (by simp [τ2, τ1, τ0, rOffτ]) (by omega)) (ev_r' (by simp [τ2, τ1, τ0]) (by omega)) (by omega)
        have s2 := den_asg_eq (E := E) (σ := τ2) (x := hfPh) (e := .ld aHsSkPh (.bin .add (.r hfOff) (.r hfI)))
          (by simp [sf, eOffI2, hAoff])
          (show ev E τ2 (.ld aHsSkPh (.bin .add (.r hfOff) (.r hfI))) = e.2.2 by
            rw [ev_ld eOffI2, show τ2.arr = τ1.arr from rfl, hPhArr]) (by omega)
        set τ3 := τ2.set hfPh e.2.2
        set g := (a * e.2.1 + c0 + cr) % P
        have haw_lt : a * e.2.1 < P * P := Nat.mul_lt_mul'' haP he_bd.2.1
        have eG : ev E τ3 (.bin .rem (.bin .add (.bin .add (.bin .mul (.r hfA) (.r hfW)) (.r hfC0)) (.r hfCr)) (.r hsP)) = g :=
          ev_rem (ev_add (ev_add (ev_mul (ev_r' (by simp [τ3, τ2, τ1, τ0, rAτ]) (by omega))
            (ev_r' (by simp [τ3, τ2]) (by omega)) (by omega))
            (ev_r' (by simp [τ3, τ2, τ1, τ0, rC0τ]) (by omega)) (by omega))
            (ev_r' (by simp [τ3, τ2, τ1, τ0, rCrτ]) hcrw) (by omega))
            (ev_r' (by simp [τ3, τ2, τ1, τ0, rPτ]) hPw)
        have hgP : g < P := Nat.mod_lt _ hP
        have s3 := den_asg_eq (E := E) (σ := τ3) (x := hfG) (by simp [sf]) eG (by omega)
        set τ4 := τ3.set hfG g
        have hg2κ : g * 2 ^ κ < 2 ^ E.w := lt_of_le_of_lt (Nat.mul_le_mul_right _ hgP.le) hP2κw
        set pbin := (g * 2 ^ κ) / P
        set rem := (g * 2 ^ κ) % P
        have hpbin_lt : pbin < 2 ^ κ :=
          (Nat.div_lt_iff_lt_mul hP).mpr (by simpa [Nat.mul_comm] using Nat.mul_lt_mul_of_pos_right hgP (by positivity : 0 < 2 ^ κ))
        have s4 := den_asg_eq (E := E) (σ := τ4) (x := hfPbin) (e := .bin .div (.bin .mul (.r hfG) (.r hfP2K)) (.r hsP)) (by simp [sf])
          (ev_div (ev_mul (ev_r' (by simp [τ4]) (by omega)) (ev_r' (by simp [τ4, τ3, τ2, τ1, τ0, rP2Kτ]) h2κw) hg2κ)
            (ev_r' (by simp [τ4, τ3, τ2, τ1, τ0, rPτ]) hPw)) (by omega)
        set τ5 := τ4.set hfPbin pbin
        have s5 := den_asg_eq (E := E) (σ := τ5) (x := hfRem) (e := .bin .rem (.bin .mul (.r hfG) (.r hfP2K)) (.r hsP)) (by simp [sf])
          (ev_rem (ev_mul (ev_r' (by simp [τ5, τ4]) (by omega)) (ev_r' (by simp [τ5, τ4, τ3, τ2, τ1, τ0, rP2Kτ]) h2κw) hg2κ)
            (ev_r' (by simp [τ5, τ4, τ3, τ2, τ1, τ0, rPτ]) hPw)) (by have := Nat.mod_lt (g * 2 ^ κ) hP; omega)
        set τ6 := τ5.set hfRem rem
        -- Compute `uF` via `sdivC`
        have eMz : ev E τ6 (.r hfM) = zenc E.w (m : ℤ) := by
          rw [ev_r' (by simp [τ6, τ5, τ4, τ3, τ2, τ1, τ0, rMτ]) hmw, zenc_natCast E.w m hmw]
        have eRemz : ev E τ6 (.r hfRem) = zenc E.w (rem : ℤ) := by
          have hrl : rem < 2 ^ E.w := by have := Nat.mod_lt (g * 2 ^ κ) hP; omega
          rw [ev_r' (by simp [τ6]) hrl, zenc_natCast E.w rem hrl]
        have eT1 : ev E τ6 (.bin .mul (.bin .mul (.r hsTwopi) (.r hfM)) (.r hfRem)) =
            zenc E.w (twopiF F * (m : ℤ) * (rem : ℤ)) :=
          ev_zmul (ev_zmul (ev_zr (z := twopiF F) (by simp [τ6, τ5, τ4, τ3, τ2, τ1, τ0, rTPτ])) eMz) eRemz
        have s6 := den_asg_eq (E := E) (σ := τ6) (x := hfT1) (by simp [sf]) eT1 (zenc_lt _ _)
        set τ7 := τ6.set hfT1 (zenc E.w (twopiF F * (m : ℤ) * (rem : ℤ)))
        have s7 := den_asg_eq (E := E) (σ := τ7) (x := hfDen) (e := .bin .mul (.r hsP) (.r hfP2K)) (by simp [sf])
          (ev_mul (ev_r' (by simp [τ7, τ6, τ5, τ4, τ3, τ2, τ1, τ0, rPτ]) hPw)
            (ev_r' (by simp [τ7, τ6, τ5, τ4, τ3, τ2, τ1, τ0, rP2Kτ]) h2κw) hP2κw) hP2κw
        set τ8 := τ7.set hfDen (P * 2 ^ κ)
        have htp := twopiF_nonneg_and_le hF16
        have hu_prod_bd : |twopiF F * (m : ℤ) * (rem : ℤ)| < 2 ^ (E.w - 2) := by
          rw [abs_of_nonneg (mul_nonneg (mul_nonneg htp.1 (Int.natCast_nonneg m)) (Int.natCast_nonneg rem))]
          have hrP : (rem : ℤ) ≤ (P : ℤ) := by exact_mod_cast (Nat.mod_lt _ hP).le
          have h1 := mul_le_mul (mul_le_mul_of_nonneg_right htp.2 (Int.natCast_nonneg m)) hrP (Int.natCast_nonneg rem) (by positivity)
          linarith only [h1, hUProd]
        obtain ⟨cs8, s8, hcs8⟩ := sdivC_den E (by omega) hfU hfT1 hfDen fH τ8
          (twopiF F * (m : ℤ) * (rem : ℤ)) (P * 2 ^ κ)
          (by simp [τ8, τ7]) (by simp [τ8]) (by positivity) hP2κ
          (by simp [τ8, τ7, τ6, τ5, τ4, τ3, τ2, τ1, τ0, hxτ.rH])
          (by rw [abs_lt] at hu_prod_bd; linarith only [hu_prod_bd.1])
          (by rw [abs_lt] at hu_prod_bd; linarith only [hu_prod_bd.2])
        set uF : ℤ := (twopiF F * (m : ℤ) * (rem : ℤ)) / ((P : ℤ) * (2 : ℤ) ^ κ)
        have hcastDen : ((P * 2 ^ κ : ℕ) : ℤ) = (P : ℤ) * (2 : ℤ) ^ κ := by push_cast; rfl
        rw [hcastDen] at s8
        set τ9 := τ8.set hfU (zenc E.w uF)
        -- Compute `ang` and call `expC 9 10`
        set ang := ((e.2.2 % Q) * (2 ^ F / Q) + ((b * e.2.1) % P) * 2 ^ F / P) % 2 ^ F
        have hbw_lt : b * e.2.1 < 2 ^ E.w := lt_trans (Nat.mul_lt_mul'' hbP he_bd.2.1) (by omega)
        have hbwF_lt : ((b * e.2.1) % P) * 2 ^ F < 2 ^ E.w := by
          have h1 : ((b * e.2.1) % P) * 2 ^ F ≤ P * 2 ^ F :=
            Nat.mul_le_mul_right _ (Nat.mod_lt _ hP).le
          have h2 : P * 2 ^ F ≤ 2 * P * 2 ^ F := Nat.mul_le_mul_right _ (by omega)
          omega
        have hQpart : (e.2.2 % Q) * (2 ^ F / Q) ≤ 2 ^ F := by
          calc (e.2.2 % Q) * (2 ^ F / Q) ≤ Q * (2 ^ F / Q) := Nat.mul_le_mul_right _ (Nat.mod_lt _ hQ).le
            _ = 2 ^ F := Nat.mul_div_cancel' hQdiv
        have hPpart : ((b * e.2.1) % P) * 2 ^ F / P ≤ 2 ^ F :=
          Nat.div_le_of_le_mul (Nat.mul_le_mul_right _ (Nat.mod_lt _ hP).le)
        have h2QF : 2 * 2 ^ F < 2 ^ E.w := by
          have h1 : 2 * 2 ^ F ≤ 2 * P * 2 ^ F := Nat.mul_le_mul_right _ (by omega)
          omega
        have rPh9 : τ9.reg hfPh = e.2.2 := by simp [τ9, τ8, τ7, τ6, τ5, τ4, τ3]
        have rQ9 : τ9.reg hsQmod = Q := by simp [τ9, τ8, τ7, τ6, τ5, τ4, τ3, τ2, τ1, τ0, rQτ]
        have rQSh9 : τ9.reg hsQShift = 2 ^ F / Q := by simp [τ9, τ8, τ7, τ6, τ5, τ4, τ3, τ2, τ1, τ0, rQShτ]
        have rB9 : τ9.reg hfB = b := by simp [τ9, τ8, τ7, τ6, τ5, τ4, τ3, τ2, τ1, τ0, rBτ]
        have rW9 : τ9.reg hfW = e.2.1 := by simp [τ9, τ8, τ7, τ6, τ5, τ4, τ3, τ2]
        have rP9 : τ9.reg hsP = P := by simp [τ9, τ8, τ7, τ6, τ5, τ4, τ3, τ2, τ1, τ0, rPτ]
        have rfQ9 : τ9.reg fQ = 2 ^ F := by simp [τ9, τ8, τ7, τ6, τ5, τ4, τ3, τ2, τ1, τ0, hxτ.rQ]
        have eAng : ev E τ9 (.bin .rem
            (.bin .add (.bin .mul (.bin .rem (.r hfPh) (.r hsQmod)) (.r hsQShift))
              (.bin .div (.bin .mul (.bin .rem (.bin .mul (.r hfB) (.r hfW)) (.r hsP)) (.r fQ)) (.r hsP)))
            (.r fQ)) = ang :=
          ev_rem (ev_add (ev_mul (ev_rem (ev_r' rPh9 (by omega)) (ev_r' rQ9 hQw)) (ev_r' rQSh9 hQShw) (by omega))
            (ev_div (ev_mul (ev_rem (ev_mul (ev_r' rB9 (by omega)) (ev_r' rW9 (by omega)) hbw_lt) (ev_r' rP9 hPw))
              (ev_r' rfQ9 hQlt) hbwF_lt) (ev_r' rP9 hPw)) (by omega)) (ev_r' rfQ9 hQlt)
        have hang_lt : ang < 2 ^ E.w := lt_trans (Nat.mod_lt _ (by positivity)) hQlt
        have s9 := den_asg_eq (E := E) (σ := τ9) (x := hfAng) (by simp [sf]) eAng hang_lt
        set τ10 := τ9.set hfAng ang
        have s10 := den_asg_eq (E := E) (σ := τ10) (x := ey) (e := .r hfAng) (by simp [sf]) (ev_r' (by simp [τ10]) hang_lt) hang_lt
        set τ11 := τ10.set ey ang
        have hx11 : FixH E τ11 F F := hxτ.of (by simp [τ11, τ10, τ9, τ8, τ7, τ6, τ5, τ4, τ3, τ2, τ1, τ0])
          (by simp [τ11, τ10, τ9, τ8, τ7, τ6, τ5, τ4, τ3, τ2, τ1, τ0])
          (by simp [τ11, τ10, τ9, τ8, τ7, τ6, τ5, τ4, τ3, τ2, τ1, τ0])
          (by simp [τ11, τ10, τ9, τ8, τ7, τ6, τ5, τ4, τ3, τ2, τ1, τ0])
        have hT11 : TabP E 9 10 F F τ11 := fun m hm => by
          have h9 : τ11.arr 9 = σ.arr 9 := hArrτ 9 (by decide) (by decide) (by decide) (by decide)
          have h10 : τ11.arr 10 = σ.arr 10 := hArrτ 10 (by decide) (by decide) (by decide) (by decide)
          rw [h9, h10]; exact hT m hm
        obtain ⟨τ12, cE, s11, hcE, hE1, hE2, hFrE, hArrE, hPosE⟩ :=
          expC_den E τ11 9 10 F F ang hx11 hT11 hAF (by simp [τ11]) hang_lt
        have hKeepE : ∀ v ∈ [fF, fQ, fH, fL, hsP, hsQmod, hsQShift, hsTwopi, hfOff, hfR, hfM, hfQ0, hfP2K,
            hfA, hfB, hfC0, hfCr, hfI, hfSg, hfG, hfPbin, hfU], v ∉ wr (expC 9 10) := by decide +kernel
        have fE : ∀ v ∈ [fF, fQ, fH, fL, hsP, hsQmod, hsQShift, hsTwopi, hfOff, hfR, hfM, hfQ0, hfP2K,
            hfA, hfB, hfC0, hfCr, hfI, hfSg, hfG, hfPbin, hfU], τ12.reg v = τ11.reg v :=
          fun v hv => hFrE v (hKeepE v hv)
        set α0 := expA F F ang
        set α : ℤ × ℤ := if e.1 = 0 then α0 else (-α0.1, -α0.2)
        -- Sign select `hfSg < 1`
        have rSg12 : τ12.reg hfSg = e.1 := by simp [fE hfSg (by simp), τ11, τ10, τ9, τ8, τ7, τ6, τ5, τ4, τ3, τ2, τ1]
        have s12_ex : ∃ c12, den E (.ite (.r hfSg) (.k 1)
            (.seq (.asg hfB1 (.r ez1)) (.asg hfB2 (.r ez2)))
            (.seq (.asg hfB1 (.bin .sub (.k 0) (.r ez1))) (.asg hfB2 (.bin .sub (.k 0) (.r ez2))))) τ12 =
            (.ok ((τ12.set hfB1 (zenc E.w α.1)).set hfB2 (zenc E.w α.2)), c12) ∧ c12 ≤ 20 := by
          by_cases he0 : e.1 = 0
          · have p1 := den_asg_eq (E := E) (σ := τ12) (x := hfB1) (e := .r ez1) (by simp [sf]) (ev_zr hE1) (zenc_lt _ _)
            have p2 := den_asg_eq (E := E) (σ := τ12.set hfB1 (zenc E.w α0.1)) (x := hfB2) (e := .r ez2) (by simp [sf])
              (ev_zr (z := α0.2) (by simp [hE2, α0])) (zenc_lt _ _)
            have hite : den E (.ite (.r hfSg) (.k 1)
                (.seq (.asg hfB1 (.r ez1)) (.asg hfB2 (.r ez2)))
                (.seq (.asg hfB1 (.bin .sub (.k 0) (.r ez1))) (.asg hfB2 (.bin .sub (.k 0) (.r ez2))))) τ12 =
                (.ok ((τ12.set hfB1 (zenc E.w α0.1)).set hfB2 (zenc E.w α0.2)),
                  ecost (.r hfSg) + ecost (.k 1) + 1 + (ecost (.r ez1) + 1 + (ecost (.r ez2) + 1))) := by
              rw [den_ite_lt (by simp [sf]) (by simp [sf]) (ev_r' rSg12 he_bd.1) (ev_k h1w) (by omega), den_seq p1 p2]
            refine ⟨_, by simpa [α, he0] using hite, by simp [ecost_r, ecost_k, cc_one]⟩
          · have eZ0 : ev E τ12 (.k 0) = zenc E.w (0 : ℤ) := by
              rw [ev_k (by omega)]; exact zenc_natCast E.w 0 (by positivity)
            have eN1 : ev E τ12 (.bin .sub (.k 0) (.r ez1)) = zenc E.w (-α0.1) := by
              simpa only [zero_sub] using ev_zsub eZ0 (ev_zr hE1)
            have p1 := den_asg_eq (E := E) (σ := τ12) (x := hfB1) (by simp [sf]) eN1 (zenc_lt _ _)
            have eZ0' : ev E (τ12.set hfB1 (zenc E.w (-α0.1))) (.k 0) = zenc E.w (0 : ℤ) := by
              rw [ev_k (by omega)]; exact zenc_natCast E.w 0 (by positivity)
            have eN2 : ev E (τ12.set hfB1 (zenc E.w (-α0.1))) (.bin .sub (.k 0) (.r ez2)) = zenc E.w (-α0.2) := by
              simpa only [zero_sub] using ev_zsub eZ0' (ev_zr (z := α0.2) (by simp [hE2, α0]))
            have p2 := den_asg_eq (E := E) (σ := τ12.set hfB1 (zenc E.w (-α0.1))) (x := hfB2) (by simp [sf]) eN2 (zenc_lt _ _)
            have hite : den E (.ite (.r hfSg) (.k 1)
                (.seq (.asg hfB1 (.r ez1)) (.asg hfB2 (.r ez2)))
                (.seq (.asg hfB1 (.bin .sub (.k 0) (.r ez1))) (.asg hfB2 (.bin .sub (.k 0) (.r ez2))))) τ12 =
                (.ok ((τ12.set hfB1 (zenc E.w (-α0.1))).set hfB2 (zenc E.w (-α0.2))),
                  ecost (.r hfSg) + ecost (.k 1) + 2 + (ecost (.bin .sub (.k 0) (.r ez1)) + 1 + (ecost (.bin .sub (.k 0) (.r ez2)) + 1))) := by
              rw [den_ite_ge (by simp [sf]) (by simp [sf]) (ev_r' rSg12 he_bd.1) (ev_k h1w) (by omega), den_seq p1 p2]
            refine ⟨_, by simpa [α, he0] using hite, by simp [ecost_bin, ecost_r, ecost_k, cc_zero, cc_one]⟩
        obtain ⟨c12, s12, hc12⟩ := s12_ex
        set τ13 := (τ12.set hfB1 (zenc E.w α.1)).set hfB2 (zenc E.w α.2)
        -- Call `hsGeomSumC`
        have s13 := den_asg_eq (E := E) (σ := τ13) (x := hmP) (e := .r hsP) (by simp [sf])
          (ev_r' (by simp [τ13, fE hsP (by simp), τ11, τ10, τ9, τ8, τ7, τ6, τ5, τ4, τ3, τ2, τ1, τ0, rPτ]) hPw) hPw
        set τ14 := τ13.set hmP P
        have s14 := den_asg_eq (E := E) (σ := τ14) (x := hmL) (e := .r hfQ0) (by simp [sf])
          (ev_r' (by simp [τ14, τ13, fE hfQ0 (by simp), τ11, τ10, τ9, τ8, τ7, τ6, τ5, τ4, τ3, τ2, τ1, τ0, rQ0τ]) hQ0w) hQ0w
        set τ15 := τ14.set hmL q0
        have hgm_lt : g * m < 2 ^ E.w := lt_of_le_of_lt (Nat.mul_le_mul hgP.le (by omega : m ≤ 2 ^ κ)) hP2κw
        have s15 := den_asg_eq (E := E) (σ := τ15) (x := hmA) (e := .bin .rem (.bin .mul (.r hfG) (.r hfM)) (.r hsP)) (by simp [sf])
          (ev_rem (ev_mul (ev_r' (by simp [τ15, τ14, τ13, fE hfG (by simp), τ11, τ10, τ9, τ8, τ7, τ6, τ5, τ4]) (by omega))
            (ev_r' (by simp [τ15, τ14, τ13, fE hfM (by simp), τ11, τ10, τ9, τ8, τ7, τ6, τ5, τ4, τ3, τ2, τ1, τ0, rMτ]) hmw) hgm_lt)
            (ev_r' (by simp [τ15, τ14, τ13, fE hsP (by simp), τ11, τ10, τ9, τ8, τ7, τ6, τ5, τ4, τ3, τ2, τ1, τ0, rPτ]) hPw))
          (by have := Nat.mod_lt (g * m) hP; omega)
        set τ16 := τ15.set hmA ((g * m) % P)
        have hx16 : FixH E τ16 F F := hx11.of
          (by simp [τ16, τ15, τ14, τ13, fE fF (by simp)]) (by simp [τ16, τ15, τ14, τ13, fE fQ (by simp)])
          (by simp [τ16, τ15, τ14, τ13, fE fH (by simp)]) (by simp [τ16, τ15, τ14, τ13, fE fL (by simp)])
        have hT16 : TabP E 9 10 F F τ16 := hT11.of_arr (by simp [τ16, τ15, τ14, τ13, hArrE])
        obtain ⟨τ17, cG, s16, hcG, hG1, hG2, hFrG, hArrG, hPosG⟩ :=
          hsGeomSumC_den E τ16 F P q0 ((g * m) % P) hx16 hT16 hAF
            (by simp [τ16, τ15, τ14]) (by simp [τ16, τ15]) (by simp [τ16])
            hP h2PF hQ0P hQ0F (by have := Nat.mod_lt (g * m) hP; omega) hQ2 hF2
            (geomSumF_hDen_of_err hF8 hx.hL hP hε hLPW)
        have hKeepG : ∀ v ∈ [fF, fQ, fH, fL, hsP, hsQmod, hsQShift, hsTwopi, hfOff, hfR, hfM, hfQ0, hfP2K,
            hfA, hfB, hfC0, hfCr, hfI, hfPbin, hfU, hfB1, hfB2], v ∉ wr hsGeomSumC := by decide +kernel
        have fG : ∀ v ∈ [fF, fQ, fH, fL, hsP, hsQmod, hsQShift, hsTwopi, hfOff, hfR, hfM, hfQ0, hfP2K,
            hfA, hfB, hfC0, hfCr, hfI, hfPbin, hfU, hfB1, hfB2], τ17.reg v = τ16.reg v :=
          fun v hv => hFrG v (hKeepG v hv)
        -- `cmulC hfB1 hfB2 hmR1 hmR2 hfM1 hfM2` via `hsCmulWide_den`
        set gs := geomSumF F F P q0 ((g * m) % P)
        have hα_bd : |α.1| ≤ 2 ^ (F + 1) ∧ |α.2| ≤ 2 ^ (F + 1) := by
          have h0 := expA_bd F hF8 F ang hx.hL
          dsimp only [α, α0]; split_ifs <;> simp [h0.1, h0.2]
        have hgs_bd : |gs.1| ≤ (2 * (q0 : ℤ) + 3) * (2 : ℤ) ^ F ∧ |gs.2| ≤ (2 * (q0 : ℤ) + 3) * (2 : ℤ) ^ F := by
          have hgs_err := geomSumF_err F F P q0 ((g * m) % P) hF8 hx.hL hP hε
          have hgs_norm : ‖toC F gs‖ ≤ 2 * (q0 : ℝ) + 3 := by
            have h1 := norm_add_le (toC F gs - geomSum q0 ((((g * m) % P : ℕ) : ℝ) / P)) (geomSum q0 ((((g * m) % P : ℕ) : ℝ) / P))
            rw [sub_add_cancel] at h1
            have h2 := geomSum_norm_le q0 ((((g * m) % P : ℕ) : ℝ) / P)
            have hP0 : (0 : ℝ) < P := by exact_mod_cast hP
            have h3 : (2 * (q0 : ℝ) + 4) * (P : ℝ) * (30 * (F : ℝ) / 2 ^ F + 7 / 2 ^ F) ≤ (q0 : ℝ) + 2 := by
              have hm := mul_le_mul_of_nonneg_left hε (by positivity : 0 ≤ (2 * (q0 : ℝ) + 4) * (P : ℝ))
              have heq : (2 * (q0 : ℝ) + 4) * (P : ℝ) * (1 / (2 * (P : ℝ))) = (q0 : ℝ) + 2 := by field_simp [hP0.ne']; ring
              linarith only [hm, heq]
            have h6 : (6 : ℝ) / 2 ^ F ≤ 1 := by
              rw [div_le_one (by positivity)]
              have : (2 : ℝ) ^ 16 ≤ (2 : ℝ) ^ F := pow_le_pow_right₀ (by norm_num) hF16
              linarith only [this, show (6 : ℝ) ≤ (2 : ℝ) ^ 16 by norm_num]
            linarith only [h1, hgs_err, h2, h3, h6]
          have h2F : (0 : ℝ) < 2 ^ F := by positivity
          have hr : (|gs.1| : ℝ) ≤ (((2 * (q0 : ℤ) + 3) * (2 : ℤ) ^ F : ℤ) : ℝ) := by
            have h1 := (Complex.abs_re_le_norm (toC F gs)).trans hgs_norm
            simp only [toC, abs_div, abs_of_pos h2F] at h1
            have h2 := (div_le_iff₀ h2F).mp h1
            have hc : (|gs.1| : ℝ) = |(gs.1 : ℝ)| := by exact_mod_cast rfl
            push_cast; linarith only [h2, hc]
          have hi_b : (|gs.2| : ℝ) ≤ (((2 * (q0 : ℤ) + 3) * (2 : ℤ) ^ F : ℤ) : ℝ) := by
            have h1 := (Complex.abs_im_le_norm (toC F gs)).trans hgs_norm
            simp only [toC, abs_div, abs_of_pos h2F] at h1
            have h2 := (div_le_iff₀ h2F).mp h1
            have hc : (|gs.2| : ℝ) = |(gs.2 : ℝ)| := by exact_mod_cast rfl
            push_cast; linarith only [h2, hc]
          exact ⟨by exact_mod_cast hr, by exact_mod_cast hi_b⟩
        obtain ⟨cM, s17, hcM⟩ := hsCmulWide_den E τ17 hfB1 hfB2 hmR1 hmR2 hfM1 hfM2 F
          (2 ^ (F + 1)) ((2 * (q0 : ℤ) + 3) * (2 : ℤ) ^ F) α gs (by omega)
          (by rw [fG fQ (by simp)]; exact hx16.rQ) (by rw [fG fH (by simp)]; exact hx16.rH)
          hQ2 hCmulBd
          (by simp [fG hfB1 (by simp), τ16, τ15, τ14, τ13]) (by simp [fG hfB2 (by simp), τ16, τ15, τ14, τ13])
          hG1 hG2 hα_bd.1 hα_bd.2 hgs_bd.1 hgs_bd.2
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        set β := cmulF F α gs
        set τ18 := (((τ17.set hfM1 (zenc E.w (α.1 * gs.1 - α.2 * gs.2))).set hfM2 (zenc E.w (α.1 * gs.2 + α.2 * gs.1))).set hfB1 (zenc E.w β.1)).set hfB2 (zenc E.w β.2)
        -- Store 4 values into `aHsTermP/U/Re/Im[i]`
        have rI18 : τ18.reg hfI = i := by simp [τ18, fG hfI (by simp), τ16, τ15, τ14, τ13, fE hfI (by simp), τ11, τ10, τ9, τ8, τ7, τ6, τ5, τ4, τ3, τ2, τ1, τ0]
        have s18 := den_sto_eq (E := E) (σ := τ18) (a := aHsTermP) (i := .r hfI) (v := .r hfPbin) (by simp [sf]) (by simp [sf])
          (ev_r' rI18 (by omega))
          (ev_r' (show τ18.reg hfPbin = pbin by simp [τ18, fG hfPbin (by simp), τ16, τ15, τ14, τ13, fE hfPbin (by simp), τ11, τ10, τ9, τ8, τ7, τ6, τ5]) (by omega)) hAi
        set τ19 := τ18.setA aHsTermP i pbin
        have s19 := den_sto_eq (E := E) (σ := τ19) (a := aHsTermU) (i := .r hfI) (v := .r hfU) (by simp [sf]) (by simp [sf])
          (ev_r' (by simp [τ19, rI18]) (by omega))
          (ev_zr (z := uF) (by simp [τ19, τ18, fG hfU (by simp), τ16, τ15, τ14, τ13, fE hfU (by simp), τ11, τ10, τ9])) hAi
        set τ20 := τ19.setA aHsTermU i (zenc E.w uF)
        have s20 := den_sto_eq (E := E) (σ := τ20) (a := aHsTermRe) (i := .r hfI) (v := .r hfB1) (by simp [sf]) (by simp [sf])
          (ev_r' (by simp [τ20, τ19, rI18]) (by omega))
          (ev_zr (z := β.1) (by simp [τ20, τ19, τ18])) hAi
        set τ21 := τ20.setA aHsTermRe i (zenc E.w β.1)
        have s21 := den_sto_eq (E := E) (σ := τ21) (a := aHsTermIm) (i := .r hfI) (v := .r hfB2) (by simp [sf]) (by simp [sf])
          (ev_r' (by simp [τ21, τ20, τ19, rI18]) (by omega))
          (ev_zr (z := β.2) (by simp [τ21, τ20, τ19, τ18])) hAi
        set τ22 := τ21.setA aHsTermIm i (zenc E.w β.2)
        have hd_in := den_seq s1 (den_seq s2 (den_seq s3 (den_seq s4 (den_seq s5 (den_seq s6
          (den_seq s7 (den_seq s8 (den_seq s9 (den_seq s10 (den_seq s11 (den_seq s12 (den_seq s13
            (den_seq s14 (den_seq s15 (den_seq s16 (den_seq s17 (den_seq s18 (den_seq s19 (den_seq s20 s21)))))))))))))))))))
        have hite : den E (.ite (.r hfSg) (.k 2) tMain tZero) τ1 = (.ok τ22,
            ecost (.r hfSg) + ecost (.k 2) + 1 + (den E tMain τ1).2) := by
          rw [den_ite_lt (by simp [sf]) (by simp [sf]) (ev_r' (by simp [τ1]) he_bd.1) (ev_k h2w) hsg, hd_in]
        have hd_body := den_seq s0 hite
        rw [hd_in] at hd_body
        have hArr18 : τ18.arr = τ.arr := by simp [τ18, hArrG, τ16, τ15, τ14, τ13, hArrE, τ11, τ10, τ9, τ8, τ7, τ6, τ5, τ4, τ3, τ2, τ1, τ0]
        refine ⟨τ22, _, hd_body, ?_,
          hx16.of (by simp [τ22, τ21, τ20, τ19, τ18, fG fF (by simp)]) (by simp [τ22, τ21, τ20, τ19, τ18, fG fQ (by simp)])
            (by simp [τ22, τ21, τ20, τ19, τ18, fG fH (by simp)]) (by simp [τ22, τ21, τ20, τ19, τ18, fG fL (by simp)]),
          by simp [τ22, τ21, τ20, τ19, τ18, fG hsP (by simp), τ16, τ15, τ14, τ13, fE hsP (by simp), τ11, τ10, τ9, τ8, τ7, τ6, τ5, τ4, τ3, τ2, τ1, τ0, rPτ],
          by simp [τ22, τ21, τ20, τ19, τ18, fG hsQmod (by simp), τ16, τ15, τ14, τ13, fE hsQmod (by simp), τ11, τ10, τ9, τ8, τ7, τ6, τ5, τ4, τ3, τ2, τ1, τ0, rQτ],
          by simp [τ22, τ21, τ20, τ19, τ18, fG hsQShift (by simp), τ16, τ15, τ14, τ13, fE hsQShift (by simp), τ11, τ10, τ9, τ8, τ7, τ6, τ5, τ4, τ3, τ2, τ1, τ0, rQShτ],
          by simp [τ22, τ21, τ20, τ19, τ18, fG hsTwopi (by simp), τ16, τ15, τ14, τ13, fE hsTwopi (by simp), τ11, τ10, τ9, τ8, τ7, τ6, τ5, τ4, τ3, τ2, τ1, τ0, rTPτ],
          by simp [τ22, τ21, τ20, τ19, τ18, fG hfOff (by simp), τ16, τ15, τ14, τ13, fE hfOff (by simp), τ11, τ10, τ9, τ8, τ7, τ6, τ5, τ4, τ3, τ2, τ1, τ0, rOffτ],
          by simp [τ22, τ21, τ20, τ19, τ18, fG hfR (by simp), τ16, τ15, τ14, τ13, fE hfR (by simp), τ11, τ10, τ9, τ8, τ7, τ6, τ5, τ4, τ3, τ2, τ1, τ0, rRτ],
          by simp [τ22, τ21, τ20, τ19, τ18, fG hfM (by simp), τ16, τ15, τ14, τ13, fE hfM (by simp), τ11, τ10, τ9, τ8, τ7, τ6, τ5, τ4, τ3, τ2, τ1, τ0, rMτ],
          by simp [τ22, τ21, τ20, τ19, τ18, fG hfQ0 (by simp), τ16, τ15, τ14, τ13, fE hfQ0 (by simp), τ11, τ10, τ9, τ8, τ7, τ6, τ5, τ4, τ3, τ2, τ1, τ0, rQ0τ],
          by simp [τ22, τ21, τ20, τ19, τ18, fG hfP2K (by simp), τ16, τ15, τ14, τ13, fE hfP2K (by simp), τ11, τ10, τ9, τ8, τ7, τ6, τ5, τ4, τ3, τ2, τ1, τ0, rP2Kτ],
          by simp [τ22, τ21, τ20, τ19, τ18, fG hfA (by simp), τ16, τ15, τ14, τ13, fE hfA (by simp), τ11, τ10, τ9, τ8, τ7, τ6, τ5, τ4, τ3, τ2, τ1, τ0, rAτ],
          by simp [τ22, τ21, τ20, τ19, τ18, fG hfB (by simp), τ16, τ15, τ14, τ13, fE hfB (by simp), τ11, τ10, τ9, τ8, τ7, τ6, τ5, τ4, τ3, τ2, τ1, τ0, rBτ],
          by simp [τ22, τ21, τ20, τ19, τ18, fG hfC0 (by simp), τ16, τ15, τ14, τ13, fE hfC0 (by simp), τ11, τ10, τ9, τ8, τ7, τ6, τ5, τ4, τ3, τ2, τ1, τ0, rC0τ],
          by simp [τ22, τ21, τ20, τ19, τ18, fG hfCr (by simp), τ16, τ15, τ14, τ13, fE hfCr (by simp), τ11, τ10, τ9, τ8, τ7, τ6, τ5, τ4, τ3, τ2, τ1, τ0, rCrτ],
          ?_,
          fun ar h1 h2 h3 h4 => by funext p; simp [τ22, τ21, τ20, τ19, St.setA_arr, h1, h2, h3, h4, hArr18, congrFun (hArrτ ar h1 h2 h3 h4) p],
          by simp [τ22, τ21, τ20, τ19, τ18, hPosG, τ16, τ15, τ14, τ13, hPosE, τ11, τ10, τ9, τ8, τ7, τ6, τ5, τ4, τ3, τ2, τ1, τ0, hPosτ]⟩
        · simp only [ecost_bin, ecost_ld, ecost_r, ecost_k, cc_two]; nlinarith only [hcs8, hcE, hc12, hcG, hcM]
        · intro i' hi' hi'lim
          by_cases hii : i' = i
          · subst hii
            have hsg' : sk[i'].1 = 0 ∨ sk[i'].1 = 1 := hsg_or
            dsimp only [makeTermMain]; rw [if_pos hsg']
            simp only [τ22, τ21, τ20, τ19, St.setA_arr,
              show aHsTermP ≠ aHsTermIm from by decide, show aHsTermP ≠ aHsTermRe from by decide,
              show aHsTermP ≠ aHsTermU from by decide, show aHsTermU ≠ aHsTermIm from by decide,
              show aHsTermU ≠ aHsTermRe from by decide, show aHsTermRe ≠ aHsTermIm from by decide,
              ite_true, ite_false, and_self, false_and]
            exact ⟨rfl, rfl, rfl, rfl⟩
          · have hp := hPrev i' hi' (by omega)
            simp [τ22, τ21, τ20, τ19, St.setA_arr, hii, hArr18, hp]
      · -- Rejected sketch entry `e.1 ≥ 2`: store `(0, 0, 0, 0)`
        have hsg_not : ¬ (e.1 = 0 ∨ e.1 = 1) := by omega
        have s1 := den_sto_eq (E := E) (σ := τ1) (a := aHsTermP) (i := .r hfI) (v := .k 0) (by simp [sf]) (by simp [sf])
          (ev_r' (by simp [τ1, τ0]) (by omega)) (ev_k (by omega)) hAi
        set τ2 := τ1.setA aHsTermP i 0
        have s2 := den_sto_eq (E := E) (σ := τ2) (a := aHsTermU) (i := .r hfI) (v := .k 0) (by simp [sf]) (by simp [sf])
          (ev_r' (by simp [τ2, τ1, τ0]) (by omega)) (ev_k (by omega)) hAi
        set τ3 := τ2.setA aHsTermU i 0
        have s3 := den_sto_eq (E := E) (σ := τ3) (a := aHsTermRe) (i := .r hfI) (v := .k 0) (by simp [sf]) (by simp [sf])
          (ev_r' (by simp [τ3, τ2, τ1, τ0]) (by omega)) (ev_k (by omega)) hAi
        set τ4 := τ3.setA aHsTermRe i 0
        have s4 := den_sto_eq (E := E) (σ := τ4) (a := aHsTermIm) (i := .r hfI) (v := .k 0) (by simp [sf]) (by simp [sf])
          (ev_r' (by simp [τ4, τ3, τ2, τ1, τ0]) (by omega)) (ev_k (by omega)) hAi
        set τ5 := τ4.setA aHsTermIm i 0
        have hd_else := den_seq s1 (den_seq s2 (den_seq s3 s4))
        have hd_body : den E body τ0 = (.ok τ5,
            ecost (.ld aHsSkSg (.bin .add (.r hfOff) (.r hfI))) + 1 +
              (ecost (.r hfSg) + ecost (.k 2) + 2 +
                (ecost (.r hfI) + ecost (.k 0) + 3 +
                  (ecost (.r hfI) + ecost (.k 0) + 3 +
                    (ecost (.r hfI) + ecost (.k 0) + 3 + (ecost (.r hfI) + ecost (.k 0) + 3)))))) := by
          dsimp only [body]
          rw [den_seq_ok s0, den_ite_ge (by simp [sf]) (by simp [sf]) (ev_r' (by simp [τ1]) he_bd.1) (ev_k h2w) hsg, hd_else]
        refine ⟨τ5, _, hd_body, by simp only [ecost_bin, ecost_ld, ecost_r, ecost_k, cc_zero, cc_two]; omega,
          hxτ.of (by simp [τ5, τ4, τ3, τ2, τ1, τ0]) (by simp [τ5, τ4, τ3, τ2, τ1, τ0])
            (by simp [τ5, τ4, τ3, τ2, τ1, τ0]) (by simp [τ5, τ4, τ3, τ2, τ1, τ0]),
          by simp [τ5, τ4, τ3, τ2, τ1, τ0, rPτ], by simp [τ5, τ4, τ3, τ2, τ1, τ0, rQτ],
          by simp [τ5, τ4, τ3, τ2, τ1, τ0, rQShτ], by simp [τ5, τ4, τ3, τ2, τ1, τ0, rTPτ],
          by simp [τ5, τ4, τ3, τ2, τ1, τ0, rOffτ], by simp [τ5, τ4, τ3, τ2, τ1, τ0, rRτ],
          by simp [τ5, τ4, τ3, τ2, τ1, τ0, rMτ], by simp [τ5, τ4, τ3, τ2, τ1, τ0, rQ0τ],
          by simp [τ5, τ4, τ3, τ2, τ1, τ0, rP2Kτ], by simp [τ5, τ4, τ3, τ2, τ1, τ0, rAτ],
          by simp [τ5, τ4, τ3, τ2, τ1, τ0, rBτ], by simp [τ5, τ4, τ3, τ2, τ1, τ0, rC0τ],
          by simp [τ5, τ4, τ3, τ2, τ1, τ0, rCrτ], ?_,
          fun ar h1 h2 h3 h4 => by funext p; simp [τ5, τ4, τ3, τ2, τ1, τ0, St.setA_arr, h1, h2, h3, h4, congrFun (hArrτ ar h1 h2 h3 h4) p],
          by simp [τ5, τ4, τ3, τ2, τ1, τ0, hPosτ]⟩
        intro i' hi' hi'lim
        by_cases hii : i' = i
        · subst hii; simp [makeTermMain, hsg_not, τ5, τ4, τ3, τ2, St.setA_arr, zenc, e]
        · have hp := hPrev i' hi' (by omega)
          simp [τ5, τ4, τ3, τ2, τ1, τ0, St.setA_arr, hii, hp])
  rw [rR] at d1 hc1 hIM1
  set τ2 := τ1.set hfI sk.length
  have hd : den E hsBuildMainC σ = (.ok τ2, c1) := d1
  have hcost : c1 ≤ sk.length * (450 * F + 500) + 10 :=
    le_trans hc1 (Nat.add_le_add (Nat.mul_le_mul_left sk.length (by omega)) (by omega))
  refine ⟨τ2, c1, hd, hcost,
    fun i hi => by simpa [τ2] using hIM1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 i hi hi,
    hIM1.1.of (by simp [τ2]) (by simp [τ2]) (by simp [τ2]) (by simp [τ2]),
    fun y hy => den_frame hsBuildMainC σ _ (by rw [hd]) y hy,
    fun ar h1 h2 h3 h4 => by simpa [τ2] using hIM1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ar h1 h2 h3 h4,
    by simp [τ2, hIM1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2]⟩

set_option maxHeartbeats 500000 in
theorem hsBuildRemC_den (σ : St) (F κ P Q m q0 a b c0 cr off : ℕ) (sk : List (ℕ × ℕ × ℕ))
    (hx : FixH E σ F F) (hT : TabP E 9 10 F F σ)
    (hF16 : 16 ≤ F) (hP : 0 < P) (hQ : 0 < Q) (hQdiv : Q ∣ 2 ^ F) (hm_pos : 0 < m) (hm4 : 4 * m ≤ 2 ^ κ)
    (hAF : E.A * (F + 2) ≤ 2 ^ (E.w - 1))
    (hASk : E.A * (off + sk.length + 1) ≤ 2 ^ (E.w - 1))
    (hAR : E.A * (sk.length + 1) ≤ 2 ^ (E.w - 1))
    (hPP : 2 * (P * P) + P + cr < 2 ^ E.w) (hP2κ : P * 2 ^ κ < 2 ^ (E.w - 2))
    (h2PF : 2 * P * 2 ^ F < 2 ^ E.w) (hq0mP : q0 * m ≤ P)
    (hUProd : 8 * (2 : ℤ) ^ F * (m : ℤ) * (P : ℤ) < 2 ^ (E.w - 2))
    (hOffR : off + sk.length < 2 ^ E.w) (hcrw : cr < 2 ^ E.w)
    (haP : a < P) (hbP : b < P) (hc0P : c0 < P)
    (hSkBd : ∀ e ∈ sk, e.1 < 2 ^ E.w ∧ e.2.1 < P ∧ e.2.2 < Q)
    (rP : σ.reg hsP = P) (rQ : σ.reg hsQmod = Q) (rQSh : σ.reg hsQShift = 2 ^ F / Q)
    (rTwoPi : σ.reg hsTwopi = zenc E.w (twopiF F))
    (rOff : σ.reg hfOff = off) (rR : σ.reg hfR = sk.length)
    (rM : σ.reg hfM = m) (rQ0 : σ.reg hfQ0 = q0) (rP2K : σ.reg hfP2K = 2 ^ κ)
    (rA : σ.reg hfA = a) (rB : σ.reg hfB = b) (rC0 : σ.reg hfC0 = c0) (rCr : σ.reg hfCr = cr)
    (hSkArr : ∀ (i : ℕ) (hi : i < sk.length),
      σ.arr aHsSkSg (off + i) = (sk[i]).1 ∧ σ.arr aHsSkW (off + i) = (sk[i]).2.1 ∧
      σ.arr aHsSkPh (off + i) = (sk[i]).2.2) :
    ∃ τ c, den E hsBuildRemC σ = (.ok τ, c) ∧ c ≤ sk.length * (130 * F + 200) + 10 ∧
      (∀ (i : ℕ) (hi : i < sk.length),
        let t := makeTermRem F κ P Q m q0 a b c0 cr sk[i]
        τ.arr aHsTermP i = t.1 ∧ τ.arr aHsTermU i = zenc E.w t.2.1 ∧
        τ.arr aHsTermRe i = zenc E.w t.2.2.1 ∧ τ.arr aHsTermIm i = zenc E.w t.2.2.2) ∧
      FixH E τ F F ∧
      (∀ y, y ∉ wr hsBuildRemC → τ.reg y = σ.reg y) ∧
      (∀ ar, ar ≠ aHsTermP → ar ≠ aHsTermU → ar ≠ aHsTermRe → ar ≠ aHsTermIm → τ.arr ar = σ.arr ar) ∧
      τ.pos = σ.pos := by
  have hw := hx.hw
  have h1w : 1 < 2 ^ E.w := Nat.one_lt_two_pow (by omega)
  have h2w : 2 < 2 ^ E.w := lt_of_lt_of_le (by norm_num : 2 < 2 ^ 2) (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hQlt : 2 ^ F < 2 ^ E.w := Nat.pow_lt_pow_right (by norm_num) (by omega)
  have hPw : P < 2 ^ E.w := by nlinarith [Nat.one_le_two_pow (n := F)]
  have h2κw : 2 ^ κ < 2 ^ E.w := by
    have h1 : 2 ^ κ ≤ P * 2 ^ κ := Nat.le_mul_of_pos_left _ hP
    have h2 : 2 ^ (E.w - 2) < 2 ^ E.w := Nat.pow_lt_pow_right (by norm_num) (by omega)
    omega
  have hmw : m < 2 ^ E.w := by omega
  have hQw : Q < 2 ^ E.w := lt_of_le_of_lt (Nat.le_of_dvd (by positivity) hQdiv) hQlt
  have hQShw : 2 ^ F / Q < 2 ^ E.w := lt_of_le_of_lt (Nat.div_le_self _ _) hQlt
  have hRw : sk.length < 2 ^ E.w := by omega
  have hQ0w : q0 < 2 ^ E.w := by
    have : q0 ≤ q0 * m := Nat.le_mul_of_pos_right _ hm_pos
    omega
  have hP2κw : P * 2 ^ κ < 2 ^ E.w := lt_trans hP2κ (Nat.pow_lt_pow_right (by norm_num) (by omega))
  let tRem : Cm :=
    .seq (.asg hfW (.ld aHsSkW (.bin .add (.r hfOff) (.r hfI))))
    (.seq (.asg hfPh (.ld aHsSkPh (.bin .add (.r hfOff) (.r hfI))))
    (.seq (.asg hfG (.bin .rem (.bin .add (.bin .add (.bin .mul (.r hfA) (.r hfW)) (.r hfC0)) (.r hfCr)) (.r hsP)))
    (.seq (.asg hfPbin (.bin .div (.bin .mul (.r hfG) (.r hfP2K)) (.r hsP)))
    (.seq (.asg hfRem (.bin .rem (.bin .mul (.r hfG) (.r hfP2K)) (.r hsP)))
    (.seq (.asg hfT1 (.bin .mul (.bin .mul (.r hsTwopi) (.r hfM)) (.r hfRem)))
    (.seq (.asg hfDen (.bin .mul (.r hsP) (.r hfP2K)))
    (.seq (sdivC hfU hfT1 hfDen fH)
    (.seq (.asg hfAng (.bin .rem
            (.bin .add (.bin .mul (.bin .rem (.r hfPh) (.r hsQmod)) (.r hsQShift))
              (.bin .div (.bin .mul (.bin .rem
                (.bin .add (.bin .mul (.r hfB) (.r hfW))
                  (.bin .mul (.r hfG) (.bin .mul (.r hfQ0) (.r hfM)))) (.r hsP)) (.r fQ)) (.r hsP)))
            (.r fQ)))
    (.seq (.asg ey (.r hfAng))
    (.seq (expC 9 10)
    (.seq (.ite (.r hfSg) (.k 1)
            (.seq (.asg hfB1 (.r ez1)) (.asg hfB2 (.r ez2)))
            (.seq (.asg hfB1 (.bin .sub (.k 0) (.r ez1))) (.asg hfB2 (.bin .sub (.k 0) (.r ez2)))))
    (.seq (.sto aHsTermP (.r hfI) (.r hfPbin))
    (.seq (.sto aHsTermU (.r hfI) (.r hfU))
    (.seq (.sto aHsTermRe (.r hfI) (.r hfB1))
          (.sto aHsTermIm (.r hfI) (.r hfB2))))))))))))))))
  let tZero : Cm :=
    .seq (.sto aHsTermP (.r hfI) (.k 0))
    (.seq (.sto aHsTermU (.r hfI) (.k 0))
    (.seq (.sto aHsTermRe (.r hfI) (.k 0))
          (.sto aHsTermIm (.r hfI) (.k 0))))
  let body : Cm :=
    .seq (.asg hfSg (.ld aHsSkSg (.bin .add (.r hfOff) (.r hfI))))
      (.ite (.r hfSg) (.k 2) tRem tZero)
  let IR : ℕ → St → Prop := fun j τ =>
    FixH E τ F F ∧ τ.reg hsP = P ∧ τ.reg hsQmod = Q ∧ τ.reg hsQShift = 2 ^ F / Q ∧
    τ.reg hsTwopi = zenc E.w (twopiF F) ∧ τ.reg hfOff = off ∧ τ.reg hfR = sk.length ∧
    τ.reg hfM = m ∧ τ.reg hfQ0 = q0 ∧ τ.reg hfP2K = 2 ^ κ ∧
    τ.reg hfA = a ∧ τ.reg hfB = b ∧ τ.reg hfC0 = c0 ∧ τ.reg hfCr = cr ∧
    (∀ (i : ℕ) (hi : i < sk.length), i < j →
      let t := makeTermRem F κ P Q m q0 a b c0 cr sk[i]
      τ.arr aHsTermP i = t.1 ∧ τ.arr aHsTermU i = zenc E.w t.2.1 ∧
      τ.arr aHsTermRe i = zenc E.w t.2.2.1 ∧ τ.arr aHsTermIm i = zenc E.w t.2.2.2) ∧
    (∀ ar, ar ≠ aHsTermP → ar ≠ aHsTermU → ar ≠ aHsTermRe → ar ≠ aHsTermIm → τ.arr ar = σ.arr ar) ∧
    τ.pos = σ.pos
  have hIR0 : IR 0 σ := ⟨hx, rP, rQ, rQSh, rTwoPi, rOff, rR, rM, rQ0, rP2K, rA, rB, rC0, rCr,
    fun _ _ h => absurd h (Nat.not_lt_zero _), fun _ _ _ _ _ => rfl, rfl⟩
  obtain ⟨τ1, c1, d1, hc1, hIR1⟩ := rep_inv (E := E) (s := body) (c := hfI) (n := hfR) (σ := σ)
    (by rw [rR]; exact hRw) (130 * F + 195) IR hIR0 (by
      intro i hi τ ⟨hxτ, rPτ, rQτ, rQShτ, rTPτ, rOffτ, rRτ, rMτ, rQ0τ, rP2Kτ, rAτ, rBτ, rC0τ, rCrτ, hPrev, hArrτ, hPosτ⟩
      rw [rR] at hi
      set τ0 := τ.set hfI i
      have hAi : E.A * (i + 1) ≤ 2 ^ (E.w - 1) := le_trans (Nat.mul_le_mul_left _ (by omega)) hAR
      have hAoff : E.A * (off + i + 1) ≤ 2 ^ (E.w - 1) := le_trans (Nat.mul_le_mul_left _ (by omega)) hASk
      have eOffI : ev E τ0 (.bin .add (.r hfOff) (.r hfI)) = off + i :=
        ev_add (ev_r' (by simp [τ0, rOffτ]) (by omega)) (ev_r' (by simp [τ0]) (by omega)) (by omega)
      set e := sk[i]
      have he_bd := hSkBd e (List.getElem_mem hi)
      have he_arr := hSkArr i hi
      have hSgArr : τ0.arr aHsSkSg (off + i) = e.1 := by
        rw [show τ0.arr = τ.arr from rfl, hArrτ aHsSkSg (by decide) (by decide) (by decide) (by decide)]; exact he_arr.1
      have s0 := den_asg_eq (E := E) (σ := τ0) (x := hfSg) (e := .ld aHsSkSg (.bin .add (.r hfOff) (.r hfI)))
        (by simp [sf, eOffI, hAoff]) (by rw [ev_ld eOffI, hSgArr]) he_bd.1
      set τ1 := τ0.set hfSg e.1
      by_cases hsg : e.1 < 2
      · have hsg_or : e.1 = 0 ∨ e.1 = 1 := by omega
        have eOffI1 : ev E τ1 (.bin .add (.r hfOff) (.r hfI)) = off + i :=
          ev_add (ev_r' (by simp [τ1, τ0, rOffτ]) (by omega)) (ev_r' (by simp [τ1, τ0]) (by omega)) (by omega)
        have hWArr : τ1.arr aHsSkW (off + i) = e.2.1 := by
          rw [show τ1.arr = τ.arr from rfl, hArrτ aHsSkW (by decide) (by decide) (by decide) (by decide)]; exact he_arr.2.1
        have hPhArr : τ1.arr aHsSkPh (off + i) = e.2.2 := by
          rw [show τ1.arr = τ.arr from rfl, hArrτ aHsSkPh (by decide) (by decide) (by decide) (by decide)]; exact he_arr.2.2
        have s1 := den_asg_eq (E := E) (σ := τ1) (x := hfW) (e := .ld aHsSkW (.bin .add (.r hfOff) (.r hfI)))
          (by simp [sf, eOffI1, hAoff]) (by rw [ev_ld eOffI1, hWArr]) (by omega)
        set τ2 := τ1.set hfW e.2.1
        have eOffI2 : ev E τ2 (.bin .add (.r hfOff) (.r hfI)) = off + i :=
          ev_add (ev_r' (by simp [τ2, τ1, τ0, rOffτ]) (by omega)) (ev_r' (by simp [τ2, τ1, τ0]) (by omega)) (by omega)
        have s2 := den_asg_eq (E := E) (σ := τ2) (x := hfPh) (e := .ld aHsSkPh (.bin .add (.r hfOff) (.r hfI)))
          (by simp [sf, eOffI2, hAoff])
          (show ev E τ2 (.ld aHsSkPh (.bin .add (.r hfOff) (.r hfI))) = e.2.2 by
            rw [ev_ld eOffI2, show τ2.arr = τ1.arr from rfl, hPhArr]) (by omega)
        set τ3 := τ2.set hfPh e.2.2
        set g := (a * e.2.1 + c0 + cr) % P
        have haw_lt : a * e.2.1 < P * P := Nat.mul_lt_mul'' haP he_bd.2.1
        have eG : ev E τ3 (.bin .rem (.bin .add (.bin .add (.bin .mul (.r hfA) (.r hfW)) (.r hfC0)) (.r hfCr)) (.r hsP)) = g :=
          ev_rem (ev_add (ev_add (ev_mul (ev_r' (by simp [τ3, τ2, τ1, τ0, rAτ]) (by omega))
            (ev_r' (by simp [τ3, τ2]) (by omega)) (by omega))
            (ev_r' (by simp [τ3, τ2, τ1, τ0, rC0τ]) (by omega)) (by omega))
            (ev_r' (by simp [τ3, τ2, τ1, τ0, rCrτ]) hcrw) (by omega))
            (ev_r' (by simp [τ3, τ2, τ1, τ0, rPτ]) hPw)
        have hgP : g < P := Nat.mod_lt _ hP
        have s3 := den_asg_eq (E := E) (σ := τ3) (x := hfG) (by simp [sf]) eG (by omega)
        set τ4 := τ3.set hfG g
        have hg2κ : g * 2 ^ κ < 2 ^ E.w := lt_of_le_of_lt (Nat.mul_le_mul_right _ hgP.le) hP2κw
        set pbin := (g * 2 ^ κ) / P
        set rem := (g * 2 ^ κ) % P
        have hpbin_lt : pbin < 2 ^ κ :=
          (Nat.div_lt_iff_lt_mul hP).mpr (by simpa [Nat.mul_comm] using Nat.mul_lt_mul_of_pos_right hgP (by positivity : 0 < 2 ^ κ))
        have s4 := den_asg_eq (E := E) (σ := τ4) (x := hfPbin) (e := .bin .div (.bin .mul (.r hfG) (.r hfP2K)) (.r hsP)) (by simp [sf])
          (ev_div (ev_mul (ev_r' (by simp [τ4]) (by omega)) (ev_r' (by simp [τ4, τ3, τ2, τ1, τ0, rP2Kτ]) h2κw) hg2κ)
            (ev_r' (by simp [τ4, τ3, τ2, τ1, τ0, rPτ]) hPw)) (by omega)
        set τ5 := τ4.set hfPbin pbin
        have s5 := den_asg_eq (E := E) (σ := τ5) (x := hfRem) (e := .bin .rem (.bin .mul (.r hfG) (.r hfP2K)) (.r hsP)) (by simp [sf])
          (ev_rem (ev_mul (ev_r' (by simp [τ5, τ4]) (by omega)) (ev_r' (by simp [τ5, τ4, τ3, τ2, τ1, τ0, rP2Kτ]) h2κw) hg2κ)
            (ev_r' (by simp [τ5, τ4, τ3, τ2, τ1, τ0, rPτ]) hPw)) (by have := Nat.mod_lt (g * 2 ^ κ) hP; omega)
        set τ6 := τ5.set hfRem rem
        have eMz : ev E τ6 (.r hfM) = zenc E.w (m : ℤ) := by
          rw [ev_r' (by simp [τ6, τ5, τ4, τ3, τ2, τ1, τ0, rMτ]) hmw, zenc_natCast E.w m hmw]
        have eRemz : ev E τ6 (.r hfRem) = zenc E.w (rem : ℤ) := by
          have hrl : rem < 2 ^ E.w := by have := Nat.mod_lt (g * 2 ^ κ) hP; omega
          rw [ev_r' (by simp [τ6]) hrl, zenc_natCast E.w rem hrl]
        have eT1 : ev E τ6 (.bin .mul (.bin .mul (.r hsTwopi) (.r hfM)) (.r hfRem)) =
            zenc E.w (twopiF F * (m : ℤ) * (rem : ℤ)) :=
          ev_zmul (ev_zmul (ev_zr (z := twopiF F) (by simp [τ6, τ5, τ4, τ3, τ2, τ1, τ0, rTPτ])) eMz) eRemz
        have s6 := den_asg_eq (E := E) (σ := τ6) (x := hfT1) (by simp [sf]) eT1 (zenc_lt _ _)
        set τ7 := τ6.set hfT1 (zenc E.w (twopiF F * (m : ℤ) * (rem : ℤ)))
        have s7 := den_asg_eq (E := E) (σ := τ7) (x := hfDen) (e := .bin .mul (.r hsP) (.r hfP2K)) (by simp [sf])
          (ev_mul (ev_r' (by simp [τ7, τ6, τ5, τ4, τ3, τ2, τ1, τ0, rPτ]) hPw)
            (ev_r' (by simp [τ7, τ6, τ5, τ4, τ3, τ2, τ1, τ0, rP2Kτ]) h2κw) hP2κw) hP2κw
        set τ8 := τ7.set hfDen (P * 2 ^ κ)
        have htp := twopiF_nonneg_and_le hF16
        have hu_prod_bd : |twopiF F * (m : ℤ) * (rem : ℤ)| < 2 ^ (E.w - 2) := by
          rw [abs_of_nonneg (mul_nonneg (mul_nonneg htp.1 (Int.natCast_nonneg m)) (Int.natCast_nonneg rem))]
          have hrP : (rem : ℤ) ≤ (P : ℤ) := by exact_mod_cast (Nat.mod_lt _ hP).le
          have h1 := mul_le_mul (mul_le_mul_of_nonneg_right htp.2 (Int.natCast_nonneg m)) hrP (Int.natCast_nonneg rem) (by positivity)
          linarith only [h1, hUProd]
        obtain ⟨cs8, s8, hcs8⟩ := sdivC_den E (by omega) hfU hfT1 hfDen fH τ8
          (twopiF F * (m : ℤ) * (rem : ℤ)) (P * 2 ^ κ)
          (by simp [τ8, τ7]) (by simp [τ8]) (by positivity) hP2κ
          (by simp [τ8, τ7, τ6, τ5, τ4, τ3, τ2, τ1, τ0, hxτ.rH])
          (by rw [abs_lt] at hu_prod_bd; linarith only [hu_prod_bd.1])
          (by rw [abs_lt] at hu_prod_bd; linarith only [hu_prod_bd.2])
        set uF : ℤ := (twopiF F * (m : ℤ) * (rem : ℤ)) / ((P : ℤ) * (2 : ℤ) ^ κ)
        have hcastDen : ((P * 2 ^ κ : ℕ) : ℤ) = (P : ℤ) * (2 : ℤ) ^ κ := by push_cast; rfl
        rw [hcastDen] at s8
        set τ9 := τ8.set hfU (zenc E.w uF)
        set ang := ((e.2.2 % Q) * (2 ^ F / Q) + ((b * e.2.1 + g * (q0 * m)) % P) * 2 ^ F / P) % 2 ^ F
        have hbw_lt : b * e.2.1 < P * P := Nat.mul_lt_mul'' hbP he_bd.2.1
        have hgq0m_lt : g * (q0 * m) < P * P := lt_of_le_of_lt (Nat.mul_le_mul_left g hq0mP) (Nat.mul_lt_mul_of_pos_right hgP hP)
        have hsum_lt : b * e.2.1 + g * (q0 * m) < 2 ^ E.w := by omega
        have hmodF_lt : ((b * e.2.1 + g * (q0 * m)) % P) * 2 ^ F < 2 ^ E.w := by
          have h1 : ((b * e.2.1 + g * (q0 * m)) % P) * 2 ^ F ≤ P * 2 ^ F :=
            Nat.mul_le_mul_right _ (Nat.mod_lt _ hP).le
          have h2 : P * 2 ^ F ≤ 2 * P * 2 ^ F := Nat.mul_le_mul_right _ (by omega)
          omega
        have hQpart : (e.2.2 % Q) * (2 ^ F / Q) ≤ 2 ^ F := by
          calc (e.2.2 % Q) * (2 ^ F / Q) ≤ Q * (2 ^ F / Q) := Nat.mul_le_mul_right _ (Nat.mod_lt _ hQ).le
            _ = 2 ^ F := Nat.mul_div_cancel' hQdiv
        have hPpart : ((b * e.2.1 + g * (q0 * m)) % P) * 2 ^ F / P ≤ 2 ^ F :=
          Nat.div_le_of_le_mul (Nat.mul_le_mul_right _ (Nat.mod_lt _ hP).le)
        have h2QF : 2 * 2 ^ F < 2 ^ E.w := by
          have h1 : 2 * 2 ^ F ≤ 2 * P * 2 ^ F := Nat.mul_le_mul_right _ (by omega)
          omega
        have eAng : ev E τ9 (.bin .rem
            (.bin .add (.bin .mul (.bin .rem (.r hfPh) (.r hsQmod)) (.r hsQShift))
              (.bin .div (.bin .mul (.bin .rem
                (.bin .add (.bin .mul (.r hfB) (.r hfW))
                  (.bin .mul (.r hfG) (.bin .mul (.r hfQ0) (.r hfM)))) (.r hsP)) (.r fQ)) (.r hsP)))
            (.r fQ)) = ang :=
          ev_rem (ev_add (ev_mul (ev_rem (ev_r' (by simp [τ9, τ8, τ7, τ6, τ5, τ4, τ3]) (by omega))
            (ev_r' (by simp [τ9, τ8, τ7, τ6, τ5, τ4, τ3, τ2, τ1, τ0, rQτ]) hQw))
            (ev_r' (by simp [τ9, τ8, τ7, τ6, τ5, τ4, τ3, τ2, τ1, τ0, rQShτ]) hQShw) (by omega))
            (ev_div (ev_mul (ev_rem (ev_add
              (ev_mul (ev_r' (by simp [τ9, τ8, τ7, τ6, τ5, τ4, τ3, τ2, τ1, τ0, rBτ]) (by omega))
                (ev_r' (by simp [τ9, τ8, τ7, τ6, τ5, τ4, τ3, τ2]) (by omega)) (by omega))
              (ev_mul (ev_r' (by simp [τ9, τ8, τ7, τ6, τ5, τ4]) (by omega))
                (ev_mul (ev_r' (by simp [τ9, τ8, τ7, τ6, τ5, τ4, τ3, τ2, τ1, τ0, rQ0τ]) hQ0w)
                  (ev_r' (by simp [τ9, τ8, τ7, τ6, τ5, τ4, τ3, τ2, τ1, τ0, rMτ]) hmw) (by omega))
                (by omega)) hsum_lt)
              (ev_r' (by simp [τ9, τ8, τ7, τ6, τ5, τ4, τ3, τ2, τ1, τ0, rPτ]) hPw))
              (ev_r' (by simp [τ9, τ8, τ7, τ6, τ5, τ4, τ3, τ2, τ1, τ0, hxτ.rQ]) hQlt) hmodF_lt)
              (ev_r' (by simp [τ9, τ8, τ7, τ6, τ5, τ4, τ3, τ2, τ1, τ0, rPτ]) hPw))
            (by omega))
            (ev_r' (by simp [τ9, τ8, τ7, τ6, τ5, τ4, τ3, τ2, τ1, τ0, hxτ.rQ]) hQlt)
        have hang_lt : ang < 2 ^ E.w := lt_trans (Nat.mod_lt _ (by positivity)) hQlt
        have s9 := den_asg_eq (E := E) (σ := τ9) (x := hfAng) (by simp [sf]) eAng hang_lt
        set τ10 := τ9.set hfAng ang
        have s10 := den_asg_eq (E := E) (σ := τ10) (x := ey) (e := .r hfAng) (by simp [sf]) (ev_r' (by simp [τ10]) hang_lt) hang_lt
        set τ11 := τ10.set ey ang
        have hx11 : FixH E τ11 F F := hxτ.of (by simp [τ11, τ10, τ9, τ8, τ7, τ6, τ5, τ4, τ3, τ2, τ1, τ0])
          (by simp [τ11, τ10, τ9, τ8, τ7, τ6, τ5, τ4, τ3, τ2, τ1, τ0])
          (by simp [τ11, τ10, τ9, τ8, τ7, τ6, τ5, τ4, τ3, τ2, τ1, τ0])
          (by simp [τ11, τ10, τ9, τ8, τ7, τ6, τ5, τ4, τ3, τ2, τ1, τ0])
        have hT11 : TabP E 9 10 F F τ11 := fun m hm => by
          have h9 : τ11.arr 9 = σ.arr 9 := hArrτ 9 (by decide) (by decide) (by decide) (by decide)
          have h10 : τ11.arr 10 = σ.arr 10 := hArrτ 10 (by decide) (by decide) (by decide) (by decide)
          rw [h9, h10]; exact hT m hm
        obtain ⟨τ12, cE, s11, hcE, hE1, hE2, hFrE, hArrE, hPosE⟩ :=
          expC_den E τ11 9 10 F F ang hx11 hT11 hAF (by simp [τ11]) hang_lt
        have hKeepE : ∀ v ∈ [fF, fQ, fH, fL, hsP, hsQmod, hsQShift, hsTwopi, hfOff, hfR, hfM, hfQ0, hfP2K,
            hfA, hfB, hfC0, hfCr, hfI, hfSg, hfPbin, hfU], v ∉ wr (expC 9 10) := by decide +kernel
        have fE : ∀ v ∈ [fF, fQ, fH, fL, hsP, hsQmod, hsQShift, hsTwopi, hfOff, hfR, hfM, hfQ0, hfP2K,
            hfA, hfB, hfC0, hfCr, hfI, hfSg, hfPbin, hfU], τ12.reg v = τ11.reg v :=
          fun v hv => hFrE v (hKeepE v hv)
        set β0 := expA F F ang
        set β : ℤ × ℤ := if e.1 = 0 then β0 else (-β0.1, -β0.2)
        have rSg12 : τ12.reg hfSg = e.1 := by simp [fE hfSg (by simp), τ11, τ10, τ9, τ8, τ7, τ6, τ5, τ4, τ3, τ2, τ1]
        have s12_ex : ∃ c12, den E (.ite (.r hfSg) (.k 1)
            (.seq (.asg hfB1 (.r ez1)) (.asg hfB2 (.r ez2)))
            (.seq (.asg hfB1 (.bin .sub (.k 0) (.r ez1))) (.asg hfB2 (.bin .sub (.k 0) (.r ez2))))) τ12 =
            (.ok ((τ12.set hfB1 (zenc E.w β.1)).set hfB2 (zenc E.w β.2)), c12) ∧ c12 ≤ 20 := by
          by_cases he0 : e.1 = 0
          · have p1 := den_asg_eq (E := E) (σ := τ12) (x := hfB1) (e := .r ez1) (by simp [sf]) (ev_zr hE1) (zenc_lt _ _)
            have p2 := den_asg_eq (E := E) (σ := τ12.set hfB1 (zenc E.w β0.1)) (x := hfB2) (e := .r ez2) (by simp [sf])
              (ev_zr (z := β0.2) (by simp [hE2, β0])) (zenc_lt _ _)
            have hite : den E (.ite (.r hfSg) (.k 1)
                (.seq (.asg hfB1 (.r ez1)) (.asg hfB2 (.r ez2)))
                (.seq (.asg hfB1 (.bin .sub (.k 0) (.r ez1))) (.asg hfB2 (.bin .sub (.k 0) (.r ez2))))) τ12 =
                (.ok ((τ12.set hfB1 (zenc E.w β0.1)).set hfB2 (zenc E.w β0.2)),
                  ecost (.r hfSg) + ecost (.k 1) + 1 + (ecost (.r ez1) + 1 + (ecost (.r ez2) + 1))) := by
              rw [den_ite_lt (by simp [sf]) (by simp [sf]) (ev_r' rSg12 he_bd.1) (ev_k h1w) (by omega), den_seq p1 p2]
            refine ⟨_, by simpa [β, he0] using hite, by simp [ecost_r, ecost_k, cc_one]⟩
          · have eZ0 : ev E τ12 (.k 0) = zenc E.w (0 : ℤ) := by
              rw [ev_k (by omega)]; exact zenc_natCast E.w 0 (by positivity)
            have eN1 : ev E τ12 (.bin .sub (.k 0) (.r ez1)) = zenc E.w (-β0.1) := by
              simpa only [zero_sub] using ev_zsub eZ0 (ev_zr hE1)
            have p1 := den_asg_eq (E := E) (σ := τ12) (x := hfB1) (by simp [sf]) eN1 (zenc_lt _ _)
            have eZ0' : ev E (τ12.set hfB1 (zenc E.w (-β0.1))) (.k 0) = zenc E.w (0 : ℤ) := by
              rw [ev_k (by omega)]; exact zenc_natCast E.w 0 (by positivity)
            have eN2 : ev E (τ12.set hfB1 (zenc E.w (-β0.1))) (.bin .sub (.k 0) (.r ez2)) = zenc E.w (-β0.2) := by
              simpa only [zero_sub] using ev_zsub eZ0' (ev_zr (z := β0.2) (by simp [hE2, β0]))
            have p2 := den_asg_eq (E := E) (σ := τ12.set hfB1 (zenc E.w (-β0.1))) (x := hfB2) (by simp [sf]) eN2 (zenc_lt _ _)
            have hite : den E (.ite (.r hfSg) (.k 1)
                (.seq (.asg hfB1 (.r ez1)) (.asg hfB2 (.r ez2)))
                (.seq (.asg hfB1 (.bin .sub (.k 0) (.r ez1))) (.asg hfB2 (.bin .sub (.k 0) (.r ez2))))) τ12 =
                (.ok ((τ12.set hfB1 (zenc E.w (-β0.1))).set hfB2 (zenc E.w (-β0.2))),
                  ecost (.r hfSg) + ecost (.k 1) + 2 + (ecost (.bin .sub (.k 0) (.r ez1)) + 1 + (ecost (.bin .sub (.k 0) (.r ez2)) + 1))) := by
              rw [den_ite_ge (by simp [sf]) (by simp [sf]) (ev_r' rSg12 he_bd.1) (ev_k h1w) (by omega), den_seq p1 p2]
            refine ⟨_, by simpa [β, he0] using hite, by simp [ecost_bin, ecost_r, ecost_k, cc_zero, cc_one]⟩
        obtain ⟨c12, s12, hc12⟩ := s12_ex
        set τ13 := (τ12.set hfB1 (zenc E.w β.1)).set hfB2 (zenc E.w β.2)
        have rI13 : τ13.reg hfI = i := by simp [τ13, fE hfI (by simp), τ11, τ10, τ9, τ8, τ7, τ6, τ5, τ4, τ3, τ2, τ1, τ0]
        have s13 := den_sto_eq (E := E) (σ := τ13) (a := aHsTermP) (i := .r hfI) (v := .r hfPbin) (by simp [sf]) (by simp [sf])
          (ev_r' rI13 (by omega))
          (ev_r' (show τ13.reg hfPbin = pbin by simp [τ13, fE hfPbin (by simp), τ11, τ10, τ9, τ8, τ7, τ6, τ5]) (by omega)) hAi
        set τ14 := τ13.setA aHsTermP i pbin
        have s14 := den_sto_eq (E := E) (σ := τ14) (a := aHsTermU) (i := .r hfI) (v := .r hfU) (by simp [sf]) (by simp [sf])
          (ev_r' (by simp [τ14, rI13]) (by omega))
          (ev_zr (z := uF) (by simp [τ14, τ13, fE hfU (by simp), τ11, τ10, τ9])) hAi
        set τ15 := τ14.setA aHsTermU i (zenc E.w uF)
        have s15 := den_sto_eq (E := E) (σ := τ15) (a := aHsTermRe) (i := .r hfI) (v := .r hfB1) (by simp [sf]) (by simp [sf])
          (ev_r' (by simp [τ15, τ14, rI13]) (by omega))
          (ev_zr (z := β.1) (by simp [τ15, τ14, τ13])) hAi
        set τ16 := τ15.setA aHsTermRe i (zenc E.w β.1)
        have s16 := den_sto_eq (E := E) (σ := τ16) (a := aHsTermIm) (i := .r hfI) (v := .r hfB2) (by simp [sf]) (by simp [sf])
          (ev_r' (by simp [τ16, τ15, τ14, rI13]) (by omega))
          (ev_zr (z := β.2) (by simp [τ16, τ15, τ14, τ13])) hAi
        set τ17 := τ16.setA aHsTermIm i (zenc E.w β.2)
        have hd_in := den_seq s1 (den_seq s2 (den_seq s3 (den_seq s4 (den_seq s5 (den_seq s6
          (den_seq s7 (den_seq s8 (den_seq s9 (den_seq s10 (den_seq s11 (den_seq s12 (den_seq s13
            (den_seq s14 (den_seq s15 s16))))))))))))))
        have hite : den E (.ite (.r hfSg) (.k 2) tRem tZero) τ1 = (.ok τ17,
            ecost (.r hfSg) + ecost (.k 2) + 1 + (den E tRem τ1).2) := by
          rw [den_ite_lt (by simp [sf]) (by simp [sf]) (ev_r' (by simp [τ1]) he_bd.1) (ev_k h2w) hsg, hd_in]
        have hd_body := den_seq s0 hite
        rw [hd_in] at hd_body
        have hArr13 : τ13.arr = τ.arr := by simp [τ13, hArrE, τ11, τ10, τ9, τ8, τ7, τ6, τ5, τ4, τ3, τ2, τ1, τ0]
        refine ⟨τ17, _, hd_body, ?_,
          hx11.of (by simp [τ17, τ16, τ15, τ14, τ13, fE fF (by simp)]) (by simp [τ17, τ16, τ15, τ14, τ13, fE fQ (by simp)])
            (by simp [τ17, τ16, τ15, τ14, τ13, fE fH (by simp)]) (by simp [τ17, τ16, τ15, τ14, τ13, fE fL (by simp)]),
          by simp [τ17, τ16, τ15, τ14, τ13, fE hsP (by simp), τ11, τ10, τ9, τ8, τ7, τ6, τ5, τ4, τ3, τ2, τ1, τ0, rPτ],
          by simp [τ17, τ16, τ15, τ14, τ13, fE hsQmod (by simp), τ11, τ10, τ9, τ8, τ7, τ6, τ5, τ4, τ3, τ2, τ1, τ0, rQτ],
          by simp [τ17, τ16, τ15, τ14, τ13, fE hsQShift (by simp), τ11, τ10, τ9, τ8, τ7, τ6, τ5, τ4, τ3, τ2, τ1, τ0, rQShτ],
          by simp [τ17, τ16, τ15, τ14, τ13, fE hsTwopi (by simp), τ11, τ10, τ9, τ8, τ7, τ6, τ5, τ4, τ3, τ2, τ1, τ0, rTPτ],
          by simp [τ17, τ16, τ15, τ14, τ13, fE hfOff (by simp), τ11, τ10, τ9, τ8, τ7, τ6, τ5, τ4, τ3, τ2, τ1, τ0, rOffτ],
          by simp [τ17, τ16, τ15, τ14, τ13, fE hfR (by simp), τ11, τ10, τ9, τ8, τ7, τ6, τ5, τ4, τ3, τ2, τ1, τ0, rRτ],
          by simp [τ17, τ16, τ15, τ14, τ13, fE hfM (by simp), τ11, τ10, τ9, τ8, τ7, τ6, τ5, τ4, τ3, τ2, τ1, τ0, rMτ],
          by simp [τ17, τ16, τ15, τ14, τ13, fE hfQ0 (by simp), τ11, τ10, τ9, τ8, τ7, τ6, τ5, τ4, τ3, τ2, τ1, τ0, rQ0τ],
          by simp [τ17, τ16, τ15, τ14, τ13, fE hfP2K (by simp), τ11, τ10, τ9, τ8, τ7, τ6, τ5, τ4, τ3, τ2, τ1, τ0, rP2Kτ],
          by simp [τ17, τ16, τ15, τ14, τ13, fE hfA (by simp), τ11, τ10, τ9, τ8, τ7, τ6, τ5, τ4, τ3, τ2, τ1, τ0, rAτ],
          by simp [τ17, τ16, τ15, τ14, τ13, fE hfB (by simp), τ11, τ10, τ9, τ8, τ7, τ6, τ5, τ4, τ3, τ2, τ1, τ0, rBτ],
          by simp [τ17, τ16, τ15, τ14, τ13, fE hfC0 (by simp), τ11, τ10, τ9, τ8, τ7, τ6, τ5, τ4, τ3, τ2, τ1, τ0, rC0τ],
          by simp [τ17, τ16, τ15, τ14, τ13, fE hfCr (by simp), τ11, τ10, τ9, τ8, τ7, τ6, τ5, τ4, τ3, τ2, τ1, τ0, rCrτ],
          ?_,
          fun ar h1 h2 h3 h4 => by funext p; simp [τ17, τ16, τ15, τ14, St.setA_arr, h1, h2, h3, h4, hArr13, congrFun (hArrτ ar h1 h2 h3 h4) p],
          by simp [τ17, τ16, τ15, τ14, τ13, hPosE, τ11, τ10, τ9, τ8, τ7, τ6, τ5, τ4, τ3, τ2, τ1, τ0, hPosτ]⟩
        · simp only [ecost_bin, ecost_ld, ecost_r, ecost_k, cc_two]; nlinarith only [hcs8, hcE, hc12]
        · intro i' hi' hi'lim
          by_cases hii : i' = i
          · subst hii
            have hsg' : sk[i'].1 = 0 ∨ sk[i'].1 = 1 := hsg_or
            dsimp only [makeTermRem]; rw [if_pos hsg']
            simp only [τ17, τ16, τ15, τ14, St.setA_arr,
              show aHsTermP ≠ aHsTermIm from by decide, show aHsTermP ≠ aHsTermRe from by decide,
              show aHsTermP ≠ aHsTermU from by decide, show aHsTermU ≠ aHsTermIm from by decide,
              show aHsTermU ≠ aHsTermRe from by decide, show aHsTermRe ≠ aHsTermIm from by decide,
              ite_true, ite_false, and_self, false_and]
            exact ⟨rfl, rfl, rfl, rfl⟩
          · have hp := hPrev i' hi' (by omega)
            simp [τ17, τ16, τ15, τ14, St.setA_arr, hii, hArr13, hp]
      · have hsg_not : ¬ (e.1 = 0 ∨ e.1 = 1) := by omega
        have s1 := den_sto_eq (E := E) (σ := τ1) (a := aHsTermP) (i := .r hfI) (v := .k 0) (by simp [sf]) (by simp [sf])
          (ev_r' (by simp [τ1, τ0]) (by omega)) (ev_k (by omega)) hAi
        set τ2 := τ1.setA aHsTermP i 0
        have s2 := den_sto_eq (E := E) (σ := τ2) (a := aHsTermU) (i := .r hfI) (v := .k 0) (by simp [sf]) (by simp [sf])
          (ev_r' (by simp [τ2, τ1, τ0]) (by omega)) (ev_k (by omega)) hAi
        set τ3 := τ2.setA aHsTermU i 0
        have s3 := den_sto_eq (E := E) (σ := τ3) (a := aHsTermRe) (i := .r hfI) (v := .k 0) (by simp [sf]) (by simp [sf])
          (ev_r' (by simp [τ3, τ2, τ1, τ0]) (by omega)) (ev_k (by omega)) hAi
        set τ4 := τ3.setA aHsTermRe i 0
        have s4 := den_sto_eq (E := E) (σ := τ4) (a := aHsTermIm) (i := .r hfI) (v := .k 0) (by simp [sf]) (by simp [sf])
          (ev_r' (by simp [τ4, τ3, τ2, τ1, τ0]) (by omega)) (ev_k (by omega)) hAi
        set τ5 := τ4.setA aHsTermIm i 0
        have hd_else := den_seq s1 (den_seq s2 (den_seq s3 s4))
        have hd_body : den E body τ0 = (.ok τ5,
            ecost (.ld aHsSkSg (.bin .add (.r hfOff) (.r hfI))) + 1 +
              (ecost (.r hfSg) + ecost (.k 2) + 2 +
                (ecost (.r hfI) + ecost (.k 0) + 3 +
                  (ecost (.r hfI) + ecost (.k 0) + 3 +
                    (ecost (.r hfI) + ecost (.k 0) + 3 + (ecost (.r hfI) + ecost (.k 0) + 3)))))) := by
          dsimp only [body]
          rw [den_seq_ok s0, den_ite_ge (by simp [sf]) (by simp [sf]) (ev_r' (by simp [τ1]) he_bd.1) (ev_k h2w) hsg, hd_else]
        refine ⟨τ5, _, hd_body, by simp only [ecost_bin, ecost_ld, ecost_r, ecost_k, cc_zero, cc_two]; omega,
          hxτ.of (by simp [τ5, τ4, τ3, τ2, τ1, τ0]) (by simp [τ5, τ4, τ3, τ2, τ1, τ0])
            (by simp [τ5, τ4, τ3, τ2, τ1, τ0]) (by simp [τ5, τ4, τ3, τ2, τ1, τ0]),
          by simp [τ5, τ4, τ3, τ2, τ1, τ0, rPτ], by simp [τ5, τ4, τ3, τ2, τ1, τ0, rQτ],
          by simp [τ5, τ4, τ3, τ2, τ1, τ0, rQShτ], by simp [τ5, τ4, τ3, τ2, τ1, τ0, rTPτ],
          by simp [τ5, τ4, τ3, τ2, τ1, τ0, rOffτ], by simp [τ5, τ4, τ3, τ2, τ1, τ0, rRτ],
          by simp [τ5, τ4, τ3, τ2, τ1, τ0, rMτ], by simp [τ5, τ4, τ3, τ2, τ1, τ0, rQ0τ],
          by simp [τ5, τ4, τ3, τ2, τ1, τ0, rP2Kτ], by simp [τ5, τ4, τ3, τ2, τ1, τ0, rAτ],
          by simp [τ5, τ4, τ3, τ2, τ1, τ0, rBτ], by simp [τ5, τ4, τ3, τ2, τ1, τ0, rC0τ],
          by simp [τ5, τ4, τ3, τ2, τ1, τ0, rCrτ], ?_,
          fun ar h1 h2 h3 h4 => by funext p; simp [τ5, τ4, τ3, τ2, τ1, τ0, St.setA_arr, h1, h2, h3, h4, congrFun (hArrτ ar h1 h2 h3 h4) p],
          by simp [τ5, τ4, τ3, τ2, τ1, τ0, hPosτ]⟩
        intro i' hi' hi'lim
        by_cases hii : i' = i
        · subst hii; simp [makeTermRem, hsg_not, τ5, τ4, τ3, τ2, St.setA_arr, zenc, e]
        · have hp := hPrev i' hi' (by omega)
          simp [τ5, τ4, τ3, τ2, τ1, τ0, St.setA_arr, hii, hp])
  rw [rR] at d1 hc1 hIR1
  set τ2 := τ1.set hfI sk.length
  have hd : den E hsBuildRemC σ = (.ok τ2, c1) := d1
  have hcost : c1 ≤ sk.length * (130 * F + 200) + 10 := by
    have := Nat.mul_le_mul_left sk.length (show 130 * F + 195 + 3 ≤ 130 * F + 200 by omega)
    omega
  refine ⟨τ2, c1, hd, hcost,
    fun i hi => by simpa [τ2] using hIR1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 i hi hi,
    hIR1.1.of (by simp [τ2]) (by simp [τ2]) (by simp [τ2]) (by simp [τ2]),
    fun y hy => den_frame hsBuildRemC σ _ (by rw [hd]) y hy,
    fun ar h1 h2 h3 h4 => by simpa [τ2] using hIR1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ar h1 h2 h3 h4,
    by simp [τ2, hIR1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2]⟩

set_option maxHeartbeats 800000 in
theorem hsNufftBucketsC_den (σ : St) (F κ P Q K m M_tay a b c0 cr off ubase : ℕ)
    (sk : List (ℕ × ℕ × ℕ)) (hm_pos : 0 < m) (hm4 : 4 * m ≤ 2 ^ κ) (hm_le : m ≤ 2 ^ κ)
    (hx : FixH E σ F F) (hT : TabP E 9 10 F F σ)
    (hF16 : 16 ≤ F) (hκF : κ ≤ F) (h60κ : 60 * κ * κ ≤ 2 ^ F)
    (hP : 0 < P) (hQ : 0 < Q) (hQdiv : Q ∣ 2 ^ F) (hKP : K ≤ P)
    (hε : 30 * (F : ℝ) / 2 ^ F + 7 / 2 ^ F ≤ 1 / (2 * (P : ℝ)))
    (hAF : E.A * (F + 2) ≤ 2 ^ (E.w - 1))
    (hAκ : E.A * (2 ^ κ + 1) ≤ 2 ^ (E.w - 1))
    (hASk : E.A * (off + sk.length + 1) ≤ 2 ^ (E.w - 1))
    (hAR : E.A * (sk.length + 1) ≤ 2 ^ (E.w - 1))
    (hAU : E.A * (ubase + m + 1) ≤ 2 ^ (E.w - 1))
    (hPP : 2 * (P * P) + P + cr < 2 ^ E.w) (hP2κ : P * 2 ^ κ < 2 ^ (E.w - 2))
    (h2PF : 2 * P * 2 ^ F < 2 ^ E.w) (hQ0P : (K / m) * P < 2 ^ E.w) (hQ0F : (K / m) * 2 ^ F < 2 ^ E.w)
    (hQ2 : 2 ^ F < 2 ^ (E.w - 2)) (hF2 : 2 ^ (2 * F + 4) < 2 ^ (E.w - 2))
    (hMT2 : (M_tay + 1) * 2 ^ F < 2 ^ (E.w - 2))
    (hLPW : (2 * (P : ℤ) + 1) * (2 : ℤ) ^ (2 * F + 2) < 2 ^ (E.w - 2))
    (hUProd : 8 * (2 : ℤ) ^ F * (m : ℤ) * (P : ℤ) < 2 ^ (E.w - 2))
    (hCmulBd : 2 * (2 ^ (F + 1) * ((2 * ((K / m : ℕ) : ℤ) + 3) * 2 ^ F)) < 2 ^ (E.w - 2))
    (hBM : 2 * ((2 * ((sk.length : ℤ) * (2 * (2 * (8 * (((K / m : ℕ) : ℤ) + 1) * (2 : ℤ) ^ F) + (M_tay : ℤ)))) + 4 * (2 : ℤ) ^ κ) * 2 ^ (F + 1)) < 2 ^ (E.w - 2))
    (hStepBd : (2 * (8 * (((K / m : ℕ) : ℤ) + 1) * (2 : ℤ) ^ F) + (M_tay : ℤ)) * (2 * (2 : ℤ) ^ F) < 2 ^ (E.w - 2))
    (hHPowBd : (2 : ℤ) ^ F * (m : ℤ) < 2 ^ (E.w - 2))
    (hBktBd : ∀ h : Fin m,
      |(nufftBucketsF F κ P Q K m M_tay a b c0 cr hm_le sk h).1| < 2 ^ (E.w - 2) ∧
      |(nufftBucketsF F κ P Q K m M_tay a b c0 cr hm_le sk h).2| < 2 ^ (E.w - 2))
    (hOffR : off + sk.length < 2 ^ E.w) (hUbm : ubase + m < 2 ^ E.w) (hcrw : cr < 2 ^ E.w)
    (haP : a < P) (hbP : b < P) (hc0P : c0 < P)
    (hSkBd : ∀ e ∈ sk, e.1 < 2 ^ E.w ∧ e.2.1 < P ∧ e.2.2 < Q)
    (rP : σ.reg hsP = P) (rQ : σ.reg hsQmod = Q) (rQSh : σ.reg hsQShift = 2 ^ F / Q)
    (rTwoPi : σ.reg hsTwopi = zenc E.w (twopiF F))
    (rOff : σ.reg hfOff = off) (rR : σ.reg hfR = sk.length)
    (rKlen : σ.reg hfKlen = K) (rM : σ.reg hfM = m) (rK : σ.reg hfK = κ) (rMT : σ.reg hfMTay = M_tay)
    (rA : σ.reg hfA = a) (rB : σ.reg hfB = b) (rC0 : σ.reg hfC0 = c0) (rCr : σ.reg hfCr = cr)
    (rUB : σ.reg hfUBase = ubase)
    (hSkArr : ∀ (i : ℕ) (hi : i < sk.length),
      σ.arr aHsSkSg (off + i) = (sk[i]).1 ∧ σ.arr aHsSkW (off + i) = (sk[i]).2.1 ∧
      σ.arr aHsSkPh (off + i) = (sk[i]).2.2) :
    ∃ τ c, den E hsNufftBucketsC σ = (.ok τ, c) ∧
      c ≤ sk.length * (580 * F + 700) +
        2 * M_tay * (κ * (2 ^ κ * (105 * κ + 420) + 80) + 25 * 2 ^ κ + 150 * m + 160 * sk.length + 120) +
        200 * m + 200 ∧
      (∀ h : Fin m,
        let z := shiftDivF F (nufftBucketsF F κ P Q K m M_tay a b c0 cr hm_le sk h)
        τ.arr aHsURe (ubase + h.val) = zenc E.w z.1 ∧
        τ.arr aHsUIm (ubase + h.val) = zenc E.w z.2) ∧
      (∀ j, (j < ubase ∨ ubase + m ≤ j) → τ.arr aHsURe j = σ.arr aHsURe j ∧ τ.arr aHsUIm j = σ.arr aHsUIm j) ∧
      FixH E τ F F ∧
      (∀ y, y ∉ wr hsNufftBucketsC → τ.reg y = σ.reg y) ∧
      (∀ ar, ar ≠ aHsTermP → ar ≠ aHsTermU → ar ≠ aHsTermRe → ar ≠ aHsTermIm →
        ar ≠ aHsFft0Re → ar ≠ aHsFft0Im → ar ≠ aHsFft1Re → ar ≠ aHsFft1Im →
        ar ≠ aHsOutRe → ar ≠ aHsOutIm → ar ≠ aHsHPow →
        ar ≠ aHsBktRe → ar ≠ aHsBktIm → ar ≠ aHsURe → ar ≠ aHsUIm → τ.arr ar = σ.arr ar) ∧
      τ.pos = σ.pos := by
  have hw := hx.hw
  have h1w : 1 < 2 ^ E.w := Nat.one_lt_two_pow (by omega)
  have hQlt : 2 ^ F < 2 ^ E.w := Nat.pow_lt_pow_right (by norm_num) (by omega)
  have hPw : P < 2 ^ E.w := by nlinarith [Nat.one_le_two_pow (n := F)]
  have hKw : K < 2 ^ E.w := by omega
  have h2κw : 2 ^ κ < 2 ^ E.w := by
    have h1 : 2 ^ κ ≤ P * 2 ^ κ := Nat.le_mul_of_pos_left _ hP
    have h2 : 2 ^ (E.w - 2) < 2 ^ E.w := Nat.pow_lt_pow_right (by norm_num) (by omega)
    omega
  have hm2 : m < 2 ^ (E.w - 2) := by
    have h1 : m ≤ P * 2 ^ κ := le_trans hm_le (Nat.le_mul_of_pos_left _ hP)
    omega
  have hmw : m < 2 ^ E.w := lt_of_le_of_lt hm_le h2κw
  have hκlt : κ < 2 ^ E.w := lt_trans Nat.lt_two_pow_self h2κw
  have hRw : sk.length < 2 ^ E.w := by omega
  have hAm : E.A * (m + 1) ≤ 2 ^ (E.w - 1) := le_trans (Nat.mul_le_mul_left _ (by omega)) hAκ
  set q0 := K / m
  set r0 := K % m
  have hq0w : q0 < 2 ^ E.w := lt_of_le_of_lt (Nat.div_le_self K m) hKw
  have hr0w : r0 < 2 ^ E.w := lt_trans (Nat.mod_lt K hm_pos) hmw
  -- Preamble
  have d0 := den_asg_eq (E := E) (σ := σ) (x := hfQ0) (e := .bin .div (.r hfKlen) (.r hfM)) (by simp [sf])
    (ev_div (ev_r' rKlen hKw) (ev_r' rM hmw)) hq0w
  set σ0 := σ.set hfQ0 q0
  have d1 := den_asg_eq (E := E) (σ := σ0) (x := hfR0) (e := .bin .rem (.r hfKlen) (.r hfM)) (by simp [sf])
    (ev_rem (ev_r' (by simp [σ0, rKlen]) hKw) (ev_r' (by simp [σ0, rM]) hmw)) hr0w
  set σ1 := σ0.set hfR0 r0
  have e2K : ev E σ1 (.bin .shl (.k 1) (.r hfK)) = 2 ^ κ := by
    have h1 := ev_shl (ev_k h1w) (ev_r' (show σ1.reg hfK = κ by simp [σ1, σ0, rK]) hκlt) (by rw [one_mul]; exact h2κw)
    rwa [one_mul] at h1
  have d2 := den_asg_eq (E := E) (σ := σ1) (x := hfP2K) (by simp [sf]) e2K h2κw
  set σ2 := σ1.set hfP2K (2 ^ κ)
  have d3 := den_asg_eq (E := E) (σ := σ2) (x := hfN) (e := .r hfP2K) (by simp [sf])
    (ev_r' (by simp [σ2]) h2κw) h2κw
  set σ3 := σ2.set hfN (2 ^ κ)
  -- Call 1: `hsBuildMainC` -> `hsNufft1DC`
  have hx3 : FixH E σ3 F F := hx.of (by simp [σ3, σ2, σ1, σ0]) (by simp [σ3, σ2, σ1, σ0])
    (by simp [σ3, σ2, σ1, σ0]) (by simp [σ3, σ2, σ1, σ0])
  obtain ⟨σ4, cBM, d4, hcBM, hMainT, hx4, hFrBM, hArrBM, hPosBM⟩ :=
    hsBuildMainC_den E σ3 F κ P Q m q0 a b c0 cr off sk hx3 (hT.of_arr (by simp [σ3, σ2, σ1, σ0]))
      hF16 hP hQ hQdiv hm4 hε hAF hASk hAR (by omega) hP2κ h2PF hQ0P hQ0F hQ2 hF2 hLPW hUProd hCmulBd
      hOffR hcrw haP hbP hc0P hSkBd
      (by simp [σ3, σ2, σ1, σ0, rP]) (by simp [σ3, σ2, σ1, σ0, rQ]) (by simp [σ3, σ2, σ1, σ0, rQSh])
      (by simp [σ3, σ2, σ1, σ0, rTwoPi]) (by simp [σ3, σ2, σ1, σ0, rOff]) (by simp [σ3, σ2, σ1, σ0, rR])
      (by simp [σ3, σ2, σ1, σ0, rM]) (by simp [σ3, σ2, σ1, σ0]) (by simp [σ3, σ2])
      (by simp [σ3, σ2, σ1, σ0, rA]) (by simp [σ3, σ2, σ1, σ0, rB]) (by simp [σ3, σ2, σ1, σ0, rC0])
      (by simp [σ3, σ2, σ1, σ0, rCr]) (fun i hi => by simpa [σ3, σ2, σ1, σ0] using hSkArr i hi)
  have hKeepBM : ∀ v ∈ [hsP, hsQmod, hsQShift, hsTwopi, hfOff, hfR, hfM, hfK, hfN, hfMTay,
      hfQ0, hfR0, hfP2K, hfA, hfB, hfC0, hfCr, hfUBase], v ∉ wr hsBuildMainC := by decide +kernel
  have fBM : ∀ v ∈ [hsP, hsQmod, hsQShift, hsTwopi, hfOff, hfR, hfM, hfK, hfN, hfMTay,
      hfQ0, hfR0, hfP2K, hfA, hfB, hfC0, hfCr, hfUBase], σ4.reg v = σ3.reg v :=
    fun v hv => hFrBM v (hKeepBM v hv)
  set terms1 := sk.map (makeTermMain F κ P Q m q0 a b c0 cr)
  have hT1_len : terms1.length = sk.length := List.length_map _
  obtain ⟨σ5, cN1, d5, hcN1, hOut1, hx5, rN5, hFrN1, hArrN1, hPosN1⟩ :=
    hsNufft1DC_den E σ4 F κ m M_tay (8 * ((q0 : ℤ) + 1) * (2 : ℤ) ^ F) hm_pos hm_le terms1
      hx4 (fun m hm => by
        rw [hArrBM 9 (by decide) (by decide) (by decide) (by decide),
            hArrBM 10 (by decide) (by decide) (by decide) (by decide)]; exact hT m hm)
      hκF h60κ hAF hAκ (by rwa [hT1_len]) h2κw (by rwa [hT1_len]) hQ2 hm2 hMT2 (by positivity)
      (fun t ht => by
        rw [show terms1 = sk.map _ from rfl, List.mem_map] at ht
        rcases ht with ⟨e, _, rfl⟩; exact makeTermMain_bounds hF16 hx.hL hP hm4 hε e)
      (by rwa [hT1_len]) hStepBd hHPowBd
      (by rw [fBM hfK (by simp)]; simp [σ3, σ2, σ1, σ0, rK])
      (by rw [fBM hfN (by simp)]; simp [σ3])
      (by rw [fBM hfM (by simp)]; simp [σ3, σ2, σ1, σ0, rM])
      (by rw [fBM hfMTay (by simp)]; simp [σ3, σ2, σ1, σ0, rMT])
      (by rw [fBM hfR (by simp), hT1_len]; simp [σ3, σ2, σ1, σ0, rR])
      (fun i hi => by
        have hi' : i < sk.length := by rwa [hT1_len] at hi
        simpa [terms1, List.getElem_map] using hMainT i hi')
  set Y1 := nufft1DF F κ m M_tay hm_le terms1
  have hKeepN1 : ∀ v ∈ [hsP, hsQmod, hsQShift, hsTwopi, hfOff, hfR, hfM, hfK, hfMTay,
      hfQ0, hfR0, hfP2K, hfA, hfB, hfC0, hfCr, hfUBase], v ∉ wr hsNufft1DC := by decide +kernel
  have fN1 : ∀ v ∈ [hsP, hsQmod, hsQShift, hsTwopi, hfOff, hfR, hfM, hfK, hfMTay,
      hfQ0, hfR0, hfP2K, hfA, hfB, hfC0, hfCr, hfUBase], σ5.reg v = σ3.reg v :=
    fun v hv => by rw [hFrN1 v (hKeepN1 v hv), fBM v (by rcases (by simpa using hv : v = hsP ∨ v = hsQmod ∨ v = hsQShift ∨ v = hsTwopi ∨ v = hfOff ∨ v = hfR ∨ v = hfM ∨ v = hfK ∨ v = hfMTay ∨ v = hfQ0 ∨ v = hfR0 ∨ v = hfP2K ∨ v = hfA ∨ v = hfB ∨ v = hfC0 ∨ v = hfCr ∨ v = hfUBase) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp)]
  -- Copy `aHsOutRe/Im` -> `aHsBktRe/Im`
  let bCpyB : Cm :=
    .seq (.sto aHsBktRe (.r hfI) (.ld aHsOutRe (.r hfI)))
         (.sto aHsBktIm (.r hfI) (.ld aHsOutIm (.r hfI)))
  have rM5 : σ5.reg hfM = m := by rw [fN1 hfM (by simp)]; simp [σ3, σ2, σ1, σ0, rM]
  let ICB : ℕ → St → Prop := fun j τ =>
    (∀ y, y ≠ hfI → τ.reg y = σ5.reg y) ∧
    (∀ h : Fin m, h.val < j → τ.arr aHsBktRe h.val = zenc E.w (Y1 h).1 ∧ τ.arr aHsBktIm h.val = zenc E.w (Y1 h).2) ∧
    (∀ ar, ar ≠ aHsBktRe → ar ≠ aHsBktIm → τ.arr ar = σ5.arr ar) ∧ τ.pos = σ.pos
  obtain ⟨σ6, cCB, d6, hcCB, hICB⟩ := rep_inv (E := E) (s := bCpyB) (c := hfI) (n := hfM) (σ := σ5)
    (by rw [rM5]; exact hmw) 20 ICB
    ⟨fun _ _ => rfl, fun _ h => absurd h (Nat.not_lt_zero _), fun _ _ _ => rfl, by rw [hPosN1, hPosBM]; rfl⟩ (by
      intro i hi τ ⟨hFr, hBkt, hOth, hPos⟩
      rw [rM5] at hi
      set τ0 := τ.set hfI i
      have hAi : E.A * (i + 1) ≤ 2 ^ (E.w - 1) := le_trans (Nat.mul_le_mul_left _ (by omega)) hAm
      have ei : ev E τ0 (.r hfI) = i := ev_r' (by simp [τ0]) (by omega)
      let hF : Fin m := ⟨i, hi⟩
      have hO1 := hOut1 hF
      have q0 := den_sto_eq (E := E) (σ := τ0) (a := aHsBktRe) (i := .r hfI) (v := .ld aHsOutRe (.r hfI))
        (by simp [sf]) (by simp [sf, ei, hAi]) ei
        (show ev E τ0 (.ld aHsOutRe (.r hfI)) = zenc E.w (Y1 hF).1 by
          rw [ev_ld ei, show τ0.arr aHsOutRe i = σ5.arr aHsOutRe i from congrFun (hOth aHsOutRe (by decide) (by decide)) i]; exact hO1.1) hAi
      set τ1 := τ0.setA aHsBktRe i (zenc E.w (Y1 hF).1)
      have ei1 : ev E τ1 (.r hfI) = i := ev_r' (by simp [τ1, τ0]) (by omega)
      have q1 := den_sto_eq (E := E) (σ := τ1) (a := aHsBktIm) (i := .r hfI) (v := .ld aHsOutIm (.r hfI))
        (by simp [sf]) (by simp [sf, ei1, hAi]) ei1
        (show ev E τ1 (.ld aHsOutIm (.r hfI)) = zenc E.w (Y1 hF).2 by
          rw [ev_ld ei1]; simp only [τ1, τ0, St.setA_arr, St.set_arr, show aHsOutIm ≠ aHsBktRe from by decide, false_and, ite_false]
          rw [congrFun (hOth aHsOutIm (by decide) (by decide)) i]; exact hO1.2) hAi
      set τ2 := τ1.setA aHsBktIm i (zenc E.w (Y1 hF).2)
      refine ⟨τ2, _, den_seq q0 q1, by simp [ecost_ld, ecost_r],
        fun y hy => by simp [τ2, τ1, τ0, hy, hFr y hy], ?_,
        fun ar h1 h2 => by funext p; simp [τ2, τ1, τ0, St.setA_arr, h1, h2, congrFun (hOth ar h1 h2) p],
        by simp [τ2, τ1, τ0, hPos]⟩
      intro h hh
      by_cases hhi : h.val = i
      · have hheq : h = hF := Fin.ext hhi
        subst hheq; simp [τ2, τ1, St.setA_arr, hF]
      · simp [τ2, τ1, τ0, St.setA_arr, hhi, hBkt h (by omega)])
  rw [rM5] at d6 hcCB hICB
  set σ6s := σ6.set hfI m
  -- Call 2: `hsBuildRemC` -> `hsNufft1DC`
  have hx6 : FixH E σ6s F F := hx5.of (by simp [σ6s, hICB.1 fF (by decide)]) (by simp [σ6s, hICB.1 fQ (by decide)])
    (by simp [σ6s, hICB.1 fH (by decide)]) (by simp [σ6s, hICB.1 fL (by decide)])
  have hArr6_eq : ∀ ar, ar ≠ aHsTermP → ar ≠ aHsTermU → ar ≠ aHsTermRe → ar ≠ aHsTermIm →
      ar ≠ aHsFft0Re → ar ≠ aHsFft0Im → ar ≠ aHsFft1Re → ar ≠ aHsFft1Im →
      ar ≠ aHsOutRe → ar ≠ aHsOutIm → ar ≠ aHsHPow → ar ≠ aHsBktRe → ar ≠ aHsBktIm → σ6s.arr ar = σ.arr ar := by
    intro ar h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13
    rw [show σ6s.arr ar = σ6.arr ar from rfl, hICB.2.2.1 ar h12 h13,
        hArrN1 ar h3 h4 h5 h6 h7 h8 h9 h10 h11, hArrBM ar h1 h2 h3 h4]; rfl
  have hT6 : TabP E 9 10 F F σ6s := fun m hm => by
    rw [hArr6_eq 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        hArr6_eq 10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
    exact hT m hm
  have hq0mP : q0 * m ≤ P := le_trans (Nat.div_mul_le_self K m) hKP
  obtain ⟨σ7, cBR, d7, hcBR, hRemT, hx7, hFrBR, hArrBR, hPosBR⟩ :=
    hsBuildRemC_den E σ6s F κ P Q m q0 a b c0 cr off sk hx6 hT6
      hF16 hP hQ hQdiv hm_pos hm4 hAF hASk hAR hPP hP2κ h2PF hq0mP hUProd hOffR hcrw haP hbP hc0P hSkBd
      (by simp [σ6s, hICB.1 hsP (by decide), fN1 hsP (by simp), σ3, σ2, σ1, σ0, rP])
      (by simp [σ6s, hICB.1 hsQmod (by decide), fN1 hsQmod (by simp), σ3, σ2, σ1, σ0, rQ])
      (by simp [σ6s, hICB.1 hsQShift (by decide), fN1 hsQShift (by simp), σ3, σ2, σ1, σ0, rQSh])
      (by simp [σ6s, hICB.1 hsTwopi (by decide), fN1 hsTwopi (by simp), σ3, σ2, σ1, σ0, rTwoPi])
      (by simp [σ6s, hICB.1 hfOff (by decide), fN1 hfOff (by simp), σ3, σ2, σ1, σ0, rOff])
      (by simp [σ6s, hICB.1 hfR (by decide), fN1 hfR (by simp), σ3, σ2, σ1, σ0, rR])
      (by simp [σ6s, hICB.1 hfM (by decide), fN1 hfM (by simp), σ3, σ2, σ1, σ0, rM])
      (by simp [σ6s, hICB.1 hfQ0 (by decide), fN1 hfQ0 (by simp), σ3, σ2, σ1, σ0])
      (by simp [σ6s, hICB.1 hfP2K (by decide), fN1 hfP2K (by simp), σ3, σ2])
      (by simp [σ6s, hICB.1 hfA (by decide), fN1 hfA (by simp), σ3, σ2, σ1, σ0, rA])
      (by simp [σ6s, hICB.1 hfB (by decide), fN1 hfB (by simp), σ3, σ2, σ1, σ0, rB])
      (by simp [σ6s, hICB.1 hfC0 (by decide), fN1 hfC0 (by simp), σ3, σ2, σ1, σ0, rC0])
      (by simp [σ6s, hICB.1 hfCr (by decide), fN1 hfCr (by simp), σ3, σ2, σ1, σ0, rCr])
      (fun i hi => by
        rw [hArr6_eq aHsSkSg (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
            hArr6_eq aHsSkW (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
            hArr6_eq aHsSkPh (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
        exact hSkArr i hi)
  have hKeepBR : ∀ v ∈ [hfK, hfN, hfM, hfMTay, hfR, hfR0, hfUBase], v ∉ wr hsBuildRemC := by decide +kernel
  have fBR : ∀ v ∈ [hfK, hfM, hfMTay, hfR, hfR0, hfUBase], σ7.reg v = σ3.reg v := fun v hv => by
    rw [hFrBR v (hKeepBR v (by rcases (by simpa using hv : v = hfK ∨ v = hfM ∨ v = hfMTay ∨ v = hfR ∨ v = hfR0 ∨ v = hfUBase) with rfl | rfl | rfl | rfl | rfl | rfl <;> simp))]
    have hne : v ≠ hfI := by rcases (by simpa using hv : v = hfK ∨ v = hfM ∨ v = hfMTay ∨ v = hfR ∨ v = hfR0 ∨ v = hfUBase) with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    simp [σ6s, hne, hICB.1 v hne, fN1 v (by rcases (by simpa using hv : v = hfK ∨ v = hfM ∨ v = hfMTay ∨ v = hfR ∨ v = hfR0 ∨ v = hfUBase) with rfl | rfl | rfl | rfl | rfl | rfl <;> simp)]
  have rN7 : σ7.reg hfN = 2 ^ κ := by
    rw [hFrBR hfN (hKeepBR hfN (by simp))]; simp [σ6s, hICB.1 hfN (by decide), rN5]
  set terms2 := sk.map (makeTermRem F κ P Q m q0 a b c0 cr)
  have hT2_len : terms2.length = sk.length := List.length_map _
  have hB2_le : (2 : ℤ) ^ (F + 1) ≤ 8 * ((q0 : ℤ) + 1) * (2 : ℤ) ^ F := by
    rw [pow_succ']
    exact mul_le_mul_of_nonneg_right (by linarith [Int.natCast_nonneg q0]) (by positivity)
  obtain ⟨σ8, cN2, d8, hcN2, hOut2, hx8, _, hFrN2, hArrN2, hPosN2⟩ :=
    hsNufft1DC_den E σ7 F κ m M_tay (8 * ((q0 : ℤ) + 1) * (2 : ℤ) ^ F) hm_pos hm_le terms2
      hx7 (fun m hm => by
        rw [hArrBR 9 (by decide) (by decide) (by decide) (by decide),
            hArrBR 10 (by decide) (by decide) (by decide) (by decide)]; exact hT6 m hm)
      hκF h60κ hAF hAκ (by rwa [hT2_len]) h2κw (by rwa [hT2_len]) hQ2 hm2 hMT2 (by positivity)
      (fun t ht => by
        rw [show terms2 = sk.map _ from rfl, List.mem_map] at ht
        rcases ht with ⟨e, _, rfl⟩
        have hb := makeTermRem_bounds (Q := Q) (q0 := q0) (a := a) (b := b) (c0 := c0) (cr := cr) hF16 hx.hL hP hm4 e
        exact ⟨hb.1, hb.2.1, hb.2.2.1.trans hB2_le, hb.2.2.2.trans hB2_le⟩)
      (by rwa [hT2_len]) hStepBd hHPowBd
      (by rw [fBR hfK (by simp)]; simp [σ3, σ2, σ1, σ0, rK])
      rN7
      (by rw [fBR hfM (by simp)]; simp [σ3, σ2, σ1, σ0, rM])
      (by rw [fBR hfMTay (by simp)]; simp [σ3, σ2, σ1, σ0, rMT])
      (by rw [fBR hfR (by simp), hT2_len]; simp [σ3, σ2, σ1, σ0, rR])
      (fun i hi => by
        have hi' : i < sk.length := by rwa [hT2_len] at hi
        simpa [terms2, List.getElem_map] using hRemT i hi')
  set Y2 := nufft1DF F κ m M_tay hm_le terms2
  -- Final combine + `shiftDivF F` -> `aHsURe/Im[ubase + h]`
  let bFin : Cm :=
    .seq (.asg hfT1 (.ld aHsBktRe (.r hfI)))
    (.seq (.asg hfT2 (.ld aHsBktIm (.r hfI)))
    (.seq (.ite (.r hfI) (.r hfR0)
            (.seq (.asg hfT1 (.bin .add (.r hfT1) (.ld aHsOutRe (.r hfI))))
                  (.asg hfT2 (.bin .add (.r hfT2) (.ld aHsOutIm (.r hfI)))))
            .skip)
    (.seq (sdivC hfT3 hfT1 fQ fH)
    (.seq (sdivC hfT4 hfT2 fQ fH)
    (.seq (.sto aHsURe (.bin .add (.r hfUBase) (.r hfI)) (.r hfT3))
          (.sto aHsUIm (.bin .add (.r hfUBase) (.r hfI)) (.r hfT4)))))))
  have rM8 : σ8.reg hfM = m := by rw [hFrN2 hfM (hKeepN1 hfM (by simp)), fBR hfM (by simp)]; simp [σ3, σ2, σ1, σ0, rM]
  have rR08 : σ8.reg hfR0 = r0 := by rw [hFrN2 hfR0 (hKeepN1 hfR0 (by simp)), fBR hfR0 (by simp)]; simp [σ3, σ2, σ1]
  have rUB8 : σ8.reg hfUBase = ubase := by rw [hFrN2 hfUBase (hKeepN1 hfUBase (by simp)), fBR hfUBase (by simp)]; simp [σ3, σ2, σ1, σ0, rUB]
  have hArr8_bkt : ∀ h : Fin m, σ8.arr aHsBktRe h.val = zenc E.w (Y1 h).1 ∧ σ8.arr aHsBktIm h.val = zenc E.w (Y1 h).2 := fun h => by
    rw [hArrN2 aHsBktRe (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        hArrBR aHsBktRe (by decide) (by decide) (by decide) (by decide),
        hArrN2 aHsBktIm (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        hArrBR aHsBktIm (by decide) (by decide) (by decide) (by decide)]
    simpa [σ6s] using hICB.2.1 h h.isLt
  have hArr8_U : σ8.arr aHsURe = σ.arr aHsURe ∧ σ8.arr aHsUIm = σ.arr aHsUIm :=
    ⟨by rw [hArrN2 aHsURe (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
            hArrBR aHsURe (by decide) (by decide) (by decide) (by decide)]
        exact hArr6_eq aHsURe (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
     by rw [hArrN2 aHsUIm (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
            hArrBR aHsUIm (by decide) (by decide) (by decide) (by decide)]
        exact hArr6_eq aHsUIm (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)⟩
  let IF : ℕ → St → Prop := fun j τ =>
    (∀ y, y ≠ hfI → y ≠ hfT1 → y ≠ hfT2 → y ≠ hfT3 → y ≠ hfT4 → τ.reg y = σ8.reg y) ∧
    (∀ h : Fin m, h.val < j →
      let z := shiftDivF F (nufftBucketsF F κ P Q K m M_tay a b c0 cr hm_le sk h)
      τ.arr aHsURe (ubase + h.val) = zenc E.w z.1 ∧ τ.arr aHsUIm (ubase + h.val) = zenc E.w z.2) ∧
    (∀ p, (p < ubase ∨ ubase + m ≤ p) → τ.arr aHsURe p = σ.arr aHsURe p ∧ τ.arr aHsUIm p = σ.arr aHsUIm p) ∧
    (∀ ar, ar ≠ aHsURe → ar ≠ aHsUIm → τ.arr ar = σ8.arr ar) ∧ τ.pos = σ.pos
  have hIF0 : IF 0 σ8 := ⟨fun _ _ _ _ _ _ => rfl, fun _ h => absurd h (Nat.not_lt_zero _),
    fun p _ => ⟨congrFun hArr8_U.1 p, congrFun hArr8_U.2 p⟩, fun _ _ _ => rfl,
    by rw [hPosN2, hPosBR]; simp [σ6s, hICB.2.2.2]⟩
  obtain ⟨σ9, cF, d9, hcF, hIF⟩ := rep_inv (E := E) (s := bFin) (c := hfI) (n := hfM) (σ := σ8)
    (by rw [rM8]; exact hmw) 100 IF hIF0 (by
      intro i hi τ ⟨hFr, hU, hOutU, hOth, hPos⟩
      rw [rM8] at hi
      set τ0 := τ.set hfI i
      let hF : Fin m := ⟨i, hi⟩
      have hAi : E.A * (i + 1) ≤ 2 ^ (E.w - 1) := le_trans (Nat.mul_le_mul_left _ (by omega)) hAm
      have hAui : E.A * (ubase + i + 1) ≤ 2 ^ (E.w - 1) := le_trans (Nat.mul_le_mul_left _ (by omega)) hAU
      have ei : ev E τ0 (.r hfI) = i := ev_r' (by simp [τ0]) (by omega)
      have hbkt := hArr8_bkt hF
      have hout := hOut2 hF
      have q0 := den_asg_eq (E := E) (σ := τ0) (x := hfT1) (e := .ld aHsBktRe (.r hfI))
        (by simp [sf, ei, hAi])
        (by rw [ev_ld ei, show τ0.arr aHsBktRe i = σ8.arr aHsBktRe i from congrFun (hOth aHsBktRe (by decide) (by decide)) i]; exact hbkt.1)
        (zenc_lt _ _)
      set τ1 := τ0.set hfT1 (zenc E.w (Y1 hF).1)
      have ei1 : ev E τ1 (.r hfI) = i := ev_r' (by simp [τ1, τ0]) (by omega)
      have q1 := den_asg_eq (E := E) (σ := τ1) (x := hfT2) (e := .ld aHsBktIm (.r hfI))
        (by simp [sf, ei1, hAi])
        (by rw [ev_ld ei1, show τ1.arr aHsBktIm i = σ8.arr aHsBktIm i from congrFun (hOth aHsBktIm (by decide) (by decide)) i]; exact hbkt.2)
        (zenc_lt _ _)
      set τ2 := τ1.set hfT2 (zenc E.w (Y1 hF).2)
      set bkt := nufftBucketsF F κ P Q K m M_tay a b c0 cr hm_le sk hF
      have rR02 : τ2.reg hfR0 = r0 := by simp [τ2, τ1, τ0, hFr hfR0 (by decide) (by decide) (by decide) (by decide) (by decide), rR08]
      have q2_ex : ∃ τ3 c2, den E (.ite (.r hfI) (.r hfR0)
          (.seq (.asg hfT1 (.bin .add (.r hfT1) (.ld aHsOutRe (.r hfI))))
                (.asg hfT2 (.bin .add (.r hfT2) (.ld aHsOutIm (.r hfI)))))
          .skip) τ2 = (.ok τ3, c2) ∧ c2 ≤ 30 ∧
          τ3.reg hfT1 = zenc E.w bkt.1 ∧ τ3.reg hfT2 = zenc E.w bkt.2 ∧
          (∀ y, y ≠ hfT1 → y ≠ hfT2 → τ3.reg y = τ2.reg y) ∧ τ3.arr = τ2.arr ∧ τ3.pos = τ2.pos := by
        have ei2 : ev E τ2 (.r hfI) = i := ev_r' (by simp [τ2, τ1, τ0]) (by omega)
        by_cases hir : i < r0
        · have hbkt_eq : bkt = ((Y1 hF).1 + (Y2 hF).1, (Y1 hF).2 + (Y2 hF).2) := by
            dsimp only [bkt, nufftBucketsF]; simp only [hF, q0, r0, hir, ↓reduceIte]; rfl
          have p1 := den_asg_eq (E := E) (σ := τ2) (x := hfT1)
            (e := .bin .add (.r hfT1) (.ld aHsOutRe (.r hfI)))
            (by simp [sf, ei2, hAi])
            (ev_zadd (ev_zr (z := (Y1 hF).1) (by simp [τ2, τ1]))
              (by rw [ev_ld ei2, show τ2.arr aHsOutRe i = σ8.arr aHsOutRe i from congrFun (hOth aHsOutRe (by decide) (by decide)) i]; exact hout.1))
            (zenc_lt _ _)
          set τ2a := τ2.set hfT1 (zenc E.w ((Y1 hF).1 + (Y2 hF).1))
          have ei2a : ev E τ2a (.r hfI) = i := ev_r' (by simp [τ2a, τ2, τ1, τ0]) (by omega)
          have p2 := den_asg_eq (E := E) (σ := τ2a) (x := hfT2)
            (e := .bin .add (.r hfT2) (.ld aHsOutIm (.r hfI)))
            (by simp [sf, ei2a, hAi])
            (ev_zadd (ev_zr (z := (Y1 hF).2) (by simp [τ2a, τ2]))
              (by rw [ev_ld ei2a, show τ2a.arr aHsOutIm i = σ8.arr aHsOutIm i from congrFun (hOth aHsOutIm (by decide) (by decide)) i]; exact hout.2))
            (zenc_lt _ _)
          set τ2b := τ2a.set hfT2 (zenc E.w ((Y1 hF).2 + (Y2 hF).2))
          have hite : den E (.ite (.r hfI) (.r hfR0)
              (.seq (.asg hfT1 (.bin .add (.r hfT1) (.ld aHsOutRe (.r hfI))))
                    (.asg hfT2 (.bin .add (.r hfT2) (.ld aHsOutIm (.r hfI)))))
              .skip) τ2 = (.ok τ2b, ecost (.r hfI) + ecost (.r hfR0) + 1 +
                (ecost (.bin .add (.r hfT1) (.ld aHsOutRe (.r hfI))) + 1 +
                  (ecost (.bin .add (.r hfT2) (.ld aHsOutIm (.r hfI))) + 1))) := by
            rw [den_ite_lt (by simp [sf]) (by simp [sf]) ei2 (ev_r' rR02 hr0w) hir, den_seq p1 p2]
          refine ⟨τ2b, _, hite, by simp [ecost_bin, ecost_ld, ecost_r],
            by rw [hbkt_eq]; simp [τ2b, τ2a], by rw [hbkt_eq]; simp [τ2b],
            fun y h1 h2 => by simp [τ2b, τ2a, h1, h2], rfl, rfl⟩
        · have hbkt_eq : bkt = Y1 hF := by
            dsimp only [bkt, nufftBucketsF]; simp only [hF, q0, r0, hir, ↓reduceIte]; rfl
          have hite : den E (.ite (.r hfI) (.r hfR0)
              (.seq (.asg hfT1 (.bin .add (.r hfT1) (.ld aHsOutRe (.r hfI))))
                    (.asg hfT2 (.bin .add (.r hfT2) (.ld aHsOutIm (.r hfI)))))
              .skip) τ2 = (.ok τ2, ecost (.r hfI) + ecost (.r hfR0) + 2 + 0) := by
            rw [den_ite_ge (by simp [sf]) (by simp [sf]) ei2 (ev_r' rR02 hr0w) hir]; simp [den]
          refine ⟨τ2, _, hite, by simp [ecost_r],
            by rw [hbkt_eq]; simp [τ2, τ1], by rw [hbkt_eq]; simp [τ2],
            fun _ _ _ => rfl, rfl, rfl⟩
      obtain ⟨τ3, c2, q2, hc2, rT13, rT23, hFr3, hArr3, hPos3⟩ := q2_ex
      have hbd := hBktBd hF
      have rQ3 : τ3.reg fQ = 2 ^ F := by
        rw [hFr3 fQ (by decide) (by decide)]; simp [τ2, τ1, τ0, hFr fQ (by decide) (by decide) (by decide) (by decide) (by decide), hx8.rQ]
      have rH3 : τ3.reg fH = 2 ^ (E.w - 1) := by
        rw [hFr3 fH (by decide) (by decide)]; simp [τ2, τ1, τ0, hFr fH (by decide) (by decide) (by decide) (by decide) (by decide), hx8.rH]
      obtain ⟨cq3, q3, hcq3⟩ := sdivC_den E (by omega) hfT3 hfT1 fQ fH τ3 bkt.1 (2 ^ F)
        rT13 rQ3 (by positivity) hQ2 rH3 (by rw [abs_lt] at hbd; linarith) (by rw [abs_lt] at hbd; linarith)
      set τ4 := τ3.set hfT3 (zenc E.w (bkt.1 / (2 ^ F : ℤ)))
      obtain ⟨cq4, q4, hcq4⟩ := sdivC_den E (by omega) hfT4 hfT2 fQ fH τ4 bkt.2 (2 ^ F)
        (by simp [τ4, rT23]) (by simp [τ4, rQ3]) (by positivity) hQ2 (by simp [τ4, rH3])
        (by have h2 := abs_lt.mp hbd.2; linarith) (by have h2 := abs_lt.mp hbd.2; linarith)
      set τ5 := τ4.set hfT4 (zenc E.w (bkt.2 / (2 ^ F : ℤ)))
      have rI5 : τ5.reg hfI = i := by simp [τ5, τ4, hFr3 hfI (by decide) (by decide), τ2, τ1, τ0]
      have rUB5 : τ5.reg hfUBase = ubase := by
        simp [τ5, τ4, hFr3 hfUBase (by decide) (by decide), τ2, τ1, τ0, hFr hfUBase (by decide) (by decide) (by decide) (by decide) (by decide), rUB8]
      have eUI5 : ev E τ5 (.bin .add (.r hfUBase) (.r hfI)) = ubase + i :=
        ev_add (ev_r' rUB5 (by omega)) (ev_r' rI5 (by omega)) (by omega)
      have q5 := den_sto_eq (E := E) (σ := τ5) (a := aHsURe) (i := .bin .add (.r hfUBase) (.r hfI)) (v := .r hfT3)
        (by simp [sf]) (by simp [sf]) eUI5 (ev_zr (z := bkt.1 / (2 ^ F : ℤ)) (by simp [τ5, τ4])) hAui
      set τ6 := τ5.setA aHsURe (ubase + i) (zenc E.w (bkt.1 / (2 ^ F : ℤ)))
      have eUI6 : ev E τ6 (.bin .add (.r hfUBase) (.r hfI)) = ubase + i :=
        ev_add (ev_r' (by simp [τ6, rUB5]) (by omega)) (ev_r' (by simp [τ6, rI5]) (by omega)) (by omega)
      have q6 := den_sto_eq (E := E) (σ := τ6) (a := aHsUIm) (i := .bin .add (.r hfUBase) (.r hfI)) (v := .r hfT4)
        (by simp [sf]) (by simp [sf]) eUI6 (ev_zr (z := bkt.2 / (2 ^ F : ℤ)) (by simp [τ6, τ5])) hAui
      set τ7 := τ6.setA aHsUIm (ubase + i) (zenc E.w (bkt.2 / (2 ^ F : ℤ)))
      have hArr5 : τ5.arr = τ.arr := by simp [τ5, τ4, hArr3, τ2, τ1, τ0]
      refine ⟨τ7, _, den_seq q0 (den_seq q1 (den_seq q2 (den_seq q3 (den_seq q4 (den_seq q5 q6))))),
        by simp only [ecost_bin, ecost_ld, ecost_r]; omega,
        fun y h1 h2 h3 h4 h5 => by simp [τ7, τ6, τ5, τ4, hFr3 y h2 h3, τ2, τ1, τ0, h1, h2, h3, h4, h5, hFr y h1 h2 h3 h4 h5],
        ?_, ?_,
        fun ar h1 h2 => by funext p; simp [τ7, τ6, St.setA_arr, h1, h2, hArr5, congrFun (hOth ar h1 h2) p],
        by simp [τ7, τ6, τ5, τ4, hPos3, τ2, τ1, τ0, hPos]⟩
      · intro h hh
        by_cases hhi : h.val = i
        · have hheq : h = hF := Fin.ext hhi
          subst hheq; simp [τ7, τ6, St.setA_arr, shiftDivF, bkt, hF]
        · have hne : ubase + h.val ≠ ubase + i := by omega
          simp [τ7, τ6, St.setA_arr, hhi, hArr5, hU h (by omega)]
      · intro p hp
        have hne : p ≠ ubase + i := by omega
        simp [τ7, τ6, St.setA_arr, hne, hArr5, hOutU p hp])
  rw [rM8] at d9 hcF hIF
  set τ10 := σ9.set hfI m
  have hd : den E hsNufftBucketsC σ = (.ok τ10, _) :=
    den_seq d0 (den_seq d1 (den_seq d2 (den_seq d3 (den_seq d4 (den_seq d5 (den_seq d6 (den_seq d7 (den_seq d8 d9))))))))
  refine ⟨τ10, _, hd, ?_,
    fun h => by simpa [τ10] using hIF.2.1 h h.isLt,
    fun j hj => by simpa [τ10] using hIF.2.2.1 j hj,
    hx8.of (by simp [τ10, hIF.1 fF (by decide) (by decide) (by decide) (by decide) (by decide)])
      (by simp [τ10, hIF.1 fQ (by decide) (by decide) (by decide) (by decide) (by decide)])
      (by simp [τ10, hIF.1 fH (by decide) (by decide) (by decide) (by decide) (by decide)])
      (by simp [τ10, hIF.1 fL (by decide) (by decide) (by decide) (by decide) (by decide)]),
    fun y hy => den_frame hsNufftBucketsC σ _ (by rw [hd]) y hy,
    fun ar h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 => by
      rw [show τ10.arr ar = σ9.arr ar from rfl, hIF.2.2.2.1 ar h14 h15,
          hArrN2 ar h3 h4 h5 h6 h7 h8 h9 h10 h11, hArrBR ar h1 h2 h3 h4]
      exact hArr6_eq ar h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13,
    by simp [τ10, hIF.2.2.2.2]⟩
  · simp only [ecost_bin, ecost_r, ecost_k, cc_one, hT1_len, hT2_len] at hcN1 hcN2 ⊢
    nlinarith only [hcBM, hcN1, hcCB, hcBR, hcN2, hcF]

end

end SS.Fast.Impl.HL

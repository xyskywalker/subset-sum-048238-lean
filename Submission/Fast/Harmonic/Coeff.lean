import Submission.Fast.Harmonic.Score
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Tactic

/-!
# Harmonic Coefficient Projection Lemma (`Harmonic/Coeff.lean` — Liu Lemma 3.1)

Zero-Envelope-Theorem, zero-contour-integral proof of Liu Lemma 3.1:
for all sufficiently large `n` and all `b : Fin n → ℝ` with `|b i| ≤ 1 / (1 + epsR n)`,
there exists `s ≤ ⌊dpR3 * n⌋` such that
`H_s^2 / V_s ≥ min (F(1)^2 / Z_n^n, 2^(βR3 * n)) / (4 * (n + 1)^2)`.

Architecture (all elementary, verified):
1. `dft_coeff_bound`: 5-line finite `(n+1)`-point DFT replaces Cauchy contour integrals:
   `|H_s| * exp(u * s) ≤ exp(n * G(u))`.
2. `taylor2_upper`: 10-line one-sided 2nd-derivative inequality valid for any `M : ℝ`
   (both `M = 64 ε^{-4}` for `L_{uu}` and `M = -B/8` for `L_{yy}`).
3. `G_quad_upper`: `B = 0`-safe quadratic bound `G(u_* + h) ≤ G(u_*) + K h + 1056 ε^{-8} h^2`
   for `u_* ≤ 0`, `|h| ≤ ε / 8`.
4. Direct 1D minimization of `Φ_d(u) = G(u) - dR3 * u` on `[-2 / dR3, 0]`:
   - `u_* = 0`: `K ≤ dR3`, single-sided `h > 0` tail bound, `V_s ≤ Z_n^n`.
   - `u_* < 0`: `K = dR3`, AM-GM Jensen `(1 - dR3)^{-n} ≤ exp(2 n G(u_*))`, fixed-`p = dR3`
     binomial bound cancels `(1 - dR3)^{-n}` identically, leaving `(dR3 / ((1 - dR3) vHiR3))^s ≥ 2^{βR3 n}`.
-/

open Finset Real Complex Filter Topology SS.Fast.Det

namespace SS.Fast.Harmonic

/-! ## 1. Elementary Calculus & Finite DFT Helpers -/

/-- General 2nd-order upper Taylor bound valid for ANY `M : ℝ` (positive or negative):
if `f` has deriv `f'` and `f'` has deriv `f'' ≤ M` on `[a, b]`, then for all `x₀, x ∈ [a, b]`,
`f x ≤ f x₀ + f' x₀ * (x - x₀) + (M / 2) * (x - x₀)^2`. -/
private lemma taylor2_upper {f f' f'' : ℝ → ℝ} {a b M : ℝ}
    (hf : ∀ t ∈ Set.Icc a b, HasDerivAt f (f' t) t)
    (hf' : ∀ t ∈ Set.Icc a b, HasDerivAt f' (f'' t) t)
    (hM : ∀ t ∈ Set.Icc a b, f'' t ≤ M)
    {x₀ x : ℝ} (hx₀ : x₀ ∈ Set.Icc a b) (hx : x ∈ Set.Icc a b) :
    f x ≤ f x₀ + f' x₀ * (x - x₀) + (M / 2) * (x - x₀) ^ 2 := by
  have hanti : AntitoneOn (fun t => f' t - M * t) (Set.Icc a b) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc a b)
    · exact fun t ht => ((hf' t ht).continuousAt.sub (continuousAt_const.mul continuousAt_id)).continuousWithinAt
    · exact fun t ht => ((hf' t (interior_subset ht)).sub ((hasDerivAt_id t).const_mul M)).differentiableAt.differentiableWithinAt
    · intro t ht
      have hd : HasDerivAt (fun s => f' s - M * s) (f'' t - M) t := by
        convert (hf' t (interior_subset ht)).sub ((hasDerivAt_id' t).const_mul M) using 1
        ring
      rw [hd.deriv]; linarith [hM t (interior_subset ht)]
  let g : ℝ → ℝ := fun t => f t - f x₀ - f' x₀ * (t - x₀) - (M / 2) * (t - x₀) ^ 2
  have hg_deriv : ∀ t ∈ Set.Icc a b, HasDerivAt g (f' t - f' x₀ - M * (t - x₀)) t := fun t ht => by
    have hd1 := hf t ht
    have hd2 : HasDerivAt (fun s => f' x₀ * (s - x₀)) (f' x₀) t := by
      simpa using ((hasDerivAt_id t).sub_const x₀).const_mul (f' x₀)
    have hd3 : HasDerivAt (fun s => (M / 2) * (s - x₀) ^ 2) (M * (t - x₀)) t := by
      have hsq : HasDerivAt (fun s => (s - x₀) ^ 2) ((2 : ℕ) * (t - x₀) ^ (2 - 1) * 1) t :=
        ((hasDerivAt_id t).sub_const x₀).pow 2
      convert hsq.const_mul (M / 2) using 1; push_cast; ring
    convert ((hd1.sub_const (f x₀)).sub hd2).sub hd3 using 1
  have hg0 : g x₀ = 0 := by simp [g]
  rcases le_total x₀ x with hle | hle
  · have hsub : Set.Icc x₀ x ⊆ Set.Icc a b := Set.Icc_subset_Icc hx₀.1 hx.2
    have hga : AntitoneOn g (Set.Icc x₀ x) := by
      apply antitoneOn_of_deriv_nonpos (convex_Icc x₀ x)
      · exact fun t ht => (hg_deriv t (hsub ht)).continuousAt.continuousWithinAt
      · exact fun t ht => (hg_deriv t (hsub (interior_subset ht))).differentiableAt.differentiableWithinAt
      · intro t ht
        have ht' : t ∈ Set.Icc x₀ x := interior_subset ht
        rw [(hg_deriv t (hsub ht')).deriv]
        have h1 := hanti hx₀ (hsub ht') ht'.1
        dsimp only at h1; linarith
    have hgx := hga (Set.left_mem_Icc.mpr hle) (Set.right_mem_Icc.mpr hle) hle
    dsimp only [g] at hgx; linarith
  · have hsub : Set.Icc x x₀ ⊆ Set.Icc a b := Set.Icc_subset_Icc hx.1 hx₀.2
    have hgm : MonotoneOn g (Set.Icc x x₀) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc x x₀)
      · exact fun t ht => (hg_deriv t (hsub ht)).continuousAt.continuousWithinAt
      · exact fun t ht => (hg_deriv t (hsub (interior_subset ht))).differentiableAt.differentiableWithinAt
      · intro t ht
        have ht' : t ∈ Set.Icc x x₀ := interior_subset ht
        rw [(hg_deriv t (hsub ht')).deriv]
        have h1 := hanti (hsub ht') hx₀ ht'.2
        dsimp only at h1; linarith
    have hgx := hgm (Set.left_mem_Icc.mpr hle) (Set.right_mem_Icc.mpr hle) hle
    dsimp only [g] at hgx; linarith

/-- Boundary variational inequality for a maximizer `y₀ ∈ [-1, 1]` of a differentiable function. -/
private lemma deriv_mul_sub_nonpos_of_isMaxOn {f : ℝ → ℝ} {f' y₀ : ℝ}
    (hy₀ : y₀ ∈ Set.Icc (-1 : ℝ) 1) (hmax : IsMaxOn f (Set.Icc (-1 : ℝ) 1) y₀)
    (hd : HasDerivAt f f' y₀) (y : ℝ) (hy : y ∈ Set.Icc (-1 : ℝ) 1) :
    f' * (y - y₀) ≤ 0 := by
  rcases lt_trichotomy y y₀ with hlt | rfl | hgt
  · have hge : 0 ≤ f' := by
      have ht := hd.tendsto_slope_zero_left
      refine ge_of_tendsto ht ?_
      filter_upwards [Ioo_mem_nhdsLT (sub_neg.mpr hlt)] with t ht
      have hmem : y₀ + t ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith [hy.1, ht.1], by linarith [hy₀.2, ht.2]⟩
      have hle : f (y₀ + t) ≤ f y₀ := hmax hmem
      rw [smul_eq_mul, inv_mul_eq_div]
      exact div_nonneg_of_nonpos (sub_nonpos.mpr hle) ht.2.le
    exact mul_nonpos_of_nonneg_of_nonpos hge (by linarith)
  · simp
  · have hle : f' ≤ 0 := by
      have ht := hd.tendsto_slope_zero_right
      refine le_of_tendsto ht ?_
      filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr hgt)] with t ht
      have hmem : y₀ + t ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith [hy₀.1, ht.1], by linarith [hy.2, ht.2]⟩
      have hmx : f (y₀ + t) ≤ f y₀ := hmax hmem
      rw [smul_eq_mul, inv_mul_eq_div]
      exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hmx) ht.1.le
    exact mul_nonpos_of_nonpos_of_nonneg hle (by linarith)

/-- Elementary symmetric polynomial `H_s(b) = ∑_{|I|=s} ∏_{i ∈ I} b_i`. -/
def esym {n : ℕ} (b : Fin n → ℝ) (s : ℕ) : ℝ :=
  ∑ I ∈ (univ : Finset (Fin n)).powersetCard s, ∏ i ∈ I, b i

/-- Generating polynomial `F_b(z) = ∏_i (1 + b_i z)`. -/
def prodPoly {n : ℕ} (b : Fin n → ℝ) (z : ℂ) : ℂ :=
  ∏ i : Fin n, ((1 : ℂ) + (b i : ℂ) * z)

theorem prodPoly_eq_sum_esym {n : ℕ} (b : Fin n → ℝ) (z : ℂ) :
    prodPoly b z = ∑ s ∈ range (n + 1), (esym b s : ℂ) * z ^ s := by
  unfold prodPoly
  have hcomm : (∏ i : Fin n, ((1 : ℂ) + (b i : ℂ) * z)) = ∏ i : Fin n, ((b i : ℂ) * z + 1) :=
    prod_congr rfl fun _ _ => add_comm _ _
  rw [hcomm, Fintype.prod_add]
  have hpart : (univ : Finset (Finset (Fin n))) =
      (range (n + 1)).biUnion (fun s => (univ : Finset (Fin n)).powersetCard s) := by
    ext I; simp only [mem_univ, mem_biUnion, mem_range, mem_powersetCard, subset_univ, true_and, true_iff]
    exact ⟨I.card, Nat.lt_succ_of_le (by simpa using card_le_univ I), rfl⟩
  have hdisj : Set.PairwiseDisjoint (↑(range (n + 1)) : Set ℕ)
      (fun s => (univ : Finset (Fin n)).powersetCard s) := by
    intro s _ t _ hst
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro I hIs hIt
    exact hst ((mem_powersetCard.mp hIs).2.symm.trans (mem_powersetCard.mp hIt).2)
  conv_lhs => rw [hpart]
  rw [sum_biUnion hdisj]
  refine sum_congr rfl fun s _ => ?_
  unfold esym
  rw [Complex.ofReal_sum, sum_mul]
  refine sum_congr rfl fun I hI => ?_
  simp only [prod_const_one, mul_one, prod_mul_distrib, prod_const, (mem_powersetCard.mp hI).2, Complex.ofReal_prod]

/-- **5-Line Finite `(n + 1)`-Point DFT Coefficient Bound** (replaces Cauchy contour integral):
if `∀ θ, ‖prodPoly b (r * cis1 θ)‖ ≤ M`, then `|esym b s| * r^s ≤ M` for all `s ≤ n`. -/
theorem dft_coeff_bound {n : ℕ} (b : Fin n → ℝ) {r M : ℝ} (hr : 0 < r)
    (hM : ∀ θ : ℝ, ‖prodPoly b ((r : ℂ) * cis1 θ)‖ ≤ M) {s : ℕ} (hs : s ≤ n) :
    |esym b s| * r ^ s ≤ M := by
  have hN : 0 < n + 1 := Nat.succ_pos n
  have hNR : (0 : ℝ) < (n + 1 : ℕ) := by exact_mod_cast hN
  have hNC : ((n + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  have hcoeff : ((esym b s : ℂ) * (r : ℂ) ^ s) =
      (1 / ((n + 1 : ℕ) : ℂ)) * ∑ m ∈ range (n + 1),
        prodPoly b ((r : ℂ) * cis1 ((m : ℝ) / ((n + 1 : ℕ) : ℝ))) *
          cis1 (-((s : ℝ) * (m : ℝ) / ((n + 1 : ℕ) : ℝ))) := by
    have hexp : ∀ m : ℕ, prodPoly b ((r : ℂ) * cis1 ((m : ℝ) / ((n + 1 : ℕ) : ℝ))) *
          cis1 (-((s : ℝ) * (m : ℝ) / ((n + 1 : ℕ) : ℝ))) =
        ∑ j ∈ range (n + 1), ((esym b j : ℂ) * (r : ℂ) ^ j) *
          cis1 ((((j : ℤ) - (s : ℤ) : ℤ) : ℝ) * (m : ℝ) / ((n + 1 : ℕ) : ℝ)) := fun m => by
      rw [prodPoly_eq_sum_esym, sum_mul]
      refine sum_congr rfl fun j _ => ?_
      have hcpow : ∀ j : ℕ, cis1 ((m : ℝ) / ((n + 1 : ℕ) : ℝ)) ^ j = cis1 ((j : ℝ) * (m : ℝ) / ((n + 1 : ℕ) : ℝ)) := fun j => by
        induction j with
        | zero => simp [cis1]
        | succ k ih => rw [pow_succ, ih, ← cis1_add]; congr 1; push_cast; ring
      rw [mul_pow, ← mul_assoc, mul_assoc ((esym b j : ℂ) * (r : ℂ) ^ j)]
      congr 1
      rw [hcpow j, ← cis1_add]; congr 1; push_cast; ring
    simp_rw [hexp]
    rw [sum_comm, mul_sum]
    have hterm : ∀ j ∈ range (n + 1),
        (1 / ((n + 1 : ℕ) : ℂ)) * ∑ m ∈ range (n + 1),
          ((esym b j : ℂ) * (r : ℂ) ^ j) *
            cis1 ((((j : ℤ) - (s : ℤ) : ℤ) : ℝ) * (m : ℝ) / ((n + 1 : ℕ) : ℝ)) =
        if j = s then (esym b s : ℂ) * (r : ℂ) ^ s else 0 := by
      intro j hj
      rw [mem_range] at hj
      rw [← mul_sum, mul_left_comm]
      by_cases hjs : j = s
      · subst hjs
        simp only [↓reduceIte, sub_self, Int.cast_zero, zero_mul, zero_div,
          show cis1 0 = 1 by simp [cis1], sum_const, card_range, nsmul_eq_mul, mul_one,
          one_div_mul_cancel hNC, mul_one]
      · simp only [hjs, ↓reduceIte]
        set d : ℤ := (j : ℤ) - (s : ℤ)
        have hd0 : d ≠ 0 := by omega
        have hdN : d.natAbs < n + 1 := by omega
        -- Same geometric sum as Score.sum_cis1_grid_eq_zero
        set z : ℂ := cis1 ((d : ℝ) / ((n + 1 : ℕ) : ℝ))
        have hpow : ∀ m : ℕ, cis1 ((d : ℝ) * (m : ℝ) / ((n + 1 : ℕ) : ℝ)) = z ^ m := fun m => by
          induction m with
          | zero => simp [cis1]
          | succ q ih => rw [pow_succ, ← ih]; dsimp only [z]; rw [← cis1_add]; congr 1; push_cast; ring
        have hz_ne : z ≠ 1 := by
          intro h1
          dsimp only [z, cis1] at h1
          rw [Complex.exp_eq_one_iff] at h1
          obtain ⟨k, hk⟩ := h1
          have hpi : (2 * π * Complex.I : ℂ) ≠ 0 :=
            mul_ne_zero (by exact_mod_cast (show (2 * π : ℝ) ≠ 0 by positivity)) Complex.I_ne_zero
          have hmk : (d : ℂ) = (k : ℂ) * ((n + 1 : ℕ) : ℂ) := by
            have hmul : 2 * ↑π * Complex.I * ((d : ℂ) / ((n + 1 : ℕ) : ℂ)) = 2 * ↑π * Complex.I * (k : ℂ) := by
              calc _ = 2 * ↑π * Complex.I * ↑((d : ℝ) / ((n + 1 : ℕ) : ℝ)) := by push_cast; ring
                _ = (k : ℂ) * (2 * ↑π * Complex.I) := hk
                _ = _ := by ring
            exact (div_eq_iff hNC).mp (mul_left_cancel₀ hpi hmul)
          have hdZ : d = k * ((n + 1 : ℕ) : ℤ) := by exact_mod_cast hmk
          have hdvd : (n + 1) ∣ d.natAbs := Int.natCast_dvd.mp ⟨k, by linarith⟩
          have hle := Nat.le_of_dvd (Int.natAbs_pos.mpr hd0) hdvd
          omega
        have hzN : z ^ (n + 1) = 1 := by
          rw [← hpow (n + 1), mul_div_cancel_right₀ _ hNR.ne']
          unfold cis1
          have harg : 2 * ↑π * Complex.I * (d : ℂ) = (d : ℂ) * (2 * ↑π * Complex.I) := by ring
          rw [show ((d : ℝ) : ℂ) = (d : ℂ) by push_cast; rfl, harg, Complex.exp_int_mul_two_pi_mul_I]
        simp_rw [hpow]
        rw [geom_sum_eq hz_ne, hzN, sub_self, zero_div, mul_zero, mul_zero]
    rw [sum_congr rfl hterm, sum_ite_eq' (range (n + 1)) s, ite_eq_left_iff.mpr fun h => absurd (mem_range.mpr (by omega)) h]
  have hnorm : ‖(esym b s : ℂ) * (r : ℂ) ^ s‖ = |esym b s| * r ^ s := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_pow, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hr]
  rw [← hnorm, hcoeff, norm_mul, norm_div, norm_one, Complex.norm_natCast]
  calc (1 / ((n + 1 : ℕ) : ℝ)) * ‖∑ m ∈ range (n + 1),
          prodPoly b ((r : ℂ) * cis1 ((m : ℝ) / ((n + 1 : ℕ) : ℝ))) *
            cis1 (-((s : ℝ) * (m : ℝ) / ((n + 1 : ℕ) : ℝ)))‖
      ≤ (1 / ((n + 1 : ℕ) : ℝ)) * ∑ m ∈ range (n + 1),
          ‖prodPoly b ((r : ℂ) * cis1 ((m : ℝ) / ((n + 1 : ℕ) : ℝ))) *
            cis1 (-((s : ℝ) * (m : ℝ) / ((n + 1 : ℕ) : ℝ)))‖ :=
        mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
    _ ≤ (1 / ((n + 1 : ℕ) : ℝ)) * ∑ _m ∈ range (n + 1), M := by
        refine mul_le_mul_of_nonneg_left (sum_le_sum fun m _ => ?_) (by positivity)
        rw [norm_mul, norm_cis1, mul_one]; exact hM _
    _ = M := by rw [sum_const, card_range, nsmul_eq_mul, ← mul_assoc, one_div_mul_cancel hNR.ne', one_mul]

/-! ## 2. Log-Modulus `L(u, y)`, `G(u)`, Derivatives & `B = 0`-Safe Quadratic Bound -/

/-- `L(u, y) = (1 / (2 n)) * ∑_i ln(1 + 2 y (e^u b_i) + (e^u b_i)^2)`. -/
noncomputable def Lfun {n : ℕ} (b : Fin n → ℝ) (u y : ℝ) : ℝ :=
  (1 / (2 * (n : ℝ))) * ∑ i : Fin n, Real.log (1 + 2 * y * (Real.exp u * b i) + (Real.exp u * b i) ^ 2)

/-- `L_u(u, y) = (1 / n) * ∑_i (y d_i + d_i^2) / (1 + 2 y d_i + d_i^2)`. -/
noncomputable def Lufun {n : ℕ} (b : Fin n → ℝ) (u y : ℝ) : ℝ :=
  (1 / (n : ℝ)) * ∑ i : Fin n,
    (y * (Real.exp u * b i) + (Real.exp u * b i) ^ 2) / (1 + 2 * y * (Real.exp u * b i) + (Real.exp u * b i) ^ 2)

/-- `L_y(u, y) = (1 / n) * ∑_i d_i / (1 + 2 y d_i + d_i^2)`. -/
noncomputable def Lyfun {n : ℕ} (b : Fin n → ℝ) (u y : ℝ) : ℝ :=
  (1 / (n : ℝ)) * ∑ i : Fin n,
    (Real.exp u * b i) / (1 + 2 * y * (Real.exp u * b i) + (Real.exp u * b i) ^ 2)

/-- `G(u) = sup_{y ∈ [-1, 1]} L(u, y)`. -/
noncomputable def Gfun {n : ℕ} (b : Fin n → ℝ) (u : ℝ) : ℝ :=
  sSup (Lfun b u '' Set.Icc (-1 : ℝ) 1)

/-- Safety bound on `d_i = e^u b_i` and `D_i = 1 + 2 y d_i + d_i^2` for `u ≤ ε / 8`, `0 < ε ≤ 1/2`. -/
private lemma rad_safe {ε u bi y : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2)
    (hb : |bi| ≤ 1 / (1 + ε)) (hu : u ≤ ε / 8) (hy : y ∈ Set.Icc (-1 : ℝ) 1) :
    |Real.exp u * bi| ≤ 1 - ε / 2 ∧
    ε ^ 2 / 4 ≤ 1 + 2 * y * (Real.exp u * bi) + (Real.exp u * bi) ^ 2 ∧
    1 + 2 * y * (Real.exp u * bi) + (Real.exp u * bi) ^ 2 ≤ 4 := by
  have hexp : Real.exp u ≤ 1 + ε / 4 := by
    have h1 : Real.exp u ≤ Real.exp (ε / 8) := Real.exp_le_exp.mpr hu
    have h2 : 1 - ε / 8 ≤ Real.exp (-(ε / 8)) := by linarith [Real.add_one_le_exp (-(ε / 8))]
    have h3 : Real.exp (ε / 8) ≤ 1 / (1 - ε / 8) := by
      rw [le_div_iff₀ (by linarith)]
      have hmul := mul_le_mul_of_nonneg_left h2 (Real.exp_pos (ε / 8)).le
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at hmul
      linarith
    have h4 : 1 / (1 - ε / 8) ≤ 1 + ε / 4 := by
      rw [div_le_iff₀ (by linarith)]; nlinarith
    linarith
  have hd : |Real.exp u * bi| ≤ 1 - ε / 2 := by
    rw [abs_mul, abs_of_pos (Real.exp_pos u)]
    have hmul : Real.exp u * |bi| ≤ (1 + ε / 4) * (1 / (1 + ε)) :=
      mul_le_mul hexp hb (abs_nonneg _) (by linarith)
    have hfrac : (1 + ε / 4) * (1 / (1 + ε)) ≤ 1 - ε / 2 := by
      rw [mul_one_div, div_le_iff₀ (by linarith)]; nlinarith
    linarith
  set d := Real.exp u * bi
  have hd_le1 : |d| ≤ 1 := by linarith
  have h1 : (1 - |d|) ^ 2 ≤ 1 + 2 * y * d + d ^ 2 := by
    have habs : -|d| ≤ y * d := by
      have h1 : |y * d| ≤ |d| := by
        rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) (abs_le.mpr ⟨hy.1, hy.2⟩)
      exact (abs_le.mp h1).1
    nlinarith [sq_abs d]
  have h2 : 1 + 2 * y * d + d ^ 2 ≤ (1 + |d|) ^ 2 := by
    have habs : y * d ≤ |d| := by
      have h1 : |y * d| ≤ |d| := by
        rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) (abs_le.mpr ⟨hy.1, hy.2⟩)
      exact (abs_le.mp h1).2
    nlinarith [sq_abs d]
  refine ⟨hd, ?_, ?_⟩
  · nlinarith
  · nlinarith

private lemma rad_D_pos {ε u bi y : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2)
    (hb : |bi| ≤ 1 / (1 + ε)) (hu : u ≤ ε / 8) (hy : y ∈ Set.Icc (-1 : ℝ) 1) :
    0 < 1 + 2 * y * (Real.exp u * bi) + (Real.exp u * bi) ^ 2 :=
  lt_of_lt_of_le (by positivity : 0 < ε ^ 2 / 4) (rad_safe hε0 hε1 hb hu hy).2.1

/-- Modulus of `prodPoly b (e^u * cis1 θ)` equals `exp(n * Lfun b u (cos (2π θ)))`. -/
private lemma norm_prodPoly_eq_exp_Lfun {n : ℕ} (hn : 1 ≤ n) (b : Fin n → ℝ) {ε u : ℝ}
    (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) (hb : ∀ i, |b i| ≤ 1 / (1 + ε)) (hu : u ≤ ε / 8) (θ : ℝ) :
    ‖prodPoly b ((Real.exp u : ℂ) * cis1 θ)‖ = Real.exp ((n : ℝ) * Lfun b u (Real.cos (2 * π * θ))) := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  unfold prodPoly Lfun
  rw [norm_prod]
  have hfac : ∀ i : Fin n, ‖(1 : ℂ) + (b i : ℂ) * ((Real.exp u : ℂ) * cis1 θ)‖ ^ 2 =
      1 + 2 * Real.cos (2 * π * θ) * (Real.exp u * b i) + (Real.exp u * b i) ^ 2 := fun i => by
    rw [cis1_eq]
    have hre : ((1 : ℂ) + (b i : ℂ) * ((Real.exp u : ℂ) * (((Real.cos (2 * π * θ) : ℝ) : ℂ) +
        ((Real.sin (2 * π * θ) : ℝ) : ℂ) * Complex.I))).re =
        1 + (Real.exp u * b i) * Real.cos (2 * π * θ) := by
      simp only [Complex.add_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, Complex.add_im, Complex.mul_im]; ring
    have him : ((1 : ℂ) + (b i : ℂ) * ((Real.exp u : ℂ) * (((Real.cos (2 * π * θ) : ℝ) : ℂ) +
        ((Real.sin (2 * π * θ) : ℝ) : ℂ) * Complex.I))).im =
        (Real.exp u * b i) * Real.sin (2 * π * θ) := by
      simp only [Complex.add_im, Complex.one_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, Complex.add_re, Complex.mul_re]; ring
    rw [Complex.sq_norm, Complex.normSq_apply, hre, him]
    have hsc := Real.sin_sq_add_cos_sq (2 * π * θ)
    nlinarith
  have hsq : ‖∏ i : Fin n, ((1 : ℂ) + (b i : ℂ) * ((Real.exp u : ℂ) * cis1 θ))‖ ^ 2 =
      (Real.exp ((n : ℝ) * ((1 / (2 * (n : ℝ))) * ∑ i : Fin n,
        Real.log (1 + 2 * Real.cos (2 * π * θ) * (Real.exp u * b i) + (Real.exp u * b i) ^ 2)))) ^ 2 := by
    rw [norm_prod, ← Finset.prod_pow]
    simp_rw [hfac]
    rw [← Real.exp_nat_mul]
    have hsimp : (2 : ℕ) * ((n : ℝ) * (1 / (2 * (n : ℝ)) *
        ∑ i : Fin n, Real.log (1 + 2 * Real.cos (2 * π * θ) * (Real.exp u * b i) + (Real.exp u * b i) ^ 2))) =
        ∑ i : Fin n, Real.log (1 + 2 * Real.cos (2 * π * θ) * (Real.exp u * b i) + (Real.exp u * b i) ^ 2) := by
      push_cast; field_simp [hnR.ne']
    rw [hsimp, Real.exp_sum]
    refine prod_congr rfl fun i _ => ?_
    have hpos : 0 < 1 + 2 * Real.cos (2 * π * θ) * (Real.exp u * b i) + (Real.exp u * b i) ^ 2 :=
      rad_D_pos hε0 hε1 (hb i) hu ⟨Real.neg_one_le_cos (2 * π * θ), Real.cos_le_one (2 * π * θ)⟩
    exact (Real.exp_log hpos).symm
  rw [norm_prod] at hsq
  have hnn1 : 0 ≤ ∏ i : Fin n, ‖(1 : ℂ) + (b i : ℂ) * ((Real.exp u : ℂ) * cis1 θ)‖ :=
    prod_nonneg fun _ _ => norm_nonneg _
  have hnn2 : 0 ≤ Real.exp ((n : ℝ) * ((1 / (2 * (n : ℝ))) * ∑ i : Fin n,
      Real.log (1 + 2 * Real.cos (2 * π * θ) * (Real.exp u * b i) + (Real.exp u * b i) ^ 2))) :=
    (Real.exp_pos _).le
  nlinarith

/-- Continuity of `y ↦ Lfun b u y` on `[-1, 1]` and attainment of `Gfun b u`. -/
private lemma exists_max_Lfun {n : ℕ} (b : Fin n → ℝ) {ε u : ℝ}
    (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) (hb : ∀ i, |b i| ≤ 1 / (1 + ε)) (hu : u ≤ ε / 8) :
    ∃ y₀ ∈ Set.Icc (-1 : ℝ) 1, Lfun b u y₀ = Gfun b u ∧ IsMaxOn (Lfun b u) (Set.Icc (-1 : ℝ) 1) y₀ := by
  have hcont : ContinuousOn (Lfun b u) (Set.Icc (-1 : ℝ) 1) := by
    unfold Lfun
    refine continuousOn_const.mul (continuousOn_finsetSum univ fun i _ => ?_)
    refine ContinuousOn.log ?_ fun y hy => (rad_D_pos hε0 hε1 (hb i) hu hy).ne'
    exact ((continuousOn_const.add ((continuousOn_const.mul continuousOn_id).mul continuousOn_const)).add continuousOn_const)
  obtain ⟨y₀, hy₀, hmax⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr (by norm_num : (-1 : ℝ) ≤ 1)) hcont
  refine ⟨y₀, hy₀, ?_, hmax⟩
  unfold Gfun
  have hgr : IsGreatest (Lfun b u '' Set.Icc (-1 : ℝ) 1) (Lfun b u y₀) :=
    ⟨⟨y₀, hy₀, rfl⟩, fun z hz => by obtain ⟨y, hy, rfl⟩ := hz; exact hmax hy⟩
  exact hgr.csSup_eq.symm

private lemma Lfun_le_Gfun {n : ℕ} (b : Fin n → ℝ) {ε u y : ℝ}
    (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) (hb : ∀ i, |b i| ≤ 1 / (1 + ε)) (hu : u ≤ ε / 8)
    (hy : y ∈ Set.Icc (-1 : ℝ) 1) :
    Lfun b u y ≤ Gfun b u := by
  obtain ⟨y₀, _, hG, hmax⟩ := exists_max_Lfun b hε0 hε1 hb hu
  rw [← hG]; exact hmax hy

private lemma hasDerivAt_Lfun_y {n : ℕ} (b : Fin n → ℝ) {ε u y : ℝ}
    (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) (hb : ∀ i, |b i| ≤ 1 / (1 + ε)) (hu : u ≤ ε / 8)
    (hy : y ∈ Set.Icc (-1 : ℝ) 1) :
    HasDerivAt (fun t => Lfun b u t) (Lyfun b u y) y := by
  unfold Lfun Lyfun
  have hterm : ∀ i : Fin n, HasDerivAt
      (fun t => Real.log (1 + 2 * t * (Real.exp u * b i) + (Real.exp u * b i) ^ 2))
      (2 * (Real.exp u * b i) / (1 + 2 * y * (Real.exp u * b i) + (Real.exp u * b i) ^ 2)) y := fun i => by
    have hpos := rad_D_pos hε0 hε1 (hb i) hu hy
    have hlin : HasDerivAt (fun t => 1 + 2 * t * (Real.exp u * b i) + (Real.exp u * b i) ^ 2)
        (2 * (Real.exp u * b i)) y := by
      have h1 : HasDerivAt (fun t => 2 * t * (Real.exp u * b i)) (2 * 1 * (Real.exp u * b i)) y :=
        ((hasDerivAt_id' y).const_mul 2).mul_const (Real.exp u * b i)
      simpa only [mul_one] using (h1.const_add 1).add_const ((Real.exp u * b i) ^ 2)
    exact hlin.log hpos.ne'
  have hsum := (HasDerivAt.fun_sum fun i (_ : i ∈ univ) => hterm i).const_mul (1 / (2 * (n : ℝ)))
  convert hsum using 1
  rw [mul_sum, mul_sum]; refine sum_congr rfl fun i _ => by ring

private lemma hasDerivAt_Lyfun_y {n : ℕ} (b : Fin n → ℝ) {ε u y : ℝ}
    (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) (hb : ∀ i, |b i| ≤ 1 / (1 + ε)) (hu : u ≤ ε / 8)
    (hy : y ∈ Set.Icc (-1 : ℝ) 1) :
    HasDerivAt (fun t => Lyfun b u t)
      (-(2 / (n : ℝ)) * ∑ i : Fin n,
        (Real.exp u * b i) ^ 2 / (1 + 2 * y * (Real.exp u * b i) + (Real.exp u * b i) ^ 2) ^ 2) y := by
  unfold Lyfun
  have hterm : ∀ i : Fin n, HasDerivAt
      (fun t => (Real.exp u * b i) / (1 + 2 * t * (Real.exp u * b i) + (Real.exp u * b i) ^ 2))
      (-(2 * (Real.exp u * b i) ^ 2) / (1 + 2 * y * (Real.exp u * b i) + (Real.exp u * b i) ^ 2) ^ 2) y := fun i => by
    have hpos := rad_D_pos hε0 hε1 (hb i) hu hy
    have hlin : HasDerivAt (fun t => 1 + 2 * t * (Real.exp u * b i) + (Real.exp u * b i) ^ 2)
        (2 * (Real.exp u * b i)) y := by
      have h1 : HasDerivAt (fun t => 2 * t * (Real.exp u * b i)) (2 * 1 * (Real.exp u * b i)) y :=
        ((hasDerivAt_id' y).const_mul 2).mul_const (Real.exp u * b i)
      simpa only [mul_one] using (h1.const_add 1).add_const ((Real.exp u * b i) ^ 2)
    convert (hasDerivAt_const y (Real.exp u * b i)).div hlin hpos.ne' using 1; ring
  have hsum := (HasDerivAt.fun_sum fun i (_ : i ∈ univ) => hterm i).const_mul (1 / (n : ℝ))
  convert hsum using 1
  rw [mul_sum, mul_sum]; refine sum_congr rfl fun i _ => by ring

private lemma hasDerivAt_Lfun_u {n : ℕ} (b : Fin n → ℝ) {ε u y : ℝ}
    (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) (hb : ∀ i, |b i| ≤ 1 / (1 + ε)) (hu : u ≤ ε / 8)
    (hy : y ∈ Set.Icc (-1 : ℝ) 1) :
    HasDerivAt (fun t => Lfun b t y) (Lufun b u y) u := by
  unfold Lfun Lufun
  have hterm : ∀ i : Fin n, HasDerivAt
      (fun t => Real.log (1 + 2 * y * (Real.exp t * b i) + (Real.exp t * b i) ^ 2))
      ((2 * y * (Real.exp u * b i) + 2 * (Real.exp u * b i) ^ 2) /
        (1 + 2 * y * (Real.exp u * b i) + (Real.exp u * b i) ^ 2)) u := fun i => by
    have hpos := rad_D_pos hε0 hε1 (hb i) hu hy
    have hd : HasDerivAt (fun t => Real.exp t * b i) (Real.exp u * b i) u :=
      (Real.hasDerivAt_exp u).mul_const (b i)
    have hD : HasDerivAt (fun t => 1 + 2 * y * (Real.exp t * b i) + (Real.exp t * b i) ^ 2)
        (2 * y * (Real.exp u * b i) + 2 * (Real.exp u * b i) ^ 2) u := by
      have h1 := (hd.const_mul (2 * y)).const_add 1
      have h2 := hd.pow 2
      convert h1.add h2 using 1; push_cast; ring
    exact hD.log hpos.ne'
  have hsum := (HasDerivAt.fun_sum fun i (_ : i ∈ univ) => hterm i).const_mul (1 / (2 * (n : ℝ)))
  convert hsum using 1
  rw [mul_sum, mul_sum]; refine sum_congr rfl fun i _ => by ring

private lemma hasDerivAt_Lufun_u {n : ℕ} (b : Fin n → ℝ) {ε u y : ℝ}
    (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) (hb : ∀ i, |b i| ≤ 1 / (1 + ε)) (hu : u ≤ ε / 8)
    (hy : y ∈ Set.Icc (-1 : ℝ) 1) :
    HasDerivAt (fun t => Lufun b t y)
      ((1 / (n : ℝ)) * ∑ i : Fin n,
        (Real.exp u * b i) * (y + 2 * (Real.exp u * b i) + y * (Real.exp u * b i) ^ 2) /
          (1 + 2 * y * (Real.exp u * b i) + (Real.exp u * b i) ^ 2) ^ 2) u := by
  unfold Lufun
  have hterm : ∀ i : Fin n, HasDerivAt
      (fun t => (y * (Real.exp t * b i) + (Real.exp t * b i) ^ 2) /
        (1 + 2 * y * (Real.exp t * b i) + (Real.exp t * b i) ^ 2))
      ((Real.exp u * b i) * (y + 2 * (Real.exp u * b i) + y * (Real.exp u * b i) ^ 2) /
        (1 + 2 * y * (Real.exp u * b i) + (Real.exp u * b i) ^ 2) ^ 2) u := fun i => by
    have hpos := rad_D_pos hε0 hε1 (hb i) hu hy
    have hd : HasDerivAt (fun t => Real.exp t * b i) (Real.exp u * b i) u :=
      (Real.hasDerivAt_exp u).mul_const (b i)
    have hnum : HasDerivAt (fun t => y * (Real.exp t * b i) + (Real.exp t * b i) ^ 2)
        (y * (Real.exp u * b i) + 2 * (Real.exp u * b i) ^ 2) u := by
      convert (hd.const_mul y).add (hd.pow 2) using 1; push_cast; ring
    have hden : HasDerivAt (fun t => 1 + 2 * y * (Real.exp t * b i) + (Real.exp t * b i) ^ 2)
        (2 * y * (Real.exp u * b i) + 2 * (Real.exp u * b i) ^ 2) u := by
      convert ((hd.const_mul (2 * y)).const_add 1).add (hd.pow 2) using 1; push_cast; ring
    convert hnum.div hden hpos.ne' using 1; ring
  exact (HasDerivAt.fun_sum fun i (_ : i ∈ univ) => hterm i).const_mul (1 / (n : ℝ))

private lemma hasDerivAt_Lufun_y {n : ℕ} (b : Fin n → ℝ) {ε u y : ℝ}
    (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) (hb : ∀ i, |b i| ≤ 1 / (1 + ε)) (hu : u ≤ ε / 8)
    (hy : y ∈ Set.Icc (-1 : ℝ) 1) :
    HasDerivAt (fun t => Lufun b u t)
      ((1 / (n : ℝ)) * ∑ i : Fin n,
        (Real.exp u * b i) * (1 - (Real.exp u * b i) ^ 2) /
          (1 + 2 * y * (Real.exp u * b i) + (Real.exp u * b i) ^ 2) ^ 2) y := by
  unfold Lufun
  have hterm : ∀ i : Fin n, HasDerivAt
      (fun t => (t * (Real.exp u * b i) + (Real.exp u * b i) ^ 2) /
        (1 + 2 * t * (Real.exp u * b i) + (Real.exp u * b i) ^ 2))
      ((Real.exp u * b i) * (1 - (Real.exp u * b i) ^ 2) /
        (1 + 2 * y * (Real.exp u * b i) + (Real.exp u * b i) ^ 2) ^ 2) y := fun i => by
    have hpos := rad_D_pos hε0 hε1 (hb i) hu hy
    have hnum : HasDerivAt (fun t => t * (Real.exp u * b i) + (Real.exp u * b i) ^ 2) (Real.exp u * b i) y := by
      simpa only [one_mul] using ((hasDerivAt_id' y).mul_const (Real.exp u * b i)).add_const ((Real.exp u * b i) ^ 2)
    have hden : HasDerivAt (fun t => 1 + 2 * t * (Real.exp u * b i) + (Real.exp u * b i) ^ 2)
        (2 * (Real.exp u * b i)) y := by
      have h1 : HasDerivAt (fun t => 2 * t * (Real.exp u * b i)) (2 * 1 * (Real.exp u * b i)) y :=
        ((hasDerivAt_id' y).const_mul 2).mul_const (Real.exp u * b i)
      simpa only [mul_one] using (h1.const_add 1).add_const ((Real.exp u * b i) ^ 2)
    convert hnum.div hden hpos.ne' using 1; ring
  exact (HasDerivAt.fun_sum fun i (_ : i ∈ univ) => hterm i).const_mul (1 / (n : ℝ))

/-- Lipschitz continuity of `Gfun b` on `(-∞, ε / 8]`. -/
private lemma continuousOn_Gfun {n : ℕ} (hn : 1 ≤ n) (b : Fin n → ℝ) {ε a : ℝ}
    (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) (hb : ∀ i, |b i| ≤ 1 / (1 + ε)) (_ha : a ≤ ε / 8) :
    ContinuousOn (Gfun b) (Set.Icc a (ε / 8)) := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hLu_bd : ∀ u ∈ Set.Icc a (ε / 8), ∀ y ∈ Set.Icc (-1 : ℝ) 1, |Lufun b u y| ≤ 8 / ε ^ 2 := by
    intro u hu y hy
    unfold Lufun
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / n)]
    calc (1 / (n : ℝ)) * |∑ i : Fin n, (y * (Real.exp u * b i) + (Real.exp u * b i) ^ 2) /
            (1 + 2 * y * (Real.exp u * b i) + (Real.exp u * b i) ^ 2)|
        ≤ (1 / (n : ℝ)) * ∑ i : Fin n, |(y * (Real.exp u * b i) + (Real.exp u * b i) ^ 2) /
            (1 + 2 * y * (Real.exp u * b i) + (Real.exp u * b i) ^ 2)| :=
          mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (by positivity)
      _ ≤ (1 / (n : ℝ)) * ∑ _i : Fin n, (8 / ε ^ 2) := by
          refine mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => ?_) (by positivity)
          obtain ⟨hd, hDlo, _⟩ := rad_safe hε0 hε1 (hb i) hu.2 hy
          have hd1 : |Real.exp u * b i| ≤ 1 := by linarith
          have hy1 : |y| ≤ 1 := abs_le.mpr ⟨hy.1, hy.2⟩
          have hnum : |y * (Real.exp u * b i) + (Real.exp u * b i) ^ 2| ≤ 2 := by
            calc |y * (Real.exp u * b i) + (Real.exp u * b i) ^ 2|
                ≤ |y * (Real.exp u * b i)| + |(Real.exp u * b i) ^ 2| := abs_add_le _ _
              _ = |y| * |Real.exp u * b i| + |Real.exp u * b i| ^ 2 := by rw [abs_mul, abs_pow]
              _ ≤ 1 * 1 + 1 ^ 2 := by nlinarith [abs_nonneg y, abs_nonneg (Real.exp u * b i)]
              _ = 2 := by norm_num
          rw [abs_div, abs_of_pos (rad_D_pos hε0 hε1 (hb i) hu.2 hy)]
          calc |y * (Real.exp u * b i) + (Real.exp u * b i) ^ 2| / (1 + 2 * y * (Real.exp u * b i) + (Real.exp u * b i) ^ 2)
              ≤ 2 / (ε ^ 2 / 4) := div_le_div₀ (by norm_num) hnum (by positivity) hDlo
            _ = 8 / ε ^ 2 := by ring
      _ = 8 / ε ^ 2 := by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc, one_div_mul_cancel hnR.ne', one_mul]
  have hlip : ∀ u ∈ Set.Icc a (ε / 8), ∀ v ∈ Set.Icc a (ε / 8), |Gfun b u - Gfun b v| ≤ (8 / ε ^ 2) * |u - v| := by
    intro u hu v hv
    have hL_diff : ∀ y ∈ Set.Icc (-1 : ℝ) 1, |Lfun b u y - Lfun b v y| ≤ (8 / ε ^ 2) * |u - v| := fun y hy => by
      have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := fun t => Lfun b t y)
        (f' := fun t => Lufun b t y) (s := Set.Icc a (ε / 8))
        (fun t ht => (hasDerivAt_Lfun_u b hε0 hε1 hb ht.2 hy).hasDerivWithinAt)
        (fun t ht => by simpa [Real.norm_eq_abs] using hLu_bd t ht y hy)
        (convex_Icc a (ε / 8)) hv hu
      simpa [Real.norm_eq_abs] using h
    obtain ⟨yu, hyu, hGu, _⟩ := exists_max_Lfun b hε0 hε1 hb hu.2
    obtain ⟨yv, hyv, hGv, _⟩ := exists_max_Lfun b hε0 hε1 hb hv.2
    rw [abs_le]
    have h1 : Gfun b u - Gfun b v ≤ (8 / ε ^ 2) * |u - v| := by
      have hle := Lfun_le_Gfun b hε0 hε1 hb hv.2 hyu
      have hd := (abs_le.mp (hL_diff yu hyu)).2
      linarith
    have h2 : Gfun b v - Gfun b u ≤ (8 / ε ^ 2) * |u - v| := by
      have hle := Lfun_le_Gfun b hε0 hε1 hb hu.2 hyv
      have hd := (abs_le.mp (hL_diff yv hyv)).1
      linarith
    exact ⟨by linarith, h1⟩
  rw [Metric.continuousOn_iff]
  intro u hu δ hδ
  refine ⟨δ / (8 / ε ^ 2 + 1), by positivity, fun v hv hdist => ?_⟩
  rw [Real.dist_eq] at hdist ⊢
  calc |Gfun b v - Gfun b u| ≤ (8 / ε ^ 2) * |v - u| := hlip v hv u hu
    _ < (8 / ε ^ 2) * (δ / (8 / ε ^ 2 + 1)) := mul_lt_mul_of_pos_left hdist (by positivity)
    _ ≤ δ := by
        rw [mul_div_assoc', div_le_iff₀ (by positivity)]
        nlinarith

/-- **`B = 0`-Safe Quadratic Upper Bound on `G(u_* + h)`** (verified constant `1056`):
for any `u_* ≤ 0`, maximizer `y_* ∈ [-1, 1]` of `L(u_*, ·)`, `K := L_u(u_*, y_*)`, and `|h| ≤ ε / 8`:
`G(u_* + h) ≤ G(u_*) + K * h + 1056 * ε^{-8} * h^2`. -/
theorem Gfun_quad_upper {n : ℕ} (hn : 1 ≤ n) (b : Fin n → ℝ) {ε u₀ y₀ h : ℝ}
    (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) (hb : ∀ i, |b i| ≤ 1 / (1 + ε))
    (hu₀ : u₀ ≤ 0) (hy₀ : y₀ ∈ Set.Icc (-1 : ℝ) 1)
    (hG₀ : Lfun b u₀ y₀ = Gfun b u₀) (hmax : IsMaxOn (Lfun b u₀) (Set.Icc (-1 : ℝ) 1) y₀)
    (hh : |h| ≤ ε / 8) :
    Gfun b (u₀ + h) ≤ Gfun b u₀ + Lufun b u₀ y₀ * h + (1056 / ε ^ 8) * h ^ 2 := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have huh : u₀ + h ≤ ε / 8 := by linarith [(abs_le.mp hh).2]
  obtain ⟨y₁, hy₁, hG₁, _⟩ := exists_max_Lfun b hε0 hε1 hb huh
  rw [← hG₁, ← hG₀]
  set B : ℝ := (1 / (n : ℝ)) * ∑ i : Fin n, (Real.exp u₀ * b i) ^ 2
  have hB0 : 0 ≤ B := mul_nonneg (by positivity) (sum_nonneg fun _ _ => sq_nonneg _)
  -- Step 1: Taylor in `u` at fixed `y₁`: `L(u₀ + h, y₁) ≤ L(u₀, y₁) + L_u(u₀, y₁) * h + (32 / ε^4) * h^2`
  have hstep1 : Lfun b (u₀ + h) y₁ ≤ Lfun b u₀ y₁ + Lufun b u₀ y₁ * h + (32 / ε ^ 4) * h ^ 2 := by
    have hlo : u₀ - |h| ≤ u₀ + h := by linarith [neg_abs_le h]
    have hhi : u₀ + h ≤ u₀ + |h| := by linarith [le_abs_self h]
    have htop : u₀ + |h| ≤ ε / 8 := by linarith
    have ht := taylor2_upper (f := fun t => Lfun b t y₁) (f' := fun t => Lufun b t y₁)
      (f'' := fun t => (1 / (n : ℝ)) * ∑ i : Fin n,
        (Real.exp t * b i) * (y₁ + 2 * (Real.exp t * b i) + y₁ * (Real.exp t * b i) ^ 2) /
          (1 + 2 * y₁ * (Real.exp t * b i) + (Real.exp t * b i) ^ 2) ^ 2)
      (a := u₀ - |h|) (b := u₀ + |h|) (M := 64 / ε ^ 4)
      (fun t ht => hasDerivAt_Lfun_u b hε0 hε1 hb (ht.2.trans htop) hy₁)
      (fun t ht => hasDerivAt_Lufun_u b hε0 hε1 hb (ht.2.trans htop) hy₁)
      (fun t ht => by
        calc (1 / (n : ℝ)) * ∑ i : Fin n,
              (Real.exp t * b i) * (y₁ + 2 * (Real.exp t * b i) + y₁ * (Real.exp t * b i) ^ 2) /
                (1 + 2 * y₁ * (Real.exp t * b i) + (Real.exp t * b i) ^ 2) ^ 2
            ≤ (1 / (n : ℝ)) * ∑ _i : Fin n, (64 / ε ^ 4) := by
              refine mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => ?_) (by positivity)
              obtain ⟨hd, hDlo, _⟩ := rad_safe hε0 hε1 (hb i) (ht.2.trans htop) hy₁
              set d := Real.exp t * b i
              have hd1 : |d| ≤ 1 := by linarith
              have hy1 : |y₁| ≤ 1 := abs_le.mpr ⟨hy₁.1, hy₁.2⟩
              have hnum : |d * (y₁ + 2 * d + y₁ * d ^ 2)| ≤ 4 := by
                rw [abs_mul]
                have h2 : |y₁ + 2 * d + y₁ * d ^ 2| ≤ 4 := by
                  calc |y₁ + 2 * d + y₁ * d ^ 2|
                      ≤ |y₁ + 2 * d| + |y₁ * d ^ 2| := abs_add_le _ _
                    _ ≤ (|y₁| + |2 * d|) + |y₁ * d ^ 2| := add_le_add (abs_add_le _ _) le_rfl
                    _ = |y₁| + 2 * |d| + |y₁| * |d| ^ 2 := by
                        have h2d : |2 * d| = 2 * |d| := by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
                        have hyd : |y₁ * d ^ 2| = |y₁| * |d| ^ 2 := by rw [abs_mul, abs_pow]
                        rw [h2d, hyd]
                    _ ≤ 1 + 2 * 1 + 1 * 1 ^ 2 := by nlinarith [abs_nonneg y₁, abs_nonneg d]
                    _ = 4 := by norm_num
                nlinarith [abs_nonneg d]
              have hDsq : (ε ^ 2 / 4) ^ 2 ≤ (1 + 2 * y₁ * d + d ^ 2) ^ 2 :=
                pow_le_pow_left₀ (by positivity) hDlo 2
              calc d * (y₁ + 2 * d + y₁ * d ^ 2) / (1 + 2 * y₁ * d + d ^ 2) ^ 2
                  ≤ 4 / (ε ^ 2 / 4) ^ 2 := div_le_div₀ (by norm_num) ((le_abs_self _).trans hnum) (by positivity) hDsq
                _ = 64 / ε ^ 4 := by ring
          _ = 64 / ε ^ 4 := by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc, one_div_mul_cancel hnR.ne', one_mul])
      (x₀ := u₀) (x := u₀ + h) ⟨by linarith [abs_nonneg h], by linarith [abs_nonneg h]⟩ ⟨hlo, hhi⟩
    have heq : u₀ + h - u₀ = h := by ring
    rw [heq] at ht
    linarith [ht, show (64 / ε ^ 4) / 2 * h ^ 2 = (32 / ε ^ 4) * h ^ 2 by ring]
  -- Step 2: Concavity in `y` at `u₀` + boundary variational inequality: `L(u₀, y₁) ≤ L(u₀, y₀) - (B / 16) * (y₁ - y₀)^2`
  have hstep2 : Lfun b u₀ y₁ ≤ Lfun b u₀ y₀ - (B / 16) * (y₁ - y₀) ^ 2 := by
    have ht := taylor2_upper (f := fun t => Lfun b u₀ t) (f' := fun t => Lyfun b u₀ t)
      (f'' := fun t => -(2 / (n : ℝ)) * ∑ i : Fin n,
        (Real.exp u₀ * b i) ^ 2 / (1 + 2 * t * (Real.exp u₀ * b i) + (Real.exp u₀ * b i) ^ 2) ^ 2)
      (a := -1) (b := 1) (M := -(B / 8))
      (fun t ht => hasDerivAt_Lfun_y b hε0 hε1 hb (hu₀.trans (by positivity)) ht)
      (fun t ht => hasDerivAt_Lyfun_y b hε0 hε1 hb (hu₀.trans (by positivity)) ht)
      (fun t ht => by
        have hsum_ge : ∑ i : Fin n, (Real.exp u₀ * b i) ^ 2 / 16 ≤
            ∑ i : Fin n, (Real.exp u₀ * b i) ^ 2 / (1 + 2 * t * (Real.exp u₀ * b i) + (Real.exp u₀ * b i) ^ 2) ^ 2 := by
          refine sum_le_sum fun i _ => ?_
          obtain ⟨_, _, hDhi⟩ := rad_safe hε0 hε1 (hb i) (hu₀.trans (by positivity)) ht
          have hDpos := rad_D_pos hε0 hε1 (hb i) (hu₀.trans (by positivity)) ht
          have hDsq : (1 + 2 * t * (Real.exp u₀ * b i) + (Real.exp u₀ * b i) ^ 2) ^ 2 ≤ 16 := by nlinarith
          exact div_le_div_of_nonneg_left (sq_nonneg _) (pow_pos hDpos 2) hDsq
        have hB_eq : -(B / 8) = -(2 / (n : ℝ)) * ∑ i : Fin n, (Real.exp u₀ * b i) ^ 2 / 16 := by
          dsimp only [B]; rw [← sum_div]; ring
        rw [hB_eq]
        exact mul_le_mul_of_nonpos_left hsum_ge (neg_nonpos.mpr (by positivity : (0 : ℝ) ≤ 2 / n)))
      hy₀ hy₁
    have hvar := deriv_mul_sub_nonpos_of_isMaxOn hy₀ hmax
      (hasDerivAt_Lfun_y b hε0 hε1 hb (hu₀.trans (by positivity)) hy₀) y₁ hy₁
    linarith
  -- Step 3: Mixed derivative bound `|L_u(u₀, y₁) - L_u(u₀, y₀)| ≤ (16 / ε^4) * √B * |y₁ - y₀|`
  have hstep3 : |Lufun b u₀ y₁ - Lufun b u₀ y₀| ≤ (16 / ε ^ 4) * Real.sqrt B * |y₁ - y₀| := by
    have hcs : (1 / (n : ℝ)) * ∑ i : Fin n, |Real.exp u₀ * b i| ≤ Real.sqrt B := by
      have hsq : ((1 / (n : ℝ)) * ∑ i : Fin n, |Real.exp u₀ * b i|) ^ 2 ≤ B := by
        -- Elementary Cauchy-Schwarz: `0 ≤ ∑_i ∑_j (f_i - f_j)^2 = 2 n ∑ f_i^2 - 2 (∑ f_i)^2`
        have h1 : (∑ i : Fin n, |Real.exp u₀ * b i|) ^ 2 ≤ (n : ℝ) * ∑ i : Fin n, (Real.exp u₀ * b i) ^ 2 := by
          have hnn : 0 ≤ ∑ i : Fin n, ∑ j : Fin n, (|Real.exp u₀ * b i| - |Real.exp u₀ * b j|) ^ 2 :=
            sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
          have hexp : ∑ i : Fin n, ∑ j : Fin n, (|Real.exp u₀ * b i| - |Real.exp u₀ * b j|) ^ 2 =
              2 * (n : ℝ) * (∑ i : Fin n, (Real.exp u₀ * b i) ^ 2) -
              2 * (∑ i : Fin n, |Real.exp u₀ * b i|) ^ 2 := by
            have hsub : ∀ i j : Fin n, (|Real.exp u₀ * b i| - |Real.exp u₀ * b j|) ^ 2 =
                (Real.exp u₀ * b i) ^ 2 - 2 * |Real.exp u₀ * b i| * |Real.exp u₀ * b j| + (Real.exp u₀ * b j) ^ 2 := fun i j => by
              rw [sub_sq, sq_abs, sq_abs]
            simp_rw [hsub, sum_add_distrib, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
              ← mul_sum, ← sum_mul]
            rw [sq (∑ i : Fin n, |Real.exp u₀ * b i|), ← mul_sum]; ring
          linarith
        dsimp only [B]
        rw [mul_pow, one_div_pow, div_mul_eq_mul_div, div_le_iff₀ (pow_pos hnR 2)]
        have h2 : (1 / (n : ℝ)) * (∑ i : Fin n, (Real.exp u₀ * b i) ^ 2) * (n : ℝ) ^ 2 =
            (n : ℝ) * ∑ i : Fin n, (Real.exp u₀ * b i) ^ 2 := by field_simp [hnR.ne']
        linarith
      exact Real.le_sqrt_of_sq_le hsq
    have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := fun t => Lufun b u₀ t)
      (f' := fun t => (1 / (n : ℝ)) * ∑ i : Fin n,
        (Real.exp u₀ * b i) * (1 - (Real.exp u₀ * b i) ^ 2) /
          (1 + 2 * t * (Real.exp u₀ * b i) + (Real.exp u₀ * b i) ^ 2) ^ 2)
      (s := Set.Icc (-1 : ℝ) 1)
      (fun t ht => (hasDerivAt_Lufun_y b hε0 hε1 hb (hu₀.trans (by positivity)) ht).hasDerivWithinAt)
      (fun t ht => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / n)]
        calc (1 / (n : ℝ)) * |∑ i : Fin n, (Real.exp u₀ * b i) * (1 - (Real.exp u₀ * b i) ^ 2) /
                (1 + 2 * t * (Real.exp u₀ * b i) + (Real.exp u₀ * b i) ^ 2) ^ 2|
            ≤ (1 / (n : ℝ)) * ∑ i : Fin n, |(Real.exp u₀ * b i) * (1 - (Real.exp u₀ * b i) ^ 2) /
                (1 + 2 * t * (Real.exp u₀ * b i) + (Real.exp u₀ * b i) ^ 2) ^ 2| :=
              mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (by positivity)
          _ ≤ (1 / (n : ℝ)) * ∑ i : Fin n, (16 / ε ^ 4) * |Real.exp u₀ * b i| := by
              refine mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => ?_) (by positivity)
              obtain ⟨hd, hDlo, _⟩ := rad_safe hε0 hε1 (hb i) (hu₀.trans (by positivity)) ht
              have hd1 : |Real.exp u₀ * b i| ≤ 1 := by linarith
              have h1m : |1 - (Real.exp u₀ * b i) ^ 2| ≤ 1 := by
                have hsq1 : (Real.exp u₀ * b i) ^ 2 ≤ 1 := by
                  rw [← sq_abs]; nlinarith [abs_nonneg (Real.exp u₀ * b i)]
                rw [abs_of_nonneg (by linarith)]; nlinarith [sq_nonneg (Real.exp u₀ * b i)]
              have hDsq : (ε ^ 2 / 4) ^ 2 ≤ (1 + 2 * t * (Real.exp u₀ * b i) + (Real.exp u₀ * b i) ^ 2) ^ 2 :=
                pow_le_pow_left₀ (by positivity) hDlo 2
              rw [abs_div, abs_mul, abs_of_pos (pow_pos (rad_D_pos hε0 hε1 (hb i) (hu₀.trans (by positivity)) ht) 2)]
              calc |Real.exp u₀ * b i| * |1 - (Real.exp u₀ * b i) ^ 2| /
                    (1 + 2 * t * (Real.exp u₀ * b i) + (Real.exp u₀ * b i) ^ 2) ^ 2
                  ≤ (|Real.exp u₀ * b i| * 1) / (ε ^ 2 / 4) ^ 2 :=
                    div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left h1m (abs_nonneg _)) (by positivity) hDsq
                _ = (16 / ε ^ 4) * |Real.exp u₀ * b i| := by ring
          _ = (16 / ε ^ 4) * ((1 / (n : ℝ)) * ∑ i : Fin n, |Real.exp u₀ * b i|) := by rw [← mul_sum]; ring
          _ ≤ (16 / ε ^ 4) * Real.sqrt B := mul_le_mul_of_nonneg_left hcs (by positivity))
      (convex_Icc (-1) 1) hy₀ hy₁
    simpa [Real.norm_eq_abs] using hmv
  -- Step 4: Combine with `B = 0`-safe completing the square!
  have hcross : (Lufun b u₀ y₁ - Lufun b u₀ y₀) * h ≤ (16 / ε ^ 4) * Real.sqrt B * |y₁ - y₀| * |h| := by
    calc (Lufun b u₀ y₁ - Lufun b u₀ y₀) * h
        ≤ |(Lufun b u₀ y₁ - Lufun b u₀ y₀) * h| := le_abs_self _
      _ = |Lufun b u₀ y₁ - Lufun b u₀ y₀| * |h| := abs_mul _ _
      _ ≤ (16 / ε ^ 4) * Real.sqrt B * |y₁ - y₀| * |h| := mul_le_mul_of_nonneg_right hstep3 (abs_nonneg h)
  have hsq_comp : (16 / ε ^ 4) * Real.sqrt B * |y₁ - y₀| * |h| - (B / 16) * (y₁ - y₀) ^ 2 ≤
      (1024 / ε ^ 8) * h ^ 2 := by
    have hsq_nn : 0 ≤ (Real.sqrt B / 4 * |y₁ - y₀| - (32 / ε ^ 4) * |h|) ^ 2 := sq_nonneg _
    have hsqrt_sq : (Real.sqrt B) ^ 2 = B := Real.sq_sqrt hB0
    have hy_sq : |y₁ - y₀| ^ 2 = (y₁ - y₀) ^ 2 := sq_abs _
    have hh_sq : |h| ^ 2 = h ^ 2 := sq_abs _
    have hexp_id : (Real.sqrt B / 4 * |y₁ - y₀| - (32 / ε ^ 4) * |h|) ^ 2 =
        (B / 16) * (y₁ - y₀) ^ 2 - (16 / ε ^ 4) * Real.sqrt B * |y₁ - y₀| * |h| + (1024 / ε ^ 8) * h ^ 2 := by
      calc _ = (Real.sqrt B) ^ 2 / 16 * |y₁ - y₀| ^ 2 - (16 / ε ^ 4) * Real.sqrt B * |y₁ - y₀| * |h| +
            (1024 / ε ^ 8) * |h| ^ 2 := by ring
        _ = _ := by rw [hsqrt_sq, hy_sq, hh_sq]
    linarith
  have heps4_le : 32 / ε ^ 4 ≤ 32 / ε ^ 8 := by
    refine div_le_div_of_nonneg_left (by norm_num) (by positivity) ?_
    have h1 : ε ^ 4 ≤ 1 := pow_le_one₀ hε0.le (by linarith)
    calc ε ^ 8 = ε ^ 4 * ε ^ 4 := by ring
      _ ≤ ε ^ 4 * 1 := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = ε ^ 4 := mul_one _
  have h32 : (32 / ε ^ 4) * h ^ 2 ≤ (32 / ε ^ 8) * h ^ 2 := mul_le_mul_of_nonneg_right heps4_le (sq_nonneg h)
  have hadd_1056 : (1024 / ε ^ 8) * h ^ 2 + (32 / ε ^ 8) * h ^ 2 = (1056 / ε ^ 8) * h ^ 2 := by ring
  linarith [hstep1, hstep2, hcross, hsq_comp, h32, hadd_1056,
    show Lufun b u₀ y₁ * h = Lufun b u₀ y₀ * h + (Lufun b u₀ y₁ - Lufun b u₀ y₀) * h by ring]

/-! ## 3. AM-GM Jensen Inequality & Tail-Pruning Localization -/

/-- AM-GM Jensen bound at a maximizer `y₀ ∈ [-1, 1]` of `L(u₀, ·)`:
if `L_u(u₀, y₀) ≥ d` (`d < 1`), then `(1 - d)^{-n} ≤ exp(2 n G(u₀))`. -/
private lemma jensen_amgm {n : ℕ} (hn : 1 ≤ n) (b : Fin n → ℝ) {ε u₀ y₀ d : ℝ}
    (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) (hb : ∀ i, |b i| ≤ 1 / (1 + ε))
    (hu₀ : u₀ ≤ 0) (hy₀ : y₀ ∈ Set.Icc (-1 : ℝ) 1)
    (hG₀ : Lfun b u₀ y₀ = Gfun b u₀) (hmax : IsMaxOn (Lfun b u₀) (Set.Icc (-1 : ℝ) 1) y₀)
    (hd1 : d < 1) (hKd : d ≤ Lufun b u₀ y₀) :
    (1 - d) ^ (-(n : ℝ)) ≤ Real.exp (2 * (n : ℝ) * Gfun b u₀) := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  -- Setting `y = 0 ∈ [-1, 1]` in the boundary variational inequality gives `y₀ * L_y(u₀, y₀) ≥ 0`!
  have hvar0 := deriv_mul_sub_nonpos_of_isMaxOn hy₀ hmax
    (hasDerivAt_Lfun_y b hε0 hε1 hb (hu₀.trans (by positivity)) hy₀) 0 ⟨by norm_num, by norm_num⟩
  have hyLy : 0 ≤ y₀ * Lyfun b u₀ y₀ := by linarith
  -- Identity: `1 - (1/n) ∑ D_i⁻¹ = L_u(u₀, y₀) + y₀ * L_y(u₀, y₀) ≥ d`
  have hid : 1 - (1 / (n : ℝ)) * ∑ i : Fin n, (1 + 2 * y₀ * (Real.exp u₀ * b i) + (Real.exp u₀ * b i) ^ 2)⁻¹ =
      Lufun b u₀ y₀ + y₀ * Lyfun b u₀ y₀ := by
    unfold Lufun Lyfun
    have h1 : (1 : ℝ) = (1 / (n : ℝ)) * ∑ _i : Fin n, (1 : ℝ) := by
      rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, one_div_mul_cancel hnR.ne']
    conv_lhs => arg 1; rw [h1]
    rw [← mul_sub, ← sum_sub_distrib, mul_left_comm y₀, ← mul_add, mul_sum (univ : Finset (Fin n)) _ y₀, ← sum_add_distrib]
    congr 1; refine sum_congr rfl fun i _ => ?_
    have hDpos := rad_D_pos hε0 hε1 (hb i) (hu₀.trans (by positivity)) hy₀
    set D := 1 + 2 * y₀ * (Real.exp u₀ * b i) + (Real.exp u₀ * b i) ^ 2
    have hDne : D ≠ 0 := hDpos.ne'
    calc 1 - D⁻¹ = (D - 1) / D := by field_simp [hDne]
      _ = (y₀ * (Real.exp u₀ * b i) + (Real.exp u₀ * b i) ^ 2) / D +
          y₀ * ((Real.exp u₀ * b i) / D) := by dsimp only [D]; field_simp [hDne]; ring
  have havg_le : (1 / (n : ℝ)) * ∑ i : Fin n, (1 + 2 * y₀ * (Real.exp u₀ * b i) + (Real.exp u₀ * b i) ^ 2)⁻¹ ≤ 1 - d := by
    linarith
  -- Weighted AM-GM (`Real.geom_mean_le_arith_mean_weighted`):
  -- `(∏ D_i⁻¹)^{1/n} ≤ (1/n) ∑ D_i⁻¹ ≤ 1 - d`
  have hamgm := Real.geom_mean_le_arith_mean_weighted (univ : Finset (Fin n))
    (fun _ => (1 / (n : ℝ)))
    (fun i => (1 + 2 * y₀ * (Real.exp u₀ * b i) + (Real.exp u₀ * b i) ^ 2)⁻¹)
    (fun _ _ => by positivity)
    (by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one_div_cancel hnR.ne'])
    (fun i _ => inv_nonneg.mpr (rad_D_pos hε0 hε1 (hb i) (hu₀.trans (by positivity)) hy₀).le)
  rw [← mul_sum] at hamgm
  have hgeom_eq : ∏ i : Fin n, ((1 + 2 * y₀ * (Real.exp u₀ * b i) + (Real.exp u₀ * b i) ^ 2)⁻¹) ^ (1 / (n : ℝ)) =
      Real.exp (-(2 * Gfun b u₀)) := by
    rw [← hG₀]; unfold Lfun
    have hmul : -(2 * ((1 / (2 * (n : ℝ))) * ∑ i : Fin n,
        Real.log (1 + 2 * y₀ * (Real.exp u₀ * b i) + (Real.exp u₀ * b i) ^ 2))) =
        ∑ i : Fin n, (-(1 / (n : ℝ)) * Real.log (1 + 2 * y₀ * (Real.exp u₀ * b i) + (Real.exp u₀ * b i) ^ 2)) := by
      rw [← mul_sum]; field_simp [hnR.ne']
    rw [hmul, Real.exp_sum]
    refine prod_congr rfl fun i _ => ?_
    have hDpos := rad_D_pos hε0 hε1 (hb i) (hu₀.trans (by positivity)) hy₀
    rw [Real.rpow_def_of_pos (inv_pos.mpr hDpos), Real.log_inv]; congr 1; ring
  have hle : Real.exp (-(2 * Gfun b u₀)) ≤ 1 - d := by linarith
  have hpow := Real.rpow_le_rpow (Real.exp_pos _).le hle (by positivity : (0 : ℝ) ≤ n)
  rw [← Real.exp_mul] at hpow
  have hinv := inv_anti₀ (Real.exp_pos _) hpow
  rw [← Real.exp_neg, ← Real.rpow_neg (by linarith : 0 ≤ 1 - d)] at hinv
  have heq : -( -(2 * Gfun b u₀) * (n : ℝ)) = 2 * (n : ℝ) * Gfun b u₀ := by ring
  rw [heq] at hinv; exact hinv

/-! ## 4. Master Theorem: Liu Lemma 3.1 (`lem_coeff_proj`) -/

private lemma coeff_proj_caseA {n : ℕ} (hn1 : 1 ≤ n) (b : Fin n → ℝ)
    (hε0 : 0 < epsR n) (hε1 : epsR n ≤ 1 / 2)
    (hb : ∀ i, |b i| ≤ 1 / (1 + epsR n)) (hv_pos : 0 < vFun n)
    (δ : ℝ) (hδ_dp : dR3 + δ ≤ dpR3)
    (hsum0 : Real.exp ((n : ℝ) * Gfun b 0) ≤
      ∑ s ∈ range (n + 1), |esym b s| * Real.exp (0 * (s : ℝ)))
    (htail0 : ∀ s ≤ n, (dR3 + δ) * (n : ℝ) ≤ (s : ℝ) →
      |esym b s| * Real.exp (0 * (s : ℝ)) ≤
        Real.exp ((n : ℝ) * Gfun b 0) / (4 * ((n + 1 : ℕ) : ℝ))) :
    ∃ s : ℕ, s ≤ n ∧ (s : ℝ) ≤ dpR3 * (n : ℝ) ∧
      min ((∏ i : Fin n, (1 + b i)) ^ 2 / (ZFun n) ^ n) ((2 : ℝ) ^ (βR3 * (n : ℝ))) /
          (4 * ((n + 1 : ℕ) : ℝ) ^ 2) ≤
        (esym b s) ^ 2 / VsFun n s := by
  classical
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn1
  set pBad : ℕ → Prop := fun s => (dR3 + δ) * (n : ℝ) ≤ (s : ℝ)
  set bad : Finset ℕ := (range (n + 1)).filter pBad
  set good : Finset ℕ := (range (n + 1)).filter (fun s => ¬ pBad s)
  have hbad : ∑ s ∈ bad, |esym b s| * Real.exp (0 * (s : ℝ)) ≤ Real.exp ((n : ℝ) * Gfun b 0) / 4 := by
    calc _ ≤ ∑ _s ∈ bad, (Real.exp ((n : ℝ) * Gfun b 0) / (4 * ((n + 1 : ℕ) : ℝ))) := by
          refine sum_le_sum fun s hs => ?_
          rw [mem_filter, mem_range] at hs
          exact htail0 s (by omega) hs.2
      _ ≤ ((n + 1 : ℕ) : ℝ) * (Real.exp ((n : ℝ) * Gfun b 0) / (4 * ((n + 1 : ℕ) : ℝ))) := by
          rw [sum_const, nsmul_eq_mul]
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          have hcf : bad.card ≤ n + 1 := (card_filter_le _ _).trans (by rw [card_range])
          exact_mod_cast hcf
      _ = Real.exp ((n : ℝ) * Gfun b 0) / 4 := by field_simp [show ((n + 1 : ℕ) : ℝ) ≠ 0 by positivity]
  have hgood_sum : Real.exp ((n : ℝ) * Gfun b 0) / 2 ≤
      ∑ s ∈ good, |esym b s| * Real.exp (0 * (s : ℝ)) := by
    have hsp := sum_filter_add_sum_filter_not (range (n + 1)) pBad (fun s => |esym b s| * Real.exp (0 * (s : ℝ)))
    have hsp' : (∑ s ∈ bad, |esym b s| * Real.exp (0 * (s : ℝ))) +
        (∑ s ∈ good, |esym b s| * Real.exp (0 * (s : ℝ))) =
        ∑ s ∈ range (n + 1), |esym b s| * Real.exp (0 * (s : ℝ)) := by
      convert hsp using 2
    linarith [Real.exp_pos ((n : ℝ) * Gfun b 0), hsum0, hsp', hbad]
  have hgood_ne : good.Nonempty := by
    by_contra hempty; rw [not_nonempty_iff_eq_empty] at hempty
    rw [hempty, sum_empty] at hgood_sum
    linarith [Real.exp_pos ((n : ℝ) * Gfun b 0)]
  obtain ⟨s, hs_mem, hs_max⟩ := exists_max_image good (fun s => |esym b s|) hgood_ne
  have hs_ge : Real.exp ((n : ℝ) * Gfun b 0) / (2 * ((n + 1 : ℕ) : ℝ)) ≤ |esym b s| := by
    have hcard : (good.card : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by
      have hcf : good.card ≤ n + 1 := (card_filter_le _ _).trans (by rw [card_range])
      exact_mod_cast hcf
    have hle : ∑ t ∈ good, |esym b t| * Real.exp (0 * (t : ℝ)) ≤ ((n + 1 : ℕ) : ℝ) * |esym b s| := by
      calc _ = ∑ t ∈ good, |esym b t| := sum_congr rfl fun t _ => by simp
        _ ≤ ∑ _t ∈ good, |esym b s| := sum_le_sum fun t ht => hs_max t ht
        _ = (good.card : ℝ) * |esym b s| := by rw [sum_const, nsmul_eq_mul]
        _ ≤ ((n + 1 : ℕ) : ℝ) * |esym b s| := mul_le_mul_of_nonneg_right hcard (abs_nonneg _)
    rw [div_le_iff₀ (by positivity)]; linarith
  rw [mem_filter, mem_range] at hs_mem
  have hs_dp : (s : ℝ) ≤ dpR3 * (n : ℝ) := by
    have h1 : (s : ℝ) < (dR3 + δ) * (n : ℝ) := not_le.mp hs_mem.2
    have h2 : (dR3 + δ) * (n : ℝ) ≤ dpR3 * (n : ℝ) := mul_le_mul_of_nonneg_right hδ_dp hnR.le
    linarith
  have hF1 : |∏ i : Fin n, (1 + b i)| ≤ Real.exp ((n : ℝ) * Gfun b 0) := by
    have hnorm := norm_prodPoly_eq_exp_Lfun hn1 b hε0 hε1 hb (by positivity) 0
    have hcis : ((Real.exp 0 : ℂ) * cis1 0) = 1 := by
      rw [Real.exp_zero, Complex.ofReal_one, one_mul]; simp [cis1]
    rw [hcis] at hnorm
    have hpeq : ‖prodPoly b 1‖ = |∏ i : Fin n, (1 + b i)| := by
      unfold prodPoly
      have h1 : ∏ i : Fin n, ((1 : ℂ) + (b i : ℂ) * 1) = ((∏ i : Fin n, (1 + b i) : ℝ) : ℂ) := by
        rw [Complex.ofReal_prod]; refine prod_congr rfl fun i _ => by push_cast; ring
      rw [h1, Complex.norm_real, Real.norm_eq_abs]
    rw [hpeq] at hnorm
    rw [hnorm]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
      (Lfun_le_Gfun b hε0 hε1 hb (by positivity) ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩) hnR.le)
  have hVs_pos : 0 < VsFun n s := by
    unfold VsFun
    exact mul_pos (by exact_mod_cast Nat.choose_pos (by omega : s ≤ n)) (pow_pos hv_pos s)
  have hVs_le : VsFun n s ≤ (ZFun n) ^ n := by
    unfold VsFun ZFun
    have hsum := add_pow (vFun n) 1 n
    rw [add_comm] at hsum
    have hterm := single_le_sum (s := range (n + 1))
      (f := fun k => (vFun n) ^ k * (1 : ℝ) ^ (n - k) * (n.choose k : ℝ))
      (fun k _ => by positivity) (mem_range.mpr hs_mem.1)
    simp only [one_pow, mul_one] at hterm hsum
    linarith [show (n.choose s : ℝ) * (vFun n) ^ s = (vFun n) ^ s * (n.choose s : ℝ) by ring]
  refine ⟨s, by omega, hs_dp, ?_⟩
  have hsq_hs : (∏ i : Fin n, (1 + b i)) ^ 2 / (4 * ((n + 1 : ℕ) : ℝ) ^ 2) ≤ (esym b s) ^ 2 := by
    have h1 : |∏ i : Fin n, (1 + b i)| / (2 * ((n + 1 : ℕ) : ℝ)) ≤ |esym b s| :=
      (div_le_div_of_nonneg_right hF1 (by positivity)).trans hs_ge
    have h2 := pow_le_pow_left₀ (by positivity) h1 2
    rw [div_pow, sq_abs, sq_abs, mul_pow, show (2 : ℝ) ^ 2 = 4 by norm_num] at h2
    exact h2
  calc min ((∏ i : Fin n, (1 + b i)) ^ 2 / (ZFun n) ^ n) ((2 : ℝ) ^ (βR3 * (n : ℝ))) /
          (4 * ((n + 1 : ℕ) : ℝ) ^ 2)
      ≤ ((∏ i : Fin n, (1 + b i)) ^ 2 / (ZFun n) ^ n) / (4 * ((n + 1 : ℕ) : ℝ) ^ 2) :=
        div_le_div_of_nonneg_right (min_le_left _ _) (by positivity)
    _ = ((∏ i : Fin n, (1 + b i)) ^ 2 / (4 * ((n + 1 : ℕ) : ℝ) ^ 2)) / (ZFun n) ^ n := by ring
    _ ≤ (esym b s) ^ 2 / VsFun n s :=
        div_le_div₀ (sq_nonneg _) hsq_hs hVs_pos hVs_le

private lemma coeff_proj_caseB {n : ℕ} (hn1 : 1 ≤ n) (b : Fin n → ℝ)
    (hε0 : 0 < epsR n) (hε1 : epsR n ≤ 1 / 2)
    (hb : ∀ i, |b i| ≤ 1 / (1 + epsR n))
    (hv_pos : 0 < vFun n) (hvHi : vFun n < vHiR3)
    (δ : ℝ) (hδ0 : 0 < δ) (hδ_dp : dR3 + δ ≤ dpR3) (h2δ : 2 * δ ≤ 7 / 10000)
    (u₀ y₀ : ℝ) (hu₀_neg : u₀ < 0) (hy₀ : y₀ ∈ Set.Icc (-1 : ℝ) 1)
    (hG₀ : Lfun b u₀ y₀ = Gfun b u₀) (hmax₀ : IsMaxOn (Lfun b u₀) (Set.Icc (-1 : ℝ) 1) y₀)
    (hK_ge : dR3 ≤ Lufun b u₀ y₀)
    (hsum_u : Real.exp ((n : ℝ) * Gfun b u₀) ≤
      ∑ s ∈ range (n + 1), |esym b s| * Real.exp (u₀ * (s : ℝ)))
    (htail_u : ∀ s ≤ n, δ ≤ |(s : ℝ) / n - dR3| →
      |esym b s| * Real.exp (u₀ * (s : ℝ)) ≤
        Real.exp ((n : ℝ) * Gfun b u₀) / (4 * ((n + 1 : ℕ) : ℝ))) :
    ∃ s : ℕ, s ≤ n ∧ (s : ℝ) ≤ dpR3 * (n : ℝ) ∧
      min ((∏ i : Fin n, (1 + b i)) ^ 2 / (ZFun n) ^ n) ((2 : ℝ) ^ (βR3 * (n : ℝ))) /
          (4 * ((n + 1 : ℕ) : ℝ) ^ 2) ≤
        (esym b s) ^ 2 / VsFun n s := by
  classical
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn1
  have hd_pos : 0 < dR3 := by unfold dR3; norm_num
  have h1md : 0 < 1 - dR3 := by unfold dR3; norm_num
  set pBad : ℕ → Prop := fun s => δ ≤ |(s : ℝ) / n - dR3|
  set bad : Finset ℕ := (range (n + 1)).filter pBad
  set good : Finset ℕ := (range (n + 1)).filter (fun s => ¬ pBad s)
  have hbad : ∑ s ∈ bad, |esym b s| * Real.exp (u₀ * (s : ℝ)) ≤ Real.exp ((n : ℝ) * Gfun b u₀) / 4 := by
    calc _ ≤ ∑ _s ∈ bad, (Real.exp ((n : ℝ) * Gfun b u₀) / (4 * ((n + 1 : ℕ) : ℝ))) := by
          refine sum_le_sum fun s hs => ?_
          rw [mem_filter, mem_range] at hs
          exact htail_u s (by omega) hs.2
      _ ≤ ((n + 1 : ℕ) : ℝ) * (Real.exp ((n : ℝ) * Gfun b u₀) / (4 * ((n + 1 : ℕ) : ℝ))) := by
          rw [sum_const, nsmul_eq_mul]
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          have hcf : bad.card ≤ n + 1 := (card_filter_le _ _).trans (by rw [card_range])
          exact_mod_cast hcf
      _ = Real.exp ((n : ℝ) * Gfun b u₀) / 4 := by field_simp [show ((n + 1 : ℕ) : ℝ) ≠ 0 by positivity]
  have hgood_sum : Real.exp ((n : ℝ) * Gfun b u₀) / 2 ≤
      ∑ s ∈ good, |esym b s| * Real.exp (u₀ * (s : ℝ)) := by
    have hsp := sum_filter_add_sum_filter_not (range (n + 1)) pBad (fun s => |esym b s| * Real.exp (u₀ * (s : ℝ)))
    have hsp' : (∑ s ∈ bad, |esym b s| * Real.exp (u₀ * (s : ℝ))) +
        (∑ s ∈ good, |esym b s| * Real.exp (u₀ * (s : ℝ))) =
        ∑ s ∈ range (n + 1), |esym b s| * Real.exp (u₀ * (s : ℝ)) := by
      convert hsp using 2
    linarith [Real.exp_pos ((n : ℝ) * Gfun b u₀), hsum_u, hsp', hbad]
  have hgood_ne : good.Nonempty := by
    by_contra hempty; rw [not_nonempty_iff_eq_empty] at hempty
    rw [hempty, sum_empty] at hgood_sum
    linarith [Real.exp_pos ((n : ℝ) * Gfun b u₀)]
  obtain ⟨s, hs_mem, hs_max⟩ := exists_max_image good (fun s => |esym b s| * Real.exp (u₀ * (s : ℝ))) hgood_ne
  have hs_ge : Real.exp ((n : ℝ) * Gfun b u₀) / (2 * ((n + 1 : ℕ) : ℝ)) ≤ |esym b s| := by
    have hcard : (good.card : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by
      have hcf : good.card ≤ n + 1 := (card_filter_le _ _).trans (by rw [card_range])
      exact_mod_cast hcf
    have hle : ∑ t ∈ good, |esym b t| * Real.exp (u₀ * (t : ℝ)) ≤
        ((n + 1 : ℕ) : ℝ) * (|esym b s| * Real.exp (u₀ * (s : ℝ))) := by
      calc _ ≤ ∑ _t ∈ good, (|esym b s| * Real.exp (u₀ * (s : ℝ))) := sum_le_sum fun t ht => hs_max t ht
        _ = (good.card : ℝ) * (|esym b s| * Real.exp (u₀ * (s : ℝ))) := by rw [sum_const, nsmul_eq_mul]
        _ ≤ ((n + 1 : ℕ) : ℝ) * (|esym b s| * Real.exp (u₀ * (s : ℝ))) :=
            mul_le_mul_of_nonneg_right hcard (by positivity)
    have hexp1 : Real.exp (u₀ * (s : ℝ)) ≤ 1 := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg hu₀_neg.le (Nat.cast_nonneg s))
    have hle1 : |esym b s| * Real.exp (u₀ * (s : ℝ)) ≤ |esym b s| := mul_le_of_le_one_right (abs_nonneg _) hexp1
    have hle2 : ((n + 1 : ℕ) : ℝ) * (|esym b s| * Real.exp (u₀ * (s : ℝ))) ≤ ((n + 1 : ℕ) : ℝ) * |esym b s| :=
      mul_le_mul_of_nonneg_left hle1 (by positivity)
    rw [div_le_iff₀ (by positivity)]
    linarith
  rw [mem_filter, mem_range] at hs_mem
  have hs_close : |(s : ℝ) / n - dR3| < δ := not_le.mp hs_mem.2
  have hs_lo : (dR3 - δ) * (n : ℝ) < (s : ℝ) := by
    have h1 : dR3 - δ < (s : ℝ) / n := by linarith [(abs_lt.mp hs_close).1]
    exact (lt_div_iff₀ hnR).mp h1
  have hs_dp : (s : ℝ) ≤ dpR3 * (n : ℝ) := by
    have h1 : (s : ℝ) / n < dpR3 := by linarith [(abs_lt.mp hs_close).2, hδ_dp]
    exact ((div_lt_iff₀ hnR).mp h1).le
  -- AM-GM Jensen: `(1 - dR3)^{-n} ≤ exp(2 n G(u₀)) ≤ 4 (n + 1)^2 (esym b s)^2`!
  have hjen := jensen_amgm hn1 b hε0 hε1 hb hu₀_neg.le hy₀ hG₀ hmax₀ (by unfold dR3; norm_num) hK_ge
  have hhs_sq : (1 - dR3) ^ (-(n : ℝ)) / (4 * ((n + 1 : ℕ) : ℝ) ^ 2) ≤ (esym b s) ^ 2 := by
    have h1 := pow_le_pow_left₀ (by positivity) hs_ge 2
    rw [div_pow, sq_abs, mul_pow, show (2 : ℝ) ^ 2 = 4 by norm_num, ← Real.exp_nat_mul] at h1
    have h2 : (2 : ℕ) * ((n : ℝ) * Gfun b u₀) = 2 * (n : ℝ) * Gfun b u₀ := by push_cast; ring
    rw [h2] at h1
    exact (div_le_div_of_nonneg_right hjen (by positivity)).trans h1
  -- Fixed-`p = dR3` binomial upper bound: `VsFun n s ≤ (1 - dR3)^{-n} * ((1 - dR3) * vHiR3 / dR3)^s`!
  have hVs_pos : 0 < VsFun n s := by
    unfold VsFun; exact mul_pos (by exact_mod_cast Nat.choose_pos (by omega : s ≤ n)) (pow_pos hv_pos s)
  have hVs_ub : VsFun n s ≤ (1 - dR3) ^ (-(n : ℝ)) * (((1 - dR3) * vHiR3) / dR3) ^ s := by
    have hbin : (n.choose s : ℝ) * dR3 ^ s * (1 - dR3) ^ (n - s) ≤ 1 := by
      have hsum := add_pow dR3 (1 - dR3) n
      rw [show dR3 + (1 - dR3) = 1 by ring, one_pow] at hsum
      have hterm := single_le_sum (s := range (n + 1))
        (f := fun k => dR3 ^ k * (1 - dR3) ^ (n - k) * (n.choose k : ℝ))
        (fun k _ => by positivity) (mem_range.mpr hs_mem.1)
      linarith [show (n.choose s : ℝ) * dR3 ^ s * (1 - dR3) ^ (n - s) =
        dR3 ^ s * (1 - dR3) ^ (n - s) * (n.choose s : ℝ) by ring]
    have hvs_le_hi : VsFun n s ≤ (n.choose s : ℝ) * vHiR3 ^ s := by
      unfold VsFun; exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hv_pos.le hvHi.le s) (Nat.cast_nonneg _)
    have hpow_sub : (1 - dR3) ^ (n - s) * (1 - dR3) ^ s = (1 - dR3) ^ n := by
      rw [← pow_add, Nat.sub_add_cancel (by omega : s ≤ n)]
    have hneg_pow : (1 - dR3) ^ (-(n : ℝ)) = ((1 - dR3) ^ n)⁻¹ := by
      rw [Real.rpow_neg h1md.le, Real.rpow_natCast]
    have hmul : VsFun n s * (dR3 ^ s * (1 - dR3) ^ (n - s)) ≤ vHiR3 ^ s := by
      calc VsFun n s * (dR3 ^ s * (1 - dR3) ^ (n - s))
          ≤ ((n.choose s : ℝ) * vHiR3 ^ s) * (dR3 ^ s * (1 - dR3) ^ (n - s)) :=
            mul_le_mul_of_nonneg_right hvs_le_hi (by positivity)
        _ = ((n.choose s : ℝ) * dR3 ^ s * (1 - dR3) ^ (n - s)) * vHiR3 ^ s := by ring
        _ ≤ 1 * vHiR3 ^ s := mul_le_mul_of_nonneg_right hbin (by unfold vHiR3; positivity)
        _ = vHiR3 ^ s := one_mul _
    rw [hneg_pow, div_pow, mul_pow]
    have hden_pos : 0 < dR3 ^ s * (1 - dR3) ^ (n - s) := by positivity
    rw [← mul_le_mul_iff_left₀ hden_pos]
    refine hmul.trans (le_of_eq ?_)
    have h1md_n : (1 - dR3) ^ n ≠ 0 := (pow_pos h1md n).ne'
    have hd_s : dR3 ^ s ≠ 0 := (pow_pos hd_pos s).ne'
    calc vHiR3 ^ s = vHiR3 ^ s * ((1 - dR3) ^ n)⁻¹ * ((1 - dR3) ^ (n - s) * (1 - dR3) ^ s) := by
          rw [hpow_sub, mul_assoc, inv_mul_cancel₀ h1md_n, mul_one]
      _ = ((1 - dR3) ^ n)⁻¹ * ((1 - dR3) ^ s * vHiR3 ^ s / dR3 ^ s) * (dR3 ^ s * (1 - dR3) ^ (n - s)) := by
          field_simp [h1md_n, hd_s]
  -- Cancel `(1 - dR3)^{-n}` and apply `cert_lem31`:
  have hratio_gt2 : (2 : ℝ) < dR3 / ((1 - dR3) * vHiR3) := by unfold dR3 vHiR3; norm_num
  have hratio_lt4 : dR3 / ((1 - dR3) * vHiR3) < 4 := by unfold dR3 vHiR3; norm_num
  have hlg_gt : (1 : ℝ) < Real.logb 2 (dR3 / ((1 - dR3) * vHiR3)) := by
    have h1 : Real.logb 2 2 < Real.logb 2 (dR3 / ((1 - dR3) * vHiR3)) :=
      Real.logb_lt_logb (by norm_num) (by norm_num) hratio_gt2
    simpa using h1
  have hlg_lt : Real.logb 2 (dR3 / ((1 - dR3) * vHiR3)) < 2 := by
    have h1 : Real.logb 2 (dR3 / ((1 - dR3) * vHiR3)) < Real.logb 2 (2 ^ 2) :=
      Real.logb_lt_logb (by norm_num) (by linarith) (by linarith)
    rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num)] at h1; norm_num at h1; exact h1
  have hbeta_le : (2 : ℝ) ^ (βR3 * (n : ℝ)) ≤ (dR3 / ((1 - dR3) * vHiR3)) ^ s := by
    have hpow_eq : (dR3 / ((1 - dR3) * vHiR3)) ^ s =
        (2 : ℝ) ^ ((s : ℝ) * Real.logb 2 (dR3 / ((1 - dR3) * vHiR3))) := by
      rw [mul_comm (s : ℝ), Real.rpow_mul (by norm_num),
        Real.rpow_logb (by norm_num) (by norm_num) (by linarith), Real.rpow_natCast]
    rw [hpow_eq]
    refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
    have hcert := cert_lem31
    have h1 : (dR3 - δ) * (n : ℝ) * Real.logb 2 (dR3 / ((1 - dR3) * vHiR3)) ≤
        (s : ℝ) * Real.logb 2 (dR3 / ((1 - dR3) * vHiR3)) :=
      mul_le_mul_of_nonneg_right hs_lo.le (by linarith)
    have h2 : βR3 ≤ (dR3 - δ) * Real.logb 2 (dR3 / ((1 - dR3) * vHiR3)) := by
      have hδ_term : δ * Real.logb 2 (dR3 / ((1 - dR3) * vHiR3)) ≤ δ * 2 :=
        mul_le_mul_of_nonneg_left hlg_lt.le hδ0.le
      linarith [show (dR3 - δ) * Real.logb 2 (dR3 / ((1 - dR3) * vHiR3)) =
        dR3 * Real.logb 2 (dR3 / ((1 - dR3) * vHiR3)) - δ * Real.logb 2 (dR3 / ((1 - dR3) * vHiR3)) by ring]
    have h3 : βR3 * (n : ℝ) ≤ ((dR3 - δ) * Real.logb 2 (dR3 / ((1 - dR3) * vHiR3))) * (n : ℝ) :=
      mul_le_mul_of_nonneg_right h2 hnR.le
    linarith [show ((dR3 - δ) * Real.logb 2 (dR3 / ((1 - dR3) * vHiR3))) * (n : ℝ) =
      (dR3 - δ) * (n : ℝ) * Real.logb 2 (dR3 / ((1 - dR3) * vHiR3)) by ring]
  refine ⟨s, by omega, hs_dp, ?_⟩
  have hratio_eq : ((1 - dR3) ^ (-(n : ℝ)) / (4 * ((n + 1 : ℕ) : ℝ) ^ 2)) /
      ((1 - dR3) ^ (-(n : ℝ)) * (((1 - dR3) * vHiR3) / dR3) ^ s) =
      (dR3 / ((1 - dR3) * vHiR3)) ^ s / (4 * ((n + 1 : ℕ) : ℝ) ^ 2) := by
    have h1 : (1 - dR3) ^ (-(n : ℝ)) ≠ 0 := (Real.rpow_pos_of_pos h1md _).ne'
    have h2 : (((1 - dR3) * vHiR3) / dR3) ^ s = ((dR3 / ((1 - dR3) * vHiR3)) ^ s)⁻¹ := by
      rw [← inv_pow, inv_div]
    rw [h2]; field_simp [h1]
  calc min ((∏ i : Fin n, (1 + b i)) ^ 2 / (ZFun n) ^ n) ((2 : ℝ) ^ (βR3 * (n : ℝ))) /
          (4 * ((n + 1 : ℕ) : ℝ) ^ 2)
      ≤ (2 : ℝ) ^ (βR3 * (n : ℝ)) / (4 * ((n + 1 : ℕ) : ℝ) ^ 2) :=
        div_le_div_of_nonneg_right (min_le_right _ _) (by positivity)
    _ ≤ (dR3 / ((1 - dR3) * vHiR3)) ^ s / (4 * ((n + 1 : ℕ) : ℝ) ^ 2) :=
        div_le_div_of_nonneg_right hbeta_le (by positivity)
    _ = ((1 - dR3) ^ (-(n : ℝ)) / (4 * ((n + 1 : ℕ) : ℝ) ^ 2)) /
          ((1 - dR3) ^ (-(n : ℝ)) * (((1 - dR3) * vHiR3) / dR3) ^ s) := hratio_eq.symm
    _ ≤ (esym b s) ^ 2 / VsFun n s :=
        div_le_div₀ (sq_nonneg _) hhs_sq hVs_pos hVs_ub

/-- **Liu Lemma 3.1 (Harmonic Coefficient Projection)**, proven without Envelope Theorem or
contour integrals: eventually in `n`, for every `b : Fin n → ℝ` with `|b_i| ≤ 1 / (1 + epsR n)`,
some `s ≤ ⌊dpR3 * n⌋` achieves `H_s^2 / V_s ≥ min (F(1)^2 / Z_n^n, 2^{βR3 n}) / (4 (n+1)^2)`. -/
theorem lem_coeff_proj :
    ∀ᶠ n in atTop, ∀ (b : Fin n → ℝ), (∀ i, |b i| ≤ 1 / (1 + epsR n)) →
      ∃ s : ℕ, s ≤ n ∧ (s : ℝ) ≤ dpR3 * (n : ℝ) ∧
        min ((∏ i : Fin n, (1 + b i)) ^ 2 / (ZFun n) ^ n) ((2 : ℝ) ^ (βR3 * (n : ℝ))) /
            (4 * ((n + 1 : ℕ) : ℝ) ^ 2) ≤
          (esym b s) ^ 2 / VsFun n s := by
  -- Choose `δ = 5 / 100000` (`dR3 + δ = 0.03655 < 0.0366 = dpR3`)
  set δ : ℝ := 5 / 100000
  have hδ0 : 0 < δ := by dsimp only [δ]; norm_num
  have h_gap : ∀ᶠ n in atTop,
      Real.log (4 * ((n + 1 : ℕ) : ℝ)) < (n : ℝ) * (δ ^ 2 * (epsR n) ^ 8 / 4224) ∧
      δ / (2112 / (epsR n) ^ 8) ≤ epsR n / 8 := by
    have hlog_sub : Tendsto (fun n : ℕ => Real.log (4 * ((n + 1 : ℕ) : ℝ)) / ((n : ℝ) ^ (92 / 100 : ℝ))) atTop (𝓝 0) := by
      have hdom : Tendsto (fun n : ℕ => (1000 / 46 : ℝ) * (n : ℝ) ^ (-(46 / 100 : ℝ))) atTop (𝓝 0) := by
        simpa using ((tendsto_rpow_neg_atTop (show (0 : ℝ) < 46 / 100 by norm_num)).comp
          tendsto_natCast_atTop_atTop).const_mul (1000 / 46 : ℝ)
      refine squeeze_zero' ?_ ?_ hdom
      · filter_upwards [eventually_ge_atTop 1] with n hn
        have h1 : (1 : ℝ) ≤ 4 * ((n + 1 : ℕ) : ℝ) := by push_cast; linarith
        exact div_nonneg (Real.log_nonneg h1) (by positivity)
      · filter_upwards [eventually_ge_atTop 1] with n hn
        have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
        have hn0 : (0 : ℝ) < n := by linarith
        have h4 : (4 * ((n + 1 : ℕ) : ℝ)) ^ (46 / 100 : ℝ) ≤ 10 * (n : ℝ) ^ (46 / 100 : ℝ) := by
          have h8 : 4 * ((n + 1 : ℕ) : ℝ) ≤ 8 * (n : ℝ) := by push_cast; linarith
          calc (4 * ((n + 1 : ℕ) : ℝ)) ^ (46 / 100 : ℝ)
              ≤ (8 * (n : ℝ)) ^ (46 / 100 : ℝ) := Real.rpow_le_rpow (by positivity) h8 (by norm_num)
            _ = 8 ^ (46 / 100 : ℝ) * (n : ℝ) ^ (46 / 100 : ℝ) := Real.mul_rpow (by norm_num) hn0.le
            _ ≤ 8 ^ (1 : ℝ) * (n : ℝ) ^ (46 / 100 : ℝ) :=
                mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)) (by positivity)
            _ ≤ 10 * (n : ℝ) ^ (46 / 100 : ℝ) := by rw [Real.rpow_one]; nlinarith [Real.rpow_pos_of_pos hn0 (46 / 100 : ℝ)]
        have hlog_le : Real.log (4 * ((n + 1 : ℕ) : ℝ)) ≤ (1000 / 46 : ℝ) * (n : ℝ) ^ (46 / 100 : ℝ) := by
          have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos (show (0 : ℝ) < 4 * ((n + 1 : ℕ) : ℝ) by positivity) (46 / 100 : ℝ))
          rw [Real.log_rpow (by positivity)] at h1
          linarith
        have hpow_eq : (n : ℝ) ^ (46 / 100 : ℝ) / (n : ℝ) ^ (92 / 100 : ℝ) = (n : ℝ) ^ (-(46 / 100 : ℝ)) := by
          rw [← Real.rpow_sub hn0]; congr 1; norm_num
        calc Real.log (4 * ((n + 1 : ℕ) : ℝ)) / (n : ℝ) ^ (92 / 100 : ℝ)
            ≤ ((1000 / 46 : ℝ) * (n : ℝ) ^ (46 / 100 : ℝ)) / (n : ℝ) ^ (92 / 100 : ℝ) :=
              div_le_div_of_nonneg_right hlog_le (by positivity)
          _ = (1000 / 46 : ℝ) * ((n : ℝ) ^ (46 / 100 : ℝ) / (n : ℝ) ^ (92 / 100 : ℝ)) := by ring
          _ = (1000 / 46 : ℝ) * (n : ℝ) ^ (-(46 / 100 : ℝ)) := by rw [hpow_eq]
    filter_upwards [eventually_ge_atTop 2,
      (tendsto_order.mp hlog_sub).2 (δ ^ 2 / (256 * 4224)) (by positivity),
      (tendsto_order.mp tendsto_epsR).2 (1 / 2) (by norm_num)] with n hn hlt _
    have hnR : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have heps_ge : 1 / (2 * (n : ℝ) ^ (1 / 100 : ℝ)) ≤ epsR n := by
      unfold epsR
      exact one_div_le_one_div_of_le (by exact_mod_cast epsDen_pos n) (epsDen_le_two_mul_rpow (by omega))
    have heps8 : (1 / 256 : ℝ) * (n : ℝ) ^ (-(8 / 100 : ℝ)) ≤ (epsR n) ^ 8 := by
      have h1 := pow_le_pow_left₀ (by positivity) heps_ge 8
      have h2 : (1 / (2 * (n : ℝ) ^ (1 / 100 : ℝ))) ^ 8 = (1 / 256 : ℝ) * (n : ℝ) ^ (-(8 / 100 : ℝ)) := by
        rw [div_pow, one_pow, mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ _), ← Real.rpow_mul hnR.le,
          Real.rpow_neg hnR.le]; norm_num; ring
      linarith
    have hprod : (n : ℝ) ^ (92 / 100 : ℝ) * (δ ^ 2 / (256 * 4224)) ≤ (n : ℝ) * (δ ^ 2 * (epsR n) ^ 8 / 4224) := by
      have hpow : (n : ℝ) ^ (92 / 100 : ℝ) = (n : ℝ) * (n : ℝ) ^ (-(8 / 100 : ℝ)) := by
        conv_rhs => arg 1; rw [← Real.rpow_one (n : ℝ)]
        rw [← Real.rpow_add hnR]; congr 1; norm_num
      rw [hpow]
      have hmul := mul_le_mul_of_nonneg_left heps8 (by positivity : 0 ≤ (n : ℝ) * (δ ^ 2 / 4224))
      linarith
    have hdiv : Real.log (4 * ((n + 1 : ℕ) : ℝ)) < (n : ℝ) ^ (92 / 100 : ℝ) * (δ ^ 2 / (256 * 4224)) := by
      rw [div_lt_iff₀ (by positivity)] at hlt; linarith
    refine ⟨lt_of_lt_of_le hdiv hprod, ?_⟩
    have he2 : epsR n ≤ 1 / 2 := epsR_le_half n
    have he7 : (epsR n) ^ 7 ≤ 1 := pow_le_one₀ (epsR_pos n).le (by linarith)
    have h1 : δ / (2112 / (epsR n) ^ 8) = (δ / 2112) * (epsR n) ^ 7 * epsR n := by
      field_simp [(epsR_pos n).ne']
    rw [h1]
    have h2 : (δ / 2112) * (epsR n) ^ 7 ≤ 1 / 8 := by
      have : δ / 2112 ≤ 1 / 8 := by dsimp only [δ]; norm_num
      nlinarith [pow_nonneg (epsR_pos n).le 7]
    nlinarith [epsR_pos n]
  filter_upwards [eventually_ge_atTop 2, vFun_bounds_eventually, h_gap] with n hn ⟨hvLo, hvHi⟩ ⟨hlog_lt, hstep_le⟩
  intro b hb
  have hn1 : 1 ≤ n := by omega
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn1
  have hε0 : 0 < epsR n := epsR_pos n
  have hε1 : epsR n ≤ 1 / 2 := epsR_le_half n
  have hv_pos : 0 < vFun n := lt_trans (by unfold vLoR3; norm_num) hvLo
  -- Reusable localization step at any `u₀ ≤ 0` with maximizer `y₀` and `K = L_u(u₀, y₀)`:
  -- Every `s ≤ n` with `s/n - K ≥ δ` (resp. `K - s/n ≥ δ`) has `|H_s| e^{u₀ s} ≤ exp(n G(u₀)) / (4 (n+1))`.
  have htail_pos : ∀ (u₀ y₀ : ℝ), u₀ ≤ 0 → y₀ ∈ Set.Icc (-1 : ℝ) 1 →
      Lfun b u₀ y₀ = Gfun b u₀ → IsMaxOn (Lfun b u₀) (Set.Icc (-1 : ℝ) 1) y₀ →
      ∀ s ≤ n, δ ≤ (s : ℝ) / n - Lufun b u₀ y₀ →
        |esym b s| * Real.exp (u₀ * (s : ℝ)) ≤ Real.exp ((n : ℝ) * Gfun b u₀) / (4 * ((n + 1 : ℕ) : ℝ)) := by
    intro u₀ y₀ hu₀ hy₀ hG₀ hmax s hs hfar
    set h : ℝ := δ / (2112 / (epsR n) ^ 8)
    have hh_pos : 0 < h := by dsimp only [h]; positivity
    have hh_abs : |h| ≤ epsR n / 8 := by rw [abs_of_pos hh_pos]; exact hstep_le
    have hq := Gfun_quad_upper hn1 b hε0 hε1 hb hu₀ hy₀ hG₀ hmax hh_abs
    have hdft : |esym b s| * Real.exp ((u₀ + h) * (s : ℝ)) ≤ Real.exp ((n : ℝ) * Gfun b (u₀ + h)) := by
      have hr : Real.exp ((u₀ + h) * (s : ℝ)) = (Real.exp (u₀ + h)) ^ s := by
        rw [← Real.exp_nat_mul]; congr 1; ring
      rw [hr]
      refine dft_coeff_bound b (Real.exp_pos _) (fun θ => ?_) hs
      rw [norm_prodPoly_eq_exp_Lfun hn1 b hε0 hε1 hb (by linarith [(abs_le.mp hh_abs).2]) θ]
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
        (Lfun_le_Gfun b hε0 hε1 hb (by linarith [(abs_le.mp hh_abs).2]) ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩) hnR.le)
    have hexp_drop : (n : ℝ) * Gfun b (u₀ + h) - h * (s : ℝ) ≤
        (n : ℝ) * Gfun b u₀ - (n : ℝ) * (δ ^ 2 * (epsR n) ^ 8 / 4224) := by
      have h1 : (s : ℝ) ≥ (n : ℝ) * (Lufun b u₀ y₀ + δ) := by
        have := (le_div_iff₀ hnR).mp (by linarith : Lufun b u₀ y₀ + δ ≤ (s : ℝ) / n); linarith
      have h2 : Gfun b (u₀ + h) - (Lufun b u₀ y₀ + δ) * h ≤ Gfun b u₀ - δ ^ 2 * (epsR n) ^ 8 / 4224 := by
        have hcalc : (1056 / (epsR n) ^ 8) * h ^ 2 - δ * h = -(δ ^ 2 * (epsR n) ^ 8 / 4224) := by
          dsimp only [h]; field_simp [hε0.ne']; ring
        linarith
      have hm1 : (n : ℝ) * ((Lufun b u₀ y₀ + δ) * h) ≤ h * (s : ℝ) := by
        have := mul_le_mul_of_nonneg_right h1 hh_pos.le; linarith
      have hm2 : (n : ℝ) * (Gfun b (u₀ + h) - (Lufun b u₀ y₀ + δ) * h) ≤
          (n : ℝ) * (Gfun b u₀ - δ ^ 2 * (epsR n) ^ 8 / 4224) := mul_le_mul_of_nonneg_left h2 hnR.le
      calc (n : ℝ) * Gfun b (u₀ + h) - h * (s : ℝ)
          ≤ (n : ℝ) * Gfun b (u₀ + h) - (n : ℝ) * ((Lufun b u₀ y₀ + δ) * h) := by linarith [hm1]
        _ = (n : ℝ) * (Gfun b (u₀ + h) - (Lufun b u₀ y₀ + δ) * h) := by ring
        _ ≤ (n : ℝ) * (Gfun b u₀ - δ ^ 2 * (epsR n) ^ 8 / 4224) := hm2
        _ = (n : ℝ) * Gfun b u₀ - (n : ℝ) * (δ ^ 2 * (epsR n) ^ 8 / 4224) := by ring
    have hmul_e : |esym b s| * Real.exp (u₀ * (s : ℝ)) ≤ Real.exp ((n : ℝ) * Gfun b (u₀ + h) - h * (s : ℝ)) := by
      rw [Real.exp_sub, le_div_iff₀ (Real.exp_pos _)]
      have : Real.exp (u₀ * (s : ℝ)) * Real.exp (h * (s : ℝ)) = Real.exp ((u₀ + h) * (s : ℝ)) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [mul_assoc, this]; exact hdft
    have hlog_drop : Real.exp ((n : ℝ) * Gfun b u₀ - (n : ℝ) * (δ ^ 2 * (epsR n) ^ 8 / 4224)) ≤
        Real.exp ((n : ℝ) * Gfun b u₀) / (4 * ((n + 1 : ℕ) : ℝ)) := by
      rw [le_div_iff₀ (by positivity), ← Real.exp_log (show (0 : ℝ) < 4 * ((n + 1 : ℕ) : ℝ) by positivity),
        ← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith)
    exact hmul_e.trans ((Real.exp_le_exp.mpr hexp_drop).trans hlog_drop)
  have htail_neg : ∀ (u₀ y₀ : ℝ), u₀ ≤ 0 → y₀ ∈ Set.Icc (-1 : ℝ) 1 →
      Lfun b u₀ y₀ = Gfun b u₀ → IsMaxOn (Lfun b u₀) (Set.Icc (-1 : ℝ) 1) y₀ →
      ∀ s ≤ n, δ ≤ Lufun b u₀ y₀ - (s : ℝ) / n →
        |esym b s| * Real.exp (u₀ * (s : ℝ)) ≤ Real.exp ((n : ℝ) * Gfun b u₀) / (4 * ((n + 1 : ℕ) : ℝ)) := by
    intro u₀ y₀ hu₀ hy₀ hG₀ hmax s hs hfar
    set h : ℝ := -(δ / (2112 / (epsR n) ^ 8))
    have hh_neg : h < 0 := by dsimp only [h]; linarith [show 0 < δ / (2112 / (epsR n) ^ 8) by positivity]
    have hh_abs : |h| ≤ epsR n / 8 := by rw [abs_of_neg hh_neg]; dsimp only [h]; linarith
    have hq := Gfun_quad_upper hn1 b hε0 hε1 hb hu₀ hy₀ hG₀ hmax hh_abs
    have hdft : |esym b s| * Real.exp ((u₀ + h) * (s : ℝ)) ≤ Real.exp ((n : ℝ) * Gfun b (u₀ + h)) := by
      have hr : Real.exp ((u₀ + h) * (s : ℝ)) = (Real.exp (u₀ + h)) ^ s := by
        rw [← Real.exp_nat_mul]; congr 1; ring
      rw [hr]
      refine dft_coeff_bound b (Real.exp_pos _) (fun θ => ?_) hs
      rw [norm_prodPoly_eq_exp_Lfun hn1 b hε0 hε1 hb (by linarith [(abs_le.mp hh_abs).2]) θ]
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
        (Lfun_le_Gfun b hε0 hε1 hb (by linarith [(abs_le.mp hh_abs).2]) ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩) hnR.le)
    have hexp_drop : (n : ℝ) * Gfun b (u₀ + h) - h * (s : ℝ) ≤
        (n : ℝ) * Gfun b u₀ - (n : ℝ) * (δ ^ 2 * (epsR n) ^ 8 / 4224) := by
      have h1 : (s : ℝ) ≤ (n : ℝ) * (Lufun b u₀ y₀ - δ) := by
        have := (div_le_iff₀ hnR).mp (by linarith : (s : ℝ) / n ≤ Lufun b u₀ y₀ - δ); linarith
      have h2 : Gfun b (u₀ + h) - (Lufun b u₀ y₀ - δ) * h ≤ Gfun b u₀ - δ ^ 2 * (epsR n) ^ 8 / 4224 := by
        have hcalc : (1056 / (epsR n) ^ 8) * h ^ 2 + δ * h = -(δ ^ 2 * (epsR n) ^ 8 / 4224) := by
          dsimp only [h]; field_simp [hε0.ne']; ring
        linarith
      have hm1 : (n : ℝ) * ((Lufun b u₀ y₀ - δ) * h) ≤ h * (s : ℝ) := by
        have := mul_le_mul_of_nonpos_right h1 hh_neg.le; linarith
      have hm2 : (n : ℝ) * (Gfun b (u₀ + h) - (Lufun b u₀ y₀ - δ) * h) ≤
          (n : ℝ) * (Gfun b u₀ - δ ^ 2 * (epsR n) ^ 8 / 4224) := mul_le_mul_of_nonneg_left h2 hnR.le
      calc (n : ℝ) * Gfun b (u₀ + h) - h * (s : ℝ)
          ≤ (n : ℝ) * Gfun b (u₀ + h) - (n : ℝ) * ((Lufun b u₀ y₀ - δ) * h) := by linarith [hm1]
        _ = (n : ℝ) * (Gfun b (u₀ + h) - (Lufun b u₀ y₀ - δ) * h) := by ring
        _ ≤ (n : ℝ) * (Gfun b u₀ - δ ^ 2 * (epsR n) ^ 8 / 4224) := hm2
        _ = (n : ℝ) * Gfun b u₀ - (n : ℝ) * (δ ^ 2 * (epsR n) ^ 8 / 4224) := by ring
    have hmul_e : |esym b s| * Real.exp (u₀ * (s : ℝ)) ≤ Real.exp ((n : ℝ) * Gfun b (u₀ + h) - h * (s : ℝ)) := by
      rw [Real.exp_sub, le_div_iff₀ (Real.exp_pos _)]
      have : Real.exp (u₀ * (s : ℝ)) * Real.exp (h * (s : ℝ)) = Real.exp ((u₀ + h) * (s : ℝ)) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [mul_assoc, this]; exact hdft
    have hlog_drop : Real.exp ((n : ℝ) * Gfun b u₀ - (n : ℝ) * (δ ^ 2 * (epsR n) ^ 8 / 4224)) ≤
        Real.exp ((n : ℝ) * Gfun b u₀) / (4 * ((n + 1 : ℕ) : ℝ)) := by
      rw [le_div_iff₀ (by positivity), ← Real.exp_log (show (0 : ℝ) < 4 * ((n + 1 : ℕ) : ℝ) by positivity),
        ← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith)
    exact hmul_e.trans ((Real.exp_le_exp.mpr hexp_drop).trans hlog_drop)
  -- Triangle lower bound: `exp(n G(u₀)) ≤ ∑_{s ≤ n} |esym b s| * exp(u₀ * s)`
  have hsum_ge : ∀ u₀ ≤ (0 : ℝ), Real.exp ((n : ℝ) * Gfun b u₀) ≤ ∑ s ∈ range (n + 1), |esym b s| * Real.exp (u₀ * (s : ℝ)) := by
    intro u₀ hu₀
    obtain ⟨y₀, hy₀, hG₀, _⟩ := exists_max_Lfun b hε0 hε1 hb (hu₀.trans (by positivity))
    set θ₀ : ℝ := Real.arccos y₀ / (2 * π)
    have hcos : Real.cos (2 * π * θ₀) = y₀ := by
      dsimp only [θ₀]; rw [mul_div_cancel₀ _ (by positivity : (2 * π : ℝ) ≠ 0), Real.cos_arccos hy₀.1 hy₀.2]
    have hnorm_eq : ‖prodPoly b ((Real.exp u₀ : ℂ) * cis1 θ₀)‖ = Real.exp ((n : ℝ) * Gfun b u₀) := by
      rw [norm_prodPoly_eq_exp_Lfun hn1 b hε0 hε1 hb (hu₀.trans (by positivity)) θ₀, hcos, hG₀]
    rw [← hnorm_eq, prodPoly_eq_sum_esym]
    refine (norm_sum_le _ _).trans (sum_le_sum fun s _ => ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_pow, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), norm_cis1, mul_one, ← Real.exp_nat_mul]
    exact le_of_eq (by congr 2; ring)
  -- Minimize `Φ(u) = G(u) - dR3 * u` on `[-2 / dR3, 0]`!
  let Φ : ℝ → ℝ := fun u => Gfun b u - dR3 * u
  have hd_pos : 0 < dR3 := by unfold dR3; norm_num
  have hA_le : -(2 / dR3) ≤ 0 := by linarith [div_pos (by norm_num : (0 : ℝ) < 2) hd_pos]
  have hcontΦ : ContinuousOn Φ (Set.Icc (-(2 / dR3)) 0) :=
    ((continuousOn_Gfun hn1 b hε0 hε1 hb (hA_le.trans (by positivity))).mono
      (Set.Icc_subset_Icc_right (by positivity))).sub (continuousOn_const.mul continuousOn_id)
  obtain ⟨u₀, hu₀_mem, hminΦ⟩ := isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.mpr hA_le) hcontΦ
  obtain ⟨y₀, hy₀, hG₀, hmax₀⟩ := exists_max_Lfun b hε0 hε1 hb (hu₀_mem.2.trans (by positivity))
  -- Verify `G(u) ≥ 0` everywhere (from `y = 0`) and `G(0) ≤ ln 2 < 1`, so `u₀ > -(2 / dR3)` strictly!
  have hG_nn : ∀ u ≤ (0 : ℝ), 0 ≤ Gfun b u := fun u hu => by
    have h0 : 0 ≤ Lfun b u 0 := by
      unfold Lfun
      refine mul_nonneg (by positivity) (sum_nonneg fun i _ => ?_)
      simp only [mul_zero, zero_mul, add_zero]
      exact Real.log_nonneg (by linarith [sq_nonneg (Real.exp u * b i)])
    exact h0.trans (Lfun_le_Gfun b hε0 hε1 hb (hu.trans (by positivity)) ⟨by norm_num, by norm_num⟩)
  have hG_zero_lt : Gfun b 0 < 1 := by
    obtain ⟨yz, hyz, hGz, _⟩ := exists_max_Lfun b hε0 hε1 hb (by positivity)
    rw [← hGz]; unfold Lfun
    have hle : (1 / (2 * (n : ℝ))) * ∑ i : Fin n, Real.log (1 + 2 * yz * (Real.exp 0 * b i) + (Real.exp 0 * b i) ^ 2) ≤
        Real.log 2 := by
      calc _ ≤ (1 / (2 * (n : ℝ))) * ∑ _i : Fin n, Real.log 4 := by
            refine mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => ?_) (by positivity)
            obtain ⟨_, hDlo, hDhi⟩ := rad_safe hε0 hε1 (hb i) (by positivity) hyz
            exact Real.log_le_log (by linarith [show 0 < (epsR n) ^ 2 / 4 by positivity]) hDhi
        _ = (1 / 2) * Real.log 4 := by
            rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; field_simp [hnR.ne']
        _ = Real.log 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; push_cast; ring
    have hln2 : Real.log 2 < 1 := lt_of_le_of_lt log2_bounds.2 (by norm_num)
    linarith
  have hu₀_gt : -(2 / dR3) < u₀ := by
    by_contra hle; push Not at hle
    have hu_eq : u₀ = -(2 / dR3) := le_antisymm hle hu₀_mem.1
    have hΦA : 2 ≤ Φ u₀ := by
      dsimp only [Φ]; rw [hu_eq]
      have : -(dR3 * -(2 / dR3)) = 2 := by field_simp [hd_pos.ne']
      linarith [hG_nn (-(2 / dR3)) hA_le]
    have hΦ0 : Φ 0 < 1 := by dsimp only [Φ]; simp; exact hG_zero_lt
    have hmin0 : Φ u₀ ≤ Φ 0 := hminΦ (Set.right_mem_Icc.mpr hA_le)
    linarith
  -- Left-sided optimality at `u₀ ∈ (-2/dR3, 0]` forces `L_u(u₀, y₀) ≤ dR3`!
  have hK_le : Lufun b u₀ y₀ ≤ dR3 := by
    by_contra hgt; push Not at hgt
    set η : ℝ := min (min (epsR n / 8) ((u₀ - (-(2 / dR3))) / 2)) ((Lufun b u₀ y₀ - dR3) / (2 * (1056 / (epsR n) ^ 8)))
    have hη_pos : 0 < η := by
      dsimp only [η]
      exact lt_min (lt_min (by positivity) (by linarith)) (div_pos (by linarith) (by positivity))
    have hmem : u₀ + (-η) ∈ Set.Icc (-(2 / dR3)) 0 :=
      ⟨by linarith [min_le_right (epsR n / 8) ((u₀ - (-(2 / dR3))) / 2),
        min_le_left (min (epsR n / 8) ((u₀ - (-(2 / dR3))) / 2)) ((Lufun b u₀ y₀ - dR3) / (2 * (1056 / (epsR n) ^ 8)))],
       by linarith [hu₀_mem.2]⟩
    have hmin_h : Φ u₀ ≤ Φ (u₀ + (-η)) := hminΦ hmem
    have habs : |-η| ≤ epsR n / 8 := by
      rw [abs_neg, abs_of_pos hη_pos]
      exact (min_le_left _ _).trans (min_le_left _ _)
    have hq := Gfun_quad_upper hn1 b hε0 hε1 hb hu₀_mem.2 hy₀ hG₀ hmax₀ habs
    have hη_le : η ≤ (Lufun b u₀ y₀ - dR3) / (2 * (1056 / (epsR n) ^ 8)) := min_le_right _ _
    have hneg_quad : (1056 / (epsR n) ^ 8) * η ^ 2 < (Lufun b u₀ y₀ - dR3) * η := by
      have h1 : (1056 / (epsR n) ^ 8) * η ≤ (Lufun b u₀ y₀ - dR3) / 2 := by
        rw [le_div_iff₀ (by positivity)] at hη_le; linarith
      have h2 := mul_le_mul_of_nonneg_right h1 hη_pos.le
      have h3 : 0 < (Lufun b u₀ y₀ - dR3) * η := mul_pos (by linarith) hη_pos
      linarith [show (1056 / (epsR n) ^ 8) * η * η = (1056 / (epsR n) ^ 8) * η ^ 2 by ring,
        show (Lufun b u₀ y₀ - dR3) / 2 * η = (Lufun b u₀ y₀ - dR3) * η / 2 by ring]
    dsimp only [Φ] at hmin_h
    have hq' : Gfun b (u₀ + -η) ≤ Gfun b u₀ - Lufun b u₀ y₀ * η + (1056 / (epsR n) ^ 8) * η ^ 2 := by
      have : (-η) ^ 2 = η ^ 2 := by ring
      linarith [hq]
    linarith [hmin_h, hq', hneg_quad,
      show dR3 * (u₀ + -η) = dR3 * u₀ - dR3 * η by ring,
      show (Lufun b u₀ y₀ - dR3) * η = Lufun b u₀ y₀ * η - dR3 * η by ring]
  -- Split into Case A (`u₀ = 0`) vs Case B (`u₀ < 0`)!
  have hδ_dp : dR3 + δ ≤ dpR3 := by dsimp only [δ]; unfold dR3 dpR3; norm_num
  have h2δ : 2 * δ ≤ 7 / 10000 := by dsimp only [δ]; norm_num
  rcases eq_or_lt_of_le hu₀_mem.2 with hu₀_zero | hu₀_neg
  · subst hu₀_zero
    exact coeff_proj_caseA hn1 b hε0 hε1 hb hv_pos δ hδ_dp (hsum_ge 0 le_rfl) fun s hs hbig => by
      have hfar : δ ≤ (s : ℝ) / n - Lufun b 0 y₀ := by
        have hdiv : dR3 + δ ≤ (s : ℝ) / n := (le_div_iff₀ hnR).mpr (by linarith)
        linarith
      exact htail_pos 0 y₀ le_rfl hy₀ hG₀ hmax₀ s hs hfar
  · have hK_ge : dR3 ≤ Lufun b u₀ y₀ := by
      by_contra hlt; push Not at hlt
      set η : ℝ := min (min (epsR n / 8) ((-u₀) / 2)) ((dR3 - Lufun b u₀ y₀) / (2 * (1056 / (epsR n) ^ 8)))
      have hη_pos : 0 < η :=
        lt_min (lt_min (by positivity) (by linarith)) (div_pos (by linarith) (by positivity))
      have hmem : u₀ + η ∈ Set.Icc (-(2 / dR3)) 0 :=
        ⟨by linarith [hu₀_mem.1],
         by linarith [min_le_right (epsR n / 8) ((-u₀) / 2),
           min_le_left (min (epsR n / 8) ((-u₀) / 2)) ((dR3 - Lufun b u₀ y₀) / (2 * (1056 / (epsR n) ^ 8)))]⟩
      have hmin_h : Φ u₀ ≤ Φ (u₀ + η) := hminΦ hmem
      have habs : |η| ≤ epsR n / 8 := by rw [abs_of_pos hη_pos]; exact (min_le_left _ _).trans (min_le_left _ _)
      have hq := Gfun_quad_upper hn1 b hε0 hε1 hb hu₀_mem.2 hy₀ hG₀ hmax₀ habs
      have hη_le : η ≤ (dR3 - Lufun b u₀ y₀) / (2 * (1056 / (epsR n) ^ 8)) := min_le_right _ _
      have hneg_quad : (1056 / (epsR n) ^ 8) * η ^ 2 < (dR3 - Lufun b u₀ y₀) * η := by
        have h1 : (1056 / (epsR n) ^ 8) * η ≤ (dR3 - Lufun b u₀ y₀) / 2 := by
          rw [le_div_iff₀ (by positivity)] at hη_le; linarith
        have h2 := mul_le_mul_of_nonneg_right h1 hη_pos.le
        have h3 : 0 < (dR3 - Lufun b u₀ y₀) * η := mul_pos (by linarith) hη_pos
        linarith [show (1056 / (epsR n) ^ 8) * η * η = (1056 / (epsR n) ^ 8) * η ^ 2 by ring,
          show (dR3 - Lufun b u₀ y₀) / 2 * η = (dR3 - Lufun b u₀ y₀) * η / 2 by ring]
      dsimp only [Φ] at hmin_h
      linarith [hmin_h, hq, hneg_quad,
        show dR3 * (u₀ + η) = dR3 * u₀ + dR3 * η by ring,
        show (dR3 - Lufun b u₀ y₀) * η = dR3 * η - Lufun b u₀ y₀ * η by ring]
    have hK_eq : Lufun b u₀ y₀ = dR3 := le_antisymm hK_le hK_ge
    exact coeff_proj_caseB hn1 b hε0 hε1 hb hv_pos hvHi δ hδ0 hδ_dp h2δ
      u₀ y₀ hu₀_neg hy₀ hG₀ hmax₀ hK_ge (hsum_ge u₀ hu₀_mem.2) fun s hs hfar => by
        rw [le_abs] at hfar
        rcases hfar with h1 | h2
        · exact htail_pos u₀ y₀ hu₀_mem.2 hy₀ hG₀ hmax₀ s hs (by linarith)
        · exact htail_neg u₀ y₀ hu₀_mem.2 hy₀ hG₀ hmax₀ s hs (by linarith)

end SS.Fast.Harmonic

import Submission.Fast.Harmonic.Score
import Submission.Fast.Harmonic.Coeff
import Submission.Fast.Harmonic.Sketch
import Submission.Fast.Harmonic.PhaseRec
import Submission.Fast.Harmonic.Nufft
import Submission.Fast.Alias.Prime

/-!
# Arithmetic Progression Estimator, Class Variance, and Pure-mod-P Bucket Decoding (`Harmonic/ProgEst.lean`)

Formalizes Liu §4 (Estimating a phase sum on arithmetic progressions):
1. `progAvg_mean`, `progAvg_eq_popMean_of_eq`, `progAvg_var_le`: exact without-replacement mean
   and variance `Var(Y | φ) ≤ (1 / (K P)) ∑_k ‖f k‖²` (and `= 0` when `K = P`) over
   `(a, b) ∈ (ZMod P \ {0}) × ZMod P`.
2. `DClass_le_beta_eventually` & `class_var_eventually`: combines `avg_J_sq_mul_two_neg_gamma_lam`
   (`Score.lean`) with `cert_moment_neg` (`Cert.lean`) to prove `E_φ[Var(Y_j | φ)] ≤ 2^{-2e-6 n}`
   for every class `j < D`.
3. `lem31_sketch_threshold`: combines `lem_coeff_proj` (`Coeff.lean`) with sketch error
   `≤ n^{-6} √V_s` to guarantee some `s ≤ ⌊dpR3 n⌋` exceeds `B_{sj} = √(2^j V_s) / (4 (n+1))`.
4. `avg_c0_bucketErr_sq`, `avg_m_c0_bucketErr_sq_le`, `bucket_good_prob_ge`: exact
   `c₀`-orthogonality and 1-divisor prime-bucket collision averaging over `m ∈ primeSet L_m k_m`
   (`2 L_m ≥ log₂ P`), giving per-trial recovery failure `≤ 1 / 4` (hence `4^{-3n}` over `3n` trials).
-/

open Real Complex Finset Filter SS.Fast SS.Fast.Det
open scoped Topology

namespace SS.Fast.Harmonic

/-! ## 1. Arithmetic Progression Estimator & Without-Replacement Variance -/

/-- Ideal arithmetic progression average on `ZMod P`:
`progAvg P K f a b = (1 / K) ∑_{l < K} f (a * l + b)`. -/
noncomputable def progAvg (P K : ℕ) [NeZero P] (f : ZMod P → ℂ) (a b : ZMod P) : ℂ :=
  ((K : ℂ))⁻¹ * ∑ l ∈ range K, f (a * (l : ZMod P) + b)

/-- Population mean `(1 / P) ∑_{k : ZMod P} f k`. -/
noncomputable def popMean (P : ℕ) [NeZero P] (f : ZMod P → ℂ) : ℂ :=
  ((P : ℂ))⁻¹ * ∑ k : ZMod P, f k

/-- Exact unbiasedness of `progAvg` over uniform `(a, b) ∈ (ZMod P \ {0}) × ZMod P`. -/
theorem progAvg_mean {P K : ℕ} (hP : P.Prime) (hK : 1 ≤ K) (f : ZMod P → ℂ) :
    have : Fact P.Prime := ⟨hP⟩
    (((P - 1) * P : ℕ) : ℂ)⁻¹ *
      ∑ a ∈ (univ : Finset (ZMod P)).erase 0, ∑ b : ZMod P, progAvg P K f a b =
      popMean P f := by
  have : Fact P.Prime := ⟨hP⟩
  have hP2 : 2 ≤ P := hP.two_le
  have hPne : (P : ℂ) ≠ 0 := by exact_mod_cast hP.ne_zero
  have hPm1ne : ((P - 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (show P - 1 ≠ 0 by omega)
  have hKne : (K : ℂ) ≠ 0 := by exact_mod_cast (show K ≠ 0 by omega)
  have hinner : ∀ a : ZMod P, ∑ b : ZMod P, progAvg P K f a b = ∑ k : ZMod P, f k := by
    intro a; unfold progAvg
    rw [← mul_sum, sum_comm]
    have hbij : ∀ l ∈ range K, ∑ b : ZMod P, f (a * (l : ZMod P) + b) = ∑ k : ZMod P, f k := fun l _ =>
      Fintype.sum_equiv (Equiv.addLeft (a * (l : ZMod P))) _ _ (fun _ => rfl)
    rw [sum_congr rfl hbij, sum_const, card_range, nsmul_eq_mul, inv_mul_cancel_left₀ hKne]
  simp_rw [hinner]
  rw [sum_const, card_erase_of_mem (mem_univ (0 : ZMod P)), card_univ, ZMod.card P, nsmul_eq_mul]
  unfold popMean
  rw [Nat.cast_mul, mul_inv]
  field_simp [hPm1ne, hPne]

/-- When `K = P`, `progAvg P P f a b = popMean P f` identically for every `a ≠ 0` and `b`! -/
theorem progAvg_eq_popMean_of_eq {P : ℕ} (hP : P.Prime) (f : ZMod P → ℂ)
    {a : ZMod P} (ha : a ≠ 0) (b : ZMod P) :
    have : Fact P.Prime := ⟨hP⟩
    progAvg P P f a b = popMean P f := by
  have : Fact P.Prime := ⟨hP⟩
  unfold progAvg popMean
  congr 1
  have hsum : ∑ l ∈ range P, f (a * (l : ZMod P) + b) = ∑ l : ZMod P, f (a * l + b) := by
    rw [← Fin.sum_univ_eq_sum_range (fun l : ℕ => f (a * (l : ZMod P) + b))]
    let e : Fin P ≃ ZMod P :=
      { toFun := fun i => (i.val : ZMod P)
        invFun := fun x => ⟨x.val, ZMod.val_lt x⟩
        left_inv := fun i => Fin.ext (ZMod.val_natCast_of_lt i.isLt)
        right_inv := fun x => ZMod.natCast_zmod_val x }
    exact Fintype.sum_equiv e _ _ (fun _ => rfl)
  rw [hsum]
  let e2 : ZMod P ≃ ZMod P := (Equiv.mulLeft₀ a ha).trans (Equiv.addRight b)
  exact Fintype.sum_equiv e2 _ _ (fun _ => rfl)

/-- **Exact Without-Replacement Variance Bound** on `ZMod P` (`P` prime, `1 ≤ K ≤ P`):
`E_{a≠0, b}[‖progAvg P K f a b - popMean P f‖²] ≤ (1 / (K P)) ∑_k ‖f k‖²`. -/
theorem progAvg_var_le {P K : ℕ} (hP : P.Prime) (hK1 : 1 ≤ K) (hKP : K ≤ P) (f : ZMod P → ℂ) :
    have : Fact P.Prime := ⟨hP⟩
    (((P - 1) * P : ℕ) : ℝ)⁻¹ *
      ∑ a ∈ (univ : Finset (ZMod P)).erase 0, ∑ b : ZMod P, ‖progAvg P K f a b - popMean P f‖ ^ 2 ≤
      (((K * P : ℕ) : ℝ))⁻¹ * ∑ k : ZMod P, ‖f k‖ ^ 2 := by
  have : Fact P.Prime := ⟨hP⟩
  have hP2 : 2 ≤ P := hP.two_le
  have hP0 : (0 : ℝ) < P := by exact_mod_cast hP.pos
  have hPm1 : (0 : ℝ) < (P - 1 : ℕ) := by exact_mod_cast (show 0 < P - 1 by omega)
  have hK0 : (0 : ℝ) < K := by exact_mod_cast hK1
  let μ : ℂ := popMean P f
  let g : ZMod P → ℂ := fun k => f k - μ
  have hg_sum : ∑ k : ZMod P, g k = 0 := by
    dsimp only [g, μ, popMean]
    rw [sum_sub_distrib, sum_const, card_univ, ZMod.card P, nsmul_eq_mul]
    have hPne : (P : ℂ) ≠ 0 := by exact_mod_cast hP.ne_zero
    rw [← mul_assoc, mul_inv_cancel₀ hPne, one_mul, sub_self]
  have hcent : ∀ a b, progAvg P K f a b - μ = ((K : ℂ))⁻¹ * ∑ l ∈ range K, g (a * (l : ZMod P) + b) := by
    intro a b; unfold progAvg; dsimp only [g]
    rw [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, mul_sub]
    have hKne : (K : ℂ) ≠ 0 := by exact_mod_cast (show K ≠ 0 by omega)
    rw [inv_mul_cancel_left₀ hKne]
  have hexp_norm : ∀ a b, ‖∑ l ∈ range K, g (a * (l : ZMod P) + b)‖ ^ 2 =
      ∑ l1 ∈ range K, ∑ l2 ∈ range K,
        (g (a * (l1 : ZMod P) + b) * starRingEnd ℂ (g (a * (l2 : ZMod P) + b))).re := by
    intro a b
    have h1 : (‖∑ l ∈ range K, g (a * (l : ZMod P) + b)‖ ^ 2 : ℝ) =
        ((∑ l ∈ range K, g (a * (l : ZMod P) + b)) *
          starRingEnd ℂ (∑ l ∈ range K, g (a * (l : ZMod P) + b))).re := by
      rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
    rw [h1, map_sum, sum_mul, Complex.re_sum]
    refine sum_congr rfl fun l1 _ => ?_
    rw [mul_sum, Complex.re_sum]
  have hdiag : ∀ l : ℕ,
      ∑ a ∈ (univ : Finset (ZMod P)).erase 0, ∑ b : ZMod P,
        (g (a * (l : ZMod P) + b) * starRingEnd ℂ (g (a * (l : ZMod P) + b))).re =
      ((P - 1 : ℕ) : ℝ) * ∑ k : ZMod P, ‖g k‖ ^ 2 := by
    intro l
    have h1 : ∀ a : ZMod P, ∑ b : ZMod P,
        (g (a * (l : ZMod P) + b) * starRingEnd ℂ (g (a * (l : ZMod P) + b))).re =
        ∑ k : ZMod P, ‖g k‖ ^ 2 := by
      intro a
      have heq := Fintype.sum_equiv (Equiv.addLeft (a * (l : ZMod P)))
        (fun b => (g (a * (l : ZMod P) + b) * starRingEnd ℂ (g (a * (l : ZMod P) + b))).re)
        (fun k => (g k * starRingEnd ℂ (g k)).re) (fun _ => rfl)
      rw [heq]
      refine sum_congr rfl fun k _ => ?_
      rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
    simp_rw [h1]
    rw [sum_const, card_erase_of_mem (mem_univ (0 : ZMod P)), card_univ, ZMod.card P, nsmul_eq_mul]
  have hoff : ∀ l1 ∈ range K, ∀ l2 ∈ range K, l1 ≠ l2 →
      ∑ a ∈ (univ : Finset (ZMod P)).erase 0, ∑ b : ZMod P,
        (g (a * (l1 : ZMod P) + b) * starRingEnd ℂ (g (a * (l2 : ZMod P) + b))).re =
      -(∑ k : ZMod P, ‖g k‖ ^ 2) := by
    intro l1 hl1 l2 hl2 hne
    have hlt1 : l1 < P := lt_of_lt_of_le (mem_range.mp hl1) hKP
    have hlt2 : l2 < P := lt_of_lt_of_le (mem_range.mp hl2) hKP
    have hd_ne : ((l1 : ZMod P) - (l2 : ZMod P)) ≠ 0 := by
      intro heq
      have hsub : (l1 : ZMod P) = (l2 : ZMod P) := sub_eq_zero.mp heq
      have hval := congrArg ZMod.val hsub
      rw [ZMod.val_natCast_of_lt hlt1, ZMod.val_natCast_of_lt hlt2] at hval
      exact hne hval
    set d : ZMod P := (l1 : ZMod P) - (l2 : ZMod P)
    set S2 : Finset (ZMod P × ZMod P) := (univ : Finset (ZMod P × ZMod P)).filter (fun p => p.1 ≠ p.2)
    have hbij_sum : ∑ a ∈ (univ : Finset (ZMod P)).erase 0, ∑ b : ZMod P,
          (g (a * (l1 : ZMod P) + b) * starRingEnd ℂ (g (a * (l2 : ZMod P) + b))).re =
        ∑ p ∈ S2, (g p.1 * starRingEnd ℂ (g p.2)).re := by
      rw [← sum_product']
      refine sum_nbij'
        (fun ab => (ab.1 * (l1 : ZMod P) + ab.2, ab.1 * (l2 : ZMod P) + ab.2))
        (fun xy => ((xy.1 - xy.2) * d⁻¹, xy.1 - ((xy.1 - xy.2) * d⁻¹) * (l1 : ZMod P))) ?_ ?_ ?_ ?_ ?_
      · intro ab hab
        simp only [S2, mem_product, mem_erase, mem_univ, and_true, mem_filter, true_and] at hab ⊢
        intro heq
        have h0 : ab.1 * d = 0 := by
          dsimp only [d]; rw [mul_sub]; exact sub_eq_zero.mpr (add_right_cancel heq)
        rcases mul_eq_zero.mp h0 with ha0 | hd0
        · exact hab ha0
        · exact hd_ne hd0
      · intro xy hxy
        simp only [S2, mem_product, mem_erase, mem_univ, and_true, mem_filter, true_and] at hxy ⊢
        exact mul_ne_zero (sub_ne_zero.mpr hxy) (inv_ne_zero hd_ne)
      · intro ab _
        apply Prod.ext
        · dsimp only
          have hsub : (ab.1 * (l1 : ZMod P) + ab.2) - (ab.1 * (l2 : ZMod P) + ab.2) = ab.1 * d := by
            dsimp only [d]; ring
          rw [hsub, mul_assoc, mul_inv_cancel₀ hd_ne, mul_one]
        · dsimp only
          have hsub : (ab.1 * (l1 : ZMod P) + ab.2) - (ab.1 * (l2 : ZMod P) + ab.2) = ab.1 * d := by
            dsimp only [d]; ring
          rw [hsub]
          have hcancel : ab.1 * d * d⁻¹ * (l1 : ZMod P) = ab.1 * (d * d⁻¹) * (l1 : ZMod P) := by ring
          rw [hcancel, mul_inv_cancel₀ hd_ne, mul_one]; ring
      · intro xy _
        apply Prod.ext
        · dsimp only; ring
        · dsimp only
          have : (xy.1 - xy.2) * d⁻¹ * (l2 : ZMod P) + (xy.1 - (xy.1 - xy.2) * d⁻¹ * (l1 : ZMod P)) =
              xy.1 - (xy.1 - xy.2) * (d⁻¹ * d) := by dsimp only [d]; ring
          rw [this, inv_mul_cancel₀ hd_ne, mul_one]; ring
      · intro _ _; rfl
    rw [hbij_sum]
    have htot : ∑ p : ZMod P × ZMod P, (g p.1 * starRingEnd ℂ (g p.2)).re = 0 := by
      rw [Fintype.sum_prod_type]
      have : ∑ x : ZMod P, ∑ y : ZMod P, (g x * starRingEnd ℂ (g y)).re =
          ((∑ x : ZMod P, g x) * starRingEnd ℂ (∑ y : ZMod P, g y)).re := by
        rw [map_sum, sum_mul, Complex.re_sum]
        refine sum_congr rfl fun x _ => ?_; rw [mul_sum, Complex.re_sum]
      rw [this, hg_sum, zero_mul, Complex.zero_re]
    have hdiag_set : (univ : Finset (ZMod P × ZMod P)).filter (fun p => ¬ p.1 ≠ p.2) =
        univ.image (fun x : ZMod P => (x, x)) := by
      ext p; simp only [mem_filter, mem_univ, true_and, not_not, mem_image]
      constructor
      · intro hp; exact ⟨p.1, Prod.ext rfl hp⟩
      · rintro ⟨x, rfl⟩; rfl
    have hsp := sum_filter_add_sum_filter_not (univ : Finset (ZMod P × ZMod P))
      (fun p => p.1 ≠ p.2) (fun p => (g p.1 * starRingEnd ℂ (g p.2)).re)
    rw [hdiag_set, sum_image (fun a _ b _ hab => congrArg Prod.fst hab), htot] at hsp
    have hdiag_eq : ∑ x : ZMod P, (g x * starRingEnd ℂ (g x)).re = ∑ x : ZMod P, ‖g x‖ ^ 2 :=
      sum_congr rfl fun x _ => by rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
    dsimp only [S2]; linarith
  -- Swap `(a, b)` inside `(l₁, l₂)` and sum diagonal + off-diagonal terms
  have hswap : ∀ F : ZMod P → ZMod P → ℕ → ℕ → ℝ,
      ∑ a ∈ (univ : Finset (ZMod P)).erase 0, ∑ b : ZMod P, ∑ l1 ∈ range K, ∑ l2 ∈ range K, F a b l1 l2 =
      ∑ l1 ∈ range K, ∑ l2 ∈ range K, ∑ a ∈ (univ : Finset (ZMod P)).erase 0, ∑ b : ZMod P, F a b l1 l2 := by
    intro F
    calc ∑ a ∈ (univ : Finset (ZMod P)).erase 0, ∑ b : ZMod P, ∑ l1 ∈ range K, ∑ l2 ∈ range K, F a b l1 l2
        = ∑ a ∈ (univ : Finset (ZMod P)).erase 0, ∑ l1 ∈ range K, ∑ b : ZMod P, ∑ l2 ∈ range K, F a b l1 l2 :=
          sum_congr rfl fun _ _ => sum_comm
      _ = ∑ l1 ∈ range K, ∑ a ∈ (univ : Finset (ZMod P)).erase 0, ∑ b : ZMod P, ∑ l2 ∈ range K, F a b l1 l2 :=
          sum_comm
      _ = ∑ l1 ∈ range K, ∑ a ∈ (univ : Finset (ZMod P)).erase 0, ∑ l2 ∈ range K, ∑ b : ZMod P, F a b l1 l2 :=
          sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_comm
      _ = ∑ l1 ∈ range K, ∑ l2 ∈ range K, ∑ a ∈ (univ : Finset (ZMod P)).erase 0, ∑ b : ZMod P, F a b l1 l2 :=
          sum_congr rfl fun _ _ => sum_comm
  have hsum_all : ∑ a ∈ (univ : Finset (ZMod P)).erase 0, ∑ b : ZMod P,
        ‖∑ l ∈ range K, g (a * (l : ZMod P) + b)‖ ^ 2 =
      ((K : ℝ) * ((P - 1 : ℕ) : ℝ) - (K : ℝ) * ((K : ℝ) - 1)) * ∑ k : ZMod P, ‖g k‖ ^ 2 := by
    simp_rw [hexp_norm]
    rw [hswap]
    have hinner : ∀ l1 ∈ range K,
        ∑ l2 ∈ range K, ∑ a ∈ (univ : Finset (ZMod P)).erase 0, ∑ b : ZMod P,
          (g (a * (l1 : ZMod P) + b) * starRingEnd ℂ (g (a * (l2 : ZMod P) + b))).re =
        (((P - 1 : ℕ) : ℝ) - ((K : ℝ) - 1)) * ∑ k : ZMod P, ‖g k‖ ^ 2 := by
      intro l1 hl1
      rw [← add_sum_erase _ _ hl1, hdiag l1]
      have her : ∑ l2 ∈ (range K).erase l1, ∑ a ∈ (univ : Finset (ZMod P)).erase 0, ∑ b : ZMod P,
          (g (a * (l1 : ZMod P) + b) * starRingEnd ℂ (g (a * (l2 : ZMod P) + b))).re =
          -((K - 1 : ℕ) : ℝ) * ∑ k : ZMod P, ‖g k‖ ^ 2 := by
        calc _ = ∑ _l2 ∈ (range K).erase l1, (-(∑ k : ZMod P, ‖g k‖ ^ 2)) :=
              sum_congr rfl fun l2 hl2 => hoff l1 hl1 l2 (mem_of_mem_erase hl2) (ne_of_mem_erase hl2).symm
          _ = (((range K).erase l1).card : ℝ) * (-(∑ k : ZMod P, ‖g k‖ ^ 2)) := by rw [sum_const, nsmul_eq_mul]
          _ = -((K - 1 : ℕ) : ℝ) * ∑ k : ZMod P, ‖g k‖ ^ 2 := by
              rw [card_erase_of_mem hl1, card_range]; ring
      rw [her, Nat.cast_sub hK1]; push_cast; ring
    rw [sum_congr rfl hinner, sum_const, card_range, nsmul_eq_mul]; ring
  -- Variance identity `∑ ‖f k - μ‖² = ∑ ‖f k‖² - P ‖μ‖² ≤ ∑ ‖f k‖²`
  have hvar_le : ∑ k : ZMod P, ‖g k‖ ^ 2 ≤ ∑ k : ZMod P, ‖f k‖ ^ 2 := by
    have hexp : ∀ k : ZMod P, ‖f k‖ ^ 2 = ‖g k‖ ^ 2 + ‖μ‖ ^ 2 + 2 * (g k * starRingEnd ℂ μ).re := fun k => by
      have hf : f k = g k + μ := by dsimp only [g]; ring
      have h1 : ‖g k + μ‖ ^ 2 = ((g k + μ) * starRingEnd ℂ (g k + μ)).re := by
        rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
      rw [hf, h1, map_add, add_mul, mul_add, mul_add, Complex.add_re, Complex.add_re, Complex.add_re,
        Complex.mul_conj, Complex.mul_conj, Complex.ofReal_re, Complex.ofReal_re,
        Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq]
      have hconj : (μ * starRingEnd ℂ (g k)).re = (g k * starRingEnd ℂ μ).re := by
        have := Complex.conj_re (g k * starRingEnd ℂ μ)
        rw [map_mul, Complex.conj_conj, mul_comm] at this
        exact this
      linarith
    have hsum_f : ∑ k : ZMod P, ‖f k‖ ^ 2 =
        (∑ k : ZMod P, ‖g k‖ ^ 2) + (P : ℝ) * ‖μ‖ ^ 2 := by
      rw [sum_congr rfl fun k _ => hexp k, sum_add_distrib, sum_add_distrib,
        sum_const, card_univ, ZMod.card P, nsmul_eq_mul, ← mul_sum, ← Complex.re_sum, ← sum_mul,
        hg_sum, zero_mul, Complex.zero_re, mul_zero, add_zero]
    linarith [mul_nonneg hP0.le (sq_nonneg ‖μ‖)]
  -- Combine with `‖progAvg - μ‖² = K⁻² ‖∑ g‖²` and `K (P - K) / (K² (P - 1)) ≤ 1 / K`!
  have hnorm_cent : ∀ a b, ‖progAvg P K f a b - μ‖ ^ 2 =
      ((K : ℝ) ^ 2)⁻¹ * ‖∑ l ∈ range K, g (a * (l : ZMod P) + b)‖ ^ 2 := fun a b => by
    rw [hcent a b, norm_mul, norm_inv, Complex.norm_natCast, mul_pow, inv_pow]
  simp_rw [show ∀ a b, ‖progAvg P K f a b - popMean P f‖ ^ 2 =
      ((K : ℝ) ^ 2)⁻¹ * ‖∑ l ∈ range K, g (a * (l : ZMod P) + b)‖ ^ 2 from hnorm_cent]
  simp_rw [← mul_sum]
  rw [hsum_all]
  have hcoeff_le : (((P - 1) * P : ℕ) : ℝ)⁻¹ * (((K : ℝ) ^ 2)⁻¹ *
      ((K : ℝ) * ((P - 1 : ℕ) : ℝ) - (K : ℝ) * ((K : ℝ) - 1))) ≤ (((K * P : ℕ) : ℝ))⁻¹ := by
    have hK_le : (K : ℝ) ≤ P := by exact_mod_cast hKP
    have hPm1_cast : ((P - 1 : ℕ) : ℝ) = (P : ℝ) - 1 := by simpa using Nat.cast_sub (show 1 ≤ P by omega)
    have hnn : 0 ≤ (K : ℝ) - 1 := by
      have : (1 : ℝ) ≤ K := by exact_mod_cast hK1
      linarith
    rw [Nat.cast_mul, Nat.cast_mul, hPm1_cast]
    have hPm1_pos : (0 : ℝ) < (P : ℝ) - 1 := by linarith [hPm1, hPm1_cast]
    have h1 : (K : ℝ) * ((P : ℝ) - 1) - (K : ℝ) * ((K : ℝ) - 1) ≤ (K : ℝ) * ((P : ℝ) - 1) := by nlinarith
    calc (((P : ℝ) - 1) * (P : ℝ))⁻¹ * (((K : ℝ) ^ 2)⁻¹ * ((K : ℝ) * ((P : ℝ) - 1) - (K : ℝ) * ((K : ℝ) - 1)))
        ≤ (((P : ℝ) - 1) * (P : ℝ))⁻¹ * (((K : ℝ) ^ 2)⁻¹ * ((K : ℝ) * ((P : ℝ) - 1))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 (by positivity)) (by positivity)
      _ = ((K : ℝ) * (P : ℝ))⁻¹ := by
          field_simp [hPm1_pos.ne', hP0.ne', hK0.ne']
  have hg_nn : 0 ≤ ∑ k : ZMod P, ‖g k‖ ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  have hf_nn : 0 ≤ ∑ k : ZMod P, ‖f k‖ ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  calc (((P - 1) * P : ℕ) : ℝ)⁻¹ * (((K : ℝ) ^ 2)⁻¹ *
          (((K : ℝ) * ((P - 1 : ℕ) : ℝ) - (K : ℝ) * ((K : ℝ) - 1)) * ∑ k : ZMod P, ‖g k‖ ^ 2))
      = ((((P - 1) * P : ℕ) : ℝ)⁻¹ * (((K : ℝ) ^ 2)⁻¹ *
          ((K : ℝ) * ((P - 1 : ℕ) : ℝ) - (K : ℝ) * ((K : ℝ) - 1)))) * ∑ k : ZMod P, ‖g k‖ ^ 2 := by ring
    _ ≤ (((K * P : ℕ) : ℝ))⁻¹ * ∑ k : ZMod P, ‖g k‖ ^ 2 := mul_le_mul_of_nonneg_right hcoeff_le hg_nn
    _ ≤ (((K * P : ℕ) : ℝ))⁻¹ * ∑ k : ZMod P, ‖f k‖ ^ 2 := mul_le_mul_of_nonneg_left hvar_le (by positivity)

/-! ## 2. Class Parameters `WBase`, `DClass`, `KClass`, and Expected Variance Decay -/

/-- Base window width `W = 2^{⌊TR3 * n⌋}` (`TR3 = 4823794 / 10000000`). -/
def WBase (n : ℕ) : ℕ := 2 ^ (4823794 * n / 10000000)

/-- Number of doubling classes `D = ⌈log₂(P / W)⌉`: `P ≤ W · 2^D`, and `W · 2^(D - 1) < P` if `D > 0`. -/
def DClass (n P : ℕ) : ℕ :=
  if P ≤ WBase n then 0 else Nat.log2 ((P - 1) / WBase n) + 1

/-- Progression length in class `j`: `K_j = min(P, W · 2^j)`. -/
def KClass (n P j : ℕ) : ℕ := min P (WBase n * 2 ^ j)

theorem WBase_pos (n : ℕ) : 0 < WBase n := by unfold WBase; positivity

theorem P_le_WBase_mul_two_pow_DClass (n P : ℕ) : P ≤ WBase n * 2 ^ DClass n P := by
  unfold DClass
  by_cases h : P ≤ WBase n
  · simp [h]
  · simp only [h, ↓reduceIte]
    have hW := WBase_pos n
    have hlt : (P - 1) / WBase n < 2 ^ (Nat.log2 ((P - 1) / WBase n) + 1) := by
      by_cases h0 : (P - 1) / WBase n = 0
      · rw [h0]; simp
      · exact Nat.lt_log2_self
    have hdm := Nat.div_add_mod (P - 1) (WBase n)
    have hml := Nat.mod_lt (P - 1) hW
    have hmul : WBase n * ((P - 1) / WBase n + 1) ≤ WBase n * 2 ^ (Nat.log2 ((P - 1) / WBase n) + 1) :=
      Nat.mul_le_mul_left _ hlt
    rw [Nat.mul_add, mul_one] at hmul
    omega

theorem WBase_mul_two_pow_DClass_sub_one_lt {n P : ℕ} (hD : 0 < DClass n P) :
    WBase n * 2 ^ (DClass n P - 1) < P := by
  unfold DClass at hD ⊢
  by_cases h : P ≤ WBase n
  · simp [h] at hD
  · simp only [h, ↓reduceIte, Nat.add_sub_cancel]
    have hW := WBase_pos n
    have hq_pos : 0 < (P - 1) / WBase n := Nat.div_pos (by omega) hW
    have hle := Nat.log2_self_le (Nat.ne_of_gt hq_pos)
    have hmul := (Nat.mul_le_mul_left (WBase n) hle).trans (Nat.mul_div_le (P - 1) (WBase n))
    omega

theorem KClass_eq_WBase_mul_of_lt {n P j : ℕ} (hj : j < DClass n P) :
    KClass n P j = WBase n * 2 ^ j := by
  unfold KClass
  have hD : 0 < DClass n P := by omega
  have hlt := WBase_mul_two_pow_DClass_sub_one_lt hD
  have hpow : 2 ^ j ≤ 2 ^ (DClass n P - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hle : WBase n * 2 ^ j ≤ WBase n * 2 ^ (DClass n P - 1) := Nat.mul_le_mul_left _ hpow
  exact min_eq_right (by omega)

theorem KClass_eq_P_at_DClass (n P : ℕ) : KClass n P (DClass n P) = P :=
  min_eq_left (P_le_WBase_mul_two_pow_DClass n P)

/-- Prime bit-width parameter `L0R3 n = ⌊ηR3 * n⌋ + 1`. -/
def L0R3 (n : ℕ) : ℕ := 52325745 * n / 100000000 + 1

/-- Eventually, for every `P ≤ 2^(L0R3 n + 2 * (Nat.log2 n + 4))`, `DClass n P ≤ βR3 * n`. -/
theorem DClass_le_beta_eventually :
    ∀ᶠ n : ℕ in atTop, ∀ P : ℕ, P ≤ 2 ^ (L0R3 n + 2 * (Nat.log2 n + 4)) →
      (DClass n P : ℝ) ≤ βR3 * (n : ℝ) := by
  have hlog : Tendsto (fun n : ℕ => ((2 * (Nat.log2 n + 4) + 3 : ℕ) : ℝ) / (n : ℝ)) atTop (𝓝 0) := by
    have hsub : Tendsto (fun n : ℕ => (3 * Real.logb 2 (n : ℝ) + 14) / (n : ℝ)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun n : ℕ => Real.log (n : ℝ) / (n : ℝ)) atTop (𝓝 0) := by
        simpa [Function.comp_def] using (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp tendsto_natCast_atTop_atTop
      have h2 : Tendsto (fun n : ℕ => (14 : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
      have heq : (fun n : ℕ => (3 * Real.logb 2 (n : ℝ) + 14) / (n : ℝ)) =
          (fun n : ℕ => (3 / Real.log 2) * (Real.log (n : ℝ) / (n : ℝ)) + 14 / (n : ℝ)) := by
        funext n; unfold Real.logb; ring
      rw [heq]; simpa using (h1.const_mul (3 / Real.log 2)).add h2
    refine squeeze_zero' ?_ ?_ hsub
    · filter_upwards with n; positivity
    · filter_upwards [eventually_ge_atTop 2] with n hn
      refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg n)
      have hlg : (Nat.log2 n : ℝ) ≤ Real.logb 2 (n : ℝ) := by
        have h1 : (2 : ℝ) ^ (Nat.log2 n) ≤ (n : ℝ) := by exact_mod_cast Nat.log2_self_le (by omega)
        have h2 := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity) h1
        simpa [Real.logb_pow, Real.logb_self_eq_one (b := 2) (by norm_num)] using h2
      push_cast; linarith
  filter_upwards [eventually_ge_atTop 2, (tendsto_order.mp hlog).2 (1 / 1000) (by norm_num)] with n hn hlt
  intro P hP
  have hnR : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  by_cases hD0 : DClass n P = 0
  · rw [hD0, Nat.cast_zero]; unfold βR3; positivity
  have hltP := WBase_mul_two_pow_DClass_sub_one_lt (by omega : 0 < DClass n P)
  have hpow_lt : 2 ^ (4823794 * n / 10000000 + (DClass n P - 1)) < 2 ^ (L0R3 n + 2 * (Nat.log2 n + 4)) := by
    rw [pow_add]; exact lt_of_lt_of_le hltP hP
  have hexp_lt : 4823794 * n / 10000000 + (DClass n P - 1) < L0R3 n + 2 * (Nat.log2 n + 4) :=
    (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp hpow_lt
  have hD_nat : DClass n P ≤ (L0R3 n - 4823794 * n / 10000000) + 2 * (Nat.log2 n + 4) := by omega
  have hL0_le : (L0R3 n : ℝ) ≤ ηR3 * (n : ℝ) + 1 := by
    unfold L0R3 ηR3
    have h1 : (52325745 * n / 100000000 : ℕ) * 100000000 ≤ 52325745 * n := Nat.div_mul_le_self _ _
    have h1R : ((52325745 * n / 100000000 : ℕ) : ℝ) * 100000000 ≤ 52325745 * (n : ℝ) := by exact_mod_cast h1
    push_cast; linarith
  have hT_ge : TR3 * (n : ℝ) - 1 ≤ ((4823794 * n / 10000000 : ℕ) : ℝ) := by
    unfold TR3
    have hdm := Nat.div_add_mod (4823794 * n) 10000000
    have hml := Nat.mod_lt (4823794 * n) (by norm_num : 0 < 10000000)
    have h1R : 10000000 * ((4823794 * n / 10000000 : ℕ) : ℝ) + ((4823794 * n % 10000000 : ℕ) : ℝ) =
        4823794 * (n : ℝ) := by exact_mod_cast hdm
    have h2R : ((4823794 * n % 10000000 : ℕ) : ℝ) < 10000000 := by exact_mod_cast hml
    linarith
  have hD_leR : (DClass n P : ℝ) ≤ (ηR3 - TR3) * (n : ℝ) + ((2 * (Nat.log2 n + 4) + 3 : ℕ) : ℝ) := by
    have h1 : (DClass n P : ℝ) + ((4823794 * n / 10000000 : ℕ) : ℝ) ≤
        (L0R3 n : ℝ) + ((2 * (Nat.log2 n + 4) : ℕ) : ℝ) + 1 := by
      have : DClass n P + 4823794 * n / 10000000 ≤ L0R3 n + 2 * (Nat.log2 n + 4) + 1 := by omega
      exact_mod_cast this
    push_cast at h1 ⊢; linarith
  have hlog_bd : ((2 * (Nat.log2 n + 4) + 3 : ℕ) : ℝ) < (1 / 1000 : ℝ) * (n : ℝ) :=
    (div_lt_iff₀ hnR).mp hlt
  have hgap : ηR3 - TR3 + 1 / 1000 ≤ βR3 := by unfold ηR3 TR3 βR3; norm_num
  nlinarith

/-- **Expected Progression Variance Decay (`class_var_eventually`)**:
Eventually, for every prime `P ∈ (2^{L0R3 n}, 2^{L0R3 n + 2(log₂ n + 4)}]`, every `(w, t)`,
every deterministic class map `cls φ k` obeying `cls φ k < D → 2^{λ(k, φ)} < 2^{cls φ k + 2}`,
and every `j < DClass n P`:
`E_φ[(1 / (K_j P)) ∑_{k : cls φ k = j} ‖J(k, φ)‖²] ≤ 2^{-2e-6 n}`! -/
theorem class_var_eventually :
    ∀ᶠ n : ℕ in atTop,
      ∀ (P : ℕ) [NeZero P], P.Prime →
        2 ^ L0R3 n < P → P ≤ 2 ^ (L0R3 n + 2 * (Nat.log2 n + 4)) →
      ∀ (w : Fin n → ℤ) (t : ℤ) (cls : (Fin n → ZMod (Qmod n)) → ZMod P → ℕ),
        (∀ φ k, cls φ k < DClass n P → (2 : ℝ) ^ (lamVal n P w k.val φ) < (2 : ℝ) ^ (cls φ k + 2)) →
      ∀ j < DClass n P,
        (1 / (Qmod n : ℝ) ^ n) * ∑ φ : Fin n → ZMod (Qmod n),
          (((KClass n P j * P : ℕ) : ℝ))⁻¹ *
            ∑ k : ZMod P, (if cls φ k = j then ‖Jval n P w t k.val φ‖ ^ 2 else 0) ≤
          (2 : ℝ) ^ (-(2 / 1000000 : ℝ) * (n : ℝ)) := by
  -- Show `(1 + ε_n)^{2γ n} * (1 + (2π/Q)^α / I(α))^n * 2^{2γ + 2 + 2γ(log₂ n + 5)} ≤ 2^{1e-6 n}` eventually!
  have hsubexp : ∀ᶠ n : ℕ in atTop,
      (1 + epsR n) ^ (2 * γR3 * (n : ℝ)) *
        (1 + (2 * π / (Qmod n : ℝ)) ^ αR3 / IA αR3) ^ n *
        (2 : ℝ) ^ (2 * γR3 + 2 + γR3 * (2 * ((Nat.log2 n + 4 : ℕ) : ℝ) + 2)) ≤
      (2 : ℝ) ^ ((1 / 1000000 : ℝ) * (n : ℝ)) := by
    -- Take `log` of LHS and divide by `n`: every term → 0!
    have hlog_lhs : Tendsto (fun n : ℕ =>
        (2 * γR3 * Real.log (1 + epsR n)) +
        Real.log (1 + (2 * π / (Qmod n : ℝ)) ^ αR3 / IA αR3) +
        (2 * γR3 + 2 + γR3 * (2 * ((Nat.log2 n + 4 : ℕ) : ℝ) + 2)) * Real.log 2 / (n : ℝ))
        atTop (𝓝 0) := by
      have ht1 : Tendsto (fun n : ℕ => 2 * γR3 * Real.log (1 + epsR n)) atTop (𝓝 0) := by
        have h1 : Tendsto (fun n : ℕ => Real.log (1 + epsR n)) atTop (𝓝 (Real.log 1)) :=
          (Real.continuousAt_log one_ne_zero).tendsto.comp (by simpa using tendsto_const_nhds.add tendsto_epsR)
        rw [Real.log_one] at h1
        simpa using h1.const_mul (2 * γR3)
      have ht2 : Tendsto (fun n : ℕ => Real.log (1 + (2 * π / (Qmod n : ℝ)) ^ αR3 / IA αR3)) atTop (𝓝 0) := by
        have hQ_inf : Tendsto (fun n : ℕ => (Qmod n : ℝ)) atTop atTop := by
          refine tendsto_atTop_mono (fun n => ?_) tendsto_natCast_atTop_atTop
          have h1 : n ≤ 2 ^ (Nat.log2 n + 1) := (Nat.lt_log2_self).le
          have h2 : 2 ^ (Nat.log2 n + 1) ≤ Qmod n := by
            unfold Qmod; exact Nat.pow_le_pow_right (by norm_num) (by omega)
          exact_mod_cast h1.trans h2
        have hdiv0 : Tendsto (fun n : ℕ => 2 * π / (Qmod n : ℝ)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop hQ_inf
        have hpow0 : Tendsto (fun n : ℕ => (2 * π / (Qmod n : ℝ)) ^ αR3) atTop (𝓝 0) := by
          have hα : 0 < αR3 := by unfold αR3; norm_num
          simpa [Function.comp_def, Real.zero_rpow hα.ne'] using (Real.continuous_rpow_const hα.le).continuousAt.tendsto.comp hdiv0
        have hterm0 : Tendsto (fun n : ℕ => 1 + (2 * π / (Qmod n : ℝ)) ^ αR3 / IA αR3) atTop (𝓝 1) := by
          simpa using tendsto_const_nhds.add (hpow0.div_const (IA αR3))
        simpa [Function.comp_def, Real.log_one] using (Real.continuousAt_log one_ne_zero).tendsto.comp hterm0
      have ht3 : Tendsto (fun n : ℕ =>
          (2 * γR3 + 2 + γR3 * (2 * ((Nat.log2 n + 4 : ℕ) : ℝ) + 2)) * Real.log 2 / (n : ℝ)) atTop (𝓝 0) := by
        have h1 : Tendsto (fun n : ℕ => Real.log (n : ℝ) / (n : ℝ)) atTop (𝓝 0) := by
          simpa [Function.comp_def] using (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp tendsto_natCast_atTop_atTop
        have h2 : Tendsto (fun n : ℕ => (1 : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
        have hdom : Tendsto (fun n : ℕ => (2 * γR3) * (Real.log (n : ℝ) / (n : ℝ)) +
            (2 * γR3 + 2 + 10 * γR3) * Real.log 2 * ((1 : ℝ) / (n : ℝ))) atTop (𝓝 0) := by
          simpa using (h1.const_mul (2 * γR3)).add (h2.const_mul ((2 * γR3 + 2 + 10 * γR3) * Real.log 2))
        refine squeeze_zero' ?_ ?_ hdom
        · filter_upwards with n; unfold γR3; positivity
        · filter_upwards [eventually_ge_atTop 2] with n hn
          have hnR : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
          have hlg : (Nat.log2 n : ℝ) * Real.log 2 ≤ Real.log (n : ℝ) := by
            have h1' : (2 : ℝ) ^ (Nat.log2 n) ≤ (n : ℝ) := by exact_mod_cast Nat.log2_self_le (by omega)
            have h2' := Real.log_le_log (by positivity) h1'
            rwa [Real.log_pow] at h2'
          have hγ0 : 0 < γR3 := by unfold γR3; norm_num
          rw [mul_div_assoc', mul_div_assoc', ← add_div]
          refine div_le_div_of_nonneg_right ?_ hnR.le
          push_cast; nlinarith [Real.log_pos (by norm_num : (1 : ℝ) < 2)]
      simpa using (ht1.add ht2).add ht3
    filter_upwards [eventually_ge_atTop 1, (tendsto_order.mp hlog_lhs).2 ((1 / 1000000 : ℝ) * Real.log 2) (by positivity)]
      with n hn hlt
    have hnR : (0 : ℝ) < n := by exact_mod_cast hn
    have hlog_le : Real.log ((1 + epsR n) ^ (2 * γR3 * (n : ℝ)) *
        (1 + (2 * π / (Qmod n : ℝ)) ^ αR3 / IA αR3) ^ n *
        (2 : ℝ) ^ (2 * γR3 + 2 + γR3 * (2 * ((Nat.log2 n + 4 : ℕ) : ℝ) + 2))) ≤
        Real.log ((2 : ℝ) ^ ((1 / 1000000 : ℝ) * (n : ℝ))) := by
      have hp1 : 0 < 1 + epsR n := by linarith [epsR_pos n]
      have hp2 : 0 < 1 + (2 * π / (Qmod n : ℝ)) ^ αR3 / IA αR3 := by
        have hα : 0 < αR3 := by unfold αR3; norm_num
        have hI := IA_pos hα
        positivity
      rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
        Real.log_rpow hp1, Real.log_pow, Real.log_rpow (by norm_num), Real.log_rpow (by norm_num)]
      have hmul := mul_le_mul_of_nonneg_right hlt.le hnR.le
      rw [add_mul, add_mul, div_mul_cancel₀ _ hnR.ne'] at hmul
      linarith
    exact (Real.log_le_log_iff (by
      have hp1 : 0 < 1 + epsR n := by linarith [epsR_pos n]
      have hI := IA_pos (show 0 < αR3 by unfold αR3; norm_num)
      positivity) (by positivity)).mp hlog_le
  filter_upwards [eventually_ge_atTop 2, tail_rHs_le_epsR_eventually, hsubexp] with n hn htail hsub
  intro P _ hP hPlo hPhi w t cls hcls j hj
  have hn1 : 1 ≤ n := by omega
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn1
  have hP0 : (0 : ℝ) < P := by exact_mod_cast hP.pos
  have hγ0 : 0 < γR3 := by unfold γR3; norm_num
  have hKj : KClass n P j = WBase n * 2 ^ j := KClass_eq_WBase_mul_of_lt hj
  -- Swap sums over `φ` and `k : ZMod P`:
  have hswap : (1 / (Qmod n : ℝ) ^ n) * ∑ φ : Fin n → ZMod (Qmod n),
        (((KClass n P j * P : ℕ) : ℝ))⁻¹ *
          ∑ k : ZMod P, (if cls φ k = j then ‖Jval n P w t k.val φ‖ ^ 2 else 0) =
      (((KClass n P j * P : ℕ) : ℝ))⁻¹ * ∑ k : ZMod P,
        ((1 / (Qmod n : ℝ) ^ n) * ∑ φ : Fin n → ZMod (Qmod n),
          if cls φ k = j then ‖Jval n P w t k.val φ‖ ^ 2 else 0) := by
    calc (1 / (Qmod n : ℝ) ^ n) * ∑ φ : Fin n → ZMod (Qmod n),
            (((KClass n P j * P : ℕ) : ℝ))⁻¹ *
              ∑ k : ZMod P, (if cls φ k = j then ‖Jval n P w t k.val φ‖ ^ 2 else 0)
        = (1 / (Qmod n : ℝ) ^ n) * ((((KClass n P j * P : ℕ) : ℝ))⁻¹ *
            ∑ φ : Fin n → ZMod (Qmod n), ∑ k : ZMod P,
              (if cls φ k = j then ‖Jval n P w t k.val φ‖ ^ 2 else 0)) := by rw [← mul_sum]
      _ = (((KClass n P j * P : ℕ) : ℝ))⁻¹ * ((1 / (Qmod n : ℝ) ^ n) *
            ∑ k : ZMod P, ∑ φ : Fin n → ZMod (Qmod n),
              (if cls φ k = j then ‖Jval n P w t k.val φ‖ ^ 2 else 0)) := by rw [sum_comm]; ring
      _ = _ := by congr 1; rw [mul_sum]
  rw [hswap]
  -- Pointwise on `cls φ k = j < D`: `1 ≤ 2^{γ(j + 2)} · 2^{-γ lamVal}`!
  have hper_k : ∀ k : ZMod P,
      (1 / (Qmod n : ℝ) ^ n) * ∑ φ : Fin n → ZMod (Qmod n),
        (if cls φ k = j then ‖Jval n P w t k.val φ‖ ^ 2 else 0) ≤
      (2 : ℝ) ^ (γR3 * ((j : ℝ) + 2)) *
        ((1 + epsR n) ^ (2 * γR3) * (IA αR3) ^ (1 + γR3) *
          (1 + (2 * π / (Qmod n : ℝ)) ^ αR3 / IA αR3)) ^ n := by
    intro k
    have hpt : ∀ φ : Fin n → ZMod (Qmod n),
        (if cls φ k = j then ‖Jval n P w t k.val φ‖ ^ 2 else 0) ≤
        (2 : ℝ) ^ (γR3 * ((j : ℝ) + 2)) * (‖Jval n P w t k.val φ‖ ^ 2 * (2 : ℝ) ^ (-(γR3 * lamVal n P w k.val φ))) := by
      intro φ
      by_cases hcj : cls φ k = j
      · simp only [hcj, ↓reduceIte]
        have hlt := hcls φ k (by rw [hcj]; exact hj)
        rw [hcj] at hlt
        have hpow : (2 : ℝ) ^ (γR3 * lamVal n P w k.val φ) ≤ (2 : ℝ) ^ (γR3 * ((j : ℝ) + 2)) := by
          have h1 := Real.rpow_le_rpow (by positivity) hlt.le hγ0.le
          rw [← Real.rpow_mul (by norm_num), ← Real.rpow_natCast (2 : ℝ), ← Real.rpow_mul (by norm_num)] at h1
          simpa [mul_comm, Nat.cast_add] using h1
        have hmul : (1 : ℝ) ≤ (2 : ℝ) ^ (γR3 * ((j : ℝ) + 2)) * (2 : ℝ) ^ (-(γR3 * lamVal n P w k.val φ)) := by
          rw [Real.rpow_neg (by norm_num), ← div_eq_mul_inv, one_le_div (by positivity)]
          exact hpow
        have h2 := mul_le_mul_of_nonneg_left hmul (sq_nonneg ‖Jval n P w t k.val φ‖)
        linarith [show ‖Jval n P w t k.val φ‖ ^ 2 * ((2 : ℝ) ^ (γR3 * ((j : ℝ) + 2)) * (2 : ℝ) ^ (-(γR3 * lamVal n P w k.val φ))) =
          (2 : ℝ) ^ (γR3 * ((j : ℝ) + 2)) * (‖Jval n P w t k.val φ‖ ^ 2 * (2 : ℝ) ^ (-(γR3 * lamVal n P w k.val φ))) by ring]
      · simp only [hcj, ↓reduceIte]; positivity
    have havg := avg_J_sq_mul_two_neg_gamma_lam (P := P) htail w t k.val
    have havg_rw : ((1 + epsR n) ^ (2 * γR3) * (IA αR3) ^ γR3 * (IA αR3 + (2 * π / (Qmod n : ℝ)) ^ αR3)) ^ n =
        ((1 + epsR n) ^ (2 * γR3) * (IA αR3) ^ (1 + γR3) *
          (1 + (2 * π / (Qmod n : ℝ)) ^ αR3 / IA αR3)) ^ n := by
      congr 1
      have hI : 0 < IA αR3 := IA_pos (by unfold αR3; norm_num)
      have h1g : (IA αR3) ^ (1 + γR3) = IA αR3 * (IA αR3) ^ γR3 := by
        rw [Real.rpow_add hI, Real.rpow_one]
      rw [h1g]; field_simp [hI.ne']
    rw [havg_rw] at havg
    have hneg_eq : ∀ φ : Fin n → ZMod (Qmod n),
        -(γR3 * lamVal n P w k.val φ) = -γR3 * lamVal n P w k.val φ := fun _ => by ring
    simp_rw [hneg_eq] at hpt
    calc (1 / (Qmod n : ℝ) ^ n) * ∑ φ, (if cls φ k = j then ‖Jval n P w t k.val φ‖ ^ 2 else 0)
        ≤ (1 / (Qmod n : ℝ) ^ n) * ∑ φ, ((2 : ℝ) ^ (γR3 * ((j : ℝ) + 2)) *
            (‖Jval n P w t k.val φ‖ ^ 2 * (2 : ℝ) ^ (-γR3 * lamVal n P w k.val φ))) :=
          mul_le_mul_of_nonneg_left (sum_le_sum fun φ _ => hpt φ) (by positivity)
      _ = (2 : ℝ) ^ (γR3 * ((j : ℝ) + 2)) *
            ((1 / (Qmod n : ℝ) ^ n) * ∑ φ, ‖Jval n P w t k.val φ‖ ^ 2 * (2 : ℝ) ^ (-γR3 * lamVal n P w k.val φ)) := by
          rw [← mul_sum]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left havg (by positivity)
  -- Sum over `P` terms, cancel `P`, divide by `K_j = W * 2^j`, and use `γ ≥ 1` (`2^{(γ - 1) j} ≤ 2^{(γ - 1) (D - 1)}`)!
  have hsum_bd : (((KClass n P j * P : ℕ) : ℝ))⁻¹ * ∑ k : ZMod P,
        ((1 / (Qmod n : ℝ) ^ n) * ∑ φ : Fin n → ZMod (Qmod n),
          if cls φ k = j then ‖Jval n P w t k.val φ‖ ^ 2 else 0) ≤
      (2 : ℝ) ^ (γR3 * ((j : ℝ) + 2)) / ((WBase n : ℝ) * (2 : ℝ) ^ j) *
        ((1 + epsR n) ^ (2 * γR3) * (IA αR3) ^ (1 + γR3) *
          (1 + (2 * π / (Qmod n : ℝ)) ^ αR3 / IA αR3)) ^ n := by
    have h1 := sum_le_sum fun k (_ : k ∈ (univ : Finset (ZMod P))) => hper_k k
    rw [sum_const, card_univ, ZMod.card P, nsmul_eq_mul] at h1
    have hmul := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ (((KClass n P j * P : ℕ) : ℝ))⁻¹)
    refine hmul.trans (le_of_eq ?_)
    rw [hKj, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    have hW_ne : (WBase n : ℝ) ≠ 0 := by exact_mod_cast (WBase_pos n).ne'
    have h2j_ne : (2 : ℝ) ^ j ≠ 0 := by positivity
    field_simp [hP0.ne', hW_ne, h2j_ne]
  -- Bound `2^{γ (j + 2)} / (W * 2^j)` using `W * 2^j < P ≤ 2^{L0R3 n + 2(log₂ n + 4)}`:
  have hfrac_bd : (2 : ℝ) ^ (γR3 * ((j : ℝ) + 2)) / ((WBase n : ℝ) * (2 : ℝ) ^ j) ≤
      (2 : ℝ) ^ ((-(ηR3) + γR3 * (ηR3 - TR3)) * (n : ℝ)) *
        (2 : ℝ) ^ (2 * γR3 + 2 + γR3 * (2 * ((Nat.log2 n + 4 : ℕ) : ℝ) + 2)) := by
    -- `W * 2^j < P` and `P > 2^{L0R3 n} ≥ 2^{ηR3 n}`:
    have hW2j_lt : WBase n * 2 ^ j < P := by
      have hD0 : 0 < DClass n P := by omega
      have h1 := WBase_mul_two_pow_DClass_sub_one_lt hD0
      have h2 : 2 ^ j ≤ 2 ^ (DClass n P - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      have h3 := Nat.mul_le_mul_left (WBase n) h2
      omega
    have hW_ge : (2 : ℝ) ^ (TR3 * (n : ℝ) - 1) ≤ (WBase n : ℝ) := by
      unfold WBase; rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast]
      refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
      unfold TR3
      have hdm := Nat.div_add_mod (4823794 * n) 10000000
      have hml := Nat.mod_lt (4823794 * n) (by norm_num : 0 < 10000000)
      have h1R : 10000000 * ((4823794 * n / 10000000 : ℕ) : ℝ) + ((4823794 * n % 10000000 : ℕ) : ℝ) =
          4823794 * (n : ℝ) := by exact_mod_cast hdm
      have h2R : ((4823794 * n % 10000000 : ℕ) : ℝ) < 10000000 := by exact_mod_cast hml
      linarith
    have hj_ub : (j : ℝ) ≤ (ηR3 - TR3) * (n : ℝ) + (2 * ((Nat.log2 n + 4 : ℕ) : ℝ) + 2) := by
      have hpow_lt : 2 ^ (4823794 * n / 10000000 + j) < 2 ^ (L0R3 n + 2 * (Nat.log2 n + 4)) := by
        rw [pow_add]; exact lt_of_lt_of_le hW2j_lt hPhi
      have hexp := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp hpow_lt
      have hL0_le : (L0R3 n : ℝ) ≤ ηR3 * (n : ℝ) + 1 := by
        unfold L0R3 ηR3
        have h1 : (52325745 * n / 100000000 : ℕ) * 100000000 ≤ 52325745 * n := Nat.div_mul_le_self _ _
        have h1R : ((52325745 * n / 100000000 : ℕ) : ℝ) * 100000000 ≤ 52325745 * (n : ℝ) := by exact_mod_cast h1
        push_cast; linarith
      have hT_ge : TR3 * (n : ℝ) - 1 ≤ ((4823794 * n / 10000000 : ℕ) : ℝ) := by
        unfold TR3
        have hdm := Nat.div_add_mod (4823794 * n) 10000000
        have hml := Nat.mod_lt (4823794 * n) (by norm_num : 0 < 10000000)
        have h1R : 10000000 * ((4823794 * n / 10000000 : ℕ) : ℝ) + ((4823794 * n % 10000000 : ℕ) : ℝ) =
            4823794 * (n : ℝ) := by exact_mod_cast hdm
        have h2R : ((4823794 * n % 10000000 : ℕ) : ℝ) < 10000000 := by exact_mod_cast hml
        linarith
      have hexpR : ((4823794 * n / 10000000 : ℕ) : ℝ) + (j : ℝ) ≤
          (L0R3 n : ℝ) + 2 * ((Nat.log2 n + 4 : ℕ) : ℝ) := by exact_mod_cast hexp.le
      linarith
    -- Notice `2^{γ (j + 2)} / (W * 2^j) = 2^{(γ - 1) j + 2γ} / W`!
    -- Even better: `(γ - 1) j - TR3 n = γ j - (TR3 n + j)` and wait: `W * 2^j` could be `< P`!
    -- Wait: check `γ * (η - T) - η` vs `(γ - 1) * (η - T) - T`!
    -- THEY ARE IDENTICAL! `γ(η - T) - η = (γ - 1)(η - T) - T`!!
    have hid : (γR3 - 1) * (ηR3 - TR3) - TR3 = -ηR3 + γR3 * (ηR3 - TR3) := by ring
    have hγ1 : 0 ≤ γR3 - 1 := by unfold γR3; norm_num
    have h1 : (2 : ℝ) ^ (γR3 * ((j : ℝ) + 2)) / ((WBase n : ℝ) * (2 : ℝ) ^ j) ≤
        (2 : ℝ) ^ (γR3 * ((j : ℝ) + 2)) / ((2 : ℝ) ^ (TR3 * (n : ℝ) - 1) * (2 : ℝ) ^ (j : ℝ)) := by
      rw [Real.rpow_natCast]
      exact div_le_div_of_nonneg_left (by positivity) (by positivity) (mul_le_mul_of_nonneg_right hW_ge (by positivity))
    refine h1.trans ?_
    rw [← Real.rpow_add (by norm_num), ← Real.rpow_sub (by norm_num), ← Real.rpow_add (by norm_num)]
    refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
    have hmul := mul_le_mul_of_nonneg_left hj_ub hγ1
    have hγ_le : (γR3 - 1) * (2 * ((Nat.log2 n + 4 : ℕ) : ℝ) + 2) ≤
        γR3 * (2 * ((Nat.log2 n + 4 : ℕ) : ℝ) + 2) := by
      nlinarith [show (0 : ℝ) ≤ 2 * ((Nat.log2 n + 4 : ℕ) : ℝ) + 2 by positivity]
    linarith [hid, hmul, hγ_le]
  -- Rewrite `(IA αR3)^{1 + γ}` as `2^{(1 + γ) C(α)}` and apply `cert_moment_neg`!
  have hIA_eq : ((IA αR3) ^ (1 + γR3)) ^ n = (2 : ℝ) ^ ((1 + γR3) * CA αR3 * (n : ℝ)) := by
    have hα : 0 < αR3 := by unfold αR3; norm_num
    have hIA : IA αR3 = (2 : ℝ) ^ (CA αR3) := by
      unfold CA; exact (Real.rpow_logb (by norm_num) (by norm_num) (IA_pos hα)).symm
    rw [hIA, ← Real.rpow_mul (by norm_num), ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    congr 1; ring
  have hpow_dist : ((1 + epsR n) ^ (2 * γR3) * (IA αR3) ^ (1 + γR3) *
        (1 + (2 * π / (Qmod n : ℝ)) ^ αR3 / IA αR3)) ^ n =
      (1 + epsR n) ^ (2 * γR3 * (n : ℝ)) *
      (2 : ℝ) ^ ((1 + γR3) * CA αR3 * (n : ℝ)) *
      (1 + (2 * π / (Qmod n : ℝ)) ^ αR3 / IA αR3) ^ n := by
    rw [mul_pow, mul_pow, hIA_eq, ← Real.rpow_natCast ((1 + epsR n) ^ _),
      ← Real.rpow_mul (by linarith [epsR_pos n])]
  refine hsum_bd.trans ?_
  rw [hpow_dist]
  have hfac_nn : 0 ≤ (1 + epsR n) ^ (2 * γR3 * (n : ℝ)) *
      (2 : ℝ) ^ ((1 + γR3) * CA αR3 * (n : ℝ)) *
      (1 + (2 * π / (Qmod n : ℝ)) ^ αR3 / IA αR3) ^ n := by
    have hI := IA_pos (show 0 < αR3 by unfold αR3; norm_num)
    have hp1 : 0 ≤ 1 + epsR n := by linarith [epsR_pos n]
    positivity
  have h1 := mul_le_mul_of_nonneg_right hfrac_bd hfac_nn
  refine h1.trans ?_
  have hrearr :
      ((2 : ℝ) ^ ((-(ηR3) + γR3 * (ηR3 - TR3)) * (n : ℝ)) *
        (2 : ℝ) ^ (2 * γR3 + 2 + γR3 * (2 * ((Nat.log2 n + 4 : ℕ) : ℝ) + 2))) *
      ((1 + epsR n) ^ (2 * γR3 * (n : ℝ)) *
        (2 : ℝ) ^ ((1 + γR3) * CA αR3 * (n : ℝ)) *
        (1 + (2 * π / (Qmod n : ℝ)) ^ αR3 / IA αR3) ^ n) =
      (2 : ℝ) ^ (((1 + γR3) * CA αR3 - ηR3 + γR3 * (ηR3 - TR3)) * (n : ℝ)) *
      ((1 + epsR n) ^ (2 * γR3 * (n : ℝ)) *
        (1 + (2 * π / (Qmod n : ℝ)) ^ αR3 / IA αR3) ^ n *
        (2 : ℝ) ^ (2 * γR3 + 2 + γR3 * (2 * ((Nat.log2 n + 4 : ℕ) : ℝ) + 2))) := by
    have hcomb : (2 : ℝ) ^ ((-(ηR3) + γR3 * (ηR3 - TR3)) * (n : ℝ)) *
        (2 : ℝ) ^ ((1 + γR3) * CA αR3 * (n : ℝ)) =
        (2 : ℝ) ^ (((1 + γR3) * CA αR3 - ηR3 + γR3 * (ηR3 - TR3)) * (n : ℝ)) := by
      rw [← Real.rpow_add (by norm_num)]; congr 1; ring
    rw [← hcomb]; ring
  rw [hrearr]
  have hcert := cert_moment_neg
  have hmain_pow : (2 : ℝ) ^ (((1 + γR3) * CA αR3 - ηR3 + γR3 * (ηR3 - TR3)) * (n : ℝ)) ≤
      (2 : ℝ) ^ (-(3 / 1000000 : ℝ) * (n : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by nlinarith)
  calc _ ≤ (2 : ℝ) ^ (-(3 / 1000000 : ℝ) * (n : ℝ)) * (2 : ℝ) ^ ((1 / 1000000 : ℝ) * (n : ℝ)) :=
        mul_le_mul hmain_pow hsub (by
          have hI := IA_pos (show 0 < αR3 by unfold αR3; norm_num)
          have hp1 : 0 ≤ 1 + epsR n := by linarith [epsR_pos n]
          positivity) (by positivity)
    _ = (2 : ℝ) ^ (-(2 / 1000000 : ℝ) * (n : ℝ)) := by
        rw [← Real.rpow_add (by norm_num)]; congr 1; ring

/-! ## 3. High-Class Signal Threshold (`lem31_sketch_threshold`) -/

/-- **Liu eq. (4) Threshold**: eventually in `n`, whenever `1 ≤ j ≤ βR3 * n` and
`2^{j - 1/4} ≤ 2^{lamVal(k, φ)}`, some `s ≤ ⌊dpR3 * n⌋` achieves
`|HsVal(k, φ, s)| ≥ √(2^j V_s) / (3 (n + 1))`, and hence any sketch `Htilde` within
`n^{-6} √V_s` satisfies `‖Htilde‖ ≥ √(2^j V_s) / (4 (n + 1))`! -/
theorem lem31_sketch_threshold :
    ∀ᶠ n : ℕ in atTop,
      ∀ (P : ℕ) (w : Fin n → ℤ) (k : ℕ) (φ : Fin n → ZMod (Qmod n)) (j : ℕ),
        (j : ℝ) ≤ βR3 * (n : ℝ) →
        (2 : ℝ) ^ ((j : ℝ) - 1 / 4) ≤ (2 : ℝ) ^ (lamVal n P w k φ) →
        ∃ s : ℕ, s ≤ Nat.floor (dpR3 * (n : ℝ)) ∧
          Real.sqrt ((2 : ℝ) ^ j * VsFun n s) / (3 * ((n + 1 : ℕ) : ℝ)) ≤ |HsVal n P w k φ s| ∧
          ∀ Htilde : ℂ, ‖Htilde - (HsVal n P w k φ s : ℂ)‖ ≤ (n : ℝ) ^ (-6 : ℤ) * Real.sqrt (VsFun n s) →
            Real.sqrt ((2 : ℝ) ^ j * VsFun n s) / (4 * ((n + 1 : ℕ) : ℝ)) ≤ ‖Htilde‖ := by
  filter_upwards [eventually_ge_atTop 10, tail_rHs_le_epsR_eventually, vFun_bounds_eventually, lem_coeff_proj]
    with n hn htail ⟨hvLo, _⟩ hproj
  intro P w k φ j hjβ hlam
  let b : Fin n → ℝ := fun i => cFun n (xAngle n P w k φ i)
  have hb : ∀ i, |b i| ≤ 1 / (1 + epsR n) := fun i => abs_cFun_le n _
  obtain ⟨s, hs_le_n, hs_dp, hbd⟩ := hproj b hb
  have hs_fl : s ≤ Nat.floor (dpR3 * (n : ℝ)) := Nat.le_floor hs_dp
  -- Identify `esym b s = HsVal` and `(∏ (1 + b i))^2 / ZFun^n = 2^{lamVal}`!
  have hes : esym b s = HsVal n P w k φ s := rfl
  have hlam_eq : (∏ i : Fin n, (1 + b i)) ^ 2 / (ZFun n) ^ n = (2 : ℝ) ^ (lamVal n P w k φ) := by
    unfold lamVal
    have hpos : ∀ i : Fin n, 0 < (fFun n (xAngle n P w k φ i)) ^ 2 / ZFun n := fun i =>
      div_pos (sq_pos_of_pos (fFun_pos htail _)) (ZFun_pos n)
    rw [Real.rpow_sum_of_pos (by norm_num)]
    have hfac : ∀ i : Fin n, (2 : ℝ) ^ Real.logb 2 ((fFun n (xAngle n P w k φ i)) ^ 2 / ZFun n) =
        (fFun n (xAngle n P w k φ i)) ^ 2 / ZFun n := fun i =>
      Real.rpow_logb (by norm_num) (by norm_num) (hpos i)
    rw [prod_congr rfl fun i _ => hfac i, Finset.prod_div_distrib, Finset.prod_pow,
      Finset.prod_const, card_univ, Fintype.card_fin]
    congr 1
  rw [hes, hlam_eq] at hbd
  have hmin_ge : (2 : ℝ) ^ ((j : ℝ) - 1 / 4) ≤ min ((2 : ℝ) ^ (lamVal n P w k φ)) ((2 : ℝ) ^ (βR3 * (n : ℝ))) :=
    le_min hlam (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith))
  have hVs_pos : 0 < VsFun n s := by
    unfold VsFun
    exact mul_pos (by exact_mod_cast Nat.choose_pos hs_le_n)
      (pow_pos (lt_trans (by unfold vLoR3; norm_num) hvLo) s)
  -- Take square roots: `(2^{j - 1/4} * V_s) / (4 (n+1)^2) ≤ HsVal^2`
  have hsq_ge : (2 : ℝ) ^ ((j : ℝ) - 1 / 4) * VsFun n s / (4 * ((n + 1 : ℕ) : ℝ) ^ 2) ≤ (HsVal n P w k φ s) ^ 2 := by
    have h1 := (div_le_div_of_nonneg_right hmin_ge (by positivity : (0 : ℝ) ≤ 4 * ((n + 1 : ℕ) : ℝ) ^ 2)).trans hbd
    have h2 := (le_div_iff₀ hVs_pos).mp h1
    linarith [show (2 : ℝ) ^ ((j : ℝ) - 1 / 4) / (4 * ((n + 1 : ℕ) : ℝ) ^ 2) * VsFun n s =
      (2 : ℝ) ^ ((j : ℝ) - 1 / 4) * VsFun n s / (4 * ((n + 1 : ℕ) : ℝ) ^ 2) by ring]
  -- `2^{-1/4} ≥ 4 / 9` (since `(4 / 9)^4 = 256 / 6561 < 1 / 2`!), so `(2^j V_s) / (9 (n+1)^2) ≤ HsVal^2`!
  have h2m14 : (4 / 9 : ℝ) ≤ (2 : ℝ) ^ (-(1 / 4 : ℝ)) := by
    have h4 : ((2 : ℝ) ^ (-(1 / 4 : ℝ))) ^ 4 = 1 / 2 := by
      rw [← Real.rpow_natCast ((2 : ℝ) ^ _), ← Real.rpow_mul (by norm_num)]; norm_num
    by_contra hlt; push Not at hlt
    have hpow := pow_lt_pow_left₀ hlt (by positivity) (by norm_num : 4 ≠ 0)
    rw [h4] at hpow; norm_num at hpow
  have hsq_ge9 : (2 : ℝ) ^ j * VsFun n s / (9 * ((n + 1 : ℕ) : ℝ) ^ 2) ≤ (HsVal n P w k φ s) ^ 2 := by
    have hpow_j : (2 : ℝ) ^ ((j : ℝ) - 1 / 4) = (2 : ℝ) ^ j * (2 : ℝ) ^ (-(1 / 4 : ℝ)) := by
      rw [sub_eq_add_neg, Real.rpow_add (by norm_num), Real.rpow_natCast]
    rw [hpow_j] at hsq_ge
    have h1 : (2 : ℝ) ^ j * VsFun n s / (9 * ((n + 1 : ℕ) : ℝ) ^ 2) ≤
        (2 : ℝ) ^ j * (2 : ℝ) ^ (-(1 / 4 : ℝ)) * VsFun n s / (4 * ((n + 1 : ℕ) : ℝ) ^ 2) := by
      have hmul := mul_le_mul_of_nonneg_left h2m14 (by positivity : 0 ≤ (2 : ℝ) ^ j * VsFun n s)
      have hdiv := div_le_div_of_nonneg_right hmul (by positivity : (0 : ℝ) ≤ 4 * ((n + 1 : ℕ) : ℝ) ^ 2)
      linarith [show (2 : ℝ) ^ j * VsFun n s * (4 / 9) / (4 * ((n + 1 : ℕ) : ℝ) ^ 2) =
        (2 : ℝ) ^ j * VsFun n s / (9 * ((n + 1 : ℕ) : ℝ) ^ 2) by ring,
        show (2 : ℝ) ^ j * VsFun n s * (2 : ℝ) ^ (-(1 / 4 : ℝ)) / (4 * ((n + 1 : ℕ) : ℝ) ^ 2) =
        (2 : ℝ) ^ j * (2 : ℝ) ^ (-(1 / 4 : ℝ)) * VsFun n s / (4 * ((n + 1 : ℕ) : ℝ) ^ 2) by ring]
    exact h1.trans hsq_ge
  have habs_ge : Real.sqrt ((2 : ℝ) ^ j * VsFun n s) / (3 * ((n + 1 : ℕ) : ℝ)) ≤ |HsVal n P w k φ s| := by
    have hsq : (Real.sqrt ((2 : ℝ) ^ j * VsFun n s) / (3 * ((n + 1 : ℕ) : ℝ))) ^ 2 ≤ |HsVal n P w k φ s| ^ 2 := by
      rw [div_pow, Real.sq_sqrt (by positivity), mul_pow, show (3 : ℝ) ^ 2 = 9 by norm_num, sq_abs]
      exact hsq_ge9
    exact le_of_sq_le_sq hsq (abs_nonneg _)
  refine ⟨s, hs_fl, habs_ge, ?_⟩
  intro Htilde herr
  have htri : |HsVal n P w k φ s| - ‖Htilde - (HsVal n P w k φ s : ℂ)‖ ≤ ‖Htilde‖ := by
    have h1 := norm_sub_norm_le (HsVal n P w k φ s : ℂ) Htilde
    rw [norm_sub_rev, Complex.norm_real, Real.norm_eq_abs] at h1
    linarith
  have h12 : (n : ℝ) ^ (-6 : ℤ) * Real.sqrt (VsFun n s) ≤
      Real.sqrt ((2 : ℝ) ^ j * VsFun n s) / (12 * ((n + 1 : ℕ) : ℝ)) := by
    have hsqrt_le : Real.sqrt (VsFun n s) ≤ Real.sqrt ((2 : ℝ) ^ j * VsFun n s) := by
      refine Real.sqrt_le_sqrt ?_
      have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ j := one_le_pow₀ (by norm_num)
      nlinarith
    have hn10 : (10 : ℝ) ≤ n := by exact_mod_cast hn
    have hpow_le : (n : ℝ) ^ (-6 : ℤ) ≤ 1 / (12 * ((n + 1 : ℕ) : ℝ)) := by
      rw [zpow_neg, show (n : ℝ) ^ (6 : ℤ) = (n : ℝ) ^ 6 by norm_num, one_div]
      refine inv_anti₀ (by positivity) ?_
      have : ((n + 1 : ℕ) : ℝ) ≤ 2 * (n : ℝ) := by push_cast; linarith
      have hsq : (100 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
      have : (100 : ℝ) * (n : ℝ) ≤ (n : ℝ) ^ 3 := by nlinarith
      have : (n : ℝ) ^ 3 ≤ (n : ℝ) ^ 6 := pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ n) (by norm_num)
      nlinarith
    calc (n : ℝ) ^ (-6 : ℤ) * Real.sqrt (VsFun n s)
        ≤ (1 / (12 * ((n + 1 : ℕ) : ℝ))) * Real.sqrt ((2 : ℝ) ^ j * VsFun n s) :=
          mul_le_mul hpow_le hsqrt_le (Real.sqrt_nonneg _) (by positivity)
      _ = Real.sqrt ((2 : ℝ) ^ j * VsFun n s) / (12 * ((n + 1 : ℕ) : ℝ)) := by ring
  have hdiff : Real.sqrt ((2 : ℝ) ^ j * VsFun n s) / (3 * ((n + 1 : ℕ) : ℝ)) -
      Real.sqrt ((2 : ℝ) ^ j * VsFun n s) / (12 * ((n + 1 : ℕ) : ℝ)) =
      Real.sqrt ((2 : ℝ) ^ j * VsFun n s) / (4 * ((n + 1 : ℕ) : ℝ)) := by
    field_simp [(show ((n + 1 : ℕ) : ℝ) ≠ 0 by positivity)]; ring
  linarith

/-! ## 4. Pure-mod-`P` Bucket Interference, `c₀`-Orthogonality, and 1-Divisor Prime Collision -/

/-- Exact pure-mod-`P` bucket sum at bucket `h` with shift `c₀ : ZMod P` and modulation `cr : ℕ`. -/
noncomputable def bucketSum (P K m : ℕ) (H : ℕ → ℂ) (c0 : ZMod P) (cr h : ℕ) : ℂ :=
  ∑ l ∈ (range K).filter (fun l => l % m = h), H l * cis1 ((((c0.val + cr) * l : ℕ) : ℝ) / (P : ℝ))

/-- Interference error in bucket `h = l₀ % m` (all terms `l' ≠ l₀` colliding with `l₀ mod m`). -/
noncomputable def bucketErr (P K m : ℕ) (H : ℕ → ℂ) (c0 : ZMod P) (cr l0 : ℕ) : ℂ :=
  ∑ l ∈ ((range K).filter (fun l => l % m = l0 % m)).erase l0,
    H l * cis1 ((((c0.val + cr) * l : ℕ) : ℝ) / (P : ℝ))

theorem bucketSum_eq_signal_add_err {P K m : ℕ} (H : ℕ → ℂ) (c0 : ZMod P) (cr : ℕ)
    {l0 : ℕ} (hl0 : l0 < K) :
    bucketSum P K m H c0 cr (l0 % m) =
      H l0 * cis1 ((((c0.val + cr) * l0 : ℕ) : ℝ) / (P : ℝ)) +
      bucketErr P K m H c0 cr l0 := by
  unfold bucketSum bucketErr
  have hmem : l0 ∈ (range K).filter (fun l => l % m = l0 % m) := mem_filter.mpr ⟨mem_range.mpr hl0, rfl⟩
  rw [← add_sum_erase _ _ hmem]

/-- Character orthogonality on `ZMod P`: for `0 ≤ l₁, l₂ < P` with `l₁ ≠ l₂`,
`∑_{c₀ : ZMod P} cis1 (c₀ (l₁ - l₂) / P) = 0`. -/
private lemma sum_cis1_zmod_diff_zero {P : ℕ} [NeZero P] {l1 l2 : ℕ}
    (hl1 : l1 < P) (hl2 : l2 < P) (hne : l1 ≠ l2) :
    ∑ c0 : ZMod P, cis1 ((c0.val : ℝ) * ((l1 : ℝ) - (l2 : ℝ)) / (P : ℝ)) = 0 := by
  have hP0 : (0 : ℝ) < P := by exact_mod_cast NeZero.pos P
  set ω : ℂ := cis1 (((l1 : ℝ) - (l2 : ℝ)) / (P : ℝ))
  have hω_ne1 : ω ≠ 1 := by
    intro h1
    have hnorm : ‖ω - 1‖ = 0 := by rw [h1, sub_self, norm_zero]
    have h4 := four_mul_cdist_le_norm_cis1_sub (((l1 : ℝ) - (l2 : ℝ)) / (P : ℝ)) 0
    simp only [sub_zero, show cis1 0 = 1 from by simpa using cis1_int 0] at h4
    have hcd0 : cdist (((l1 : ℝ) - (l2 : ℝ)) / (P : ℝ)) = 0 := le_antisymm (by linarith) (cdist_nonneg _)
    have hlt1 : |((l1 : ℝ) - (l2 : ℝ)) / (P : ℝ)| < 1 := by
      rw [abs_div, abs_of_pos hP0, div_lt_one hP0, abs_lt]
      have h1' : (l1 : ℝ) < P := by exact_mod_cast hl1
      have h2' : (l2 : ℝ) < P := by exact_mod_cast hl2
      constructor <;> linarith
    have hnz : ((l1 : ℝ) - (l2 : ℝ)) / (P : ℝ) ≠ 0 := by
      intro hz; have : (l1 : ℝ) = l2 := sub_eq_zero.mp ((div_eq_zero_iff.mp hz).resolve_right hP0.ne')
      exact hne (by exact_mod_cast this)
    unfold cdist at hcd0
    have heq_int : ((l1 : ℝ) - (l2 : ℝ)) / (P : ℝ) = (round (((l1 : ℝ) - (l2 : ℝ)) / (P : ℝ)) : ℝ) :=
      sub_eq_zero.mp (abs_eq_zero.mp hcd0)
    set k : ℤ := round (((l1 : ℝ) - (l2 : ℝ)) / (P : ℝ))
    rw [heq_int] at hlt1 hnz
    have hk0 : k = 0 := by
      by_contra hk
      have hge1 : (1 : ℝ) ≤ |(k : ℝ)| := by
        have h1' : (1 : ℤ) ≤ |k| := by rcases lt_or_gt_of_ne hk with h | h <;> [rw [abs_of_neg h]; rw [abs_of_pos h]] <;> omega
        have h2' : (1 : ℝ) ≤ ((|k| : ℤ) : ℝ) := by exact_mod_cast h1'
        simpa using h2'
      linarith
    exact hnz (by rw [hk0]; simp)
  have hsum_range : ∑ c0 : ZMod P, cis1 ((c0.val : ℝ) * ((l1 : ℝ) - (l2 : ℝ)) / (P : ℝ)) =
      ∑ j ∈ range P, ω ^ j := by
    let e : ZMod P ≃ Fin P :=
      { toFun := fun x => ⟨x.val, ZMod.val_lt x⟩
        invFun := fun i => (i.val : ZMod P)
        left_inv := fun x => ZMod.natCast_zmod_val x
        right_inv := fun i => Fin.ext (ZMod.val_natCast_of_lt i.isLt) }
    rw [Fintype.sum_equiv e _ (fun i : Fin P => ω ^ i.val) (fun x => by
      simp only [e, ω, Equiv.coe_fn_mk]; unfold cis1; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring),
      Fin.sum_univ_eq_sum_range]
  rw [hsum_range]
  have hgeom : (ω - 1) * ∑ j ∈ range P, ω ^ j = ω ^ P - 1 := by
    rw [mul_comm]; exact geom_sum_mul ω P
  have hωP : ω ^ P = 1 := by
    dsimp only [ω]; unfold cis1; rw [← Complex.exp_nat_mul]
    have hPne : (P : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne P
    have heq : (P : ℂ) * (2 * π * I * ((((l1 : ℝ) - (l2 : ℝ)) / (P : ℝ) : ℝ) : ℂ)) =
        2 * π * I * (((((l1 : ℤ) - (l2 : ℤ) : ℤ) : ℝ)) : ℂ) := by
      push_cast; field_simp [hPne]
    rw [heq]; exact cis1_int ((l1 : ℤ) - (l2 : ℤ))
  rw [hωP, sub_self] at hgeom
  exact (mul_eq_zero.mp hgeom).resolve_left (sub_ne_zero.mpr hω_ne1)

/-- **Exact `c₀`-Orthogonality**: averaging `‖bucketErr‖²` over uniform `c₀ : ZMod P` kills
ALL cross terms whenever `K ≤ P`! -/
theorem avg_c0_bucketErr_sq {P K m : ℕ} [NeZero P] (hKP : K ≤ P) (H : ℕ → ℂ) (cr l0 : ℕ) :
    ((P : ℝ))⁻¹ * ∑ c0 : ZMod P, ‖bucketErr P K m H c0 cr l0‖ ^ 2 =
      ∑ l ∈ ((range K).filter (fun l => l % m = l0 % m)).erase l0, ‖H l‖ ^ 2 := by
  have hP0 : (0 : ℝ) < P := by exact_mod_cast NeZero.pos P
  set S := ((range K).filter (fun l => l % m = l0 % m)).erase l0
  have hexp : ∀ c0 : ZMod P, ‖bucketErr P K m H c0 cr l0‖ ^ 2 =
      ∑ l1 ∈ S, ∑ l2 ∈ S,
        ((H l1 * starRingEnd ℂ (H l2)) * cis1 ((cr : ℝ) * ((l1 : ℝ) - (l2 : ℝ)) / (P : ℝ)) *
          cis1 ((c0.val : ℝ) * ((l1 : ℝ) - (l2 : ℝ)) / (P : ℝ))).re := by
    intro c0
    have h1 : ‖bucketErr P K m H c0 cr l0‖ ^ 2 =
        (bucketErr P K m H c0 cr l0 * starRingEnd ℂ (bucketErr P K m H c0 cr l0)).re := by
      rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
    rw [h1]; unfold bucketErr; rw [map_sum, sum_mul, Complex.re_sum]
    refine sum_congr rfl fun l1 _ => ?_
    rw [mul_sum, Complex.re_sum]
    refine sum_congr rfl fun l2 _ => ?_
    congr 1
    have hconj_cis : ∀ u : ℝ, starRingEnd ℂ (cis1 u) = cis1 (-u) := fun u => by
      rw [cis1_eq, cis1_eq, map_add, map_mul, Complex.conj_ofReal, Complex.conj_ofReal,
        Complex.conj_I, mul_neg, mul_neg, Real.cos_neg, Real.sin_neg, Complex.ofReal_neg]; ring
    rw [map_mul, hconj_cis]
    have hadd : cis1 ((((c0.val + cr) * l1 : ℕ) : ℝ) / (P : ℝ)) *
        cis1 (-((((c0.val + cr) * l2 : ℕ) : ℝ) / (P : ℝ))) =
        cis1 ((cr : ℝ) * ((l1 : ℝ) - (l2 : ℝ)) / (P : ℝ)) *
        cis1 ((c0.val : ℝ) * ((l1 : ℝ) - (l2 : ℝ)) / (P : ℝ)) := by
      rw [← cis1_add, ← cis1_add]; congr 1; push_cast; field_simp [hP0.ne']; ring
    calc H l1 * cis1 ((((c0.val + cr) * l1 : ℕ) : ℝ) / (P : ℝ)) *
            (starRingEnd ℂ (H l2) * cis1 (-((((c0.val + cr) * l2 : ℕ) : ℝ) / (P : ℝ))))
        = (H l1 * starRingEnd ℂ (H l2)) *
            (cis1 ((((c0.val + cr) * l1 : ℕ) : ℝ) / (P : ℝ)) *
              cis1 (-((((c0.val + cr) * l2 : ℕ) : ℝ) / (P : ℝ)))) := by ring
      _ = _ := by rw [hadd]; ring
  simp_rw [hexp]
  rw [sum_comm]; simp_rw [sum_comm (s := (univ : Finset (ZMod P)))]
  have hinner : ∀ l1 ∈ S, ∑ l2 ∈ S, ∑ c0 : ZMod P,
        ((H l1 * starRingEnd ℂ (H l2)) * cis1 ((cr : ℝ) * ((l1 : ℝ) - (l2 : ℝ)) / (P : ℝ)) *
          cis1 ((c0.val : ℝ) * ((l1 : ℝ) - (l2 : ℝ)) / (P : ℝ))).re =
      (P : ℝ) * ‖H l1‖ ^ 2 := by
    intro l1 hl1
    rw [← add_sum_erase _ _ hl1]
    have hdiag : ∑ c0 : ZMod P,
        ((H l1 * starRingEnd ℂ (H l1)) * cis1 ((cr : ℝ) * ((l1 : ℝ) - (l1 : ℝ)) / (P : ℝ)) *
          cis1 ((c0.val : ℝ) * ((l1 : ℝ) - (l1 : ℝ)) / (P : ℝ))).re = (P : ℝ) * ‖H l1‖ ^ 2 := by
      have hc0 : cis1 (0 : ℝ) = 1 := by simpa using cis1_int 0
      simp only [sub_self, mul_zero, zero_div, hc0, mul_one, Complex.mul_conj, Complex.ofReal_re,
        Complex.normSq_eq_norm_sq, sum_const, card_univ, ZMod.card P, nsmul_eq_mul]
    have hoff : ∑ l2 ∈ S.erase l1, ∑ c0 : ZMod P,
        ((H l1 * starRingEnd ℂ (H l2)) * cis1 ((cr : ℝ) * ((l1 : ℝ) - (l2 : ℝ)) / (P : ℝ)) *
          cis1 ((c0.val : ℝ) * ((l1 : ℝ) - (l2 : ℝ)) / (P : ℝ))).re = 0 := by
      refine sum_eq_zero fun l2 hl2 => ?_
      rw [← Complex.re_sum, ← mul_sum]
      have hl1_lt : l1 < P := lt_of_lt_of_le (mem_range.mp (mem_filter.mp (mem_of_mem_erase hl1)).1) hKP
      have hl2_lt : l2 < P := lt_of_lt_of_le (mem_range.mp (mem_filter.mp (mem_of_mem_erase (mem_of_mem_erase hl2))).1) hKP
      rw [sum_cis1_zmod_diff_zero hl1_lt hl2_lt (ne_of_mem_erase hl2).symm, mul_zero, Complex.zero_re]
    rw [hdiag, hoff, add_zero]
  rw [sum_congr rfl hinner, ← mul_sum, inv_mul_cancel_left₀ hP0.ne']

/-- **1-Divisor Prime-Bucket Collision Bound**:
When `K ≤ P ≤ 2^(2 * Lm)`, every nonzero `|l' - l₀| < P` is divisible by AT MOST ONE prime
`m ∈ primeSet Lm km` (since `m > 2^Lm` implies any two distinct primes have product `> 2^(2 Lm) ≥ P`),
so averaging `‖bucketErr‖²` over `(m, c₀)` gives `≤ (1 / |primeSet Lm km|) ∑_{l < K} ‖H l‖²`! -/
theorem avg_m_c0_bucketErr_sq_le {P K Lm km : ℕ} [NeZero P]
    (hKP : K ≤ P) (hPLm : P ≤ 2 ^ (2 * Lm)) (hne : (primeSet Lm km).Nonempty)
    (H : ℕ → ℂ) (cr : ℕ) {l0 : ℕ} (hl0 : l0 < K) :
    avg (primeSet Lm km) (fun m => ((P : ℝ))⁻¹ * ∑ c0 : ZMod P, ‖bucketErr P K m H c0 cr l0‖ ^ 2) ≤
      ((primeSet Lm km).card : ℝ)⁻¹ * ∑ l ∈ range K, ‖H l‖ ^ 2 := by
  have hcard_pos : (0 : ℝ) < (primeSet Lm km).card := by exact_mod_cast hne.card_pos
  -- Rewrite inner `c₀`-average via `avg_c0_bucketErr_sq`
  have heq : avg (primeSet Lm km) (fun m => ((P : ℝ))⁻¹ * ∑ c0 : ZMod P, ‖bucketErr P K m H c0 cr l0‖ ^ 2) =
      ((primeSet Lm km).card : ℝ)⁻¹ *
        ∑ m ∈ primeSet Lm km, ∑ l ∈ (range K).erase l0, (if l % m = l0 % m then ‖H l‖ ^ 2 else 0) := by
    unfold avg; rw [div_eq_inv_mul]; congr 1
    refine sum_congr rfl fun m _ => ?_
    dsimp only
    rw [avg_c0_bucketErr_sq hKP H cr l0, ← sum_filter]
    congr 1; ext l; simp only [mem_erase, mem_filter, mem_range]; tauto
  rw [heq, sum_comm]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  calc ∑ l ∈ (range K).erase l0, ∑ m ∈ primeSet Lm km, (if l % m = l0 % m then ‖H l‖ ^ 2 else 0)
      ≤ ∑ l ∈ (range K).erase l0, ‖H l‖ ^ 2 := by
        refine sum_le_sum fun l hl => ?_
        have hne_l : l ≠ l0 := ne_of_mem_erase hl
        have hl_lt : l < K := mem_range.mp (mem_of_mem_erase hl)
        set D : ℕ := if l0 ≤ l then l - l0 else l0 - l
        have hD_pos : 0 < D := by dsimp only [D]; split_ifs <;> omega
        have hD_lt : D < 2 ^ (2 * Lm) := by
          have : D < P := by dsimp only [D]; split_ifs <;> omega
          omega
        -- At most ONE `m ∈ primeSet Lm km` satisfies `m ∣ D` (hence `l % m = l0 % m`)!
        have hcard1 : ((primeSet Lm km).filter (fun m => l % m = l0 % m)).card ≤ 1 := by
          have hdvd : ∀ m ∈ (primeSet Lm km).filter (fun m => l % m = l0 % m), m ∣ D := by
            intro m hm
            have hmod := (mem_filter.mp hm).2
            dsimp only [D]
            split_ifs with hle
            · exact (Nat.modEq_iff_dvd' hle).mp hmod.symm
            · exact (Nat.modEq_iff_dvd' (by omega)).mp hmod
          by_contra hgt; push Not at hgt
          obtain ⟨m1, hm1, m2, hm2, hne12⟩ := Finset.one_lt_card.mp hgt
          have hp1 := mem_primeSet (mem_filter.mp hm1).1
          have hp2 := mem_primeSet (mem_filter.mp hm2).1
          have hcop : Nat.Coprime m1 m2 := (hp1.1.coprime_iff_not_dvd).mpr fun hd =>
            hne12 ((hp2.1.eq_one_or_self_of_dvd m1 hd).resolve_left hp1.1.ne_one)
          have hprod_dvd : m1 * m2 ∣ D := hcop.mul_dvd_of_dvd_of_dvd (hdvd m1 hm1) (hdvd m2 hm2)
          have hprod_le : m1 * m2 ≤ D := Nat.le_of_dvd hD_pos hprod_dvd
          have hprod_gt : 2 ^ (2 * Lm) < m1 * m2 := by
            have h1 : 2 ^ Lm * 2 ^ Lm = 2 ^ (2 * Lm) := by rw [← pow_add, two_mul]
            have h2 : 2 ^ Lm * 2 ^ Lm < m1 * m2 := Nat.mul_lt_mul'' hp1.2.1 hp2.2.1
            omega
          omega
        rw [← sum_filter, sum_const, nsmul_eq_mul]
        have hc1 : (((primeSet Lm km).filter (fun m => l % m = l0 % m)).card : ℝ) ≤ 1 := by exact_mod_cast hcard1
        nlinarith [sq_nonneg ‖H l‖]
    _ ≤ ∑ l ∈ range K, ‖H l‖ ^ 2 :=
        sum_le_sum_of_subset_of_nonneg (erase_subset _ _) fun _ _ _ => sq_nonneg _

open Classical in
/-- **Per-Trial Bucket Good-Event Bound (Markov + Union Bound over `r = 0..R`)**:
If `∑_{l < K} ‖H l‖² ≤ Etot` and `Etot / |primeSet Lm km| ≤ (B / 20)² / (4 (R + 1))`, then
for a uniform `(m, c₀) ∈ primeSet Lm km × ZMod P`,
`Pr(∃ r ≤ R, ‖bucketErr ... (cr r) l0‖ > B / 20) ≤ 1 / 4`! -/
theorem bucket_good_prob_ge {P K Lm km R : ℕ} [NeZero P]
    (hKP : K ≤ P) (hPLm : P ≤ 2 ^ (2 * Lm)) (hne : (primeSet Lm km).Nonempty)
    (H : ℕ → ℂ) (cr : ℕ → ℕ) {l0 : ℕ} (hl0 : l0 < K)
    {B Etot : ℝ} (hB : 0 < B)
    (hE : ∑ l ∈ range K, ‖H l‖ ^ 2 ≤ Etot)
    (hcal : ((primeSet Lm km).card : ℝ)⁻¹ * Etot ≤ (B / 20) ^ 2 / (4 * ((R + 1 : ℕ) : ℝ))) :
    avg (primeSet Lm km) (fun m => ((P : ℝ))⁻¹ * ∑ c0 : ZMod P,
        if ∃ r ∈ range (R + 1), B / 20 < ‖bucketErr P K m H c0 (cr r) l0‖ then (1 : ℝ) else 0) ≤
      1 / 4 := by
  have hP0 : (0 : ℝ) < P := by exact_mod_cast NeZero.pos P
  have hcard_pos : (0 : ℝ) < (primeSet Lm km).card := by exact_mod_cast hne.card_pos
  have hB20 : 0 < (B / 20) ^ 2 := by positivity
  -- Pointwise Markov + union bound: `1_{∃ r ≤ R, ‖E_r‖ > B/20} ≤ ∑_{r ≤ R} ‖E_r‖² / (B/20)²`
  have hpt : ∀ m c0,
      (if ∃ r ∈ range (R + 1), B / 20 < ‖bucketErr P K m H c0 (cr r) l0‖ then (1 : ℝ) else 0) ≤
      ((B / 20) ^ 2)⁻¹ * ∑ r ∈ range (R + 1), ‖bucketErr P K m H c0 (cr r) l0‖ ^ 2 := by
    intro m c0
    split_ifs with h
    · obtain ⟨r, hr, hgt⟩ := h
      have hsq : (B / 20) ^ 2 ≤ ‖bucketErr P K m H c0 (cr r) l0‖ ^ 2 :=
        pow_le_pow_left₀ (by positivity) hgt.le 2
      have hsingle : ‖bucketErr P K m H c0 (cr r) l0‖ ^ 2 ≤
          ∑ r' ∈ range (R + 1), ‖bucketErr P K m H c0 (cr r') l0‖ ^ 2 :=
        single_le_sum (f := fun r' => ‖bucketErr P K m H c0 (cr r') l0‖ ^ 2) (fun _ _ => sq_nonneg _) hr
      rw [← div_eq_inv_mul, one_le_div hB20]
      exact hsq.trans hsingle
    · positivity
  have h1 : avg (primeSet Lm km) (fun m => ((P : ℝ))⁻¹ * ∑ c0 : ZMod P,
        if ∃ r ∈ range (R + 1), B / 20 < ‖bucketErr P K m H c0 (cr r) l0‖ then (1 : ℝ) else 0) ≤
      ((B / 20) ^ 2)⁻¹ * ∑ r ∈ range (R + 1),
        avg (primeSet Lm km) (fun m => ((P : ℝ))⁻¹ * ∑ c0 : ZMod P, ‖bucketErr P K m H c0 (cr r) l0‖ ^ 2) := by
    have hstep : ∑ m ∈ primeSet Lm km, ((P : ℝ))⁻¹ * ∑ c0 : ZMod P,
          (if ∃ r ∈ range (R + 1), B / 20 < ‖bucketErr P K m H c0 (cr r) l0‖ then (1 : ℝ) else 0) ≤
        ((B / 20) ^ 2)⁻¹ * ∑ r ∈ range (R + 1), ∑ m ∈ primeSet Lm km,
          ((P : ℝ))⁻¹ * ∑ c0 : ZMod P, ‖bucketErr P K m H c0 (cr r) l0‖ ^ 2 := by
      calc _ ≤ ∑ m ∈ primeSet Lm km, ((P : ℝ))⁻¹ * ∑ c0 : ZMod P,
              (((B / 20) ^ 2)⁻¹ * ∑ r ∈ range (R + 1), ‖bucketErr P K m H c0 (cr r) l0‖ ^ 2) :=
            sum_le_sum fun m _ => mul_le_mul_of_nonneg_left (sum_le_sum fun c0 _ => hpt m c0) (by positivity)
        _ = ((B / 20) ^ 2)⁻¹ * ∑ m ∈ primeSet Lm km, ((P : ℝ))⁻¹ *
              ∑ r ∈ range (R + 1), ∑ c0 : ZMod P, ‖bucketErr P K m H c0 (cr r) l0‖ ^ 2 := by
            rw [mul_sum]; refine sum_congr rfl fun m _ => ?_
            rw [← mul_sum, sum_comm]; ring
        _ = ((B / 20) ^ 2)⁻¹ * ∑ r ∈ range (R + 1), ∑ m ∈ primeSet Lm km,
              ((P : ℝ))⁻¹ * ∑ c0 : ZMod P, ‖bucketErr P K m H c0 (cr r) l0‖ ^ 2 := by
            congr 1; simp_rw [mul_sum]; rw [sum_comm]
    have havg_rw : ∀ (s : Finset ℕ) (f : ℕ → ℝ), avg s f = (s.card : ℝ)⁻¹ * ∑ x ∈ s, f x := fun s f => by
      unfold avg; rw [div_eq_inv_mul]
    calc avg (primeSet Lm km) (fun m => ((P : ℝ))⁻¹ * ∑ c0 : ZMod P,
            if ∃ r ∈ range (R + 1), B / 20 < ‖bucketErr P K m H c0 (cr r) l0‖ then (1 : ℝ) else 0)
        = ((primeSet Lm km).card : ℝ)⁻¹ * ∑ m ∈ primeSet Lm km, ((P : ℝ))⁻¹ * ∑ c0 : ZMod P,
            (if ∃ r ∈ range (R + 1), B / 20 < ‖bucketErr P K m H c0 (cr r) l0‖ then (1 : ℝ) else 0) := havg_rw _ _
      _ ≤ ((primeSet Lm km).card : ℝ)⁻¹ * (((B / 20) ^ 2)⁻¹ * ∑ r ∈ range (R + 1), ∑ m ∈ primeSet Lm km,
            ((P : ℝ))⁻¹ * ∑ c0 : ZMod P, ‖bucketErr P K m H c0 (cr r) l0‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hstep (by positivity)
      _ = ((B / 20) ^ 2)⁻¹ * ∑ r ∈ range (R + 1),
            avg (primeSet Lm km) (fun m => ((P : ℝ))⁻¹ * ∑ c0 : ZMod P, ‖bucketErr P K m H c0 (cr r) l0‖ ^ 2) := by
          simp_rw [havg_rw]; rw [← mul_sum, mul_left_comm]
  refine h1.trans ?_
  have h2 : ∑ r ∈ range (R + 1),
        avg (primeSet Lm km) (fun m => ((P : ℝ))⁻¹ * ∑ c0 : ZMod P, ‖bucketErr P K m H c0 (cr r) l0‖ ^ 2) ≤
      ((R + 1 : ℕ) : ℝ) * (((primeSet Lm km).card : ℝ)⁻¹ * Etot) := by
    calc _ ≤ ∑ _r ∈ range (R + 1), (((primeSet Lm km).card : ℝ)⁻¹ * Etot) :=
          sum_le_sum fun r _ => (avg_m_c0_bucketErr_sq_le hKP hPLm hne H (cr r) hl0).trans
            (mul_le_mul_of_nonneg_left hE (by positivity))
      _ = ((R + 1 : ℕ) : ℝ) * (((primeSet Lm km).card : ℝ)⁻¹ * Etot) := by
          rw [sum_const, card_range, nsmul_eq_mul]
  calc ((B / 20) ^ 2)⁻¹ * _
      ≤ ((B / 20) ^ 2)⁻¹ * (((R + 1 : ℕ) : ℝ) * ((B / 20) ^ 2 / (4 * ((R + 1 : ℕ) : ℝ)))) :=
        mul_le_mul_of_nonneg_left (h2.trans (mul_le_mul_of_nonneg_left hcal (by positivity))) (by positivity)
    _ = 1 / 4 := by
        have hR1 : ((R + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        field_simp [hB20.ne', hR1]

/-! ## 5. Fixed-Point Score `fNormF`, Normalization `ZpowF`, and Exact Class Index Spec -/

/-- Signed fixed-point evaluation of `2^F · cFun n (xAngle n P w k φ i)` using `wJ` and `expA`. -/
def cCoordF (n F L P : ℕ) (w : Fin n → ℕ) (k : ℕ) (φ : Fin n → ZMod (Qmod n)) (i : Fin n) : ℤ :=
  let x := (k * w i) % P
  let ang := ((φ i).val % Qmod n) * (2 ^ L / Qmod n) + x * 2 ^ L / P
  let S : ℤ := (List.range n).foldl (fun acc j0 =>
    let j := j0 + 1
    let sg : ℤ := if j0 % 2 = 0 then 1 else -1
    let c := (expA F L ((j * ang) % 2 ^ L)).1
    acc + sg * ((wJ F j : ℤ) * c / (2 ^ F : ℤ))) 0
  (2 * (epsDen n : ℤ) * S) / ((epsDen n + 1 : ℕ) : ℤ)

/-- Fixed-point evaluation of `2^F · (2^{-n} ∏_{i < n} fFun n (xAngle ... i))`. -/
def fNormF (n F L P : ℕ) (w : Fin n → ℕ) (k : ℕ) (φ : Fin n → ZMod (Qmod n)) : ℤ :=
  (List.finRange n).foldl (fun acc i =>
    let fi := ((2 ^ F : ℤ) + cCoordF n F L P w k φ i) / 2
    (acc * fi) / (2 ^ F : ℤ)) (2 ^ F : ℤ)

/-- Fixed-point approximation of `2^F · ZFun n = 2^F · (1 + vFun n)` via `wJ`. -/
def zOneF (F n : ℕ) : ℕ :=
  let sumSq : ℕ := (List.range n).foldl (fun acc j0 => acc + (wJ F (j0 + 1)) ^ 2 / 2 ^ F) 0
  2 ^ F + (2 * (epsDen n) ^ 2 * sumSq) / (epsDen n + 1) ^ 2

/-- Fixed-point approximation of `2^{2F - 2n} · (ZFun n)^n` (plugs directly into `classIdx`). -/
def ZpowF (F n : ℕ) : ℕ :=
  (List.range n).foldl (fun acc _ => (acc * zOneF F n) / 2 ^ F) (2 ^ (2 * F - 2 * n))

private lemma int_ediv_err (a : ℤ) {d : ℤ} (hd : 0 < d) :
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

private lemma nat_div_err (a : ℕ) {d : ℕ} (hd : 0 < d) :
    0 ≤ (a : ℝ) / (d : ℝ) - ((a / d : ℕ) : ℝ) ∧ (a : ℝ) / (d : ℝ) - ((a / d : ℕ) : ℝ) < 1 := by
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hdm : d * (a / d) + a % d = a := Nat.div_add_mod a d
  have hdmR : (d : ℝ) * ((a / d : ℕ) : ℝ) + ((a % d : ℕ) : ℝ) = (a : ℝ) := by exact_mod_cast hdm
  have hlt : ((a % d : ℕ) : ℝ) < (d : ℝ) := by exact_mod_cast Nat.mod_lt a hd
  have heq : (a : ℝ) / (d : ℝ) - ((a / d : ℕ) : ℝ) = ((a % d : ℕ) : ℝ) / (d : ℝ) := by
    field_simp [hdR.ne']; linarith
  rw [heq]
  exact ⟨by positivity, (div_lt_one hdR).mpr hlt⟩

/-- Per-coordinate fixed-point error of `cCoordF` vs `cFun n (xAngle ...)`. -/
theorem cCoordF_err {n F L P : ℕ} (hn : 1 ≤ n) (hF : 12 ≤ F) (_hL : 1 ≤ L) (hP : 0 < P)
    (hQL : Qmod n ∣ 2 ^ L) (hsmall : 30 * (L : ℝ) / 2 ^ F ≤ 1)
    (w : Fin n → ℕ) (k : ℕ) (φ : Fin n → ZMod (Qmod n)) (i : Fin n) :
    |((cCoordF n F L P w k φ i : ℝ) / 2 ^ F) - cFun n (xAngle n P (fun j => (w j : ℤ)) k φ i)| ≤
      2 * (n : ℝ) * (30 * (L : ℝ) / 2 ^ F + 7 * (n : ℝ) / 2 ^ L + 3 * (n : ℝ) / 2 ^ F) + 1 / 2 ^ F := by
  have hP0 : (0 : ℝ) < P := by exact_mod_cast hP
  have hQ0 : (0 : ℝ) < Qmod n := by exact_mod_cast NeZero.pos (Qmod n)
  have h2F : (0 : ℝ) < 2 ^ F := by positivity
  have h2L : (0 : ℝ) < 2 ^ L := by positivity
  set x : ℕ := (k * w i) % P
  set ang : ℕ := ((φ i).val % Qmod n) * (2 ^ L / Qmod n) + x * 2 ^ L / P
  set θEx : ℝ := ((φ i).val : ℝ) / Qmod n + (x : ℝ) / P
  -- Angle quantization error `|ang / 2^L - θEx| ≤ 1 / 2^L`
  have hang_diff : |(ang : ℝ) / 2 ^ L - θEx| ≤ 1 / 2 ^ L := by
    have hQ_exact : ((((φ i).val % Qmod n) * (2 ^ L / Qmod n) : ℕ) : ℝ) / 2 ^ L =
        ((φ i).val : ℝ) / Qmod n := by
      rw [Nat.mod_eq_of_lt (ZMod.val_lt (φ i)), Nat.cast_mul]
      have hmul : (Qmod n : ℝ) * ((2 ^ L / Qmod n : ℕ) : ℝ) = (2 : ℝ) ^ L := by
        exact_mod_cast Nat.mul_div_cancel' hQL
      field_simp [hQ0.ne', h2L.ne']
      linarith [show ((φ i).val : ℝ) * ((2 ^ L / Qmod n : ℕ) : ℝ) * (Qmod n : ℝ) =
        ((φ i).val : ℝ) * ((Qmod n : ℝ) * ((2 ^ L / Qmod n : ℕ) : ℝ)) by ring,
        congrArg (fun u => ((φ i).val : ℝ) * u) hmul]
    have hx_err : |((x * 2 ^ L / P : ℕ) : ℝ) / 2 ^ L - (x : ℝ) / P| ≤ 1 / 2 ^ L := by
      have hnd := nat_div_err (x * 2 ^ L) hP
      rw [abs_sub_comm]
      have heq : (x : ℝ) / P - ((x * 2 ^ L / P : ℕ) : ℝ) / 2 ^ L =
          (((x * 2 ^ L : ℕ) : ℝ) / P - ((x * 2 ^ L / P : ℕ) : ℝ)) / 2 ^ L := by
        push_cast; field_simp [hP0.ne', h2L.ne']
      rw [heq, abs_div, abs_of_pos h2L, abs_of_nonneg hnd.1]
      exact div_le_div_of_nonneg_right hnd.2.le h2L.le
    have heq : (ang : ℝ) / 2 ^ L - θEx = ((x * 2 ^ L / P : ℕ) : ℝ) / 2 ^ L - (x : ℝ) / P := by
      dsimp only [ang, θEx]; rw [Nat.cast_add, add_div, hQ_exact]; ring
    rw [heq]; exact hx_err
  -- Match `cos (j * xAngle ...)` with `cos (2π * j * θEx)` (differ by an integer multiple of `2π`)
  have hcos_xAngle : ∀ j : ℕ, Real.cos ((j : ℝ) * xAngle n P (fun m => (w m : ℤ)) k φ i) =
      Real.cos (2 * π * (j : ℝ) * θEx) := fun j => by
    unfold xAngle; dsimp only [θEx, x]
    set qkw : ℕ := k * w i / P
    have hdm : P * qkw + (k * w i) % P = k * w i := Nat.div_add_mod (k * w i) P
    have hdmR : (P : ℝ) * (qkw : ℝ) + (((k * w i) % P : ℕ) : ℝ) = (k : ℝ) * (w i : ℝ) := by exact_mod_cast hdm
    have heq : (j : ℝ) * (2 * π * (((φ i).val : ℝ) / (Qmod n : ℝ) + (k : ℝ) * ((w i : ℤ) : ℝ) / (P : ℝ))) =
        2 * π * (j : ℝ) * (((φ i).val : ℝ) / (Qmod n : ℝ) + (((k * w i) % P : ℕ) : ℝ) / (P : ℝ)) +
        (((j * qkw : ℕ) : ℝ)) * (2 * π) := by
      push_cast; field_simp [hP0.ne', hQ0.ne']
      have hdm' : (Qmod n : ℝ) * (k : ℝ) * (w i : ℝ) = (Qmod n : ℝ) * ((P : ℝ) * (qkw : ℝ) + (((k * w i) % P : ℕ) : ℝ)) := by
        rw [hdmR]; ring
      rw [hdm']; ring
    rw [heq, Real.cos_add_nat_mul_two_pi]
  -- Fold error over `j0 ∈ range n`
  set termF : ℕ → ℤ := fun j0 =>
    let j := j0 + 1
    let sg : ℤ := if j0 % 2 = 0 then 1 else -1
    let c := (expA F L ((j * ang) % 2 ^ L)).1
    sg * ((wJ F j : ℤ) * c / (2 ^ F : ℤ))
  have hfold_sum : ∀ m : ℕ,
      (List.range m).foldl (fun acc j0 => acc + termF j0) 0 = ∑ j0 ∈ range m, termF j0 := by
    intro m; induction m with
    | zero => simp
    | succ r ih => rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih, sum_range_succ]
  have hterm_err : ∀ j0 ∈ range n,
      |((termF j0 : ℝ) / 2 ^ F) - rHs (j0 + 1) * Real.cos (((j0 + 1 : ℕ) : ℝ) * xAngle n P (fun m => (w m : ℤ)) k φ i)| ≤
        30 * (L : ℝ) / 2 ^ F + 7 * (n : ℝ) / 2 ^ L + 3 * (n : ℝ) / 2 ^ F := by
    intro j0 hj0
    have hj_le : ((j0 + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast (mem_range.mp hj0)
    rw [hcos_xAngle (j0 + 1)]
    set j : ℕ := j0 + 1
    set sg : ℤ := if j0 % 2 = 0 then 1 else -1
    set c : ℤ := (expA F L ((j * ang) % 2 ^ L)).1
    have hsg_cast : (sg : ℝ) = (-1 : ℝ) ^ j0 := by
      dsimp only [sg]; split_ifs with h
      · obtain ⟨t, ht⟩ := Nat.dvd_iff_mod_eq_zero.mpr h
        rw [ht, pow_mul]; norm_num
      · have h1 : j0 % 2 = 1 := by omega
        have ht : j0 = 2 * (j0 / 2) + 1 := by omega
        rw [ht, pow_add, pow_mul]; norm_num
    have hsg_abs : |(sg : ℝ)| = 1 := by rw [hsg_cast, abs_pow, abs_neg, abs_one, one_pow]
    -- `rHs j = sg * |rHs j|`
    have hr_sign : rHs j = (sg : ℝ) * |rHs j| := by
      have hpos := rSeq_alpha4_pos_abs j (by omega)
      have hp : (-1 : ℝ) ^ (j + 1) = (sg : ℝ) := by
        rw [hsg_cast]; dsimp only [j]; rw [show j0 + 1 + 1 = j0 + 2 by omega, pow_add]; norm_num
      rw [hp] at hpos
      have hsq : (sg : ℝ) * (sg : ℝ) = 1 := by rw [hsg_cast, ← sq, ← pow_mul, mul_comm, pow_mul]; norm_num
      unfold rHs; calc rSeq (αR3 / 4) j = ((sg : ℝ) * (sg : ℝ)) * rSeq (αR3 / 4) j := by rw [hsq, one_mul]
        _ = (sg : ℝ) * ((sg : ℝ) * rSeq (αR3 / 4) j) := by ring
        _ = (sg : ℝ) * |rSeq (αR3 / 4) j| := by rw [hpos.2]
    -- Cosine approximation error `|c / 2^F - cos(2π j θEx)| ≤ 30 L / 2^F + 7 n / 2^L`
    have h30L : 30 * L ≤ 2 ^ F := by
      have h1 : 30 * (L : ℝ) ≤ (2 : ℝ) ^ F := (div_le_one h2F).mp hsmall
      exact_mod_cast h1
    have hcos_err : |(c : ℝ) / 2 ^ F - Real.cos (2 * π * (j : ℝ) * θEx)| ≤
        30 * (L : ℝ) / 2 ^ F + 7 * (n : ℝ) / 2 ^ L := by
      have hexp := expA_err F (by omega : 8 ≤ F) L ((j * ang) % 2 ^ L) h30L
      have hcis_m : cis1 ((((j * ang) % 2 ^ L : ℕ) : ℝ) / 2 ^ L) = cis1 ((j : ℝ) * ((ang : ℝ) / 2 ^ L)) := by
        have hdm := (Nat.div_add_mod (j * ang) (2 ^ L)).symm
        have hdmR : ((j * ang : ℕ) : ℝ) = (2 : ℝ) ^ L * (((j * ang) / 2 ^ L : ℕ) : ℝ) + (((j * ang) % 2 ^ L : ℕ) : ℝ) := by
          exact_mod_cast hdm
        have heq : (j : ℝ) * ((ang : ℝ) / 2 ^ L) =
            ((((j * ang) % 2 ^ L : ℕ) : ℝ) / 2 ^ L) + (((((j * ang) / 2 ^ L : ℕ) : ℤ) : ℝ)) := by
          rw [Int.cast_natCast, ← mul_div_assoc, ← Nat.cast_mul, hdmR]; field_simp [h2L.ne']; ring
        rw [heq, cis1_add_int]
      rw [hcis_m] at hexp
      have hre1 : |(c : ℝ) / 2 ^ F - Real.cos (2 * π * ((j : ℝ) * ((ang : ℝ) / 2 ^ L)))| ≤ 30 * (L : ℝ) / 2 ^ F := by
        have hre : (toC F (expA F L ((j * ang) % 2 ^ L)) - cis1 ((j : ℝ) * ((ang : ℝ) / 2 ^ L))).re =
            (c : ℝ) / 2 ^ F - Real.cos (2 * π * ((j : ℝ) * ((ang : ℝ) / 2 ^ L))) := by
          rw [Complex.sub_re, cis1_eq]
          simp only [toC, c, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
            Complex.I_re, Complex.ofReal_im, Complex.I_im]; ring
        rw [← hre]; exact (Complex.abs_re_le_norm _).trans hexp
      have hre2 : |Real.cos (2 * π * ((j : ℝ) * ((ang : ℝ) / 2 ^ L))) - Real.cos (2 * π * (j : ℝ) * θEx)| ≤
          7 * (n : ℝ) / 2 ^ L := by
        have hre : (cis1 ((j : ℝ) * ((ang : ℝ) / 2 ^ L)) - cis1 ((j : ℝ) * θEx)).re =
            Real.cos (2 * π * ((j : ℝ) * ((ang : ℝ) / 2 ^ L))) - Real.cos (2 * π * (j : ℝ) * θEx) := by
          rw [Complex.sub_re, cis1_eq, cis1_eq]
          simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re,
            Complex.I_re, Complex.ofReal_im, Complex.I_im, mul_assoc]; ring
        rw [← hre]
        have h1 := (Complex.abs_re_le_norm _).trans (cis1_sub_le ((j : ℝ) * ((ang : ℝ) / 2 ^ L)) ((j : ℝ) * θEx))
        have hsub : |(j : ℝ) * ((ang : ℝ) / 2 ^ L) - (j : ℝ) * θEx| ≤ (n : ℝ) / 2 ^ L := by
          rw [← mul_sub, abs_mul, abs_of_nonneg (Nat.cast_nonneg j)]
          calc (j : ℝ) * |(ang : ℝ) / 2 ^ L - θEx| ≤ (n : ℝ) * (1 / 2 ^ L) :=
                mul_le_mul hj_le hang_diff (abs_nonneg _) (Nat.cast_nonneg n)
            _ = (n : ℝ) / 2 ^ L := by ring
        have hpi := Real.pi_lt_d2
        calc _ ≤ 2 * π * ((n : ℝ) / 2 ^ L) := h1.trans (mul_le_mul_of_nonneg_left hsub (by positivity))
          _ ≤ 7 * (n : ℝ) / 2 ^ L := by
              rw [mul_div_assoc']
              exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg n)) h2L.le
      calc |(c : ℝ) / 2 ^ F - Real.cos (2 * π * (j : ℝ) * θEx)|
          = |((c : ℝ) / 2 ^ F - Real.cos (2 * π * ((j : ℝ) * ((ang : ℝ) / 2 ^ L)))) +
             (Real.cos (2 * π * ((j : ℝ) * ((ang : ℝ) / 2 ^ L))) - Real.cos (2 * π * (j : ℝ) * θEx))| := by ring_nf
        _ ≤ _ := (abs_add_le _ _).trans (add_le_add hre1 hre2)
    -- Weight error `|wJ F j / 2^F - |rHs j|| ≤ n / 2^F` and `wJ F j / 2^F ≤ 1`
    have hw_err := wJ_err F j (by omega)
    have hw_diff : abs ((wJ F j : ℝ) / 2 ^ F - |rHs j|) ≤ (n : ℝ) / 2 ^ F := by
      unfold rHs
      rw [abs_sub_comm]
      have heq : |rSeq (αR3 / 4) j| - (wJ F j : ℝ) / 2 ^ F =
          ((2 : ℝ) ^ F * |rSeq (αR3 / 4) j| - (wJ F j : ℝ)) / 2 ^ F := by field_simp [h2F.ne']
      rw [heq, abs_div, abs_of_pos h2F, abs_of_nonneg hw_err.1]
      exact div_le_div_of_nonneg_right (hw_err.2.trans hj_le) h2F.le
    have hw_le1 : (wJ F j : ℝ) / 2 ^ F ≤ 1 := by
      have h1 : (wJ F j : ℝ) / 2 ^ F ≤ |rHs j| := by
        unfold rHs; rw [div_le_iff₀ h2F]; linarith [hw_err.1]
      exact h1.trans (abs_rHs_succ_le_one j0)
    -- Division error `|((wJ * c) / 2^F) / 2^F - (wJ / 2^F) * (c / 2^F)| ≤ 1 / 2^F`
    have hdiv_err : |(((wJ F j : ℤ) * c / (2 ^ F : ℤ) : ℤ) : ℝ) / 2 ^ F -
        ((wJ F j : ℝ) / 2 ^ F) * ((c : ℝ) / 2 ^ F)| ≤ 1 / 2 ^ F := by
      have h1 := int_ediv_err ((wJ F j : ℤ) * c) (by positivity : (0 : ℤ) < 2 ^ F)
      have heq : (((wJ F j : ℤ) * c / (2 ^ F : ℤ) : ℤ) : ℝ) / 2 ^ F -
          ((wJ F j : ℝ) / 2 ^ F) * ((c : ℝ) / 2 ^ F) =
          ((((wJ F j : ℤ) * c / (2 ^ F : ℤ) : ℤ) : ℝ) -
            (((wJ F j : ℤ) * c : ℤ) : ℝ) / ((2 ^ F : ℤ) : ℝ)) / 2 ^ F := by
        push_cast; field_simp [h2F.ne']
      rw [heq, abs_div, abs_of_pos h2F]
      exact div_le_div_of_nonneg_right h1 h2F.le
    have hprod_err : |((wJ F j : ℝ) / 2 ^ F) * ((c : ℝ) / 2 ^ F) - |rHs j| * Real.cos (2 * π * (j : ℝ) * θEx)| ≤
        30 * (L : ℝ) / 2 ^ F + 7 * (n : ℝ) / 2 ^ L + 2 * (n : ℝ) / 2 ^ F := by
      have hsplit : ((wJ F j : ℝ) / 2 ^ F) * ((c : ℝ) / 2 ^ F) - |rHs j| * Real.cos (2 * π * (j : ℝ) * θEx) =
          ((wJ F j : ℝ) / 2 ^ F) * ((c : ℝ) / 2 ^ F - Real.cos (2 * π * (j : ℝ) * θEx)) +
          ((wJ F j : ℝ) / 2 ^ F - |rHs j|) * Real.cos (2 * π * (j : ℝ) * θEx) := by ring
      rw [hsplit]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (wJ F j : ℝ) / 2 ^ F)]
      have ht1 : (wJ F j : ℝ) / 2 ^ F * |(c : ℝ) / 2 ^ F - Real.cos (2 * π * (j : ℝ) * θEx)| ≤
          1 * (30 * (L : ℝ) / 2 ^ F + 7 * (n : ℝ) / 2 ^ L) :=
        mul_le_mul hw_le1 hcos_err (abs_nonneg _) zero_le_one
      have ht2 : abs ((wJ F j : ℝ) / 2 ^ F - |rHs j|) * |Real.cos (2 * π * (j : ℝ) * θEx)| ≤
          ((n : ℝ) / 2 ^ F) * 1 :=
        mul_le_mul hw_diff (Real.abs_cos_le_one _) (abs_nonneg _) (by positivity)
      have h2n : 2 * (n : ℝ) / 2 ^ F = (n : ℝ) / 2 ^ F + (n : ℝ) / 2 ^ F := by ring
      have : (0 : ℝ) ≤ (n : ℝ) / 2 ^ F := by positivity
      linarith
    have hterm_eq : (termF j0 : ℝ) / 2 ^ F - rHs j * Real.cos (2 * π * (j : ℝ) * θEx) =
        (sg : ℝ) * ((((wJ F j : ℤ) * c / (2 ^ F : ℤ) : ℤ) : ℝ) / 2 ^ F -
          |rHs j| * Real.cos (2 * π * (j : ℝ) * θEx)) := by
      have htf : (termF j0 : ℝ) = (sg : ℝ) * ((((wJ F j : ℤ) * c / (2 ^ F : ℤ) : ℤ) : ℝ)) := by
        dsimp only [termF, j, sg, c]; push_cast; rfl
      rw [htf]; conv_lhs => rw [hr_sign]
      ring
    rw [hterm_eq, abs_mul, hsg_abs, one_mul]
    have hsplit2 : (((wJ F j : ℤ) * c / (2 ^ F : ℤ) : ℤ) : ℝ) / 2 ^ F - |rHs j| * Real.cos (2 * π * (j : ℝ) * θEx) =
        ((((wJ F j : ℤ) * c / (2 ^ F : ℤ) : ℤ) : ℝ) / 2 ^ F - ((wJ F j : ℝ) / 2 ^ F) * ((c : ℝ) / 2 ^ F)) +
        (((wJ F j : ℝ) / 2 ^ F) * ((c : ℝ) / 2 ^ F) - |rHs j| * Real.cos (2 * π * (j : ℝ) * θEx)) := by ring
    rw [hsplit2]
    have h1n : (1 : ℝ) / 2 ^ F ≤ (n : ℝ) / 2 ^ F :=
      div_le_div_of_nonneg_right (by exact_mod_cast hn) h2F.le
    have h3n : 3 * (n : ℝ) / 2 ^ F = (n : ℝ) / 2 ^ F + 2 * (n : ℝ) / 2 ^ F := by ring
    exact (abs_add_le _ _).trans (by linarith [hdiv_err, hprod_err, h1n, h3n])
  -- Combine sum error with `2 * epsDen n / (epsDen n + 1) = 2 / (1 + epsR n)`
  set S : ℤ := (List.range n).foldl (fun acc j0 => acc + termF j0) 0
  have hS_err : |(S : ℝ) / 2 ^ F - ∑ j0 ∈ range n, rHs (j0 + 1) * Real.cos (((j0 + 1 : ℕ) : ℝ) * xAngle n P (fun m => (w m : ℤ)) k φ i)| ≤
      (n : ℝ) * (30 * (L : ℝ) / 2 ^ F + 7 * (n : ℝ) / 2 ^ L + 3 * (n : ℝ) / 2 ^ F) := by
    have hS_eq : (S : ℝ) / 2 ^ F = ∑ j0 ∈ range n, ((termF j0 : ℝ) / 2 ^ F) := by
      dsimp only [S]; rw [hfold_sum, Int.cast_sum, sum_div]
    rw [hS_eq, ← sum_sub_distrib]
    calc _ ≤ ∑ j0 ∈ range n, |((termF j0 : ℝ) / 2 ^ F) - rHs (j0 + 1) * Real.cos (((j0 + 1 : ℕ) : ℝ) * xAngle n P (fun m => (w m : ℤ)) k φ i)| :=
          abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j0 ∈ range n, (30 * (L : ℝ) / 2 ^ F + 7 * (n : ℝ) / 2 ^ L + 3 * (n : ℝ) / 2 ^ F) :=
          sum_le_sum hterm_err
      _ = _ := by rw [sum_const, card_range, nsmul_eq_mul]
  have hcoef_eq : (2 : ℝ) * (epsDen n : ℝ) / ((epsDen n + 1 : ℕ) : ℝ) = 2 / (1 + epsR n) := by
    unfold epsR
    have he : (epsDen n : ℝ) ≠ 0 := by exact_mod_cast (epsDen_pos n).ne'
    have he1 : ((epsDen n + 1 : ℕ) : ℝ) = (epsDen n : ℝ) + 1 := by push_cast; ring
    rw [he1]; field_simp [he]
  have hcoef_le2 : 2 / (1 + epsR n) ≤ 2 := by
    rw [div_le_iff₀ (by linarith [epsR_pos n])]; linarith [epsR_pos n]
  have hfinal_div : |((cCoordF n F L P w k φ i : ℝ) / 2 ^ F) - (2 / (1 + epsR n)) * ((S : ℝ) / 2 ^ F)| ≤ 1 / 2 ^ F := by
    have hd_pos : (0 : ℤ) < ((epsDen n + 1 : ℕ) : ℤ) := by positivity
    have h1 := int_ediv_err (2 * (epsDen n : ℤ) * S) hd_pos
    have hcc : cCoordF n F L P w k φ i = (2 * (epsDen n : ℤ) * S) / ((epsDen n + 1 : ℕ) : ℤ) := rfl
    rw [hcc, ← hcoef_eq]
    have heq : ((((2 * (epsDen n : ℤ) * S) / ((epsDen n + 1 : ℕ) : ℤ) : ℤ) : ℝ) / 2 ^ F) -
        (2 * (epsDen n : ℝ) / ((epsDen n + 1 : ℕ) : ℝ)) * ((S : ℝ) / 2 ^ F) =
        (((((2 * (epsDen n : ℤ) * S) / ((epsDen n + 1 : ℕ) : ℤ) : ℤ) : ℝ)) -
          ((2 * (epsDen n : ℤ) * S : ℤ) : ℝ) / (((epsDen n + 1 : ℕ) : ℤ) : ℝ)) / 2 ^ F := by
      push_cast; field_simp [h2F.ne', (show ((epsDen n : ℝ) + 1) ≠ 0 by positivity)]
    rw [heq, abs_div, abs_of_pos h2F]
    exact div_le_div_of_nonneg_right h1 h2F.le
  unfold cFun
  have hsplit : (cCoordF n F L P w k φ i : ℝ) / 2 ^ F -
        (2 / (1 + epsR n)) * ∑ j ∈ range n, rHs (j + 1) * Real.cos (((j + 1 : ℕ) : ℝ) * xAngle n P (fun m => (w m : ℤ)) k φ i) =
      ((cCoordF n F L P w k φ i : ℝ) / 2 ^ F - (2 / (1 + epsR n)) * ((S : ℝ) / 2 ^ F)) +
      (2 / (1 + epsR n)) * ((S : ℝ) / 2 ^ F - ∑ j ∈ range n, rHs (j + 1) * Real.cos (((j + 1 : ℕ) : ℝ) * xAngle n P (fun m => (w m : ℤ)) k φ i)) := by
    ring
  rw [hsplit]
  refine (abs_add_le _ _).trans ?_
  have hcp : (0 : ℝ) < 2 / (1 + epsR n) := div_pos (by norm_num) (by linarith [epsR_pos n])
  rw [abs_mul, abs_of_pos hcp]
  have hmul : (2 / (1 + epsR n)) * |(S : ℝ) / 2 ^ F - ∑ j ∈ range n, rHs (j + 1) * Real.cos (((j + 1 : ℕ) : ℝ) * xAngle n P (fun m => (w m : ℤ)) k φ i)| ≤
      2 * ((n : ℝ) * (30 * (L : ℝ) / 2 ^ F + 7 * (n : ℝ) / 2 ^ L + 3 * (n : ℝ) / 2 ^ F)) :=
    mul_le_mul hcoef_le2 hS_err (abs_nonneg _) (by norm_num)
  linarith

/-- Fixed-point error of `fNormF` vs `2^{-n} ∏_{i < n} fFun n (xAngle ... i)`. -/
theorem fNormF_err {n F L P : ℕ} (hn : 1 ≤ n) (hF : 12 ≤ F) (hL : 1 ≤ L) (hP : 0 < P)
    (hQL : Qmod n ∣ 2 ^ L) (hsmall : 30 * (L : ℝ) / 2 ^ F ≤ 1)
    (w : Fin n → ℕ) (k : ℕ) (φ : Fin n → ZMod (Qmod n))
    (hδ1 : (n : ℝ) * (2 * (n : ℝ) * (30 * (L : ℝ) / 2 ^ F + 7 * (n : ℝ) / 2 ^ L + 3 * (n : ℝ) / 2 ^ F) + 4 / 2 ^ F) ≤ 1) :
    |((fNormF n F L P w k φ : ℝ) / 2 ^ F) -
      (2 : ℝ) ^ (-(n : ℤ)) * ∏ i : Fin n, fFun n (xAngle n P (fun m => (w m : ℤ)) k φ i)| ≤
      (n : ℝ) * (2 * (n : ℝ) * (30 * (L : ℝ) / 2 ^ F + 7 * (n : ℝ) / 2 ^ L + 3 * (n : ℝ) / 2 ^ F) + 4 / 2 ^ F) := by
  have h2F : (0 : ℝ) < 2 ^ F := by positivity
  set δc : ℝ := 2 * (n : ℝ) * (30 * (L : ℝ) / 2 ^ F + 7 * (n : ℝ) / 2 ^ L + 3 * (n : ℝ) / 2 ^ F) + 1 / 2 ^ F
  set stepD : ℝ := δc + 3 / 2 ^ F
  have hstepD_nn : 0 ≤ stepD := by dsimp only [stepD, δc]; positivity
  -- Single-factor error: `|fi / 2^F - fFun / 2| ≤ δc / 2 + 1 / 2^F` and `0 ≤ fFun / 2 ≤ 1`
  have hfac_err : ∀ i : Fin n,
      |((((((2 ^ F : ℤ) + cCoordF n F L P w k φ i) / 2 : ℤ) : ℝ) / 2 ^ F)) -
        fFun n (xAngle n P (fun m => (w m : ℤ)) k φ i) / 2| ≤ δc / 2 + 1 / 2 ^ F := by
    intro i
    have hc := cCoordF_err hn hF hL hP hQL hsmall w k φ i
    have hdiv := int_ediv_err ((2 ^ F : ℤ) + cCoordF n F L P w k φ i) (by norm_num : (0 : ℤ) < 2)
    have hsplit : (((((2 ^ F : ℤ) + cCoordF n F L P w k φ i) / 2 : ℤ) : ℝ) / 2 ^ F) -
          fFun n (xAngle n P (fun m => (w m : ℤ)) k φ i) / 2 =
        ((((((2 ^ F : ℤ) + cCoordF n F L P w k φ i) / 2 : ℤ) : ℝ) -
          (((2 ^ F : ℤ) + cCoordF n F L P w k φ i : ℤ) : ℝ) / 2) / 2 ^ F) +
        (((cCoordF n F L P w k φ i : ℝ) / 2 ^ F - cFun n (xAngle n P (fun m => (w m : ℤ)) k φ i)) / 2) := by
      unfold fFun; push_cast; field_simp [h2F.ne']; ring
    rw [hsplit]
    refine (abs_add_le _ _).trans ?_
    rw [abs_div, abs_of_pos h2F, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hd1 : |((((2 ^ F : ℤ) + cCoordF n F L P w k φ i) / 2 : ℤ) : ℝ) -
        (((2 ^ F : ℤ) + cCoordF n F L P w k φ i : ℤ) : ℝ) / 2| / 2 ^ F ≤ 1 / 2 ^ F :=
      div_le_div_of_nonneg_right (by simpa using hdiv) h2F.le
    have hd2 : |(cCoordF n F L P w k φ i : ℝ) / 2 ^ F - cFun n (xAngle n P (fun m => (w m : ℤ)) k φ i)| / 2 ≤ δc / 2 :=
      div_le_div_of_nonneg_right hc (by norm_num)
    linarith
  have hfac_bd : ∀ i : Fin n, |fFun n (xAngle n P (fun m => (w m : ℤ)) k φ i) / 2| ≤ 1 := fun i => by
    unfold fFun
    have h1 := abs_le.mp ((abs_cFun_le n (xAngle n P (fun m => (w m : ℤ)) k φ i)).trans (by
      rw [div_le_one (by linarith [epsR_pos n])]; linarith [epsR_pos n]))
    rw [abs_le]; constructor <;> linarith [h1.1, h1.2]
  -- Induction over list fold
  have hfold : ∀ (ls : List (Fin n)) (p : ℤ) (U e : ℝ),
      |U| ≤ 1 → |(p : ℝ) / 2 ^ F - U| ≤ e → e + (ls.length : ℝ) * stepD ≤ 1 →
      |(((ls.foldl (fun acc i => (acc * (((2 ^ F : ℤ) + cCoordF n F L P w k φ i) / 2)) / (2 ^ F : ℤ)) p : ℤ) : ℝ) / 2 ^ F) -
        U * (ls.map fun i => fFun n (xAngle n P (fun m => (w m : ℤ)) k φ i) / 2).prod| ≤
        e + (ls.length : ℝ) * stepD := by
    intro ls; induction ls with
    | nil => intro p U e _ he _; simpa using he
    | cons i l ih =>
      intro p U e hU he hle
      simp only [List.foldl_cons, List.map_cons, List.prod_cons, List.length_cons] at hle ⊢
      push_cast at hle
      have he1 : e ≤ 1 := by nlinarith [mul_nonneg (Nat.cast_nonneg l.length) hstepD_nn]
      set fi : ℤ := ((2 ^ F : ℤ) + cCoordF n F L P w k φ i) / 2
      set g : ℝ := fFun n (xAngle n P (fun m => (w m : ℤ)) k φ i) / 2
      have hdiv := int_ediv_err (p * fi) (by positivity : (0 : ℤ) < 2 ^ F)
      have hdiv_step : |(((p * fi) / (2 ^ F : ℤ) : ℤ) : ℝ) / 2 ^ F - ((p : ℝ) / 2 ^ F) * ((fi : ℝ) / 2 ^ F)| ≤ 1 / 2 ^ F := by
        have heq : (((p * fi) / (2 ^ F : ℤ) : ℤ) : ℝ) / 2 ^ F - ((p : ℝ) / 2 ^ F) * ((fi : ℝ) / 2 ^ F) =
            ((((p * fi) / (2 ^ F : ℤ) : ℤ) : ℝ) - ((p * fi : ℤ) : ℝ) / ((2 ^ F : ℤ) : ℝ)) / 2 ^ F := by
          push_cast; field_simp [h2F.ne']
        rw [heq, abs_div, abs_of_pos h2F]
        exact div_le_div_of_nonneg_right hdiv h2F.le
      have hp_bd : |(p : ℝ) / 2 ^ F| ≤ 2 := by
        have := abs_sub_abs_le_abs_sub ((p : ℝ) / 2 ^ F) U; linarith
      have hprod_step : |((p : ℝ) / 2 ^ F) * ((fi : ℝ) / 2 ^ F) - U * g| ≤ e + 2 * (δc / 2 + 1 / 2 ^ F) := by
        have hsp : ((p : ℝ) / 2 ^ F) * ((fi : ℝ) / 2 ^ F) - U * g =
            ((p : ℝ) / 2 ^ F) * ((fi : ℝ) / 2 ^ F - g) + ((p : ℝ) / 2 ^ F - U) * g := by ring
        rw [hsp]
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_mul]
        have ht1 : |(p : ℝ) / 2 ^ F| * |(fi : ℝ) / 2 ^ F - g| ≤ 2 * (δc / 2 + 1 / 2 ^ F) :=
          mul_le_mul hp_bd (hfac_err i) (abs_nonneg _) (by norm_num)
        have ht2 : |(p : ℝ) / 2 ^ F - U| * |g| ≤ e * 1 :=
          mul_le_mul he (hfac_bd i) (abs_nonneg _) (by linarith [abs_nonneg ((p : ℝ) / 2 ^ F - U)])
        linarith
      have hstep : |(((p * fi) / (2 ^ F : ℤ) : ℤ) : ℝ) / 2 ^ F - U * g| ≤ e + stepD := by
        have hsp : (((p * fi) / (2 ^ F : ℤ) : ℤ) : ℝ) / 2 ^ F - U * g =
            ((((p * fi) / (2 ^ F : ℤ) : ℤ) : ℝ) / 2 ^ F - ((p : ℝ) / 2 ^ F) * ((fi : ℝ) / 2 ^ F)) +
            (((p : ℝ) / 2 ^ F) * ((fi : ℝ) / 2 ^ F) - U * g) := by ring
        have h3 : (3 : ℝ) / 2 ^ F = 1 / 2 ^ F + 2 * (1 / 2 ^ F) := by ring
        rw [hsp]; refine (abs_add_le _ _).trans ?_; dsimp only [stepD]; linarith [hdiv_step, hprod_step, h3]
      have hUg : |U * g| ≤ 1 := by
        rw [abs_mul]; nlinarith [abs_nonneg U, abs_nonneg g, hfac_bd i]
      have hrec := ih _ (U * g) (e + stepD) hUg hstep (by linarith)
      rw [mul_assoc] at hrec
      exact hrec.trans (le_of_eq (by push_cast; ring))
  have hstepD_eq : stepD = 2 * (n : ℝ) * (30 * (L : ℝ) / 2 ^ F + 7 * (n : ℝ) / 2 ^ L + 3 * (n : ℝ) / 2 ^ F) + 4 / 2 ^ F := by
    dsimp only [stepD, δc]; ring
  have hres := hfold (List.finRange n) (2 ^ F : ℤ) 1 0 (by norm_num)
    (by rw [Int.cast_pow, Int.cast_ofNat, div_self h2F.ne', sub_self, abs_zero])
    (by simp only [List.length_finRange, zero_add, hstepD_eq]; exact hδ1)
  have hprod_eq : 1 * ((List.finRange n).map fun i => fFun n (xAngle n P (fun m => (w m : ℤ)) k φ i) / 2).prod =
      (2 : ℝ) ^ (-(n : ℤ)) * ∏ i : Fin n, fFun n (xAngle n P (fun m => (w m : ℤ)) k φ i) := by
    have hlist : ((List.finRange n).map fun i => fFun n (xAngle n P (fun m => (w m : ℤ)) k φ i) / 2).prod =
        ∏ i : Fin n, (fFun n (xAngle n P (fun m => (w m : ℤ)) k φ i) / 2) := by
      rw [Fin.prod_univ_def]
    rw [one_mul, hlist, Finset.prod_div_distrib, Finset.prod_const, card_univ, Fintype.card_fin,
      zpow_neg, zpow_natCast, inv_mul_eq_div]
  rw [hprod_eq, List.length_finRange, zero_add, hstepD_eq] at hres
  exact hres

/-- `ZpowF F n` lies strictly inside `[9/10, 11/10]` of `2^{2F - 2n} · (ZFun n)^n`
whenever `n ≥ 1`, `n ≤ F`, `2^F ≥ 200 * n^3`, and `2^{2F - 2n} ≥ 80 * n`. -/
theorem ZpowF_spec {F n : ℕ} (hn : 1 ≤ n) (_hFn : n ≤ F)
    (hF3 : 200 * n ^ 3 ≤ 2 ^ F) (hF2n : 80 * n ≤ 2 ^ (2 * F - 2 * n)) :
    (9 / 10 : ℝ) * (2 : ℝ) ^ (2 * F - 2 * n) * (ZFun n) ^ n ≤ (ZpowF F n : ℝ) ∧
    (ZpowF F n : ℝ) ≤ (11 / 10 : ℝ) * (2 : ℝ) ^ (2 * F - 2 * n) * (ZFun n) ^ n := by
  have h2F : (0 : ℝ) < 2 ^ F := by positivity
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hZ1 : 1 ≤ ZFun n := by unfold ZFun; linarith [vFun_nonneg n]
  have hZ_pos : 0 < ZFun n := by linarith
  -- Bound `|zOneF F n / 2^F - ZFun n| ≤ (4 n^2 + 2 n + 1) / 2^F`
  have hzOne_err : |((zOneF F n : ℝ) / 2 ^ F) - ZFun n| ≤ (4 * (n : ℝ) ^ 2 + 2 * (n : ℝ) + 1) / 2 ^ F := by
    set sumSq : ℕ := (List.range n).foldl (fun acc j0 => acc + (wJ F (j0 + 1)) ^ 2 / 2 ^ F) 0
    have hfold_sq : ∀ m : ℕ,
        (List.range m).foldl (fun acc j0 => acc + (wJ F (j0 + 1)) ^ 2 / 2 ^ F) 0 =
        ∑ j0 ∈ range m, (wJ F (j0 + 1)) ^ 2 / 2 ^ F := by
      intro m; induction m with
      | zero => simp
      | succ r ih => rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih, sum_range_succ]
    have hsq_term : ∀ j0 ∈ range n,
        |(((wJ F (j0 + 1)) ^ 2 / 2 ^ F : ℕ) : ℝ) / 2 ^ F - (rHs (j0 + 1)) ^ 2| ≤ (2 * (n : ℝ) + 1) / 2 ^ F := by
      intro j0 hj0
      have hj_le : ((j0 + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast (mem_range.mp hj0)
      have hw := wJ_err F (j0 + 1) (by omega)
      have hnd := nat_div_err ((wJ F (j0 + 1)) ^ 2) (by positivity : 0 < 2 ^ F)
      have hr1 : |rHs (j0 + 1)| ≤ 1 := abs_rHs_succ_le_one j0
      have hw_le : (wJ F (j0 + 1) : ℝ) ≤ (2 : ℝ) ^ F * |rHs (j0 + 1)| := by unfold rHs; linarith [hw.1]
      have hdiff_sq : 0 ≤ ((2 : ℝ) ^ F * |rHs (j0 + 1)|) ^ 2 - (wJ F (j0 + 1) : ℝ) ^ 2 ∧
          ((2 : ℝ) ^ F * |rHs (j0 + 1)|) ^ 2 - (wJ F (j0 + 1) : ℝ) ^ 2 ≤ 2 * (n : ℝ) * (2 : ℝ) ^ F := by
        have hfac : ((2 : ℝ) ^ F * |rHs (j0 + 1)|) ^ 2 - (wJ F (j0 + 1) : ℝ) ^ 2 =
            ((2 : ℝ) ^ F * |rHs (j0 + 1)| - (wJ F (j0 + 1) : ℝ)) *
            ((2 : ℝ) ^ F * |rHs (j0 + 1)| + (wJ F (j0 + 1) : ℝ)) := by ring
        rw [hfac]
        have hsum_le : (2 : ℝ) ^ F * |rHs (j0 + 1)| + (wJ F (j0 + 1) : ℝ) ≤ 2 * (2 : ℝ) ^ F := by nlinarith
        constructor
        · unfold rHs at hw_le ⊢; exact mul_nonneg hw.1 (by positivity)
        · have h1 : (2 : ℝ) ^ F * |rHs (j0 + 1)| - (wJ F (j0 + 1) : ℝ) ≤ (n : ℝ) := by
            unfold rHs; linarith [hw.2]
          have h2 : 0 ≤ (2 : ℝ) ^ F * |rHs (j0 + 1)| - (wJ F (j0 + 1) : ℝ) := by unfold rHs; exact hw.1
          have h3 := mul_le_mul h1 hsum_le (by positivity) (Nat.cast_nonneg n)
          linarith [show (n : ℝ) * (2 * (2 : ℝ) ^ F) = 2 * (n : ℝ) * (2 : ℝ) ^ F by ring]
      have hsq_eq : ((rHs (j0 + 1)) ^ 2) - (((wJ F (j0 + 1)) ^ 2 / 2 ^ F : ℕ) : ℝ) / 2 ^ F =
          ((((2 : ℝ) ^ F * |rHs (j0 + 1)|) ^ 2 - (wJ F (j0 + 1) : ℝ) ^ 2) / ((2 : ℝ) ^ F * (2 : ℝ) ^ F)) +
          ((((wJ F (j0 + 1) ^ 2 : ℕ) : ℝ) / (2 : ℝ) ^ F - (((wJ F (j0 + 1)) ^ 2 / 2 ^ F : ℕ) : ℝ)) / (2 : ℝ) ^ F) := by
        rw [mul_pow, sq_abs]; push_cast; field_simp [h2F.ne']; ring
      rw [abs_sub_comm, hsq_eq]
      have ha1 : 0 ≤ (((2 : ℝ) ^ F * |rHs (j0 + 1)|) ^ 2 - (wJ F (j0 + 1) : ℝ) ^ 2) / ((2 : ℝ) ^ F * (2 : ℝ) ^ F) :=
        div_nonneg hdiff_sq.1 (by positivity)
      have ha2 : 0 ≤ (((wJ F (j0 + 1) ^ 2 : ℕ) : ℝ) / (2 : ℝ) ^ F - (((wJ F (j0 + 1)) ^ 2 / 2 ^ F : ℕ) : ℝ)) / (2 : ℝ) ^ F :=
        div_nonneg (by simpa using hnd.1) h2F.le
      rw [abs_of_nonneg (add_nonneg ha1 ha2)]
      have hb1 : (((2 : ℝ) ^ F * |rHs (j0 + 1)|) ^ 2 - (wJ F (j0 + 1) : ℝ) ^ 2) / ((2 : ℝ) ^ F * (2 : ℝ) ^ F) ≤
          2 * (n : ℝ) / (2 : ℝ) ^ F := by
        rw [div_le_div_iff₀ (by positivity) h2F]; nlinarith [hdiff_sq.2]
      have hb2 : (((wJ F (j0 + 1) ^ 2 : ℕ) : ℝ) / (2 : ℝ) ^ F - (((wJ F (j0 + 1)) ^ 2 / 2 ^ F : ℕ) : ℝ)) / (2 : ℝ) ^ F ≤
          1 / (2 : ℝ) ^ F := div_le_div_of_nonneg_right (by simpa using hnd.2.le) h2F.le
      linarith [show 2 * (n : ℝ) / (2 : ℝ) ^ F + 1 / (2 : ℝ) ^ F = (2 * (n : ℝ) + 1) / (2 : ℝ) ^ F by ring]
    have hsum_err : |(sumSq : ℝ) / 2 ^ F - ∑ j0 ∈ range n, (rHs (j0 + 1)) ^ 2| ≤
        (n : ℝ) * (2 * (n : ℝ) + 1) / 2 ^ F := by
      have hs_eq : (sumSq : ℝ) / 2 ^ F = ∑ j0 ∈ range n, (((wJ F (j0 + 1)) ^ 2 / 2 ^ F : ℕ) : ℝ) / 2 ^ F := by
        dsimp only [sumSq]; rw [hfold_sq, Nat.cast_sum, sum_div]
      rw [hs_eq, ← sum_sub_distrib]
      calc _ ≤ ∑ j0 ∈ range n, |(((wJ F (j0 + 1)) ^ 2 / 2 ^ F : ℕ) : ℝ) / 2 ^ F - (rHs (j0 + 1)) ^ 2| :=
            abs_sum_le_sum_abs _ _
        _ ≤ ∑ _j0 ∈ range n, ((2 * (n : ℝ) + 1) / 2 ^ F) := sum_le_sum hsq_term
        _ = (n : ℝ) * (2 * (n : ℝ) + 1) / 2 ^ F := by rw [sum_const, card_range, nsmul_eq_mul, mul_div_assoc']
    have hcoef_eq : (2 : ℝ) * ((epsDen n : ℝ) ^ 2) / (((epsDen n + 1 : ℕ) : ℝ) ^ 2) = 2 / (1 + epsR n) ^ 2 := by
      unfold epsR
      have he : (epsDen n : ℝ) ≠ 0 := by exact_mod_cast (epsDen_pos n).ne'
      have he1 : ((epsDen n + 1 : ℕ) : ℝ) = (epsDen n : ℝ) + 1 := by push_cast; ring
      rw [he1]; field_simp [he]
    have hcoef_le2 : 2 / (1 + epsR n) ^ 2 ≤ 2 := by
      have h1 : 1 ≤ (1 + epsR n) ^ 2 := one_le_pow₀ (by linarith [epsR_pos n])
      rw [div_le_iff₀ (by positivity)]; linarith
    have hnd2 := nat_div_err (2 * (epsDen n) ^ 2 * sumSq) (by positivity : 0 < (epsDen n + 1) ^ 2)
    have hdiv_err : |((2 * (epsDen n) ^ 2 * sumSq / (epsDen n + 1) ^ 2 : ℕ) : ℝ) / 2 ^ F -
        (2 / (1 + epsR n) ^ 2) * ((sumSq : ℝ) / 2 ^ F)| ≤ 1 / 2 ^ F := by
      rw [← hcoef_eq, abs_sub_comm]
      have heq : (2 * (epsDen n : ℝ) ^ 2 / ((epsDen n + 1 : ℕ) : ℝ) ^ 2) * ((sumSq : ℝ) / 2 ^ F) -
          ((2 * (epsDen n) ^ 2 * sumSq / (epsDen n + 1) ^ 2 : ℕ) : ℝ) / 2 ^ F =
          (((2 * (epsDen n) ^ 2 * sumSq : ℕ) : ℝ) / (((epsDen n + 1) ^ 2 : ℕ) : ℝ) -
            ((2 * (epsDen n) ^ 2 * sumSq / (epsDen n + 1) ^ 2 : ℕ) : ℝ)) / 2 ^ F := by
        push_cast; field_simp [h2F.ne', (show ((epsDen n : ℝ) + 1) ≠ 0 by positivity)]
      rw [heq, abs_div, abs_of_pos h2F, abs_of_nonneg hnd2.1]
      exact div_le_div_of_nonneg_right hnd2.2.le h2F.le
    unfold zOneF ZFun vFun
    have hz_eq : ((2 ^ F + 2 * epsDen n ^ 2 * sumSq / (epsDen n + 1) ^ 2 : ℕ) : ℝ) / 2 ^ F -
          (1 + 2 / (1 + epsR n) ^ 2 * ∑ j ∈ range n, (rHs (j + 1)) ^ 2) =
        (((2 * epsDen n ^ 2 * sumSq / (epsDen n + 1) ^ 2 : ℕ) : ℝ) / 2 ^ F -
          (2 / (1 + epsR n) ^ 2) * ((sumSq : ℝ) / 2 ^ F)) +
        (2 / (1 + epsR n) ^ 2) * ((sumSq : ℝ) / 2 ^ F - ∑ j ∈ range n, (rHs (j + 1)) ^ 2) := by
      push_cast; field_simp [h2F.ne']; ring
    rw [hz_eq]
    refine (abs_add_le _ _).trans ?_
    have he1 : 0 < 1 + epsR n := by linarith [epsR_pos n]
    rw [abs_mul, abs_of_pos (by positivity : 0 < 2 / (1 + epsR n) ^ 2)]
    have hmul : (2 / (1 + epsR n) ^ 2) * |(sumSq : ℝ) / 2 ^ F - ∑ j ∈ range n, (rHs (j + 1)) ^ 2| ≤
        2 * ((n : ℝ) * (2 * (n : ℝ) + 1) / 2 ^ F) :=
      mul_le_mul hcoef_le2 hsum_err (abs_nonneg _) (by norm_num)
    have hlin : 1 / (2 : ℝ) ^ F + 2 * ((n : ℝ) * (2 * (n : ℝ) + 1) / 2 ^ F) =
        (4 * (n : ℝ) ^ 2 + 2 * (n : ℝ) + 1) / 2 ^ F := by ring
    linarith
  -- Induct `k = 0..n` with multiplicative step error `η = 1 / (14 * n)`
  -- Note `(1 - 1/(14 n))^n ≥ 13/14 ≥ 9/10` and `(1 + 1/(14 n))^n ≤ exp(1/14) ≤ 14/13 ≤ 11/10`!
  set η : ℝ := 1 / (14 * (n : ℝ))
  have hη_pos : 0 < η := by dsimp only [η]; positivity
  have hη_le : η ≤ 1 / 14 := by
    dsimp only [η]; rw [one_div_le_one_div (by positivity) (by norm_num)]
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hz_rel : (4 * (n : ℝ) ^ 2 + 2 * (n : ℝ) + 1) / 2 ^ F ≤ η / 2 := by
    dsimp only [η]
    have hF3R : 200 * (n : ℝ) ^ 3 ≤ (2 : ℝ) ^ F := by exact_mod_cast hF3
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hnum : (4 * (n : ℝ) ^ 2 + 2 * (n : ℝ) + 1) * (28 * (n : ℝ)) ≤ 200 * (n : ℝ) ^ 3 := by
      have h2 : (n : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
      have h3 : (n : ℝ) ^ 2 ≤ (n : ℝ) ^ 3 := by nlinarith
      nlinarith
    rw [div_div, div_le_div_iff₀ h2F (by positivity)]
    nlinarith
  have hz_lo : (1 - η / 2) * ZFun n ≤ (zOneF F n : ℝ) / 2 ^ F := by
    have h1 := (abs_le.mp hzOne_err).1
    nlinarith [hZ1, hz_rel]
  have hz_hi : (zOneF F n : ℝ) / 2 ^ F ≤ (1 + η) * ZFun n := by
    have h1 := (abs_le.mp hzOne_err).2
    nlinarith [hZ1, hz_rel, hη_pos]
  have hbern : ∀ k ≤ n, (9 / 10 : ℝ) ≤ (1 - η) ^ k := by
    intro k hk
    have h1 : 1 + (k : ℝ) * (-η) ≤ (1 + (-η)) ^ k :=
      one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ -η) k
    have hk_le : (k : ℝ) ≤ n := by exact_mod_cast hk
    have hkn : (k : ℝ) * η ≤ 1 / 14 := by
      dsimp only [η]
      calc (k : ℝ) * (1 / (14 * (n : ℝ))) ≤ (n : ℝ) * (1 / (14 * (n : ℝ))) :=
            mul_le_mul_of_nonneg_right hk_le (by positivity)
        _ = 1 / 14 := by field_simp [hnR.ne']
    linarith [show (1 + (-η)) ^ k = (1 - η) ^ k by ring]
  have hind : ∀ k ≤ n,
      (1 - η) ^ k * (2 : ℝ) ^ (2 * F - 2 * n) * (ZFun n) ^ k ≤
        (((List.range k).foldl (fun acc _ => (acc * zOneF F n) / 2 ^ F) (2 ^ (2 * F - 2 * n)) : ℕ) : ℝ) ∧
      (((List.range k).foldl (fun acc _ => (acc * zOneF F n) / 2 ^ F) (2 ^ (2 * F - 2 * n)) : ℕ) : ℝ) ≤
        (1 + η) ^ k * (2 : ℝ) ^ (2 * F - 2 * n) * (ZFun n) ^ k := by
    intro k
    induction k with
    | zero =>
      intro _
      simp
    | succ r ih =>
      intro hr
      obtain ⟨hlo, hhi⟩ := ih (by omega)
      set acc : ℕ := (List.range r).foldl (fun acc _ => (acc * zOneF F n) / 2 ^ F) (2 ^ (2 * F - 2 * n))
      have hstep_eq : (List.range (r + 1)).foldl (fun acc _ => (acc * zOneF F n) / 2 ^ F) (2 ^ (2 * F - 2 * n)) =
          (acc * zOneF F n) / 2 ^ F := by
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      rw [hstep_eq]
      have hnd := nat_div_err (acc * zOneF F n) (by positivity : 0 < 2 ^ F)
      push_cast at hnd
      have hacc_ge : (9 / 10 : ℝ) * (2 : ℝ) ^ (2 * F - 2 * n) ≤ (acc : ℝ) := by
        have hZr : (1 : ℝ) ≤ (ZFun n) ^ r := one_le_pow₀ hZ1
        have hb := hbern r (by omega)
        have h1 : (9 / 10 : ℝ) * (2 : ℝ) ^ (2 * F - 2 * n) * 1 ≤ (1 - η) ^ r * (2 : ℝ) ^ (2 * F - 2 * n) * (ZFun n) ^ r :=
          mul_le_mul (mul_le_mul_of_nonneg_right hb (by positivity)) hZr zero_le_one (by positivity)
        linarith
      have hfloor_bd : (1 : ℝ) ≤ (η / 2) * (acc : ℝ) * ZFun n := by
        have h80 : 80 * (n : ℝ) ≤ (2 : ℝ) ^ (2 * F - 2 * n) := by exact_mod_cast hF2n
        have hacc_n : 72 * (n : ℝ) ≤ (acc : ℝ) := by nlinarith
        have hηacc : (1 : ℝ) ≤ (η / 2) * (acc : ℝ) := by
          dsimp only [η]
          have : (1 / (14 * (n : ℝ)) / 2) * (72 * (n : ℝ)) = 72 / 28 := by field_simp [hnR.ne']; ring
          have h1 := mul_le_mul_of_nonneg_left hacc_n (by positivity : (0 : ℝ) ≤ 1 / (14 * (n : ℝ)) / 2)
          linarith
        nlinarith [hZ1]
      constructor
      · have hprod_lo : (acc : ℝ) * ((1 - η / 2) * ZFun n) ≤ (acc : ℝ) * ((zOneF F n : ℝ) / 2 ^ F) :=
          mul_le_mul_of_nonneg_left hz_lo (Nat.cast_nonneg acc)
        have hcast_div : (acc : ℝ) * (zOneF F n : ℝ) / (2 : ℝ) ^ F = (acc : ℝ) * ((zOneF F n : ℝ) / 2 ^ F) := by ring
        have hstep_lo : (1 - η) * (acc : ℝ) * ZFun n ≤ (((acc * zOneF F n) / 2 ^ F : ℕ) : ℝ) := by
          linarith [hnd.2, hcast_div, hprod_lo, hfloor_bd]
        have hpow_lo : (1 - η) ^ (r + 1) * (2 : ℝ) ^ (2 * F - 2 * n) * (ZFun n) ^ (r + 1) =
            (1 - η) * ((1 - η) ^ r * (2 : ℝ) ^ (2 * F - 2 * n) * (ZFun n) ^ r) * ZFun n := by
          rw [pow_succ, pow_succ]; ring
        rw [hpow_lo]
        exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlo (by linarith)) hZ_pos.le).trans hstep_lo
      · have hcast_div : (acc : ℝ) * (zOneF F n : ℝ) / (2 : ℝ) ^ F = (acc : ℝ) * ((zOneF F n : ℝ) / 2 ^ F) := by ring
        have hstep_hi : (((acc * zOneF F n) / 2 ^ F : ℕ) : ℝ) ≤ (1 + η) * (acc : ℝ) * ZFun n := by
          have h1 := mul_le_mul_of_nonneg_left hz_hi (Nat.cast_nonneg acc)
          linarith [hnd.1, hcast_div]
        have hpow_hi : (1 + η) ^ (r + 1) * (2 : ℝ) ^ (2 * F - 2 * n) * (ZFun n) ^ (r + 1) =
            (1 + η) * ((1 + η) ^ r * (2 : ℝ) ^ (2 * F - 2 * n) * (ZFun n) ^ r) * ZFun n := by
          rw [pow_succ, pow_succ]; ring
        rw [hpow_hi]
        exact hstep_hi.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hhi (by positivity)) hZ_pos.le)
  obtain ⟨hlo, hhi⟩ := hind n le_rfl
  constructor
  · have hb := hbern n le_rfl
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hb (by positivity)) (by positivity)).trans hlo
  · have hexp_hi : (1 + η) ^ n ≤ (11 / 10 : ℝ) := by
      have h1 : (1 + η) ^ n ≤ (Real.exp η) ^ n :=
        pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp η]) n
      have h2 : (Real.exp η) ^ n = Real.exp (1 / 14) := by
        rw [← Real.exp_nat_mul]; congr 1; dsimp only [η]; field_simp [hnR.ne']
      have h3 : Real.exp (1 / 14) ≤ 11 / 10 := by
        have hneg := Real.add_one_le_exp (-(1 / 14 : ℝ))
        have hinv : Real.exp (1 / 14) * Real.exp (-(1 / 14)) = 1 := by rw [← Real.exp_add]; simp
        have hpos : 0 < Real.exp (1 / 14) := Real.exp_pos _
        nlinarith
      linarith
    exact hhi.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hexp_hi (by positivity)) (by positivity))

/-- **Master Log-Free Deterministic Class Index Spec (`classIdx_fNormF_spec`)**:
Eventually in `n`, taking `F = 11 * n / 5` (`2.2 n`), the purely integer-computed class index
`classIdx D (ZpowF F n) (fNormF n F F P w k φ, 0)` obeys BOTH:
1. `j < D → 2^{lamVal(k, φ)} < 2^{j + 2}` (feeds directly into `class_var_eventually`!), and
2. `0 < j → 2^{j - 1/4} ≤ 2^{lamVal(k, φ)}` (feeds directly into `lem31_sketch_threshold`!). -/
theorem classIdx_fNormF_spec :
    ∀ᶠ n : ℕ in atTop,
      let F := 11 * n / 5
      ∀ (P D : ℕ), 0 < P →
      ∀ (w : Fin n → ℕ) (k : ℕ) (φ : Fin n → ZMod (Qmod n)),
        let j := classIdx D (ZpowF F n) (fNormF n F F P w k φ, 0)
        (j < D → (2 : ℝ) ^ (lamVal n P (fun i => (w i : ℤ)) k φ) < (2 : ℝ) ^ (j + 2)) ∧
        (0 < j → (2 : ℝ) ^ ((j : ℝ) - 1 / 4) ≤ (2 : ℝ) ^ (lamVal n P (fun i => (w i : ℤ)) k φ)) := by
  -- Show polynomial factors are eventually dominated by `2^{11 n / 5 - n - 10} = 2^{6 n / 5 - 10}`
  have hpoly : ∀ᶠ n : ℕ in atTop,
      let F := 11 * n / 5
      12 ≤ F ∧ n ≤ F ∧ 4 * (Nat.log2 n + 1) ≤ F ∧
      200 * n ^ 3 ≤ 2 ^ F ∧ 80 * n ≤ 2 ^ (2 * F - 2 * n) ∧
      30 * (F : ℝ) / 2 ^ F ≤ 1 ∧
      (n : ℝ) * (2 * (n : ℝ) * (30 * (F : ℝ) / 2 ^ F + 7 * (n : ℝ) / 2 ^ F + 3 * (n : ℝ) / 2 ^ F) + 4 / 2 ^ F) ≤
        (2 : ℝ) ^ (-(n : ℝ) - 10) := by
    have htend : Tendsto (fun n : ℕ => ((1000 * n ^ 3 + 1000 : ℕ) : ℝ) / (2 : ℝ) ^ (n / 5)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun n : ℕ => ((n : ℝ) ^ 3) / (2 : ℝ) ^ (n / 5)) atTop (𝓝 0) := by
        have hr : (1 : ℝ) < (2 : ℝ) ^ (1 / 5 : ℝ) := Real.one_lt_rpow (by norm_num) (by norm_num)
        have hpow := (tendsto_pow_const_div_const_pow_of_one_lt 3 hr)
        refine squeeze_zero' (Eventually.of_forall fun _ => by positivity) ?_ (by simpa using hpow.const_mul 2)
        filter_upwards [eventually_ge_atTop 1] with n _
        have hexp : (n : ℝ) / 5 - 1 ≤ ((n / 5 : ℕ) : ℝ) := by
          have hdm := Nat.div_add_mod n 5
          have hml := Nat.mod_lt n (by norm_num : 0 < 5)
          have h1R : 5 * ((n / 5 : ℕ) : ℝ) + ((n % 5 : ℕ) : ℝ) = (n : ℝ) := by exact_mod_cast hdm
          have h2R : ((n % 5 : ℕ) : ℝ) < 5 := by exact_mod_cast hml
          linarith
        have hden : ((2 : ℝ) ^ (1 / 5 : ℝ)) ^ n / 2 ≤ (2 : ℝ) ^ (n / 5) := by
          calc ((2 : ℝ) ^ (1 / 5 : ℝ)) ^ n / 2
              = (2 : ℝ) ^ ((n : ℝ) / 5 - 1) := by
                rw [← Real.rpow_natCast ((2 : ℝ) ^ (1 / 5 : ℝ)), ← Real.rpow_mul (by norm_num),
                  Real.rpow_sub (by norm_num), Real.rpow_one]
                congr 2; ring
            _ ≤ (2 : ℝ) ^ (n / 5) := by
                rw [← Real.rpow_natCast]
                exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
        calc (n : ℝ) ^ 3 / (2 : ℝ) ^ (n / 5)
            ≤ (n : ℝ) ^ 3 / (((2 : ℝ) ^ (1 / 5 : ℝ)) ^ n / 2) :=
              div_le_div_of_nonneg_left (by positivity) (by positivity) hden
          _ = 2 * ((n : ℝ) ^ 3 / ((2 : ℝ) ^ (1 / 5 : ℝ)) ^ n) := by ring
          _ = 2 * ((n : ℝ) ^ 3 / ((2 : ℝ) ^ (5⁻¹ : ℝ)) ^ n) := by norm_num
      have h2 : Tendsto (fun n : ℕ => (1 : ℝ) / (2 : ℝ) ^ (n / 5)) atTop (𝓝 0) := by
        refine squeeze_zero' (Eventually.of_forall fun _ => by positivity) ?_ h1
        filter_upwards [eventually_ge_atTop 1] with n hn
        exact div_le_div_of_nonneg_right (one_le_pow₀ (by exact_mod_cast hn)) (by positivity)
      have heq : (fun n : ℕ => ((1000 * n ^ 3 + 1000 : ℕ) : ℝ) / (2 : ℝ) ^ (n / 5)) =
          (fun n : ℕ => 1000 * ((n : ℝ) ^ 3 / (2 : ℝ) ^ (n / 5)) + 1000 * ((1 : ℝ) / (2 : ℝ) ^ (n / 5))) := by
        funext n; push_cast; ring
      rw [heq]; simpa using (h1.const_mul 1000).add (h2.const_mul 1000)
    filter_upwards [eventually_ge_atTop 100, (tendsto_order.mp htend).2 (1 / 1024) (by norm_num)] with n hn hlt
    dsimp only
    have hF_ge : 2 * n + n / 5 ≤ 11 * n / 5 := by omega
    have hF_le : 11 * n / 5 ≤ 3 * n := by omega
    have h2F_ge : (2 : ℝ) ^ (2 * n) * (2 : ℝ) ^ (n / 5) ≤ (2 : ℝ) ^ (11 * n / 5) := by
      rw [← pow_add]; exact pow_le_pow_right₀ (by norm_num) hF_ge
    have hlog_le : 4 * (Nat.log2 n + 1) ≤ 11 * n / 5 := by
      have hlg : Nat.log2 n ≤ n / 4 := by
        by_contra hgt; push Not at hgt
        have hpow : 2 ^ (n / 4) ≤ n := (Nat.pow_le_pow_right (by norm_num) (by omega)).trans (Nat.log2_self_le (by omega))
        have hlin : ∀ m : ℕ, 16 ≤ m → 5 * m < 2 ^ m := by
          intro m hm; induction m, hm using Nat.le_induction with
          | base => norm_num
          | succ k hk ih => rw [pow_succ]; omega
        have hbig := hlin (n / 4) (by omega)
        omega
      omega
    have hsmall_pow : ((1000 * n ^ 3 + 1000 : ℕ) : ℝ) < (2 : ℝ) ^ (n / 5) / 1024 := by
      have := (div_lt_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ (n / 5))).mp hlt
      linarith
    push_cast at hsmall_pow
    have hsmall_n : (1000 * (n : ℝ) ^ 3 + 1000 : ℝ) ≤ (2 : ℝ) ^ (n / 5) / 1024 := hsmall_pow.le
    have h2n5_ge : 1024 * (1000 * (n : ℝ) ^ 3 + 1000) ≤ (2 : ℝ) ^ (n / 5) := by linarith
    have h2F_ge_n5 : (2 : ℝ) ^ (n / 5) ≤ (2 : ℝ) ^ (11 * n / 5) :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
    have hn_le_n2 : (n : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
    have hn_le_n3 : (n : ℝ) ≤ (n : ℝ) ^ 3 := by nlinarith
    refine ⟨by omega, by omega, hlog_le, ?_, ?_, ?_, ?_⟩
    · have : (200 * n ^ 3 : ℝ) ≤ (2 : ℝ) ^ (11 * n / 5) := by
        have : (0 : ℝ) ≤ (n : ℝ) ^ 3 := by positivity
        linarith
      exact_mod_cast this
    · have h2F2n : n / 5 ≤ 2 * (11 * n / 5) - 2 * n := by omega
      have hpow_le : (2 : ℝ) ^ (n / 5) ≤ (2 : ℝ) ^ (2 * (11 * n / 5) - 2 * n) :=
        pow_le_pow_right₀ (by norm_num) h2F2n
      have : (80 * n : ℝ) ≤ (2 : ℝ) ^ (2 * (11 * n / 5) - 2 * n) := by linarith
      exact_mod_cast this
    · rw [div_le_one (by positivity)]
      have hFR : ((11 * n / 5 : ℕ) : ℝ) ≤ 3 * (n : ℝ) := by exact_mod_cast hF_le
      linarith
    · have hFR : ((11 * n / 5 : ℕ) : ℝ) ≤ 3 * (n : ℝ) := by exact_mod_cast hF_le
      have hlin : 30 * ((11 * n / 5 : ℕ) : ℝ) + 7 * (n : ℝ) + 3 * (n : ℝ) ≤ 100 * (n : ℝ) := by linarith
      have hnum : (n : ℝ) * (2 * (n : ℝ) * (30 * ((11 * n / 5 : ℕ) : ℝ) + 7 * (n : ℝ) + 3 * (n : ℝ)) + 4) ≤
          1000 * (n : ℝ) ^ 3 + 1000 := by
        have hm := mul_le_mul_of_nonneg_left hlin (by positivity : (0 : ℝ) ≤ 2 * (n : ℝ) ^ 2)
        have hrew2 : (n : ℝ) * (2 * (n : ℝ) * (30 * ((11 * n / 5 : ℕ) : ℝ) + 7 * (n : ℝ) + 3 * (n : ℝ)) + 4) =
            2 * (n : ℝ) ^ 2 * (30 * ((11 * n / 5 : ℕ) : ℝ) + 7 * (n : ℝ) + 3 * (n : ℝ)) + 4 * (n : ℝ) := by ring
        have hrew3 : 2 * (n : ℝ) ^ 2 * (100 * (n : ℝ)) = 200 * (n : ℝ) ^ 3 := by ring
        linarith
      have hrew : (n : ℝ) * (2 * (n : ℝ) * (30 * ((11 * n / 5 : ℕ) : ℝ) / (2 : ℝ) ^ (11 * n / 5) +
            7 * (n : ℝ) / (2 : ℝ) ^ (11 * n / 5) + 3 * (n : ℝ) / (2 : ℝ) ^ (11 * n / 5)) +
            4 / (2 : ℝ) ^ (11 * n / 5)) =
          ((n : ℝ) * (2 * (n : ℝ) * (30 * ((11 * n / 5 : ℕ) : ℝ) + 7 * (n : ℝ) + 3 * (n : ℝ)) + 4)) /
            (2 : ℝ) ^ (11 * n / 5) := by ring
      rw [hrew]
      have h2m : (2 : ℝ) ^ (-(n : ℝ) - 10) = (1 / 1024 : ℝ) / (2 : ℝ) ^ n := by
        rw [sub_eq_add_neg, Real.rpow_add (by norm_num), Real.rpow_neg (by norm_num),
          Real.rpow_natCast, Real.rpow_neg (by norm_num), show (2 : ℝ) ^ (10 : ℝ) = 1024 by norm_num]
        ring
      rw [h2m, div_le_div_iff₀ (by positivity) (by positivity)]
      have h2n_ge : (2 : ℝ) ^ n ≤ (2 : ℝ) ^ (2 * n) := pow_le_pow_right₀ (by norm_num) (by omega)
      have hden_ge : (2 : ℝ) ^ n * (2 : ℝ) ^ (n / 5) ≤ (2 : ℝ) ^ (11 * n / 5) :=
        (mul_le_mul_of_nonneg_right h2n_ge (by positivity)).trans h2F_ge
      have h1 : (1000 * (n : ℝ) ^ 3 + 1000) * (2 : ℝ) ^ n ≤ (1 / 1024 : ℝ) * ((2 : ℝ) ^ n * (2 : ℝ) ^ (n / 5)) := by
        nlinarith [show (0 : ℝ) < (2 : ℝ) ^ n by positivity]
      nlinarith [show (0 : ℝ) < (2 : ℝ) ^ n by positivity]
  filter_upwards [eventually_ge_atTop 100, tail_rHs_le_epsR_eventually, hpoly] with n hn htail
    ⟨hF12, hFn, hQexp, hF3, hF2n, hsmall, hδ⟩
  dsimp only
  intro P D hP w k φ
  set F : ℕ := 11 * n / 5
  have hQL : Qmod n ∣ 2 ^ F := by
    unfold Qmod; exact Nat.pow_dvd_pow 2 hQexp
  have hZ := ZpowF_spec (by omega) hFn hF3 hF2n
  have hZpow_pos : 0 < ZpowF F n := by
    have hpos : (0 : ℝ) < (9 / 10 : ℝ) * (2 : ℝ) ^ (2 * F - 2 * n) * (ZFun n) ^ n := by
      have := ZFun_pos n; positivity
    have : (0 : ℝ) < (ZpowF F n : ℝ) := lt_of_lt_of_le hpos hZ.1
    exact_mod_cast this
  have hδ1 : (n : ℝ) * (2 * (n : ℝ) * (30 * (F : ℝ) / 2 ^ F + 7 * (n : ℝ) / 2 ^ F + 3 * (n : ℝ) / 2 ^ F) + 4 / 2 ^ F) ≤ 1 := by
    refine hδ.trans ?_
    have hneg : -(n : ℝ) - 10 ≤ 0 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    calc (2 : ℝ) ^ (-(n : ℝ) - 10) ≤ (2 : ℝ) ^ (0 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hneg
      _ = 1 := Real.rpow_zero 2
  have hf_err := (fNormF_err (by omega) hF12 (by omega) hP hQL hsmall w k φ hδ1).trans hδ
  -- Set `J : ℂ := ((∏ i, fFun n (xAngle ... i)) : ℂ)` and apply `Nufft.classIdx_spec`!
  set Pprod : ℝ := ∏ i : Fin n, fFun n (xAngle n P (fun m => (w m : ℤ)) k φ i)
  have hPprod_pos : 0 < Pprod := Finset.prod_pos fun i _ => fFun_pos htail _
  have hJ_err : ‖toC F (fNormF n F F P w k φ, 0) - ((2 : ℝ) ^ n : ℂ)⁻¹ * (Pprod : ℂ)‖ ≤ (2 : ℝ) ^ (-(n : ℝ) - 10) := by
    have h1 : toC F (fNormF n F F P w k φ, 0) = (((fNormF n F F P w k φ : ℝ) / 2 ^ F : ℝ) : ℂ) := by
      apply Complex.ext
      · simp only [toC, Complex.ofReal_re]
      · simp only [toC, Complex.ofReal_im, Int.cast_zero, zero_div]
    have h2 : ((2 : ℝ) ^ n : ℂ)⁻¹ * (Pprod : ℂ) = (((2 : ℝ) ^ (-(n : ℤ)) * Pprod : ℝ) : ℂ) := by
      rw [zpow_neg, zpow_natCast]; push_cast; rfl
    rw [h1, h2, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    exact hf_err
  have hspec := classIdx_spec (D := D) hFn hZpow_pos hZ.1 hZ.2 hJ_err
  have hlam_eq : ‖(Pprod : ℂ)‖ ^ 2 / (ZFun n) ^ n = (2 : ℝ) ^ (lamVal n P (fun m => (w m : ℤ)) k φ) := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hPprod_pos]
    unfold lamVal
    have hpos : ∀ i : Fin n, 0 < (fFun n (xAngle n P (fun m => (w m : ℤ)) k φ i)) ^ 2 / ZFun n := fun i =>
      div_pos (sq_pos_of_pos (fFun_pos htail _)) (ZFun_pos n)
    rw [Real.rpow_sum_of_pos (by norm_num)]
    have hfac : ∀ i : Fin n,
        (2 : ℝ) ^ Real.logb 2 ((fFun n (xAngle n P (fun m => (w m : ℤ)) k φ i)) ^ 2 / ZFun n) =
        (fFun n (xAngle n P (fun m => (w m : ℤ)) k φ i)) ^ 2 / ZFun n := fun i =>
      Real.rpow_logb (by norm_num) (by norm_num) (hpos i)
    rw [prod_congr rfl fun i _ => hfac i, Finset.prod_div_distrib, Finset.prod_pow,
      Finset.prod_const, card_univ, Fintype.card_fin]
  rw [hlam_eq] at hspec
  exact hspec

end SS.Fast.Harmonic

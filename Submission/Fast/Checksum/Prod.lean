import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Finite product laws

A law on `ι → Ω` that is a product of coordinate laws `μ i`. Expectations are finite sums. We prove the
coordinate marginals, the variance of a sum of centred coordinates, Chebyshev's inequality, and the change of
measure that underlies the coverage lemma of the checksum.
-/

open Finset Real

namespace SS.Fast.Checksum

variable {ι Ω : Type*} [Fintype ι] [DecidableEq ι] [Fintype Ω]

/-- Weight of a point under the product law. -/
def pw (μ : ι → Ω → ℝ) (ω : ι → Ω) : ℝ := ∏ i, μ i (ω i)

/-- Expectation under the product law. -/
def PE (μ : ι → Ω → ℝ) (f : (ι → Ω) → ℝ) : ℝ := ∑ ω, pw μ ω * f ω

structure IsLaw (μ : ι → Ω → ℝ) : Prop where
  nonneg : ∀ i x, 0 ≤ μ i x
  sum_one : ∀ i, ∑ x, μ i x = 1

omit [DecidableEq ι] in
theorem pw_nonneg {μ : ι → Ω → ℝ} (hμ : IsLaw μ) (ω : ι → Ω) : 0 ≤ pw μ ω :=
  prod_nonneg fun i _ => hμ.nonneg i _

theorem PE_prod (μ : ι → Ω → ℝ) (F : ι → Ω → ℝ) :
    PE μ (fun ω => ∏ i, F i (ω i)) = ∏ i, ∑ x, μ i x * F i x := by
  rw [Fintype.prod_sum (fun i x => μ i x * F i x), PE]
  refine sum_congr rfl fun ω _ => ?_
  rw [pw, ← prod_mul_distrib]

theorem PE_add (μ : ι → Ω → ℝ) (f g : (ι → Ω) → ℝ) : PE μ (fun ω => f ω + g ω) = PE μ f + PE μ g := by
  simp only [PE, mul_add, sum_add_distrib]

theorem PE_smul (μ : ι → Ω → ℝ) (c : ℝ) (f : (ι → Ω) → ℝ) : PE μ (fun ω => c * f ω) = c * PE μ f := by
  simp only [PE, mul_sum]; refine sum_congr rfl fun _ _ => by ring

theorem PE_sum {κ : Type*} (s : Finset κ) (μ : ι → Ω → ℝ) (f : κ → (ι → Ω) → ℝ) :
    PE μ (fun ω => ∑ k ∈ s, f k ω) = ∑ k ∈ s, PE μ (f k) := by
  simp only [PE, mul_sum]; rw [sum_comm]

theorem PE_mono {μ : ι → Ω → ℝ} (hμ : IsLaw μ) {f g : (ι → Ω) → ℝ} (h : ∀ ω, f ω ≤ g ω) :
    PE μ f ≤ PE μ g := sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (h ω) (pw_nonneg hμ ω)

theorem PE_one {μ : ι → Ω → ℝ} (hμ : IsLaw μ) : PE μ (fun _ => 1) = 1 := by
  have := PE_prod μ (fun _ _ => 1)
  simp only [prod_const_one, mul_one, hμ.sum_one, prod_const_one] at this
  exact this

theorem PE_const {μ : ι → Ω → ℝ} (hμ : IsLaw μ) (c : ℝ) : PE μ (fun _ => c) = c := by
  have := PE_smul μ c (fun _ => 1); simp only [mul_one] at this; rw [this, PE_one hμ, mul_one]

theorem PE_coord {μ : ι → Ω → ℝ} (hμ : IsLaw μ) (a : ι) (g : Ω → ℝ) :
    PE μ (fun ω => g (ω a)) = ∑ x, μ a x * g x := by
  have := PE_prod μ (fun i x => if i = a then g x else 1)
  simp only [prod_ite_eq', mem_univ, ite_true] at this
  rw [this, ← mul_prod_erase univ _ (mem_univ a),
    prod_eq_one fun i hi => by simp [ne_of_mem_erase hi, hμ.sum_one]]
  simp

theorem PE_coord2 {μ : ι → Ω → ℝ} (hμ : IsLaw μ) {a b : ι} (hab : a ≠ b) (g h : Ω → ℝ) :
    PE μ (fun ω => g (ω a) * h (ω b)) = (∑ x, μ a x * g x) * ∑ x, μ b x * h x := by
  have := PE_prod μ (fun i x => if i = a then g x else if i = b then h x else 1)
  have hb : b ∈ univ.erase a := mem_erase.2 ⟨hab.symm, mem_univ b⟩
  have e : ∀ ω : ι → Ω, ∏ i, (if i = a then g (ω i) else if i = b then h (ω i) else 1) =
      g (ω a) * h (ω b) := by
    intro ω
    rw [← mul_prod_erase univ _ (mem_univ a), ← mul_prod_erase _ _ hb,
      prod_eq_one fun i hi => by simp [ne_of_mem_erase hi, ne_of_mem_erase (mem_of_mem_erase hi)]]
    simp [hab.symm]
  simp only [e] at this
  rw [this, ← mul_prod_erase univ _ (mem_univ a), ← mul_prod_erase _ _ hb,
    prod_eq_one fun i hi => by simp [ne_of_mem_erase hi, ne_of_mem_erase (mem_of_mem_erase hi), hμ.sum_one]]
  simp [hab.symm]

/-- The variance of a sum of centred independent coordinates is the sum of the variances. -/
theorem PE_sq_sum {μ : ι → Ω → ℝ} (hμ : IsLaw μ) (X : ι → Ω → ℝ) (hc : ∀ i, ∑ x, μ i x * X i x = 0) :
    PE μ (fun ω => (∑ i, X i (ω i)) ^ 2) = ∑ i, ∑ x, μ i x * X i x ^ 2 := by
  have e : ∀ ω : ι → Ω, (∑ i, X i (ω i)) ^ 2 = ∑ i, ∑ k, X i (ω i) * X k (ω k) := by
    intro ω; rw [sq, sum_mul_sum]
  simp only [e]
  rw [PE_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [PE_sum, ← add_sum_erase _ _ (mem_univ i)]
  have h0 : ∑ k ∈ univ.erase i, PE μ (fun ω => X i (ω i) * X k (ω k)) = 0 := by
    refine sum_eq_zero fun k hk => ?_
    rw [PE_coord2 hμ (ne_of_mem_erase hk).symm, hc i, zero_mul]
  rw [h0, add_zero]
  have := PE_coord hμ i (fun x => X i x ^ 2)
  simp only [sq] at this ⊢
  exact this

/-- Chebyshev's inequality for a sum of centred coordinates. -/
theorem cheb {μ : ι → Ω → ℝ} (hμ : IsLaw μ) (X : ι → Ω → ℝ) (hc : ∀ i, ∑ x, μ i x * X i x = 0)
    {t : ℝ} (ht : 0 < t) :
    PE μ (fun ω => if t ≤ |∑ i, X i (ω i)| then 1 else 0) ≤ (∑ i, ∑ x, μ i x * X i x ^ 2) / t ^ 2 := by
  rw [le_div_iff₀ (by positivity), ← PE_sq_sum hμ X hc, mul_comm, ← PE_smul]
  refine PE_mono hμ fun ω => ?_
  split_ifs with h
  · rw [mul_one, ← sq_abs (∑ i, X i (ω i))]
    exact pow_le_pow_left₀ ht.le h 2
  · rw [mul_zero]; positivity

/-! Change of measure plus Chebyshev: the coverage inequality. -/

/-- The mean of a coordinate under a coordinate law. -/
def mean (ν : ι → Ω → ℝ) (X : ι → Ω → ℝ) (i : ι) : ℝ := ∑ x, ν i x * X i x

omit [Fintype ι] [DecidableEq ι] in
theorem abs_mean_le {ν : ι → Ω → ℝ} (hν : IsLaw ν) (X : ι → Ω → ℝ) {B : ℝ} (hX : ∀ i x, |X i x| ≤ B)
    (i : ι) : |mean ν X i| ≤ B := by
  unfold mean
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ x, |ν i x * X i x| ≤ ∑ x, ν i x * B := sum_le_sum fun x _ => by
        rw [abs_mul, abs_of_nonneg (hν.nonneg i x)]
        exact mul_le_mul_of_nonneg_left (hX i x) (hν.nonneg i x)
    _ = B := by rw [← sum_mul, hν.sum_one, one_mul]

theorem cheb_dev {ν : ι → Ω → ℝ} (hν : IsLaw ν) (X : ι → Ω → ℝ) {B t : ℝ} (ht : 0 < t)
    (hX : ∀ i x, |X i x| ≤ B) :
    PE ν (fun ω => if t ≤ |∑ i, (X i (ω i) - mean ν X i)| then 1 else 0) ≤
      Fintype.card ι * (2 * B) ^ 2 / t ^ 2 := by
  have hc : ∀ i, ∑ x, ν i x * (X i x - mean ν X i) = 0 := by
    intro i
    simp only [mul_sub, sum_sub_distrib, ← sum_mul, hν.sum_one, one_mul]
    rw [mean, sub_self]
  refine (cheb hν (fun i x => X i x - mean ν X i) hc ht).trans ?_
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  rw [show (Fintype.card ι : ℝ) * (2 * B) ^ 2 = ∑ _i : ι, (2 * B) ^ 2 by simp]
  refine sum_le_sum fun i _ => ?_
  have hm := abs_mean_le hν X hX i
  calc ∑ x, ν i x * (X i x - mean ν X i) ^ 2 ≤ ∑ x, ν i x * (2 * B) ^ 2 := sum_le_sum fun x _ => by
        refine mul_le_mul_of_nonneg_left ?_ (hν.nonneg i x)
        rw [← sq_abs]
        have : |X i x - mean ν X i| ≤ 2 * B := by
          have := abs_sub (X i x) (mean ν X i); linarith [hX i x]
        exact pow_le_pow_left₀ (abs_nonneg _) this 2
    _ = (2 * B) ^ 2 := by rw [← sum_mul, hν.sum_one, one_mul]

/-- **Coverage inequality.** Under the base law `μ`, both score sums reach their tilted means minus `t` with
probability at least `(1 - 3·d·(2B)²/t²)·2^{-(Σ mean L + t)}`, where `L` bounds the log-likelihood ratio. -/
theorem cover_ineq {μ ν : ι → Ω → ℝ} (hμ : IsLaw μ) (hν : IsLaw ν) (X Y L : ι → Ω → ℝ) {B t : ℝ}
    (ht : 0 < t) (hX : ∀ i x, |X i x| ≤ B) (hY : ∀ i x, |Y i x| ≤ B) (hL : ∀ i x, |L i x| ≤ B)
    (hLR : ∀ i x, ν i x ≤ μ i x * (2 : ℝ) ^ L i x) :
    (1 - 3 * (Fintype.card ι * (2 * B) ^ 2 / t ^ 2)) * (2 : ℝ) ^ (-(∑ i, mean ν L i + t)) ≤
      PE μ (fun ω => if ∑ i, mean ν X i - t ≤ ∑ i, X i (ω i) ∧ ∑ i, mean ν Y i - t ≤ ∑ i, Y i (ω i)
        then 1 else 0) := by
  set A : (ι → Ω) → Prop := fun ω => ∑ i, mean ν X i - t ≤ ∑ i, X i (ω i) ∧
    ∑ i, mean ν Y i - t ≤ ∑ i, Y i (ω i) ∧ ∑ i, L i (ω i) ≤ ∑ i, mean ν L i + t with hA
  classical
  -- probability of `A` under the tilted law
  have hnotA : ∀ ω, (if A ω then (0 : ℝ) else 1) ≤
      (if t ≤ |∑ i, (X i (ω i) - mean ν X i)| then 1 else 0) +
      (if t ≤ |∑ i, (Y i (ω i) - mean ν Y i)| then 1 else 0) +
      (if t ≤ |∑ i, (L i (ω i) - mean ν L i)| then 1 else 0) := by
    intro ω
    simp only [sum_sub_distrib]
    by_cases h : A ω
    · rw [if_pos h]; positivity
    · rw [if_neg h]
      simp only [hA, not_and_or, not_le] at h
      rcases h with h | h | h
      · have : t ≤ |∑ i, X i (ω i) - ∑ i, mean ν X i| := by
          rw [abs_sub_comm]; exact le_abs.2 (Or.inl (by linarith))
        rw [if_pos this]; split_ifs <;> norm_num
      · have : t ≤ |∑ i, Y i (ω i) - ∑ i, mean ν Y i| := by
          rw [abs_sub_comm]; exact le_abs.2 (Or.inl (by linarith))
        rw [if_pos this]; split_ifs <;> norm_num
      · have : t ≤ |∑ i, L i (ω i) - ∑ i, mean ν L i| := le_abs.2 (Or.inl (by linarith))
        rw [if_pos this]; split_ifs <;> norm_num
  have hPA : 1 - 3 * (Fintype.card ι * (2 * B) ^ 2 / t ^ 2) ≤ PE ν (fun ω => if A ω then 1 else 0) := by
    have h1 := PE_mono hν hnotA
    rw [PE_add, PE_add] at h1
    have e : PE ν (fun ω => if A ω then (0 : ℝ) else 1) = 1 - PE ν (fun ω => if A ω then 1 else 0) := by
      have := PE_add ν (fun ω => if A ω then (0 : ℝ) else 1) (fun ω => if A ω then 1 else 0)
      rw [show (fun ω => (if A ω then (0 : ℝ) else 1) + if A ω then 1 else 0) = fun _ => 1 by
        funext ω; split_ifs <;> norm_num, PE_one hν] at this
      linarith
    rw [e] at h1
    linarith [cheb_dev hν X ht hX, cheb_dev hν Y ht hY, cheb_dev hν L ht hL]
  -- change of measure on `A`
  have hpt : ∀ ω, (2 : ℝ) ^ (-(∑ i, mean ν L i + t)) * (pw ν ω * if A ω then 1 else 0) ≤
      pw μ ω * if ∑ i, mean ν X i - t ≤ ∑ i, X i (ω i) ∧ ∑ i, mean ν Y i - t ≤ ∑ i, Y i (ω i)
        then 1 else 0 := by
    intro ω
    by_cases h : A ω
    · rw [if_pos h, if_pos ⟨h.1, h.2.1⟩, mul_one, mul_one]
      have hle : pw ν ω ≤ pw μ ω * (2 : ℝ) ^ (∑ i, L i (ω i)) := by
        rw [rpow_sum_of_pos (by norm_num), pw, pw, ← prod_mul_distrib]
        exact Finset.prod_le_prod₀ (fun i _ => hν.nonneg i _) fun i _ => hLR i (ω i)
      have h2 : (2 : ℝ) ^ (-(∑ i, mean ν L i + t)) ≤ (2 : ℝ) ^ (-∑ i, L i (ω i)) :=
        rpow_le_rpow_of_exponent_le (by norm_num) (by linarith [h.2.2])
      have h3 : (2 : ℝ) ^ (-∑ i, L i (ω i)) * (2 : ℝ) ^ (∑ i, L i (ω i)) = 1 := by
        rw [← rpow_add (by norm_num), neg_add_cancel, rpow_zero]
      calc (2 : ℝ) ^ (-(∑ i, mean ν L i + t)) * pw ν ω
          ≤ (2 : ℝ) ^ (-∑ i, L i (ω i)) * (pw μ ω * (2 : ℝ) ^ (∑ i, L i (ω i))) :=
            mul_le_mul h2 hle (pw_nonneg hν ω) (by positivity)
        _ = pw μ ω := by rw [mul_comm (pw μ ω), ← mul_assoc, h3, one_mul]
    · rw [if_neg h, mul_zero, mul_zero]
      exact mul_nonneg (pw_nonneg hμ ω) (by split_ifs <;> norm_num)
  have hsum := sum_le_sum fun ω (_ : ω ∈ univ) => hpt ω
  rw [← mul_sum] at hsum
  calc (1 - 3 * (Fintype.card ι * (2 * B) ^ 2 / t ^ 2)) * (2 : ℝ) ^ (-(∑ i, mean ν L i + t))
      ≤ PE ν (fun ω => if A ω then 1 else 0) * (2 : ℝ) ^ (-(∑ i, mean ν L i + t)) :=
        mul_le_mul_of_nonneg_right hPA (by positivity)
    _ ≤ _ := by rw [mul_comm]; exact hsum

/-! Independence tools: restriction to a set of coordinates, reindexing, and disjoint blocks. -/

section Indep

theorem PE_restrict {μ : ι → Ω → ℝ} (hμ : IsLaw μ) (p : ι → Prop) [DecidablePred p]
    (G : ({i // p i} → Ω) → ℝ) :
    PE μ (fun ω => G (fun i => ω i)) = PE (fun i : {i // p i} => μ i) G := by
  unfold PE
  rw [← (Equiv.piEquivPiSubtypeProd p (fun _ => Ω)).symm.sum_comp, Fintype.sum_prod_type]
  refine sum_congr rfl fun a _ => ?_
  have e : ∀ b : {i // ¬p i} → Ω, pw μ ((Equiv.piEquivPiSubtypeProd p (fun _ => Ω)).symm (a, b)) =
      pw (fun i : {i // p i} => μ i) a * pw (fun i : {i // ¬p i} => μ i) b := by
    intro b
    rw [pw, ← Fintype.prod_subtype_mul_prod_subtype p]
    congr 1
    · refine prod_congr rfl fun i _ => ?_
      simp [Equiv.piEquivPiSubtypeProd, i.2]
    · refine prod_congr rfl fun i _ => ?_
      simp [Equiv.piEquivPiSubtypeProd, i.2]
  have hG : ∀ b : {i // ¬p i} → Ω,
      (fun i => ((Equiv.piEquivPiSubtypeProd p (fun _ => Ω)).symm (a, b)) i : {i // p i} → Ω) = a := by
    intro b; funext i; simp [Equiv.piEquivPiSubtypeProd, i.2]
  simp only [e, hG]
  rw [← sum_mul]
  have h1 : ∑ b : {i // ¬p i} → Ω, pw (fun i : {i // ¬p i} => μ i) b = 1 := by
    classical
    have := PE_one (μ := fun i : {i // ¬p i} => μ i) ⟨fun i x => hμ.nonneg i x, fun i => hμ.sum_one i⟩
    simpa [PE] using this
  rw [← mul_sum, h1, mul_one]

theorem PE_equiv {κ : Type*} [Fintype κ] [DecidableEq κ] (e : κ ≃ ι) (μ : ι → Ω → ℝ) (G : (ι → Ω) → ℝ) :
    PE μ G = PE (fun k => μ (e k)) (fun u => G (fun i => u (e.symm i))) := by
  unfold PE
  rw [← (e.arrowCongr (Equiv.refl Ω)).sum_comp]
  refine sum_congr rfl fun u _ => ?_
  have h1 : (e.arrowCongr (Equiv.refl Ω)) u = fun i => u (e.symm i) := by
    funext i; simp [Equiv.arrowCongr_apply]
  rw [h1]
  congr 1
  unfold pw
  exact (Fintype.prod_equiv e _ _ fun k => by simp).symm

theorem PE_curry {κ ι' : Type*} [Fintype κ] [Fintype ι'] [DecidableEq κ] [DecidableEq ι'] (μ : κ × ι' → Ω → ℝ)
    (F : κ → (ι' → Ω) → ℝ) :
    PE μ (fun ω => ∏ a, F a (fun i => ω (a, i))) = ∏ a, PE (fun i => μ (a, i)) (F a) := by
  unfold PE
  rw [Fintype.prod_sum (fun a (u : ι' → Ω) => pw (fun i => μ (a, i)) u * F a u)]
  refine Fintype.sum_equiv (Equiv.curry κ ι' Ω) _ _ fun ω => ?_
  rw [pw, Fintype.prod_prod_type, ← prod_mul_distrib]
  rfl

end Indep

theorem PE_inj {μ : ι → Ω → ℝ} (hμ : IsLaw μ) {D : Type*} [Fintype D] [DecidableEq D] (c : D → ι)
    (hc : Function.Injective c) (G : (D → Ω) → ℝ) :
    PE μ (fun ω => G (fun d => ω (c d))) = PE (fun d => μ (c d)) G := by
  classical
  have h1 := PE_restrict hμ (fun i => i ∈ Set.range c)
    (fun v => G (fun d => v ⟨c d, Set.mem_range_self d⟩))
  rw [h1]
  have h2 := PE_equiv (ι := {i // i ∈ Set.range c}) (Ω := Ω) (κ := D) (Equiv.ofInjective c hc)
    (fun i => μ i) (fun v => G fun d => v ⟨c d, Set.mem_range_self d⟩)
  rw [show (Set.fintypeRange c) = (Subtype.fintype (fun i => i ∈ Set.range c)) from
    Subsingleton.elim _ _] at h2
  refine h2.trans ?_
  congr 1
  funext u
  congr 1
  funext d
  show u ((Equiv.ofInjective c hc).symm ⟨c d, _⟩) = u d
  rw [show (⟨c d, Set.mem_range_self d⟩ : Set.range c) = Equiv.ofInjective c hc d from rfl,
    Equiv.symm_apply_apply]

theorem PE_blocks {μ : ι → Ω → ℝ} (hμ : IsLaw μ) {κ ι' : Type*} [Fintype κ] [Fintype ι'] [DecidableEq κ]
    [DecidableEq ι'] (c : κ × ι' → ι) (hc : Function.Injective c) (F : κ → (ι' → Ω) → ℝ) :
    PE μ (fun ω => ∏ a, F a (fun i => ω (c (a, i)))) = ∏ a, PE (fun i => μ (c (a, i))) (F a) := by
  have := PE_inj hμ c hc (fun u => ∏ a, F a (fun i => u (a, i)))
  rw [this, PE_curry]

theorem PE_prod_inj {μ : ι → Ω → ℝ} (hμ : IsLaw μ) {D : Type*} [Fintype D] [DecidableEq D] (c : D → ι)
    (hc : Function.Injective c) (F : D → Ω → ℝ) :
    PE μ (fun ω => ∏ d, F d (ω (c d))) = ∏ d, ∑ x, μ (c d) x * F d x := by
  have := PE_inj hμ c hc (fun u => ∏ d, F d (u d))
  rw [this, PE_prod]

/-- Exponential Markov: `P[s ≤ Σ X] ≤ 2^{-s} ∏_i E 2^{X_i}`. -/
theorem markov_exp {μ : ι → Ω → ℝ} (hμ : IsLaw μ) (X : ι → Ω → ℝ) (s : ℝ) :
    PE μ (fun ω => if s ≤ ∑ i, X i (ω i) then 1 else 0) ≤
      (2 : ℝ) ^ (-s) * ∏ i, ∑ x, μ i x * (2 : ℝ) ^ X i x := by
  rw [← PE_prod, ← PE_smul]
  refine PE_mono hμ fun ω => ?_
  rw [← rpow_sum_of_pos (by norm_num), ← rpow_add (by norm_num)]
  split_ifs with h
  · exact one_le_rpow (by norm_num) (by linarith)
  · positivity

end SS.Fast.Checksum

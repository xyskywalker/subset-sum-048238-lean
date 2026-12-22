import Submission.Fast.Alias.Binom
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-!
# Exact binomial entropy bounds and Liu §5 parameters (R2 & R3 generic)

1. `binom_max_term_ge`: elementary, zero-Stirling lower bound on the modal binomial coefficient:
   for `0 < p < 1` and `j* ≤ N` satisfying `(j* : ℝ) ≤ (N + 1) * p < (j* + 1 : ℝ)`,
   `(1 / (N + 1)) * p^{-j*} * (1 - p)^{-(N - j*)} ≤ C(N, j*)`.
2. `choose_shift_ge`: shifting `j` by `d` loses at most a polynomial factor `(N + 1)^d`.
3. `Liu5Param`: clean record of the rational/integer layer parameters `(m, m₁, m₂, j₁, j₂, K₁, K₂, K, a₁, R_k)`
   together with the exact `LM08-R3` parameter set (`τ = 4823794/10000000`, `η = 52325745/100000000`,
   `μ = 31909/100000`, `ρ = 17663/1000000`, `δ_M = 18/1000`, `r = 13593/10000`, `B₀ = 85423/100000`).
-/

open Finset Real

namespace SS.Fast.Liu5

/-- Adjacent binomial term ratio: `(j + 1) * C(N, j + 1) = (N - j) * C(N, j)`. -/
theorem choose_succ_mul (N j : ℕ) : (j + 1) * N.choose (j + 1) = (N - j) * N.choose j := by
  by_cases hj : j < N
  · have h := Nat.choose_succ_right_eq N j
    linarith
  · have h1 : N - j = 0 := by omega
    have h2 : N.choose (j + 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
    rw [h1, h2]; simp

/-- Unimodality of binomial probability terms `t(j) = C(N, j) p^j (1 - p)^(N - j)`:
`t(j) ≤ t(j + 1)` whenever `j + 1 ≤ (N + 1) * p`. -/
theorem binom_term_le_succ (N j : ℕ) (hj : j < N) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hstep : ((j + 1 : ℕ) : ℝ) ≤ ((N + 1 : ℕ) : ℝ) * p) :
    (N.choose j : ℝ) * p ^ j * (1 - p) ^ (N - j) ≤
      (N.choose (j + 1) : ℝ) * p ^ (j + 1) * (1 - p) ^ (N - (j + 1)) := by
  have hq0 : 0 < 1 - p := by linarith
  have hrel : ((j + 1 : ℕ) : ℝ) * (N.choose (j + 1) : ℝ) = ((N - j : ℕ) : ℝ) * (N.choose j : ℝ) := by
    exact_mod_cast choose_succ_mul N j
  have hj1_pos : (0 : ℝ) < (j + 1 : ℕ) := by positivity
  have hNj : ((N - j : ℕ) : ℝ) = (N : ℝ) - (j : ℝ) := by exact_mod_cast Nat.cast_sub (by omega : j ≤ N)
  have hcomp : ((j + 1 : ℕ) : ℝ) * (1 - p) ≤ ((N - j : ℕ) : ℝ) * p := by
    rw [hNj]; push_cast at hstep ⊢; linarith
  have he1 : N - j = (N - (j + 1)) + 1 := by omega
  rw [he1, pow_succ (1 - p), pow_succ p]
  have hmul : ((j + 1 : ℕ) : ℝ) * ((N.choose j : ℝ) * p ^ j * ((1 - p) ^ (N - (j + 1)) * (1 - p))) ≤
      ((j + 1 : ℕ) : ℝ) * ((N.choose (j + 1) : ℝ) * (p ^ j * p) * (1 - p) ^ (N - (j + 1))) := by
    have hL : ((j + 1 : ℕ) : ℝ) * ((N.choose j : ℝ) * p ^ j * ((1 - p) ^ (N - (j + 1)) * (1 - p))) =
        ((j + 1 : ℕ) : ℝ) * (1 - p) * ((N.choose j : ℝ) * p ^ j * (1 - p) ^ (N - (j + 1))) := by ring
    have hR : ((j + 1 : ℕ) : ℝ) * ((N.choose (j + 1) : ℝ) * (p ^ j * p) * (1 - p) ^ (N - (j + 1))) =
        ((N - j : ℕ) : ℝ) * p * ((N.choose j : ℝ) * p ^ j * (1 - p) ^ (N - (j + 1))) := by
      calc _ = (((j + 1 : ℕ) : ℝ) * (N.choose (j + 1) : ℝ)) * p * (p ^ j * (1 - p) ^ (N - (j + 1))) := by ring
        _ = (((N - j : ℕ) : ℝ) * (N.choose j : ℝ)) * p * (p ^ j * (1 - p) ^ (N - (j + 1))) := by rw [hrel]
        _ = _ := by ring
    rw [hL, hR]
    exact mul_le_mul_of_nonneg_right hcomp (by positivity)
  exact le_of_mul_le_mul_left hmul hj1_pos

/-- Unimodality downward: `t(j + 1) ≤ t(j)` whenever `(N + 1) * p ≤ j + 1`. -/
theorem binom_term_succ_le (N j : ℕ) (hj : j < N) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hstep : ((N + 1 : ℕ) : ℝ) * p ≤ ((j + 1 : ℕ) : ℝ)) :
    (N.choose (j + 1) : ℝ) * p ^ (j + 1) * (1 - p) ^ (N - (j + 1)) ≤
      (N.choose j : ℝ) * p ^ j * (1 - p) ^ (N - j) := by
  have hq0 : 0 < 1 - p := by linarith
  have hrel : ((j + 1 : ℕ) : ℝ) * (N.choose (j + 1) : ℝ) = ((N - j : ℕ) : ℝ) * (N.choose j : ℝ) := by
    exact_mod_cast choose_succ_mul N j
  have hj1_pos : (0 : ℝ) < (j + 1 : ℕ) := by positivity
  have hNj : ((N - j : ℕ) : ℝ) = (N : ℝ) - (j : ℝ) := by exact_mod_cast Nat.cast_sub (by omega : j ≤ N)
  have hcomp : ((N - j : ℕ) : ℝ) * p ≤ ((j + 1 : ℕ) : ℝ) * (1 - p) := by
    rw [hNj]; push_cast at hstep ⊢; linarith
  have he1 : N - j = (N - (j + 1)) + 1 := by omega
  rw [he1, pow_succ (1 - p), pow_succ p]
  have hmul : ((j + 1 : ℕ) : ℝ) * ((N.choose (j + 1) : ℝ) * (p ^ j * p) * (1 - p) ^ (N - (j + 1))) ≤
      ((j + 1 : ℕ) : ℝ) * ((N.choose j : ℝ) * p ^ j * ((1 - p) ^ (N - (j + 1)) * (1 - p))) := by
    have hL : ((j + 1 : ℕ) : ℝ) * ((N.choose (j + 1) : ℝ) * (p ^ j * p) * (1 - p) ^ (N - (j + 1))) =
        ((N - j : ℕ) : ℝ) * p * ((N.choose j : ℝ) * p ^ j * (1 - p) ^ (N - (j + 1))) := by
      calc _ = (((j + 1 : ℕ) : ℝ) * (N.choose (j + 1) : ℝ)) * p * (p ^ j * (1 - p) ^ (N - (j + 1))) := by ring
        _ = (((N - j : ℕ) : ℝ) * (N.choose j : ℝ)) * p * (p ^ j * (1 - p) ^ (N - (j + 1))) := by rw [hrel]
        _ = _ := by ring
    have hR : ((j + 1 : ℕ) : ℝ) * ((N.choose j : ℝ) * p ^ j * ((1 - p) ^ (N - (j + 1)) * (1 - p))) =
        ((j + 1 : ℕ) : ℝ) * (1 - p) * ((N.choose j : ℝ) * p ^ j * (1 - p) ^ (N - (j + 1))) := by ring
    rw [hL, hR]
    exact mul_le_mul_of_nonneg_right hcomp (by positivity)
  exact le_of_mul_le_mul_left hmul hj1_pos

/-- Elementary modal binomial lower bound (zero Stirling):
if `j* ≤ N` satisfies `j* ≤ (N + 1) * p ≤ j* + 1`, then
`1 ≤ (N + 1) * C(N, j*) * p^{j*} * (1 - p)^{N - j*}`. -/
theorem binom_max_term_ge (N jStar : ℕ) (hjN : jStar ≤ N) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hlo : (jStar : ℝ) ≤ ((N + 1 : ℕ) : ℝ) * p)
    (hhi : ((N + 1 : ℕ) : ℝ) * p ≤ ((jStar + 1 : ℕ) : ℝ)) :
    (1 : ℝ) ≤ ((N + 1 : ℕ) : ℝ) * ((N.choose jStar : ℝ) * p ^ jStar * (1 - p) ^ (N - jStar)) := by
  let t : ℕ → ℝ := fun j => (N.choose j : ℝ) * p ^ j * (1 - p) ^ (N - j)
  have hle_left : ∀ d, ∀ j, j + d = jStar → t j ≤ t jStar := by
    intro d
    induction d with
    | zero => intro j hj; rw [show j = jStar by omega]
    | succ d ih =>
      intro j hj
      have h1 : t j ≤ t (j + 1) := binom_term_le_succ N j (by omega) hp0 hp1
        (le_trans (by exact_mod_cast (show j + 1 ≤ jStar by omega)) hlo)
      exact h1.trans (ih (j + 1) (by omega))
  have hle_right : ∀ d, jStar + d ≤ N → t (jStar + d) ≤ t jStar := by
    intro d
    induction d with
    | zero => intro _; simp
    | succ d ih =>
      intro hd
      have h1 : t (jStar + d + 1) ≤ t (jStar + d) := binom_term_succ_le N (jStar + d) (by omega) hp0 hp1
        (hhi.trans (by exact_mod_cast (show jStar + 1 ≤ jStar + d + 1 by omega)))
      exact h1.trans (ih (by omega))
  have hall : ∀ j ∈ range (N + 1), t j ≤ t jStar := by
    intro j hj
    have hjlt : j ≤ N := by have := mem_range.mp hj; omega
    by_cases h : j ≤ jStar
    · exact hle_left (jStar - j) j (by omega)
    · have := hle_right (j - jStar) (by omega)
      rwa [show jStar + (j - jStar) = j by omega] at this
  have hsum : ∑ j ∈ range (N + 1), t j = 1 := by
    have h := add_pow p (1 - p) N
    rw [show p + (1 - p) = 1 by ring, one_pow] at h
    rw [h]
    refine sum_congr rfl fun j _ => by simp only [t]; ring
  calc (1 : ℝ) = ∑ j ∈ range (N + 1), t j := hsum.symm
    _ ≤ ∑ _j ∈ range (N + 1), t jStar := sum_le_sum hall
    _ = ((N + 1 : ℕ) : ℝ) * t jStar := by rw [sum_const, card_range, nsmul_eq_mul]

/-- Shifting a binomial index by 1 changes `C(N, j)` by at most a factor of `N + 1`. -/
theorem choose_le_mul_succ (N j : ℕ) (hj : j < N) :
    N.choose j ≤ (N + 1) * N.choose (j + 1) ∧ N.choose (j + 1) ≤ (N + 1) * N.choose j := by
  have h := choose_succ_mul N j
  constructor
  · have h1 : 1 ≤ N - j := by omega
    calc N.choose j ≤ (N - j) * N.choose j := Nat.le_mul_of_pos_left _ h1
      _ = (j + 1) * N.choose (j + 1) := h.symm
      _ ≤ (N + 1) * N.choose (j + 1) := Nat.mul_le_mul_right _ (by omega)
  · have h1 : 1 ≤ j + 1 := by omega
    calc N.choose (j + 1) ≤ (j + 1) * N.choose (j + 1) := Nat.le_mul_of_pos_left _ h1
      _ = (N - j) * N.choose j := h
      _ ≤ (N + 1) * N.choose j := Nat.mul_le_mul_right _ (by omega)

/-- Exact integer Liu §5 layer parameters for input size `n` and rational parameters
`(μ = μNum/μDen, ρ = ρNum/ρDen, B₀ = B0Num/B0Den ≈ 1 - h(ρ) - ρ)`. -/
structure Liu5Cfg where
  μNum : ℕ
  μDen : ℕ
  ρNum : ℕ
  ρDen : ℕ
  δNum : ℕ
  δDen : ℕ
  ηNum : ℕ
  ηDen : ℕ
  τNum : ℕ
  τDen : ℕ
  B0Num : ℕ
  B0Den : ℕ

/-- Concrete `LM08-R3` configuration targeting `SolvedInTime ((24119 : Rat) / 50000) = 0.48238`. -/
def cfgR3 : Liu5Cfg where
  μNum := 31909
  μDen := 100000
  ρNum := 17663
  ρDen := 1000000
  δNum := 18
  δDen := 1000
  ηNum := 52325745
  ηDen := 100000000
  τNum := 4823794
  τDen := 10000000
  B0Num := 85423
  B0Den := 100000

/-- Block size `m = ⌊μ n⌋`. -/
def mBlock (cfg : Liu5Cfg) (n : ℕ) : ℕ := cfg.μNum * n / cfg.μDen

/-- Layer split `m₁ = round(((1 - ρ) m - k) / (1 - 2ρ))` in pure `ℕ` arithmetic. -/
def m1Layer (cfg : Liu5Cfg) (m k : ℕ) : ℕ :=
  let num := (cfg.ρDen - cfg.ρNum) * m - cfg.ρDen * k
  let den := cfg.ρDen - 2 * cfg.ρNum
  (2 * num + den) / (2 * den)

/-- Exact modal flip count `j₁ = ⌊(m₁ + 1) * ρ⌋` and forced `j₂ = j₁ + (m - m₁) - k`. -/
def j1Layer (cfg : Liu5Cfg) (m k : ℕ) : ℕ :=
  ((m1Layer cfg m k + 1) * cfg.ρNum) / cfg.ρDen

def j2Layer (cfg : Liu5Cfg) (m k : ℕ) : ℕ :=
  j1Layer cfg m k + (m - m1Layer cfg m k) - k

/-- Balanced deterministic split `|E₁| ∈ [0, n - 3m]` of the leftover block `E` at layer `k`:
`e₁ = clamp(⌊f/2 - B₀ (m₁ - m/2)⌋, 0, f)` where `f = n - 3m`. -/
def e1Layer (cfg : Liu5Cfg) (n m k : ℕ) : ℕ :=
  let f := n - 3 * m
  let m1 := m1Layer cfg m k
  if 2 * m1 ≥ m then
    let shift := cfg.B0Num * (2 * m1 - m) / (2 * cfg.B0Den)
    if shift ≥ f / 2 then 0 else f / 2 - shift
  else
    let shift := cfg.B0Num * (m - 2 * m1) / (2 * cfg.B0Den)
    min f (f / 2 + shift)

/-- Trial count per layer `R_k = ⌈64 * (n + 1)² * C(m, k) / N_M⌉`. -/
def trialsLayer (n m k NM : ℕ) : ℕ :=
  (64 * (n + 1) ^ 2 * m.choose k + NM - 1) / NM

end SS.Fast.Liu5

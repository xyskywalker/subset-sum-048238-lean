import Submission.Fast.Liu5.Params
import Submission.Fast.Liu5.Cost
import Submission.Fast.Liu5.Coverage
import Submission.Fast.Harmonic.Cert
import Submission.Fast.Numbers.Asym

/-!
# Quantitative Rate Certificate for `LM08-R3` (`24119 / 50000 = 0.48238`)

Zero `Score.Pow` import: reuses the certified rational-exponent brackets from `Harmonic/Cert.lean`
directly for `cfgR3` (`μ = 31909/100000`, `ρ = 17663/1000000`, `δ_M = 18/1000`, `r = 13593/10000`,
`η = 52325745/100000000`, `τ = 4823794/10000000`, `B₀ = 85423/100000`) to establish:
1. Elementary binomial upper/lower bounds at `ρR3` and `2 * ρR3`.
2. Active-layer geometry (`m₁`, `j₁`, `j₂` feasibility, `k = j₁ + (m₂ - j₂)`, `1 ≤ K ≤ 2^{L0R3 n}`).
3. Expected retained list bounds on both sides (`≤ 2^{30} (n+1)^3 2^{0.4823790 n}`).
4. `Small` decay of all four Liu §5 error components at `capR3 n = 2^(4823794 * n / 10000000 + 1)`
   and `BmaxR3 n = 32 * n * 2^((1 / 2^23) * n)`.
-/

open Finset Real Filter SS.Fast.Harmonic SS.Fast.Numbers

namespace SS.Fast.Liu5

theorem two_rpow_mul_nat (x : ℝ) (k : ℕ) : (2 : ℝ) ^ (x * (k : ℝ)) = ((2 : ℝ) ^ x) ^ k := by
  rw [rpow_mul (by norm_num), rpow_natCast]

/-- Exact tight entropy brackets compatible with `Cert.lean`'s `10⁻⁷` `log₂(ρ)` / `log₂(1-ρ)` bounds. -/
noncomputable def HloB3 : ℝ := 12810975 / 100000000
noncomputable def HhiB3 : ℝ := 12810986 / 100000000

/-! ## Elementary binomial upper and lower bounds at `ρR3` and `2 * ρR3` -/

theorem choose_le_rhoR3_rpow (N j : ℕ) (hj : j ≤ N) :
    (N.choose j : ℝ) ≤ (2 : ℝ) ^ (HhiB3 * (N : ℝ) + 6 * |(j : ℝ) - ρR3 * (N : ℝ)|) := by
  have hp0 : (0 : ℝ) < ρR3 := by unfold ρR3; norm_num
  have hq0 : (0 : ℝ) < 1 - ρR3 := by unfold ρR3; norm_num
  have hterm : (N.choose j : ℝ) * ρR3 ^ j * (1 - ρR3) ^ (N - j) ≤ 1 := by
    have hsum := add_pow ρR3 (1 - ρR3) N
    rw [show ρR3 + (1 - ρR3) = 1 by ring, one_pow] at hsum
    have hle := single_le_sum (s := range (N + 1))
      (f := fun k => ρR3 ^ k * (1 - ρR3) ^ (N - k) * (N.choose k : ℝ))
      (fun k _ => by positivity) (mem_range.mpr (by omega : j < N + 1))
    linarith [show (N.choose j : ℝ) * ρR3 ^ j * (1 - ρR3) ^ (N - j) =
      ρR3 ^ j * (1 - ρR3) ^ (N - j) * (N.choose j : ℝ) by ring]
  have hp_pow : (2 : ℝ) ^ (-(58231258 / 10000000 : ℝ) * (j : ℝ)) ≤ ρR3 ^ j := by
    rw [two_rpow_mul_nat]; exact pow_le_pow_left₀ (by positivity) rhoR3_ge_rpow j
  have hq_pow : (2 : ℝ) ^ (-(257101 / 10000000 : ℝ) * ((N - j : ℕ) : ℝ)) ≤ (1 - ρR3) ^ (N - j) := by
    rw [two_rpow_mul_nat]; exact pow_le_pow_left₀ (by positivity) one_sub_rhoR3_ge_rpow (N - j)
  have hprod : (N.choose j : ℝ) *
      (2 : ℝ) ^ (-(58231258 / 10000000 : ℝ) * (j : ℝ) + -(257101 / 10000000 : ℝ) * ((N - j : ℕ) : ℝ)) ≤ 1 := by
    rw [rpow_add (by norm_num)]
    have h1 := mul_le_mul hp_pow hq_pow (by positivity) (by positivity)
    have h2 := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (N.choose j))
    linarith [show (N.choose j : ℝ) * ρR3 ^ j * (1 - ρR3) ^ (N - j) =
      (N.choose j : ℝ) * (ρR3 ^ j * (1 - ρR3) ^ (N - j)) by ring]
  have hNj : ((N - j : ℕ) : ℝ) = (N : ℝ) - (j : ℝ) := Nat.cast_sub hj
  have hpos : (0 : ℝ) < (2 : ℝ) ^ (-(58231258 / 10000000 : ℝ) * (j : ℝ) +
      -(257101 / 10000000 : ℝ) * ((N - j : ℕ) : ℝ)) := by positivity
  have hdiv : (N.choose j : ℝ) ≤ (2 : ℝ) ^ (-(-(58231258 / 10000000 : ℝ) * (j : ℝ) +
      -(257101 / 10000000 : ℝ) * ((N - j : ℕ) : ℝ))) := by
    rw [rpow_neg (by norm_num), ← one_div]
    exact (le_div_iff₀ hpos).mpr hprod
  refine hdiv.trans (rpow_le_rpow_of_exponent_le (by norm_num) ?_)
  rw [hNj]
  have habs := neg_abs_le ((j : ℝ) - ρR3 * (N : ℝ))
  have habs2 := le_abs_self ((j : ℝ) - ρR3 * (N : ℝ))
  unfold HhiB3 ρR3 at *
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  linarith

theorem choose_le_two_rhoR3_rpow (m s : ℕ) (hs : s ≤ m) :
    (m.choose s : ℝ) ≤ (2 : ℝ) ^ (H2hiR3 * (m : ℝ) + 5 * |(s : ℝ) - 2 * ρR3 * (m : ℝ)|) := by
  have hp0 : (0 : ℝ) < 2 * ρR3 := by unfold ρR3; norm_num
  have hq0 : (0 : ℝ) < 1 - 2 * ρR3 := by unfold ρR3; norm_num
  have hterm : (m.choose s : ℝ) * (2 * ρR3) ^ s * (1 - 2 * ρR3) ^ (m - s) ≤ 1 := by
    have hsum := add_pow (2 * ρR3) (1 - 2 * ρR3) m
    rw [show 2 * ρR3 + (1 - 2 * ρR3) = 1 by ring, one_pow] at hsum
    have hle := single_le_sum (s := range (m + 1))
      (f := fun k => (2 * ρR3) ^ k * (1 - 2 * ρR3) ^ (m - k) * (m.choose k : ℝ))
      (fun k _ => by positivity) (mem_range.mpr (by omega : s < m + 1))
    linarith [show (m.choose s : ℝ) * (2 * ρR3) ^ s * (1 - 2 * ρR3) ^ (m - s) =
      (2 * ρR3) ^ s * (1 - 2 * ρR3) ^ (m - s) * (m.choose s : ℝ) by ring]
  have hp_pow : (2 : ℝ) ^ (-(48231258 / 10000000 : ℝ) * (s : ℝ)) ≤ (2 * ρR3) ^ s := by
    rw [two_rpow_mul_nat]; exact pow_le_pow_left₀ (by positivity) two_rhoR3_ge_rpow s
  have hq_pow : (2 : ℝ) ^ (-(518867 / 10000000 : ℝ) * ((m - s : ℕ) : ℝ)) ≤ (1 - 2 * ρR3) ^ (m - s) := by
    rw [two_rpow_mul_nat]; exact pow_le_pow_left₀ (by positivity) one_sub_two_rhoR3_ge_rpow (m - s)
  have hprod : (m.choose s : ℝ) *
      (2 : ℝ) ^ (-(48231258 / 10000000 : ℝ) * (s : ℝ) + -(518867 / 10000000 : ℝ) * ((m - s : ℕ) : ℝ)) ≤ 1 := by
    rw [rpow_add (by norm_num)]
    have h1 := mul_le_mul hp_pow hq_pow (by positivity) (by positivity)
    have h2 := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (m.choose s))
    linarith [show (m.choose s : ℝ) * (2 * ρR3) ^ s * (1 - 2 * ρR3) ^ (m - s) =
      (m.choose s : ℝ) * ((2 * ρR3) ^ s * (1 - 2 * ρR3) ^ (m - s)) by ring]
  have hms : ((m - s : ℕ) : ℝ) = (m : ℝ) - (s : ℝ) := Nat.cast_sub hs
  have hpos : (0 : ℝ) < (2 : ℝ) ^ (-(48231258 / 10000000 : ℝ) * (s : ℝ) +
      -(518867 / 10000000 : ℝ) * ((m - s : ℕ) : ℝ)) := by positivity
  have hdiv : (m.choose s : ℝ) ≤ (2 : ℝ) ^ (-(-(48231258 / 10000000 : ℝ) * (s : ℝ) +
      -(518867 / 10000000 : ℝ) * ((m - s : ℕ) : ℝ))) := by
    rw [rpow_neg (by norm_num), ← one_div]
    exact (le_div_iff₀ hpos).mpr hprod
  refine hdiv.trans (rpow_le_rpow_of_exponent_le (by norm_num) ?_)
  rw [hms]
  have habs := neg_abs_le ((s : ℝ) - 2 * ρR3 * (m : ℝ))
  have habs2 := le_abs_self ((s : ℝ) - 2 * ρR3 * (m : ℝ))
  unfold H2hiR3 ρR3 at *
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  linarith

theorem choose_modalR3_ge_rpow (N : ℕ) (hN : 1 ≤ N) :
    let jStar := (N + 1) * 17663 / 1000000
    (2 : ℝ) ^ (HloB3 * (N : ℝ) - 7) ≤ ((N + 1 : ℕ) : ℝ) * (N.choose jStar : ℝ) := by
  intro jStar
  have hjN : jStar ≤ N := by
    have h1 := Nat.mul_div_le ((N + 1) * 17663) 1000000
    change 1000000 * jStar ≤ (N + 1) * 17663 at h1
    omega
  have hlo : (jStar : ℝ) ≤ ((N + 1 : ℕ) : ℝ) * ρR3 := by
    unfold ρR3; dsimp only [jStar]
    rw [mul_div_assoc', le_div_iff₀ (by norm_num)]
    exact_mod_cast Nat.div_mul_le_self ((N + 1) * 17663) 1000000
  have hhi : ((N + 1 : ℕ) : ℝ) * ρR3 ≤ ((jStar + 1 : ℕ) : ℝ) := by
    unfold ρR3; dsimp only [jStar]
    rw [mul_div_assoc', div_le_iff₀ (by norm_num)]
    have hlt := Nat.lt_div_mul_add (a := (N + 1) * 17663) (show 0 < 1000000 by norm_num)
    have hR : (((N + 1) * 17663 : ℕ) : ℝ) < (((N + 1) * 17663 / 1000000 : ℕ) : ℝ) * 1000000 + 1000000 := by
      exact_mod_cast hlt
    push_cast at hR ⊢; linarith
  have hmax := binom_max_term_ge N jStar hjN (by unfold ρR3; norm_num) (by unfold ρR3; norm_num) hlo hhi
  have hp_pow : ρR3 ^ jStar ≤ (2 : ℝ) ^ (-(58231257 / 10000000 : ℝ) * (jStar : ℝ)) := by
    rw [two_rpow_mul_nat]; exact pow_le_pow_left₀ (by unfold ρR3; norm_num) rhoR3_le_rpow jStar
  have hq_pow : (1 - ρR3) ^ (N - jStar) ≤ (2 : ℝ) ^ (-(257100 / 10000000 : ℝ) * ((N - jStar : ℕ) : ℝ)) := by
    rw [two_rpow_mul_nat]; exact pow_le_pow_left₀ (by unfold ρR3; norm_num) one_sub_rhoR3_le_rpow (N - jStar)
  have hprod : (1 : ℝ) ≤ ((N + 1 : ℕ) : ℝ) * (N.choose jStar : ℝ) *
      (2 : ℝ) ^ (-(58231257 / 10000000 : ℝ) * (jStar : ℝ) +
        -(257100 / 10000000 : ℝ) * ((N - jStar : ℕ) : ℝ)) := by
    rw [rpow_add (by norm_num)]
    have h1 := mul_le_mul hp_pow hq_pow (by unfold ρR3; positivity) (by positivity)
    have h2 := mul_le_mul_of_nonneg_left h1 (mul_nonneg (Nat.cast_nonneg (N + 1)) (Nat.cast_nonneg (N.choose jStar)))
    linarith [show ((N + 1 : ℕ) : ℝ) * ((N.choose jStar : ℝ) * ρR3 ^ jStar * (1 - ρR3) ^ (N - jStar)) =
      ((N + 1 : ℕ) : ℝ) * (N.choose jStar : ℝ) * (ρR3 ^ jStar * (1 - ρR3) ^ (N - jStar)) by ring]
  have hpos : (0 : ℝ) < (2 : ℝ) ^ (-(58231257 / 10000000 : ℝ) * (jStar : ℝ) +
      -(257100 / 10000000 : ℝ) * ((N - jStar : ℕ) : ℝ)) := by positivity
  have hge : (2 : ℝ) ^ (-(-(58231257 / 10000000 : ℝ) * (jStar : ℝ) +
      -(257100 / 10000000 : ℝ) * ((N - jStar : ℕ) : ℝ))) ≤
      ((N + 1 : ℕ) : ℝ) * (N.choose jStar : ℝ) := by
    rw [rpow_neg (by norm_num), ← one_div]
    exact (div_le_iff₀ hpos).mpr (by linarith)
  refine (rpow_le_rpow_of_exponent_le (by norm_num) ?_).trans hge
  have hNj : ((N - jStar : ℕ) : ℝ) = (N : ℝ) - (jStar : ℝ) := Nat.cast_sub hjN
  rw [hNj]
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  unfold HloB3
  unfold ρR3 at hlo hhi
  push_cast at hlo hhi
  linarith

theorem choose_near_modalR3_ge_rpow (N j : ℕ) (hN : 10 ≤ N) (hjN : j ≤ N)
    (hnear : Int.natAbs ((j : ℤ) - (((N + 1) * 17663 / 1000000 : ℕ) : ℤ)) ≤ 2) :
    (2 : ℝ) ^ (HloB3 * (N : ℝ) - 7) ≤ ((N + 1 : ℕ) : ℝ) ^ 3 * (N.choose j : ℝ) := by
  set jStar := (N + 1) * 17663 / 1000000
  have hbase := choose_modalR3_ge_rpow N (by omega)
  have hshift : N.choose jStar ≤ (N + 1) ^ 2 * N.choose j := by
    have hjS : jStar ≤ N := by
      have h1 := Nat.mul_div_le ((N + 1) * 17663) 1000000
      change 1000000 * jStar ≤ (N + 1) * 17663 at h1
      clear * - hN h1; omega
    have hcase : jStar = j ∨ jStar = j + 1 ∨ jStar = j + 2 ∨ j = jStar + 1 ∨ j = jStar + 2 := by
      clear * - hnear; omega
    rcases hcase with h | h | h | h | h
    · rw [h]; exact Nat.le_mul_of_pos_left _ (by positivity)
    · have h1 := (choose_le_mul_succ N j (by omega)).2
      rw [h]
      calc N.choose (j + 1) ≤ (N + 1) * N.choose j := h1
        _ ≤ (N + 1) ^ 2 * N.choose j := Nat.mul_le_mul_right _ (by nlinarith)
    · have h1 := (choose_le_mul_succ N (j + 1) (by omega)).2
      have h2 := (choose_le_mul_succ N j (by omega)).2
      rw [h]
      calc N.choose (j + 2) ≤ (N + 1) * N.choose (j + 1) := h1
        _ ≤ (N + 1) * ((N + 1) * N.choose j) := Nat.mul_le_mul_left _ h2
        _ = (N + 1) ^ 2 * N.choose j := by ring
    · have h1 := (choose_le_mul_succ N jStar (by omega)).1
      rw [h]
      calc N.choose jStar ≤ (N + 1) * N.choose (jStar + 1) := h1
        _ ≤ (N + 1) ^ 2 * N.choose (jStar + 1) := Nat.mul_le_mul_right _ (by nlinarith)
    · have h1 := (choose_le_mul_succ N jStar (by omega)).1
      have h2 := (choose_le_mul_succ N (jStar + 1) (by omega)).1
      rw [h]
      calc N.choose jStar ≤ (N + 1) * N.choose (jStar + 1) := h1
        _ ≤ (N + 1) * ((N + 1) * N.choose (jStar + 2)) := Nat.mul_le_mul_left _ h2
        _ = (N + 1) ^ 2 * N.choose (jStar + 2) := by ring
  have hshiftR : (N.choose jStar : ℝ) ≤ ((N + 1 : ℕ) : ℝ) ^ 2 * (N.choose j : ℝ) := by exact_mod_cast hshift
  calc (2 : ℝ) ^ (HloB3 * (N : ℝ) - 7)
      ≤ ((N + 1 : ℕ) : ℝ) * (N.choose jStar : ℝ) := hbase
    _ ≤ ((N + 1 : ℕ) : ℝ) * (((N + 1 : ℕ) : ℝ) ^ 2 * (N.choose j : ℝ)) :=
        mul_le_mul_of_nonneg_left hshiftR (Nat.cast_nonneg _)
    _ = ((N + 1 : ℕ) : ℝ) ^ 3 * (N.choose j : ℝ) := by ring

/-! ## Active-layer geometry for `cfgR3` -/

/-- Prime bit-width `L0R3 n = ⌊ηR3 * n⌋ + 1` (matches `Harmonic.L0R3` verbatim). -/
def L0R3 (n : ℕ) : ℕ := 52325745 * n / 100000000 + 1

/-- Liu §5 online cap `capR3 n = 2^(⌊TR3 * n⌋ + 1)`. -/
def capR3 (n : ℕ) : ℕ := 2 ^ (4823794 * n / 10000000 + 1)

/-- Maximum bad-prime weight `sR3 m = 2 * ⌊ρR3 * m⌋ + 8`. -/
def sR3 (m : ℕ) : ℕ := 2 * (17663 * m / 1000000) + 8

/-- Active-layer predicate: `k ≤ m` and `2^(m - ⌊δ_M n⌋) ≤ (m + 1) C(m, k)`. -/
def activeLayerR3 (n k : ℕ) : Prop :=
  let m := mBlock cfgR3 n
  k ≤ m ∧ 2 ^ (m - 18 * n / 1000) ≤ (m + 1) * m.choose k

/-- Shared `choose_mul_r_pow_abs_le` corollary for `cfgR3`:
`C(m, k) ≤ 2^((1 + lgRmixHiR3) * m - lgRloR3 * |2k - m|)`. -/
theorem choose_le_rR3_rpow (m k : ℕ) (hk : k ≤ m) :
    (m.choose k : ℝ) ≤
      (2 : ℝ) ^ ((1 + lgRmixHiR3) * (m : ℝ) - lgRloR3 * (Int.natAbs ((2 * (k : ℤ)) - (m : ℤ)) : ℝ)) := by
  have h1 := choose_mul_r_pow_abs_le m k hk (show (0 : ℝ) < rR3 by unfold rR3; norm_num)
  have h2 : (rR3 + rR3⁻¹) ^ m = (2 : ℝ) ^ m * ((rR3 + rR3⁻¹) / 2) ^ m := by
    rw [← mul_pow]; congr 1; ring
  rw [h2] at h1
  have h3 : ((rR3 + rR3⁻¹) / 2) ^ m ≤ (2 : ℝ) ^ (lgRmixHiR3 * (m : ℝ)) := by
    rw [two_rpow_mul_nat]
    exact pow_le_pow_left₀ (by unfold rR3; positivity) rR3_mix_le_rpow m
  set dk := Int.natAbs ((2 * (k : ℤ)) - (m : ℤ))
  have h4 : (2 : ℝ) ^ (lgRloR3 * (dk : ℝ)) ≤ rR3 ^ dk := by
    rw [two_rpow_mul_nat]; exact pow_le_pow_left₀ (by positivity) rR3_ge_rpow dk
  have hmul : (m.choose k : ℝ) * (2 : ℝ) ^ (lgRloR3 * (dk : ℝ)) ≤
      (2 : ℝ) ^ ((1 + lgRmixHiR3) * (m : ℝ)) := by
    rw [add_mul, one_mul, rpow_add (by norm_num), rpow_natCast]
    exact (mul_le_mul_of_nonneg_left h4 (Nat.cast_nonneg _)).trans
      (h1.trans (mul_le_mul_of_nonneg_left h3 (by positivity)))
  rw [rpow_sub (by norm_num)]
  exact (le_div_iff₀ (by positivity)).mpr hmul

theorem activeLayerR3_dev (n k : ℕ) (hn : 100000 ≤ n) (hact : activeLayerR3 n k) :
    100 * Int.natAbs ((2 * (k : ℤ)) - (mBlock cfgR3 n : ℤ)) ≤ 29 * mBlock cfgR3 n := by
  set m := mBlock cfgR3 n with hm_def
  obtain ⟨hkm, hCk⟩ := hact
  have hm_eq : m = 31909 * n / 100000 := rfl
  have hm_ge : 31909 ≤ m := by omega
  set d := Int.natAbs ((2 * (k : ℤ)) - (m : ℤ))
  have hCk_ub := choose_le_rR3_rpow m k hkm
  have hCkR : (2 : ℝ) ^ (m - 18 * n / 1000) ≤ ((m + 1 : ℕ) : ℝ) * (m.choose k : ℝ) := by
    exact_mod_cast hCk
  have hm1_pow : (m + 1 : ℕ) ≤ 2 ^ (m / 1000) := by
    have haux : ∀ t : ℕ, 20 ≤ t → 1000 * t + 1001 ≤ 2 ^ t := by
      intro t ht
      induction t, ht using Nat.le_induction with
      | base => norm_num
      | succ t ht ih => rw [pow_succ]; omega
    have := haux (m / 1000) (by omega)
    omega
  have hm1R : ((m + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ ((m / 1000 : ℕ) : ℝ) := by
    rw [rpow_natCast]; exact_mod_cast hm1_pow
  have hcomb : (2 : ℝ) ^ ((m - 18 * n / 1000 : ℕ) : ℝ) ≤
      (2 : ℝ) ^ (((m / 1000 : ℕ) : ℝ) + ((1 + lgRmixHiR3) * (m : ℝ) - lgRloR3 * (d : ℝ))) := by
    rw [rpow_add (by norm_num), rpow_natCast]
    exact hCkR.trans (mul_le_mul hm1R hCk_ub (Nat.cast_nonneg _) (by positivity))
  have hexp : ((m - 18 * n / 1000 : ℕ) : ℝ) ≤
      ((m / 1000 : ℕ) : ℝ) + ((1 + lgRmixHiR3) * (m : ℝ) - lgRloR3 * (d : ℝ)) :=
    (Real.rpow_le_rpow_left_iff (by norm_num : (1 : ℝ) < 2)).mp hcomb
  have hsub : ((m - 18 * n / 1000 : ℕ) : ℝ) = (m : ℝ) - ((18 * n / 1000 : ℕ) : ℝ) :=
    Nat.cast_sub (by omega : 18 * n / 1000 ≤ m)
  rw [hsub] at hexp
  have hd_nat : 18 * n / 1000 ≤ 565 * m / 10000 := by
    have h1 := Nat.mul_div_le (18 * n) 1000
    have h2 : 31909 * n < 100000 * (m + 1) := by
      rw [hm_eq]; exact Nat.lt_mul_div_succ _ (by norm_num)
    have h3 : 565 * m < 10000 * (565 * m / 10000 + 1) :=
      Nat.lt_mul_div_succ _ (by norm_num)
    clear * - hn h1 h2 h3; omega
  have hd_R : ((18 * n / 1000 : ℕ) : ℝ) ≤ 565 / 10000 * (m : ℝ) := by
    have h1' : ((18 * n / 1000 : ℕ) : ℝ) ≤ ((565 * m / 10000 : ℕ) : ℝ) := by exact_mod_cast hd_nat
    have h2' : ((565 * m / 10000 : ℕ) : ℝ) ≤ (565 * (m : ℝ)) / 10000 := by
      have := Nat.cast_div_le (α := ℝ) (m := 565 * m) (n := 10000)
      push_cast at this; exact this
    linarith
  have hm1000 : ((m / 1000 : ℕ) : ℝ) ≤ (m : ℝ) / 1000 := by
    have := Nat.cast_div_le (α := ℝ) (m := m) (n := 1000)
    push_cast at this; exact this
  unfold lgRloR3 lgRmixHiR3 at hexp
  have hfinal : (100 : ℝ) * (d : ℝ) ≤ 29 * (m : ℝ) := by linarith
  exact_mod_cast hfinal

theorem activeLayerR3_params (n k : ℕ) (hn : 100000 ≤ n) (hact : activeLayerR3 n k) :
    let m := mBlock cfgR3 n
    let m₁ := m1Layer cfgR3 m k
    let m₂ := m - m₁
    let j₁ := j1Layer cfgR3 m k
    let j₂ := j2Layer cfgR3 m k
    m₁ ≤ m ∧ 34 * m / 100 ≤ m₁ ∧ m₁ ≤ 66 * m / 100 ∧
      j₁ ≤ m₁ ∧ j₁ ≤ k ∧ j₂ ≤ m₂ ∧
      k = j₁ + (m₂ - j₂) ∧
      2 * (j₁ + j₂) ≤ sR3 m ∧
      Int.natAbs ((j₂ : ℤ) - (((m₂ + 1) * 17663 / 1000000 : ℕ) : ℤ)) ≤ 2 ∧
      10000 * Int.natAbs ((2 * (m₁ : ℤ)) - (m : ℤ)) ≤ 10367 * Int.natAbs ((2 * (k : ℤ)) - (m : ℤ)) + 20000 := by
  have hdev := activeLayerR3_dev n k hn hact
  have hkm : k ≤ mBlock cfgR3 n := hact.1
  have hm_ge : 31909 ≤ mBlock cfgR3 n := by dsimp only [mBlock, cfgR3]; omega
  generalize hm_eq : mBlock cfgR3 n = m at hdev hkm hm_ge ⊢
  clear hm_eq hact hn
  -- Step 1: Bound `k` from `hdev`
  have hk_lo : 71 * m ≤ 200 * k := by omega
  have hk_hi : 200 * k ≤ 129 * m := by omega
  -- Step 2: Abstract `m₁` via its exact division bracket (so `omega` never unfolds 10^6 div!)
  have hm1_def : m1Layer cfgR3 m k = (2 * (982337 * m - 1000000 * k) + 964674) / 1929348 := by
    unfold m1Layer cfgR3; norm_num
  have hj1_def : j1Layer cfgR3 m k = (m1Layer cfgR3 m k + 1) * 17663 / 1000000 := by
    unfold j1Layer cfgR3; rfl
  have hm1_mul_lo : 1929348 * m1Layer cfgR3 m k ≤ 2 * (982337 * m - 1000000 * k) + 964674 := by
    rw [hm1_def]; exact Nat.mul_div_le _ _
  have hm1_mul_hi : 2 * (982337 * m - 1000000 * k) + 964674 < 1929348 * (m1Layer cfgR3 m k + 1) := by
    rw [hm1_def]; exact Nat.lt_mul_div_succ _ (by norm_num)
  have hj1_lo : 1000000 * j1Layer cfgR3 m k ≤ (m1Layer cfgR3 m k + 1) * 17663 := by
    rw [hj1_def]; exact Nat.mul_div_le _ _
  have hj1_hi : (m1Layer cfgR3 m k + 1) * 17663 < 1000000 * (j1Layer cfgR3 m k + 1) := by
    rw [hj1_def]; exact Nat.lt_mul_div_succ _ (by norm_num)
  have hj2_def : j2Layer cfgR3 m k = j1Layer cfgR3 m k + (m - m1Layer cfgR3 m k) - k := rfl
  have hs0_hi : 17663 * m < 1000000 * (17663 * m / 1000000 + 1) :=
    Nat.lt_mul_div_succ _ (by norm_num)
  have hj2s_lo : 1000000 * ((m - m1Layer cfgR3 m k + 1) * 17663 / 1000000) ≤ (m - m1Layer cfgR3 m k + 1) * 17663 :=
    Nat.mul_div_le _ _
  have hj2s_hi : (m - m1Layer cfgR3 m k + 1) * 17663 < 1000000 * ((m - m1Layer cfgR3 m k + 1) * 17663 / 1000000 + 1) :=
    Nat.lt_mul_div_succ _ (by norm_num)
  have h34_le : 100 * (34 * m / 100) ≤ 34 * m := Nat.mul_div_le _ _
  have h66_hi : 66 * m < 100 * (66 * m / 100 + 1) :=
    Nat.lt_mul_div_succ _ (by norm_num)
  dsimp only [sR3]
  rw [hj2_def]
  generalize m1Layer cfgR3 m k = m₁ at hm1_mul_lo hm1_mul_hi hj1_lo hj1_hi hj2s_lo hj2s_hi ⊢
  generalize j1Layer cfgR3 m k = j₁ at hj1_lo hj1_hi ⊢
  generalize (m - m₁ + 1) * 17663 / 1000000 = j2s at hj2s_lo hj2s_hi ⊢
  generalize 17663 * m / 1000000 = s0 at hs0_hi ⊢
  generalize 34 * m / 100 = m34 at h34_le ⊢
  generalize 66 * m / 100 = m66 at h66_hi ⊢
  have hnum_pos : 1000000 * k ≤ 982337 * m := by linarith only [hk_hi]
  have hm1_z1 : (1929348 : ℤ) * (m₁ : ℤ) ≤ 2 * (982337 * (m : ℤ) - 1000000 * (k : ℤ)) + 964674 := by
    have hsub : ((982337 * m - 1000000 * k : ℕ) : ℤ) = 982337 * (m : ℤ) - 1000000 * (k : ℤ) := by
      rw [Int.ofNat_sub hnum_pos]; push_cast; rfl
    have hle : ((1929348 * m₁ : ℕ) : ℤ) ≤ ((2 * (982337 * m - 1000000 * k) + 964674 : ℕ) : ℤ) :=
      Int.ofNat_le.mpr hm1_mul_lo
    push_cast at hle; rw [hsub] at hle; exact hle
  have hm1_z2 : 2 * (982337 * (m : ℤ) - 1000000 * (k : ℤ)) + 964674 < (1929348 : ℤ) * ((m₁ : ℤ) + 1) := by
    have hsub : ((982337 * m - 1000000 * k : ℕ) : ℤ) = 982337 * (m : ℤ) - 1000000 * (k : ℤ) := by
      rw [Int.ofNat_sub hnum_pos]; push_cast; rfl
    have hlt : ((2 * (982337 * m - 1000000 * k) + 964674 : ℕ) : ℤ) < ((1929348 * (m₁ + 1) : ℕ) : ℤ) :=
      Int.ofNat_lt.mpr hm1_mul_hi
    push_cast at hlt; rw [hsub] at hlt; exact hlt
  have hm_geZ : (31909 : ℤ) ≤ (m : ℤ) := by exact_mod_cast hm_ge
  have hk_loZ : (71 : ℤ) * (m : ℤ) ≤ 200 * (k : ℤ) := by exact_mod_cast hk_lo
  have hk_hiZ : (200 : ℤ) * (k : ℤ) ≤ 129 * (m : ℤ) := by exact_mod_cast hk_hi
  have h34Z : (100 : ℤ) * (m34 : ℤ) ≤ 34 * (m : ℤ) := by exact_mod_cast h34_le
  have h66Z : (66 : ℤ) * (m : ℤ) < 100 * ((m66 : ℤ) + 1) := by exact_mod_cast h66_hi
  have hm1_le : m₁ ≤ m := by exact_mod_cast (show (m₁ : ℤ) ≤ (m : ℤ) by linarith only [hm1_z1, hk_loZ, hm_geZ])
  have hm1_lo : m34 ≤ m₁ := by exact_mod_cast (show (m34 : ℤ) ≤ (m₁ : ℤ) by linarith only [hm1_z2, hk_hiZ, h34Z, hm_geZ])
  have hm1_hi : m₁ ≤ m66 := by exact_mod_cast (show (m₁ : ℤ) ≤ (m66 : ℤ) by linarith only [hm1_z1, hk_loZ, h66Z, hm_geZ])
  have hj1_z1 : (1000000 : ℤ) * (j₁ : ℤ) ≤ ((m₁ : ℤ) + 1) * 17663 := by exact_mod_cast hj1_lo
  have hj1_z2 : ((m₁ : ℤ) + 1) * 17663 < (1000000 : ℤ) * ((j₁ : ℤ) + 1) := by exact_mod_cast hj1_hi
  have hj2s_z1 : (1000000 : ℤ) * (j2s : ℤ) ≤ ((m : ℤ) - (m₁ : ℤ) + 1) * 17663 := by
    have hsub : ((m - m₁ : ℕ) : ℤ) = (m : ℤ) - (m₁ : ℤ) := Int.ofNat_sub hm1_le
    have hle : ((1000000 * j2s : ℕ) : ℤ) ≤ (((m - m₁ + 1) * 17663 : ℕ) : ℤ) := Int.ofNat_le.mpr hj2s_lo
    push_cast at hle; rw [hsub] at hle; exact hle
  have hj2s_z2 : ((m : ℤ) - (m₁ : ℤ) + 1) * 17663 < (1000000 : ℤ) * ((j2s : ℤ) + 1) := by
    have hsub : ((m - m₁ : ℕ) : ℤ) = (m : ℤ) - (m₁ : ℤ) := Int.ofNat_sub hm1_le
    have hlt : (((m - m₁ + 1) * 17663 : ℕ) : ℤ) < ((1000000 * (j2s + 1) : ℕ) : ℤ) := Int.ofNat_lt.mpr hj2s_hi
    push_cast at hlt; rw [hsub] at hlt; exact hlt
  have hs0_z : (17663 : ℤ) * (m : ℤ) < (1000000 : ℤ) * ((s0 : ℤ) + 1) := by exact_mod_cast hs0_hi
  have hm1_nn : (0 : ℤ) ≤ (m₁ : ℤ) := Int.natCast_nonneg _
  have hj1_le_m1 : j₁ ≤ m₁ := by exact_mod_cast (show (j₁ : ℤ) ≤ (m₁ : ℤ) by linarith only [hj1_z1, hm1_nn])
  have hj1_le_k : j₁ ≤ k := by exact_mod_cast (show (j₁ : ℤ) ≤ (k : ℤ) by linarith only [hj1_z1, hm1_z1, hk_loZ, hm_geZ])
  have hj1m2_ge_k : k ≤ j₁ + (m - m₁) := by
    have hsub : ((m - m₁ : ℕ) : ℤ) = (m : ℤ) - (m₁ : ℤ) := Int.ofNat_sub hm1_le
    have : (k : ℤ) ≤ (j₁ : ℤ) + ((m - m₁ : ℕ) : ℤ) := by rw [hsub]; linarith only [hm1_z1, hj1_z2, hk_loZ, hm_geZ]
    exact_mod_cast this
  have hj2_le_m2 : j₁ + (m - m₁) - k ≤ m - m₁ := by clear * - hj1_le_k; omega
  have hk_eq : k = j₁ + (m - m₁ - (j₁ + (m - m₁) - k)) := by clear * - hj1_le_k hj1m2_ge_k; omega
  have h7 : ((j₁ + (m - m₁) - k : ℕ) : ℤ) = (j₁ : ℤ) + (m : ℤ) - (m₁ : ℤ) - (k : ℤ) := by
    have hsub : ((m - m₁ : ℕ) : ℤ) = (m : ℤ) - (m₁ : ℤ) := Int.ofNat_sub hm1_le
    rw [Int.ofNat_sub hj1m2_ge_k, Nat.cast_add, hsub]; ring
  have hlo : (-2 : ℤ) ≤ (j₁ : ℤ) + (m : ℤ) - (m₁ : ℤ) - (k : ℤ) - (j2s : ℤ) := by
    linarith only [hm1_z1, hj1_z2, hj2s_z1]
  have hhi : (j₁ : ℤ) + (m : ℤ) - (m₁ : ℤ) - (k : ℤ) - (j2s : ℤ) ≤ 2 := by
    linarith only [hm1_z2, hj1_z1, hj2s_z2]
  have hnear2 : Int.natAbs (((j₁ + (m - m₁) - k : ℕ) : ℤ) - (j2s : ℤ)) ≤ 2 := by
    rw [h7]
    have habs : |(j₁ : ℤ) + (m : ℤ) - (m₁ : ℤ) - (k : ℤ) - (j2s : ℤ)| ≤ 2 := abs_le.mpr ⟨hlo, hhi⟩
    rw [← Int.natCast_natAbs] at habs
    exact_mod_cast habs
  have hs_bd : 2 * (j₁ + (j₁ + (m - m₁) - k)) ≤ 2 * s0 + 8 := by
    have hle : (2 : ℤ) * ((j₁ : ℤ) + ((j₁ + (m - m₁) - k : ℕ) : ℤ)) ≤ 2 * (s0 : ℤ) + 8 := by
      rw [h7]; linarith only [hj1_z1, hj2s_z1, hs0_z, hhi]
    exact_mod_cast hle
  have hdev_m1 : 10000 * Int.natAbs ((2 * (m₁ : ℤ)) - (m : ℤ)) ≤ 10367 * Int.natAbs ((2 * (k : ℤ)) - (m : ℤ)) + 20000 := by
    have h3 : |(964674 : ℤ) * (2 * (m₁ : ℤ) - (m : ℤ))| ≤ 1000000 * |(2 * (k : ℤ)) - (m : ℤ)| + 964674 := by
      rw [abs_le]
      constructor
      · have h1 := neg_abs_le ((2 * (k : ℤ)) - (m : ℤ))
        have h2 := le_abs_self ((2 * (k : ℤ)) - (m : ℤ))
        linarith only [hm1_z2, h1, h2]
      · have h1 := neg_abs_le ((2 * (k : ℤ)) - (m : ℤ))
        have h2 := le_abs_self ((2 * (k : ℤ)) - (m : ℤ))
        linarith only [hm1_z1, h1, h2]
    have h4 : (964674 : ℤ) * |(2 * (m₁ : ℤ)) - (m : ℤ)| ≤ 1000000 * |(2 * (k : ℤ)) - (m : ℤ)| + 964674 := by
      rwa [abs_mul, abs_of_pos (by norm_num : (0 : ℤ) < 964674)] at h3
    have h5 : (10000 : ℤ) * |(2 * (m₁ : ℤ)) - (m : ℤ)| ≤ 10367 * |(2 * (k : ℤ)) - (m : ℤ)| + 20000 := by
      have habs_nn : (0 : ℤ) ≤ |(2 * (k : ℤ)) - (m : ℤ)| := abs_nonneg _
      have habs_nn2 : (0 : ℤ) ≤ |(2 * (m₁ : ℤ)) - (m : ℤ)| := abs_nonneg _
      linarith only [h4, habs_nn, habs_nn2]
    rw [← Int.natCast_natAbs, ← Int.natCast_natAbs] at h5
    exact_mod_cast h5
  exact ⟨hm1_le, hm1_lo, hm1_hi, hj1_le_m1, hj1_le_k, hj2_le_m2, hk_eq, hs_bd, hnear2, hdev_m1⟩

theorem activeLayerR3_K_bounds (n k : ℕ) (hn : 100000 ≤ n) (hact : activeLayerR3 n k) :
    let m := mBlock cfgR3 n
    let m₁ := m1Layer cfgR3 m k
    let m₂ := m - m₁
    let j₁ := j1Layer cfgR3 m k
    let j₂ := j2Layer cfgR3 m k
    let K := m₁.choose j₁ * m₂.choose j₂
    1 ≤ K ∧ K ≤ 2 ^ L0R3 n ∧
      2 ^ j₁ * m₁.choose j₁ ≤ 2 ^ m₁ ∧ 2 ^ j₂ * m₂.choose j₂ ≤ 2 ^ m₂ := by
  intro m m₁ m₂ j₁ j₂ K
  have hp := activeLayerR3_params n k hn hact
  change m₁ ≤ m ∧ 34 * m / 100 ≤ m₁ ∧ m₁ ≤ 66 * m / 100 ∧
      j₁ ≤ m₁ ∧ j₁ ≤ k ∧ j₂ ≤ m₂ ∧
      k = j₁ + (m₂ - j₂) ∧
      2 * (j₁ + j₂) ≤ sR3 m ∧
      Int.natAbs ((j₂ : ℤ) - (((m₂ + 1) * 17663 / 1000000 : ℕ) : ℤ)) ≤ 2 ∧
      10000 * Int.natAbs ((2 * (m₁ : ℤ)) - (m : ℤ)) ≤ 10367 * Int.natAbs ((2 * (k : ℤ)) - (m : ℤ)) + 20000 at hp
  obtain ⟨hm1, hm1lo, hm1hi, hj1, _, hj2, _, _, hnear2, _⟩ := hp
  have hm_eq : m = 31909 * n / 100000 := rfl
  have hm2_eq : m₂ = m - m₁ := rfl
  have hK1 : 1 ≤ K := Nat.mul_pos (Nat.choose_pos hj1) (Nat.choose_pos hj2)
  have hD_aux : ∀ (N j : ℕ), 10000 ≤ N → j ≤ N → 1000000 * j ≤ 18500 * N + 3000000 →
      2 ^ j * N.choose j ≤ 2 ^ N := by
    intro N j hN hj hjb
    have hC := choose_le_rhoR3_rpow N j hj
    have hR : (2 : ℝ) ^ j * (N.choose j : ℝ) ≤ (2 : ℝ) ^ (N : ℝ) := by
      have hmul : (2 : ℝ) ^ j * (N.choose j : ℝ) ≤
          (2 : ℝ) ^ ((j : ℝ) + (HhiB3 * (N : ℝ) + 6 * |(j : ℝ) - ρR3 * (N : ℝ)|)) := by
        rw [rpow_add (by norm_num), rpow_natCast]
        exact mul_le_mul_of_nonneg_left hC (by positivity)
      refine hmul.trans (rpow_le_rpow_of_exponent_le (by norm_num) ?_)
      have hjbR : 1000000 * (j : ℝ) ≤ 18500 * (N : ℝ) + 3000000 := by exact_mod_cast hjb
      have hN0 : (10000 : ℝ) ≤ N := by exact_mod_cast hN
      have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
      unfold HhiB3 ρR3
      rcases le_or_gt (j : ℝ) (17663 / 1000000 * (N : ℝ)) with hle | hgt
      · rw [abs_of_nonpos (by linarith)]; linarith
      · rw [abs_of_pos (by linarith)]; linarith
    rw [rpow_natCast] at hR
    exact_mod_cast hR
  have hm1_ge : 10000 ≤ m₁ := by clear * - hn hm_eq hm1lo; omega
  have hm2_ge : 10000 ≤ m₂ := by clear * - hn hm_eq hm1 hm1hi hm2_eq; omega
  have hj1_eq : j₁ = (m₁ + 1) * 17663 / 1000000 := rfl
  have hD1 : 2 ^ j₁ * m₁.choose j₁ ≤ 2 ^ m₁ := hD_aux m₁ j₁ hm1_ge hj1 (by
    have h1 := Nat.mul_div_le ((m₁ + 1) * 17663) 1000000
    rw [← hj1_eq] at h1; clear * - h1; omega)
  have hD2 : 2 ^ j₂ * m₂.choose j₂ ≤ 2 ^ m₂ := hD_aux m₂ j₂ hm2_ge hj2 (by
    have h1 := Nat.mul_div_le ((m₂ + 1) * 17663) 1000000
    generalize (m₂ + 1) * 17663 / 1000000 = j2s at hnear2 h1
    clear * - hnear2 h1; omega)
  have hKL0 : K ≤ 2 ^ L0R3 n := by
    have hK_m : K ≤ 2 ^ m := by
      calc K = m₁.choose j₁ * m₂.choose j₂ := rfl
        _ ≤ (2 ^ j₁ * m₁.choose j₁) * (2 ^ j₂ * m₂.choose j₂) :=
            Nat.mul_le_mul (Nat.le_mul_of_pos_left _ (by positivity)) (Nat.le_mul_of_pos_left _ (by positivity))
        _ ≤ 2 ^ m₁ * 2 ^ m₂ := Nat.mul_le_mul hD1 hD2
        _ = 2 ^ m := by rw [← pow_add, show m₁ + m₂ = m by clear * - hm1 hm2_eq; omega]
    refine hK_m.trans (Nat.pow_le_pow_right (by norm_num) ?_)
    unfold L0R3
    have h1 := Nat.mul_div_le (31909 * n) 100000
    have h2 : 52325745 * n < 100000000 * (52325745 * n / 100000000 + 1) :=
      Nat.lt_mul_div_succ _ (by norm_num)
    rw [← hm_eq] at h1
    clear * - h1 h2; omega
  exact ⟨hK1, hKL0, hD1, hD2⟩

/-! ## Clipping regime characterization for `e1Layer cfgR3` -/

private theorem e1LayerR3_cases (n m k : ℕ) (_hm1 : m1Layer cfgR3 m k ≤ m) :
    let f := n - 3 * m
    let m₁ := m1Layer cfgR3 m k
    let e₁ := e1Layer cfgR3 n m k
    let e₂ := f - e₁
    e₁ ≤ f ∧
    (((e₁ : ℝ) ≤ (f : ℝ) / 2 - (85423 / 100000 : ℝ) * ((m₁ : ℝ) - (m : ℝ) / 2) + 2 ∧
      (e₂ : ℝ) ≤ (f : ℝ) / 2 + (85423 / 100000 : ℝ) * ((m₁ : ℝ) - (m : ℝ) / 2) + 2) ∨
     (e₁ = 0 ∧ 2 * m₁ ≥ m ∧ (f : ℝ) / 2 ≤ (85423 / 100000 : ℝ) * ((m₁ : ℝ) - (m : ℝ) / 2) + 2) ∨
     (e₁ = f ∧ 2 * m₁ < m ∧ (f : ℝ) / 2 ≤ (85423 / 100000 : ℝ) * ((m : ℝ) / 2 - (m₁ : ℝ)) + 2)) := by
  intro f m₁ e₁ e₂
  have he1_def : e₁ =
      if 2 * m₁ ≥ m then
        let sh := 85423 * (2 * m₁ - m) / 200000
        if sh ≥ f / 2 then 0 else f / 2 - sh
      else
        min f (f / 2 + 85423 * (m - 2 * m₁) / 200000) := by
    dsimp only [e₁, m₁, f, e1Layer, cfgR3]; norm_num
  have he1_le_f : e₁ ≤ f := by
    rw [he1_def]
    split_ifs
    · dsimp only; split_ifs <;> [exact Nat.zero_le _; exact Nat.sub_le_of_le_add (by omega)]
    · exact min_le_left _ _
  have he2_R : (e₂ : ℝ) = (f : ℝ) - (e₁ : ℝ) := Nat.cast_sub he1_le_f
  have hf2_lo : (f : ℝ) / 2 - 1 ≤ ((f / 2 : ℕ) : ℝ) := by
    have hlt := Nat.lt_div_mul_add (a := f) (show 0 < 2 by norm_num)
    have hR : (f : ℝ) < ((f / 2 : ℕ) : ℝ) * 2 + 2 := by exact_mod_cast hlt
    linarith
  have hf2_hi : ((f / 2 : ℕ) : ℝ) ≤ (f : ℝ) / 2 := by
    have := Nat.cast_div_le (α := ℝ) (m := f) (n := 2); push_cast at this; exact this
  refine ⟨he1_le_f, ?_⟩
  by_cases hge : 2 * m₁ ≥ m
  · have he1_ge : e₁ = if 85423 * (2 * m₁ - m) / 200000 ≥ f / 2 then 0 else f / 2 - 85423 * (2 * m₁ - m) / 200000 := by
      rw [he1_def, ite_eq_left_iff.mpr (fun h => absurd hge h)]
    set sh := 85423 * (2 * m₁ - m) / 200000
    have hsub' : ((2 * m₁ - m : ℕ) : ℝ) = 2 * (m₁ : ℝ) - (m : ℝ) := by
      have := Nat.cast_sub (R := ℝ) (show m ≤ 2 * m₁ by clear * - hge; omega); push_cast at this; exact this
    have hsh_hi : (sh : ℝ) ≤ (85423 : ℝ) * (2 * (m₁ : ℝ) - (m : ℝ)) / 200000 := by
      have h1 := Nat.cast_div_le (α := ℝ) (m := 85423 * (2 * m₁ - m)) (n := 200000)
      push_cast at h1; rw [hsub'] at h1; exact h1
    have hsh_lo : (85423 : ℝ) * (2 * (m₁ : ℝ) - (m : ℝ)) / 200000 - 1 ≤ (sh : ℝ) := by
      have hlt := Nat.lt_div_mul_add (a := 85423 * (2 * m₁ - m)) (show 0 < 200000 by norm_num)
      have hR : ((85423 * (2 * m₁ - m) : ℕ) : ℝ) < (sh : ℝ) * 200000 + 200000 := by exact_mod_cast hlt
      push_cast at hR; rw [hsub'] at hR; linarith
    by_cases hclip : sh ≥ f / 2
    · right; left
      have he1_0 : e₁ = 0 := by rw [he1_ge, ite_eq_left_iff.mpr (fun h => absurd hclip h)]
      have hclipR : ((f / 2 : ℕ) : ℝ) ≤ (sh : ℝ) := by exact_mod_cast hclip
      exact ⟨he1_0, hge, by linarith⟩
    · left
      have he1_val : e₁ = f / 2 - sh := by rw [he1_ge, ite_eq_right_iff.mpr (fun h => absurd h hclip)]
      have he1R : (e₁ : ℝ) = ((f / 2 : ℕ) : ℝ) - (sh : ℝ) := by
        rw [he1_val]; exact Nat.cast_sub (by clear * - hclip; omega : sh ≤ f / 2)
      rw [he2_R, he1R]; constructor <;> linarith
  · have he1_lt : e₁ = min f (f / 2 + 85423 * (m - 2 * m₁) / 200000) := by
      rw [he1_def, ite_eq_right_iff.mpr (fun h => absurd h hge)]
    set sh := 85423 * (m - 2 * m₁) / 200000
    have hsub' : ((m - 2 * m₁ : ℕ) : ℝ) = (m : ℝ) - 2 * (m₁ : ℝ) := by
      have := Nat.cast_sub (R := ℝ) (show 2 * m₁ ≤ m by clear * - hge; omega); push_cast at this; exact this
    have hsh_hi : (sh : ℝ) ≤ (85423 : ℝ) * ((m : ℝ) - 2 * (m₁ : ℝ)) / 200000 := by
      have h1 := Nat.cast_div_le (α := ℝ) (m := 85423 * (m - 2 * m₁)) (n := 200000)
      push_cast at h1; rw [hsub'] at h1; exact h1
    have hsh_lo : (85423 : ℝ) * ((m : ℝ) - 2 * (m₁ : ℝ)) / 200000 - 1 ≤ (sh : ℝ) := by
      have hlt := Nat.lt_div_mul_add (a := 85423 * (m - 2 * m₁)) (show 0 < 200000 by norm_num)
      have hR : ((85423 * (m - 2 * m₁) : ℕ) : ℝ) < (sh : ℝ) * 200000 + 200000 := by exact_mod_cast hlt
      push_cast at hR; rw [hsub'] at hR; linarith
    by_cases hclip : f ≤ f / 2 + sh
    · right; right
      have he1_f : e₁ = f := by rw [he1_lt]; exact min_eq_left hclip
      have hclipR : (f : ℝ) ≤ ((f / 2 : ℕ) : ℝ) + (sh : ℝ) := by exact_mod_cast hclip
      exact ⟨he1_f, by clear * - hge; omega, by linarith⟩
    · left
      have he1_val : e₁ = f / 2 + sh := by rw [he1_lt]; exact min_eq_right (by clear * - hclip; omega)
      have he1R : (e₁ : ℝ) = ((f / 2 : ℕ) : ℝ) + (sh : ℝ) := by rw [he1_val]; push_cast; rfl
      rw [he2_R, he1R]; constructor <;> linarith

/-! ## Expected retained list bound on both sides (Liu §5.4) -/

theorem activeLayerR3_retained_core (n k : ℕ) (hn : 100000 ≤ n) (hact : activeLayerR3 n k) :
    let m := mBlock cfgR3 n
    let m₁ := m1Layer cfgR3 m k
    let m₂ := m - m₁
    let j₁ := j1Layer cfgR3 m k
    let j₂ := j2Layer cfgR3 m k
    let e₁ := e1Layer cfgR3 n m k
    let e₂ := (n - 3 * m) - e₁
    (m.choose k : ℝ) * (2 : ℝ) ^ (e₁ + m₁ + j₂) / (m₁.choose j₁ : ℝ) ≤
      (2 : ℝ) ^ (30 : ℝ) * ((n + 1 : ℕ) : ℝ) ^ 3 * (2 : ℝ) ^ ((4823790 / 10000000 : ℝ) * (n : ℝ)) ∧
    (m.choose k : ℝ) * (2 : ℝ) ^ (e₂ + m₂ + j₁) / (m₂.choose j₂ : ℝ) ≤
      (2 : ℝ) ^ (30 : ℝ) * ((n + 1 : ℕ) : ℝ) ^ 3 * (2 : ℝ) ^ ((4823790 / 10000000 : ℝ) * (n : ℝ)) := by
  intro m m₁ m₂ j₁ j₂ e₁ e₂
  set f := n - 3 * m
  have hp := activeLayerR3_params n k hn hact
  change m₁ ≤ m ∧ 34 * m / 100 ≤ m₁ ∧ m₁ ≤ 66 * m / 100 ∧
      j₁ ≤ m₁ ∧ j₁ ≤ k ∧ j₂ ≤ m₂ ∧
      k = j₁ + (m₂ - j₂) ∧
      2 * (j₁ + j₂) ≤ sR3 m ∧
      Int.natAbs ((j₂ : ℤ) - (((m₂ + 1) * 17663 / 1000000 : ℕ) : ℤ)) ≤ 2 ∧
      10000 * Int.natAbs ((2 * (m₁ : ℤ)) - (m : ℤ)) ≤ 10367 * Int.natAbs ((2 * (k : ℤ)) - (m : ℤ)) + 20000 at hp
  obtain ⟨hm1, hm1lo, hm1hi, hj1, _, hj2, _, _, hnear2, hdev_m1⟩ := hp
  have hc := e1LayerR3_cases n m k hm1
  change e₁ ≤ f ∧
    (((e₁ : ℝ) ≤ (f : ℝ) / 2 - (85423 / 100000 : ℝ) * ((m₁ : ℝ) - (m : ℝ) / 2) + 2 ∧
      (e₂ : ℝ) ≤ (f : ℝ) / 2 + (85423 / 100000 : ℝ) * ((m₁ : ℝ) - (m : ℝ) / 2) + 2) ∨
     (e₁ = 0 ∧ 2 * m₁ ≥ m ∧ (f : ℝ) / 2 ≤ (85423 / 100000 : ℝ) * ((m₁ : ℝ) - (m : ℝ) / 2) + 2) ∨
     (e₁ = f ∧ 2 * m₁ < m ∧ (f : ℝ) / 2 ≤ (85423 / 100000 : ℝ) * ((m : ℝ) / 2 - (m₁ : ℝ)) + 2)) at hc
  obtain ⟨he1_le_f, he1_cases⟩ := hc
  have hm_eq : m = 31909 * n / 100000 := rfl
  have hm2_eq : m₂ = m - m₁ := rfl
  have hj1_eq : j₁ = (m₁ + 1) * 17663 / 1000000 := rfl
  have hK1_pos : (0 : ℝ) < m₁.choose j₁ := by exact_mod_cast Nat.choose_pos hj1
  have hK2_pos : (0 : ℝ) < m₂.choose j₂ := by exact_mod_cast Nat.choose_pos hj2
  have hm1_le_n : ((m₁ + 1 : ℕ) : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by
    exact_mod_cast (show m₁ + 1 ≤ n + 1 by clear * - hm1 hm_eq; omega)
  have hm2_le_n : ((m₂ + 1 : ℕ) : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by
    exact_mod_cast (show m₂ + 1 ≤ n + 1 by clear * - hm2_eq hm_eq; omega)
  have hn1_ge1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ n + 1 by omega)
  have hinv1 : 1 / (m₁.choose j₁ : ℝ) ≤ ((n + 1 : ℕ) : ℝ) ^ 3 * (2 : ℝ) ^ (7 - HloB3 * (m₁ : ℝ)) := by
    have hK1_lb := choose_modalR3_ge_rpow m₁ (by clear * - hn hm_eq hm1lo; omega)
    have h1 : (2 : ℝ) ^ (HloB3 * (m₁ : ℝ) - 7) ≤ ((n + 1 : ℕ) : ℝ) ^ 3 * (m₁.choose j₁ : ℝ) :=
      hK1_lb.trans (mul_le_mul_of_nonneg_right (hm1_le_n.trans (le_self_pow₀ hn1_ge1 (by norm_num))) (Nat.cast_nonneg _))
    rw [div_le_iff₀ hK1_pos]
    have hmul := mul_le_mul_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (7 - HloB3 * (m₁ : ℝ)))
    rw [← rpow_add (by norm_num), show HloB3 * (m₁ : ℝ) - 7 + (7 - HloB3 * (m₁ : ℝ)) = 0 by ring, rpow_zero] at hmul
    linarith
  have hinv2 : 1 / (m₂.choose j₂ : ℝ) ≤ ((n + 1 : ℕ) : ℝ) ^ 3 * (2 : ℝ) ^ (7 - HloB3 * (m₂ : ℝ)) := by
    have hK2_lb := choose_near_modalR3_ge_rpow m₂ j₂ (by clear * - hn hm_eq hm1 hm1hi hm2_eq; omega) hj2 hnear2
    have h1 : (2 : ℝ) ^ (HloB3 * (m₂ : ℝ) - 7) ≤ ((n + 1 : ℕ) : ℝ) ^ 3 * (m₂.choose j₂ : ℝ) :=
      hK2_lb.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hm2_le_n 3) (Nat.cast_nonneg _))
    rw [div_le_iff₀ hK2_pos]
    have hmul := mul_le_mul_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (7 - HloB3 * (m₂ : ℝ)))
    rw [← rpow_add (by norm_num), show HloB3 * (m₂ : ℝ) - 7 + (7 - HloB3 * (m₂ : ℝ)) = 0 by ring, rpow_zero] at hmul
    linarith
  have hCk_le_2m : (m.choose k : ℝ) ≤ (2 : ℝ) ^ (m : ℝ) := by
    rw [rpow_natCast]; exact_mod_cast Nat.choose_le_two_pow m k
  set dk := Int.natAbs ((2 * (k : ℤ)) - (m : ℤ))
  have hCk_r := choose_le_rR3_rpow m k hact.1
  have hf_eq : (f : ℝ) = (n : ℝ) - 3 * (m : ℝ) := by
    have := Nat.cast_sub (R := ℝ) (show 3 * m ≤ n by clear * - hm_eq; omega); push_cast at this; exact this
  have hm2_R : (m₂ : ℝ) = (m : ℝ) - (m₁ : ℝ) := Nat.cast_sub hm1
  have he2_R : (e₂ : ℝ) = (f : ℝ) - (e₁ : ℝ) := Nat.cast_sub he1_le_f
  have hj1_R : (j₁ : ℝ) ≤ ρR3 * (m₁ : ℝ) + 1 := by
    unfold ρR3; rw [hj1_eq]
    have := Nat.cast_div_le (α := ℝ) (m := (m₁ + 1) * 17663) (n := 1000000)
    push_cast at this; linarith
  have hj2_R : (j₂ : ℝ) ≤ ρR3 * (m₂ : ℝ) + 3 := by
    unfold ρR3
    have h1 : (j₂ : ℤ) ≤ (((m₂ + 1) * 17663 / 1000000 : ℕ) : ℤ) + 2 := by
      generalize (m₂ + 1) * 17663 / 1000000 = j2s at hnear2 ⊢
      clear * - hnear2; omega
    have h2 : (j₂ : ℝ) ≤ (((m₂ + 1) * 17663 / 1000000 : ℕ) : ℝ) + 2 := by exact_mod_cast h1
    have h3 := Nat.cast_div_le (α := ℝ) (m := (m₂ + 1) * 17663) (n := 1000000)
    push_cast at h3; linarith
  have hdev_m1R : 10000 * (Int.natAbs ((2 * (m₁ : ℤ)) - (m : ℤ)) : ℝ) ≤ 10367 * (dk : ℝ) + 20000 := by
    exact_mod_cast hdev_m1
  have hm_loR : 31909 / 100000 * (n : ℝ) - 1 ≤ (m : ℝ) := by
    have hlt := Nat.lt_div_mul_add (a := 31909 * n) (show 0 < 100000 by norm_num)
    have hR : ((31909 * n : ℕ) : ℝ) < (m : ℝ) * 100000 + 100000 := by exact_mod_cast hlt
    push_cast at hR; linarith
  have hm_hiR : (m : ℝ) ≤ 31909 / 100000 * (n : ℝ) := by
    rw [hm_eq]
    have := Nat.cast_div_le (α := ℝ) (m := 31909 * n) (n := 100000)
    push_cast at this; linarith
  have hm1_abs : |(m₁ : ℝ) - (m : ℝ) / 2| ≤ 16 / 100 * (m : ℝ) + 1 := by
    have hlo' : ((34 * m / 100 : ℕ) : ℝ) ≤ (m₁ : ℝ) := by exact_mod_cast hm1lo
    have hhi' : (m₁ : ℝ) ≤ ((66 * m / 100 : ℕ) : ℝ) := by exact_mod_cast hm1hi
    have h1' := Nat.lt_div_mul_add (a := 34 * m) (show 0 < 100 by norm_num)
    have h1R : ((34 * m : ℕ) : ℝ) < ((34 * m / 100 : ℕ) : ℝ) * 100 + 100 := by exact_mod_cast h1'
    have h2' := Nat.cast_div_le (α := ℝ) (m := 66 * m) (n := 100)
    push_cast at h1R h2'
    rw [abs_le]; constructor <;> linarith
  have ha1 := le_abs_self ((m₁ : ℝ) - (m : ℝ) / 2)
  have ha2 := neg_abs_le ((m₁ : ℝ) - (m : ℝ) / 2)
  constructor
  · rw [div_eq_mul_one_div]
    refine (mul_le_mul_of_nonneg_left hinv1 (by positivity)).trans ?_
    have hre : (m.choose k : ℝ) * (2 : ℝ) ^ (e₁ + m₁ + j₂) * (((n + 1 : ℕ) : ℝ) ^ 3 * (2 : ℝ) ^ (7 - HloB3 * (m₁ : ℝ))) =
        ((n + 1 : ℕ) : ℝ) ^ 3 * ((m.choose k : ℝ) * (2 : ℝ) ^ (((e₁ + m₁ + j₂ : ℕ) : ℝ) + (7 - HloB3 * (m₁ : ℝ)))) := by
      rw [rpow_add (by norm_num), rpow_natCast]; ring
    have htg : (2 : ℝ) ^ (30 : ℝ) * ((n + 1 : ℕ) : ℝ) ^ 3 * (2 : ℝ) ^ ((4823790 / 10000000 : ℝ) * (n : ℝ)) =
        ((n + 1 : ℕ) : ℝ) ^ 3 * (2 : ℝ) ^ ((4823790 / 10000000 : ℝ) * (n : ℝ) + 30) := by
      rw [rpow_add (by norm_num)]; ring
    rw [hre, htg]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rcases he1_cases with ⟨he1_ub, _⟩ | ⟨he1_0, hge, _⟩ | ⟨he1_f, _, hsh_ge⟩
    · refine ((mul_le_mul_of_nonneg_right hCk_le_2m (by positivity)).trans ?_)
      rw [← rpow_add (by norm_num)]
      refine rpow_le_rpow_of_exponent_le (by norm_num) ?_
      push_cast; rw [hm2_R] at hj2_R; unfold HloB3 ρR3 at *; linarith
    · refine ((mul_le_mul_of_nonneg_right hCk_r (by positivity)).trans ?_)
      rw [← rpow_add (by norm_num)]
      refine rpow_le_rpow_of_exponent_le (by norm_num) ?_
      have habs_m1 : (Int.natAbs ((2 * (m₁ : ℤ)) - (m : ℤ)) : ℝ) = 2 * (m₁ : ℝ) - (m : ℝ) := by
        have : Int.natAbs ((2 * (m₁ : ℤ)) - (m : ℤ)) = 2 * m₁ - m := by clear * - hge; omega
        rw [this]; have := Nat.cast_sub (R := ℝ) (show m ≤ 2 * m₁ by clear * - hge; omega); push_cast at this; exact this
      rw [habs_m1] at hdev_m1R
      rw [he1_0]; push_cast; rw [hm2_R] at hj2_R
      unfold HloB3 ρR3 lgRloR3 lgRmixHiR3 at *; linarith
    · refine ((mul_le_mul_of_nonneg_right hCk_le_2m (by positivity)).trans ?_)
      rw [← rpow_add (by norm_num)]
      refine rpow_le_rpow_of_exponent_le (by norm_num) ?_
      rw [he1_f]; push_cast; rw [hm2_R] at hj2_R
      unfold HloB3 ρR3 at *; linarith
  · rw [div_eq_mul_one_div]
    refine (mul_le_mul_of_nonneg_left hinv2 (by positivity)).trans ?_
    have hre : (m.choose k : ℝ) * (2 : ℝ) ^ (e₂ + m₂ + j₁) * (((n + 1 : ℕ) : ℝ) ^ 3 * (2 : ℝ) ^ (7 - HloB3 * (m₂ : ℝ))) =
        ((n + 1 : ℕ) : ℝ) ^ 3 * ((m.choose k : ℝ) * (2 : ℝ) ^ (((e₂ + m₂ + j₁ : ℕ) : ℝ) + (7 - HloB3 * (m₂ : ℝ)))) := by
      rw [rpow_add (by norm_num), rpow_natCast]; ring
    have htg : (2 : ℝ) ^ (30 : ℝ) * ((n + 1 : ℕ) : ℝ) ^ 3 * (2 : ℝ) ^ ((4823790 / 10000000 : ℝ) * (n : ℝ)) =
        ((n + 1 : ℕ) : ℝ) ^ 3 * (2 : ℝ) ^ ((4823790 / 10000000 : ℝ) * (n : ℝ) + 30) := by
      rw [rpow_add (by norm_num)]; ring
    rw [hre, htg]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rcases he1_cases with ⟨_, he2_ub⟩ | ⟨he1_0, _, hsh_ge⟩ | ⟨he1_f, hlt, _⟩
    · refine ((mul_le_mul_of_nonneg_right hCk_le_2m (by positivity)).trans ?_)
      rw [← rpow_add (by norm_num)]
      refine rpow_le_rpow_of_exponent_le (by norm_num) ?_
      push_cast; rw [hm2_R]; unfold HloB3 ρR3 at *; linarith
    · refine ((mul_le_mul_of_nonneg_right hCk_le_2m (by positivity)).trans ?_)
      rw [← rpow_add (by norm_num)]
      refine rpow_le_rpow_of_exponent_le (by norm_num) ?_
      push_cast; rw [he2_R, he1_0]; push_cast; rw [hm2_R]
      unfold HloB3 ρR3 at *; linarith
    · refine ((mul_le_mul_of_nonneg_right hCk_r (by positivity)).trans ?_)
      rw [← rpow_add (by norm_num)]
      refine rpow_le_rpow_of_exponent_le (by norm_num) ?_
      have habs_m1 : (Int.natAbs ((2 * (m₁ : ℤ)) - (m : ℤ)) : ℝ) = (m : ℝ) - 2 * (m₁ : ℝ) := by
        have : Int.natAbs ((2 * (m₁ : ℤ)) - (m : ℤ)) = m - 2 * m₁ := by clear * - hlt; omega
        rw [this]; have := Nat.cast_sub (R := ℝ) (show 2 * m₁ ≤ m by clear * - hlt; omega); push_cast at this; exact this
      rw [habs_m1] at hdev_m1R
      push_cast; rw [he2_R, he1_f, sub_self, hm2_R]
      unfold HloB3 ρR3 lgRloR3 lgRmixHiR3 at *; linarith

/-! ## Concrete `Small` decay of all four Liu §5 R3 error terms -/

noncomputable def BmaxR3 (n : ℕ) : ℝ := 32 * (n : ℝ) * (2 : ℝ) ^ ((1 / 2 ^ 23 : ℝ) * (n : ℝ))

noncomputable def U_badP_R3 (n : ℕ) : ℝ :=
  (n + 1 : ℝ) * (2 : ℝ) ^ (60 : ℝ) * (2 : ℝ) ^ ((9 / 100 : ℝ) * (n : ℝ)) * BmaxR3 n *
    (2 : ℝ) ^ (-(52325745 / 100000000 : ℝ) * (n : ℝ))

noncomputable def U_miss_R3 (n : ℕ) : ℝ := (2 : ℝ) ^ (-(n : ℝ))

noncomputable def U_ret_R3 (n : ℕ) : ℝ :=
  (2 : ℝ) ^ (50 : ℝ) * ((n + 1 : ℕ) : ℝ) ^ 6 * (2 : ℝ) ^ ((4823790 / 10000000 - 4823794 / 10000000 : ℝ) * (n : ℝ))

noncomputable def U_pair_R3 (n : ℕ) : ℝ :=
  (2 : ℝ) ^ (20 : ℝ) * ((n + 1 : ℕ) : ℝ) ^ 4 * BmaxR3 n *
    (2 : ℝ) ^ ((1 + 56361 / 10000000 - 52325745 / 100000000 - 4823794 / 10000000 : ℝ) * (n : ℝ))

noncomputable def UES_R3 (n : ℕ) : ℝ := U_badP_R3 n + U_miss_R3 n + U_ret_R3 n + U_pair_R3 n

theorem small_UES_R3 : Small (fun n => ((30 * n ^ 2 + 1 : ℕ) : ℝ) * UES_R3 n) := by
  have bN1 : Bd (fun n => ((n + 1 : ℕ) : ℝ)) 2 1 0 := by
    refine bd_of 2 1 0 ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    refine ⟨by positivity, ?_⟩
    simp only [pow_one, zero_mul, rpow_zero, mul_one]; push_cast; linarith
  have bB : Bd BmaxR3 32 1 (1 / 2 ^ 23) := by
    refine bd_of 32 1 (1 / 2 ^ 23) ?_
    filter_upwards [eventually_ge_atTop 1] with n _
    refine ⟨by unfold BmaxR3; positivity, ?_⟩
    unfold BmaxR3; simp [pow_one]
  have b_badP : Bd U_badP_R3 (2 * 2 ^ 60 * 32) 2 (9 / 100 + 1 / 2 ^ 23 + -(52325745 / 100000000)) := by
    have h := (((bN1.mul (bd_const ((2 : ℝ) ^ (60 : ℝ)) (by positivity))).mul
      (bd_exp (9 / 100))).mul bB).mul (bd_exp (-(52325745 / 100000000)))
    refine (h.mono ?_).weaken (by norm_num) (by omega) (by norm_num)
    filter_upwards [eventually_ge_atTop 1] with n _
    refine ⟨by unfold U_badP_R3 BmaxR3; positivity, le_of_eq ?_⟩
    unfold U_badP_R3; push_cast; ring
  have b_miss : Bd U_miss_R3 1 0 (-1) := by
    refine bd_of 1 0 (-1) ?_
    filter_upwards [eventually_ge_atTop 1] with n _
    refine ⟨by unfold U_miss_R3; positivity, le_of_eq ?_⟩
    unfold U_miss_R3; simp
  have b_ret : Bd U_ret_R3 (2 ^ 50 * 2 ^ 6) 6 (4823790 / 10000000 - 4823794 / 10000000) := by
    have h := ((bd_const ((2 : ℝ) ^ (50 : ℝ)) (by positivity)).mul
      (bN1.mul (bN1.mul (bN1.mul (bN1.mul (bN1.mul bN1)))))).mul
      (bd_exp (4823790 / 10000000 - 4823794 / 10000000))
    refine (h.mono ?_).weaken (by norm_num) (by omega) (by norm_num)
    filter_upwards [eventually_ge_atTop 1] with n _
    refine ⟨by unfold U_ret_R3; positivity, le_of_eq ?_⟩
    unfold U_ret_R3; ring
  have b_pair : Bd U_pair_R3 (2 ^ 20 * 2 ^ 4 * 32) 5
      (1 / 2 ^ 23 + (1 + 56361 / 10000000 - 52325745 / 100000000 - 4823794 / 10000000)) := by
    have h := (((bd_const ((2 : ℝ) ^ (20 : ℝ)) (by positivity)).mul
      (bN1.mul (bN1.mul (bN1.mul bN1)))).mul bB).mul
      (bd_exp (1 + 56361 / 10000000 - 52325745 / 100000000 - 4823794 / 10000000))
    refine (h.mono ?_).weaken (by norm_num) (by omega) (by norm_num)
    filter_upwards [eventually_ge_atTop 1] with n _
    refine ⟨by unfold U_pair_R3 BmaxR3; positivity, le_of_eq ?_⟩
    unfold U_pair_R3; ring
  have b_tot := ((b_badP.add b_miss).add b_ret).add b_pair
  have b_pref : Bd (fun n => ((30 * n ^ 2 + 1 : ℕ) : ℝ)) 31 2 0 := by
    refine bd_of 31 2 0 ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    refine ⟨by positivity, ?_⟩
    simp only [zero_mul, rpow_zero, mul_one]; push_cast; nlinarith
  have b_all := b_pref.mul b_tot
  refine b_all.small ?_
  norm_num

end SS.Fast.Liu5

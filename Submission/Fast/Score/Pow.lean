import Submission.Fast.Score.Data
import Submission.Fast.Filter.Step
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Generic real-number facts behind the score certificate: powers of two via the 16-step iterated
square-root chain (`Bp = 2^60`), and the arc sandwiches for `M = 512` and `M = 2048` (`P ≥ 2^40`). -/

open Finset Real SS.Fast.Filter

namespace SS.Fast.Score

theorem sqrtChain_ok : sqrtChainOk = true := by decide +kernel

theorem rLo_zero : rLo 0 = 2 * Bp := by
  have h := sqrtChain_ok
  simp only [sqrtChainOk, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1.1

theorem rHi_zero : rHi 0 = 2 * Bp := by
  have h := sqrtChain_ok
  simp only [sqrtChainOk, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1.2

theorem rLo_step (i : ℕ) (hi : i < 16) : rLo (i + 1) * rLo (i + 1) ≤ rLo i * Bp := by
  have h := sqrtChain_ok
  simp only [sqrtChainOk, Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq] at h
  exact (h.2 i hi).1

theorem rHi_step (i : ℕ) (hi : i < 16) : rHi i * Bp ≤ rHi (i + 1) * rHi (i + 1) := by
  have h := sqrtChain_ok
  simp only [sqrtChainOk, Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq] at h
  exact (h.2 i hi).2

theorem Bp_pos : (0 : ℝ) < (Bp : ℝ) := by unfold Bp; positivity

theorem rLo_le (i : ℕ) (hi : i ≤ 16) : (rLo i : ℝ) / Bp ≤ (2 : ℝ) ^ ((1 : ℝ) / 2 ^ i) := by
  induction i with
  | zero =>
    rw [rLo_zero]; push_cast
    have hB : (Bp : ℝ) ≠ 0 := Bp_pos.ne'
    simp [hB]
  | succ i ih =>
    have ih' := ih (by omega)
    have hst : ((rLo (i + 1) : ℝ) * rLo (i + 1)) ≤ (rLo i : ℝ) * Bp := by
      exact_mod_cast rLo_step i (by omega)
    have hB := Bp_pos
    have hsq : ((rLo (i + 1) : ℝ) / Bp) ^ 2 ≤ ((2 : ℝ) ^ ((1 : ℝ) / 2 ^ (i + 1))) ^ 2 := by
      rw [← rpow_natCast ((2 : ℝ) ^ ((1 : ℝ) / 2 ^ (i + 1))), ← rpow_mul (by norm_num)]
      have hexp : (1 : ℝ) / 2 ^ (i + 1) * (2 : ℕ) = (1 : ℝ) / 2 ^ i := by
        rw [pow_succ]; push_cast; field_simp
      rw [hexp]
      calc ((rLo (i + 1) : ℝ) / Bp) ^ 2 = ((rLo (i + 1) : ℝ) * rLo (i + 1)) / (Bp * Bp) := by ring
        _ ≤ ((rLo i : ℝ) * Bp) / (Bp * Bp) := div_le_div_of_nonneg_right hst (by positivity)
        _ = (rLo i : ℝ) / Bp := by field_simp [hB.ne']
        _ ≤ (2 : ℝ) ^ ((1 : ℝ) / 2 ^ i) := ih'
    exact (sq_le_sq₀ (by positivity) (rpow_pos_of_pos (by norm_num) _).le).1 hsq

theorem le_rHi (i : ℕ) (hi : i ≤ 16) : (2 : ℝ) ^ ((1 : ℝ) / 2 ^ i) ≤ (rHi i : ℝ) / Bp := by
  induction i with
  | zero =>
    rw [rHi_zero]; push_cast
    have hB : (Bp : ℝ) ≠ 0 := Bp_pos.ne'
    simp [hB]
  | succ i ih =>
    have ih' := ih (by omega)
    have hst : (rHi i : ℝ) * Bp ≤ (rHi (i + 1) : ℝ) * rHi (i + 1) := by
      exact_mod_cast rHi_step i (by omega)
    have hB := Bp_pos
    have hsq : ((2 : ℝ) ^ ((1 : ℝ) / 2 ^ (i + 1))) ^ 2 ≤ ((rHi (i + 1) : ℝ) / Bp) ^ 2 := by
      rw [← rpow_natCast ((2 : ℝ) ^ ((1 : ℝ) / 2 ^ (i + 1))), ← rpow_mul (by norm_num)]
      have hexp : (1 : ℝ) / 2 ^ (i + 1) * (2 : ℕ) = (1 : ℝ) / 2 ^ i := by
        rw [pow_succ]; push_cast; field_simp
      rw [hexp]
      calc (2 : ℝ) ^ ((1 : ℝ) / 2 ^ i) ≤ (rHi i : ℝ) / Bp := ih'
        _ = ((rHi i : ℝ) * Bp) / (Bp * Bp) := by field_simp [hB.ne']
        _ ≤ ((rHi (i + 1) : ℝ) * rHi (i + 1)) / (Bp * Bp) := div_le_div_of_nonneg_right hst (by positivity)
        _ = ((rHi (i + 1) : ℝ) / Bp) ^ 2 := by ring
    exact (sq_le_sq₀ (rpow_pos_of_pos (by norm_num) _).le (by positivity)).1 hsq

theorem ceil_div_ge (a b : ℕ) (hb : 0 < b) : (a : ℝ) / b ≤ (((a + b - 1) / b : ℕ) : ℝ) := by
  have h : a ≤ ((a + b - 1) / b) * b := by
    have h1 := Nat.div_add_mod (a + b - 1) b
    have h2 := Nat.mod_lt (a + b - 1) hb
    rw [mul_comm] at h1
    omega
  have hr : (a : ℝ) ≤ (((a + b - 1) / b : ℕ) : ℝ) * (b : ℝ) := by exact_mod_cast h
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  exact (div_le_iff₀ hb').2 hr

theorem expLo_le (i : ℕ) (hi : i ≤ 16) : ∀ c : ℕ, c < 2 ^ i →
    (expLo i c : ℝ) / Bp ≤ (2 : ℝ) ^ ((c : ℝ) / 2 ^ i) := by
  induction i with
  | zero =>
    intro c hc
    have hc0 : c = 0 := by omega
    subst hc0; simp [expLo, Bp_pos.ne']
  | succ i ih =>
    intro c hc
    have hdiv : c / 2 < 2 ^ i := by rw [pow_succ] at hc; omega
    have ih' := ih (by omega) (c / 2) hdiv
    have hB := Bp_pos
    unfold expLo
    split_ifs with hodd
    · have hc_eq : (c : ℝ) = 2 * ((c / 2 : ℕ) : ℝ) + 1 := by
        have : c = 2 * (c / 2) + 1 := by omega
        exact_mod_cast this
      have hexp : (c : ℝ) / 2 ^ (i + 1) = ((c / 2 : ℕ) : ℝ) / 2 ^ i + (1 : ℝ) / 2 ^ (i + 1) := by
        rw [hc_eq, pow_succ]; field_simp
      rw [hexp, rpow_add (by norm_num)]
      have hd : ((expLo i (c / 2) * rLo (i + 1) / Bp : ℕ) : ℝ) ≤
          (expLo i (c / 2) : ℝ) * (rLo (i + 1) : ℝ) / Bp := by
        have := Nat.cast_div_le (α := ℝ) (m := expLo i (c / 2) * rLo (i + 1)) (n := Bp)
        push_cast at this; exact this
      calc ((expLo i (c / 2) * rLo (i + 1) / Bp : ℕ) : ℝ) / Bp
          ≤ ((expLo i (c / 2) : ℝ) * (rLo (i + 1) : ℝ) / Bp) / Bp :=
            div_le_div_of_nonneg_right hd hB.le
        _ = ((expLo i (c / 2) : ℝ) / Bp) * ((rLo (i + 1) : ℝ) / Bp) := by ring
        _ ≤ (2 : ℝ) ^ (((c / 2 : ℕ) : ℝ) / 2 ^ i) * (2 : ℝ) ^ ((1 : ℝ) / 2 ^ (i + 1)) :=
            mul_le_mul ih' (rLo_le (i + 1) hi) (by positivity) (rpow_pos_of_pos (by norm_num) _).le
    · have hc_eq : (c : ℝ) = 2 * ((c / 2 : ℕ) : ℝ) := by
        have : c = 2 * (c / 2) := by omega
        exact_mod_cast this
      have hexp : (c : ℝ) / 2 ^ (i + 1) = ((c / 2 : ℕ) : ℝ) / 2 ^ i := by
        rw [hc_eq, pow_succ]; field_simp
      rw [hexp]; exact ih'

theorem le_expHi (i : ℕ) (hi : i ≤ 16) : ∀ c : ℕ, c < 2 ^ i →
    (2 : ℝ) ^ ((c : ℝ) / 2 ^ i) ≤ (expHi i c : ℝ) / Bp := by
  induction i with
  | zero =>
    intro c hc
    have hc0 : c = 0 := by omega
    subst hc0; simp [expHi, Bp_pos.ne']
  | succ i ih =>
    intro c hc
    have hdiv : c / 2 < 2 ^ i := by rw [pow_succ] at hc; omega
    have ih' := ih (by omega) (c / 2) hdiv
    have hB := Bp_pos
    unfold expHi
    split_ifs with hodd
    · have hc_eq : (c : ℝ) = 2 * ((c / 2 : ℕ) : ℝ) + 1 := by
        have : c = 2 * (c / 2) + 1 := by omega
        exact_mod_cast this
      have hexp : (c : ℝ) / 2 ^ (i + 1) = ((c / 2 : ℕ) : ℝ) / 2 ^ i + (1 : ℝ) / 2 ^ (i + 1) := by
        rw [hc_eq, pow_succ]; field_simp
      rw [hexp, rpow_add (by norm_num)]
      have hc1 : (expHi i (c / 2) : ℝ) * (rHi (i + 1) : ℝ) / Bp ≤
          (((expHi i (c / 2) * rHi (i + 1) + Bp - 1) / Bp : ℕ) : ℝ) := by
        have := ceil_div_ge (expHi i (c / 2) * rHi (i + 1)) Bp (by unfold Bp; positivity)
        push_cast at this; exact this
      calc (2 : ℝ) ^ (((c / 2 : ℕ) : ℝ) / 2 ^ i) * (2 : ℝ) ^ ((1 : ℝ) / 2 ^ (i + 1))
          ≤ ((expHi i (c / 2) : ℝ) / Bp) * ((rHi (i + 1) : ℝ) / Bp) :=
            mul_le_mul ih' (le_rHi (i + 1) hi) (rpow_pos_of_pos (by norm_num) _).le (by positivity)
        _ = ((expHi i (c / 2) : ℝ) * (rHi (i + 1) : ℝ) / Bp) / Bp := by ring
        _ ≤ (((expHi i (c / 2) * rHi (i + 1) + Bp - 1) / Bp : ℕ) : ℝ) / Bp :=
            div_le_div_of_nonneg_right hc1 hB.le
    · have hc_eq : (c : ℝ) = 2 * ((c / 2 : ℕ) : ℝ) := by
        have : c = 2 * (c / 2) := by omega
        exact_mod_cast this
      have hexp : (c : ℝ) / 2 ^ (i + 1) = ((c / 2 : ℕ) : ℝ) / 2 ^ i := by
        rw [hc_eq, pow_succ]; field_simp
      rw [hexp]; exact ih'

theorem two_rpow_split16 (k : ℤ) (h0 : 0 < k + Kb * T) :
    (2 : ℝ) ^ ((k : ℝ) / 65536) * 2 ^ 40 =
      (2 : ℝ) ^ ((k + Kb * T).toNat / T) * (2 : ℝ) ^ ((((k + Kb * T).toNat % T : ℕ) : ℝ) / 2 ^ 16) := by
  set n := (k + Kb * T).toNat with hn
  have hnR : (n : ℝ) = (k : ℝ) + 40 * 65536 := by
    have h1 : (n : ℤ) = k + Kb * T := Int.toNat_of_nonneg h0.le
    have h2 : (n : ℝ) = ((k + Kb * T : ℤ) : ℝ) := by exact_mod_cast h1
    rw [h2]; simp [Kb, T]; norm_num
  have hdm : (n : ℝ) = ((n / T : ℕ) : ℝ) * 65536 + ((n % T : ℕ) : ℝ) := by
    have : n = n / T * T + n % T := by
      have := Nat.div_add_mod n T
      rw [mul_comm] at this; exact this.symm
    have h' : (n : ℝ) = ((n / T * T + n % T : ℕ) : ℝ) := by exact_mod_cast this
    simpa [T] using h'
  rw [show (2 : ℝ) ^ 40 = (2 : ℝ) ^ (40 : ℝ) by norm_cast, ← rpow_add (by norm_num)]
  rw [show (2 : ℝ) ^ (n / T) = (2 : ℝ) ^ ((n / T : ℕ) : ℝ) by rw [rpow_natCast], ← rpow_add (by norm_num)]
  congr 1
  have : ((k : ℝ) / 65536 + 40) * 65536 = (((n / T : ℕ) : ℝ) + ((n % T : ℕ) : ℝ) / 2 ^ 16) * 65536 := by
    norm_num; linarith
  linarith

/-- From `lo * Bp ≤ 2^m * expLo 16 c`: `lo / 2^40 ≤ 2^{k / 65536}`. -/
theorem lo_le (k : ℤ) (lo : ℕ) (h0 : 0 < k + Kb * T)
    (h1 : lo * Bp ≤ 2 ^ ((k + Kb * T).toNat / T) * expLo 16 ((k + Kb * T).toNat % T)) :
    (lo : ℝ) / 2 ^ 40 ≤ (2 : ℝ) ^ ((k : ℝ) / 65536) := by
  have hB := Bp_pos
  have hc : (k + Kb * T).toNat % T < 2 ^ 16 := by
    unfold T; exact Nat.mod_lt _ (by norm_num)
  have h1R : (lo : ℝ) * Bp ≤ (2 : ℝ) ^ ((k + Kb * T).toNat / T) * (expLo 16 ((k + Kb * T).toNat % T) : ℝ) := by
    exact_mod_cast h1
  have hlo : (lo : ℝ) ≤ (2 : ℝ) ^ ((k : ℝ) / 65536) * 2 ^ 40 := by
    rw [two_rpow_split16 k h0]
    calc (lo : ℝ) = ((lo : ℝ) * Bp) / Bp := by field_simp [hB.ne']
      _ ≤ ((2 : ℝ) ^ ((k + Kb * T).toNat / T) * (expLo 16 ((k + Kb * T).toNat % T) : ℝ)) / Bp :=
          div_le_div_of_nonneg_right h1R hB.le
      _ = (2 : ℝ) ^ ((k + Kb * T).toNat / T) * ((expLo 16 ((k + Kb * T).toNat % T) : ℝ) / Bp) := by ring
      _ ≤ (2 : ℝ) ^ ((k + Kb * T).toNat / T) * (2 : ℝ) ^ ((((k + Kb * T).toNat % T : ℕ) : ℝ) / 2 ^ 16) :=
          mul_le_mul_of_nonneg_left (expLo_le 16 le_rfl _ hc) (by positivity)
  exact (div_le_iff₀ (by positivity)).2 hlo

/-- From `2^m * expHi 16 c ≤ hi * Bp`: `2^{k / 65536} ≤ hi / 2^40`. -/
theorem le_hi (k : ℤ) (hi : ℕ) (h0 : 0 < k + Kb * T)
    (h1 : 2 ^ ((k + Kb * T).toNat / T) * expHi 16 ((k + Kb * T).toNat % T) ≤ hi * Bp) :
    (2 : ℝ) ^ ((k : ℝ) / 65536) ≤ (hi : ℝ) / 2 ^ 40 := by
  have hB := Bp_pos
  have hc : (k + Kb * T).toNat % T < 2 ^ 16 := by
    unfold T; exact Nat.mod_lt _ (by norm_num)
  have h1R : (2 : ℝ) ^ ((k + Kb * T).toNat / T) * (expHi 16 ((k + Kb * T).toNat % T) : ℝ) ≤ (hi : ℝ) * Bp := by
    exact_mod_cast h1
  have hhi : (2 : ℝ) ^ ((k : ℝ) / 65536) * 2 ^ 40 ≤ (hi : ℝ) := by
    rw [two_rpow_split16 k h0]
    calc (2 : ℝ) ^ ((k + Kb * T).toNat / T) * (2 : ℝ) ^ ((((k + Kb * T).toNat % T : ℕ) : ℝ) / 2 ^ 16)
        ≤ (2 : ℝ) ^ ((k + Kb * T).toNat / T) * ((expHi 16 ((k + Kb * T).toNat % T) : ℝ) / Bp) :=
          mul_le_mul_of_nonneg_left (le_expHi 16 le_rfl _ hc) (by positivity)
      _ = ((2 : ℝ) ^ ((k + Kb * T).toNat / T) * (expHi 16 ((k + Kb * T).toNat % T) : ℝ)) / Bp := by ring
      _ ≤ ((hi : ℝ) * Bp) / Bp := div_le_div_of_nonneg_right h1R hB.le
      _ = (hi : ℝ) := by field_simp [hB.ne']
  exact (le_div_iff₀ (by positivity)).2 hhi

theorem powOk_spec (k : ℤ) (lo : ℕ) (h : powOk k lo = true) :
    (lo : ℝ) / 2 ^ 40 ≤ (2 : ℝ) ^ ((k : ℝ) / 65536) ∧ (2 : ℝ) ^ ((k : ℝ) / 65536) ≤ ((lo + 1 : ℕ) : ℝ) / 2 ^ 40 := by
  simp only [powOk, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨h0, h1⟩, h2⟩ := h
  exact ⟨lo_le k lo h0 h1, le_hi k (lo + 1) h0 h2.le⟩

theorem powOk_k_spec (k : ℤ) (lo : ℕ) (h : powOk (16 * k) lo = true) :
    (lo : ℝ) / 2 ^ 40 ≤ (2 : ℝ) ^ ((k : ℝ) / 4096) ∧ (2 : ℝ) ^ ((k : ℝ) / 4096) ≤ ((lo + 1 : ℕ) : ℝ) / 2 ^ 40 := by
  have hs := powOk_spec (16 * k) lo h
  have e : ((16 * k : ℤ) : ℝ) / 65536 = (k : ℝ) / 4096 := by push_cast; ring
  rwa [e] at hs

theorem powHi_spec (k : ℤ) (hi : ℕ) (h : powHi k hi = true) :
    (2 : ℝ) ^ ((k : ℝ) / 65536) ≤ (hi : ℝ) / 2 ^ 40 := by
  simp only [powHi, Bool.and_eq_true, decide_eq_true_eq] at h
  exact le_hi k hi h.1 h.2

/-! The arc sandwiches for `M = 512` and `M = 2048`. -/

variable {P : ℕ} [NeZero P]

noncomputable def ρ : ℝ := 1 / 2 ^ 31
noncomputable def ρM : ℝ := 1 / 2 ^ 29

omit [NeZero P] in
theorem M_div_P (hP : 2 ^ 40 ≤ P) : (512 : ℝ) / P ≤ ρ := by
  have : (2 : ℝ) ^ 40 ≤ P := by exact_mod_cast hP
  rw [ρ, div_le_div_iff₀ (by positivity) (by norm_num)]
  nlinarith

omit [NeZero P] in
theorem M2048_div_P (hP : 2 ^ 40 ≤ P) : (2048 : ℝ) / P ≤ ρM := by
  have : (2 : ℝ) ^ 40 ≤ P := by exact_mod_cast hP
  rw [ρM, div_le_div_iff₀ (by positivity) (by norm_num)]
  nlinarith

theorem cavg_arc_le (hP : 2 ^ 40 ≤ P) (V : ℕ → ℝ) (hV : ∀ b, 0 ≤ V b) :
    cavg (fun y : ZMod P => V (arc 512 y)) ≤ (1 + ρ) / 512 * ∑ b ∈ range 512, V b := by
  have h := sum_step_le (P := P) 512 (by norm_num) V hV
  have hPr : (0 : ℝ) < P := cast_P_pos
  have hS : 0 ≤ ∑ b ∈ range 512, V b := sum_nonneg fun b _ => hV b
  have hm := M_div_P hP
  unfold cavg
  rw [div_le_iff₀ hPr]
  have e : (512 : ℝ) / P * P = 512 := by field_simp
  push_cast at h
  nlinarith [mul_le_mul_of_nonneg_right hm (mul_nonneg hPr.le hS)]

theorem le_cavg_arc (hP : 2 ^ 40 ≤ P) (V : ℕ → ℝ) (hV : ∀ b, 0 ≤ V b) :
    (1 - ρ) / 512 * ∑ b ∈ range 512, V b ≤ cavg (fun y : ZMod P => V (arc 512 y)) := by
  have h := le_sum_step (P := P) 512 (by norm_num) V hV
  have hPr : (0 : ℝ) < P := cast_P_pos
  have hS : 0 ≤ ∑ b ∈ range 512, V b := sum_nonneg fun b _ => hV b
  have hm := M_div_P hP
  unfold cavg
  rw [le_div_iff₀ hPr]
  have e : (512 : ℝ) / P * P = 512 := by field_simp
  push_cast at h
  nlinarith [mul_le_mul_of_nonneg_right hm (mul_nonneg hPr.le hS)]

end SS.Fast.Score

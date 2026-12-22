import Submission.Fast.Checksum.Domin

/-!
# Matches and the sampling estimator of one pattern

A match of pattern `π` is a whole table `r` (one table per block) and digits `h < Hc`, `ℓ < B` such that every
block of `r` passes both tests. Its key is the frequency `k = hB + ℓ` when `k < P` and `k` has pattern `π`.
The number of matches with key `k` is the multiplicity `μ(k)`, so the inverse-multiplicity estimator is unbiased
for `Ṽ_π = Σ_{k ∈ π, covered} J(k)/P`, with mean square error at most `(L/N) Σ_{k ∈ π} |J(k)|²/P²`.
-/

open Finset Real SS.Fast.Filter SS.Fast.Score

namespace SS.Fast.Checksum

variable {P : ℕ} [NeZero P] {q d s : ℕ}

section

variable (b φ : Co q d s → ZMod P) (ω : LI q d → Option (ZMod P)) (pt : Pat q d)

/-- Candidate matches. -/
abbrev MC (pt : Pat q d) := (Fin q → Fin (Rmax d)) × Fin (Hc P (Bz s pt)) × Fin (Bz s pt)

/-- Match condition. -/
def MP (m : MC (P := P) (s := s) pt) : Prop :=
  ∀ j, (m.1 j).val < Rz s pt j ∧ hiPass b φ ω pt j (m.1 j) m.2.1 ∧ loPass b ω pt j (m.1 j) m.2.2

open Classical in
/-- The matches. -/
abbrev Mt := {m : MC (P := P) (s := s) pt // MP b φ ω pt m}

/-- The frequency of a match, if it is a frequency of pattern `π`. -/
def keyM (m : Mt b φ ω pt) : Option (ZMod P) :=
  if m.1.2.1.val * Bz s pt + m.1.2.2.val < P ∧
      patOf (xk b φ ((m.1.2.1.val * Bz s pt + m.1.2.2.val : ℕ) : ZMod P)) = pt then
    some ((m.1.2.1.val * Bz s pt + m.1.2.2.val : ℕ) : ZMod P) else none

end

theorem Bz_pos (pt : Pat q d) : 0 < Bz s pt := by unfold Bz; positivity

theorem lt_Hc {k B : ℕ} (hB : 0 < B) (hk : k < P) : k / B < Hc P B := by
  unfold Hc
  rw [Nat.lt_div_iff_mul_lt hB]
  have := Nat.div_mul_le_self k B
  omega

open Classical in
theorem card_pi_filter {ι : Type*} [Fintype ι] [DecidableEq ι] {α : Type*} [Fintype α] (Q : ι → α → Prop)
    [DecidablePred fun r : ι → α => ∀ j, Q j (r j)] [∀ j, DecidablePred (Q j)] :
    (univ.filter fun r : ι → α => ∀ j, Q j (r j)).card = ∏ j, (univ.filter fun a => Q j a).card := by
  rw [← Fintype.card_piFinset]
  congr 1
  ext r
  simp [Fintype.mem_piFinset]

open Classical in
theorem card_Mt (b φ : Co q d s → ZMod P) (ω : LI q d → Option (ZMod P)) (pt : Pat q d) :
    Fintype.card (Mt b φ ω pt) = nM b φ ω pt := by
  rw [Fintype.card_subtype]
  unfold nM mu cntM
  have : (univ.filter fun m : MC (P := P) (s := s) pt => MP b φ ω pt m).card =
      ∑ hl : Fin (Hc P (Bz s pt)) × Fin (Bz s pt), (univ.filter fun r : Fin q → Fin (Rmax d) =>
        ∀ j, (r j).val < Rz s pt j ∧ hiPass b φ ω pt j (r j) hl.1 ∧ loPass b ω pt j (r j) hl.2).card := by
    rw [card_filter, Fintype.sum_prod_type, sum_comm]
    refine sum_congr rfl fun hl _ => ?_
    rw [card_filter]
    exact sum_congr rfl fun r _ => if_congr Iff.rfl rfl rfl
  rw [this, Fintype.sum_prod_type, Finset.sum_range]
  refine sum_congr rfl fun h _ => ?_
  rw [Finset.sum_range]
  refine sum_congr rfl fun l _ => ?_
  exact card_pi_filter (fun j (a : Fin (Rmax d)) =>
    a.val < Rz s pt j ∧ hiPass b φ ω pt j a h ∧ loPass b ω pt j a l)

/-- The key of a candidate. -/
def keyC (b φ : Co q d s → ZMod P) (pt : Pat q d) (m : MC (P := P) (s := s) pt) : Option (ZMod P) :=
  if m.2.1.val * Bz s pt + m.2.2.val < P ∧
      patOf (xk b φ ((m.2.1.val * Bz s pt + m.2.2.val : ℕ) : ZMod P)) = pt then
    some ((m.2.1.val * Bz s pt + m.2.2.val : ℕ) : ZMod P) else none

theorem keyC_some (b φ : Co q d s → ZMod P) (pt : Pat q d) (m : MC (P := P) (s := s) pt) (k : ZMod P) :
    keyC b φ pt m = some k ↔
      m.2.1.val = k.val / Bz s pt ∧ m.2.2.val = k.val % Bz s pt ∧ patOf (xk b φ k) = pt := by
  have hB := Bz_pos (s := s) pt
  unfold keyC
  constructor
  · intro hm
    split_ifs at hm with h1
    simp only [Option.some.injEq] at hm
    have hv : k.val = m.2.1.val * Bz s pt + m.2.2.val := by
      rw [← hm, ZMod.val_natCast, Nat.mod_eq_of_lt h1.1]
    refine ⟨?_, ?_, by rw [← hm]; exact h1.2⟩
    · rw [hv, Nat.add_comm, Nat.add_mul_div_right _ _ hB, Nat.div_eq_of_lt m.2.2.isLt]; simp
    · rw [hv, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt m.2.2.isLt]
  · rintro ⟨hh, hl, hk⟩
    have hv : m.2.1.val * Bz s pt + m.2.2.val = k.val := by rw [hh, hl]; exact Nat.div_add_mod' _ _
    rw [hv, ZMod.natCast_zmod_val, if_pos ⟨ZMod.val_lt k, hk⟩]

theorem keyM_eq (b φ : Co q d s → ZMod P) (ω : LI q d → Option (ZMod P)) (pt : Pat q d)
    (m : Mt b φ ω pt) : keyM b φ ω pt m = keyC b φ pt m.1 := rfl

open Classical in
theorem mult_keyM (b φ : Co q d s → ZMod P) (ω : LI q d → Option (ZMod P)) (pt : Pat q d) (k : ZMod P) :
    mult (keyM b φ ω pt) k =
      if patOf (xk b φ k) = pt then mu b φ ω pt (k.val / Bz s pt) (k.val % Bz s pt) else 0 := by
  have hB := Bz_pos (s := s) pt
  unfold mult
  have e1 : (univ.filter fun m : Mt b φ ω pt => keyM b φ ω pt m = some k).card =
      (univ.filter fun m : MC (P := P) (s := s) pt => MP b φ ω pt m ∧ keyC b φ pt m = some k).card := by
    rw [← Fintype.card_subtype, ← Fintype.card_subtype]
    exact Fintype.card_congr ((Equiv.subtypeSubtypeEquivSubtypeInter (fun m => MP b φ ω pt m)
      (fun m => keyC b φ pt m = some k)))
  rw [e1]
  split_ifs with hk
  · unfold mu cntM
    rw [← card_pi_filter]
    have hkP : k.val < P := ZMod.val_lt k
    let emb : (Fin q → Fin (Rmax d)) → MC (P := P) (s := s) pt := fun r =>
      (r, ⟨k.val / Bz s pt, lt_Hc hB hkP⟩, ⟨k.val % Bz s pt, Nat.mod_lt _ hB⟩)
    have hinj : Function.Injective emb := fun r r' h => (Prod.ext_iff.1 h).1
    rw [← card_image_of_injective _ hinj]
    congr 1
    ext m
    simp only [mem_filter, mem_univ, true_and, mem_image]
    rw [keyC_some]
    constructor
    · rintro ⟨hm, hh, hl, -⟩
      refine ⟨m.1, ?_, ?_⟩
      · intro j; rw [← hh, ← hl]; exact hm j
      · exact Prod.ext rfl (Prod.ext (Fin.ext hh.symm) (Fin.ext hl.symm))
    · rintro ⟨r, hr, rfl⟩
      exact ⟨hr, rfl, rfl, hk⟩
  · rw [card_eq_zero, filter_eq_empty_iff]
    intro m _ hm
    rw [keyC_some] at hm
    exact hk hm.2.2.2

open Classical in
/-- The covered part of pattern `π`. -/
noncomputable def Vt (b φ : Co q d s → ZMod P) (ω : LI q d → Option (ZMod P)) (ρ : ZMod P) (pt : Pat q d) : ℂ :=
  ∑ k : ZMod P, if patOf (xk b φ k) = pt ∧ Cov (s := s) b φ ω k then Jc b φ ρ k / P else 0

open Classical in
theorem mult_ne_zero_iff (b φ : Co q d s → ZMod P) (ω : LI q d → Option (ZMod P)) (pt : Pat q d) (k : ZMod P) :
    mult (keyM b φ ω pt) k ≠ 0 ↔ patOf (xk b φ k) = pt ∧ Cov (s := s) b φ ω k := by
  rw [mult_keyM]
  constructor
  · intro h
    split_ifs at h with hk
    · refine ⟨hk, ?_⟩
      unfold Cov; rw [hk]; exact h
    · exact absurd rfl h
  · rintro ⟨hk, hc⟩
    rw [if_pos hk]
    unfold Cov at hc; rw [hk] at hc; exact hc

open Classical in
/-- **Sampling error of one pattern.** -/
theorem mse_pattern (b φ : Co q d s → ZMod P) (ω : LI q d → Option (ZMod P)) (ρ : ZMod P) (pt : Pat q d)
    [Nonempty (Mt b φ ω pt)] (N : ℕ) (hN : 0 < N) :
    PE (unifL (M := Mt b φ ω pt) N) (fun ω' => Complex.normSq
      ((∑ t, contrib (keyM b φ ω pt) (fun k => Jc b φ ρ k / P) (ω' t)) / N - Vt b φ ω ρ pt)) ≤
      (nM b φ ω pt : ℝ) / N *
        ∑ k : ZMod P, if patOf (xk b φ k) = pt then Complex.normSq (Jc b φ ρ k) / (P : ℝ) ^ 2 else 0 := by
  set key := keyM b φ ω pt
  set v : ZMod P → ℂ := fun k => Jc b φ ρ k / P
  have hL : (0 : ℝ) < Fintype.card (Mt b φ ω pt) := Nat.cast_pos.2 Fintype.card_pos
  have hmean := mean_contrib key v
  have hV : Vt b φ ω ρ pt = (∑ m, contrib key v m) / Fintype.card (Mt b φ ω pt) := by
    rw [hmean, Vt]
    refine sum_congr rfl fun k _ => ?_
    by_cases h : mult key k = 0
    · rw [if_pos h, if_neg]
      rw [← mult_ne_zero_iff]; exact fun h' => h' h
    · rw [if_neg h, if_pos ((mult_ne_zero_iff b φ ω pt k).1 h)]
  rw [hV]
  refine (mse_mean N hN (contrib key v)).trans ?_
  have hsq := sq_contrib key v
  rw [card_Mt] at hsq ⊢
  have hNr : (0 : ℝ) < N := Nat.cast_pos.2 hN
  calc (∑ m, Complex.normSq (contrib key v m)) / (nM b φ ω pt : ℝ) / N
      ≤ (nM b φ ω pt : ℝ) * (∑ k, if mult key k = 0 then 0 else Complex.normSq (v k)) / N :=
        div_le_div_of_nonneg_right hsq hNr.le
    _ ≤ (nM b φ ω pt : ℝ) * (∑ k : ZMod P, if patOf (xk b φ k) = pt then
          Complex.normSq (Jc b φ ρ k) / (P : ℝ) ^ 2 else 0) / N := by
        refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (sum_le_sum fun k _ => ?_)
          (Nat.cast_nonneg _)) hNr.le
        by_cases h1 : mult key k = 0
        · rw [if_pos h1]
          split_ifs
          · exact div_nonneg (Complex.normSq_nonneg _) (by positivity)
          · exact le_refl _
        · rw [if_neg h1, if_pos ((mult_ne_zero_iff b φ ω pt k).1 h1).1]
          simp only [v, map_div₀, Complex.normSq_natCast]; rw [sq]
    _ = _ := by ring

end SS.Fast.Checksum

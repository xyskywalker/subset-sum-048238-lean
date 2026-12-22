import Submission.Fast.Alias.Balance

/-!
# How often a trial exceeds its cap

With the balanced split `Lsel M k = firstL Mᶜ (bal n m h k)`, averaged over the main prime `P` and the
trial's draws, the chance that a list or the visited pairs exceed `cap` is at most
`(2X + 2^(n-m)·S·β₀) / (2^L'·cap)`, where `S` bounds `C(m,k)·C(m,h-k)`, `X² ≥ 4^m + 4·2^(n-m)·S` and
`β₀ = B/(L₀(2^L₀ - 2))`.
-/

open Finset

namespace SS.Fast

theorem avg_le_const {β : Type*} (s : Finset β) (f : β → ℝ) (U : ℝ) (hU : 0 ≤ U) (h : ∀ x ∈ s, f x ≤ U) :
    avg s f ≤ U := by
  unfold avg
  rcases s.eq_empty_or_nonempty with rfl | hne
  · simp [hU]
  · rw [div_le_iff₀ (by exact_mod_cast hne.card_pos)]
    calc ∑ x ∈ s, f x ≤ ∑ _x ∈ s, U := sum_le_sum h
      _ = U * s.card := by rw [sum_const, nsmul_eq_mul, mul_comm]

theorem avg_comm {β γ : Type*} (s : Finset β) (t : Finset γ) (f : β → γ → ℝ) :
    avg s (fun x => avg t (f x)) = avg t (fun y => avg s (fun x => f x y)) := by
  unfold avg
  rw [← sum_div, ← sum_div, sum_comm, div_div, div_div, mul_comm]

theorem avg_congr' {β : Type*} (s : Finset β) (f g : β → ℝ) (h : ∀ x ∈ s, f x = g x) : avg s f = avg s g := by
  unfold avg; rw [sum_congr rfl h]

/-- The balanced split. -/
def balSel (n m h : ℕ) (M : Finset (Fin n)) (k : ℕ) : Finset (Fin n) := firstL Mᶜ (bal n m h k)

theorem balSel_sub (n m h : ℕ) (M : Finset (Fin n)) (k : ℕ) : balSel n m h M k ⊆ Mᶜ := firstL_subset _ _

theorem card_balSel (n m h : ℕ) (M : Finset (Fin n)) (hM : M.card = m) (k : ℕ) :
    (balSel n m h M k).card = bal n m h k := by
  apply card_firstL
  rw [card_compl, Fintype.card_fin, hM]; exact bal_le n m h k

theorem card_balR (n m h : ℕ) (M : Finset (Fin n)) (hM : M.card = m) (k : ℕ) :
    (Rset (balSel n m h) M k).card = n - m - bal n m h k := by
  unfold Rset
  rw [card_sdiff_of_subset (balSel_sub n m h M k), card_compl, Fintype.card_fin, hM, card_balSel n m h M hM]

open Classical in
theorem avg_overP_le (n m h L' k' L0 k0 B cap : ℕ) (c : Fin n → ℤ) (t : ℤ) (Tq : ℕ → ℤ)
    (hT : ∀ P : ℕ, (P : ℤ) ∣ Tq P - t) (hhm : h ≤ m) (hnm : 2 * m ≤ n) (hL0 : 2 ≤ L0)
    (hk0 : 2 * (L0 + k0) ≤ 2 ^ k0)
    (hB : ∀ F r1 r2 : Finset (Fin n) × Finset (Fin n),
      (wt F.1 c r1 + wt F.1 c r2 - (t - ∑ i ∈ F.1, c i)).natAbs < 2 ^ B)
    (S X : ℝ) (hS : ∀ k ≤ h, ((m.choose k * m.choose (h - k) : ℕ) : ℝ) ≤ S)
    (hX0 : 0 ≤ X) (hX : (4 : ℝ) ^ m + 4 * (2 ^ (n - m) * S) ≤ X ^ 2) (hcap : 0 < cap) :
    avg (primeSet L0 k0) (fun P => navg n m h L' k' (fun d =>
        if over c (P : ℤ) t (Tq P) (balSel n m h) h cap d then 1 else 0)) ≤
      (2 * X + 2 ^ (n - m) * S * (B / (L0 * ((2 : ℝ) ^ L0 - 2)))) / (2 ^ L' * cap) := by
  set β0 : ℝ := B / (L0 * ((2 : ℝ) ^ L0 - 2))
  have h4 : (4 : ℝ) ≤ 2 ^ L0 := by
    have : (2 : ℝ) ^ 2 ≤ 2 ^ L0 := pow_le_pow_right₀ (by norm_num) hL0
    linarith
  have hβ : 0 ≤ β0 := by
    apply div_nonneg (Nat.cast_nonneg _); apply mul_nonneg (Nat.cast_nonneg _); linarith
  have hS0 : 0 ≤ S := le_trans (Nat.cast_nonneg _) (hS 0 (Nat.zero_le _))
  have hcapR : (0 : ℝ) < cap := by exact_mod_cast hcap
  have h2L : (0 : ℝ) < 2 ^ L' := by positivity
  -- record counts
  have hA : ∀ k ≤ h, ((2 ^ bal n m h k * m.choose k : ℕ) : ℝ) ≤ X := by
    intro k hk
    have h1 := left_sq n m h k
    have h2 : ((2 ^ bal n m h k * m.choose k : ℕ) : ℝ) ^ 2 ≤ X ^ 2 := by
      have : (((2 ^ bal n m h k * m.choose k) ^ 2 : ℕ) : ℝ) ≤
          ((4 ^ m + 4 * (2 ^ (n - m) * m.choose k * m.choose (h - k)) : ℕ) : ℝ) := by exact_mod_cast h1
      push_cast at this ⊢
      refine this.trans (le_trans ?_ hX)
      have := hS k hk; push_cast at this
      nlinarith [pow_pos (show (0 : ℝ) < 2 by norm_num) (n - m)]
    exact abs_le_of_sq_le_sq' h2 hX0 |>.2
  have hBr : ∀ k ≤ h, ((2 ^ (n - m - bal n m h k) * m.choose (h - k) : ℕ) : ℝ) ≤ X := by
    intro k hk
    have h1 := right_sq n m h k (by omega) hnm
    have h2 : ((2 ^ (n - m - bal n m h k) * m.choose (h - k) : ℕ) : ℝ) ^ 2 ≤ X ^ 2 := by
      have : (((2 ^ (n - m - bal n m h k) * m.choose (h - k)) ^ 2 : ℕ) : ℝ) ≤
          ((2 ^ (n - m) * m.choose k * m.choose (h - k) : ℕ) : ℝ) := by exact_mod_cast h1
      push_cast at this ⊢
      refine this.trans (le_trans ?_ hX)
      have := hS k hk; push_cast at this
      have h0 : (0 : ℝ) ≤ 4 ^ m := by positivity
      nlinarith [pow_pos (show (0 : ℝ) < 2 by norm_num) (n - m)]
    exact abs_le_of_sq_le_sq' h2 hX0 |>.2
  -- pointwise
  have hpt : ∀ (P : ℕ) (d : Draw n), (if over c (P : ℤ) t (Tq P) (balSel n m h) h cap d then (1 : ℝ) else 0) ≤
      ((leftList c (P : ℤ) (balSel n m h d.1 d.2.2.1) d.1 d.2.1 d.2.2.1 d.2.2.2.1 d.2.2.2.2).card +
        (rightList c (P : ℤ) (Tq P) (Rset (balSel n m h) d.1 d.2.2.1) d.1 d.2.1 (h - d.2.2.1) d.2.2.2.1
          d.2.2.2.2).card) / cap +
      (visited c (P : ℤ) t (Tq P) (balSel n m h d.1 d.2.2.1) (Rset (balSel n m h) d.1 d.2.2.1) d.1 d.2.1 d.2.2.1
          (h - d.2.2.1) d.2.2.2.1 d.2.2.2.2).card / cap := by
    intro P d
    rw [← add_div]
    split_ifs with hov
    · rw [le_div_iff₀ hcapR, one_mul]
      unfold over at hov
      rcases hov with h1 | h1 | h1
      · have := (Nat.cast_lt (α := ℝ)).mpr h1
        linarith [Nat.cast_nonneg (α := ℝ) (rightList c (P : ℤ) (Tq P) (Rset (balSel n m h) d.1 d.2.2.1) d.1 d.2.1
          (h - d.2.2.1) d.2.2.2.1 d.2.2.2.2).card,
          Nat.cast_nonneg (α := ℝ) (visited c (P : ℤ) t (Tq P) (balSel n m h d.1 d.2.2.1)
            (Rset (balSel n m h) d.1 d.2.2.1) d.1 d.2.1 d.2.2.1 (h - d.2.2.1) d.2.2.2.1 d.2.2.2.2).card]
      · have := (Nat.cast_lt (α := ℝ)).mpr h1
        linarith [Nat.cast_nonneg (α := ℝ) (leftList c (P : ℤ) (balSel n m h d.1 d.2.2.1) d.1 d.2.1 d.2.2.1
          d.2.2.2.1 d.2.2.2.2).card,
          Nat.cast_nonneg (α := ℝ) (visited c (P : ℤ) t (Tq P) (balSel n m h d.1 d.2.2.1)
            (Rset (balSel n m h) d.1 d.2.2.1) d.1 d.2.1 d.2.2.1 (h - d.2.2.1) d.2.2.2.1 d.2.2.2.2).card]
      · have := (Nat.cast_lt (α := ℝ)).mpr h1
        linarith [Nat.cast_nonneg (α := ℝ) (leftList c (P : ℤ) (balSel n m h d.1 d.2.2.1) d.1 d.2.1 d.2.2.1
          d.2.2.2.1 d.2.2.2.2).card,
          Nat.cast_nonneg (α := ℝ) (rightList c (P : ℤ) (Tq P) (Rset (balSel n m h) d.1 d.2.2.1) d.1 d.2.1
          (h - d.2.2.1) d.2.2.2.1 d.2.2.2.2).card]
    · positivity
  -- lists, for each P
  have hlists : ∀ P : ℕ, navg n m h L' k' (fun d =>
      ((leftList c (P : ℤ) (balSel n m h d.1 d.2.2.1) d.1 d.2.1 d.2.2.1 d.2.2.2.1 d.2.2.2.2).card +
        (rightList c (P : ℤ) (Tq P) (Rset (balSel n m h) d.1 d.2.2.1) d.1 d.2.1 (h - d.2.2.1) d.2.2.2.1
          d.2.2.2.2).card) / cap) ≤ 2 * X / (2 ^ L' * cap) := by
    intro P
    have hU : 0 ≤ 2 * X / (2 ^ L' * cap) := by positivity
    unfold navg
    refine avg_le_const _ _ _ hU fun M hM => avg_le_const _ _ _ hU fun F _ =>
      avg_le_const _ _ _ hU fun k hk => avg_le_const _ _ _ hU fun p' hp' => ?_
    have hMc : M.card = m := (mem_powersetCard.mp hM).2
    have hkh : k ≤ h := by have := mem_range.mp hk; omega
    have hp := mem_primeSet hp'
    have hp0 : 0 < p' := hp.1.pos
    have hpL : (2 : ℝ) ^ L' ≤ p' := by exact_mod_cast hp.2.1.le
    simp only
    rw [show (fun j' => (((leftList c (P : ℤ) (balSel n m h M k) M F k p' j').card : ℝ) +
        ((rightList c (P : ℤ) (Tq P) (Rset (balSel n m h) M k) M F (h - k) p' j').card : ℝ)) / cap) =
        fun j' => (((leftList c (P : ℤ) (balSel n m h M k) M F k p' j').card : ℝ) +
        ((rightList c (P : ℤ) (Tq P) (Rset (balSel n m h) M k) M F (h - k) p' j').card : ℝ)) * (1 / cap) from by
          funext j'; ring]
    have hav : ∀ (f g : ℕ → ℝ) (r : ℝ), avg (range p') (fun j' => (f j' + g j') * r) =
        (avg (range p') f + avg (range p') g) * r := by
      intro f g r; unfold avg; rw [← sum_mul, sum_add_distrib]; ring
    rw [hav, avg_left_len _ _ _ _ _ _ _ hp0, avg_right_len _ _ _ _ _ _ _ _ hp0, card_recs, card_recs,
      card_balSel n m h M hMc, card_balR n m h M hMc, hMc]
    have hA' := hA k hkh
    have hB' := hBr k hkh
    push_cast at hA' hB' ⊢
    rw [← add_div, mul_one_div, div_div]
    apply div_le_div₀ (by linarith) (by linarith) (by positivity)
    exact mul_le_mul_of_nonneg_right hpL hcapR.le
  -- visited, averaged over P
  have hvis : avg (primeSet L0 k0) (fun P => navg n m h L' k' (fun d =>
      ((visited c (P : ℤ) t (Tq P) (balSel n m h d.1 d.2.2.1) (Rset (balSel n m h) d.1 d.2.2.1) d.1 d.2.1 d.2.2.1
          (h - d.2.2.1) d.2.2.2.1 d.2.2.2.2).card : ℝ) / cap)) ≤
      2 ^ (n - m) * S * β0 / (2 ^ L' * cap) := by
    have hU : 0 ≤ 2 ^ (n - m) * S * β0 / (2 ^ L' * cap) := by positivity
    unfold navg
    rw [avg_comm]
    refine avg_le_const _ _ _ hU fun M hM => ?_
    rw [avg_comm]
    refine avg_le_const _ _ _ hU fun F _ => ?_
    rw [avg_comm]
    refine avg_le_const _ _ _ hU fun k hk => ?_
    rw [avg_comm]
    refine avg_le_const _ _ _ hU fun p' hp' => ?_
    have hMc : M.card = m := (mem_powersetCard.mp hM).2
    have hkh : k ≤ h := by have := mem_range.mp hk; omega
    have hp := mem_primeSet hp'
    have hp0 : 0 < p' := hp.1.pos
    have hpL : (2 : ℝ) ^ L' ≤ p' := by exact_mod_cast hp.2.1.le
    have hdiv : ∀ (φ : ℕ → ℕ → ℝ), avg (primeSet L0 k0) (fun P => avg (range p') (fun j' => φ P j' / cap)) =
        avg (primeSet L0 k0) (fun P => avg (range p') (fun j' => φ P j')) / cap := by
      intro φ; unfold avg; simp only [← sum_div, div_div]; ring
    simp only
    rw [hdiv]
    have hv := avg_visited_le c t Tq hT (balSel n m h M k) (Rset (balSel n m h) M k) M F k (h - k) p' hp0
      L0 k0 B hL0 hk0 (fun r1 r2 => hB (F, F) r1 r2)
    rw [card_recs, card_recs, card_balSel n m h M hMc, card_balR n m h M hMc, hMc] at hv
    have hprod : ((2 ^ bal n m h k * m.choose k : ℕ) : ℝ) * ((2 ^ (n - m - bal n m h k) * m.choose (h - k) : ℕ) : ℝ) ≤
        2 ^ (n - m) * S := by
      have e : (2 : ℝ) ^ bal n m h k * 2 ^ (n - m - bal n m h k) = 2 ^ (n - m) := by
        rw [← pow_add]; congr 1; have := bal_le n m h k; omega
      have := hS k hkh; push_cast at this ⊢
      calc (2 : ℝ) ^ bal n m h k * (m.choose k) * (2 ^ (n - m - bal n m h k) * (m.choose (h - k)))
          = (2 ^ bal n m h k * 2 ^ (n - m - bal n m h k)) * ((m.choose k) * (m.choose (h - k))) := by ring
        _ ≤ 2 ^ (n - m) * S := by rw [e]; exact mul_le_mul_of_nonneg_left this (by positivity)
    push_cast at hv hprod
    rw [div_le_div_iff₀ hcapR (by positivity)]
    calc avg (primeSet L0 k0) (fun P => avg (range p') (fun j' =>
          ((visited c (P : ℤ) t (Tq P) (balSel n m h M k) (Rset (balSel n m h) M k) M F k (h - k) p' j').card : ℝ))) *
          (2 ^ L' * cap)
        ≤ (2 ^ bal n m h k * (m.choose k) * (2 ^ (n - m - bal n m h k) * (m.choose (h - k))) * β0 / p') *
          (2 ^ L' * cap) := mul_le_mul_of_nonneg_right hv (by positivity)
      _ ≤ (2 ^ (n - m) * S * β0 / 2 ^ L') * (2 ^ L' * cap) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          apply div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_right hprod hβ) h2L hpL
      _ = 2 ^ (n - m) * S * β0 * cap := by field_simp
  -- combine
  calc avg (primeSet L0 k0) (fun P => navg n m h L' k' (fun d =>
        if over c (P : ℤ) t (Tq P) (balSel n m h) h cap d then 1 else 0))
      ≤ avg (primeSet L0 k0) (fun P => 2 * X / (2 ^ L' * cap) + navg n m h L' k' (fun d =>
          ((visited c (P : ℤ) t (Tq P) (balSel n m h d.1 d.2.2.1) (Rset (balSel n m h) d.1 d.2.2.1) d.1 d.2.1
            d.2.2.1 (h - d.2.2.1) d.2.2.2.1 d.2.2.2.2).card : ℝ) / cap)) := by
        refine avg_le_avg _ _ _ fun P _ => ?_
        refine le_trans (navg_mono _ _ _ _ _ _ _ (hpt P)) ?_
        have hsplit : ∀ (φ ψ : Draw n → ℝ), navg n m h L' k' (fun d => φ d + ψ d) =
            navg n m h L' k' φ + navg n m h L' k' ψ := by
          intro φ ψ
          have := navg_sub n m h L' k' (fun d => φ d + ψ d) ψ
          simp only [add_sub_cancel_right] at this
          linarith
        rw [hsplit]
        linarith [hlists P]
    _ = 2 * X / (2 ^ L' * cap) + avg (primeSet L0 k0) (fun P => navg n m h L' k' (fun d =>
          ((visited c (P : ℤ) t (Tq P) (balSel n m h d.1 d.2.2.1) (Rset (balSel n m h) d.1 d.2.2.1) d.1 d.2.1
            d.2.2.1 (h - d.2.2.1) d.2.2.2.1 d.2.2.2.2).card : ℝ) / cap)) := by
        rcases (primeSet L0 k0).eq_empty_or_nonempty with he | hne
        · exfalso; exact (primeSet_nonempty L0 k0 hL0 hk0).ne_empty he
        unfold avg
        rw [sum_add_distrib, sum_const, nsmul_eq_mul, add_div]
        congr 1
        field_simp [(show ((primeSet L0 k0).card : ℝ) ≠ 0 by exact_mod_cast hne.card_pos.ne')]
    _ ≤ 2 * X / (2 ^ L' * cap) + 2 ^ (n - m) * S * β0 / (2 ^ L' * cap) := by linarith [hvis]
    _ = _ := by rw [add_div]

end SS.Fast

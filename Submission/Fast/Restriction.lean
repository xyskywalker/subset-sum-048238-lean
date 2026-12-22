import Mathlib.Data.Real.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Random restrictions (Lemma 2.3 of the 0.49 preprint)

For a function `f` of the `k`-element subsets of a finite ground set `G` that changes by at most 1 when one
element is exchanged, the variance of `f` over a uniform `k`-subset is at most `k`. The paper proves it with
a martingale; here the same bound comes from conditioning on one element and the law of total variance,
by induction on `k`. Deficiency satisfies the hypothesis (Lemma 2.2).
-/

open Finset

namespace SS.Fast

variable {α : Type*} [DecidableEq α]

/-- Average of `F` over `s`. -/
noncomputable def avg {β : Type*} (s : Finset β) (F : β → ℝ) : ℝ := (∑ x ∈ s, F x) / s.card

/-- Variance of `F` over a uniform element of `s`. -/
noncomputable def var {β : Type*} (s : Finset β) (F : β → ℝ) : ℝ := avg s (fun x => (F x - avg s F) ^ 2)

theorem var_eq {β : Type*} (s : Finset β) (hs : s.Nonempty) (F : β → ℝ) :
    var s F = avg s (fun x => F x ^ 2) - avg s F ^ 2 := by
  have hc : (s.card : ℝ) ≠ 0 := by exact_mod_cast hs.card_pos.ne'
  unfold var avg
  have e : ∀ x, (F x - (∑ y ∈ s, F y) / s.card) ^ 2 =
      F x ^ 2 - 2 * ((∑ y ∈ s, F y) / s.card) * F x + ((∑ y ∈ s, F y) / s.card) ^ 2 := fun x => by ring
  simp only [e, sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const, nsmul_eq_mul]
  field_simp
  ring

/-- The variance is at most the mean square distance to any constant. -/
theorem var_le {β : Type*} (s : Finset β) (hs : s.Nonempty) (F : β → ℝ) (c : ℝ) :
    var s F ≤ avg s (fun x => (F x - c) ^ 2) := by
  have hc : (s.card : ℝ) ≠ 0 := by exact_mod_cast hs.card_pos.ne'
  have hc' : (0 : ℝ) < s.card := by exact_mod_cast hs.card_pos
  rw [var_eq s hs]
  unfold avg
  have e : ∀ x, (F x - c) ^ 2 = F x ^ 2 - 2 * c * F x + c ^ 2 := fun x => by ring
  simp only [e, sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const, nsmul_eq_mul]
  have hsq : 0 ≤ ((∑ x ∈ s, F x) / s.card - c) ^ 2 := sq_nonneg _
  have : (∑ x ∈ s, F x ^ 2 - 2 * c * ∑ x ∈ s, F x + s.card * c ^ 2) / s.card
      - ((∑ x ∈ s, F x ^ 2) / s.card - ((∑ x ∈ s, F x) / s.card) ^ 2)
      = ((∑ x ∈ s, F x) / s.card - c) ^ 2 := by field_simp; ring
  linarith

/-- Exchanging one element changes `f` by at most 1, on subsets of `G`. -/
def ExchLip (G : Finset α) (f : Finset α → ℝ) : Prop :=
  ∀ S ⊆ G, ∀ i ∈ S, ∀ j ∈ G, j ∉ S → |f (insert j (S.erase i)) - f S| ≤ 1

/-- Double counting: choosing a `(k+1)`-set and a marked element is choosing the element, then a
`k`-set avoiding it. -/
theorem sum_mark (G : Finset α) (k : ℕ) (F : Finset α → ℝ) :
    ∑ V ∈ G.powersetCard (k + 1), (k + 1 : ℝ) * F V =
      ∑ i ∈ G, ∑ W ∈ (G.erase i).powersetCard k, F (insert i W) := by
  have h1 : ∀ V ∈ G.powersetCard (k + 1), (k + 1 : ℝ) * F V = ∑ i ∈ V, F V := fun V hV => by
    rw [sum_const, (mem_powersetCard.mp hV).2, nsmul_eq_mul]; push_cast; ring
  rw [sum_congr rfl h1]
  rw [sum_comm' (t' := G) (s' := fun i => (G.powersetCard (k + 1)).filter (i ∈ ·))]
  · refine sum_congr rfl fun i hi => ?_
    refine sum_nbij' (fun V => V.erase i) (fun W => insert i W) ?_ ?_ ?_ ?_ ?_
    · intro V hV
      simp only [mem_coe, mem_filter, mem_powersetCard] at hV ⊢
      refine ⟨erase_subset_erase _ hV.1.1, ?_⟩
      rw [card_erase_of_mem hV.2, hV.1.2]; rfl
    · intro W hW
      simp only [mem_coe, mem_filter, mem_powersetCard] at hW ⊢
      have hiW : i ∉ W := fun h => by simpa using hW.1 h
      refine ⟨⟨insert_subset hi (hW.1.trans (erase_subset _ _)), ?_⟩, mem_insert_self _ _⟩
      rw [card_insert_of_notMem hiW, hW.2]
    · intro V hV
      simp only [mem_coe, mem_filter] at hV
      exact insert_erase hV.2
    · intro W hW
      simp only [mem_coe, mem_powersetCard] at hW
      have hiW : i ∉ W := fun h => by simpa using hW.1 h
      exact erase_insert hiW
    · intro V hV
      simp only [mem_filter] at hV
      rw [insert_erase hV.2]
  · intro V i
    constructor
    · rintro ⟨hV, hi⟩; exact ⟨mem_filter.mpr ⟨hV, hi⟩, (mem_powersetCard.mp hV).1 hi⟩
    · rintro ⟨hV, _⟩; exact ⟨(mem_filter.mp hV).1, (mem_filter.mp hV).2⟩

/-- Mean square distance to `c` splits as variance plus squared bias (in sum form). -/
theorem sum_sq_shift {β : Type*} (s : Finset β) (hs : s.Nonempty) (F : β → ℝ) (c : ℝ) :
    ∑ x ∈ s, (F x - c) ^ 2 = s.card * var s F + s.card * (avg s F - c) ^ 2 := by
  have hc : (s.card : ℝ) ≠ 0 := by exact_mod_cast hs.card_pos.ne'
  rw [var_eq s hs]
  unfold avg
  have e : ∀ x, (F x - c) ^ 2 = F x ^ 2 - 2 * c * F x + c ^ 2 := fun x => by ring
  simp only [e, sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const, nsmul_eq_mul]
  field_simp
  ring

theorem var_empty {β : Type*} (F : β → ℝ) : var (∅ : Finset β) F = 0 := by simp [var, avg]

theorem var_nonneg {β : Type*} (s : Finset β) (F : β → ℝ) : 0 ≤ var s F := by
  unfold var avg
  exact div_nonneg (sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg _)

theorem exchLip_insert (G : Finset α) (f : Finset α → ℝ) (hf : ExchLip G f) (i : α) (hi : i ∈ G) :
    ExchLip (G.erase i) (fun W => f (insert i W)) := by
  intro S hS a ha b hb hbS
  have hai : a ≠ i := fun h => by simpa [h] using hS ha
  have hbi : b ≠ i := (mem_erase.mp hb).1
  have hS' : insert i S ⊆ G := insert_subset hi (hS.trans (erase_subset _ _))
  have := hf (insert i S) hS' a (mem_insert_of_mem ha) b (mem_erase.mp hb).2 (by simp [hbi, hbS])
  have e : insert i (insert b (S.erase a)) = insert b ((insert i S).erase a) := by
    ext x; simp only [mem_insert, mem_erase]
    constructor
    · rintro (rfl | rfl | ⟨h1, h2⟩)
      · exact Or.inr ⟨hai.symm, Or.inl rfl⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨h1, Or.inr h2⟩
    · rintro (rfl | ⟨h1, rfl | h2⟩)
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl rfl
      · exact Or.inr (Or.inr ⟨h1, h2⟩)
  simpa only [e] using this

/-- Swapping `i` and `j` in a set containing `i`. -/
theorem map_swap_of_mem (S : Finset α) (i j : α) (hi : i ∈ S) (hj : j ∈ S) :
    S.map (Equiv.swap i j).toEmbedding = S := by
  ext x
  rw [mem_map_equiv, Equiv.symm_swap, Equiv.swap_apply_def]
  split_ifs with h1 h2
  · subst h1; simp [hi, hj]
  · subst h2; simp [hi, hj]
  · rfl

theorem map_swap_of_not_mem (S : Finset α) (i j : α) (hi : i ∈ S) (hj : j ∉ S) :
    S.map (Equiv.swap i j).toEmbedding = insert j (S.erase i) := by
  ext x
  rw [mem_map_equiv, Equiv.symm_swap, Equiv.swap_apply_def, mem_insert, mem_erase]
  have hij : i ≠ j := fun h => hj (h ▸ hi)
  split_ifs with h1 h2
  · subst h1; simp [hj, hij]
  · subst h2; simp [hi, hij]
  · simp [h1, h2]

/-- Moving the marked element changes the conditional mean by at most 1. -/
theorem cond_mean_close (G : Finset α) (f : Finset α → ℝ) (hf : ExchLip G f) (k : ℕ)
    (i j : α) (hi : i ∈ G) (hj : j ∈ G) :
    |avg ((G.erase i).powersetCard k) (fun W => f (insert i W)) -
      avg ((G.erase j).powersetCard k) (fun W => f (insert j W))| ≤ 1 := by
  by_cases hij : i = j
  · subst hij; simp
  set σ := Equiv.swap i j
  set A := (G.erase i).powersetCard k
  set B := (G.erase j).powersetCard k
  have hσG : ∀ x ∈ G, σ x ∈ G := fun x hx => by
    simp only [σ, Equiv.swap_apply_def]; split_ifs <;> assumption
  have hmapA : ∀ W ∈ A, W.map σ.toEmbedding ∈ B := fun W hW => by
    rw [mem_powersetCard] at hW ⊢
    refine ⟨fun y hy => ?_, by rw [card_map]; exact hW.2⟩
    rw [mem_map_equiv, Equiv.symm_swap] at hy
    have hy' := hW.1 hy
    rw [mem_erase] at hy' ⊢
    refine ⟨fun h => hy'.1 (by subst h; simp [σ]), ?_⟩
    have := hσG _ hy'.2
    simpa [σ] using this
  have hinv : ∀ W : Finset α, (W.map σ.toEmbedding).map σ.toEmbedding = W := fun W => by
    rw [map_map]; ext x; simp [σ]
  have hBA : ∀ W ∈ B, W.map σ.toEmbedding ∈ A := fun W hW => by
    rw [mem_powersetCard] at hW ⊢
    refine ⟨fun y hy => ?_, by rw [card_map]; exact hW.2⟩
    rw [mem_map_equiv, Equiv.symm_swap] at hy
    have hy' := hW.1 hy
    rw [mem_erase] at hy' ⊢
    refine ⟨fun h => hy'.1 (by subst h; simp [σ]), ?_⟩
    have := hσG _ hy'.2
    simpa [σ] using this
  have hsum : ∑ W ∈ A, f (insert j (W.map σ.toEmbedding)) = ∑ W ∈ B, f (insert j W) :=
    sum_nbij' (fun W => W.map σ.toEmbedding) (fun W => W.map σ.toEmbedding)
      (fun W hW => hmapA W hW) (fun W hW => hBA W hW) (fun W _ => hinv W) (fun W _ => hinv W)
      (fun W _ => rfl)
  have hcard : B.card = A.card := by
    simp only [A, B, card_powersetCard, card_erase_of_mem hi, card_erase_of_mem hj]
  have hterm : ∀ W ∈ A, |f (insert i W) - f (insert j (W.map σ.toEmbedding))| ≤ 1 := by
    intro W hW
    rw [mem_powersetCard] at hW
    have hiW : i ∉ W := fun h => by simpa using hW.1 h
    have e : insert j (W.map σ.toEmbedding) = (insert i W).map σ.toEmbedding := by
      rw [map_insert]; simp [σ]
    rw [e]
    by_cases hjW : j ∈ insert i W
    · rw [map_swap_of_mem _ i j (mem_insert_self _ _) hjW]; simp
    · rw [map_swap_of_not_mem _ i j (mem_insert_self _ _) hjW, abs_sub_comm]
      exact hf _ (insert_subset hi (hW.1.trans (erase_subset _ _))) i (mem_insert_self _ _) j hj hjW
  unfold avg
  rw [← hsum, hcard]
  rcases A.eq_empty_or_nonempty with hA | hA
  · simp [hA]
  have hc : (0 : ℝ) < A.card := by exact_mod_cast hA.card_pos
  rw [← sub_div, ← sum_sub_distrib, abs_div, abs_of_pos hc, div_le_one hc]
  calc |∑ W ∈ A, (f (insert i W) - f (insert j (W.map σ.toEmbedding)))|
      ≤ ∑ W ∈ A, |f (insert i W) - f (insert j (W.map σ.toEmbedding))| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _W ∈ A, (1 : ℝ) := sum_le_sum hterm
    _ = A.card := by simp

/-- **Lemma 2.3.** If exchanging one element changes `f` by at most 1, then over a uniform
`k`-subset of `G` the variance of `f` is at most `k`. -/
theorem var_restrict (k : ℕ) : ∀ (G : Finset α) (f : Finset α → ℝ), ExchLip G f →
    var (G.powersetCard k) f ≤ k := by
  induction k with
  | zero =>
    intro G f _
    simp [var, avg]
  | succ k ih =>
    intro G f hf
    set P := G.powersetCard (k + 1) with hPdef
    rcases P.eq_empty_or_nonempty with hP | hP
    · rw [hP, var_empty]; positivity
    obtain ⟨V0, hV0⟩ := hP
    have hV0' := mem_powersetCard.mp hV0
    have hnk : k + 1 ≤ G.card := hV0'.2 ▸ card_le_card hV0'.1
    have hGne : G.Nonempty := card_pos.mp (by omega)
    obtain ⟨i0, hi0⟩ := hGne
    set n := G.card
    set m := (n - 1).choose k
    have hm : ∀ i ∈ G, ((G.erase i).powersetCard k).card = m := fun i hi => by
      rw [card_powersetCard, card_erase_of_mem hi]
    have hmpos : 0 < m := Nat.choose_pos (by omega)
    have hmR : (0 : ℝ) < m := by exact_mod_cast hmpos
    have hnR : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have hAne : ∀ i ∈ G, ((G.erase i).powersetCard k).Nonempty := fun i hi =>
      card_pos.mp (by rw [hm i hi]; exact hmpos)
    set g : α → ℝ := fun i => avg ((G.erase i).powersetCard k) (fun W => f (insert i W))
    set μ := avg P f
    -- counting: (k+1) |P| = n m
    have hcount : ((k : ℝ) + 1) * P.card = n * m := by
      have h := sum_mark G k (fun _ => (1 : ℝ))
      simp only [mul_one, sum_const, nsmul_eq_mul] at h
      rw [← hPdef] at h
      rw [mul_comm, h, sum_congr rfl fun i hi => by rw [hm i hi]]
      simp [n]
    have hPpos : (0 : ℝ) < P.card := by
      have : (0 : ℝ) < n * m := mul_pos hnR hmR
      rw [← hcount] at this
      exact pos_of_mul_pos_right this (by positivity)
    have hsumW : ∀ i ∈ G, ∑ W ∈ (G.erase i).powersetCard k, f (insert i W) = m * g i := fun i hi => by
      simp only [g, avg, hm i hi]; field_simp
    -- the overall mean is the mean of the conditional means
    have hμ : μ = avg G g := by
      have h := sum_mark G k f
      rw [← hPdef, ← mul_sum, sum_congr rfl hsumW, ← mul_sum] at h
      simp only [μ, avg]
      rw [div_eq_div_iff hPpos.ne' hnR.ne']
      apply mul_left_cancel₀ (show ((k : ℝ) + 1) * m ≠ 0 by positivity)
      calc ((k : ℝ) + 1) * m * ((∑ V ∈ P, f V) * n) = m * n * (((k : ℝ) + 1) * ∑ V ∈ P, f V) := by ring
        _ = m * n * (m * ∑ i ∈ G, g i) := by rw [h]
        _ = m * (∑ i ∈ G, g i) * (n * m) := by ring
        _ = m * (∑ i ∈ G, g i) * (((k : ℝ) + 1) * P.card) := by rw [hcount]
        _ = ((k : ℝ) + 1) * m * ((∑ i ∈ G, g i) * P.card) := by ring
    -- conditional means are within 1 of each other
    have hg1 : ∀ i ∈ G, (g i - g i0) ^ 2 ≤ 1 := fun i hi =>
      (sq_le_one_iff_abs_le_one _).mpr (cond_mean_close G f hf k i i0 hi hi0)
    have hgvar : ∑ i ∈ G, (g i - μ) ^ 2 ≤ n := by
      rw [sum_sq_shift G ⟨i0, hi0⟩ g μ, ← hμ, sub_self]
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, add_zero]
      have h1 := var_le G ⟨i0, hi0⟩ g (g i0)
      have h2 : avg G (fun i => (g i - g i0) ^ 2) ≤ 1 := by
        unfold avg; rw [div_le_one hnR]
        calc ∑ i ∈ G, (g i - g i0) ^ 2 ≤ ∑ _i ∈ G, (1 : ℝ) := sum_le_sum hg1
          _ = n := by simp [n]
      nlinarith
    -- inner variances are at most k
    have hinner : ∀ i ∈ G, var ((G.erase i).powersetCard k) (fun W => f (insert i W)) ≤ k :=
      fun i hi => ih _ _ (exchLip_insert G f hf i hi)
    have hS : ((k : ℝ) + 1) * ∑ V ∈ P, (f V - μ) ^ 2 ≤ m * (n * k + n) := by
      have h := sum_mark G k (fun V => (f V - μ) ^ 2)
      rw [← hPdef, ← mul_sum] at h
      rw [h]
      calc ∑ i ∈ G, ∑ W ∈ (G.erase i).powersetCard k, (f (insert i W) - μ) ^ 2
          = ∑ i ∈ G, (m * var ((G.erase i).powersetCard k) (fun W => f (insert i W)) +
              m * (g i - μ) ^ 2) := sum_congr rfl fun i hi => by
            rw [sum_sq_shift _ (hAne i hi), hm i hi]
        _ = m * (∑ i ∈ G, var ((G.erase i).powersetCard k) (fun W => f (insert i W)) +
              ∑ i ∈ G, (g i - μ) ^ 2) := by rw [sum_add_distrib, mul_add, mul_sum, mul_sum]
        _ ≤ m * (n * k + n) := by
            gcongr
            calc ∑ i ∈ G, var ((G.erase i).powersetCard k) (fun W => f (insert i W))
                ≤ ∑ _i ∈ G, (k : ℝ) := sum_le_sum hinner
              _ = n * k := by simp [n]
    show avg P (fun V => (f V - μ) ^ 2) ≤ ((k + 1 : ℕ) : ℝ)
    unfold avg
    rw [div_le_iff₀ hPpos]
    push_cast
    have hk : (0 : ℝ) < k + 1 := by positivity
    nlinarith

end SS.Fast

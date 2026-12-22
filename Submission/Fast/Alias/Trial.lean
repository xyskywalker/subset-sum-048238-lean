import Submission.Fast.Alias.Hit

/-!
# One alias trial and its coverage (Fubini per-block distinction)

`trial_cover`: for every alias `I` of the carry target `T` (`Σ_I (c mod P) = T`, `Σ_I c ≠ t`) and ANY
modulus `P` (without requiring global `Dist c P m`), the trial represents `I` with probability at least
`((1 - avg defi / x) · C(m, h) / 2^m - avg_M [¬DistOn c P M]) · 1/(h+1) · G`.
-/

open Finset

namespace SS.Fast

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- The left/right ordinary sets: `Lsel M k ⊆ Mᶜ`, and `R = Mᶜ \ L`. -/
def Rset (Lsel : Finset α → ℕ → Finset α) (M : Finset α) (k : ℕ) : Finset α := Mᶜ \ Lsel M k

/-- The trial represents `I`. -/
def Rec (c : α → ℤ) (P t T : ℤ) (Lsel : Finset α → ℕ → Finset α) (h : ℕ) (M F : Finset α) (k p' j' : ℕ)
    (I : Finset α) : Prop :=
  ∃ A X B Y : Finset α, A ⊆ Lsel M k ∧ X ⊆ M ∧ X.card = k ∧ B ⊆ Rset Lsel M k ∧ Y ⊆ M ∧ Y.card = h - k ∧
    (∑ i ∈ A, sgn F (bred c P) i + ∑ i ∈ X, sgn F (bred c P) i) % (p' : ℤ) = (j' : ℤ) ∧
    (∑ i ∈ B, sgn F (bred c P) i + ∑ i ∈ Y, sgn F (bred c P) i) % (p' : ℤ) =
      (T - ∑ i ∈ F, bred c P i - j') % (p' : ℤ) ∧
    (∑ i ∈ A, sgn F (bred c P) i + ∑ i ∈ X, sgn F (bred c P) i) +
      (∑ i ∈ B, sgn F (bred c P) i + ∑ i ∈ Y, sgn F (bred c P) i) = T - ∑ i ∈ F, bred c P i ∧
    (∑ i ∈ A, sgn F c i + ∑ i ∈ X, sgn F c i) + (∑ i ∈ B, sgn F c i + ∑ i ∈ Y, sgn F c i) ≠
      t - ∑ i ∈ F, c i ∧
    Disjoint X Y ∧ symmDiff (A ∪ B ∪ X ∪ Y) F = I

open Classical in
/-- The probability that one trial represents `I`. -/
noncomputable def trialP (c : α → ℤ) (P t T : ℤ) (Lsel : Finset α → ℕ → Finset α) (m h L' k' : ℕ)
    (I : Finset α) : ℝ :=
  avg ((univ : Finset α).powersetCard m) fun M => avg (univ : Finset α).powerset fun F =>
    avg (range (h + 1)) fun k => avg (primeSet L' k') fun p' => avg (range p') fun j' =>
      if Rec c P t T Lsel h M F k p' j' I then (1 : ℝ) else 0

/-- Summing a flipped weight over `I ∆ F`. -/
theorem sum_symmDiff_sgn (I F : Finset α) (f : α → ℤ) :
    ∑ i ∈ symmDiff I F, sgn F f i = ∑ i ∈ I, f i - ∑ i ∈ F, f i := by
  rw [sum_ind (symmDiff I F), sum_ind I, sum_ind F, ← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  unfold sgn
  simp only [mem_symmDiff]
  by_cases h1 : i ∈ I <;> by_cases h2 : i ∈ F <;> simp_all

/-- The four pieces of `J` add up to `J`. -/
theorem sum_four (Lsel : Finset α → ℕ → Finset α) (M J X : Finset α) (k : ℕ) (hL : Lsel M k ⊆ Mᶜ)
    (hX : X ⊆ J ∩ M) (f : α → ℤ) :
    (∑ i ∈ J ∩ Lsel M k, f i + ∑ i ∈ X, f i) + (∑ i ∈ J ∩ Rset Lsel M k, f i + ∑ i ∈ (J ∩ M) \ X, f i) =
      ∑ i ∈ J, f i := by
  rw [sum_ind (J ∩ Lsel M k), sum_ind X, sum_ind (J ∩ Rset Lsel M k), sum_ind ((J ∩ M) \ X), sum_ind J,
    ← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  have a1 := @hL i
  have a2 := @hX i
  unfold Rset
  simp only [mem_inter, mem_sdiff, mem_compl] at a1 a2 ⊢
  by_cases h1 : i ∈ J <;> by_cases h2 : i ∈ M <;> by_cases h3 : i ∈ Lsel M k <;> by_cases h4 : i ∈ X <;>
    simp_all

/-- The combinatorial core: a residue hit on the left weights of the block gives a representation. -/
theorem rec_of_hit (c : α → ℤ) (P t T : ℤ) (Lsel : Finset α → ℕ → Finset α) (h : ℕ) (M F I : Finset α)
    (k p' j' : ℕ) (hp' : 0 < p') (hL : Lsel M k ⊆ Mᶜ)
    (hT : ∑ i ∈ I, bred c P i = T) (ht : ∑ i ∈ I, c i ≠ t)
    (hS : (symmDiff I F ∩ M).card = h)
    (X : Finset α) (hX : X ∈ (symmDiff I F ∩ M).powersetCard k)
    (hhit : ((∑ i ∈ symmDiff I F ∩ Lsel M k, sgn F (bred c P) i + ∑ i ∈ X, sgn F (bred c P) i) % (p' : ℤ)).toNat
      = j') :
    Rec c P t T Lsel h M F k p' j' I := by
  set J := symmDiff I F
  set S := J ∩ M
  rw [mem_powersetCard] at hX
  have hp'Z : (0 : ℤ) < p' := by exact_mod_cast hp'
  set wL := ∑ i ∈ J ∩ Lsel M k, sgn F (bred c P) i + ∑ i ∈ X, sgn F (bred c P) i
  set wR := ∑ i ∈ J ∩ Rset Lsel M k, sgn F (bred c P) i + ∑ i ∈ S \ X, sgn F (bred c P) i
  have hsumb : wL + wR = T - ∑ i ∈ F, bred c P i := by
    rw [sum_four Lsel M J X k hL hX.1, sum_symmDiff_sgn, hT]
  have hsumc := sum_four Lsel M J X k hL hX.1 (sgn F c)
  rw [sum_symmDiff_sgn] at hsumc
  have hj : wL % (p' : ℤ) = (j' : ℤ) := by
    have h0 : 0 ≤ wL % (p' : ℤ) := Int.emod_nonneg _ hp'Z.ne'
    omega
  have hSX : (S \ X).card = h - k := by rw [card_sdiff_of_subset hX.1, hS, hX.2]
  refine ⟨J ∩ Lsel M k, X, J ∩ Rset Lsel M k, S \ X, inter_subset_right, hX.1.trans inter_subset_right, hX.2,
    inter_subset_right, sdiff_subset.trans inter_subset_right, hSX, hj, ?_, hsumb, ?_, disjoint_sdiff, ?_⟩
  · have : wR = (T - ∑ i ∈ F, bred c P i) - wL := by linarith
    show wR % (p' : ℤ) = _
    have hj2 : (j' : ℤ) % p' = j' :=
      Int.emod_eq_of_lt (by omega) (by rw [← hj]; exact Int.emod_lt_of_pos _ hp'Z)
    have hmod : Int.ModEq p' wL j' := by unfold Int.ModEq; rw [hj, hj2]
    rw [this]
    exact hmod.sub_left _
  · rw [hsumc]; intro h; exact ht (by linarith)
  · have hJ : J ∩ Lsel M k ∪ J ∩ Rset Lsel M k ∪ X ∪ S \ X = J := by
      ext i
      have a1 := @hL i
      have a2 : i ∈ X → i ∈ S := fun hi => hX.1 hi
      unfold Rset
      simp only [S, mem_union, mem_inter, mem_sdiff, mem_compl] at a1 a2 ⊢
      by_cases h1 : i ∈ J <;> by_cases h2 : i ∈ M <;> by_cases h3 : i ∈ Lsel M k <;> by_cases h4 : i ∈ X <;>
        simp_all
    rw [hJ]
    simp [J, symmDiff_symmDiff_cancel_right]

theorem defi_nonneg (c : α → ℤ) (V : Finset α) : 0 ≤ defi c V := by
  unfold defi
  have h1 := card_supp_le c V
  have h2 := card_supp_pos c V
  have : Real.logb 2 (supp c V).card ≤ V.card := by
    rw [Real.logb_le_iff_le_rpow (by norm_num) h2, Real.rpow_natCast]; exact_mod_cast h1
  linarith

theorem card_supp_ge (c : α → ℤ) (V : Finset α) (x : ℝ) (hx : defi c V ≤ x) :
    (2 : ℝ) ^ ((V.card : ℝ) - x) ≤ (supp c V).card := by
  unfold defi at hx
  have h2 := card_supp_pos c V
  rw [← Real.rpow_logb (by norm_num : (0 : ℝ) < 2) (by norm_num) h2]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)

theorem avg_range_ge (N : ℕ) (f : ℕ → ℝ) (hf : ∀ k ∈ range (N + 1), 0 ≤ f k) (k : ℕ) (hk : k ≤ N) :
    f k / (N + 1) ≤ avg (range (N + 1)) f := by
  unfold avg
  rw [card_range]; push_cast
  exact div_le_div_of_nonneg_right (single_le_sum hf (mem_range.mpr (by omega))) (by positivity)

theorem avg_nonneg_of {β : Type*} (s : Finset β) (f : β → ℝ) (hf : ∀ x ∈ s, 0 ≤ f x) : 0 ≤ avg s f := by
  unfold avg; exact div_nonneg (sum_nonneg hf) (Nat.cast_nonneg _)

open Classical in
/-- Fubini trial coverage: works for any modulus `P` by subtracting `avg_M [¬DistOn c P M]`. -/
theorem trial_cover (c : α → ℤ) (P t T : ℤ) (Lsel : Finset α → ℕ → Finset α) (m h L' k' Bd : ℕ)
    (hhm : h ≤ m) (hm : m ≤ Fintype.card α) (hL : ∀ M k, Lsel M k ⊆ Mᶜ)
    (I : Finset α) (hT : ∑ i ∈ I, bred c P i = T) (ht : ∑ i ∈ I, c i ≠ t)
    (x : ℝ) (hx : 0 < x) (hL' : 2 ≤ L') (hk' : 2 * (L' + k') ≤ 2 ^ k')
    (hBd : ∀ F U V : Finset α, (∑ i ∈ U, sgn F (bred c P) i - ∑ i ∈ V, sgn F (bred c P) i).natAbs < 2 ^ Bd) :
    ((1 - avg ((univ : Finset α).powersetCard h) (defi c) / x) * ((m.choose h : ℝ) / 2 ^ m) -
        avg ((univ : Finset α).powersetCard m) (fun M => if DistOn c P M then (0 : ℝ) else 1)) *
      (1 / (h + 1)) *
      (1 / (((h + 1) / (2 : ℝ) ^ ((h : ℝ) - x) + Bd / (L' * ((2 : ℝ) ^ L' - 2))) * 2 ^ (L' + k'))) ≤
      trialP c P t T Lsel m h L' k' I := by
  set β : ℝ := Bd / (L' * ((2 : ℝ) ^ L' - 2))
  set G : ℝ := 1 / (((h + 1) / (2 : ℝ) ^ ((h : ℝ) - x) + β) * 2 ^ (L' + k'))
  have h4 : (4 : ℝ) ≤ 2 ^ L' := by
    have : (2 : ℝ) ^ 2 ≤ 2 ^ L' := pow_le_pow_right₀ (by norm_num) hL'
    linarith
  have hβ : 0 ≤ β := by
    apply div_nonneg (Nat.cast_nonneg _); apply mul_nonneg (Nat.cast_nonneg _); linarith
  have hG : 0 ≤ G := by positivity
  set good : Finset α → Finset α → Prop := fun M F =>
    (symmDiff I F ∩ M).card = h ∧ defi c (symmDiff I F ∩ M) ≤ x
  -- per (M, F): requires `good M F` AND `DistOn c P M`
  have perMF : ∀ M ∈ (univ : Finset α).powersetCard m, ∀ F : Finset α,
      ((if good M F then (1 : ℝ) else 0) - (if DistOn c P M then (0 : ℝ) else 1)) * (G / (h + 1)) ≤
        avg (range (h + 1)) fun k => avg (primeSet L' k') fun p' => avg (range p') fun j' =>
          if Rec c P t T Lsel h M F k p' j' I then (1 : ℝ) else 0 := by
    intro M _ F
    have hnn : ∀ k ∈ range (h + 1), 0 ≤ avg (primeSet L' k') fun p' => avg (range p') fun j' =>
        if Rec c P t T Lsel h M F k p' j' I then (1 : ℝ) else 0 :=
      fun k _ => avg_nonneg_of _ _ fun p' _ => avg_nonneg_of _ _ fun j' _ => by split_ifs <;> norm_num
    by_cases hD : DistOn c P M
    swap
    · rw [if_neg hD]
      have hle0 : ((if good M F then (1 : ℝ) else 0) - 1) * (G / (h + 1)) ≤ 0 := by
        split_ifs
        · simp
        · nlinarith [show (0 : ℝ) ≤ G / (h + 1) by positivity]
      exact hle0.trans (avg_nonneg_of _ _ hnn)
    rw [if_pos hD, sub_zero]
    split_ifs with hg
    swap
    · rw [zero_mul]; exact avg_nonneg_of _ _ hnn
    obtain ⟨hS, hdx⟩ := hg
    set J := symmDiff I F
    set S := J ∩ M
    obtain ⟨k, hk, hlev⟩ := exists_level (sgn F c) S
    rw [hS] at hk hlev
    rw [card_supp_sgn] at hlev
    have htr := level_transfer_on c P M hD F S inter_subset_right k
    set a : ℤ := ∑ i ∈ J ∩ Lsel M k, sgn F (bred c P) i
    set W : Finset ℤ := (S.powersetCard k).image fun X => a + ∑ i ∈ X, sgn F (bred c P) i
    have hWcard : W.card = (levelSums (sgn F (bred c P)) S k).card := by
      unfold W levelSums
      have e : (S.powersetCard k).image (fun X => a + ∑ i ∈ X, sgn F (bred c P) i) =
          ((S.powersetCard k).image (fun X => ∑ i ∈ X, sgn F (bred c P) i)).image (fun z => a + z) := by
        rw [image_image]; rfl
      rw [e]
      exact card_image_of_injective _ (add_right_injective a)
    have hsupp := card_supp_ge c S x hdx
    rw [hS] at hsupp
    have hWge : (2 : ℝ) ^ ((h : ℝ) - x) / (h + 1) ≤ W.card := by
      rw [div_le_iff₀ (by positivity), hWcard]
      have : ((levelSums (sgn F c) S k).card : ℝ) ≤ (levelSums (sgn F (bred c P)) S k).card := by
        exact_mod_cast htr
      nlinarith
    have hWpos : (0 : ℝ) < W.card := lt_of_lt_of_le (by positivity) hWge
    have hWne : W.Nonempty := by
      rw [← card_pos]; exact_mod_cast hWpos
    have hhit := hit_prob L' k' Bd hL' hk' W hWne (by
      intro x hx y hy
      obtain ⟨X, _, rfl⟩ := mem_image.mp hx
      obtain ⟨Y, _, rfl⟩ := mem_image.mp hy
      rw [add_sub_add_left_eq_sub]; exact hBd F X Y)
    have hGle : G ≤ 1 / ((1 / W.card + β) * 2 ^ (L' + k')) := by
      apply one_div_le_one_div_of_le (by positivity)
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      have : 1 / (W.card : ℝ) ≤ (h + 1) / 2 ^ ((h : ℝ) - x) := by
        rw [div_le_div_iff₀ hWpos (by positivity)]
        rw [div_le_iff₀ (by positivity)] at hWge
        linarith
      linarith
    have hrec : (avg (primeSet L' k') fun p' => avg (range p')
          fun j' => if ∃ w ∈ W, (w % (p' : ℤ)).toNat = j' then (1 : ℝ) else 0) ≤
        avg (primeSet L' k') fun p' => avg (range p') fun j' =>
          if Rec c P t T Lsel h M F k p' j' I then (1 : ℝ) else 0 := by
      apply avg_le_avg; intro p' hp'
      apply avg_le_avg; intro j' _
      split_ifs with h1 h2 <;> try norm_num
      exfalso; apply h2
      obtain ⟨w, hw, hwj⟩ := h1
      obtain ⟨X, hX, rfl⟩ := mem_image.mp hw
      exact rec_of_hit c P t T Lsel h M F I k p' j' (mem_primeSet hp').1.pos (hL M k) hT ht hS X hX hwj
    have hk1 := avg_range_ge h _ hnn k hk
    rw [one_mul]
    calc G / (h + 1) ≤ (1 / ((1 / W.card + β) * 2 ^ (L' + k'))) / (h + 1) :=
          div_le_div_of_nonneg_right hGle (by positivity)
      _ ≤ (avg (primeSet L' k') fun p' => avg (range p') fun j' =>
          if Rec c P t T Lsel h M F k p' j' I then (1 : ℝ) else 0) / (h + 1) :=
          div_le_div_of_nonneg_right (hhit.trans hrec) (by positivity)
      _ ≤ _ := hk1
  -- average over (M, F)
  have hblock := half_block_prob I m h hhm hm (fun S => defi c S ≤ x)
  have hfrac := frac_le_ge ((univ : Finset α).powersetCard h)
    (powersetCard_nonempty.mpr (by rw [card_univ]; omega)) (defi c) (fun V _ => defi_nonneg c V) x hx
  rw [card_powersetCard, card_univ] at hfrac
  have hK : (0 : ℝ) ≤ (m.choose h : ℝ) / 2 ^ m := by positivity
  have hGh : (0 : ℝ) ≤ G / (h + 1) := by positivity
  have hmain := mul_le_mul_of_nonneg_right (sub_le_sub_right (mul_le_mul_of_nonneg_right hfrac hK)
    (avg ((univ : Finset α).powersetCard m) (fun M => if DistOn c P M then (0 : ℝ) else 1))) hGh
  have amc : ∀ {β : Type _} (s : Finset β) (f : β → ℝ) (K : ℝ), avg s (fun x => f x * K) = avg s f * K := by
    intro β s f K; unfold avg; rw [← sum_mul]; ring
  have asub : ∀ {β : Type _} (s : Finset β) (f g : β → ℝ), avg s (fun x => f x - g x) = avg s f - avg s g := by
    intro β s f g; unfold avg; rw [sum_sub_distrib, sub_div]
  have aconst : ∀ {β : Type _} (s : Finset β) (hs : s.Nonempty) (r : ℝ), avg s (fun _ => r) = r := by
    intro β s hs r; unfold avg; rw [sum_const, nsmul_eq_mul]
    have h0 : (s.card : ℝ) ≠ 0 := by exact_mod_cast hs.card_pos.ne'
    field_simp [h0]
  have hPne : ((univ : Finset α).powerset).Nonempty := ⟨∅, mem_powerset.mpr (empty_subset _)⟩
  calc ((1 - avg ((univ : Finset α).powersetCard h) (defi c) / x) * ((m.choose h : ℝ) / 2 ^ m) -
          avg ((univ : Finset α).powersetCard m) (fun M => if DistOn c P M then (0 : ℝ) else 1)) *
        (1 / (h + 1)) * G
      = ((1 - avg ((univ : Finset α).powersetCard h) (defi c) / x) * ((m.choose h : ℝ) / 2 ^ m) -
          avg ((univ : Finset α).powersetCard m) (fun M => if DistOn c P M then (0 : ℝ) else 1)) * (G / (h + 1)) := by
        ring
    _ ≤ ((((univ : Finset α).powersetCard h).filter fun S => defi c S ≤ x).card /
          ((Fintype.card α).choose h : ℝ) * ((m.choose h : ℝ) / 2 ^ m) -
          avg ((univ : Finset α).powersetCard m) (fun M => if DistOn c P M then (0 : ℝ) else 1)) * (G / (h + 1)) :=
        hmain
    _ = avg ((univ : Finset α).powersetCard m) (fun M => avg (univ : Finset α).powerset (fun F =>
          ((if good M F then (1 : ℝ) else 0) - (if DistOn c P M then (0 : ℝ) else 1)) * (G / (h + 1)))) := by
        rw [← hblock, ← asub, ← amc]
        congr 1; ext M
        rw [amc, asub, aconst _ hPne]
    _ ≤ trialP c P t T Lsel m h L' k' I := by
        unfold trialP
        apply avg_le_avg; intro M hM
        apply avg_le_avg; intro F _
        exact perMF M hM F

end SS.Fast

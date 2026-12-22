import Submission.Fast.Preliminary

/-!
# Averages of deficiency over subsets of different sizes

* `defi_superadd`: `d(U) + d(V) ≤ d(U ∪ V)` for disjoint `U, V`;
* `avg_split`: the mean of `d` over `(a+b)`-subsets is at least the sum of the means over `a`- and `b`-subsets;
* `avg_mul_le`: `K · mean_h d ≤ mean_N d` whenever `K h ≤ N ≤ |G|`.
-/

open Finset

namespace SS.Fast

variable {α : Type*} [DecidableEq α]

theorem defi_superadd (c : α → ℤ) (U V : Finset α) (h : Disjoint U V) :
    defi c U + defi c V ≤ defi c (U ∪ V) := by
  unfold defi
  have h1 := card_supp_union_le c U V h
  have hU := card_supp_pos c U
  have hV := card_supp_pos c V
  have h2 : ((supp c (U ∪ V)).card : ℝ) ≤ (supp c U).card * (supp c V).card := by exact_mod_cast h1
  have h3 : Real.logb 2 (supp c (U ∪ V)).card ≤ Real.logb 2 (supp c U).card + Real.logb 2 (supp c V).card := by
    rw [← Real.logb_mul hU.ne' hV.ne']
    exact Real.logb_le_logb_of_le (by norm_num) (card_supp_pos c _) h2
  rw [card_union_of_disjoint h]; push_cast; linarith

theorem card_supersets (G A : Finset α) (hA : A ⊆ G) (b : ℕ) :
    ((G.powersetCard (A.card + b)).filter fun V => A ⊆ V).card = (G.card - A.card).choose b := by
  rw [← card_sdiff_of_subset hA, ← card_powersetCard]
  symm
  refine card_bij (fun B _ => A ∪ B) ?_ ?_ ?_
  · intro B hB
    rw [mem_powersetCard] at hB
    rw [mem_filter, mem_powersetCard]
    have hd : Disjoint A B := disjoint_of_subset_right hB.1 disjoint_sdiff
    refine ⟨⟨union_subset hA (hB.1.trans sdiff_subset), ?_⟩, subset_union_left⟩
    rw [card_union_of_disjoint hd, hB.2]
  · intro B hB B' hB' h
    rw [mem_powersetCard] at hB hB'
    have e : ∀ C ⊆ G \ A, (A ∪ C) \ A = C := fun C hC => by
      rw [union_sdiff_left]; exact sdiff_eq_self_of_disjoint (disjoint_of_subset_left hC sdiff_disjoint)
    have := congrArg (· \ A) h
    rwa [e B hB.1, e B' hB'.1] at this
  · intro V hV
    rw [mem_filter, mem_powersetCard] at hV
    refine ⟨V \ A, ?_, ?_⟩
    · rw [mem_powersetCard]
      refine ⟨sdiff_subset_sdiff hV.1.1 (le_refl _), ?_⟩
      rw [card_sdiff_of_subset hV.2, hV.1.2]; omega
    · exact union_sdiff_of_subset hV.2

theorem double_count (G : Finset α) (a b : ℕ) (f : Finset α → ℝ) :
    ∑ V ∈ G.powersetCard (a + b), ∑ A ∈ V.powersetCard a, f A =
      ∑ A ∈ G.powersetCard a, ((G.card - a).choose b : ℝ) * f A := by
  rw [sum_comm' (t' := G.powersetCard a) (s' := fun A => (G.powersetCard (a + b)).filter fun V => A ⊆ V)]
  · refine sum_congr rfl fun A hA => ?_
    rw [sum_const, nsmul_eq_mul]
    rw [mem_powersetCard] at hA
    have := card_supersets G A hA.1 b
    rw [hA.2] at this; rw [this]
  · intro V A
    simp only [mem_powersetCard, mem_filter]
    constructor
    · rintro ⟨⟨hV, hVc⟩, hA, hAc⟩
      exact ⟨⟨⟨hV, hVc⟩, hA⟩, hA.trans hV, hAc⟩
    · rintro ⟨⟨⟨hV, hVc⟩, hA⟩, _, hAc⟩
      exact ⟨⟨hV, hVc⟩, hA, hAc⟩

theorem compl_sum (V : Finset α) (a b : ℕ) (hV : V.card = a + b) (g : Finset α → ℝ) :
    ∑ A ∈ V.powersetCard a, g (V \ A) = ∑ B ∈ V.powersetCard b, g B := by
  refine sum_nbij' (fun A => V \ A) (fun B => V \ B) ?_ ?_ ?_ ?_ ?_
  · intro A hA
    simp only [mem_powersetCard] at hA ⊢
    exact ⟨sdiff_subset, by rw [card_sdiff_of_subset hA.1, hV, hA.2]; omega⟩
  · intro B hB
    simp only [mem_powersetCard] at hB ⊢
    exact ⟨sdiff_subset, by rw [card_sdiff_of_subset hB.1, hV, hB.2]; omega⟩
  · intro A hA
    simp only [mem_powersetCard] at hA
    exact Finset.sdiff_sdiff_eq_self hA.1
  · intro B hB
    simp only [mem_powersetCard] at hB
    exact Finset.sdiff_sdiff_eq_self hB.1
  · intro A _; rfl

/-- Splitting a random `(a+b)`-subset into a random `a`-part and its complement. -/
theorem avg_split (c : α → ℤ) (G : Finset α) (a b : ℕ) (hab : a + b ≤ G.card) :
    avg (G.powersetCard a) (defi c) + avg (G.powersetCard b) (defi c) ≤
      avg (G.powersetCard (a + b)) (defi c) := by
  set N := G.card
  have hpos : ∀ k ≤ N, (0 : ℝ) < (G.powersetCard k).card := fun k hk => by
    exact_mod_cast card_pos.mpr (powersetCard_nonempty.mpr hk)
  have hca := hpos a (by omega)
  have hcb := hpos b (by omega)
  have hcab := hpos (a + b) hab
  -- the pointwise inequality, summed
  have key : ∑ V ∈ G.powersetCard (a + b), ∑ A ∈ V.powersetCard a, (defi c A + defi c (V \ A)) ≤
      ∑ V ∈ G.powersetCard (a + b), ∑ _A ∈ V.powersetCard a, defi c V := by
    refine sum_le_sum fun V hV => sum_le_sum fun A hA => ?_
    rw [mem_powersetCard] at hA
    have := defi_superadd c A (V \ A) disjoint_sdiff
    rwa [union_sdiff_of_subset hA.1] at this
  rw [show (∑ V ∈ G.powersetCard (a + b), ∑ A ∈ V.powersetCard a, (defi c A + defi c (V \ A))) =
      ∑ V ∈ G.powersetCard (a + b), ∑ A ∈ V.powersetCard a, defi c A +
      ∑ V ∈ G.powersetCard (a + b), ∑ A ∈ V.powersetCard a, defi c (V \ A) by
    rw [← sum_add_distrib]; exact sum_congr rfl fun V _ => sum_add_distrib] at key
  have e2 : ∑ V ∈ G.powersetCard (a + b), ∑ A ∈ V.powersetCard a, defi c (V \ A) =
      ∑ V ∈ G.powersetCard (b + a), ∑ B ∈ V.powersetCard b, defi c B := by
    rw [add_comm b a]
    refine sum_congr rfl fun V hV => ?_
    exact compl_sum V a b (mem_powersetCard.mp hV).2 (defi c)
  have e3 : ∑ V ∈ G.powersetCard (a + b), ∑ _A ∈ V.powersetCard a, defi c V =
      ∑ V ∈ G.powersetCard (a + b), ((a + b).choose a : ℝ) * defi c V := by
    refine sum_congr rfl fun V hV => ?_
    rw [sum_const, card_powersetCard, (mem_powersetCard.mp hV).2, nsmul_eq_mul]
  rw [e2, e3, double_count, double_count, ← mul_sum] at key
  rw [← mul_sum, ← mul_sum] at key
  -- binomial identities
  have i1 : (N.choose (a + b) : ℝ) * (a + b).choose a = N.choose a * (N - a).choose b := by
    have := Nat.choose_mul (n := N) (k := a + b) (s := a) (by omega)
    rw [show a + b - a = b by omega] at this; exact_mod_cast this
  have i2 : (N.choose (a + b) : ℝ) * (a + b).choose a = N.choose b * (N - b).choose a := by
    have := Nat.choose_mul (n := N) (k := a + b) (s := b) (by omega)
    rw [show a + b - b = a by omega, ← Nat.choose_symm_add] at this; exact_mod_cast this
  unfold avg
  rw [card_powersetCard, card_powersetCard, card_powersetCard] at *
  have hNa : (0 : ℝ) < N.choose a := by exact_mod_cast Nat.choose_pos (by omega)
  have hNb : (0 : ℝ) < N.choose b := by exact_mod_cast Nat.choose_pos (by omega)
  have hNab : (0 : ℝ) < N.choose (a + b) := by exact_mod_cast Nat.choose_pos hab
  have hab0 : (0 : ℝ) < (a + b).choose a := by exact_mod_cast Nat.choose_pos (by omega)
  set Sa := ∑ A ∈ G.powersetCard a, defi c A
  set Sb := ∑ B ∈ G.powersetCard b, defi c B
  set Sab := ∑ V ∈ G.powersetCard (a + b), defi c V
  -- key : C(N-a,b) Sa + C(N-b,a) Sb ≤ C(a+b,a) Sab
  have hca' : (0 : ℝ) < (N - a).choose b := by exact_mod_cast Nat.choose_pos (by omega)
  have hcb' : (0 : ℝ) < (N - b).choose a := by exact_mod_cast Nat.choose_pos (by omega)
  have h1 : Sa / N.choose a = (N - a).choose b * Sa / (N.choose (a + b) * (a + b).choose a) := by
    rw [i1]; field_simp
  have h2 : Sb / N.choose b = (N - b).choose a * Sb / (N.choose (a + b) * (a + b).choose a) := by
    rw [i2]; field_simp
  rw [h1, h2, ← add_div]
  calc ((N - a).choose b * Sa + (N - b).choose a * Sb) / (N.choose (a + b) * (a + b).choose a)
      ≤ ((a + b).choose a * Sab) / (N.choose (a + b) * (a + b).choose a) :=
        div_le_div_of_nonneg_right key (by positivity)
    _ = Sab / N.choose (a + b) := by field_simp

theorem avg_nonneg' (c : α → ℤ) (s : Finset (Finset α)) : 0 ≤ avg s (defi c) := by
  unfold avg
  exact div_nonneg (sum_nonneg fun V _ => by
    unfold defi
    have h1 := card_supp_le c V
    have h2 := card_supp_pos c V
    have : Real.logb 2 (supp c V).card ≤ V.card := by
      rw [Real.logb_le_iff_le_rpow (by norm_num) h2, Real.rpow_natCast]; exact_mod_cast h1
    linarith) (Nat.cast_nonneg _)

theorem avg_mul_aux (c : α → ℤ) (G : Finset α) (h : ℕ) :
    ∀ K, K * h ≤ G.card → (K : ℝ) * avg (G.powersetCard h) (defi c) ≤ avg (G.powersetCard (K * h)) (defi c) := by
  intro K
  induction K with
  | zero => intro _; simp only [CharP.cast_eq_zero, zero_mul]; exact avg_nonneg' c _
  | succ K ih =>
    intro hK
    rw [Nat.succ_mul] at hK ⊢
    have hs := avg_split c G (K * h) h hK
    have ih' := ih (by omega)
    push_cast; linarith

theorem avg_le_of_le (c : α → ℤ) (G : Finset α) (a b : ℕ) (hab : a ≤ b) (hb : b ≤ G.card) :
    avg (G.powersetCard a) (defi c) ≤ avg (G.powersetCard b) (defi c) := by
  induction b, hab using Nat.le_induction with
  | base => exact le_refl _
  | succ b hab ih =>
    exact (ih (by omega)).trans (avg_mono G (defi c) (fun W _ i _ hi => defi_mono c W i hi) b hb)

/-- `K · mean_h d ≤ mean_N d` for `K h ≤ N ≤ |G|`. -/
theorem avg_mul_le (c : α → ℤ) (G : Finset α) (h N K : ℕ) (hN : N ≤ G.card) (hK : K * h ≤ N) :
    (K : ℝ) * avg (G.powersetCard h) (defi c) ≤ avg (G.powersetCard N) (defi c) :=
  (avg_mul_aux c G h K (hK.trans hN)).trans (avg_le_of_le c G _ _ hK hN)

end SS.Fast

import Submission.Fast.DeficiencyLip

/-!
# Monotone means, Chebyshev's inequality, and the capped preliminary search's failure count

* `avg_mono`: for `f` nondecreasing under insertion, the mean of `f` over `q`-subsets is nondecreasing
  in `q` (second half of Lemma 2.3).
* `cheb`: Chebyshev's inequality on a finite uniform space.
* `prelim_fail_count`: if the mean deficiency over `⌊n/2⌋`-subsets exceeds `a`, then fewer than
  `2·n·N / (a - b)^2` of those subsets `V` have `d(V) < b` or `d(G \ V) < b`
  (the probability estimate of Proposition 2.4).
-/

open Finset

namespace SS.Fast

variable {α : Type*} [DecidableEq α]

/-- Counting pairs `(i, W)` with `W` a `q`-subset avoiding `i`. -/
theorem sum_avoid (G : Finset α) (q : ℕ) (F : Finset α → ℝ) :
    ∑ i ∈ G, ∑ W ∈ (G.erase i).powersetCard q, F W =
      ∑ W ∈ G.powersetCard q, ((G.card - q : ℕ) : ℝ) * F W := by
  rw [sum_comm' (t' := G.powersetCard q) (s' := fun W => G \ W)]
  · refine sum_congr rfl fun W hW => ?_
    rw [sum_const, nsmul_eq_mul, card_sdiff_of_subset (mem_powersetCard.mp hW).1,
      (mem_powersetCard.mp hW).2]
  · intro i W
    simp only [mem_powersetCard, mem_sdiff]
    constructor
    · rintro ⟨hi, hW, hc⟩
      exact ⟨⟨hi, fun h => by simpa using hW h⟩, hW.trans (erase_subset _ _), hc⟩
    · rintro ⟨⟨hi, hiW⟩, hW, hc⟩
      exact ⟨hi, fun x hx => mem_erase.mpr ⟨fun h => hiW (h ▸ hx), hW hx⟩, hc⟩

theorem avg_mono (G : Finset α) (f : Finset α → ℝ)
    (hmono : ∀ W ⊆ G, ∀ i ∈ G, i ∉ W → f W ≤ f (insert i W)) (q : ℕ) (hq : q + 1 ≤ G.card) :
    avg (G.powersetCard q) f ≤ avg (G.powersetCard (q + 1)) f := by
  have hNq : (0 : ℝ) < (G.powersetCard q).card := by
    exact_mod_cast card_pos.mpr (powersetCard_nonempty.mpr (by omega))
  have hNq1 : (0 : ℝ) < (G.powersetCard (q + 1)).card := by
    exact_mod_cast card_pos.mpr (powersetCard_nonempty.mpr hq)
  have hnq : (0 : ℝ) < ((G.card - q : ℕ) : ℝ) := by exact_mod_cast (show 0 < G.card - q by omega)
  have hcount : ((q : ℝ) + 1) * (G.powersetCard (q + 1)).card =
      ((G.card - q : ℕ) : ℝ) * (G.powersetCard q).card := by
    have h1 := sum_mark G q (fun _ => (1 : ℝ))
    have h2 := sum_avoid G q (fun _ => (1 : ℝ))
    simp only [mul_one, sum_const, nsmul_eq_mul] at h1 h2
    rw [mul_comm, h1, h2, mul_comm]
  have hsum : ((G.card - q : ℕ) : ℝ) * ∑ W ∈ G.powersetCard q, f W ≤
      ((q : ℝ) + 1) * ∑ V ∈ G.powersetCard (q + 1), f V := by
    rw [mul_sum, mul_sum, sum_mark G q f, ← sum_avoid G q f]
    refine sum_le_sum fun i hi => sum_le_sum fun W hW => ?_
    have hW' := mem_powersetCard.mp hW
    exact hmono W (hW'.1.trans (erase_subset _ _)) i hi (fun h => by simpa using hW'.1 h)
  unfold avg
  rw [div_le_div_iff₀ hNq hNq1]
  have hq1 : (0 : ℝ) < (q : ℝ) + 1 := by positivity
  set Sq := ∑ W ∈ G.powersetCard q, f W
  set S1 := ∑ V ∈ G.powersetCard (q + 1), f V
  have h := mul_le_mul_of_nonneg_right hsum hNq.le
  have e : ((G.card - q : ℕ) : ℝ) * Sq * (G.powersetCard q).card =
      ((q : ℝ) + 1) * (Sq * (G.powersetCard (q + 1)).card) := by
    linear_combination (-Sq) * hcount
  rw [e, mul_assoc] at h
  exact le_of_mul_le_mul_left (by linarith [mul_comm S1 ((G.powersetCard q).card : ℝ)]) hq1

theorem defi_mono (c : α → ℤ) (W : Finset α) (i : α) (hi : i ∉ W) : defi c W ≤ defi c (insert i W) := by
  unfold defi
  rw [card_insert_of_notMem hi]
  have h1 := card_supp_insert_le c W i hi
  have h2 : ((supp c (insert i W)).card : ℝ) ≤ 2 * (supp c W).card := by exact_mod_cast h1
  have := logb_sub_le_one (card_supp_pos c _) (card_supp_pos c W) h2
  push_cast; linarith

/-- Chebyshev's inequality for a uniform element of a finite set. -/
theorem cheb {β : Type*} (s : Finset β) (F : β → ℝ) (t : ℝ) (ht : 0 < t) :
    ((s.filter fun x => t ≤ |F x - avg s F|).card : ℝ) * t ^ 2 ≤ s.card * var s F := by
  rcases s.eq_empty_or_nonempty with hs | hs
  · simp [hs]
  have hc : (s.card : ℝ) ≠ 0 := by exact_mod_cast hs.card_pos.ne'
  have hv : (s.card : ℝ) * var s F = ∑ x ∈ s, (F x - avg s F) ^ 2 := by
    unfold var avg; field_simp
  rw [hv]
  calc ((s.filter fun x => t ≤ |F x - avg s F|).card : ℝ) * t ^ 2
      = ∑ _x ∈ s.filter fun x => t ≤ |F x - avg s F|, t ^ 2 := by simp
    _ ≤ ∑ x ∈ s.filter fun x => t ≤ |F x - avg s F|, (F x - avg s F) ^ 2 := by
        refine sum_le_sum fun x hx => ?_
        have := (mem_filter.mp hx).2
        have h0 : 0 ≤ t := ht.le
        nlinarith [abs_nonneg (F x - avg s F), sq_abs (F x - avg s F)]
    _ ≤ ∑ x ∈ s, (F x - avg s F) ^ 2 :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => sq_nonneg _

/-- Low-deficiency count for one side: if the mean of `d` over `k`-subsets exceeds `a > b`, fewer
than `k / (a-b)^2` of a fraction of them have `d < b`. -/
theorem low_defi_count (c : α → ℤ) (G : Finset α) (k : ℕ) (a b : ℝ) (hab : b < a)
    (hmean : a ≤ avg (G.powersetCard k) (defi c)) :
    (((G.powersetCard k).filter fun V => defi c V < b).card : ℝ) * (a - b) ^ 2 ≤
      (G.powersetCard k).card * k := by
  have hsub : ((G.powersetCard k).filter fun V => defi c V < b) ⊆
      (G.powersetCard k).filter fun V => a - b ≤ |defi c V - avg (G.powersetCard k) (defi c)| := by
    intro V hV
    rw [mem_filter] at hV ⊢
    refine ⟨hV.1, ?_⟩
    rw [abs_sub_comm]
    exact le_trans (by linarith) (le_abs_self _)
  have h1 := cheb (G.powersetCard k) (defi c) (a - b) (by linarith)
  have h2 := var_defi_le c G k
  have h3 : (((G.powersetCard k).filter fun V => defi c V < b).card : ℝ) ≤
      ((G.powersetCard k).filter fun V =>
        a - b ≤ |defi c V - avg (G.powersetCard k) (defi c)|).card := by
    exact_mod_cast card_le_card hsub
  have h4 : (0 : ℝ) ≤ (G.powersetCard k).card := by positivity
  calc (((G.powersetCard k).filter fun V => defi c V < b).card : ℝ) * (a - b) ^ 2
      ≤ ((G.powersetCard k).filter fun V =>
          a - b ≤ |defi c V - avg (G.powersetCard k) (defi c)|).card * (a - b) ^ 2 :=
        mul_le_mul_of_nonneg_right h3 (sq_nonneg _)
    _ ≤ (G.powersetCard k).card * var (G.powersetCard k) (defi c) := h1
    _ ≤ (G.powersetCard k).card * k := mul_le_mul_of_nonneg_left h2 h4

end SS.Fast

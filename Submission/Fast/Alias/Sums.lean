import Submission.Fast.Alias.Block

/-!
# Distinct signed sums on a block

* `sgn F c`: the weights with signs flipped on `F`;
* `card_supp_sgn`: flipping signs translates the set of subset sums, so their number is unchanged;
* `exists_level`: some cardinality level `k` carries at least `|supp|/(|S|+1)` distinct sums;
* `DistOn c P M`: reduction mod `P` keeps every nonzero `{-1,0,1}`-combination supported inside `M` nonzero;
* `level_transfer_on`: under `DistOn c P M`, distinct signed sums of `c` on a subset `S ⊆ M` stay distinct
  for the reduced weights `c i % P`.
-/

open Finset

namespace SS.Fast

variable {α : Type*} [Fintype α] [DecidableEq α]

def sgn (F : Finset α) (c : α → ℤ) (i : α) : ℤ := if i ∈ F then -c i else c i

theorem sum_ind (X : Finset α) (f : α → ℤ) : ∑ i ∈ X, f i = ∑ i, if i ∈ X then f i else 0 := by
  rw [← sum_filter]; congr 1; ext i; simp

def dU (F X Y : Finset α) : Finset α := ((X \ Y) \ F) ∪ ((Y \ X) ∩ F)
def dV (F X Y : Finset α) : Finset α := ((X \ Y) ∩ F) ∪ ((Y \ X) \ F)

def levelSums (c : α → ℤ) (S : Finset α) (k : ℕ) : Finset ℤ :=
  (S.powersetCard k).image fun X => ∑ i ∈ X, c i

theorem sum_sgn_eq (F S X : Finset α) (c : α → ℤ) (hX : X ⊆ S) :
    ∑ i ∈ X, sgn F c i = ∑ i ∈ symmDiff X (F ∩ S), c i - ∑ i ∈ F ∩ S, c i := by
  rw [sum_ind X, sum_ind (symmDiff X (F ∩ S)), sum_ind (F ∩ S), ← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  have := @hX i
  unfold sgn
  simp only [mem_symmDiff, mem_inter]
  by_cases h1 : i ∈ X <;> by_cases h2 : i ∈ F <;> by_cases h3 : i ∈ S <;> simp_all

theorem card_supp_sgn (F S : Finset α) (c : α → ℤ) : (supp (sgn F c) S).card = (supp c S).card := by
  have e : supp (sgn F c) S = (supp c S).image fun z => z - ∑ i ∈ F ∩ S, c i := by
    unfold supp
    rw [image_image]
    ext z
    simp only [mem_image, mem_powerset, Function.comp]
    constructor
    · rintro ⟨X, hX, rfl⟩
      refine ⟨symmDiff X (F ∩ S), ?_, (sum_sgn_eq F S X c hX).symm⟩
      intro i hi; rw [mem_symmDiff] at hi; rcases hi with ⟨h, _⟩ | ⟨h, _⟩
      · exact hX h
      · exact (mem_inter.mp h).2
    · rintro ⟨Y, hY, rfl⟩
      refine ⟨symmDiff Y (F ∩ S), ?_, ?_⟩
      · intro i hi; rw [mem_symmDiff] at hi; rcases hi with ⟨h, _⟩ | ⟨h, _⟩
        · exact hY h
        · exact (mem_inter.mp h).2
      · rw [sum_sgn_eq F S _ c ?_, symmDiff_symmDiff_cancel_right]
        intro i hi; rw [mem_symmDiff] at hi; rcases hi with ⟨h, _⟩ | ⟨h, _⟩
        · exact hY h
        · exact (mem_inter.mp h).2
  rw [e, card_image_of_injective _ (sub_left_injective)]

theorem supp_eq_biUnion (c : α → ℤ) (S : Finset α) :
    supp c S = (range (S.card + 1)).biUnion fun k => levelSums c S k := by
  unfold supp levelSums
  ext z
  simp only [mem_image, mem_powerset, mem_biUnion, mem_range, mem_powersetCard]
  constructor
  · rintro ⟨X, hX, rfl⟩
    exact ⟨X.card, Nat.lt_succ_of_le (card_le_card hX), X, ⟨hX, rfl⟩, rfl⟩
  · rintro ⟨_, _, X, ⟨hX, _⟩, rfl⟩
    exact ⟨X, hX, rfl⟩

theorem exists_level (c : α → ℤ) (S : Finset α) :
    ∃ k ≤ S.card, ((supp c S).card : ℝ) ≤ (S.card + 1) * (levelSums c S k).card := by
  obtain ⟨k, hk, hmax⟩ := exists_max_image (range (S.card + 1)) (fun k => (levelSums c S k).card)
    ⟨0, mem_range.mpr (Nat.succ_pos _)⟩
  refine ⟨k, Nat.lt_succ_iff.mp (mem_range.mp hk), ?_⟩
  have h1 : (supp c S).card ≤ ∑ j ∈ range (S.card + 1), (levelSums c S j).card := by
    rw [supp_eq_biUnion]; exact card_biUnion_le
  have h2 : ∑ j ∈ range (S.card + 1), (levelSums c S j).card ≤ (S.card + 1) * (levelSums c S k).card := by
    calc _ ≤ ∑ j ∈ range (S.card + 1), (levelSums c S k).card := sum_le_sum fun j hj => hmax j hj
      _ = _ := by rw [sum_const, card_range, smul_eq_mul]
  exact_mod_cast h1.trans h2

/-- The sparse-distinction event for the modulus `P` (global). -/
def Dist (c : α → ℤ) (P : ℤ) (m : ℕ) : Prop :=
  ∀ U V : Finset α, Disjoint U V → (U ∪ V).card ≤ m →
    ∑ i ∈ U, c i - ∑ i ∈ V, c i ≠ 0 → ¬ P ∣ (∑ i ∈ U, c i - ∑ i ∈ V, c i)

/-- The per-block distinction event for the modulus `P` on a single `m`-set `M`. -/
def DistOn (c : α → ℤ) (P : ℤ) (M : Finset α) : Prop :=
  ∀ U V : Finset α, Disjoint U V → U ∪ V ⊆ M →
    ∑ i ∈ U, c i - ∑ i ∈ V, c i ≠ 0 → ¬ P ∣ (∑ i ∈ U, c i - ∑ i ∈ V, c i)

/-- A difference of two signed sums is a `{-1,0,1}`-combination supported on the symmetric difference. -/
theorem sgn_diff_eq (F X Y : Finset α) (c : α → ℤ) :
    ∑ i ∈ X, sgn F c i - ∑ i ∈ Y, sgn F c i =
      ∑ i ∈ dU F X Y, c i - ∑ i ∈ dV F X Y, c i := by
  rw [sum_ind X, sum_ind Y, sum_ind (dU F X Y), sum_ind (dV F X Y), ← sum_sub_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  unfold sgn dU dV
  simp only [mem_union, mem_sdiff, mem_inter]
  by_cases h1 : i ∈ X <;> by_cases h2 : i ∈ Y <;> by_cases h3 : i ∈ F <;> simp_all

theorem sgn_diff_parts (F X Y : Finset α) :
    Disjoint (dU F X Y) (dV F X Y) ∧ dU F X Y ∪ dV F X Y ⊆ symmDiff X Y := by
  unfold dU dV
  constructor
  · rw [disjoint_left]
    intro i h1 h2
    simp only [mem_union, mem_sdiff, mem_inter] at h1 h2
    tauto
  · intro i hi
    simp only [mem_union, mem_sdiff, mem_inter, mem_symmDiff] at hi ⊢
    tauto

/-- Reduced weights, flipped. -/
def bred (c : α → ℤ) (P : ℤ) (i : α) : ℤ := c i % P

theorem level_transfer_on (c : α → ℤ) (P : ℤ) (M : Finset α) (hD : DistOn c P M) (F S : Finset α)
    (hSM : S ⊆ M) (k : ℕ) : (levelSums (sgn F c) S k).card ≤ (levelSums (sgn F (bred c P)) S k).card := by
  classical
  have key : ∀ X ∈ S.powersetCard k, ∀ Y ∈ S.powersetCard k,
      ∑ i ∈ X, sgn F (bred c P) i = ∑ i ∈ Y, sgn F (bred c P) i →
        ∑ i ∈ X, sgn F c i = ∑ i ∈ Y, sgn F c i := by
    intro X hX Y hY hXY
    rw [mem_powersetCard] at hX hY
    obtain ⟨hdisj, hsub⟩ := sgn_diff_parts F X Y
    have hsubM : dU F X Y ∪ dV F X Y ⊆ M := by
      refine hsub.trans fun i hi => ?_
      rw [mem_symmDiff] at hi; rcases hi with ⟨h, _⟩ | ⟨h, _⟩
      · exact hSM (hX.1 h)
      · exact hSM (hY.1 h)
    by_contra hne
    have hne' := sub_ne_zero.mpr hne
    rw [sgn_diff_eq] at hne'
    apply hD _ _ hdisj hsubM hne'
    rw [← sgn_diff_eq]
    have hdiff : P ∣ (∑ i ∈ X, sgn F c i - ∑ i ∈ Y, sgn F c i) -
        (∑ i ∈ X, sgn F (bred c P) i - ∑ i ∈ Y, sgn F (bred c P) i) := by
      rw [sub_sub_sub_comm, ← sum_sub_distrib, ← sum_sub_distrib]
      apply dvd_sub <;> apply dvd_sum <;> intro i _ <;> unfold sgn bred <;>
        · split_ifs
          · exact ⟨-(c i / P), by rw [Int.emod_def]; ring⟩
          · exact ⟨c i / P, by rw [Int.emod_def]; ring⟩
    rw [hXY, sub_self, sub_zero] at hdiff
    exact hdiff
  unfold levelSums
  let φ : ℤ → ℤ := fun z => if h : ∃ X ∈ S.powersetCard k, ∑ i ∈ X, sgn F c i = z then
    ∑ i ∈ Classical.choose h, sgn F (bred c P) i else 0
  have hφ : ∀ z (h : ∃ X ∈ S.powersetCard k, ∑ i ∈ X, sgn F c i = z),
      φ z = ∑ i ∈ Classical.choose h, sgn F (bred c P) i := fun z h => dif_pos h
  refine card_le_card_of_injOn φ ?_ ?_
  · intro z hz
    have hz' : ∃ X ∈ S.powersetCard k, ∑ i ∈ X, sgn F c i = z := by simpa using hz
    rw [hφ z hz']
    exact mem_image.mpr ⟨_, (Classical.choose_spec hz').1, rfl⟩
  · intro z1 hz1 z2 hz2 he
    have h1 : ∃ X ∈ S.powersetCard k, ∑ i ∈ X, sgn F c i = z1 := by simpa using hz1
    have h2 : ∃ X ∈ S.powersetCard k, ∑ i ∈ X, sgn F c i = z2 := by simpa using hz2
    rw [hφ z1 h1, hφ z2 h2] at he
    have := key _ (Classical.choose_spec h1).1 _ (Classical.choose_spec h2).1 he
    rw [(Classical.choose_spec h1).2, (Classical.choose_spec h2).2] at this
    exact this

theorem level_transfer (c : α → ℤ) (P : ℤ) (m : ℕ) (hD : Dist c P m) (F S : Finset α) (hS : S.card ≤ m)
    (k : ℕ) : (levelSums (sgn F c) S k).card ≤ (levelSums (sgn F (bred c P)) S k).card :=
  level_transfer_on c P S (fun U V hdisj hsub hne => hD U V hdisj ((card_le_card hsub).trans hS) hne)
    F S (Subset.refl S) k

end SS.Fast

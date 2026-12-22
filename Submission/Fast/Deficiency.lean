import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Prod

/-!
# Subset-sum supports (Lemma 2.2 of the 0.49 preprint, in cardinality form)

`Σ(V) = {c(I) : I ⊆ V}`; the deficiency `d(V) = |V| - log₂ |Σ(V)|` is stated here through `|Σ(V)|`:
`d(∅) = 0` is `|Σ ∅| = 1`, `d ≥ 0` is `|Σ V| ≤ 2^|V|`, `0 ≤ d(V ∪ {i}) - d(V) ≤ 1` is
`|Σ V| ≤ |Σ (V ∪ {i})| ≤ 2 |Σ V|`, and superadditivity is `|Σ (U ∪ V)| ≤ |Σ U| |Σ V|`.
-/

open Finset

namespace SS.Fast

variable {α : Type*} [DecidableEq α] (c : α → ℤ)

/-- The subset-sum support of `V`. -/
def supp (V : Finset α) : Finset ℤ := V.powerset.image fun I => ∑ i ∈ I, c i

theorem supp_empty : supp c ∅ = {0} := by simp [supp]

theorem card_supp_empty : (supp c ∅).card = 1 := by rw [supp_empty]; rfl

theorem card_supp_le (V : Finset α) : (supp c V).card ≤ 2 ^ V.card :=
  (card_image_le).trans (card_powerset V).le

theorem zero_mem_supp (V : Finset α) : (0 : ℤ) ∈ supp c V :=
  mem_image.mpr ⟨∅, empty_mem_powerset V, by simp⟩

/-- Adding `i ∉ V`: `Σ(V ∪ {i}) = Σ(V) ∪ (c i + Σ(V))`. -/
theorem supp_insert (V : Finset α) (i : α) (hi : i ∉ V) :
    supp c (insert i V) = supp c V ∪ (supp c V).image (c i + ·) := by
  ext x
  simp only [supp, mem_union, mem_image, mem_powerset]
  constructor
  · rintro ⟨I, hI, rfl⟩
    by_cases hiI : i ∈ I
    · right
      refine ⟨∑ j ∈ I.erase i, c j, ⟨I.erase i, ?_, rfl⟩, ?_⟩
      · intro j hj
        have := hI (mem_of_mem_erase hj)
        rcases mem_insert.mp this with rfl | h
        · exact absurd rfl (ne_of_mem_erase hj)
        · exact h
      · rw [← add_sum_erase _ _ hiI]
    · left
      refine ⟨I, fun j hj => ?_, rfl⟩
      rcases mem_insert.mp (hI hj) with rfl | h
      · exact absurd hj hiI
      · exact h
  · rintro (⟨I, hI, rfl⟩ | ⟨_, ⟨I, hI, rfl⟩, rfl⟩)
    · exact ⟨I, hI.trans (subset_insert _ _), rfl⟩
    · refine ⟨insert i I, insert_subset_insert _ hI, ?_⟩
      rw [sum_insert (fun h => hi (hI h))]

theorem card_supp_mono_insert (V : Finset α) (i : α) (hi : i ∉ V) :
    (supp c V).card ≤ (supp c (insert i V)).card := by
  rw [supp_insert c V i hi]; exact card_le_card subset_union_left

theorem card_supp_insert_le (V : Finset α) (i : α) (hi : i ∉ V) :
    (supp c (insert i V)).card ≤ 2 * (supp c V).card := by
  rw [supp_insert c V i hi]
  calc (supp c V ∪ (supp c V).image (c i + ·)).card
      ≤ (supp c V).card + ((supp c V).image (c i + ·)).card := card_union_le _ _
    _ ≤ (supp c V).card + (supp c V).card := Nat.add_le_add_left card_image_le _
    _ = 2 * (supp c V).card := by omega

/-- Superadditivity of deficiency: `|Σ(U ∪ V)| ≤ |Σ(U)| |Σ(V)|` for disjoint `U, V`. -/
theorem card_supp_union_le (U V : Finset α) (h : Disjoint U V) :
    (supp c (U ∪ V)).card ≤ (supp c U).card * (supp c V).card := by
  have hsub : supp c (U ∪ V) ⊆ ((supp c U) ×ˢ (supp c V)).image fun p => p.1 + p.2 := by
    intro x hx
    simp only [supp, mem_image, mem_powerset] at hx
    obtain ⟨I, hI, rfl⟩ := hx
    simp only [supp, mem_image, mem_product, mem_powerset, Prod.exists]
    refine ⟨_, _, ⟨⟨I ∩ U, inter_subset_right, rfl⟩, ⟨I ∩ V, inter_subset_right, rfl⟩⟩, ?_⟩
    rw [← sum_union (disjoint_of_subset_left inter_subset_right (disjoint_of_subset_right inter_subset_right h))]
    congr 1
    ext j; simp only [mem_union, mem_inter]
    constructor
    · rintro (⟨h1, _⟩ | ⟨h1, _⟩) <;> exact h1
    · intro hj; rcases mem_union.mp (hI hj) with h2 | h2
      · exact Or.inl ⟨hj, h2⟩
      · exact Or.inr ⟨hj, h2⟩
  calc (supp c (U ∪ V)).card ≤ (((supp c U) ×ˢ (supp c V)).image fun p => p.1 + p.2).card := card_le_card hsub
    _ ≤ ((supp c U) ×ˢ (supp c V)).card := card_image_le
    _ = (supp c U).card * (supp c V).card := card_product _ _

end SS.Fast

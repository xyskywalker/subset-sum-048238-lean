import Submission.Fast.Prob.Subset

/-!
# The sorted list of the remaining elements, as `pickSub` removes them
-/

open Finset

namespace SS.Fast

theorem getD_of_lt (l : List ℕ) (d : ℕ) (h : d < l.length) : l.getD d 0 = l[d] := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]

theorem elems_pw (G : Finset ℕ) : (elems G).Pairwise (· < ·) :=
  List.Pairwise.filter _ List.pairwise_lt_range

theorem elems_eq_of (G : Finset ℕ) (l : List ℕ) (hl : l.Pairwise (· < ·)) (hm : ∀ x, x ∈ l ↔ x ∈ G) :
    elems G = l :=
  List.Pairwise.eq_of_mem_iff (elems_pw G) hl fun x => by rw [mem_elems, hm]

theorem elems_range (n : ℕ) : elems (range n) = List.range n :=
  elems_eq_of _ _ List.pairwise_lt_range fun x => by simp

theorem nth_mem (G : Finset ℕ) (d : ℕ) (hd : d < G.card) : nth G d ∈ G := by
  have : d < (elems G).length := by rw [length_elems]; exact hd
  rw [nth, getD_of_lt _ _ this, ← mem_elems]; exact List.getElem_mem _

theorem elems_erase_nth (G : Finset ℕ) (d : ℕ) (hd : d < G.card) :
    elems (G.erase (nth G d)) = (elems G).eraseIdx d := by
  have hl : d < (elems G).length := by rw [length_elems]; exact hd
  apply elems_eq_of
  · exact (elems_pw G).sublist (List.eraseIdx_sublist _ _)
  · intro x
    rw [List.mem_eraseIdx_iff_getElem, mem_erase, nth, getD_of_lt _ _ hl, ← mem_elems]
    constructor
    · rintro ⟨i, hi, hne, rfl⟩
      refine ⟨fun h => hne ((List.Nodup.getElem_inj_iff (elems_nodup G)).mp h), List.getElem_mem _⟩
    · rintro ⟨hne, hx⟩
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
      exact ⟨i, hi, fun h => hne (by subst h; rfl), rfl⟩

theorem nth_lt (G : Finset ℕ) (n d : ℕ) (hG : G ⊆ range n) (hd : d < G.card) : nth G d < n :=
  mem_range.mp (hG (nth_mem G d hd))

theorem elems_getElem_eq_nth (G : Finset ℕ) (d : ℕ) (hd : d < (elems G).length) : (elems G)[d] = nth G d := by
  rw [nth, getD_of_lt _ _ hd]

end SS.Fast

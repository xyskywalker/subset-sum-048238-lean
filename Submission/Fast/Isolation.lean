import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Lattice

/-!
# The isolation lemma (Mulmuley–Vazirani–Vazirani), counting form

Lemma 2.1 of the 0.49 preprint: with tie weights `u : Fin n → Fin N`, at most `n * N ^ (n - 1)` of the
`N ^ n` weight vectors leave a nonempty family `F` without a unique minimum-weight member.
-/

open Finset

namespace SS.Fast

variable {n N : ℕ}

/-- The tie weight of a subset. -/
def tw (u : Fin n → Fin N) (I : Finset (Fin n)) : ℕ := ∑ i ∈ I, (u i : ℕ)

/-- `u` makes index `i` a tie: two minimum-weight members of `F` differ at `i`. -/
def Tie (F : Finset (Finset (Fin n))) (i : Fin n) (u : Fin n → Fin N) : Prop :=
  ∃ I ∈ F, ∃ J ∈ F, i ∈ I ∧ i ∉ J ∧ tw u I = tw u J ∧ ∀ K ∈ F, tw u I ≤ tw u K

theorem tw_update_mem (u : Fin n → Fin N) (i : Fin n) (v : Fin N) (I : Finset (Fin n)) (hi : i ∈ I) :
    tw (Function.update u i v) I + u i = tw u I + v := by
  unfold tw
  rw [← Finset.add_sum_erase _ _ hi, ← Finset.add_sum_erase _ _ hi]
  have : ∀ j ∈ I.erase i, (Function.update u i v j : ℕ) = u j := fun j hj => by
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  rw [Finset.sum_congr rfl this, Function.update_self]; omega

theorem tw_update_nmem (u : Fin n → Fin N) (i : Fin n) (v : Fin N) (I : Finset (Fin n)) (hi : i ∉ I) :
    tw (Function.update u i v) I = tw u I := by
  unfold tw
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [Function.update_of_ne (by rintro rfl; exact hi hj)]

/-- For fixed weights off `i`, at most one value of `u i` makes `i` a tie. -/
theorem tie_unique (F : Finset (Finset (Fin n))) (i : Fin n) (u : Fin n → Fin N) (v : Fin N)
    (h₁ : Tie F i u) (h₂ : Tie F i (Function.update u i v)) : v = u i := by
  -- reduce to `u i < v` and `v < u i` by symmetry
  have key : ∀ (u : Fin n → Fin N) (v : Fin N), (u i : ℕ) < v → Tie F i u →
      Tie F i (Function.update u i v) → False := by
    intro u v hlt ⟨I, hI, J, hJ, hiI, hiJ, he, hmin⟩ ⟨I', hI', J', hJ', hiI', hiJ', he', hmin'⟩
    have a1 := tw_update_mem u i v I hiI
    have a2 := tw_update_mem u i v I' hiI'
    have b1 := tw_update_nmem u i v J hiJ
    have b2 := tw_update_nmem u i v J' hiJ'
    have c1 := hmin J' hJ'
    have c2 := hmin I' hI'
    have c3 := hmin' J hJ
    -- so w(I) = w'(I') = w(I') + (v - u i) > w(I') ≥ w(I)
    omega
  rcases lt_trichotomy (u i : ℕ) v with h | h | h
  · exact (key u v h h₁ h₂).elim
  · exact (Fin.ext h).symm
  · have h₃ : Function.update (Function.update u i v) i (u i) = u := by simp
    have h1' : Tie F i (Function.update (Function.update u i v) i (u i)) := by rw [h₃]; exact h₁
    exact (key (Function.update u i v) (u i) (by simpa using h) h₂ h1').elim

/-- At most `N ^ (n - 1)` weight vectors make `i` a tie. -/
theorem card_tie_le (F : Finset (Finset (Fin n))) (i : Fin n) [DecidablePred (Tie (N := N) F i)] :
    (univ.filter (Tie (N := N) F i)).card ≤ N ^ (n - 1) := by
  classical
  -- restrict to the other coordinates
  let r : (Fin n → Fin N) → ({j // j ≠ i} → Fin N) := fun u j => u j
  have hinj : Set.InjOn r (univ.filter (Tie (N := N) F i) : Set (Fin n → Fin N)) := by
    intro u hu u' hu' hr
    simp only [coe_filter, mem_univ, true_and, Set.mem_setOf_eq] at hu hu'
    have hu'' : u' = Function.update u i (u' i) := by
      funext j
      by_cases hj : j = i
      · subst hj; simp
      · rw [Function.update_of_ne hj]; exact (congrFun hr ⟨j, hj⟩).symm
    have := tie_unique F i u (u' i) hu (hu'' ▸ hu')
    rw [hu'', this]; simp
  calc (univ.filter (Tie (N := N) F i)).card
      ≤ (univ : Finset ({j // j ≠ i} → Fin N)).card := Finset.card_le_card_of_injOn r (by simp) hinj
    _ = N ^ (n - 1) := by
      rw [card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_subtype_compl, Fintype.card_fin,
        Fintype.card_unique]

/-- A vector with no tie has a unique minimum-weight member of `F`. -/
theorem unique_min_of_no_tie (F : Finset (Finset (Fin n))) (hF : F.Nonempty) (u : Fin n → Fin N)
    (h : ∀ i, ¬ Tie F i u) : ∃ I ∈ F, ∀ J ∈ F, tw u J ≤ tw u I → J = I := by
  classical
  obtain ⟨I, hI, hmin⟩ := F.exists_min_image (tw u) hF
  refine ⟨I, hI, fun J hJ hle => ?_⟩
  by_contra hne
  have heq : tw u J = tw u I := le_antisymm hle (hmin J hJ)
  obtain ⟨i, hi⟩ : ∃ i, ¬ (i ∈ J ↔ i ∈ I) := by
    by_contra hall; push_neg at hall; exact hne (Finset.ext hall)
  by_cases hiJ : i ∈ J
  · have hiI : i ∉ I := fun h' => hi ⟨fun _ => h', fun _ => hiJ⟩
    exact h i ⟨J, hJ, I, hI, hiJ, hiI, heq, fun K hK => heq ▸ hmin K hK⟩
  · have hiI : i ∈ I := by by_contra h'; exact hi ⟨fun h'' => absurd h'' hiJ, fun h'' => absurd h'' h'⟩
    exact h i ⟨I, hI, J, hJ, hiI, hiJ, heq.symm, hmin⟩

/-- **Isolation lemma.** For a nonempty family, all but at most `n * N ^ (n - 1)` of the `N ^ n` tie-weight
vectors give it a unique minimum-weight member. -/
theorem isolation (F : Finset (Finset (Fin n))) (hF : F.Nonempty) :
    (univ.filter fun u : Fin n → Fin N => ¬ ∃ I ∈ F, ∀ J ∈ F, tw u J ≤ tw u I → J = I).card ≤
      n * N ^ (n - 1) := by
  classical
  calc (univ.filter fun u : Fin n → Fin N => ¬ ∃ I ∈ F, ∀ J ∈ F, tw u J ≤ tw u I → J = I).card
      ≤ (univ.biUnion fun i => univ.filter (Tie (N := N) F i)).card := by
        apply Finset.card_le_card
        intro u hu
        simp only [mem_filter, mem_univ, true_and] at hu
        simp only [mem_biUnion, mem_univ, mem_filter, true_and]
        by_contra h; push_neg at h
        exact hu (unique_min_of_no_tie F hF u h)
    _ ≤ ∑ i, (univ.filter (Tie (N := N) F i)).card := Finset.card_biUnion_le
    _ ≤ ∑ _i : Fin n, N ^ (n - 1) := Finset.sum_le_sum fun i _ => card_tie_le F i
    _ = n * N ^ (n - 1) := by simp

end SS.Fast

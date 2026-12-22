import Submission.Fast.HL.AlMathList

/-!
# The trial's lists and pairs from enumerations

* `mem_joinL_maskL`: joining inner masks over `G1` with outer masks over `G2 ∪ M` (level `k`) on the residue
  condition gives exactly the filtered list `maskL … (G1 ∪ G2) M k p' ρ`.
* `pairCnt`, `foundL`: the visited count and the found masks computed from two lists; `pairCnt_eq` and
  `foundL_eq` equate them with `pairsM` and `foundM`.
-/

open Finset

namespace SS.Fast

section
variable {n : ℕ} (c : Fin n → ℤ) (P t T : ℤ) (F : Finset (Fin n))

theorem wM_or (f : Fin n → ℤ) (u v : ℕ) (h : Disjoint (maskToFinset n u) (maskToFinset n v)) :
    wM F f (u ||| v) = wM F f u + wM F f v := by
  unfold wM; rw [maskToFinset_or, sum_union h]

theorem res_iff (a b ρ p : ℤ) (hρ : ρ % p = ρ) : (a + b) % p = ρ ↔ a % p = (ρ - b) % p := by
  constructor
  · intro h
    have h1 : Int.ModEq p (a + b) ρ := by unfold Int.ModEq; rw [h, hρ]
    have := h1.sub_right b; rwa [add_sub_cancel_right] at this
  · intro h
    have h3 : Int.ModEq p a (ρ - b) := h
    have := h3.add_right b
    rw [sub_add_cancel] at this
    unfold Int.ModEq at this; rw [this, hρ]

/-- The residue condition of a join. -/
def qRes (p' : ℕ) (ρ : ℤ) (u v : ℕ) : Bool :=
  decide (wM F (bred c P) u % (p' : ℤ) = (ρ - wM F (bred c P) v) % (p' : ℤ))

theorem mem_joinL_maskL {G1 G2 M : Finset (Fin n)} (h12 : Disjoint G1 G2) (h1M : Disjoint G1 M)
    (h2M : Disjoint G2 M) (k p' : ℕ) (ρ : ℤ) (hρ : ρ % (p' : ℤ) = ρ) (U V : List ℕ)
    (hU : ∀ u, u ∈ U ↔ u < 2 ^ n ∧ maskToFinset n u ⊆ G1)
    (hV : ∀ v, v ∈ V ↔ v < 2 ^ n ∧ maskToFinset n v ⊆ G2 ∪ M ∧ (maskToFinset n v ∩ M).card = k) (x : ℕ) :
    x ∈ joinL U V (qRes c P F p' ρ) ↔ x ∈ maskL c P F (G1 ∪ G2) M k p' ρ := by
  have hGM : Disjoint (G1 ∪ G2) M := disjoint_union_left.mpr ⟨h1M, h2M⟩
  rw [mem_joinL, mem_maskL c P F hGM]
  have dj : ∀ {u v}, maskToFinset n u ⊆ G1 → maskToFinset n v ⊆ G2 ∪ M →
      Disjoint (maskToFinset n u) (maskToFinset n v) := fun hu hv =>
    disjoint_of_subset_left hu (disjoint_of_subset_right hv (disjoint_union_right.mpr ⟨h12, h1M⟩))
  constructor
  · rintro ⟨u, hu, v, hv, hq, rfl⟩
    obtain ⟨hu1, hu2⟩ := (hU u).mp hu
    obtain ⟨hv1, hv2, hv3⟩ := (hV v).mp hv
    refine ⟨Nat.or_lt_two_pow hu1 hv1, ?_, ?_, ?_⟩
    · rw [maskToFinset_or]
      intro i hi; rw [mem_union] at hi ⊢
      rcases hi with hi | hi
      · exact Or.inl (mem_union_left _ (hu2 hi))
      · rcases mem_union.mp (hv2 hi) with h | h
        · exact Or.inl (mem_union_right _ h)
        · exact Or.inr h
    · rw [maskToFinset_or, union_inter_distrib_right,
        disjoint_iff_inter_eq_empty.mp (disjoint_of_subset_left hu2 h1M), empty_union, hv3]
    · rw [wM_or F _ u v (dj hu2 hv2), res_iff _ _ _ _ hρ]
      simpa [qRes] using hq
  · rintro ⟨hx, hs, hk, hr⟩
    set S := maskToFinset n x
    have hS1 : S ∩ G1 ⊆ G1 := inter_subset_right
    have hS2 : S ∩ (G2 ∪ M) ⊆ G2 ∪ M := inter_subset_right
    refine ⟨finsetToMask (S ∩ G1), (hU _).mpr ⟨finsetToMask_lt _, by rw [maskToFinset_finsetToMask]; exact hS1⟩,
      finsetToMask (S ∩ (G2 ∪ M)), (hV _).mpr ⟨finsetToMask_lt _, by rw [maskToFinset_finsetToMask]; exact hS2, ?_⟩,
      ?_, ?_⟩
    · rw [maskToFinset_finsetToMask, inter_assoc, union_inter_distrib_right, inter_self,
        disjoint_iff_inter_eq_empty.mp h2M, empty_union]
      exact hk
    · have hd : Disjoint (S ∩ G1) (S ∩ (G2 ∪ M)) :=
        disjoint_of_subset_left hS1 (disjoint_of_subset_right hS2 (disjoint_union_right.mpr ⟨h12, h1M⟩))
      have hxe : finsetToMask (S ∩ G1) ||| finsetToMask (S ∩ (G2 ∪ M)) = x := by
        rw [← finsetToMask_maskToFinset (_ ||| _) (Nat.or_lt_two_pow (finsetToMask_lt _) (finsetToMask_lt _)),
          maskToFinset_or, maskToFinset_finsetToMask, maskToFinset_finsetToMask, ← inter_union_distrib_left,
          ← union_assoc, inter_eq_left.mpr hs]
        exact finsetToMask_maskToFinset x hx
      rw [← hxe, wM_or F _ _ _ (by rw [maskToFinset_finsetToMask, maskToFinset_finsetToMask]; exact hd),
        res_iff _ _ _ _ hρ] at hr
      simpa [qRes] using hr
    · have hxe : finsetToMask (S ∩ G1) ||| finsetToMask (S ∩ (G2 ∪ M)) = x := by
        rw [← finsetToMask_maskToFinset (_ ||| _) (Nat.or_lt_two_pow (finsetToMask_lt _) (finsetToMask_lt _)),
          maskToFinset_or, maskToFinset_finsetToMask, maskToFinset_finsetToMask, ← inter_union_distrib_left,
          ← union_assoc, inter_eq_left.mpr hs]
        exact finsetToMask_maskToFinset x hx
      exact hxe.symm

/-- The pair conditions: exact reduced sum, unreduced sum different. -/
def cB (x y : ℕ) : Bool := decide (wM F (bred c P) x + wM F (bred c P) y = T - ∑ i ∈ F, bred c P i)
def cC (x y : ℕ) : Bool := decide (wM F c x + wM F c y = t - ∑ i ∈ F, c i)

/-- The visited count from two lists. -/
def pairCnt (LL RL : List ℕ) : ℕ :=
  (LL.map fun x => (RL.filter fun y => cB c P T F x y && !cC c t F x y).length).sum

/-- The found masks from two lists. -/
def foundL (LL RL : List ℕ) : List ℕ :=
  LL.flatMap fun x => ((RL.filter fun y => cB c P T F x y && !cC c t F x y).filter
    fun y => x &&& y = 0).map fun y => (x ||| y) ^^^ finsetToMask F

theorem sum_map_length_filter (LL RL : List ℕ) (hL : LL.Nodup) (hR : RL.Nodup) (q : ℕ → ℕ → Bool) :
    (LL.map fun x => (RL.filter (q x)).length).sum =
      ((LL.toFinset ×ˢ RL.toFinset).filter fun xy => q xy.1 xy.2 = true).card := by
  rw [card_filter, sum_product, ← List.sum_toFinset _ hL]
  refine sum_congr rfl fun x _ => ?_
  rw [← card_filter, ← List.toFinset_card_of_nodup (hR.filter _), List.toFinset_filter]

theorem pairCnt_eq (L R M : Finset (Fin n)) (k k2 p' j' : ℕ) (LL RL : List ℕ) (hL : LL.Nodup) (hR : RL.Nodup)
    (hLs : ∀ x, x ∈ LL ↔ x ∈ maskL c P F L M k p' j')
    (hRs : ∀ y, y ∈ RL ↔ y ∈ maskL c P F R M k2 p' ((T - ∑ i ∈ F, bred c P i - j') % (p' : ℤ))) :
    pairCnt c P t T F LL RL = (pairsM c P t T F L R M k k2 p' j').card := by
  have e1 : LL.toFinset = maskL c P F L M k p' j' := by ext x; rw [List.mem_toFinset, hLs]
  have e2 : RL.toFinset = maskL c P F R M k2 p' ((T - ∑ i ∈ F, bred c P i - j') % (p' : ℤ)) := by
    ext x; rw [List.mem_toFinset, hRs]
  unfold pairCnt pairsM
  rw [sum_map_length_filter LL RL hL hR, e1, e2]
  congr 1
  apply filter_congr
  intro xy _
  simp [cB, cC]

theorem foundL_eq (L R M : Finset (Fin n)) (k k2 p' j' : ℕ) (LL RL : List ℕ)
    (hLs : ∀ x, x ∈ LL ↔ x ∈ maskL c P F L M k p' j')
    (hRs : ∀ y, y ∈ RL ↔ y ∈ maskL c P F R M k2 p' ((T - ∑ i ∈ F, bred c P i - j') % (p' : ℤ))) :
    ((foundL c P t T F LL RL).map (maskToFinset n)).toFinset = foundM c P t T F L R M k k2 p' j' := by
  ext I
  simp only [List.mem_toFinset, List.mem_map, foundL, List.mem_flatMap, List.mem_filter, foundM, mem_image,
    pairsM, mem_filter, mem_product, Bool.and_eq_true, decide_eq_true_eq, cB, cC, Bool.not_eq_true',
    decide_eq_false_iff_not]
  constructor
  · rintro ⟨z, ⟨x, hx, y, ⟨⟨hy, hb, hc⟩, hd⟩, rfl⟩, rfl⟩
    exact ⟨(x, y), ⟨⟨⟨(hLs x).mp hx, (hRs y).mp hy⟩, hb, hc⟩, hd⟩, rfl⟩
  · rintro ⟨⟨x, y⟩, ⟨⟨⟨hx, hy⟩, hb, hc⟩, hd⟩, rfl⟩
    exact ⟨_, ⟨x, (hLs x).mpr hx, y, ⟨⟨(hRs y).mpr hy, hb, hc⟩, hd⟩, rfl⟩, rfl⟩

end

end SS.Fast

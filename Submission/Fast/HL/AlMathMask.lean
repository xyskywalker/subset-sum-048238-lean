import Submission.Fast.HL.AlMath

/-!
# The alias trial's output in terms of masks

Records `(A, X)` become masks `finsetToMask (A ∪ X)`.  `LLs`/`RLs`: the mask sets of the two filtered lists,
characterized by `mem_LLs`/`mem_RLs`; `pairsM`: the visited pairs as mask pairs.  `outG_eq_outM`: the
concrete trial output computed from mask sets only.
-/

open Finset

namespace SS.Fast

section Bits
variable {n : ℕ}

theorem finsetToMask_maskToFinset (x : ℕ) (hx : x < 2 ^ n) : finsetToMask (maskToFinset n x) = x := by
  apply Nat.eq_of_testBit_eq
  intro j
  have e := testBit_finsetToMask (maskToFinset n x) j
  by_cases hj : j < n
  · have : j ∈ (maskToFinset n x).map Fin.valEmbedding ↔ x.testBit j = true := by
      simp only [mem_map, mem_maskToFinset, Fin.valEmbedding_apply]
      exact ⟨fun ⟨i, hi, e⟩ => e ▸ hi, fun h => ⟨⟨j, hj⟩, h, rfl⟩⟩
    rw [this] at e
    cases h1 : (finsetToMask (maskToFinset n x)).testBit j <;> cases h2 : x.testBit j <;> simp_all
  · have h1 : x.testBit j = false :=
      Nat.testBit_lt_two_pow (lt_of_lt_of_le hx (Nat.pow_le_pow_right (by norm_num) (by omega)))
    have : j ∉ (maskToFinset n x).map Fin.valEmbedding := by
      simp only [mem_map, Fin.valEmbedding_apply, not_exists, not_and]
      intro i _ e; exact hj (e ▸ i.isLt)
    rw [h1]; cases h2 : (finsetToMask (maskToFinset n x)).testBit j <;> simp_all

theorem maskToFinset_or (x y : ℕ) : maskToFinset n (x ||| y) = maskToFinset n x ∪ maskToFinset n y := by
  ext i; simp [mem_maskToFinset]

theorem maskToFinset_and (x y : ℕ) : maskToFinset n (x &&& y) = maskToFinset n x ∩ maskToFinset n y := by
  ext i; simp [mem_maskToFinset]

theorem maskToFinset_xor (x y : ℕ) :
    maskToFinset n (x ^^^ y) = symmDiff (maskToFinset n x) (maskToFinset n y) := by
  ext i; simp only [mem_maskToFinset, Nat.testBit_xor, mem_symmDiff]
  cases x.testBit i <;> cases y.testBit i <;> simp

theorem and_eq_zero_iff (x y : ℕ) (hx : x < 2 ^ n) (_hy : y < 2 ^ n) :
    x &&& y = 0 ↔ Disjoint (maskToFinset n x) (maskToFinset n y) := by
  rw [disjoint_iff_inter_eq_empty, ← maskToFinset_and]
  have hxy : x &&& y < 2 ^ n := lt_of_le_of_lt Nat.and_le_left hx
  constructor
  · intro h; rw [h]; ext i; simp [mem_maskToFinset]
  · intro h
    rw [← finsetToMask_maskToFinset (x &&& y) hxy, h]; rfl

theorem maskToFinset_lt (S : Finset (Fin n)) : maskToFinset n (finsetToMask S) = S := maskToFinset_finsetToMask S

end Bits

section Recs
variable {n : ℕ} (c : Fin n → ℤ) (P t T : ℤ) (F : Finset (Fin n))

/-- The mask of a record. -/
def recM (r : Finset (Fin n) × Finset (Fin n)) : ℕ := finsetToMask (r.1 ∪ r.2)

/-- The signed weight of a mask. -/
def wM (f : Fin n → ℤ) (x : ℕ) : ℤ := ∑ i ∈ maskToFinset n x, sgn F f i

theorem recM_inj {G M : Finset (Fin n)} (hGM : Disjoint G M) {r r' : Finset (Fin n) × Finset (Fin n)}
    (h1 : r.1 ⊆ G) (h2 : r.2 ⊆ M) (h1' : r'.1 ⊆ G) (h2' : r'.2 ⊆ M) (h : recM r = recM r') : r = r' := by
  have e : r.1 ∪ r.2 = r'.1 ∪ r'.2 := finsetToMask_inj h
  have a1 : r.1 = (r.1 ∪ r.2) ∩ G := by
    rw [union_inter_distrib_right, inter_eq_left.mpr h1,
      disjoint_iff_inter_eq_empty.mp (disjoint_of_subset_left h2 hGM.symm), union_empty]
  have a1' : r'.1 = (r'.1 ∪ r'.2) ∩ G := by
    rw [union_inter_distrib_right, inter_eq_left.mpr h1',
      disjoint_iff_inter_eq_empty.mp (disjoint_of_subset_left h2' hGM.symm), union_empty]
  have a2 : r.2 = (r.1 ∪ r.2) ∩ M := by
    rw [union_inter_distrib_right, inter_eq_left.mpr h2,
      disjoint_iff_inter_eq_empty.mp (disjoint_of_subset_left h1 hGM), empty_union]
  have a2' : r'.2 = (r'.1 ∪ r'.2) ∩ M := by
    rw [union_inter_distrib_right, inter_eq_left.mpr h2',
      disjoint_iff_inter_eq_empty.mp (disjoint_of_subset_left h1' hGM), empty_union]
  exact Prod.ext (by rw [a1, a1', e]) (by rw [a2, a2', e])

theorem wt_eq_wM {G M : Finset (Fin n)} (hGM : Disjoint G M) (f : Fin n → ℤ) (r : Finset (Fin n) × Finset (Fin n))
    (h1 : r.1 ⊆ G) (h2 : r.2 ⊆ M) : wt F f r = wM F f (recM r) := by
  unfold wt wM recM
  rw [maskToFinset_finsetToMask, sum_union (disjoint_of_subset_left h1 (disjoint_of_subset_right h2 hGM))]

/-- The masks of a filtered list over `G`, level `k`, residue `ρ`. -/
def maskL (G M : Finset (Fin n)) (k p' : ℕ) (ρ : ℤ) : Finset ℕ :=
  (((recs G M k).filter fun r => wt F (bred c P) r % (p' : ℤ) = ρ)).image recM

theorem mem_maskL {G M : Finset (Fin n)} (hGM : Disjoint G M) (k p' : ℕ) (ρ : ℤ) (x : ℕ) :
    x ∈ maskL c P F G M k p' ρ ↔ x < 2 ^ n ∧ maskToFinset n x ⊆ G ∪ M ∧ (maskToFinset n x ∩ M).card = k ∧
      wM F (bred c P) x % (p' : ℤ) = ρ := by
  unfold maskL
  simp only [mem_image, mem_filter, recs, mem_product, mem_powerset, mem_powersetCard]
  constructor
  · rintro ⟨r, ⟨⟨h1, h2, h3⟩, h4⟩, rfl⟩
    refine ⟨finsetToMask_lt _, ?_, ?_, ?_⟩
    · unfold recM; rw [maskToFinset_finsetToMask]; exact union_subset_union h1 h2
    · unfold recM; rw [maskToFinset_finsetToMask, union_inter_distrib_right, inter_eq_left.mpr h2,
        disjoint_iff_inter_eq_empty.mp (disjoint_of_subset_left h1 hGM), empty_union, h3]
    · rw [← wt_eq_wM F hGM _ r h1 h2]; exact h4
  · rintro ⟨hx, h1, h2, h3⟩
    set S := maskToFinset n x
    refine ⟨(S ∩ G, S ∩ M), ⟨⟨inter_subset_right, inter_subset_right, h2⟩, ?_⟩, ?_⟩
    · have e : recM (S ∩ G, S ∩ M) = x := by
        unfold recM; simp only
        rw [← inter_union_distrib_left, inter_eq_left.mpr h1]; exact finsetToMask_maskToFinset x hx
      rw [wt_eq_wM F hGM _ _ inter_subset_right inter_subset_right, e]; exact h3
    · unfold recM; simp only
      rw [← inter_union_distrib_left, inter_eq_left.mpr h1]; exact finsetToMask_maskToFinset x hx

theorem card_maskL {G M : Finset (Fin n)} (hGM : Disjoint G M) (k p' : ℕ) (ρ : ℤ) :
    (maskL c P F G M k p' ρ).card = ((recs G M k).filter fun r => wt F (bred c P) r % (p' : ℤ) = ρ).card := by
  unfold maskL
  apply card_image_of_injOn
  intro r hr r' hr' h
  simp only [coe_filter, recs, mem_product, mem_powerset, mem_powersetCard, Set.mem_ofPred_eq] at hr hr'
  exact recM_inj hGM hr.1.1 hr.1.2.1 hr'.1.1 hr'.1.2.1 h

/-- The visited pairs as mask pairs. -/
def pairsM (L R M : Finset (Fin n)) (k k2 p' j' : ℕ) : Finset (ℕ × ℕ) :=
  (maskL c P F L M k p' j' ×ˢ maskL c P F R M k2 p' ((T - ∑ i ∈ F, bred c P i - j') % (p' : ℤ))).filter
    fun xy => wM F (bred c P) xy.1 + wM F (bred c P) xy.2 = T - ∑ i ∈ F, bred c P i ∧
      wM F c xy.1 + wM F c xy.2 ≠ t - ∑ i ∈ F, c i

theorem visited_image {L R M : Finset (Fin n)} (hLM : Disjoint L M) (hRM : Disjoint R M) (k k2 p' j' : ℕ) :
    (visited c P t T L R M F k k2 p' j').image (fun rr => (recM rr.1, recM rr.2)) =
      pairsM c P t T F L R M k k2 p' j' := by
  have sub : ∀ {G : Finset (Fin n)} {k : ℕ} {r : Finset (Fin n) × Finset (Fin n)}, r ∈ recs G M k →
      r.1 ⊆ G ∧ r.2 ⊆ M := by
    intro G k r hr
    simp only [recs, mem_product, mem_powerset, mem_powersetCard] at hr
    exact ⟨hr.1, hr.2.1⟩
  ext ⟨x, y⟩
  simp only [visited, pairsM, mem_image, mem_filter, mem_product, leftList, rightList, Prod.mk.injEq]
  constructor
  · rintro ⟨⟨r1, r2⟩, ⟨⟨hr1, hr2⟩, hb, hc⟩, rfl, rfl⟩
    simp only at hb hc hr1 hr2 ⊢
    obtain ⟨s1, s1'⟩ := sub hr1.1
    obtain ⟨s2, s2'⟩ := sub hr2.1
    rw [wt_eq_wM F hLM _ r1 s1 s1', wt_eq_wM F hRM _ r2 s2 s2'] at hb hc
    exact ⟨⟨mem_image.mpr ⟨r1, mem_filter.mpr hr1, rfl⟩, mem_image.mpr ⟨r2, mem_filter.mpr hr2, rfl⟩⟩, hb, hc⟩
  · rintro ⟨⟨hx, hy⟩, hb, hc⟩
    obtain ⟨r1, hr1, rfl⟩ := mem_image.mp hx
    obtain ⟨r2, hr2, rfl⟩ := mem_image.mp hy
    rw [mem_filter] at hr1 hr2
    obtain ⟨s1, s1'⟩ := sub hr1.1
    obtain ⟨s2, s2'⟩ := sub hr2.1
    rw [← wt_eq_wM F hLM _ r1 s1 s1', ← wt_eq_wM F hRM _ r2 s2 s2'] at hb hc
    exact ⟨(r1, r2), ⟨⟨hr1, hr2⟩, hb, hc⟩, rfl, rfl⟩

theorem card_visited {L R M : Finset (Fin n)} (hLM : Disjoint L M) (hRM : Disjoint R M) (k k2 p' j' : ℕ) :
    (visited c P t T L R M F k k2 p' j').card = (pairsM c P t T F L R M k k2 p' j').card := by
  rw [← visited_image c P t T F hLM hRM]
  symm; apply card_image_of_injOn
  intro rr hr rr' hr' h
  simp only [coe_filter, visited, leftList, rightList, recs, mem_product, mem_filter, mem_powerset,
    mem_powersetCard, Set.mem_ofPred_eq] at hr hr'
  simp only [Prod.mk.injEq] at h
  exact Prod.ext (recM_inj hLM hr.1.1.1.1 hr.1.1.1.2.1 hr'.1.1.1.1 hr'.1.1.1.2.1 h.1)
    (recM_inj hRM hr.1.2.1.1 hr.1.2.1.2.1 hr'.1.2.1.1 hr'.1.2.1.2.1 h.2)

/-- The found sets from mask pairs. -/
def foundM (L R M : Finset (Fin n)) (k k2 p' j' : ℕ) : Finset (Finset (Fin n)) :=
  ((pairsM c P t T F L R M k k2 p' j').filter fun xy => xy.1 &&& xy.2 = 0).image
    fun xy => maskToFinset n ((xy.1 ||| xy.2) ^^^ finsetToMask F)

theorem found_eq {L R M : Finset (Fin n)} (hLM : Disjoint L M) (hRM : Disjoint R M) (hLR : Disjoint L R)
    (k k2 p' j' : ℕ) :
    ((visited c P t T L R M F k k2 p' j').filter fun rr => Disjoint rr.1.2 rr.2.2).image (repOf F) =
      foundM c P t T F L R M k k2 p' j' := by
  unfold foundM
  rw [← visited_image c P t T F hLM hRM, filter_image, image_image]
  have key : ∀ rr ∈ visited c P t T L R M F k k2 p' j',
      (Disjoint rr.1.2 rr.2.2 ↔ recM rr.1 &&& recM rr.2 = 0) ∧
        repOf F rr = maskToFinset n ((recM rr.1 ||| recM rr.2) ^^^ finsetToMask F) := by
    intro rr hr
    simp only [visited, leftList, rightList, recs, mem_product, mem_filter, mem_powerset,
      mem_powersetCard] at hr
    obtain ⟨⟨⟨⟨hA, hX, -⟩, -⟩, ⟨⟨hB, hY, -⟩, -⟩⟩, -⟩ := hr
    refine ⟨?_, ?_⟩
    · unfold recM
      rw [and_eq_zero_iff _ _ (finsetToMask_lt _) (finsetToMask_lt _)]
      rw [maskToFinset_finsetToMask, maskToFinset_finsetToMask]
      simp only [disjoint_union_left, disjoint_union_right]
      have a1 : Disjoint rr.1.1 rr.2.1 := disjoint_of_subset_left hA (disjoint_of_subset_right hB hLR)
      have a2 : Disjoint rr.1.1 rr.2.2 := disjoint_of_subset_left hA (disjoint_of_subset_right hY hLM)
      have a3 : Disjoint rr.1.2 rr.2.1 := disjoint_of_subset_left hX (disjoint_of_subset_right hB hRM.symm)
      tauto
    · unfold repOf recM
      rw [maskToFinset_xor, maskToFinset_or, maskToFinset_finsetToMask, maskToFinset_finsetToMask,
        maskToFinset_finsetToMask]
      congr 1
      ext i; simp only [mem_union]; tauto
  ext I
  simp only [mem_image, mem_filter]
  constructor
  · rintro ⟨rr, ⟨hr, hd⟩, rfl⟩
    exact ⟨rr, ⟨hr, (key rr hr).1.mp hd⟩, ((key rr hr).2).symm⟩
  · rintro ⟨rr, ⟨hr, hd⟩, rfl⟩
    exact ⟨rr, ⟨hr, (key rr hr).1.mpr hd⟩, (key rr hr).2⟩

end Recs

section Out
variable {n : ℕ} (c : Fin n → ℤ) (P t T : ℤ) (Lsel : Finset (Fin n) → ℕ → Finset (Fin n)) (h cap : ℕ)

/-- The trial output from mask sets. -/
def outM (d : Draw n) : TOut n :=
  let L := Lsel d.1 d.2.2.1
  let R := Rset Lsel d.1 d.2.2.1
  if cap < (maskL c P d.2.1 L d.1 d.2.2.1 d.2.2.2.1 d.2.2.2.2).card ∨
      cap < (maskL c P d.2.1 R d.1 (h - d.2.2.1) d.2.2.2.1
        ((T - ∑ i ∈ d.2.1, bred c P i - d.2.2.2.2) % (d.2.2.2.1 : ℤ))).card ∨
      cap < (pairsM c P t T d.2.1 L R d.1 d.2.2.1 (h - d.2.2.1) d.2.2.2.1 d.2.2.2.2).card then .fail
  else .found (foundM c P t T d.2.1 L R d.1 d.2.2.1 (h - d.2.2.1) d.2.2.2.1 d.2.2.2.2)

theorem outG_eq_outM (hL : ∀ M k, Lsel M k ⊆ Mᶜ) (d : Draw n) :
    outG c P t T Lsel h cap d = outM c P t T Lsel h cap d := by
  obtain ⟨M, F, k, p', j'⟩ := d
  have hLM : Disjoint (Lsel M k) M := disjoint_of_subset_left (hL M k) disjoint_compl_left
  have hRM : Disjoint (Rset Lsel M k) M := disjoint_of_subset_left sdiff_subset disjoint_compl_left
  have hLR : Disjoint (Lsel M k) (Rset Lsel M k) := disjoint_sdiff
  have e1 := card_visited c P t T F hLM hRM k (h - k) p' j'
  have e2 := found_eq c P t T F hLM hRM hLR k (h - k) p' j'
  have e3 := card_maskL c P F hLM k p' (j' : ℤ)
  have e4 := card_maskL c P F hRM (h - k) p' ((T - ∑ i ∈ F, bred c P i - j') % (p' : ℤ))
  unfold outG outM over foundD visD leftList rightList
  simp only [e1, e2, e3, e4]

end Out

end SS.Fast

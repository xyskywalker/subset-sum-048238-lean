import Submission.Fast.HL.AlMathMask

/-!
# List models for the alias trial's enumerations

* `mz G z`: the mask of the subset of the index list `G` picked by the bits of `z`; `subsL G` lists all
  `2^|G|` of them. `mem_subsL`, `nodup_subsL`: for a duplicate-free `G` of indices `< n`, `subsL G` lists every
  mask whose set lies in `G`, once.
* `joinL U V q`: all `u ||| v` with `q u v`; `mem_joinL`, `nodup_joinL` for masks over disjoint index sets.
-/

open Finset

namespace SS.Fast

section Sub
variable {n : ℕ}

/-- The mask of the subset of `G` picked by the bits of `z`. -/
def mz : List ℕ → ℕ → ℕ
  | [], _ => 0
  | g :: G, z => (if z % 2 = 1 then 2 ^ g else 0) ||| mz G (z / 2)

/-- All subset masks of `G`. -/
def subsL (G : List ℕ) : List ℕ := (List.range (2 ^ G.length)).map (mz G)

/-- The index set of a list, as a set of `Fin n`. -/
def gset (n : ℕ) (G : List ℕ) : Finset (Fin n) := univ.filter fun i => (i : ℕ) ∈ G

theorem testBit_mz : ∀ (G : List ℕ) (z j : ℕ), (mz G z).testBit j = true ↔
    ∃ b, ∃ hb : b < G.length, G[b] = j ∧ z.testBit b = true
  | [], z, j => by simp [mz]
  | g :: G, z, j => by
    simp only [mz, Nat.testBit_or, Bool.or_eq_true]
    rw [testBit_mz G (z / 2) j]
    constructor
    · rintro (h | ⟨b, hb, e, hz⟩)
      · split_ifs at h with hz
        · rw [Nat.testBit_two_pow] at h
          refine ⟨0, by simp, by simpa using h, ?_⟩
          rw [Nat.testBit_zero]; simpa using hz
        · simp at h
      · refine ⟨b + 1, by simp; omega, by simpa using e, ?_⟩
        rw [Nat.testBit_succ]; exact hz
    · rintro ⟨b, hb, e, hz⟩
      cases b with
      | zero =>
        left
        simp only [List.getElem_cons_zero] at e
        rw [Nat.testBit_zero] at hz
        have : z % 2 = 1 := by simpa using hz
        rw [if_pos this, Nat.testBit_two_pow]; simpa using e
      | succ b =>
        right
        exact ⟨b, by simp at hb; omega, by simpa using e, by rw [Nat.testBit_succ] at hz; exact hz⟩

theorem mz_lt : ∀ (G : List ℕ) (z : ℕ), (∀ g ∈ G, g < n) → mz G z < 2 ^ n
  | [], z, _ => by simp [mz]
  | g :: G, z, hG => by
    simp only [mz]
    apply Nat.or_lt_two_pow
    · split_ifs
      · exact Nat.pow_lt_pow_right (by norm_num) (hG g (by simp))
      · exact Nat.two_pow_pos n
    · exact mz_lt G (z / 2) (fun g hg => hG g (by simp [hg]))

theorem maskToFinset_mz (G : List ℕ) (z : ℕ) (i : Fin n) :
    i ∈ maskToFinset n (mz G z) ↔ ∃ b, ∃ hb : b < G.length, G[b] = i ∧ z.testBit b = true := by
  rw [mem_maskToFinset, testBit_mz]

theorem mz_sub (G : List ℕ) (z : ℕ) : maskToFinset n (mz G z) ⊆ gset n G := by
  intro i hi
  rw [maskToFinset_mz] at hi
  obtain ⟨b, hb, e, -⟩ := hi
  simp only [gset, mem_filter, mem_univ, true_and]
  rw [← e]; exact List.getElem_mem hb

/-- The bits that pick `S`. -/
def zOf (G : List ℕ) (S : Finset (Fin n)) : ℕ :=
  ∑ b ∈ (range G.length).filter (fun b => ∃ i ∈ S, (i : ℕ) = G.getD b 0), 2 ^ b

theorem testBit_zOf (G : List ℕ) (S : Finset (Fin n)) (b : ℕ) :
    (zOf G S).testBit b = true ↔ b < G.length ∧ ∃ i ∈ S, (i : ℕ) = G.getD b 0 := by
  rw [zOf, testBit_sum_two_pow]; simp

theorem zOf_lt (G : List ℕ) (S : Finset (Fin n)) : zOf G S < 2 ^ G.length :=
  sum_two_pow_lt _ _ (fun b hb => mem_range.mp (mem_filter.mp hb).1)

theorem mz_zOf (G : List ℕ) (S : Finset (Fin n)) (hS : S ⊆ gset n G) : maskToFinset n (mz G (zOf G S)) = S := by
  ext i
  rw [maskToFinset_mz]
  constructor
  · rintro ⟨b, hb, e, hz⟩
    rw [testBit_zOf] at hz
    obtain ⟨-, i', hi', e'⟩ := hz
    rw [List.getD_eq_getElem _ _ hb, e] at e'
    rwa [Fin.ext e'] at hi'
  · intro hi
    have := hS hi
    simp only [gset, mem_filter, mem_univ, true_and] at this
    obtain ⟨b, hb, e⟩ := List.getElem_of_mem this
    refine ⟨b, hb, e, ?_⟩
    rw [testBit_zOf]
    exact ⟨hb, i, hi, by rw [List.getD_eq_getElem _ _ hb, e]⟩

theorem mem_subsL (G : List ℕ) (hG : ∀ g ∈ G, g < n) (x : ℕ) :
    x ∈ subsL G ↔ x < 2 ^ n ∧ maskToFinset n x ⊆ gset n G := by
  unfold subsL
  rw [List.mem_map]
  constructor
  · rintro ⟨z, -, rfl⟩; exact ⟨mz_lt G z hG, mz_sub G z⟩
  · rintro ⟨hx, hs⟩
    refine ⟨zOf G (maskToFinset n x), List.mem_range.mpr (zOf_lt _ _), ?_⟩
    rw [← finsetToMask_maskToFinset (mz G _) (mz_lt G _ hG), mz_zOf G _ hs,
      finsetToMask_maskToFinset x hx]

theorem mz_inj (G : List ℕ) (hG : ∀ g ∈ G, g < n) (hnd : G.Nodup) {z z' : ℕ} (hz : z < 2 ^ G.length)
    (hz' : z' < 2 ^ G.length) (h : mz G z = mz G z') : z = z' := by
  apply Nat.eq_of_testBit_eq
  intro b
  by_cases hb : b < G.length
  · have key : ∀ y, y.testBit b = true ↔ (mz G y).testBit (G[b]) = true := by
      intro y
      rw [testBit_mz]
      constructor
      · intro h; exact ⟨b, hb, rfl, h⟩
      · rintro ⟨b', hb', e, h⟩
        have : b' = b := (List.Nodup.getElem_inj_iff hnd).mp e
        subst this; exact h
    have k1 := key z
    have k2 := key z'
    rw [h] at k1
    cases h1 : z.testBit b <;> cases h2 : z'.testBit b <;> simp_all
  · rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hz (Nat.pow_le_pow_right (by norm_num) (by omega))),
      Nat.testBit_lt_two_pow (lt_of_lt_of_le hz' (Nat.pow_le_pow_right (by norm_num) (by omega)))]

theorem nodup_subsL (G : List ℕ) (hG : ∀ g ∈ G, g < n) (hnd : G.Nodup) : (subsL G).Nodup := by
  unfold subsL
  refine List.Nodup.map_on ?_ List.nodup_range
  intro z hz z' hz' h
  exact mz_inj (n := n) G hG hnd (List.mem_range.mp hz) (List.mem_range.mp hz') h

end Sub

section Join
variable {n : ℕ}

/-- All `u ||| v` with `q u v`, block by block over `V`. -/
def joinL (U V : List ℕ) (q : ℕ → ℕ → Bool) : List ℕ :=
  V.flatMap fun v => (U.filter fun u => q u v).map fun u => u ||| v

theorem mem_joinL (U V : List ℕ) (q : ℕ → ℕ → Bool) (x : ℕ) :
    x ∈ joinL U V q ↔ ∃ u ∈ U, ∃ v ∈ V, q u v = true ∧ x = u ||| v := by
  unfold joinL
  simp only [List.mem_flatMap, List.mem_map, List.mem_filter]
  constructor
  · rintro ⟨v, hv, u, ⟨hu, hq⟩, rfl⟩; exact ⟨u, hu, v, hv, hq, rfl⟩
  · rintro ⟨u, hu, v, hv, hq, rfl⟩; exact ⟨v, hv, u, ⟨hu, hq⟩, rfl⟩

/-- Masks over disjoint sets: `u ||| v` determines `u` and `v`. -/
theorem or_inj {A B : Finset (Fin n)} (hAB : Disjoint A B) {u v u' v' : ℕ} (hu : u < 2 ^ n) (hv : v < 2 ^ n)
    (hu' : u' < 2 ^ n) (hv' : v' < 2 ^ n) (su : maskToFinset n u ⊆ A) (sv : maskToFinset n v ⊆ B)
    (su' : maskToFinset n u' ⊆ A) (sv' : maskToFinset n v' ⊆ B) (h : u ||| v = u' ||| v') : u = u' ∧ v = v' := by
  have e := congrArg (maskToFinset n) h
  rw [maskToFinset_or, maskToFinset_or] at e
  have ea : maskToFinset n u = maskToFinset n u' := by
    have : (maskToFinset n u ∪ maskToFinset n v) ∩ A = (maskToFinset n u' ∪ maskToFinset n v') ∩ A := by rw [e]
    rwa [union_inter_distrib_right, union_inter_distrib_right, inter_eq_left.mpr su, inter_eq_left.mpr su',
      disjoint_iff_inter_eq_empty.mp (disjoint_of_subset_left sv hAB.symm),
      disjoint_iff_inter_eq_empty.mp (disjoint_of_subset_left sv' hAB.symm), union_empty, union_empty] at this
  have eb : maskToFinset n v = maskToFinset n v' := by
    have : (maskToFinset n u ∪ maskToFinset n v) ∩ B = (maskToFinset n u' ∪ maskToFinset n v') ∩ B := by rw [e]
    rwa [union_inter_distrib_right, union_inter_distrib_right, inter_eq_left.mpr sv, inter_eq_left.mpr sv',
      disjoint_iff_inter_eq_empty.mp (disjoint_of_subset_left su hAB),
      disjoint_iff_inter_eq_empty.mp (disjoint_of_subset_left su' hAB), empty_union, empty_union] at this
  refine ⟨?_, ?_⟩
  · rw [← finsetToMask_maskToFinset u hu, ea, finsetToMask_maskToFinset u' hu']
  · rw [← finsetToMask_maskToFinset v hv, eb, finsetToMask_maskToFinset v' hv']

theorem nodup_joinL {A B : Finset (Fin n)} (hAB : Disjoint A B) (U V : List ℕ) (q : ℕ → ℕ → Bool)
    (hU : U.Nodup) (hV : V.Nodup) (hUA : ∀ u ∈ U, u < 2 ^ n ∧ maskToFinset n u ⊆ A)
    (hVB : ∀ v ∈ V, v < 2 ^ n ∧ maskToFinset n v ⊆ B) : (joinL U V q).Nodup := by
  unfold joinL
  rw [List.nodup_flatMap]
  refine ⟨fun v hv => ?_, ?_⟩
  · refine List.Nodup.map_on ?_ (hU.filter _)
    intro u hu u' hu' h
    rw [List.mem_filter] at hu hu'
    exact (or_inj hAB (hUA u hu.1).1 (hVB v hv).1 (hUA u' hu'.1).1 (hVB v hv).1 (hUA u hu.1).2 (hVB v hv).2
      (hUA u' hu'.1).2 (hVB v hv).2 h).1
  · refine List.Pairwise.imp_of_mem ?_ (List.nodup_iff_pairwise_ne.mp hV)
    intro v v' hv hv' hne
    rw [Function.onFun, List.disjoint_left]
    intro x hx hx'
    simp only [List.mem_map, List.mem_filter] at hx hx'
    obtain ⟨u, ⟨hu, -⟩, rfl⟩ := hx
    obtain ⟨u', ⟨hu', -⟩, e⟩ := hx'
    exact hne (or_inj hAB (hUA u' hu').1 (hVB v' hv').1 (hUA u hu).1 (hVB v hv).1 (hUA u' hu').2 (hVB v' hv').2
      (hUA u hu).2 (hVB v hv).2 e).2.symm

end Join

end SS.Fast

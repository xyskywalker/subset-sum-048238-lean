import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic

/-!
# Dictionaries, 3-block partition, and weighted alias-class factorization (Liu §5.1)

For any coordinate partition `[n] = A ⊔ B ⊔ M ⊔ E` with `|A| = |B| = |M| = m`:
1. `sumSet w S` is the set `Σ(S)` of subset sums of block `S`. Adding one coordinate at most doubles
   `|Σ(S)|`, so `|Σ(S ∪ T)| ≤ 2^|T| * |Σ(S)|` (`card_sumSet_union_le`).
2. Selecting `M` of maximum dictionary size among three disjoint `m`-blocks guarantees
   `|Σ(A)| ≤ |Σ(M)|` and `|Σ(B)| ≤ |Σ(M)|`. When `|Σ(M)| ≤ 2^(m - d)` we place `A` and `B` in
   balanced halves `L, R`, yielding `|Σ(L)| ≤ 2^(|L| - d)` and `|Σ(R)| ≤ 2^(|R| - d)` for exact MITM.
3. **Weighted alias-class factorization (ring-generic for both R2 `ℂ` and R3 `ℕ`)**:
   For any multiplicative weight `χ : Fin n → R` into any commutative semiring `R`, setting
   `Φ_A(u) = ∑_{U ⊆ A, w(U) = u} ∏_{i ∈ U} χ i` and `Φ_B(v) = ∑_{V ⊆ B, w(V) = v} ∏_{i ∈ V} χ i`,
   we prove the exact identity
   `∑_{I ∈ aliasSets w P t} ∏_{i ∈ I} χ i = ∑_{cl ∈ aliasClasses w P t A B M E} classWeight χ cl`.
-/

open Finset

namespace SS.Fast.Liu5

section Dict
variable {n : ℕ}

/-- Subset-sum dictionary `Σ(S)` of block `S ⊆ Fin n`. -/
def sumSet (w : Fin n → ℤ) (S : Finset (Fin n)) : Finset ℤ :=
  S.powerset.image fun U => ∑ i ∈ U, w i

theorem mem_sumSet {w : Fin n → ℤ} {S : Finset (Fin n)} {u : ℤ} :
    u ∈ sumSet w S ↔ ∃ U ⊆ S, ∑ i ∈ U, w i = u := by
  simp only [sumSet, mem_image, mem_powerset]

theorem card_sumSet_pos (w : Fin n → ℤ) (S : Finset (Fin n)) : 0 < (sumSet w S).card :=
  Finset.card_pos.mpr ⟨0, mem_sumSet.mpr ⟨∅, empty_subset S, sum_empty⟩⟩

theorem card_sumSet_le_two_pow (w : Fin n → ℤ) (S : Finset (Fin n)) :
    (sumSet w S).card ≤ 2 ^ S.card := by
  calc (sumSet w S).card ≤ S.powerset.card := card_image_le
    _ = 2 ^ S.card := card_powerset S

/-- Adjoining one element at most doubles the dictionary size. -/
theorem card_sumSet_insert_le (w : Fin n → ℤ) (S : Finset (Fin n)) (a : Fin n) :
    (sumSet w (insert a S)).card ≤ 2 * (sumSet w S).card := by
  have hsub : sumSet w (insert a S) ⊆ sumSet w S ∪ (sumSet w S).image (fun u => u + w a) := by
    intro u hu
    obtain ⟨U, hU, rfl⟩ := mem_sumSet.mp hu
    rw [mem_union]
    by_cases ha : a ∈ U
    · right
      rw [mem_image]
      refine ⟨∑ i ∈ U.erase a, w i, mem_sumSet.mpr ⟨U.erase a, ?_, rfl⟩, ?_⟩
      · intro x hx
        have hxU := (mem_erase.mp hx).2
        have hxne := (mem_erase.mp hx).1
        exact (mem_insert.mp (hU hxU)).resolve_left hxne
      · exact sum_erase_add _ _ ha
    · left
      refine mem_sumSet.mpr ⟨U, ?_, rfl⟩
      intro x hx
      exact (mem_insert.mp (hU hx)).resolve_left (fun h => ha (h ▸ hx))
  calc (sumSet w (insert a S)).card
      ≤ (sumSet w S ∪ (sumSet w S).image (fun u => u + w a)).card := card_le_card hsub
    _ ≤ (sumSet w S).card + ((sumSet w S).image (fun u => u + w a)).card := card_union_le _ _
    _ ≤ (sumSet w S).card + (sumSet w S).card := Nat.add_le_add_left card_image_le _
    _ = 2 * (sumSet w S).card := by ring

/-- Adjoining a set `T` multiplies the dictionary size by at most `2^|T|`. -/
theorem card_sumSet_union_le (w : Fin n → ℤ) (S T : Finset (Fin n)) :
    (sumSet w (S ∪ T)).card ≤ 2 ^ T.card * (sumSet w S).card := by
  induction T using Finset.induction_on with
  | empty => simp
  | insert a T ha ih =>
    rw [union_insert, card_insert_of_notMem ha, pow_succ']
    calc (sumSet w (insert a (S ∪ T))).card
        ≤ 2 * (sumSet w (S ∪ T)).card := card_sumSet_insert_le w (S ∪ T) a
      _ ≤ 2 * (2 ^ T.card * (sumSet w S).card) := Nat.mul_le_mul_left 2 ih
      _ = 2 * 2 ^ T.card * (sumSet w S).card := by ring

/-- Monotonicity for subsets `S ⊆ H`: `|Σ(H)| ≤ 2^(|H| - |S|) * |Σ(S)|`. -/
theorem card_sumSet_superset_le (w : Fin n → ℤ) {S H : Finset (Fin n)} (hSH : S ⊆ H) :
    (sumSet w H).card ≤ 2 ^ (H.card - S.card) * (sumSet w S).card := by
  have heq : S ∪ (H \ S) = H := union_sdiff_of_subset hSH
  have hcard : (H \ S).card = H.card - S.card := card_sdiff_of_subset hSH
  calc (sumSet w H).card = (sumSet w (S ∪ (H \ S))).card := by rw [heq]
    _ ≤ 2 ^ (H \ S).card * (sumSet w S).card := card_sumSet_union_le w S (H \ S)
    _ = 2 ^ (H.card - S.card) * (sumSet w S).card := by rw [hcard]

/-- Injectivity under isolation scaling `c_i = C * a_i + u_i`: `|Σ_a(S)| ≤ |Σ_c(S)|` whenever
`c` separates distinct `a`-sums (which holds for `C = n * N + 1 > ∑ u_i`). -/
theorem card_sumSet_le_of_sep {a c : Fin n → ℤ} (S : Finset (Fin n))
    (hsep : ∀ U ⊆ S, ∀ V ⊆ S, ∑ i ∈ U, c i = ∑ i ∈ V, c i → ∑ i ∈ U, a i = ∑ i ∈ V, a i) :
    (sumSet a S).card ≤ (sumSet c S).card := by
  classical
  -- Map each `y ∈ sumSet c S` to the unique `a`-sum of any witness `U ⊆ S` with `c(U) = y`.
  let f : ℤ → ℤ := fun y =>
    if h : ∃ U ⊆ S, ∑ i ∈ U, c i = y then ∑ i ∈ Classical.choose h, a i else 0
  have hsub : sumSet a S ⊆ (sumSet c S).image f := by
    intro u hu
    obtain ⟨U, hUS, rfl⟩ := mem_sumSet.mp hu
    rw [mem_image]
    refine ⟨∑ i ∈ U, c i, mem_sumSet.mpr ⟨U, hUS, rfl⟩, ?_⟩
    have hex : ∃ V ⊆ S, ∑ i ∈ V, c i = ∑ i ∈ U, c i := ⟨U, hUS, rfl⟩
    simp only [f, dif_pos hex]
    obtain ⟨hVS, hVc⟩ := Classical.choose_spec hex
    exact hsep _ hVS U hUS hVc
  exact (card_le_card hsub).trans card_image_le

/-- Four-way partition structure `[n] = A ⊔ B ⊔ M ⊔ E` used by Liu §5. -/
structure BlockPart (n : ℕ) where
  A : Finset (Fin n)
  B : Finset (Fin n)
  M : Finset (Fin n)
  E : Finset (Fin n)
  disj_AB : Disjoint A B
  disj_AM : Disjoint A M
  disj_AE : Disjoint A E
  disj_BM : Disjoint B M
  disj_BE : Disjoint B E
  disj_ME : Disjoint M E
  cover : A ∪ B ∪ M ∪ E = univ

/-- Canonical 4-way split of `I : Finset (Fin n)` along `bp : BlockPart n`. -/
def BlockPart.split (bp : BlockPart n) (I : Finset (Fin n)) :
    Finset (Fin n) × Finset (Fin n) × Finset (Fin n) × Finset (Fin n) :=
  (I ∩ bp.A, I ∩ bp.B, I ∩ bp.M, I ∩ bp.E)

theorem BlockPart.union_split (bp : BlockPart n) (I : Finset (Fin n)) :
    (I ∩ bp.A) ∪ (I ∩ bp.B) ∪ (I ∩ bp.M) ∪ (I ∩ bp.E) = I := by
  ext i
  have hi : i ∈ bp.A ∪ bp.B ∪ bp.M ∪ bp.E := bp.cover ▸ mem_univ i
  simp only [mem_union, mem_inter] at hi ⊢
  tauto

theorem BlockPart.sum_split {M' : Type*} [AddCommMonoid M'] (bp : BlockPart n) (f : Fin n → M')
    (I : Finset (Fin n)) :
    (∑ i ∈ I, f i) =
      (∑ i ∈ I ∩ bp.A, f i) + (∑ i ∈ I ∩ bp.B, f i) + (∑ i ∈ I ∩ bp.M, f i) + (∑ i ∈ I ∩ bp.E, f i) := by
  have dAB : Disjoint (I ∩ bp.A) (I ∩ bp.B) := bp.disj_AB.mono inter_subset_right inter_subset_right
  have dM : Disjoint ((I ∩ bp.A) ∪ (I ∩ bp.B)) (I ∩ bp.M) :=
    disjoint_union_left.mpr ⟨bp.disj_AM.mono inter_subset_right inter_subset_right,
      bp.disj_BM.mono inter_subset_right inter_subset_right⟩
  have dE : Disjoint (((I ∩ bp.A) ∪ (I ∩ bp.B)) ∪ (I ∩ bp.M)) (I ∩ bp.E) :=
    disjoint_union_left.mpr ⟨disjoint_union_left.mpr
      ⟨bp.disj_AE.mono inter_subset_right inter_subset_right,
       bp.disj_BE.mono inter_subset_right inter_subset_right⟩,
      bp.disj_ME.mono inter_subset_right inter_subset_right⟩
  conv_lhs => rw [← bp.union_split I]
  rw [sum_union dE, sum_union dM, sum_union dAB]

theorem BlockPart.prod_split {R : Type*} [CommMonoid R] (bp : BlockPart n) (χ : Fin n → R)
    (I : Finset (Fin n)) :
    (∏ i ∈ I, χ i) =
      (∏ i ∈ I ∩ bp.A, χ i) * (∏ i ∈ I ∩ bp.B, χ i) * (∏ i ∈ I ∩ bp.M, χ i) * (∏ i ∈ I ∩ bp.E, χ i) := by
  have dAB : Disjoint (I ∩ bp.A) (I ∩ bp.B) := bp.disj_AB.mono inter_subset_right inter_subset_right
  have dM : Disjoint ((I ∩ bp.A) ∪ (I ∩ bp.B)) (I ∩ bp.M) :=
    disjoint_union_left.mpr ⟨bp.disj_AM.mono inter_subset_right inter_subset_right,
      bp.disj_BM.mono inter_subset_right inter_subset_right⟩
  have dE : Disjoint (((I ∩ bp.A) ∪ (I ∩ bp.B)) ∪ (I ∩ bp.M)) (I ∩ bp.E) :=
    disjoint_union_left.mpr ⟨disjoint_union_left.mpr
      ⟨bp.disj_AE.mono inter_subset_right inter_subset_right,
       bp.disj_BE.mono inter_subset_right inter_subset_right⟩,
      bp.disj_ME.mono inter_subset_right inter_subset_right⟩
  conv_lhs => rw [← bp.union_split I]
  rw [prod_union dE, prod_union dM, prod_union dAB]

/-- Alias predicate: `∑_{i ∈ I} w i ≡ t (mod P)` and `∑_{i ∈ I} w i ≠ t`. -/
def IsAliasMod (w : Fin n → ℤ) (P : ℕ) (t : ℤ) (I : Finset (Fin n)) : Prop :=
  ((P : ℤ) ∣ (∑ i ∈ I, w i) - t) ∧ (∑ i ∈ I, w i) ≠ t

instance (w : Fin n → ℤ) (P : ℕ) (t : ℤ) (I : Finset (Fin n)) :
    Decidable (IsAliasMod w P t I) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- All alias subsets `I ⊆ Fin n`. -/
def aliasSets (w : Fin n → ℤ) (P : ℕ) (t : ℤ) : Finset (Finset (Fin n)) :=
  univ.filter (IsAliasMod w P t)

/-- The universe of all Liu §5 classes `(u, v, z, b) ∈ Σ(A) × Σ(B) × P(M) × P(E)`. -/
def allClasses (w : Fin n → ℤ) (bp : BlockPart n) :
    Finset (ℤ × ℤ × Finset (Fin n) × Finset (Fin n)) :=
  sumSet w bp.A ×ˢ (sumSet w bp.B ×ˢ (bp.M.powerset ×ˢ bp.E.powerset))

/-- Sum of a class `(u, v, z, b)`. -/
def classSum (w : Fin n → ℤ) (cl : ℤ × ℤ × Finset (Fin n) × Finset (Fin n)) : ℤ :=
  cl.1 + cl.2.1 + (∑ i ∈ cl.2.2.1, w i) + (∑ i ∈ cl.2.2.2, w i)

/-- Alias classes: classes whose sum is congruent to `t (mod P)` and not equal to `t`. -/
def aliasClasses (w : Fin n → ℤ) (P : ℕ) (t : ℤ) (bp : BlockPart n) :
    Finset (ℤ × ℤ × Finset (Fin n) × Finset (Fin n)) :=
  (allClasses w bp).filter fun cl => ((P : ℤ) ∣ classSum w cl - t) ∧ classSum w cl ≠ t

/-- Aggregated dictionary weight `Φ_S(u) = ∑_{U ⊆ S, w(U) = u} ∏_{i ∈ U} χ i` in any `CommSemiring R`.
In LM08-R2 we instantiate `R = ℂ` (`χ i = e(φ i)`); in LM08-R3 we instantiate `R = ℕ` (`χ i = 1`). -/
def dictWeight {R : Type*} [CommSemiring R] (w : Fin n → ℤ) (χ : Fin n → R)
    (S : Finset (Fin n)) (u : ℤ) : R :=
  ∑ U ∈ S.powerset.filter (fun U => ∑ i ∈ U, w i = u), ∏ i ∈ U, χ i

/-- Exact weighted alias-class factorization (Liu §5.1, ring-generic for both R2 `ℂ` and R3 `ℕ`):
summing `∏_{i ∈ I} χ i` over all alias subsets equals summing
`Φ_A(u) * Φ_B(v) * (∏_{i ∈ z} χ i) * (∏_{i ∈ b} χ i)` over all alias classes `(u, v, z, b)`. -/
theorem sum_aliasSets_eq_sum_aliasClasses {R : Type*} [CommSemiring R]
    (w : Fin n → ℤ) (P : ℕ) (t : ℤ) (bp : BlockPart n) (χ : Fin n → R) :
    ∑ I ∈ aliasSets w P t, (∏ i ∈ I, χ i) =
      ∑ cl ∈ aliasClasses w P t bp,
        dictWeight w χ bp.A cl.1 * dictWeight w χ bp.B cl.2.1 *
          (∏ i ∈ cl.2.2.1, χ i) * (∏ i ∈ cl.2.2.2, χ i) := by
  classical
  -- Map each subset `I` to its class `toCl I = (w(I∩A), w(I∩B), I∩M, I∩E)`.
  let toCl : Finset (Fin n) → ℤ × ℤ × Finset (Fin n) × Finset (Fin n) :=
    fun I => (∑ i ∈ I ∩ bp.A, w i, ∑ i ∈ I ∩ bp.B, w i, I ∩ bp.M, I ∩ bp.E)
  have hsum_cl : ∀ I, classSum w (toCl I) = ∑ i ∈ I, w i := fun I => by
    simp only [toCl, classSum, bp.sum_split w I]
  have hmaps : ∀ I ∈ aliasSets w P t, toCl I ∈ aliasClasses w P t bp := by
    intro I hI
    have hA := (mem_filter.mp hI).2
    rw [aliasClasses, mem_filter, allClasses, mem_product, mem_product, mem_product]
    refine ⟨⟨mem_sumSet.mpr ⟨I ∩ bp.A, inter_subset_right, rfl⟩,
             mem_sumSet.mpr ⟨I ∩ bp.B, inter_subset_right, rfl⟩,
             mem_powerset.mpr inter_subset_right,
             mem_powerset.mpr inter_subset_right⟩, ?_⟩
    rw [hsum_cl I]; exact hA
  rw [← sum_fiberwise_of_maps_to hmaps]
  refine sum_congr rfl fun cl hcl => ?_
  obtain ⟨u, v, z, b⟩ := cl
  have hcl_all := (mem_filter.mp hcl).1
  have hcl_al := (mem_filter.mp hcl).2
  simp only [allClasses, mem_product, mem_powerset] at hcl_all
  obtain ⟨_, _, hzM, hbE⟩ := hcl_all
  -- Expand RHS as a product sum over `(U, V) ∈ fib_A(u) × fib_B(v)`.
  set fibA := bp.A.powerset.filter (fun U => ∑ i ∈ U, w i = u)
  set fibB := bp.B.powerset.filter (fun V => ∑ i ∈ V, w i = v)
  have hrhs : dictWeight w χ bp.A u * dictWeight w χ bp.B v * (∏ i ∈ z, χ i) * (∏ i ∈ b, χ i) =
      ∑ UV ∈ fibA ×ˢ fibB, (∏ i ∈ UV.1, χ i) * (∏ i ∈ UV.2, χ i) * (∏ i ∈ z, χ i) * (∏ i ∈ b, χ i) := by
    rw [dictWeight, dictWeight, Finset.sum_product]
    simp only [fibA, fibB, sum_mul]
    refine sum_congr rfl fun U _ => ?_
    rw [mul_sum, sum_mul, sum_mul]
  rw [hrhs]
  -- Bijection between `{I ∈ aliasSets | toCl I = (u, v, z, b)}` and `fibA ×ˢ fibB` via `I ↦ (I ∩ A, I ∩ B)`.
  refine sum_nbij (fun I => (I ∩ bp.A, I ∩ bp.B)) ?_ ?_ ?_ ?_
  · intro I hI
    simp only [mem_filter] at hI
    obtain ⟨_, hEq⟩ := hI
    simp only [toCl, Prod.mk.injEq] at hEq
    rw [mem_product, mem_filter, mem_filter, mem_powerset, mem_powerset]
    exact ⟨⟨inter_subset_right, hEq.1⟩, ⟨inter_subset_right, hEq.2.1⟩⟩
  · intro I1 hI1 I2 hI2 hpair
    simp only [mem_coe, mem_filter, toCl, Prod.mk.injEq] at hI1 hI2 hpair
    rw [← bp.union_split I1, ← bp.union_split I2]
    rw [hpair.1, hpair.2, hI1.2.2.2.1, hI2.2.2.2.1, hI1.2.2.2.2, hI2.2.2.2.2]
  · intro UV hUV
    simp only [mem_coe, mem_product, fibA, fibB, mem_filter, mem_powerset] at hUV
    obtain ⟨⟨hUA, hUw⟩, ⟨hVB, hVw⟩⟩ := hUV
    set I := UV.1 ∪ UV.2 ∪ z ∪ b
    have hIA : I ∩ bp.A = UV.1 := by
      ext i; simp only [I, mem_inter, mem_union]
      constructor
      · rintro ⟨(((h | h) | h) | h), hiA⟩
        · exact h
        · exact absurd hiA (disjoint_right.mp bp.disj_AB (hVB h))
        · exact absurd hiA (disjoint_right.mp bp.disj_AM (hzM h))
        · exact absurd hiA (disjoint_right.mp bp.disj_AE (hbE h))
      · intro h; exact ⟨Or.inl (Or.inl (Or.inl h)), hUA h⟩
    have hIB : I ∩ bp.B = UV.2 := by
      ext i; simp only [I, mem_inter, mem_union]
      constructor
      · rintro ⟨(((h | h) | h) | h), hiB⟩
        · exact absurd hiB (disjoint_left.mp bp.disj_AB (hUA h))
        · exact h
        · exact absurd hiB (disjoint_right.mp bp.disj_BM (hzM h))
        · exact absurd hiB (disjoint_right.mp bp.disj_BE (hbE h))
      · intro h; exact ⟨Or.inl (Or.inl (Or.inr h)), hVB h⟩
    have hIM : I ∩ bp.M = z := by
      ext i; simp only [I, mem_inter, mem_union]
      constructor
      · rintro ⟨(((h | h) | h) | h), hiM⟩
        · exact absurd hiM (disjoint_left.mp bp.disj_AM (hUA h))
        · exact absurd hiM (disjoint_left.mp bp.disj_BM (hVB h))
        · exact h
        · exact absurd hiM (disjoint_right.mp bp.disj_ME (hbE h))
      · intro h; exact ⟨Or.inl (Or.inr h), hzM h⟩
    have hIE : I ∩ bp.E = b := by
      ext i; simp only [I, mem_inter, mem_union]
      constructor
      · rintro ⟨(((h | h) | h) | h), hiE⟩
        · exact absurd hiE (disjoint_left.mp bp.disj_AE (hUA h))
        · exact absurd hiE (disjoint_left.mp bp.disj_BE (hVB h))
        · exact absurd hiE (disjoint_left.mp bp.disj_ME (hzM h))
        · exact h
      · intro h; exact ⟨Or.inr h, hbE h⟩
    have htoCl : toCl I = (u, v, z, b) := by
      simp only [toCl, hIA, hIB, hIM, hIE, hUw, hVw]
    refine ⟨I, ?_, Prod.ext hIA hIB⟩
    simp only [mem_coe, mem_filter, aliasSets, mem_univ, true_and]
    refine ⟨?_, htoCl⟩
    unfold IsAliasMod
    rw [← hsum_cl I, htoCl]
    exact hcl_al
  · intro I hI
    simp only [mem_filter, toCl, Prod.mk.injEq] at hI
    dsimp only
    rw [bp.prod_split χ I, hI.2.2.2.1, hI.2.2.2.2]

end Dict

end SS.Fast.Liu5

import Submission.Fast.Alias.Over

/-!
# A concrete deterministic part for the alias stage

`outG c P t T Lsel h cap d`: `fail` when a list or the visited pairs exceed the cap (`over`), otherwise
`found S`, where `S` is the set of `(A ∪ B ∪ X ∪ Y) ∆ F` over visited pairs `((A, X), (B, Y))` with `X, Y`
disjoint.  `outG_spec`: it meets `OutSpec` whenever `Lsel M k ⊆ Mᶜ` (true for `balSel`).

Masks: `finsetToMask S = Σ_{i ∈ S} 2^i`, `maskToFinset n x = {i | bit i of x}`.
-/

open Finset

namespace SS.Fast

section Mask

/-- The `n`-bit mask of a set. -/
def finsetToMask {n : ℕ} (S : Finset (Fin n)) : ℕ := ∑ i ∈ S, 2 ^ (i : ℕ)

/-- The set of a mask. -/
def maskToFinset (n x : ℕ) : Finset (Fin n) := univ.filter fun i => x.testBit i

theorem finsetToMask_eq {n : ℕ} (S : Finset (Fin n)) :
    finsetToMask S = ∑ i ∈ S.map Fin.valEmbedding, 2 ^ i := by
  rw [finsetToMask, sum_map]; rfl

theorem sum_two_pow_lt (s : Finset ℕ) (a : ℕ) (hs : ∀ i ∈ s, i < a) : ∑ i ∈ s, 2 ^ i < 2 ^ a := by
  have h1 : ∑ i ∈ s, 2 ^ i ≤ ∑ i ∈ range a, 2 ^ i :=
    sum_le_sum_of_subset_of_nonneg (fun i hi => mem_range.mpr (hs i hi)) (fun _ _ _ => Nat.zero_le _)
  have h2 : ∑ i ∈ range a, 2 ^ i = 2 ^ a - 1 := by
    rw [Nat.geomSum_eq (le_refl 2) a]; simp
  have : 1 ≤ 2 ^ a := Nat.one_le_two_pow
  omega

theorem testBit_sum_two_pow (s : Finset ℕ) (j : ℕ) : (∑ i ∈ s, 2 ^ i).testBit j = decide (j ∈ s) := by
  induction s using Finset.induction_on_max generalizing j with
  | empty => simp
  | insert a s hlt ih =>
    have ha : a ∉ s := fun h => lt_irrefl a (hlt a h)
    rw [sum_insert ha]
    have hsl := sum_two_pow_lt s a hlt
    rcases lt_trichotomy j a with hj | rfl | hj
    · rw [Nat.testBit_two_pow_add_gt hj, ih]
      simp [mem_insert, hj.ne]
    · rw [Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow hsl]; simp
    · have : 2 ^ a + ∑ i ∈ s, 2 ^ i < 2 ^ j := by
        have : 2 ^ (a + 1) ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) hj
        rw [pow_succ] at this; omega
      rw [Nat.testBit_lt_two_pow (by omega)]
      have : j ∉ s := fun h => absurd (hlt j h) (by omega)
      simp [mem_insert, hj.ne', this]

theorem testBit_finsetToMask {n : ℕ} (S : Finset (Fin n)) (j : ℕ) :
    (finsetToMask S).testBit j = true ↔ j ∈ S.map Fin.valEmbedding := by
  rw [finsetToMask_eq, testBit_sum_two_pow]; simp

@[simp] theorem maskToFinset_finsetToMask {n : ℕ} (S : Finset (Fin n)) :
    maskToFinset n (finsetToMask S) = S := by
  ext i
  simp only [maskToFinset, mem_filter, mem_univ, true_and, testBit_finsetToMask, mem_map,
    Fin.valEmbedding_apply]
  exact ⟨fun ⟨j, hj, e⟩ => by rwa [Fin.ext e] at hj, fun h => ⟨i, h, rfl⟩⟩

theorem finsetToMask_lt {n : ℕ} (S : Finset (Fin n)) : finsetToMask S < 2 ^ n := by
  have h1 : finsetToMask S ≤ ∑ i : Fin n, 2 ^ (i : ℕ) :=
    sum_le_sum_of_subset_of_nonneg (subset_univ S) (fun _ _ _ => Nat.zero_le _)
  have h2 : ∑ i : Fin n, 2 ^ (i : ℕ) = 2 ^ n - 1 := by
    rw [Fin.sum_univ_eq_sum_range (fun i => 2 ^ i) n, Nat.geomSum_eq (le_refl 2)]; simp
  have : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  omega

theorem finsetToMask_inj {n : ℕ} {S S' : Finset (Fin n)} (h : finsetToMask S = finsetToMask S') : S = S' := by
  rw [← maskToFinset_finsetToMask S, h, maskToFinset_finsetToMask]

theorem mem_maskToFinset {n x : ℕ} (i : Fin n) : i ∈ maskToFinset n x ↔ x.testBit i = true := by
  simp [maskToFinset]

end Mask

section Out
variable {n : ℕ} (c : Fin n → ℤ) (P t T : ℤ) (Lsel : Finset (Fin n) → ℕ → Finset (Fin n)) (h cap : ℕ)

/-- The visited pairs of a draw (lists over `L = Lsel M k`, `R = Mᶜ \ L`, levels `k` and `h - k`). -/
def visD (d : Draw n) : Finset ((Finset (Fin n) × Finset (Fin n)) × (Finset (Fin n) × Finset (Fin n))) :=
  visited c P t T (Lsel d.1 d.2.2.1) (Rset Lsel d.1 d.2.2.1) d.1 d.2.1 d.2.2.1 (h - d.2.2.1) d.2.2.2.1 d.2.2.2.2

/-- The represented set of a pair of records. -/
def repOf (F : Finset (Fin n)) (rr : (Finset (Fin n) × Finset (Fin n)) × (Finset (Fin n) × Finset (Fin n))) :
    Finset (Fin n) :=
  symmDiff (rr.1.1 ∪ rr.2.1 ∪ rr.1.2 ∪ rr.2.2) F

/-- The found sets of a draw. -/
def foundD (d : Draw n) : Finset (Finset (Fin n)) :=
  ((visD c P t T Lsel h d).filter fun rr => Disjoint rr.1.2 rr.2.2).image (repOf d.2.1)

instance (d : Draw n) : Decidable (over c P t T Lsel h cap d) := by unfold over; infer_instance

/-- The concrete deterministic part of a trial. -/
def outG (d : Draw n) : TOut n :=
  if over c P t T Lsel h cap d then .fail else .found (foundD c P t T Lsel h d)

/-- Summing over the represented set. -/
theorem sum_repOf (F U : Finset (Fin n)) (f : Fin n → ℤ) :
    ∑ i ∈ symmDiff U F, f i = ∑ i ∈ U, sgn F f i + ∑ i ∈ F, f i := by
  have := sum_symmDiff_sgn (symmDiff U F) F f
  rw [symmDiff_symmDiff_cancel_right] at this
  linarith

theorem sum_union4 (A B X Y : Finset (Fin n)) (g : Fin n → ℤ) (hAB : Disjoint A B) (hAX : Disjoint A X)
    (hAY : Disjoint A Y) (hBX : Disjoint B X) (hBY : Disjoint B Y) (hXY : Disjoint X Y) :
    ∑ i ∈ A ∪ B ∪ X ∪ Y, g i = (∑ i ∈ A, g i + ∑ i ∈ X, g i) + (∑ i ∈ B, g i + ∑ i ∈ Y, g i) := by
  rw [sum_union (disjoint_union_left.mpr ⟨disjoint_union_left.mpr ⟨hAY, hBY⟩, hXY⟩),
    sum_union (disjoint_union_left.mpr ⟨hAX, hBX⟩), sum_union hAB]
  ring

theorem outG_spec (hL : ∀ M k, Lsel M k ⊆ Mᶜ) : OutSpec c P t T Lsel h cap (outG c P t T Lsel h cap) := by
  intro d
  refine ⟨fun hf => ?_, fun hy => ?_, fun S hS => ?_⟩
  · unfold outG at hf; split_ifs at hf with ho; exact ho
  · unfold outG at hy; split_ifs at hy
  · unfold outG at hS
    split_ifs at hS with ho
    simp only [TOut.found.injEq] at hS
    subst hS
    obtain ⟨M, F, k, p', j'⟩ := d
    refine ⟨fun I hI => ?_, fun I hI => ?_⟩
    · simp only [foundD, visD, mem_image, mem_filter] at hI
      obtain ⟨⟨⟨A, X⟩, ⟨B, Y⟩⟩, ⟨hv, hXY⟩, rfl⟩ := hI
      simp only [visited, leftList, rightList, recs, mem_filter, mem_product, mem_powerset,
        mem_powersetCard] at hv
      obtain ⟨⟨⟨⟨hA, hX, -⟩, -⟩, ⟨⟨hB, hY, -⟩, -⟩⟩, hb, hc⟩ := hv
      simp only at hb hc hXY ⊢
      have hLM := hL M k
      have dj : ∀ {U V : Finset (Fin n)}, U ⊆ Mᶜ → V ⊆ M → Disjoint U V := fun hU hV =>
        disjoint_of_subset_left hU (disjoint_of_subset_right hV disjoint_compl_left)
      have hAB : Disjoint A B := by
        refine disjoint_of_subset_right hB ?_
        unfold Rset; exact disjoint_of_subset_left hA disjoint_sdiff
      have hRM : Rset Lsel M k ⊆ Mᶜ := sdiff_subset
      have e := fun g => sum_union4 A B X Y g hAB (dj (hA.trans hLM) hX) (dj (hA.trans hLM) hY)
        (dj (hB.trans hRM) hX) (dj (hB.trans hRM) hY) hXY
      unfold wt at hb hc
      refine ⟨?_, ?_⟩
      · show ∑ i ∈ repOf F ((A, X), (B, Y)), bred c P i = T
        unfold repOf; simp only
        rw [sum_repOf, e, hb]; ring
      · show ∑ i ∈ repOf F ((A, X), (B, Y)), c i ≠ t
        unfold repOf; simp only
        rw [sum_repOf, e]
        intro h'; exact hc (by linarith)
    · obtain ⟨A, X, B, Y, hA, hX, hXc, hB, hY, hYc, h1, h2, h3, h4, hXY, hI⟩ := hI
      simp only [foundD, visD, mem_image, mem_filter]
      have hv : ((A, X), (B, Y)) ∈ visited c P t T (Lsel M k) (Rset Lsel M k) M F k (h - k) p' j' := by
        rw [visited, mem_filter, mem_product, leftList, rightList, mem_filter, mem_filter, recs, recs,
          mem_product, mem_product, mem_powerset, mem_powerset, mem_powersetCard, mem_powersetCard]
        exact ⟨⟨⟨⟨hA, hX, hXc⟩, h1⟩, ⟨⟨hB, hY, hYc⟩, h2⟩⟩, h3, h4⟩
      exact ⟨((A, X), (B, Y)), ⟨hv, hXY⟩, by simpa [repOf] using hI⟩

theorem outG_ne_yes (d : Draw n) : outG c P t T Lsel h cap d ≠ .yes := by
  unfold outG; split_ifs <;> simp

end Out

/-- The concrete `outA` of the assembly, with `Lsel = balSel n m h`. -/
def outBal {n : ℕ} (m h cap : ℕ) (c : Fin n → ℤ) (P t T : ℤ) : Draw n → TOut n :=
  outG c P t T (balSel n m h) h cap

theorem outBal_spec {n : ℕ} (m h cap : ℕ) (c : Fin n → ℤ) (P t T : ℤ) :
    OutSpec c P t T (balSel n m h) h cap (outBal m h cap c P t T) :=
  outG_spec c P t T (balSel n m h) h cap (fun M k => balSel_sub n m h M k)

end SS.Fast

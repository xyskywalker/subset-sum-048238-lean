import Submission.Fast.HL.Liu5Side

/-!
# Exact Duplicate-Free Bijection Between Word-RAM Side Tables & `l5RetLeft` / `l5RetRight`

Bridges `sideAllRecs` (produced by `l5SideC_den` in `HL/Liu5Side.lean`) with the pure mathematical
sets `l5RetLeft` and `l5RetRight` (from `Liu5/DrawTrial.lean`):
1. `maskFin`, `finMask`: coordinate-range bitmask encoding/decoding + sum identities.
2. `l5_shift_affHit_iff`, `l5_split_mod_eq`: exact equivalence between `+ 2 * W` shifted modular
   filtering in `l5SideC` and `affHit a s L (key : ZMod P)`.
3. `decodeLRec`, `decodeRRec`: decode packed Word-RAM `dat` words into `L5LRec n` / `L5RRec n`.
4. `sideAllRecs_left_spec`, `sideAllRecs_right_spec`: prove `Nodup`, exact key identity
   `(keyOff : ℤ) = l5LeftKey/l5RightKey + 2 * W`, bijection with `l5RetLeft` / `l5RetRight`,
   and exact cardinality `allL.length = (l5RetLeft ...).card`, `allR.length = (l5RetRight ...).card`.
5. `binAddOK_maskFin_iff`, `binAddSet_maskFin_eq`, `maskFin_union_disj`: exact bitwise
   characterization of `binAddOK`, `binAddSet`, and disjoint mask union for `HL/Liu5Join.lean`.
-/

open Finset SS.Fast.Liu5

namespace SS.Fast.Impl.HL

/-! ## 1. Bitmask Decoding `maskFin` & Sum / Bitwise Identities -/

/-- Decode a `len`-bit mask anchored at coordinate `base` into a `Finset (Fin n)`. -/
def maskFin (n base len mask : ℕ) : Finset (Fin n) :=
  univ.filter fun i : Fin n => base ≤ i.val ∧ i.val < base + len ∧ mask.testBit (i.val - base)

theorem mem_maskFin {n base len mask : ℕ} {i : Fin n} :
    i ∈ maskFin n base len mask ↔ base ≤ i.val ∧ i.val < base + len ∧ mask.testBit (i.val - base) = true := by
  simp [maskFin]

theorem maskFin_subset_blockFin (n m r mask : ℕ) :
    maskFin n (r * m) m mask ⊆ blockFin n m r := by
  have hrm : (r + 1) * m = r * m + m := by ring
  intro i hi
  rw [mem_maskFin] at hi
  simp only [blockFin, mem_filter, mem_univ, true_and, hrm]; omega

theorem maskFin_subset_blockE1 (n m e₁ mask : ℕ) :
    maskFin n (3 * m) e₁ mask ⊆ blockE1 n m e₁ := by
  intro i hi
  rw [mem_maskFin] at hi
  simp only [blockE1, mem_filter, mem_univ, true_and]; omega

theorem maskFin_subset_blockE2 (n m e₁ mask : ℕ) :
    maskFin n (3 * m + e₁) (n - 3 * m - e₁) mask ⊆ blockE2 n m e₁ := by
  intro i hi
  rw [mem_maskFin] at hi
  simp only [blockE2, mem_filter, mem_univ, true_and]; omega

theorem maskFin_inj {n base len m1 m2 : ℕ} (hbn : base + len ≤ n)
    (h1 : m1 < 2 ^ len) (h2 : m2 < 2 ^ len) (heq : maskFin n base len m1 = maskFin n base len m2) :
    m1 = m2 := by
  apply Nat.eq_of_testBit_eq
  intro d
  by_cases hd : d < len
  · have hmem := congrArg (fun S => (⟨base + d, by omega⟩ : Fin n) ∈ S) heq
    simp only [mem_maskFin, Nat.add_sub_cancel_left] at hmem
    have h1' : base ≤ base + d ∧ base + d < base + len := ⟨by omega, by omega⟩
    simpa [h1'.1, h1'.2] using hmem
  · have hlt1 : m1 < 2 ^ d := lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by norm_num) (by omega))
    have hlt2 : m2 < 2 ^ d := lt_of_lt_of_le h2 (Nat.pow_le_pow_right (by norm_num) (by omega))
    rw [Nat.testBit_lt_two_pow hlt1, Nat.testBit_lt_two_pow hlt2]

/-- Encode a subset `S ⊆ {i : Fin n | base ≤ i < base + len}` into a `len`-bit mask `< 2 ^ len`. -/
def finMask (base : ℕ) {n : ℕ} (S : Finset (Fin n)) : ℕ :=
  ∑ i ∈ S, 2 ^ (i.val - base)

theorem finMask_lt {n base len : ℕ} {S : Finset (Fin n)}
    (hS : ∀ i ∈ S, base ≤ i.val ∧ i.val < base + len) :
    finMask base S < 2 ^ len := by
  unfold finMask
  have hinj : ∀ a ∈ S, ∀ b ∈ S, a.val - base = b.val - base → a = b := by
    intro a ha b hb h; have ha' := hS a ha; have hb' := hS b hb; exact Fin.ext (by omega)
  have hsub : S.image (fun i : Fin n => i.val - base) ⊆ range len := by
    intro d hd; obtain ⟨i, hi, rfl⟩ := mem_image.mp hd; have := hS i hi; exact mem_range.mpr (by omega)
  rw [← sum_image hinj]
  exact lt_of_le_of_lt (sum_le_sum_of_subset hsub) (sum_two_pow_lt len)

theorem maskFin_finMask {n base len : ℕ} {S : Finset (Fin n)}
    (hS : ∀ i ∈ S, base ≤ i.val ∧ i.val < base + len) :
    maskFin n base len (finMask base S) = S := by
  have hinj : ∀ a ∈ S, ∀ b ∈ S, a.val - base = b.val - base → a = b := by
    intro a ha b hb h; have ha' := hS a ha; have hb' := hS b hb; exact Fin.ext (by omega)
  have hfm : finMask base S = ∑ d ∈ S.image (fun i : Fin n => i.val - base), 2 ^ d := by
    unfold finMask; rw [sum_image hinj]
  ext i
  rw [mem_maskFin, hfm, l5_testBit_sum_two_pow, decide_eq_true_eq, mem_image]
  constructor
  · rintro ⟨hlo, hhi, j, hjS, hjeq⟩
    have hj' := hS j hjS
    have : i = j := Fin.ext (by omega)
    rwa [this]
  · intro hiS
    have hi' := hS i hiS
    exact ⟨hi'.1, hi'.2, i, hiS, rfl⟩

theorem finMask_maskFin {n base len mask : ℕ} (hbn : base + len ≤ n) (hm : mask < 2 ^ len) :
    finMask base (maskFin n base len mask) = mask := by
  have hS : ∀ i ∈ maskFin n base len mask, base ≤ i.val ∧ i.val < base + len := fun i hi => by
    have := mem_maskFin.mp hi; exact ⟨this.1, this.2.1⟩
  exact maskFin_inj hbn (finMask_lt hS) hm (maskFin_finMask hS)

theorem maskFin_sum_c {n base len mask : ℕ} (hbn : base + len ≤ n) (c : ℕ → ℕ) :
    ∑ i ∈ maskFin n base len mask, (c i.val : ℤ) = (blkMaskSum c base len mask : ℤ) := by
  unfold blkMaskSum
  rw [Nat.cast_sum]
  refine sum_bij (fun (i : Fin n) _ => i.val - base) ?_ ?_ ?_ ?_
  · intro i hi; rw [mem_maskFin] at hi; rw [mem_filter, mem_range]; exact ⟨by omega, hi.2.2⟩
  · intro i1 h1 i2 h2 heq; rw [mem_maskFin] at h1 h2; exact Fin.ext (by omega)
  · intro d hd; rw [mem_filter, mem_range] at hd
    refine ⟨⟨base + d, by omega⟩, mem_maskFin.mpr ⟨by dsimp only; omega, by dsimp only; omega,
      by dsimp only; rw [Nat.add_sub_cancel_left]; exact hd.2⟩, by dsimp only; omega⟩
  · intro i hi; rw [mem_maskFin] at hi; congr 2; omega

theorem maskFin_eq_shiftSub {n m r mask : ℕ} (hmr : (r + 1) * m ≤ n) (hm : mask < 2 ^ m) :
    maskFin n (r * m) m mask = shiftSub n m r ((range m).filter fun d => mask.testBit d) := by
  have hrm : r * m + m ≤ n := by nlinarith
  ext i
  simp only [mem_maskFin, shiftSub, mem_image, mem_attach, true_and, Subtype.exists, mem_filter, mem_range]
  constructor
  · rintro ⟨hlo, hhi, htb⟩
    exact ⟨i.val - r * m, ⟨⟨by omega, htb⟩, by omega, by omega⟩, Fin.ext (by dsimp only; omega)⟩
  · rintro ⟨d, ⟨⟨hdm, htb⟩, _, _⟩, rfl⟩
    dsimp only; exact ⟨by omega, by omega, by simpa [Nat.add_sub_cancel_left] using htb⟩

theorem maskFin_sum_nat_mask {n m r : ℕ} (hmr : (r + 1) * m ≤ n) {S : Finset ℕ} (hS : S ⊆ range m) :
    maskFin n (r * m) m (∑ x ∈ S, 2 ^ x) = shiftSub n m r S := by
  rw [maskFin_eq_shiftSub hmr (lt_of_le_of_lt (sum_le_sum_of_subset hS) (sum_two_pow_lt m))]
  congr 1; ext d
  simp only [mem_filter, mem_range, l5_testBit_sum_two_pow, decide_eq_true_eq]
  exact ⟨fun h => h.2, fun h => ⟨mem_range.mp (hS h), h⟩⟩

theorem shiftSub_mono {n m r : ℕ} {A B : Finset ℕ} (h : A ⊆ B) :
    shiftSub n m r A ⊆ shiftSub n m r B := by
  intro i hi
  simp only [shiftSub, mem_image, mem_attach, true_and, Subtype.exists, mem_filter] at hi ⊢
  obtain ⟨j, ⟨hjA, hjm, hjn⟩, rfl⟩ := hi
  exact ⟨j, ⟨h hjA, hjm, hjn⟩, rfl⟩

theorem shiftSub_card {n m r : ℕ} (hmr : (r + 1) * m ≤ n) {S : Finset ℕ} (hS : S ⊆ range m) :
    (shiftSub n m r S).card = S.card := by
  have hrm : r * m + m ≤ n := by nlinarith
  have hfilt : S.filter (fun j => j < m ∧ r * m + j < n) = S :=
    filter_true_of_mem fun j hj => ⟨mem_range.mp (hS hj), by have := mem_range.mp (hS hj); omega⟩
  unfold shiftSub
  rw [card_image_of_injective]
  · rw [card_attach, hfilt]
  · intro x1 x2 heq; apply Subtype.ext; have := congrArg Fin.val heq; dsimp only at this; omega

theorem shiftSub_preimage {n m r : ℕ} (hmr : (r + 1) * m ≤ n) {U : Finset ℕ} (hU : U ⊆ range m)
    {T : Finset (Fin n)} (hT : T ⊆ shiftSub n m r U) :
    let S : Finset ℕ := T.image fun i : Fin n => i.val - r * m
    S ⊆ U ∧ S.card = T.card ∧ shiftSub n m r S = T := by
  have hrm : r * m + m ≤ n := by nlinarith
  have hrm_eq : (r + 1) * m = r * m + m := by ring
  intro S
  have hT_blk : ∀ i ∈ T, r * m ≤ i.val ∧ i.val < r * m + m := fun i hi => by
    have h1 := shiftSub_subset_blockFin n m r U (hT hi)
    simp only [blockFin, mem_filter, mem_univ, true_and, hrm_eq] at h1; exact h1
  have hSU : S ⊆ U := by
    intro d hd
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hd
    have hiU := hT hi
    simp only [shiftSub, mem_image, mem_attach, true_and, Subtype.exists, mem_filter] at hiU
    obtain ⟨j, ⟨hjU, _, _⟩, heq⟩ := hiU
    have : i.val - r * m = j := by have := congrArg Fin.val heq; dsimp only at this; omega
    rwa [this]
  have hScard : S.card = T.card := by
    refine card_image_of_injOn fun i1 h1 i2 h2 heq => ?_
    have hb1 := hT_blk i1 h1; have hb2 := hT_blk i2 h2; exact Fin.ext (by omega)
  have hSeq : shiftSub n m r S = T := by
    ext i
    simp only [shiftSub, S, mem_image, mem_attach, true_and, Subtype.exists, mem_filter]
    constructor
    · rintro ⟨d, ⟨⟨i', hi', rfl⟩, _, _⟩, heq⟩
      have hb := hT_blk i' hi'
      have : i = i' := Fin.ext (by have := congrArg Fin.val heq; dsimp only at this; omega)
      rwa [this]
    · intro hi
      have hb := hT_blk i hi
      exact ⟨i.val - r * m, ⟨⟨i, hi, rfl⟩, by omega, by omega⟩, Fin.ext (by dsimp only; omega)⟩
  exact ⟨hSU, hScard, hSeq⟩

theorem maskFin_sidePosSum {n baseM m Pm : ℕ} (hbm : baseM + m ≤ n) (c : ℕ → ℕ) :
    ∑ i ∈ maskFin n baseM m Pm, (c i.val : ℤ) = (sidePosSum c baseM m Pm : ℤ) :=
  maskFin_sum_c hbm c

theorem maskFin_sideNegSum {n baseM m Sm Pm : ℕ} (hbm : baseM + m ≤ n) (c : ℕ → ℕ) :
    ∑ i ∈ maskFin n baseM m Sm \ maskFin n baseM m Pm, (c i.val : ℤ) = (sideNegSum c baseM m Sm Pm : ℤ) := by
  unfold sideNegSum
  rw [Nat.cast_sum]
  refine sum_bij (fun (i : Fin n) _ => i.val - baseM) ?_ ?_ ?_ ?_
  · intro i hi
    rw [mem_sdiff, mem_maskFin, mem_maskFin] at hi
    rw [mem_filter, mem_range]
    refine ⟨by omega, ?_⟩
    have hPm : Pm.testBit (i.val - baseM) = false := by
      cases hp : Pm.testBit (i.val - baseM)
      · rfl
      · exact absurd ⟨hi.1.1, hi.1.2.1, hp⟩ hi.2
    simp [hPm, hi.1.2.2]
  · intro i1 h1 i2 h2 heq
    rw [mem_sdiff, mem_maskFin] at h1 h2; exact Fin.ext (by omega)
  · intro d hd
    rw [mem_filter, mem_range] at hd
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hd
    refine ⟨⟨baseM + d, by omega⟩, ?_, by dsimp only; omega⟩
    rw [mem_sdiff, mem_maskFin, mem_maskFin]
    refine ⟨⟨by dsimp only; omega, by dsimp only; omega, by dsimp only; rw [Nat.add_sub_cancel_left]; exact hd.2.2⟩, fun h => ?_⟩
    have htb := h.2.2; dsimp only at htb; rw [Nat.add_sub_cancel_left] at htb
    rw [hd.2.1] at htb; exact Bool.noConfusion htb
  · intro i hi; rw [mem_sdiff, mem_maskFin] at hi; congr 2; omega

theorem maskFin_sideXMask_eq {n m r : ℕ} (hmr : (r + 1) * m ≤ n)
    (csX : List ℕ) (hnd : csX.Nodup) (hlt : ∀ d ∈ csX, d < m) (xPos : ℕ) :
    let Sx : Finset ℕ := ((range csX.length).filter fun d => xPos.testBit d).image (fun d => csX.getD d 0)
    maskFin n (r * m) m (sideXMask csX xPos) = shiftSub n m r Sx := by
  intro Sx
  have hinj : ∀ a ∈ (range csX.length).filter (fun d => xPos.testBit d),
      ∀ b ∈ (range csX.length).filter (fun d => xPos.testBit d), csX.getD a 0 = csX.getD b 0 → a = b := by
    intro a ha b hb h
    have ha' := mem_range.mp (mem_filter.mp ha).1; have hb' := mem_range.mp (mem_filter.mp hb).1
    rw [List.getD_eq_getElem _ _ ha', List.getD_eq_getElem _ _ hb'] at h
    exact (List.Nodup.getElem_inj_iff hnd).mp h
  have hsub : Sx ⊆ range m := by
    intro x hx; obtain ⟨d, hd, rfl⟩ := mem_image.mp hx; have hd' := mem_range.mp (mem_filter.mp hd).1
    rw [List.getD_eq_getElem _ _ hd']; exact mem_range.mpr (hlt _ (List.getElem_mem hd'))
  have hmask : sideXMask csX xPos = ∑ x ∈ Sx, 2 ^ x := by
    unfold sideXMask; rw [sum_image hinj]
  rw [hmask]
  exact maskFin_sum_nat_mask hmr hsub

theorem maskFin_sideXMask_lt {m : ℕ} (csX : List ℕ) (hnd : csX.Nodup) (hlt : ∀ d ∈ csX, d < m) (xPos : ℕ) :
    sideXMask csX xPos < 2 ^ m := by
  have hinj : ∀ a ∈ (range csX.length).filter (fun d => xPos.testBit d),
      ∀ b ∈ (range csX.length).filter (fun d => xPos.testBit d), csX.getD a 0 = csX.getD b 0 → a = b := by
    intro a ha b hb h
    have ha' := mem_range.mp (mem_filter.mp ha).1; have hb' := mem_range.mp (mem_filter.mp hb).1
    rw [List.getD_eq_getElem _ _ ha', List.getD_eq_getElem _ _ hb'] at h
    exact (List.Nodup.getElem_inj_iff hnd).mp h
  have hsub : ((range csX.length).filter fun d => xPos.testBit d).image (fun d => csX.getD d 0) ⊆ range m := by
    intro x hx; obtain ⟨d, hd, rfl⟩ := mem_image.mp hx; have hd' := mem_range.mp (mem_filter.mp hd).1
    rw [List.getD_eq_getElem _ _ hd']; exact mem_range.mpr (hlt _ (List.getElem_mem hd'))
  unfold sideXMask; rw [← sum_image hinj]
  exact lt_of_le_of_lt (sum_le_sum_of_subset hsub) (sum_two_pow_lt m)

theorem maskFin_sideXSum {n m r : ℕ} (hmr : (r + 1) * m ≤ n) (c : ℕ → ℕ)
    (csX : List ℕ) (hnd : csX.Nodup) (hlt : ∀ d ∈ csX, d < m) (xPos : ℕ) :
    ∑ i ∈ maskFin n (r * m) m (sideXMask csX xPos), (c i.val : ℤ) = (sideXSum c (r * m) csX xPos : ℤ) := by
  have hrm : r * m + m ≤ n := by nlinarith
  rw [maskFin_sum_c hrm c]
  have hinj : ∀ a ∈ (range csX.length).filter (fun d => xPos.testBit d),
      ∀ b ∈ (range csX.length).filter (fun d => xPos.testBit d), csX.getD a 0 = csX.getD b 0 → a = b := by
    intro a ha b hb h
    have ha' := mem_range.mp (mem_filter.mp ha).1; have hb' := mem_range.mp (mem_filter.mp hb).1
    rw [List.getD_eq_getElem _ _ ha', List.getD_eq_getElem _ _ hb'] at h
    exact (List.Nodup.getElem_inj_iff hnd).mp h
  have hmask : sideXMask csX xPos =
      ∑ x ∈ ((range csX.length).filter fun d => xPos.testBit d).image (fun d => csX.getD d 0), 2 ^ x := by
    unfold sideXMask; rw [sum_image hinj]
  congr 1
  unfold blkMaskSum sideXSum
  rw [hmask]
  have hfilt : (range m).filter (fun d => (∑ x ∈ ((range csX.length).filter fun d => xPos.testBit d).image
      (fun d => csX.getD d 0), 2 ^ x).testBit d) =
      ((range csX.length).filter fun d => xPos.testBit d).image (fun d => csX.getD d 0) := by
    ext d
    simp only [mem_filter, mem_range, l5_testBit_sum_two_pow, decide_eq_true_eq, mem_image]
    constructor
    · exact fun h => h.2
    · rintro ⟨a, ha, rfl⟩
      have ha' : a < csX.length := ha.1
      rw [List.getD_eq_getElem _ _ ha']
      exact ⟨hlt _ (List.getElem_mem ha'), a, ha, List.getD_eq_getElem _ _ ha'⟩
  rw [hfilt, sum_image hinj]

/-! ## 2. Shifted Modular Filter Equivalence (`+ 2 * W`) -/

/-- Pure modular shift equivalence:
when `s_sh = (P - (s + (a * ((2 * W) % P)) % P) % P) % P` and `(keyOff : ℤ) = key + 2 * (W : ℤ)`,
`affHit (a : ZMod P) (s : ZMod P) L (key : ZMod P)` (i.e. `(a * key - s).val < L`) holds iff
`((a * (keyOff % P) + s_sh) % P) < L`. -/
theorem l5_shift_affHit_iff {P a s L W keyOff : ℕ} [NeZero P] (hP : 0 < P)
    (key : ℤ) (hoff : (keyOff : ℤ) = key + 2 * (W : ℤ)) :
    affHit (a : ZMod P) (s : ZMod P) L (key : ZMod P) ↔
      (a * (keyOff % P) + (P - (s + (a * ((2 * W) % P)) % P) % P) % P) % P < L := by
  set rem := (s + (a * ((2 * W) % P)) % P) % P
  set s_sh := (P - rem) % P
  have hrem_lt : rem < P := Nat.mod_lt _ hP
  have hssh_zmod : (s_sh : ZMod P) = -(s : ZMod P) - (a : ZMod P) * ((2 * W : ℕ) : ZMod P) := by
    have hnat : (s_sh : ZMod P) + ((s : ZMod P) + (a : ZMod P) * ((2 * W : ℕ) : ZMod P)) = 0 := by
      have h1 : (s_sh : ZMod P) = ((P - rem : ℕ) : ZMod P) := by simp [s_sh, ZMod.natCast_mod]
      have h2 : (s : ZMod P) + (a : ZMod P) * ((2 * W : ℕ) : ZMod P) = (rem : ZMod P) := by
        simp only [rem, ZMod.natCast_mod, Nat.cast_add, Nat.cast_mul]
      rw [h1, h2, ← Nat.cast_add, Nat.sub_add_cancel hrem_lt.le, ZMod.natCast_self]
    linear_combination hnat
  have hkey_zmod : (a : ZMod P) * (key : ZMod P) - (s : ZMod P) =
      (((a * (keyOff % P) + s_sh) % P : ℕ) : ZMod P) := by
    have hko : ((keyOff : ℕ) : ZMod P) = (key : ZMod P) + ((2 * W : ℕ) : ZMod P) := by
      rw [← Int.cast_natCast keyOff, hoff, Int.cast_add, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast,
          Nat.cast_mul, Nat.cast_ofNat]
    simp only [ZMod.natCast_mod, Nat.cast_add, Nat.cast_mul, hssh_zmod, hko]
    ring
  unfold affHit
  rw [hkey_zmod, ZMod.val_natCast, Nat.mod_eq_of_lt (Nat.mod_lt _ hP)]

/-- Split form matching `l5SideProbeC`: when `keyOff = extVal + intVal`,
`(a * (keyOff % P) + s_sh) % P = ((a * (extVal % P)) % P + (a * (intVal % P) + s_sh) % P) % P`. -/
theorem l5_split_mod_eq (P a s_sh extVal intVal : ℕ) :
    (a * ((extVal + intVal) % P) + s_sh) % P =
      ((a * (extVal % P)) % P + (a * (intVal % P) + s_sh) % P) % P := by
  by_cases hP : P = 0
  · subst hP; simp [mul_add, add_assoc]
  · haveI : NeZero P := ⟨hP⟩
    have hz : (((a * ((extVal + intVal) % P) + s_sh) % P : ℕ) : ZMod P) =
        ((((a * (extVal % P)) % P + (a * (intVal % P) + s_sh) % P) % P : ℕ) : ZMod P) := by
      simp only [ZMod.natCast_mod, Nat.cast_add, Nat.cast_mul]; ring
    have hval := congrArg ZMod.val hz
    rwa [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (Nat.mod_lt _ (Nat.pos_of_ne_zero hP)),
         Nat.mod_eq_of_lt (Nat.mod_lt _ (Nat.pos_of_ne_zero hP))] at hval

/-! ## 3. Packed Record Decoders & Exact Bijection (`sideAllRecs ↔ l5RetLeft / l5RetRight`) -/

/-- Decode a Left packed `dat` word into an `L5LRec n = (u, b₁, x₁, (S₂, P₂))`. -/
def decodeLRec (n m blkM e₁ : ℕ) (LA : List ℕ) (dat : ℕ) : L5LRec n :=
  let B := 2 ^ m
  let Pm := dat % B
  let Sm := (dat / B) % B
  let xM := (dat / B / B) % B
  let extIdx := dat / B / B / B
  let uIdx := extIdx / 2 ^ e₁
  let b1M := extIdx % 2 ^ e₁
  ((LA.getD uIdx 0 : ℤ), maskFin n (3 * m) e₁ b1M,
    maskFin n (blkM * m) m xM,
    (maskFin n (blkM * m) m Sm, maskFin n (blkM * m) m Pm))

/-- Decode a Right packed `dat` word into an `L5RRec n = (v, b₂, x₂, (S₁, P₁))`. -/
def decodeRRec (n m blkM e₁ : ℕ) (LB : List ℕ) (dat : ℕ) : L5RRec n :=
  let B := 2 ^ m
  let e₂ := n - 3 * m - e₁
  let Pm := dat % B
  let Sm := (dat / B) % B
  let xM := (dat / B / B) % B
  let extIdx := dat / B / B / B
  let vIdx := extIdx / 2 ^ e₂
  let b2M := extIdx % 2 ^ e₂
  ((LB.getD vIdx 0 : ℤ), maskFin n (3 * m + e₁) e₂ b2M,
    maskFin n (blkM * m) m xM,
    (maskFin n (blkM * m) m Sm, maskFin n (blkM * m) m Pm))

theorem unpack_dat4 {B extIdx xM Sm Pm : ℕ} (hx : xM < B) (hS : Sm < B) (hP : Pm < B) :
    let dat := ((extIdx * B + xM) * B + Sm) * B + Pm
    dat % B = Pm ∧ (dat / B) % B = Sm ∧ (dat / B / B) % B = xM ∧ dat / B / B / B = extIdx := by
  have hB : 0 < B := by omega
  have h1 : (((extIdx * B + xM) * B + Sm) * B + Pm) / B = (extIdx * B + xM) * B + Sm := by
    rw [mul_comm, Nat.mul_add_div hB, Nat.div_eq_of_lt hP, add_zero]
  have h2 : ((extIdx * B + xM) * B + Sm) / B = extIdx * B + xM := by
    rw [mul_comm, Nat.mul_add_div hB, Nat.div_eq_of_lt hS, add_zero]
  have h3 : (extIdx * B + xM) / B = extIdx := by
    rw [mul_comm, Nat.mul_add_div hB, Nat.div_eq_of_lt hx, add_zero]
  refine ⟨by rw [mul_comm _ B, Nat.mul_add_mod, Nat.mod_eq_of_lt hP],
    by rw [h1, mul_comm _ B, Nat.mul_add_mod, Nat.mod_eq_of_lt hS],
    by rw [h1, h2, mul_comm _ B, Nat.mul_add_mod, Nat.mod_eq_of_lt hx],
    by rw [h1, h2, h3]⟩

theorem sideAllRecs_mem_and_nodup (isRight : Bool) (W Tgt P a s_sh L eStart eLen baseM m jSide : ℕ)
    (c : ℕ → ℕ) (LSum csX csSig K : List ℕ)
    (hP : 0 < P) (hLP : L ≤ P)
    (hndX : csX.Nodup) (hltX : ∀ d ∈ csX, d < m)
    (hndSig : csSig.Nodup) (hltSig : ∀ d ∈ csSig, d < m)
    (hKperm : K.Perm (l5ExtKeysRaw isRight W P a eStart eLen c LSum))
    (hKsort : K.Pairwise (· ≤ ·)) (hKnd : K.Nodup) :
    let B := 2 ^ m
    let extN := LSum.length * 2 ^ eLen
    let recs := sideAllRecs isRight W Tgt P a s_sh L eStart eLen baseM m jSide c LSum csX csSig K
    recs.Nodup ∧
    (∀ rec, rec ∈ recs ↔
      ∃ xPos < 2 ^ csX.length, ∃ sigW ∈ sigOut B jSide csSig, ∃ extIdx < extN,
        let extVal := l5ExtValFn isRight W eStart eLen c LSum extIdx
        let intVal := sideIntVal isRight W Tgt baseM m c csX xPos sigW
        ((a * (extVal % P)) % P + (a * (intVal % P) + s_sh) % P) % P < L ∧
        rec = (extVal + intVal,
          ((extIdx * B + sideXMask csX xPos) * B + sigW / B) * B + sigW % B)) := by
  intro B extN recs
  set extCap := extN + 1
  have hB_pos : 0 < B := Nat.two_pow_pos m
  have hKlen : K.length = extN := by rw [hKperm.length_eq]; simp [l5ExtKeysRaw, extN]
  have hK_mem_iff : ∀ k, k ∈ K ↔ ∃ idx < extN,
      k = ((a * (l5ExtValFn isRight W eStart eLen c LSum idx % P)) % P) * extCap + idx := by
    intro k; rw [hKperm.mem_iff]; simp only [l5ExtKeysRaw, List.mem_map, List.mem_range, extN, extCap]
    constructor <;> rintro ⟨idx, hidx, rfl⟩ <;> exact ⟨idx, hidx, rfl⟩
  have hKdiv : ∀ k ∈ K, k / extCap < P := fun k hk => by
    obtain ⟨idx, hidx, rfl⟩ := (hK_mem_iff k).mp hk
    rw [show ((a * (l5ExtValFn isRight W eStart eLen c LSum idx % P)) % P) * extCap + idx =
        idx + extCap * ((a * (l5ExtValFn isRight W eStart eLen c LSum idx % P)) % P) by ring,
        Nat.add_mul_div_left _ _ (by omega : 0 < extCap), Nat.div_eq_of_lt (by omega : idx < extCap), zero_add]
    exact Nat.mod_lt _ hP
  have hSigSpec := sigOut_spec m jSide csSig hndSig hltSig
  have hSigLt : ∀ sigW ∈ sigOut B jSide csSig, sigW < B * B := fun sigW hs => by
    obtain ⟨S, Pset, hSsub, _, hPsub, rfl⟩ := (hSigSpec.2 sigW).mp hs
    have hSm : ∑ x ∈ S, 2 ^ x < B := lt_of_le_of_lt (sum_le_sum_of_subset fun x hx =>
      mem_range.mpr (hltSig x (List.mem_toFinset.mp (hSsub hx)))) (sum_two_pow_lt m)
    have hPm : ∑ x ∈ Pset, 2 ^ x < B := lt_of_le_of_lt (sum_le_sum_of_subset fun x hx =>
      mem_range.mpr (hltSig x (List.mem_toFinset.mp (hSsub (hPsub hx))))) (sum_two_pow_lt m)
    have h1 : (∑ x ∈ S, 2 ^ x + 1) * B ≤ B * B := Nat.mul_le_mul_right B hSm
    have h2 : (∑ x ∈ S, 2 ^ x + 1) * B = (∑ x ∈ S, 2 ^ x) * B + B := by ring
    change (∑ x ∈ S, 2 ^ x) * B + ∑ x ∈ Pset, 2 ^ x < B * B; omega
  have hxMask_inj : ∀ x1 < 2 ^ csX.length, ∀ x2 < 2 ^ csX.length,
      sideXMask csX x1 = sideXMask csX x2 → x1 = x2 := by
    intro x1 hx1 x2 hx2 hEq
    have hS : ∀ xPos : ℕ, sideXMask csX xPos =
        ∑ d ∈ ((range csX.length).filter fun i => xPos.testBit i).image (fun i => csX.getD i 0), 2 ^ d := by
      intro xPos; unfold sideXMask; rw [sum_image]
      intro a ha b hb h
      dsimp only at h
      have ha' := mem_range.mp (mem_filter.mp ha).1; have hb' := mem_range.mp (mem_filter.mp hb).1
      rw [List.getD_eq_getElem _ _ ha', List.getD_eq_getElem _ _ hb'] at h
      exact (List.Nodup.getElem_inj_iff hndX).mp h
    apply Nat.eq_of_testBit_eq
    intro d
    by_cases hd : d < csX.length
    · have htb := congrArg (fun v => v.testBit (csX[d])) hEq
      rw [hS x1, hS x2, l5_testBit_sum_two_pow, l5_testBit_sum_two_pow] at htb
      have hiff : ∀ xPos : ℕ, (csX[d] ∈ ((range csX.length).filter fun i => xPos.testBit i).image (fun i => csX.getD i 0)) ↔
          xPos.testBit d = true := by
        intro xPos; rw [mem_image]; constructor
        · rintro ⟨i, hi, heq⟩
          have hi' := mem_range.mp (mem_filter.mp hi).1
          rw [List.getD_eq_getElem _ _ hi'] at heq
          have hid : i = d := (List.Nodup.getElem_inj_iff hndX).mp heq
          rw [← hid]; exact (mem_filter.mp hi).2
        · intro htb'; exact ⟨d, mem_filter.mpr ⟨mem_range.mpr hd, htb'⟩, List.getD_eq_getElem _ _ hd⟩
      cases h1 : x1.testBit d <;> cases h2 : x2.testBit d
      · rfl
      · exfalso; have := of_decide_eq_true (by rw [htb]; exact decide_eq_true ((hiff x2).mpr h2))
        exact Bool.noConfusion (h1.symm.trans ((hiff x1).mp this))
      · exfalso; have := of_decide_eq_true (by rw [← htb]; exact decide_eq_true ((hiff x1).mpr h1))
        exact Bool.noConfusion (h2.symm.trans ((hiff x2).mp this))
      · rfl
    · rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hx1 (Nat.pow_le_pow_right (by norm_num) (by omega))),
          Nat.testBit_lt_two_pow (lt_of_lt_of_le hx2 (Nat.pow_le_pow_right (by norm_num) (by omega)))]
  have hProbe_spec : ∀ xPos sigW, sigW < B * B →
      (sideProbeRecs isRight W Tgt P a s_sh L eStart eLen baseM m c LSum csX K xPos sigW).Nodup ∧
      (∀ rec, rec ∈ sideProbeRecs isRight W Tgt P a s_sh L eStart eLen baseM m c LSum csX K xPos sigW ↔
        ∃ extIdx < extN,
          let extVal := l5ExtValFn isRight W eStart eLen c LSum extIdx
          let intVal := sideIntVal isRight W Tgt baseM m c csX xPos sigW
          ((a * (extVal % P)) % P + (a * (intVal % P) + s_sh) % P) % P < L ∧
          rec = (extVal + intVal, ((extIdx * B + sideXMask csX xPos) * B + sigW / B) * B + sigW % B)) := by
    intro xPos sigW hsigLt
    set intVal := sideIntVal isRight W Tgt baseM m c csX xPos sigW
    set base := (a * (intVal % P) + s_sh) % P
    have hSl := l5SortedSlice_spec (base := base) hKsort hKnd hP hLP (Nat.mod_lt _ hP) (by omega : 0 < extCap) hKdiv
    have hxM_lt := maskFin_sideXMask_lt csX hndX hltX xPos
    have hS_lt : sigW / B < B := Nat.div_lt_of_lt_mul hsigLt
    have hP_lt : sigW % B < B := Nat.mod_lt _ hB_pos
    have hdiv_mod : ∀ idx < extN,
        let k := ((a * (l5ExtValFn isRight W eStart eLen c LSum idx % P)) % P) * extCap + idx
        k / extCap = (a * (l5ExtValFn isRight W eStart eLen c LSum idx % P)) % P ∧ k % extCap = idx := by
      intro idx hidx
      refine ⟨?_, ?_⟩
      · rw [show ((a * (l5ExtValFn isRight W eStart eLen c LSum idx % P)) % P) * extCap + idx =
            idx + extCap * ((a * (l5ExtValFn isRight W eStart eLen c LSum idx % P)) % P) by ring,
            Nat.add_mul_div_left _ _ (by omega : 0 < extCap), Nat.div_eq_of_lt (by omega : idx < extCap), zero_add]
      · rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega : idx < extCap)]
    constructor
    · unfold sideProbeRecs; dsimp only
      refine List.Nodup.map_on (fun k1 hk1 k2 hk2 heq => ?_) hSl.2.2.2.1
      obtain ⟨i1, hi1, rfl⟩ := (hK_mem_iff k1).mp ((hSl.2.2.2.2 k1).mp hk1).1
      obtain ⟨i2, hi2, rfl⟩ := (hK_mem_iff k2).mp ((hSl.2.2.2.2 k2).mp hk2).1
      have hdat := congrArg Prod.snd heq
      have hcap_eq : LSum.length * 2 ^ eLen + 1 = extCap := rfl
      simp only [sidePackRec, hcap_eq, (hdiv_mod i1 hi1).2, (hdiv_mod i2 hi2).2] at hdat
      have hu1 := (unpack_dat4 (B := B) (Sm := sigW / B) (Pm := sigW % B) hxM_lt hS_lt hP_lt (extIdx := i1)).2.2.2
      have hu2 := (unpack_dat4 (B := B) (Sm := sigW / B) (Pm := sigW % B) hxM_lt hS_lt hP_lt (extIdx := i2)).2.2.2
      have hi12 : i1 = i2 := by rw [← hu1, ← hu2]; exact congrArg (fun v => v / B / B / B) hdat
      rw [hi12]
    · intro rec
      have hcap_eq : LSum.length * 2 ^ eLen + 1 = extCap := rfl
      unfold sideProbeRecs; dsimp only; rw [List.mem_map]
      constructor
      · rintro ⟨k, hk, rfl⟩
        have ⟨hkK, hkHit⟩ := (hSl.2.2.2.2 k).mp hk
        obtain ⟨idx, hidx, rfl⟩ := (hK_mem_iff k).mp hkK
        refine ⟨idx, hidx, ?_, ?_⟩
        · simpa only [(hdiv_mod idx hidx).1, base, intVal] using hkHit
        · simp only [sidePackRec, hcap_eq, (hdiv_mod idx hidx).2]; rfl
      · rintro ⟨idx, hidx, hhit, rfl⟩
        set k := ((a * (l5ExtValFn isRight W eStart eLen c LSum idx % P)) % P) * extCap + idx
        refine ⟨k, (hSl.2.2.2.2 k).mpr ⟨(hK_mem_iff k).mpr ⟨idx, hidx, rfl⟩, ?_⟩, ?_⟩
        · simpa only [k, (hdiv_mod idx hidx).1, base, intVal] using hhit
        · simp only [sidePackRec, hcap_eq, k, (hdiv_mod idx hidx).2]; rfl
  constructor
  · -- `recs.Nodup` via `List.nodup_flatMap` twice (distinct `(xPos, sigW)` have distinct `dat % B^3`)!
    unfold recs sideAllRecs
    refine List.nodup_flatMap.mpr ⟨fun xPos hxPos => ?_, ?_⟩
    · refine List.nodup_flatMap.mpr ⟨fun sigW hsigW => (hProbe_spec xPos sigW (hSigLt sigW hsigW)).1, ?_⟩
      refine hSigSpec.1.imp_of_mem fun {s1 s2} hs1 hs2 hne rec hr1 hr2 => ?_
      obtain ⟨i1, _, _, rfl⟩ := (hProbe_spec xPos s1 (hSigLt s1 hs1)).2 rec |>.mp hr1
      obtain ⟨i2, _, _, heq⟩ := (hProbe_spec xPos s2 (hSigLt s2 hs2)).2 _ |>.mp hr2
      have hdat : ((i1 * B + sideXMask csX xPos) * B + s1 / B) * B + s1 % B =
          ((i2 * B + sideXMask csX xPos) * B + s2 / B) * B + s2 % B := congrArg Prod.snd heq
      have hu1 := unpack_dat4 (B := B) (maskFin_sideXMask_lt csX hndX hltX xPos) (Nat.div_lt_of_lt_mul (hSigLt s1 hs1)) (Nat.mod_lt s1 hB_pos) (extIdx := i1)
      have hu2 := unpack_dat4 (B := B) (maskFin_sideXMask_lt csX hndX hltX xPos) (Nat.div_lt_of_lt_mul (hSigLt s2 hs2)) (Nat.mod_lt s2 hB_pos) (extIdx := i2)
      have hPeq : s1 % B = s2 % B := by rw [← hu1.1, ← hu2.1, hdat]
      have hSeq : s1 / B = s2 / B := by rw [← hu1.2.1, ← hu2.2.1, hdat]
      have : s1 = s2 := by rw [← Nat.div_add_mod s1 B, ← Nat.div_add_mod s2 B, hSeq, hPeq]
      exact hne this
    · refine (List.nodup_range (n := 2 ^ csX.length)).imp_of_mem fun {x1 x2} hx1 hx2 hne rec hr1 hr2 => ?_
      rw [List.mem_flatMap] at hr1 hr2
      obtain ⟨s1, hs1, hr1'⟩ := hr1; obtain ⟨s2, hs2, hr2'⟩ := hr2
      obtain ⟨i1, _, _, rfl⟩ := (hProbe_spec x1 s1 (hSigLt s1 hs1)).2 rec |>.mp hr1'
      obtain ⟨i2, _, _, heq⟩ := (hProbe_spec x2 s2 (hSigLt s2 hs2)).2 _ |>.mp hr2'
      have hdat : ((i1 * B + sideXMask csX x1) * B + s1 / B) * B + s1 % B =
          ((i2 * B + sideXMask csX x2) * B + s2 / B) * B + s2 % B := congrArg Prod.snd heq
      have hu1 := unpack_dat4 (B := B) (maskFin_sideXMask_lt csX hndX hltX x1) (Nat.div_lt_of_lt_mul (hSigLt s1 hs1)) (Nat.mod_lt s1 hB_pos) (extIdx := i1)
      have hu2 := unpack_dat4 (B := B) (maskFin_sideXMask_lt csX hndX hltX x2) (Nat.div_lt_of_lt_mul (hSigLt s2 hs2)) (Nat.mod_lt s2 hB_pos) (extIdx := i2)
      have hxEq : sideXMask csX x1 = sideXMask csX x2 := by rw [← hu1.2.2.1, ← hu2.2.2.1, hdat]
      exact hne (hxMask_inj x1 (List.mem_range.mp hx1) x2 (List.mem_range.mp hx2) hxEq)
  · intro rec
    unfold recs sideAllRecs
    simp only [List.mem_flatMap, List.mem_range]
    constructor
    · rintro ⟨xPos, hxPos, sigW, hsigW, hmem⟩
      obtain ⟨extIdx, hext, hhit, heq⟩ := (hProbe_spec xPos sigW (hSigLt sigW hsigW)).2 rec |>.mp hmem
      exact ⟨xPos, hxPos, sigW, hsigW, extIdx, hext, hhit, heq⟩
    · rintro ⟨xPos, hxPos, sigW, hsigW, extIdx, hext, hhit, heq⟩
      exact ⟨xPos, hxPos, sigW, hsigW, (hProbe_spec xPos sigW (hSigLt sigW hsigW)).2 rec |>.mpr ⟨extIdx, hext, hhit, heq⟩⟩

/-- **Left Exact Bijection Theorem**:
`sideAllRecs false ...` is duplicate-free and bijects via `decodeLRec` onto
`l5RetLeft w P bp m k M₁ (a : ZMod P) (s : ZMod P)`, preserving the shifted integer key
`(rec.1 : ℤ) = l5LeftKey w (decodeLRec ... rec.2) + 2 * W` and exact cardinality! -/
theorem sideAllRecs_left_spec {n m blkM k W Tgt P a s : ℕ} [NeZero P]
    (c : ℕ → ℕ) (bp : BlockPart n) (M₁ : Finset (Fin n)) (LA csX csSig K : List ℕ)
    (hm3 : 3 * m ≤ n) (hblk : (blkM + 1) * m ≤ n) (hM_eq : bp.M = blockFin n m blkM)
    (he1_le : 3 * m + e1Layer cfgR3 n m k ≤ n)
    (hP : 0 < P) (ha : a < P) (hs : s < P)
    (hLA_nd : LA.Nodup) (hLA_eq : ∀ z : ℤ, z ∈ sumSet (fun i : Fin n => (c i.val : ℤ)) bp.A ↔ ∃ u ∈ LA, (u : ℤ) = z)
    (hndX : csX.Nodup) (hltX : ∀ d ∈ csX, d < m) (hM1_eq : M₁ = shiftSub n m blkM csX.toFinset)
    (hndSig : csSig.Nodup) (hltSig : ∀ d ∈ csSig, d < m) (hM2_eq : bp.M \ M₁ = shiftSub n m blkM csSig.toFinset)
    (hSumW : (∑ j ∈ range n, c j) ≤ W)
    (hKperm : K.Perm (l5ExtKeysRaw false W P a (3 * m) (e1Layer cfgR3 n m k) c LA))
    (hKsort : K.Pairwise (· ≤ ·)) (hKnd : K.Nodup) :
    let w : Fin n → ℤ := fun i => (c i.val : ℤ)
    let e₁ := e1Layer cfgR3 n m k
    let j₂ := j2Layer cfgR3 m k
    let L := intervalLen P (l5LayerK m k)
    let s_sh := (P - (s + (a * ((2 * W) % P)) % P) % P) % P
    let allL := sideAllRecs false W Tgt P a s_sh L (3 * m) e₁ (blkM * m) m j₂ c LA csX csSig K
    let retL := l5RetLeft w P bp m k M₁ (a : ZMod P) (s : ZMod P)
    allL.Nodup ∧
    (∀ rec ∈ allL,
      decodeLRec n m blkM e₁ LA rec.2 ∈ retL ∧
      (rec.1 : ℤ) = l5LeftKey w (decodeLRec n m blkM e₁ LA rec.2) + 2 * (W : ℤ) ∧
      rec.2 / 2 ^ m / 2 ^ m / 2 ^ m < LA.length * 2 ^ e₁) ∧
    Set.InjOn (fun rec : ℕ × ℕ => decodeLRec n m blkM e₁ LA rec.2) allL.toFinset ∧
    (∀ rL ∈ retL, ∃ rec ∈ allL, decodeLRec n m blkM e₁ LA rec.2 = rL) ∧
    allL.length = retL.card := by
  intro w e₁ j₂ L s_sh allL retL
  set B := 2 ^ m
  have hB_pos : 0 < B := Nat.two_pow_pos m
  have hbm : blkM * m + m ≤ n := by nlinarith
  have hLP : L ≤ P := by
    unfold L intervalLen
    cases hK : l5LayerK m k with
    | zero => simp
    | succ k' =>
      refine Nat.div_le_of_le_mul ?_
      have : (k' + 1) * P = k' * P + P := by ring
      have : k' ≤ k' * P := Nat.le_mul_of_pos_right k' hP
      omega
  obtain ⟨hndAll, hmemAll⟩ := sideAllRecs_mem_and_nodup false W Tgt P a s_sh L (3 * m) e₁ (blkM * m) m j₂
    c LA csX csSig K hP hLP hndX hltX hndSig hltSig hKperm hKsort hKnd
  have hSigSpec := sigOut_spec m j₂ csSig hndSig hltSig
  have hSigBounds : ∀ sigW ∈ sigOut B j₂ csSig,
      let Sm := sigW / B; let Pm := sigW % B
      Sm < B ∧ Pm < B ∧
      (maskFin n (blkM * m) m Sm, maskFin n (blkM * m) m Pm) ∈ signedVecs (bp.M \ M₁) j₂ ∧
      sideNegSum c (blkM * m) m Sm Pm ≤ W := by
    intro sigW hsigW
    obtain ⟨S, Pset, hSsub, hScard, hPsub, rfl⟩ := (hSigSpec.2 sigW).mp hsigW
    have hS_rng : S ⊆ range m := fun x hx => mem_range.mpr (hltSig x (List.mem_toFinset.mp (hSsub hx)))
    have hP_rng : Pset ⊆ range m := hPsub.trans hS_rng
    have hSm_lt : ∑ x ∈ S, 2 ^ x < B := lt_of_le_of_lt (sum_le_sum_of_subset hS_rng) (sum_two_pow_lt m)
    have hPm_lt : ∑ x ∈ Pset, 2 ^ x < B := lt_of_le_of_lt (sum_le_sum_of_subset hP_rng) (sum_two_pow_lt m)
    have hdiv : ((∑ x ∈ S, 2 ^ x) * B + ∑ x ∈ Pset, 2 ^ x) / B = ∑ x ∈ S, 2 ^ x := by
      rw [mul_comm, Nat.mul_add_div hB_pos, Nat.div_eq_of_lt hPm_lt, add_zero]
    have hmod : ((∑ x ∈ S, 2 ^ x) * B + ∑ x ∈ Pset, 2 ^ x) % B = ∑ x ∈ Pset, 2 ^ x := by
      rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hPm_lt]
    refine ⟨by rw [hdiv]; exact hSm_lt, by rw [hmod]; exact hPm_lt, ?_, ?_⟩
    · rw [hdiv, hmod, maskFin_sum_nat_mask hblk hS_rng, maskFin_sum_nat_mask hblk hP_rng, hM2_eq]
      simp only [signedVecs, mem_map, mem_sigma, mem_powersetCard, mem_powerset]
      exact ⟨⟨shiftSub n m blkM S, shiftSub n m blkM Pset⟩,
        ⟨⟨shiftSub_mono hSsub, by rw [shiftSub_card hblk hS_rng, hScard]⟩, shiftSub_mono hPsub⟩, rfl⟩
    · unfold sideNegSum
      have hsub : ((range m).filter fun d => !(((∑ x ∈ S, 2 ^ x) * B + ∑ x ∈ Pset, 2 ^ x) % B).testBit d &&
          (((∑ x ∈ S, 2 ^ x) * B + ∑ x ∈ Pset, 2 ^ x) / B).testBit d).image (fun d => blkM * m + d) ⊆ range n := by
        intro x hx; obtain ⟨d, hd, rfl⟩ := mem_image.mp hx; have := mem_range.mp (mem_filter.mp hd).1
        exact mem_range.mpr (by omega)
      calc _ = ∑ x ∈ ((range m).filter _).image (fun d => blkM * m + d), c x := by
            rw [sum_image]; intro a _ b _ h; exact Nat.add_left_cancel h
        _ ≤ ∑ x ∈ range n, c x := sum_le_sum_of_subset hsub
        _ ≤ W := hSumW
  have hRec_props : ∀ rec ∈ allL,
      decodeLRec n m blkM e₁ LA rec.2 ∈ retL ∧
      (rec.1 : ℤ) = l5LeftKey w (decodeLRec n m blkM e₁ LA rec.2) + 2 * (W : ℤ) ∧
      rec.2 / B / B / B < LA.length * 2 ^ e₁ := by
    intro rec hrec
    obtain ⟨xPos, hxPos, sigW, hsigW, extIdx, hext, hhit, rfl⟩ := (hmemAll rec).mp hrec
    have hxM_lt := maskFin_sideXMask_lt csX hndX hltX xPos
    obtain ⟨hS_lt, hP_lt, hSP_mem, hNegLe⟩ := hSigBounds sigW hsigW
    have hu := unpack_dat4 hxM_lt hS_lt hP_lt (extIdx := extIdx)
    set uIdx := extIdx / 2 ^ e₁
    set b1M := extIdx % 2 ^ e₁
    have huIdx_lt : uIdx < LA.length := Nat.div_lt_of_lt_mul (by rwa [mul_comm] at hext)
    have hb1M_lt : b1M < 2 ^ e₁ := Nat.mod_lt _ (Nat.two_pow_pos e₁)
    have hdec_eq : decodeLRec n m blkM e₁ LA (((extIdx * B + sideXMask csX xPos) * B + sigW / B) * B + sigW % B) =
        ((LA.getD uIdx 0 : ℤ), maskFin n (3 * m) e₁ b1M, maskFin n (blkM * m) m (sideXMask csX xPos),
          (maskFin n (blkM * m) m (sigW / B), maskFin n (blkM * m) m (sigW % B))) := by
      unfold decodeLRec; dsimp only; rw [hu.1, hu.2.1, hu.2.2.1, hu.2.2.2]
    have hkey_eq : ((l5ExtValFn false W (3 * m) e₁ c LA extIdx + sideIntVal false W Tgt (blkM * m) m c csX xPos sigW : ℕ) : ℤ) =
        l5LeftKey w (decodeLRec n m blkM e₁ LA (((extIdx * B + sideXMask csX xPos) * B + sigW / B) * B + sigW % B)) + 2 * (W : ℤ) := by
      rw [hdec_eq]
      unfold l5LeftKey signedSum l5ExtValFn sideIntVal; dsimp only
      rw [maskFin_sum_c he1_le c, maskFin_sideXSum hblk c csX hndX hltX xPos,
          maskFin_sidePosSum hbm c, maskFin_sideNegSum hbm c]
      have hge : sideNegSum c (blkM * m) m (sigW / B) (sigW % B) ≤ 2 * W + sideXSum c (blkM * m) csX xPos + sidePosSum c (blkM * m) m (sigW % B) := by omega
      push_cast; rw [Nat.cast_sub hge]; push_cast; ring
    have hmem_recs : decodeLRec n m blkM e₁ LA (((extIdx * B + sideXMask csX xPos) * B + sigW / B) * B + sigW % B) ∈
        l5LeftRecs w bp m k M₁ := by
      rw [hdec_eq, l5LeftRecs, mem_product, mem_product, mem_product, mem_powerset, mem_powerset]
      refine ⟨(hLA_eq _).mpr ⟨LA[uIdx], List.getElem_mem huIdx_lt, by rw [List.getD_eq_getElem _ _ huIdx_lt]⟩,
        maskFin_subset_blockE1 n m e₁ b1M, ?_, hSP_mem⟩
      rw [maskFin_sideXMask_eq hblk csX hndX hltX xPos, hM1_eq]
      exact shiftSub_mono fun d hd => by
        obtain ⟨i, hi, rfl⟩ := mem_image.mp hd; have hi' := mem_range.mp (mem_filter.mp hi).1
        rw [List.getD_eq_getElem _ _ hi']; exact List.mem_toFinset.mpr (List.getElem_mem hi')
    have haff : affHit (a : ZMod P) (s : ZMod P) L
        ((l5LeftKey w (decodeLRec n m blkM e₁ LA (((extIdx * B + sideXMask csX xPos) * B + sigW / B) * B + sigW % B)) : ℤ) : ZMod P) := by
      rw [l5_shift_affHit_iff hP _ hkey_eq, l5_split_mod_eq]; exact hhit
    exact ⟨mem_filter.mpr ⟨hmem_recs, haff⟩, hkey_eq, by rw [hu.2.2.2]; exact hext⟩
  have hinj : Set.InjOn (fun rec : ℕ × ℕ => decodeLRec n m blkM e₁ LA rec.2) allL.toFinset := by
    intro r1 hr1 r2 hr2 hdec
    have hr1' := List.mem_toFinset.mp hr1; have hr2' := List.mem_toFinset.mp hr2
    have hk1 := (hRec_props r1 hr1').2.1; have hk2 := (hRec_props r2 hr2').2.1
    obtain ⟨x1, hx1, s1, hs1, e1', he1', _, hr1_eq⟩ := (hmemAll r1).mp hr1'
    obtain ⟨x2, hx2, s2, hs2, e2', he2', _, hr2_eq⟩ := (hmemAll r2).mp hr2'
    obtain ⟨hS1, hP1, _, _⟩ := hSigBounds s1 hs1; obtain ⟨hS2, hP2, _, _⟩ := hSigBounds s2 hs2
    have hxM1 := maskFin_sideXMask_lt csX hndX hltX x1; have hxM2 := maskFin_sideXMask_lt csX hndX hltX x2
    have hu1 := unpack_dat4 hxM1 hS1 hP1 (extIdx := e1'); have hu2 := unpack_dat4 hxM2 hS2 hP2 (extIdx := e2')
    have hd1 : r1.2 = ((e1' * B + sideXMask csX x1) * B + s1 / B) * B + s1 % B := congrArg Prod.snd hr1_eq
    have hd2 : r2.2 = ((e2' * B + sideXMask csX x2) * B + s2 / B) * B + s2 % B := congrArg Prod.snd hr2_eq
    unfold decodeLRec at hdec; dsimp only at hdec
    rw [hd1, hd2, hu1.1, hu1.2.1, hu1.2.2.1, hu1.2.2.2, hu2.1, hu2.2.1, hu2.2.2.1, hu2.2.2.2] at hdec
    simp only [Prod.mk.injEq] at hdec
    obtain ⟨huEq, hbEq, hxEq, hSEq, hPEq⟩ := hdec
    have hu1_lt : e1' / 2 ^ e₁ < LA.length := Nat.div_lt_of_lt_mul (by rwa [mul_comm] at he1')
    have hu2_lt : e2' / 2 ^ e₁ < LA.length := Nat.div_lt_of_lt_mul (by rwa [mul_comm] at he2')
    have huIdx_eq : e1' / 2 ^ e₁ = e2' / 2 ^ e₁ := by
      have : LA[e1' / 2 ^ e₁] = LA[e2' / 2 ^ e₁] := by
        rw [List.getD_eq_getElem _ _ hu1_lt, List.getD_eq_getElem _ _ hu2_lt] at huEq; exact_mod_cast huEq
      exact (List.Nodup.getElem_inj_iff hLA_nd).mp this
    have hb_eq : e1' % 2 ^ e₁ = e2' % 2 ^ e₁ :=
      maskFin_inj he1_le (Nat.mod_lt _ (Nat.two_pow_pos e₁)) (Nat.mod_lt _ (Nat.two_pow_pos e₁)) hbEq
    have he_eq : e1' = e2' := by
      rw [← Nat.div_add_mod e1' (2 ^ e₁), ← Nat.div_add_mod e2' (2 ^ e₁), huIdx_eq, hb_eq]
    have hxM_eq : sideXMask csX x1 = sideXMask csX x2 := maskFin_inj hbm hxM1 hxM2 hxEq
    have hSm_eq : s1 / B = s2 / B := maskFin_inj hbm hS1 hS2 hSEq
    have hPm_eq : s1 % B = s2 % B := maskFin_inj hbm hP1 hP2 hPEq
    have hdat_eq : r1.2 = r2.2 := by rw [hd1, hd2, he_eq, hxM_eq, hSm_eq, hPm_eq]
    have hfst_eq : r1.1 = r2.1 := by
      have : (r1.1 : ℤ) = (r2.1 : ℤ) := by
        rw [hk1, hk2]; congr 2; rw [hdat_eq]
      exact_mod_cast this
    exact Prod.ext hfst_eq hdat_eq
  have hsurj : ∀ rL ∈ retL, ∃ rec ∈ allL, decodeLRec n m blkM e₁ LA rec.2 = rL := by
    intro rL hrL
    rcases rL with ⟨uZ, b₁, x₁, ⟨S₂, P₂⟩⟩
    simp only [retL, l5RetLeft, mem_filter, l5LeftRecs, mem_product, mem_powerset] at hrL
    obtain ⟨⟨hu, hb1, hx1, hSP2⟩, haff⟩ := hrL
    obtain ⟨u, huLA, rfl⟩ := (hLA_eq uZ).mp hu
    obtain ⟨uIdx, huIdx, huEq⟩ := List.getElem_of_mem huLA
    -- Reconstruct `b1M`, `xPos`, `sigW`
    have hb1_bd : ∀ i ∈ b₁, 3 * m ≤ i.val ∧ i.val < 3 * m + e₁ := fun i hi => by
      have := hb1 hi; simp only [blockE1, mem_filter, mem_univ, true_and] at this; exact this
    set b1M := finMask (3 * m) b₁
    have hb1M_lt : b1M < 2 ^ e₁ := finMask_lt hb1_bd
    have hb1_dec : maskFin n (3 * m) e₁ b1M = b₁ := maskFin_finMask hb1_bd
    have hcsX_rng : csX.toFinset ⊆ range m := fun d hd => mem_range.mpr (hltX d (List.mem_toFinset.mp hd))
    rw [hM1_eq] at hx1
    set Sx : Finset ℕ := x₁.image fun i : Fin n => i.val - blkM * m
    obtain ⟨hSx_sub, _, hSx_eq⟩ := shiftSub_preimage hblk hcsX_rng hx1
    set xPos := ∑ i ∈ (range csX.length).filter (fun i => csX.getD i 0 ∈ Sx), 2 ^ i
    have hxPos_lt : xPos < 2 ^ csX.length := lt_of_le_of_lt (sum_le_sum_of_subset (filter_subset _ _)) (sum_two_pow_lt _)
    have hxMask_eq : maskFin n (blkM * m) m (sideXMask csX xPos) = x₁ := by
      rw [maskFin_sideXMask_eq hblk csX hndX hltX xPos, ← hSx_eq]
      congr 1; ext d
      simp only [mem_image, mem_filter, mem_range, xPos, l5_testBit_sum_two_pow, decide_eq_true_eq]
      constructor
      · rintro ⟨i, ⟨_, _, hiSx⟩, rfl⟩; exact mem_image.mp hiSx
      · intro hdSx
        have hdcsX : d ∈ csX := List.mem_toFinset.mp (hSx_sub (mem_image.mpr hdSx))
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hdcsX
        exact ⟨i, ⟨hi, hi, by rw [List.getD_eq_getElem _ _ hi]; exact mem_image.mpr hdSx⟩, List.getD_eq_getElem _ _ hi⟩
    simp only [signedVecs, mem_map, mem_sigma, mem_powersetCard, mem_powerset] at hSP2
    obtain ⟨⟨S2', P2'⟩, ⟨⟨hS2_sub, hS2_card⟩, hP2_sub⟩, hEqSP⟩ := hSP2
    dsimp only at hS2_sub hS2_card hP2_sub
    have hS2_eq' : S2' = S₂ := congrArg Prod.fst hEqSP
    have hP2_eq' : P2' = P₂ := congrArg Prod.snd hEqSP
    subst hS2_eq'; subst hP2_eq'
    have hcsSig_rng : csSig.toFinset ⊆ range m := fun d hd => mem_range.mpr (hltSig d (List.mem_toFinset.mp hd))
    rw [hM2_eq] at hS2_sub
    set S2n : Finset ℕ := S2'.image fun i : Fin n => i.val - blkM * m
    set P2n : Finset ℕ := P2'.image fun i : Fin n => i.val - blkM * m
    obtain ⟨hS2n_sub, hS2n_card, hS2n_eq⟩ := shiftSub_preimage hblk hcsSig_rng hS2_sub
    obtain ⟨hP2n_sub, _, hP2n_eq⟩ := shiftSub_preimage hblk hcsSig_rng (hP2_sub.trans hS2_sub)
    change S2n ⊆ csSig.toFinset at hS2n_sub
    change S2n.card = S2'.card at hS2n_card
    change shiftSub n m blkM S2n = S2' at hS2n_eq
    change P2n ⊆ csSig.toFinset at hP2n_sub
    change shiftSub n m blkM P2n = P2' at hP2n_eq
    have hP2_S2 : P2n ⊆ S2n := fun d hd => by
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hd; exact mem_image.mpr ⟨i, hP2_sub hi, rfl⟩
    set sigW := (∑ x ∈ S2n, 2 ^ x) * B + ∑ x ∈ P2n, 2 ^ x
    have hsigW_mem : sigW ∈ sigOut B j₂ csSig := (hSigSpec.2 sigW).mpr ⟨S2n, P2n, hS2n_sub, by omega, hP2_S2, rfl⟩
    have hS2m_lt : ∑ x ∈ S2n, 2 ^ x < B := lt_of_le_of_lt (sum_le_sum_of_subset (hS2n_sub.trans hcsSig_rng)) (sum_two_pow_lt m)
    have hP2m_lt : ∑ x ∈ P2n, 2 ^ x < B := lt_of_le_of_lt (sum_le_sum_of_subset (hP2n_sub.trans hcsSig_rng)) (sum_two_pow_lt m)
    have hsig_div : sigW / B = ∑ x ∈ S2n, 2 ^ x := by
      simp only [sigW]; rw [mul_comm _ B, Nat.mul_add_div hB_pos, Nat.div_eq_of_lt hP2m_lt, add_zero]
    have hsig_mod : sigW % B = ∑ x ∈ P2n, 2 ^ x := by
      simp only [sigW]; rw [mul_comm _ B, Nat.mul_add_mod, Nat.mod_eq_of_lt hP2m_lt]
    have hS2_dec : maskFin n (blkM * m) m (sigW / B) = S2' := by rw [hsig_div, maskFin_sum_nat_mask hblk (hS2n_sub.trans hcsSig_rng), hS2n_eq]
    have hP2_dec : maskFin n (blkM * m) m (sigW % B) = P2' := by rw [hsig_mod, maskFin_sum_nat_mask hblk (hP2n_sub.trans hcsSig_rng), hP2n_eq]
    set extIdx := uIdx * 2 ^ e₁ + b1M
    have hext_lt : extIdx < LA.length * 2 ^ e₁ := by
      have h1 : (uIdx + 1) * 2 ^ e₁ ≤ LA.length * 2 ^ e₁ := Nat.mul_le_mul_right _ huIdx
      have h2 : (uIdx + 1) * 2 ^ e₁ = uIdx * 2 ^ e₁ + 2 ^ e₁ := by ring
      omega
    have hext_div : extIdx / 2 ^ e₁ = uIdx := by
      simp only [extIdx]; rw [mul_comm _ (2 ^ e₁), Nat.mul_add_div (Nat.two_pow_pos e₁), Nat.div_eq_of_lt hb1M_lt, add_zero]
    have hext_mod : extIdx % 2 ^ e₁ = b1M := by
      simp only [extIdx]; rw [mul_comm _ (2 ^ e₁), Nat.mul_add_mod, Nat.mod_eq_of_lt hb1M_lt]
    set dat := ((extIdx * B + sideXMask csX xPos) * B + sigW / B) * B + sigW % B
    have hu4 := unpack_dat4 (B := B) (Sm := sigW / B) (Pm := sigW % B)
      (maskFin_sideXMask_lt csX hndX hltX xPos) (by rw [hsig_div]; exact hS2m_lt) (by rw [hsig_mod]; exact hP2m_lt) (extIdx := extIdx)
    have hdec_rL : decodeLRec n m blkM e₁ LA dat = ((u : ℤ), b₁, x₁, (S2', P2')) := by
      unfold decodeLRec; dsimp only [dat]
      rw [hu4.1, hu4.2.1, hu4.2.2.1, hu4.2.2.2, hext_div, hext_mod, List.getD_eq_getElem _ _ huIdx, huEq,
          hb1_dec, hxMask_eq, hS2_dec, hP2_dec]
    set keyOff := l5ExtValFn false W (3 * m) e₁ c LA extIdx + sideIntVal false W Tgt (blkM * m) m c csX xPos sigW
    have hNegLe := (hSigBounds sigW hsigW_mem).2.2.2
    have hkey_off : (keyOff : ℤ) = l5LeftKey w ((u : ℤ), b₁, x₁, (S2', P2')) + 2 * (W : ℤ) := by
      rw [← hdec_rL]; unfold keyOff l5LeftKey signedSum l5ExtValFn sideIntVal; dsimp only
      rw [hdec_rL, hext_div, hext_mod, List.getD_eq_getElem _ _ huIdx, huEq,
          ← hb1_dec, maskFin_sum_c he1_le c, ← hxMask_eq, maskFin_sideXSum hblk c csX hndX hltX xPos,
          ← hS2_dec, ← hP2_dec, maskFin_sidePosSum hbm c, maskFin_sideNegSum hbm c]
      have hge : sideNegSum c (blkM * m) m (sigW / B) (sigW % B) ≤
          2 * W + sideXSum c (blkM * m) csX xPos + sidePosSum c (blkM * m) m (sigW % B) := by omega
      push_cast; rw [Nat.cast_sub hge]; push_cast; ring
    have hhit : ((a * (l5ExtValFn false W (3 * m) e₁ c LA extIdx % P)) % P +
        (a * (sideIntVal false W Tgt (blkM * m) m c csX xPos sigW % P) + s_sh) % P) % P < L := by
      rw [← l5_split_mod_eq, ← l5_shift_affHit_iff hP _ hkey_off]; exact haff
    exact ⟨(keyOff, dat), (hmemAll (keyOff, dat)).mpr ⟨xPos, hxPos_lt, sigW, hsigW_mem, extIdx, hext_lt, hhit, rfl⟩, hdec_rL⟩
  have hcard : allL.length = retL.card := by
    rw [← List.toFinset_card_of_nodup hndAll]
    refine card_bij (fun rec _ => decodeLRec n m blkM e₁ LA rec.2) ?_ ?_ ?_
    · intro rec hrec; exact (hRec_props rec (List.mem_toFinset.mp hrec)).1
    · intro r1 h1 r2 h2 heq; exact hinj h1 h2 heq
    · intro rL hrL; obtain ⟨rec, hrec, heq⟩ := hsurj rL hrL; exact ⟨rec, List.mem_toFinset.mpr hrec, heq⟩
  exact ⟨hndAll, hRec_props, hinj, hsurj, hcard⟩

/-- **Right Exact Bijection Theorem**:
`sideAllRecs true ...` is duplicate-free and bijects via `decodeRRec` onto
`l5RetRight w P t bp m k M₁ (a : ZMod P) (s : ZMod P)`, preserving the shifted integer key
`(rec.1 : ℤ) = l5RightKey w Tgt (decodeRRec ... rec.2) + 2 * W` and exact cardinality! -/
theorem sideAllRecs_right_spec {n m blkM k W Tgt P a s : ℕ} [NeZero P]
    (c : ℕ → ℕ) (bp : BlockPart n) (M₁ : Finset (Fin n)) (LB csX csSig K : List ℕ)
    (hm3 : 3 * m ≤ n) (hblk : (blkM + 1) * m ≤ n) (hM_eq : bp.M = blockFin n m blkM)
    (he1_le : 3 * m + e1Layer cfgR3 n m k ≤ n)
    (hP : 0 < P) (ha : a < P) (hs : s < P)
    (hLB_nd : LB.Nodup) (hLB_eq : ∀ z : ℤ, z ∈ sumSet (fun i : Fin n => (c i.val : ℤ)) bp.B ↔ ∃ v ∈ LB, (v : ℤ) = z)
    (hndX : csX.Nodup) (hltX : ∀ d ∈ csX, d < m) (hM2_eq : bp.M \ M₁ = shiftSub n m blkM csX.toFinset)
    (hndSig : csSig.Nodup) (hltSig : ∀ d ∈ csSig, d < m) (hM1_eq : M₁ = shiftSub n m blkM csSig.toFinset)
    (hDisjXSig : ∀ d, d ∈ csX → d ∈ csSig → False)
    (hSumW : (∑ j ∈ range n, c j) ≤ W)
    (hRawLe : ∀ v < LB.length, ∀ bMask < 2 ^ (n - 3 * m - e1Layer cfgR3 n m k),
      LB.getD v 0 + blkMaskSum c (3 * m + e1Layer cfgR3 n m k) (n - 3 * m - e1Layer cfgR3 n m k) bMask ≤ W)
    (hKperm : K.Perm (l5ExtKeysRaw true W P a (3 * m + e1Layer cfgR3 n m k) (n - 3 * m - e1Layer cfgR3 n m k) c LB))
    (hKsort : K.Pairwise (· ≤ ·)) (hKnd : K.Nodup) :
    let w : Fin n → ℤ := fun i => (c i.val : ℤ)
    let e₁ := e1Layer cfgR3 n m k
    let e₂ := n - 3 * m - e₁
    let j₁ := j1Layer cfgR3 m k
    let L := intervalLen P (l5LayerK m k)
    let s_sh := (P - (s + (a * ((2 * W) % P)) % P) % P) % P
    let allR := sideAllRecs true W Tgt P a s_sh L (3 * m + e₁) e₂ (blkM * m) m j₁ c LB csX csSig K
    let retR := l5RetRight w P (Tgt : ℤ) bp m k M₁ (a : ZMod P) (s : ZMod P)
    allR.Nodup ∧
    (∀ rec ∈ allR,
      decodeRRec n m blkM e₁ LB rec.2 ∈ retR ∧
      (rec.1 : ℤ) = l5RightKey w (Tgt : ℤ) (decodeRRec n m blkM e₁ LB rec.2) + 2 * (W : ℤ) ∧
      rec.2 / 2 ^ m / 2 ^ m / 2 ^ m < LB.length * 2 ^ e₂) ∧
    Set.InjOn (fun rec : ℕ × ℕ => decodeRRec n m blkM e₁ LB rec.2) allR.toFinset ∧
    (∀ rR ∈ retR, ∃ rec ∈ allR, decodeRRec n m blkM e₁ LB rec.2 = rR) ∧
    allR.length = retR.card := by
  intro w e₁ e₂ j₁ L s_sh allR retR
  set B := 2 ^ m
  have hB_pos : 0 < B := Nat.two_pow_pos m
  have hbm : blkM * m + m ≤ n := by nlinarith
  have he2_bd : 3 * m + e₁ + e₂ ≤ n := by omega
  have hLP : L ≤ P := by
    unfold L intervalLen
    cases hK : l5LayerK m k with
    | zero => simp
    | succ k' =>
      refine Nat.div_le_of_le_mul ?_
      have : (k' + 1) * P = k' * P + P := by ring
      have : k' ≤ k' * P := Nat.le_mul_of_pos_right k' hP
      omega
  obtain ⟨hndAll, hmemAll⟩ := sideAllRecs_mem_and_nodup true W Tgt P a s_sh L (3 * m + e₁) e₂ (blkM * m) m j₁
    c LB csX csSig K hP hLP hndX hltX hndSig hltSig hKperm hKsort hKnd
  have hSigSpec := sigOut_spec m j₁ csSig hndSig hltSig
  have hSigBounds : ∀ sigW ∈ sigOut B j₁ csSig,
      let Sm := sigW / B; let Pm := sigW % B
      Sm < B ∧ Pm < B ∧
      (maskFin n (blkM * m) m Sm, maskFin n (blkM * m) m Pm) ∈ signedVecs M₁ j₁ ∧
      ∀ xPos, sideXSum c (blkM * m) csX xPos + sidePosSum c (blkM * m) m Pm ≤ W := by
    intro sigW hsigW
    obtain ⟨S, Pset, hSsub, hScard, hPsub, rfl⟩ := (hSigSpec.2 sigW).mp hsigW
    have hS_rng : S ⊆ range m := fun x hx => mem_range.mpr (hltSig x (List.mem_toFinset.mp (hSsub hx)))
    have hP_rng : Pset ⊆ range m := hPsub.trans hS_rng
    have hSm_lt : ∑ x ∈ S, 2 ^ x < B := lt_of_le_of_lt (sum_le_sum_of_subset hS_rng) (sum_two_pow_lt m)
    have hPm_lt : ∑ x ∈ Pset, 2 ^ x < B := lt_of_le_of_lt (sum_le_sum_of_subset hP_rng) (sum_two_pow_lt m)
    have hdiv : ((∑ x ∈ S, 2 ^ x) * B + ∑ x ∈ Pset, 2 ^ x) / B = ∑ x ∈ S, 2 ^ x := by
      rw [mul_comm, Nat.mul_add_div hB_pos, Nat.div_eq_of_lt hPm_lt, add_zero]
    have hmod : ((∑ x ∈ S, 2 ^ x) * B + ∑ x ∈ Pset, 2 ^ x) % B = ∑ x ∈ Pset, 2 ^ x := by
      rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hPm_lt]
    refine ⟨by rw [hdiv]; exact hSm_lt, by rw [hmod]; exact hPm_lt, ?_, ?_⟩
    · rw [hdiv, hmod, maskFin_sum_nat_mask hblk hS_rng, maskFin_sum_nat_mask hblk hP_rng, hM1_eq]
      simp only [signedVecs, mem_map, mem_sigma, mem_powersetCard, mem_powerset]
      exact ⟨⟨shiftSub n m blkM S, shiftSub n m blkM Pset⟩,
        ⟨⟨shiftSub_mono hSsub, by rw [shiftSub_card hblk hS_rng, hScard]⟩, shiftSub_mono hPsub⟩, rfl⟩
    · intro xPos; rw [hmod]
      have hX_img : sideXSum c (blkM * m) csX xPos =
          ∑ x ∈ ((range csX.length).filter fun d => xPos.testBit d).image (fun d => blkM * m + csX.getD d 0), c x := by
        unfold sideXSum; rw [sum_image]
        intro a ha b hb h
        have ha' := mem_range.mp (mem_filter.mp ha).1; have hb' := mem_range.mp (mem_filter.mp hb).1
        have h' := Nat.add_left_cancel h; rw [List.getD_eq_getElem _ _ ha', List.getD_eq_getElem _ _ hb'] at h'
        exact (List.Nodup.getElem_inj_iff hndX).mp h'
      have hP_img : sidePosSum c (blkM * m) m (∑ x ∈ Pset, 2 ^ x) =
          ∑ x ∈ ((range m).filter fun d => (∑ x ∈ Pset, 2 ^ x).testBit d).image (fun d => blkM * m + d), c x := by
        unfold sidePosSum; rw [sum_image]; intro a _ b _ h; exact Nat.add_left_cancel h
      rw [hX_img, hP_img, ← sum_union]
      · refine le_trans (sum_le_sum_of_subset ?_) hSumW
        refine union_subset ?_ ?_
        · intro x hx; obtain ⟨d, hd, rfl⟩ := mem_image.mp hx
          have hd' := mem_range.mp (mem_filter.mp hd).1
          rw [List.getD_eq_getElem _ _ hd']; have := hltX _ (List.getElem_mem hd'); exact mem_range.mpr (by omega)
        · intro x hx; obtain ⟨d, hd, rfl⟩ := mem_image.mp hx
          have := mem_range.mp (mem_filter.mp hd).1; exact mem_range.mpr (by omega)
      · rw [disjoint_left]; intro x hx1 hx2
        obtain ⟨d1, hd1, rfl⟩ := mem_image.mp hx1; obtain ⟨d2, hd2, heq⟩ := mem_image.mp hx2
        have hd1' := mem_range.mp (mem_filter.mp hd1).1
        have hd2_tb : (∑ x ∈ Pset, 2 ^ x).testBit d2 = true := (mem_filter.mp hd2).2
        rw [l5_testBit_sum_two_pow] at hd2_tb
        have hdeq : d2 = csX[d1] := by have := Nat.add_left_cancel heq; rw [List.getD_eq_getElem _ _ hd1'] at this; exact this
        have hd2_P : csX[d1] ∈ Pset := hdeq ▸ of_decide_eq_true hd2_tb
        exact hDisjXSig csX[d1] (List.getElem_mem hd1') (List.mem_toFinset.mp (hSsub (hPsub hd2_P)))
  have hRec_props : ∀ rec ∈ allR,
      decodeRRec n m blkM e₁ LB rec.2 ∈ retR ∧
      (rec.1 : ℤ) = l5RightKey w (Tgt : ℤ) (decodeRRec n m blkM e₁ LB rec.2) + 2 * (W : ℤ) ∧
      rec.2 / B / B / B < LB.length * 2 ^ e₂ := by
    intro rec hrec
    obtain ⟨xPos, hxPos, sigW, hsigW, extIdx, hext, hhit, rfl⟩ := (hmemAll rec).mp hrec
    have hxM_lt := maskFin_sideXMask_lt csX hndX hltX xPos
    obtain ⟨hS_lt, hP_lt, hSP_mem, hXPosLe⟩ := hSigBounds sigW hsigW
    have hu := unpack_dat4 hxM_lt hS_lt hP_lt (extIdx := extIdx)
    set vIdx := extIdx / 2 ^ e₂
    set b2M := extIdx % 2 ^ e₂
    have hvIdx_lt : vIdx < LB.length := Nat.div_lt_of_lt_mul (by rwa [mul_comm] at hext)
    have hb2M_lt : b2M < 2 ^ e₂ := Nat.mod_lt _ (Nat.two_pow_pos e₂)
    have hdec_eq : decodeRRec n m blkM e₁ LB (((extIdx * B + sideXMask csX xPos) * B + sigW / B) * B + sigW % B) =
        ((LB.getD vIdx 0 : ℤ), maskFin n (3 * m + e₁) e₂ b2M, maskFin n (blkM * m) m (sideXMask csX xPos),
          (maskFin n (blkM * m) m (sigW / B), maskFin n (blkM * m) m (sigW % B))) := by
      unfold decodeRRec; dsimp only; rw [hu.1, hu.2.1, hu.2.2.1, hu.2.2.2]
    have hkey_eq : ((l5ExtValFn true W (3 * m + e₁) e₂ c LB extIdx + sideIntVal true W Tgt (blkM * m) m c csX xPos sigW : ℕ) : ℤ) =
        l5RightKey w (Tgt : ℤ) (decodeRRec n m blkM e₁ LB (((extIdx * B + sideXMask csX xPos) * B + sigW / B) * B + sigW % B)) + 2 * (W : ℤ) := by
      rw [hdec_eq]
      unfold l5RightKey signedSum l5ExtValFn sideIntVal; simp only [↓reduceIte]
      rw [maskFin_sum_c he2_bd c, maskFin_sideXSum hblk c csX hndX hltX xPos,
          maskFin_sidePosSum hbm c, maskFin_sideNegSum hbm c]
      have hraw := hRawLe vIdx hvIdx_lt b2M hb2M_lt
      have hxp := hXPosLe xPos
      have hge : sideXSum c (blkM * m) csX xPos + sidePosSum c (blkM * m) m (sigW % B) ≤
          Tgt + W + sideNegSum c (blkM * m) m (sigW / B) (sigW % B) := by omega
      push_cast; rw [Nat.cast_sub hraw, Nat.cast_sub hge]; push_cast
      change ((W : ℤ) - ((LB.getD vIdx 0 : ℤ) + (blkMaskSum c (3 * m + e₁) e₂ b2M : ℤ)) +
        ((Tgt : ℤ) + (W : ℤ) + (sideNegSum c (blkM * m) m (sigW / B) (sigW % B) : ℤ) -
          ((sideXSum c (blkM * m) csX xPos : ℤ) + (sidePosSum c (blkM * m) m (sigW % B) : ℤ)))) =
        (Tgt : ℤ) - (LB.getD vIdx 0 : ℤ) - (blkMaskSum c (3 * m + e₁) e₂ b2M : ℤ) -
          (sideXSum c (blkM * m) csX xPos : ℤ) -
          ((sidePosSum c (blkM * m) m (sigW % B) : ℤ) - (sideNegSum c (blkM * m) m (sigW / B) (sigW % B) : ℤ)) +
          2 * (W : ℤ)
      ring
    have hmem_recs : decodeRRec n m blkM e₁ LB (((extIdx * B + sideXMask csX xPos) * B + sigW / B) * B + sigW % B) ∈
        l5RightRecs w bp m k M₁ := by
      rw [hdec_eq, l5RightRecs, mem_product, mem_product, mem_product, mem_powerset, mem_powerset]
      refine ⟨(hLB_eq _).mpr ⟨LB[vIdx], List.getElem_mem hvIdx_lt, by rw [List.getD_eq_getElem _ _ hvIdx_lt]⟩,
        maskFin_subset_blockE2 n m e₁ b2M, ?_, hSP_mem⟩
      rw [maskFin_sideXMask_eq hblk csX hndX hltX xPos, hM2_eq]
      exact shiftSub_mono fun d hd => by
        obtain ⟨i, hi, rfl⟩ := mem_image.mp hd; have hi' := mem_range.mp (mem_filter.mp hi).1
        rw [List.getD_eq_getElem _ _ hi']; exact List.mem_toFinset.mpr (List.getElem_mem hi')
    have haff : affHit (a : ZMod P) (s : ZMod P) L
        ((l5RightKey w (Tgt : ℤ) (decodeRRec n m blkM e₁ LB (((extIdx * B + sideXMask csX xPos) * B + sigW / B) * B + sigW % B)) : ℤ) : ZMod P) := by
      rw [l5_shift_affHit_iff hP _ hkey_eq, l5_split_mod_eq]; exact hhit
    exact ⟨mem_filter.mpr ⟨hmem_recs, haff⟩, hkey_eq, by rw [hu.2.2.2]; exact hext⟩
  have hinj : Set.InjOn (fun rec : ℕ × ℕ => decodeRRec n m blkM e₁ LB rec.2) allR.toFinset := by
    intro r1 hr1 r2 hr2 hdec
    have hr1' := List.mem_toFinset.mp hr1; have hr2' := List.mem_toFinset.mp hr2
    have hk1 := (hRec_props r1 hr1').2.1; have hk2 := (hRec_props r2 hr2').2.1
    obtain ⟨x1, hx1, s1, hs1, e1', he1', _, hr1_eq⟩ := (hmemAll r1).mp hr1'
    obtain ⟨x2, hx2, s2, hs2, e2', he2', _, hr2_eq⟩ := (hmemAll r2).mp hr2'
    obtain ⟨hS1, hP1, _, _⟩ := hSigBounds s1 hs1; obtain ⟨hS2, hP2, _, _⟩ := hSigBounds s2 hs2
    have hxM1 := maskFin_sideXMask_lt csX hndX hltX x1; have hxM2 := maskFin_sideXMask_lt csX hndX hltX x2
    have hu1 := unpack_dat4 hxM1 hS1 hP1 (extIdx := e1'); have hu2 := unpack_dat4 hxM2 hS2 hP2 (extIdx := e2')
    have hd1 : r1.2 = ((e1' * B + sideXMask csX x1) * B + s1 / B) * B + s1 % B := congrArg Prod.snd hr1_eq
    have hd2 : r2.2 = ((e2' * B + sideXMask csX x2) * B + s2 / B) * B + s2 % B := congrArg Prod.snd hr2_eq
    unfold decodeRRec at hdec; dsimp only at hdec
    rw [hd1, hd2, hu1.1, hu1.2.1, hu1.2.2.1, hu1.2.2.2, hu2.1, hu2.2.1, hu2.2.2.1, hu2.2.2.2] at hdec
    simp only [Prod.mk.injEq] at hdec
    obtain ⟨hvEq, hbEq, hxEq, hSEq, hPEq⟩ := hdec
    have hv1_lt : e1' / 2 ^ e₂ < LB.length := Nat.div_lt_of_lt_mul (by rwa [mul_comm] at he1')
    have hv2_lt : e2' / 2 ^ e₂ < LB.length := Nat.div_lt_of_lt_mul (by rwa [mul_comm] at he2')
    have hvIdx_eq : e1' / 2 ^ e₂ = e2' / 2 ^ e₂ := by
      have : LB[e1' / 2 ^ e₂] = LB[e2' / 2 ^ e₂] := by
        rw [List.getD_eq_getElem _ _ hv1_lt, List.getD_eq_getElem _ _ hv2_lt] at hvEq; exact_mod_cast hvEq
      exact (List.Nodup.getElem_inj_iff hLB_nd).mp this
    have hb_eq : e1' % 2 ^ e₂ = e2' % 2 ^ e₂ :=
      maskFin_inj he2_bd (Nat.mod_lt _ (Nat.two_pow_pos e₂)) (Nat.mod_lt _ (Nat.two_pow_pos e₂)) hbEq
    have he_eq : e1' = e2' := by
      rw [← Nat.div_add_mod e1' (2 ^ e₂), ← Nat.div_add_mod e2' (2 ^ e₂), hvIdx_eq, hb_eq]
    have hxM_eq : sideXMask csX x1 = sideXMask csX x2 := maskFin_inj hbm hxM1 hxM2 hxEq
    have hSm_eq : s1 / B = s2 / B := maskFin_inj hbm hS1 hS2 hSEq
    have hPm_eq : s1 % B = s2 % B := maskFin_inj hbm hP1 hP2 hPEq
    have hdat_eq : r1.2 = r2.2 := by rw [hd1, hd2, he_eq, hxM_eq, hSm_eq, hPm_eq]
    have hfst_eq : r1.1 = r2.1 := by
      have : (r1.1 : ℤ) = (r2.1 : ℤ) := by rw [hk1, hk2]; congr 2; rw [hdat_eq]
      exact_mod_cast this
    exact Prod.ext hfst_eq hdat_eq
  have hsurj : ∀ rR ∈ retR, ∃ rec ∈ allR, decodeRRec n m blkM e₁ LB rec.2 = rR := by
    intro rR hrR
    rcases rR with ⟨vZ, b₂, x₂, ⟨S₁, P₁⟩⟩
    simp only [retR, l5RetRight, mem_filter, l5RightRecs, mem_product, mem_powerset] at hrR
    obtain ⟨⟨hv, hb2, hx2, hSP1⟩, haff⟩ := hrR
    obtain ⟨v, hvLB, rfl⟩ := (hLB_eq vZ).mp hv
    obtain ⟨vIdx, hvIdx, hvEq⟩ := List.getElem_of_mem hvLB
    have hb2_bd : ∀ i ∈ b₂, 3 * m + e₁ ≤ i.val ∧ i.val < 3 * m + e₁ + e₂ := fun i hi => by
      have := hb2 hi; simp only [blockE2, mem_filter, mem_univ, true_and] at this; exact ⟨this, by have := i.isLt; omega⟩
    set b2M := finMask (3 * m + e₁) b₂
    have hb2M_lt : b2M < 2 ^ e₂ := finMask_lt hb2_bd
    have hb2_dec : maskFin n (3 * m + e₁) e₂ b2M = b₂ := maskFin_finMask hb2_bd
    have hcsX_rng : csX.toFinset ⊆ range m := fun d hd => mem_range.mpr (hltX d (List.mem_toFinset.mp hd))
    rw [hM2_eq] at hx2
    set Sx : Finset ℕ := x₂.image fun i : Fin n => i.val - blkM * m
    obtain ⟨hSx_sub, _, hSx_eq⟩ := shiftSub_preimage hblk hcsX_rng hx2
    set xPos := ∑ i ∈ (range csX.length).filter (fun i => csX.getD i 0 ∈ Sx), 2 ^ i
    have hxPos_lt : xPos < 2 ^ csX.length := lt_of_le_of_lt (sum_le_sum_of_subset (filter_subset _ _)) (sum_two_pow_lt _)
    have hxMask_eq : maskFin n (blkM * m) m (sideXMask csX xPos) = x₂ := by
      rw [maskFin_sideXMask_eq hblk csX hndX hltX xPos, ← hSx_eq]
      congr 1; ext d
      simp only [mem_image, mem_filter, mem_range, xPos, l5_testBit_sum_two_pow, decide_eq_true_eq]
      constructor
      · rintro ⟨i, ⟨_, _, hiSx⟩, rfl⟩; exact mem_image.mp hiSx
      · intro hdSx
        have hdcsX : d ∈ csX := List.mem_toFinset.mp (hSx_sub (mem_image.mpr hdSx))
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hdcsX
        exact ⟨i, ⟨hi, hi, by rw [List.getD_eq_getElem _ _ hi]; exact mem_image.mpr hdSx⟩, List.getD_eq_getElem _ _ hi⟩
    simp only [signedVecs, mem_map, mem_sigma, mem_powersetCard, mem_powerset] at hSP1
    obtain ⟨⟨S1', P1'⟩, ⟨⟨hS1_sub, hS1_card⟩, hP1_sub⟩, hEqSP⟩ := hSP1
    dsimp only at hS1_sub hS1_card hP1_sub
    have hS1_eq' : S1' = S₁ := congrArg Prod.fst hEqSP
    have hP1_eq' : P1' = P₁ := congrArg Prod.snd hEqSP
    subst hS1_eq'; subst hP1_eq'
    have hcsSig_rng : csSig.toFinset ⊆ range m := fun d hd => mem_range.mpr (hltSig d (List.mem_toFinset.mp hd))
    rw [hM1_eq] at hS1_sub
    set S1n : Finset ℕ := S1'.image fun i : Fin n => i.val - blkM * m
    set P1n : Finset ℕ := P1'.image fun i : Fin n => i.val - blkM * m
    obtain ⟨hS1n_sub, hS1n_card, hS1n_eq⟩ := shiftSub_preimage hblk hcsSig_rng hS1_sub
    obtain ⟨hP1n_sub, _, hP1n_eq⟩ := shiftSub_preimage hblk hcsSig_rng (hP1_sub.trans hS1_sub)
    change S1n ⊆ csSig.toFinset at hS1n_sub
    change S1n.card = S1'.card at hS1n_card
    change shiftSub n m blkM S1n = S1' at hS1n_eq
    change P1n ⊆ csSig.toFinset at hP1n_sub
    change shiftSub n m blkM P1n = P1' at hP1n_eq
    have hP1_S1 : P1n ⊆ S1n := fun d hd => by
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hd; exact mem_image.mpr ⟨i, hP1_sub hi, rfl⟩
    set sigW := (∑ x ∈ S1n, 2 ^ x) * B + ∑ x ∈ P1n, 2 ^ x
    have hsigW_mem : sigW ∈ sigOut B j₁ csSig := (hSigSpec.2 sigW).mpr ⟨S1n, P1n, hS1n_sub, by omega, hP1_S1, rfl⟩
    have hS1m_lt : ∑ x ∈ S1n, 2 ^ x < B := lt_of_le_of_lt (sum_le_sum_of_subset (hS1n_sub.trans hcsSig_rng)) (sum_two_pow_lt m)
    have hP1m_lt : ∑ x ∈ P1n, 2 ^ x < B := lt_of_le_of_lt (sum_le_sum_of_subset (hP1n_sub.trans hcsSig_rng)) (sum_two_pow_lt m)
    have hsig_div : sigW / B = ∑ x ∈ S1n, 2 ^ x := by
      simp only [sigW]; rw [mul_comm _ B, Nat.mul_add_div hB_pos, Nat.div_eq_of_lt hP1m_lt, add_zero]
    have hsig_mod : sigW % B = ∑ x ∈ P1n, 2 ^ x := by
      simp only [sigW]; rw [mul_comm _ B, Nat.mul_add_mod, Nat.mod_eq_of_lt hP1m_lt]
    have hS1_dec : maskFin n (blkM * m) m (sigW / B) = S1' := by rw [hsig_div, maskFin_sum_nat_mask hblk (hS1n_sub.trans hcsSig_rng), hS1n_eq]
    have hP1_dec : maskFin n (blkM * m) m (sigW % B) = P1' := by rw [hsig_mod, maskFin_sum_nat_mask hblk (hP1n_sub.trans hcsSig_rng), hP1n_eq]
    set extIdx := vIdx * 2 ^ e₂ + b2M
    have hext_lt : extIdx < LB.length * 2 ^ e₂ := by
      have h1 : (vIdx + 1) * 2 ^ e₂ ≤ LB.length * 2 ^ e₂ := Nat.mul_le_mul_right _ hvIdx
      have h2 : (vIdx + 1) * 2 ^ e₂ = vIdx * 2 ^ e₂ + 2 ^ e₂ := by ring
      omega
    have hext_div : extIdx / 2 ^ e₂ = vIdx := by
      simp only [extIdx]; rw [mul_comm _ (2 ^ e₂), Nat.mul_add_div (Nat.two_pow_pos e₂), Nat.div_eq_of_lt hb2M_lt, add_zero]
    have hext_mod : extIdx % 2 ^ e₂ = b2M := by
      simp only [extIdx]; rw [mul_comm _ (2 ^ e₂), Nat.mul_add_mod, Nat.mod_eq_of_lt hb2M_lt]
    set dat := ((extIdx * B + sideXMask csX xPos) * B + sigW / B) * B + sigW % B
    have hu4 := unpack_dat4 (B := B) (Sm := sigW / B) (Pm := sigW % B)
      (maskFin_sideXMask_lt csX hndX hltX xPos) (by rw [hsig_div]; exact hS1m_lt) (by rw [hsig_mod]; exact hP1m_lt) (extIdx := extIdx)
    have hdec_rR : decodeRRec n m blkM e₁ LB dat = ((v : ℤ), b₂, x₂, (S1', P1')) := by
      unfold decodeRRec; dsimp only [dat]
      rw [hu4.1, hu4.2.1, hu4.2.2.1, hu4.2.2.2, hext_div, hext_mod, List.getD_eq_getElem _ _ hvIdx, hvEq,
          hb2_dec, hxMask_eq, hS1_dec, hP1_dec]
    set keyOff := l5ExtValFn true W (3 * m + e₁) e₂ c LB extIdx + sideIntVal true W Tgt (blkM * m) m c csX xPos sigW
    have hxp := (hSigBounds sigW hsigW_mem).2.2.2 xPos
    have hraw := hRawLe vIdx hvIdx b2M hb2M_lt
    have hkey_off : (keyOff : ℤ) = l5RightKey w (Tgt : ℤ) ((v : ℤ), b₂, x₂, (S1', P1')) + 2 * (W : ℤ) := by
      rw [← hdec_rR]; unfold keyOff l5RightKey signedSum l5ExtValFn sideIntVal; simp only [↓reduceIte]
      rw [hdec_rR, hext_div, hext_mod, List.getD_eq_getElem _ _ hvIdx, hvEq,
          ← hb2_dec, maskFin_sum_c he2_bd c, ← hxMask_eq, maskFin_sideXSum hblk c csX hndX hltX xPos,
          ← hS1_dec, ← hP1_dec, maskFin_sidePosSum hbm c, maskFin_sideNegSum hbm c]
      have hge : sideXSum c (blkM * m) csX xPos + sidePosSum c (blkM * m) m (sigW % B) ≤
          Tgt + W + sideNegSum c (blkM * m) m (sigW / B) (sigW % B) := by omega
      push_cast; rw [Nat.cast_sub (by rwa [List.getD_eq_getElem _ _ hvIdx, hvEq] at hraw), Nat.cast_sub hge]; push_cast
      change ((W : ℤ) - ((v : ℤ) + (blkMaskSum c (3 * m + e₁) e₂ b2M : ℤ)) +
        ((Tgt : ℤ) + (W : ℤ) + (sideNegSum c (blkM * m) m (sigW / B) (sigW % B) : ℤ) -
          ((sideXSum c (blkM * m) csX xPos : ℤ) + (sidePosSum c (blkM * m) m (sigW % B) : ℤ)))) =
        (Tgt : ℤ) - (v : ℤ) - (blkMaskSum c (3 * m + e₁) e₂ b2M : ℤ) -
          (sideXSum c (blkM * m) csX xPos : ℤ) -
          ((sidePosSum c (blkM * m) m (sigW % B) : ℤ) - (sideNegSum c (blkM * m) m (sigW / B) (sigW % B) : ℤ)) +
          2 * (W : ℤ)
      ring
    have hhit : ((a * (l5ExtValFn true W (3 * m + e₁) e₂ c LB extIdx % P)) % P +
        (a * (sideIntVal true W Tgt (blkM * m) m c csX xPos sigW % P) + s_sh) % P) % P < L := by
      rw [← l5_split_mod_eq, ← l5_shift_affHit_iff hP _ hkey_off]; exact haff
    exact ⟨(keyOff, dat), (hmemAll (keyOff, dat)).mpr ⟨xPos, hxPos_lt, sigW, hsigW_mem, extIdx, hext_lt, hhit, rfl⟩, hdec_rR⟩
  have hcard : allR.length = retR.card := by
    rw [← List.toFinset_card_of_nodup hndAll]
    refine card_bij (fun rec _ => decodeRRec n m blkM e₁ LB rec.2) ?_ ?_ ?_
    · intro rec hrec; exact (hRec_props rec (List.mem_toFinset.mp hrec)).1
    · intro r1 h1 r2 h2 heq; exact hinj h1 h2 heq
    · intro rR hrR; obtain ⟨rec, hrec, heq⟩ := hsurj rR hrR; exact ⟨rec, List.mem_toFinset.mpr hrec, heq⟩
  exact ⟨hndAll, hRec_props, hinj, hsurj, hcard⟩

/-! ## 4. Bitwise `binAddOK` / `binAddSet` & Disjoint Mask Union for `HL/Liu5Join.lean` -/

/-- Exact bitwise characterization of `binAddOK` on bitmasks when `Pm ⊆ Sm` (bitwise). -/
theorem binAddOK_maskFin_iff {n base m xM Sm Pm : ℕ} (hbm : base + m ≤ n)
    (hx : xM < 2 ^ m) (hS : Sm < 2 ^ m) (hP : Pm < 2 ^ m)
    (hPS : ∀ d, Pm.testBit d = true → Sm.testBit d = true) :
    binAddOK (maskFin n base m xM) (maskFin n base m Sm, maskFin n base m Pm) ↔
      (xM &&& Pm) = 0 ∧ ((Sm ^^^ Pm) &&& xM) = (Sm ^^^ Pm) := by
  have hlt_pow : ∀ v < 2 ^ m, ∀ d ≥ m, v.testBit d = false := fun v hv d hd =>
    Nat.testBit_lt_two_pow (lt_of_lt_of_le hv (Nat.pow_le_pow_right (by norm_num) hd))
  unfold binAddOK
  constructor
  · rintro ⟨hdisj, hsub⟩
    constructor
    · apply Nat.eq_of_testBit_eq; intro d
      rw [Nat.testBit_and, Nat.zero_testBit]
      by_cases hd : d < m
      · cases hx_b : xM.testBit d <;> cases hp_b : Pm.testBit d <;> try rfl
        exfalso
        have h1 : (⟨base + d, by omega⟩ : Fin n) ∈ maskFin n base m xM :=
          mem_maskFin.mpr ⟨by dsimp only; omega, by dsimp only; omega, by dsimp only; rwa [Nat.add_sub_cancel_left]⟩
        have h2 : (⟨base + d, by omega⟩ : Fin n) ∈ maskFin n base m Pm :=
          mem_maskFin.mpr ⟨by dsimp only; omega, by dsimp only; omega, by dsimp only; rwa [Nat.add_sub_cancel_left]⟩
        exact disjoint_left.mp hdisj h1 h2
      · rw [hlt_pow xM hx d (by omega)]; rfl
    · apply Nat.eq_of_testBit_eq; intro d
      rw [Nat.testBit_and, Nat.testBit_xor]
      by_cases hd : d < m
      · cases hs_b : Sm.testBit d <;> cases hp_b : Pm.testBit d
        · rfl
        · exfalso; exact Bool.noConfusion (hs_b.symm.trans (hPS d hp_b))
        · simp only [Bool.bne_false, Bool.true_and]
          have hmem : (⟨base + d, by omega⟩ : Fin n) ∈ maskFin n base m Sm \ maskFin n base m Pm := by
            rw [mem_sdiff, mem_maskFin, mem_maskFin]; dsimp only; rw [Nat.add_sub_cancel_left]
            exact ⟨⟨by omega, by omega, hs_b⟩, fun h => Bool.noConfusion (hp_b.symm.trans h.2.2)⟩
          have hx_m := mem_maskFin.mp (hsub hmem)
          rw [Nat.add_sub_cancel_left] at hx_m; exact hx_m.2.2
        · rfl
      · rw [hlt_pow Sm hS d (by omega), hlt_pow Pm hP d (by omega)]; rfl
  · rintro ⟨hand0, hneg⟩
    constructor
    · rw [disjoint_left]; intro i hi1 hi2
      rw [mem_maskFin] at hi1 hi2
      have htb := congrArg (fun v => v.testBit (i.val - base)) hand0
      rw [Nat.testBit_and, Nat.zero_testBit, hi1.2.2, hi2.2.2] at htb
      exact Bool.noConfusion htb
    · intro i hi
      rw [mem_sdiff, mem_maskFin, mem_maskFin] at hi
      rw [mem_maskFin]
      refine ⟨hi.1.1, hi.1.2.1, ?_⟩
      have hp_f : Pm.testBit (i.val - base) = false := by
        cases hp : Pm.testBit (i.val - base)
        · rfl
        · exact absurd ⟨hi.1.1, hi.1.2.1, hp⟩ hi.2
      have htb := congrArg (fun v => v.testBit (i.val - base)) hneg
      rw [Nat.testBit_and, Nat.testBit_xor, hi.1.2.2, hp_f] at htb
      simpa using htb

private theorem nat_add_eq_or_of_and_zero : ∀ a b : ℕ, (a &&& b) = 0 → a + b = (a ||| b) := by
  intro a
  induction a using Nat.strong_induction_on with
  | h a ih =>
    intro b hab
    by_cases ha0 : a = 0
    · subst ha0; simp
    · have hlt : a / 2 < a := Nat.div_lt_self (Nat.pos_of_ne_zero ha0) (by norm_num)
      have hdiv_and : ((a / 2) &&& (b / 2)) = 0 := by
        apply Nat.eq_of_testBit_eq; intro d
        have := congrArg (fun v => v.testBit (d + 1)) hab
        simpa [Nat.testBit_and, Nat.testBit_div_two] using this
      have hih := ih (a / 2) hlt (b / 2) hdiv_and
      have h0 := congrArg (fun v => v.testBit 0) hab
      rw [Nat.testBit_and, Nat.zero_testBit, Nat.testBit_zero, Nat.testBit_zero] at h0
      have hmod0 : a % 2 + b % 2 = (a ||| b) % 2 ∧ (a ||| b) / 2 = (a / 2 ||| b / 2) := by
        have hor0 := Nat.testBit_or a b 0
        rw [Nat.testBit_zero, Nat.testBit_zero, Nat.testBit_zero] at hor0
        have hord : (a ||| b) / 2 = (a / 2 ||| b / 2) := by
          apply Nat.eq_of_testBit_eq; intro d
          simp [Nat.testBit_div_two, Nat.testBit_or]
        refine ⟨?_, hord⟩
        rcases Nat.mod_two_eq_zero_or_one a with ha | ha <;>
          rcases Nat.mod_two_eq_zero_or_one b with hb | hb <;>
          rcases Nat.mod_two_eq_zero_or_one (a ||| b) with hab' | hab' <;>
          (rw [ha, hb] at h0; rw [ha, hb, hab'] at hor0; first | omega | (simp at h0 hor0))
      have hda := Nat.div_add_mod a 2
      have hdb := Nat.div_add_mod b 2
      have hdab := Nat.div_add_mod (a ||| b) 2
      omega

/-- Exact bitwise subtraction & `binAddSet` identity for `l5JoinC`:
when `Pm ⊆ Sm` (bitwise) and `binAddOK`:
1. `Pm ≤ Sm` and `Sm - Pm = Sm ^^^ Pm`,
2. `Sm - Pm ≤ xM ||| Pm`,
3. `(xM ||| Pm) - (Sm - Pm) < 2 ^ m`,
4. `binAddSet (maskFin xM) (maskFin Sm, maskFin Pm) = maskFin ((xM ||| Pm) - (Sm - Pm))`. -/
theorem binAddSet_maskFin_eq {n base m xM Sm Pm : ℕ} (_hbm : base + m ≤ n)
    (hx : xM < 2 ^ m) (_hS : Sm < 2 ^ m) (hP : Pm < 2 ^ m)
    (hPS : ∀ d, Pm.testBit d = true → Sm.testBit d = true)
    (_hand0 : (xM &&& Pm) = 0) (hneg : ((Sm ^^^ Pm) &&& xM) = (Sm ^^^ Pm)) :
    Pm ≤ Sm ∧ Sm - Pm = Sm ^^^ Pm ∧ (Sm - Pm) ≤ (xM ||| Pm) ∧
    (xM ||| Pm) - (Sm - Pm) < 2 ^ m ∧
    binAddSet (maskFin n base m xM) (maskFin n base m Sm, maskFin n base m Pm) =
      maskFin n base m ((xM ||| Pm) - (Sm - Pm)) := by
  have hPS_sub : (Sm ^^^ Pm) &&& Pm = 0 := by
    apply Nat.eq_of_testBit_eq; intro d
    rw [Nat.testBit_and, Nat.testBit_xor, Nat.zero_testBit]
    cases hs : Sm.testBit d <;> cases hp : Pm.testBit d <;> try rfl
    exact absurd (hs.symm.trans (hPS d hp)) Bool.noConfusion
  have hSm_eq : (Sm ^^^ Pm) + Pm = Sm := by
    rw [nat_add_eq_or_of_and_zero _ _ hPS_sub]
    apply Nat.eq_of_testBit_eq; intro d
    rw [Nat.testBit_or, Nat.testBit_xor]
    cases hs : Sm.testBit d <;> cases hp : Pm.testBit d <;> try rfl
    exact absurd (hs.symm.trans (hPS d hp)) Bool.noConfusion
  have hPm_le_Sm : Pm ≤ Sm := by omega
  have hSub_eq : Sm - Pm = Sm ^^^ Pm := by omega
  set N := Sm ^^^ Pm
  set Z := (xM ||| Pm) ^^^ N
  have hN_and_Z : (N &&& Z) = 0 := by
    apply Nat.eq_of_testBit_eq; intro d
    have hnx := congrArg (fun v => v.testBit d) hneg
    simp only [N, Z, Nat.testBit_and, Nat.testBit_xor, Nat.testBit_or, Nat.zero_testBit] at hnx ⊢
    cases hs : Sm.testBit d <;> cases hp : Pm.testBit d <;> cases hx' : xM.testBit d <;> simp_all
  have hNZ_eq : N + Z = (xM ||| Pm) := by
    rw [nat_add_eq_or_of_and_zero _ _ hN_and_Z]
    apply Nat.eq_of_testBit_eq; intro d
    have hnx := congrArg (fun v => v.testBit d) hneg
    simp only [N, Z, Nat.testBit_and, Nat.testBit_xor, Nat.testBit_or] at hnx ⊢
    cases hs : Sm.testBit d <;> cases hp : Pm.testBit d <;> cases hx' : xM.testBit d <;> simp_all
  have hN_le : N ≤ (xM ||| Pm) := by omega
  have hZ_eq : (xM ||| Pm) - N = Z := by omega
  have hZ_lt : Z < 2 ^ m := by
    have h1 : (xM ||| Pm) < 2 ^ m := Nat.or_lt_two_pow hx hP
    omega
  refine ⟨hPm_le_Sm, hSub_eq, by rwa [hSub_eq], by rwa [hSub_eq, hZ_eq], ?_⟩
  rw [hSub_eq, hZ_eq]
  ext i
  rw [binAddSet, mem_sdiff, mem_union, mem_sdiff, mem_maskFin, mem_maskFin, mem_maskFin, mem_maskFin]
  constructor
  · rintro ⟨(⟨hlo, hhi, hx_b⟩ | ⟨hlo, hhi, hp_b⟩), hnot⟩
    · refine ⟨hlo, hhi, ?_⟩
      have hN_f : N.testBit (i.val - base) = false := by
        rw [Nat.testBit_xor]
        cases hs_b : Sm.testBit (i.val - base) <;> cases hp_b : Pm.testBit (i.val - base)
        · rfl
        · exact absurd (hs_b.symm.trans (hPS _ hp_b)) Bool.noConfusion
        · exfalso; exact hnot ⟨⟨hlo, hhi, hs_b⟩, fun h => Bool.noConfusion (hp_b.symm.trans h.2.2)⟩
        · rfl
      rw [Nat.testBit_xor, Nat.testBit_or, hx_b, hN_f]; rfl
    · refine ⟨hlo, hhi, ?_⟩
      have hs_b := hPS _ hp_b
      have hN_f : N.testBit (i.val - base) = false := by rw [Nat.testBit_xor, hs_b, hp_b]; rfl
      rw [Nat.testBit_xor, Nat.testBit_or, hp_b, hN_f]; simp
  · rintro ⟨hlo, hhi, hz_b⟩
    rw [Nat.testBit_xor, Nat.testBit_or] at hz_b
    have hN_tb := congrArg (fun v => v.testBit (i.val - base)) hneg; rw [Nat.testBit_and] at hN_tb
    cases hx_b : xM.testBit (i.val - base) <;> cases hp_b : Pm.testBit (i.val - base) <;>
      cases hs_b : Sm.testBit (i.val - base)
    · simp [N, Nat.testBit_xor, hx_b, hp_b, hs_b] at hz_b
    · simp [N, Nat.testBit_xor, hx_b, hp_b, hs_b] at hN_tb
    · exact absurd (hs_b.symm.trans (hPS _ hp_b)) Bool.noConfusion
    · exact ⟨Or.inr ⟨hlo, hhi, rfl⟩, fun h => h.2 ⟨hlo, hhi, rfl⟩⟩
    · exact ⟨Or.inl ⟨hlo, hhi, rfl⟩, fun h => Bool.noConfusion h.1.2.2⟩
    · simp [N, Nat.testBit_xor, hx_b, hp_b, hs_b] at hz_b
    · exact absurd (hs_b.symm.trans (hPS _ hp_b)) Bool.noConfusion
    · exact ⟨Or.inl ⟨hlo, hhi, rfl⟩, fun h => h.2 ⟨hlo, hhi, rfl⟩⟩

/-- Disjoint union of two bitmasks in `[base, base + m)` equals `maskFin (z1 + z2)` and `z1 + z2 < 2^m`. -/
theorem maskFin_union_disj {n base m z1 z2 : ℕ} (hbm : base + m ≤ n)
    (hz1 : z1 < 2 ^ m) (hz2 : z2 < 2 ^ m)
    (hdisj : Disjoint (maskFin n base m z1) (maskFin n base m z2)) :
    z1 + z2 < 2 ^ m ∧ maskFin n base m z1 ∪ maskFin n base m z2 = maskFin n base m (z1 + z2) := by
  have hand : (z1 &&& z2) = 0 := by
    apply Nat.eq_of_testBit_eq; intro d
    rw [Nat.testBit_and, Nat.zero_testBit]
    by_cases hd : d < m
    · cases h1 : z1.testBit d <;> cases h2 : z2.testBit d <;> try rfl
      exfalso
      have hm1 : (⟨base + d, by omega⟩ : Fin n) ∈ maskFin n base m z1 :=
        mem_maskFin.mpr ⟨by dsimp only; omega, by dsimp only; omega, by dsimp only; rw [Nat.add_sub_cancel_left]; exact h1⟩
      have hm2 : (⟨base + d, by omega⟩ : Fin n) ∈ maskFin n base m z2 :=
        mem_maskFin.mpr ⟨by dsimp only; omega, by dsimp only; omega, by dsimp only; rw [Nat.add_sub_cancel_left]; exact h2⟩
      exact disjoint_left.mp hdisj hm1 hm2
    · rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hz1 (Nat.pow_le_pow_right (by norm_num) (by omega)))]; rfl
  have hadd : z1 + z2 = (z1 ||| z2) := nat_add_eq_or_of_and_zero z1 z2 hand
  refine ⟨by rw [hadd]; exact Nat.or_lt_two_pow hz1 hz2, ?_⟩
  rw [hadd]
  ext i
  rw [mem_union, mem_maskFin, mem_maskFin, mem_maskFin, Nat.testBit_or, Bool.or_eq_true]
  tauto

/-- Concatenation of `b₁ ⊆ blockE1` (`e₁` bits) and `b₂ ⊆ blockE2` (`e₂` bits) equals `b1M + b2M * 2^e₁`. -/
theorem maskFin_concat_E {n m e₁ b1M b2M : ℕ} (he1 : 3 * m + e₁ ≤ n)
    (hb1 : b1M < 2 ^ e₁) (hb2 : b2M < 2 ^ (n - 3 * m - e₁)) :
    b1M + b2M * 2 ^ e₁ < 2 ^ (n - 3 * m) ∧
    maskFin n (3 * m) e₁ b1M ∪ maskFin n (3 * m + e₁) (n - 3 * m - e₁) b2M =
      maskFin n (3 * m) (n - 3 * m) (b1M + b2M * 2 ^ e₁) := by
  have hsum_e : e₁ + (n - 3 * m - e₁) = n - 3 * m := by omega
  have hlt : b1M + b2M * 2 ^ e₁ < 2 ^ (n - 3 * m) := by
    have h1 : (b2M + 1) * 2 ^ e₁ ≤ 2 ^ (n - 3 * m - e₁) * 2 ^ e₁ := Nat.mul_le_mul_right _ hb2
    have h2 : 2 ^ (n - 3 * m - e₁) * 2 ^ e₁ = 2 ^ (n - 3 * m) := by rw [← pow_add, show n - 3 * m - e₁ + e₁ = n - 3 * m by omega]
    have h3 : (b2M + 1) * 2 ^ e₁ = b2M * 2 ^ e₁ + 2 ^ e₁ := by ring
    omega
  refine ⟨hlt, ?_⟩
  ext i
  rw [mem_union, mem_maskFin, mem_maskFin, mem_maskFin]
  have htb : ∀ d, (b1M + b2M * 2 ^ e₁).testBit d =
      if d < e₁ then b1M.testBit d else b2M.testBit (d - e₁) := by
    intro d
    rw [show b1M + b2M * 2 ^ e₁ = b1M ||| (b2M <<< e₁) by
      rw [Nat.shiftLeft_eq]
      refine nat_add_eq_or_of_and_zero b1M (b2M * 2 ^ e₁) ?_
      apply Nat.eq_of_testBit_eq; intro j
      rw [Nat.testBit_and, Nat.zero_testBit, ← Nat.shiftLeft_eq, Nat.testBit_shiftLeft]
      by_cases hj : e₁ ≤ j
      · rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hb1 (Nat.pow_le_pow_right (by norm_num) hj))]; rfl
      · simp [hj]]
    rw [Nat.testBit_or, Nat.testBit_shiftLeft]
    by_cases hd : d < e₁
    · simp [hd, show ¬ (e₁ ≤ d) by omega]
    · have hge : e₁ ≤ d := by omega
      rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hb1 (Nat.pow_le_pow_right (by norm_num) hge))]
      simp [hd, hge]
  constructor
  · rintro (⟨hlo, hhi, h1⟩ | ⟨hlo, hhi, h2⟩)
    · refine ⟨hlo, by omega, ?_⟩
      rw [htb, if_pos (by omega)]; exact h1
    · refine ⟨by omega, by omega, ?_⟩
      rw [htb, if_neg (by omega), show i.val - 3 * m - e₁ = i.val - (3 * m + e₁) by omega]; exact h2
  · rintro ⟨hlo, hhi, htb_eq⟩
    rw [htb] at htb_eq
    by_cases hd : i.val - 3 * m < e₁
    · rw [if_pos hd] at htb_eq; exact Or.inl ⟨hlo, by omega, htb_eq⟩
    · rw [if_neg hd] at htb_eq
      exact Or.inr ⟨by omega, by omega, by rwa [show i.val - (3 * m + e₁) = i.val - 3 * m - e₁ by omega]⟩

end SS.Fast.Impl.HL

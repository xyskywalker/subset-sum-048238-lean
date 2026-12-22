import Submission.Fast.HL.Liu5Draw

/-!
# Liu §5 Word-RAM Signed-Vector Generator & Coordinate Split (`HL/Liu5Signed.lean`)

1. `l5SplitMC`: splits `m`-bit mask `l5M1` into sorted coordinate arrays `aL5M1[0..m₁)` and
   `aL5M2[0..m₂)` (`0..m-1`), cost `O(m)`.
2. `l5SignedC aCoords`: given `len` (`l5U`) distinct coordinates in `aCoords[0..len)` (`< m`) and
   target Hamming weight `j` (`l5V`), generates the EXACT duplicate-free list of packed `(S_mask, P_mask)`
   words `S_mask * 2^m + P_mask` in `aL5Sig0[0..l5SigN)` for all `(S, P) ∈ signedVecs`, in
   `O(len * ∑_{r ≤ j} C(len, r) * 2^r)` steps using ping-pong buffers `aL5Sig0 / aL5Sig1`.
-/

open Finset SS.Fast SS.Fast.Liu5

namespace SS.Fast.Impl.HL

/-! ## 1. Split `m`-Bit Mask `l5M1` into Coordinate Lists `aL5M1` and `aL5M2` -/

/-- Split `0..m-1` by `testBit l5M1 j` into `aL5M1[0..l5X)` and `aL5M2[0..l5Y)`. -/
def l5SplitMC : Cm :=
  .seq (.asg l5X (.k 0))
  (.seq (.asg l5Y (.k 0))
  (.seq (.asg l5V (.r l5M1))
  (.rep l5I l5m
    (.seq (.ite (.k 0) (.bin .and (.r l5V) (.k 1))
            (.seq (.sto aL5M1 (.r l5X) (.r l5I)) (.asg l5X (.bin .add (.r l5X) (.k 1))))
            (.seq (.sto aL5M2 (.r l5Y) (.r l5I)) (.asg l5Y (.bin .add (.r l5Y) (.k 1)))))
          (.asg l5V (.bin .shr (.r l5V) (.k 1)))))))

theorem l5SplitMC_wfB : wfcB 2300 l5SplitMC = true := by decide +kernel

/-- Pure list mirror of `l5SplitMC`. -/
def splitCoords (m mask : ℕ) (b : Bool) : List ℕ :=
  (List.range m).filter fun j => mask.testBit j == b

theorem splitCoords_nodup (m mask : ℕ) (b : Bool) : (splitCoords m mask b).Nodup :=
  List.Nodup.filter _ List.nodup_range

theorem mem_splitCoords {m mask : ℕ} {b : Bool} {j : ℕ} :
    j ∈ splitCoords m mask b ↔ j < m ∧ mask.testBit j = b := by
  simp [splitCoords]

/-! ## 2. Ping-Pong Signed-Vector Generator `l5SignedC` -/

/-- One expansion step of `l5SignedC` on coordinate `coord = aCoords[l5I]` (`bit = 2^coord` in `l5D`,
`Z = 2^(2*m)` in `l5Z`, `j` in `l5V`, `2^m` in `l5PowM`). -/
def l5SigInner : Cm :=
  .seq (.asg l5E (.ld aL5Sig0 (.r l5J)))
  (.seq (.asg l5G (.bin .div (.r l5E) (.r l5Z)))
  (.seq (.sto aL5Sig1 (.r l5SigNxt) (.r l5E))
  (.seq (.asg l5SigNxt (.bin .add (.r l5SigNxt) (.k 1)))
        (.ite (.r l5G) (.r l5V)
          (.seq (.asg l5H (.bin .add (.bin .add (.r l5E) (.r l5Z)) (.bin .mul (.r l5D) (.r l5PowM))))
          (.seq (.sto aL5Sig1 (.r l5SigNxt) (.r l5H))
          (.seq (.asg l5SigNxt (.bin .add (.r l5SigNxt) (.k 1)))
          (.seq (.sto aL5Sig1 (.r l5SigNxt) (.bin .add (.r l5H) (.r l5D)))
                (.asg l5SigNxt (.bin .add (.r l5SigNxt) (.k 1)))))))
          .skip))))

/-- Generate all `(S, P)` with `S ⊆ aCoords[0..l5U)`, `|S| = l5V`, `P ⊆ S` as packed words
`S_mask * 2^m + P_mask` in `aL5Sig0[0..l5SigN)`. -/
def l5SignedC (aCoords : ℕ) : Cm :=
  .seq (.asg l5Z (.bin .mul (.r l5PowM) (.r l5PowM)))
  (.seq (.sto aL5Sig0 (.k 0) (.k 0))
  (.seq (.asg l5SigN (.k 1))
  (.seq (.rep l5I l5U
    (.seq (.asg l5D (.bin .shl (.k 1) (.ld aCoords (.r l5I))))
    (.seq (.asg l5SigNxt (.k 0))
    (.seq (.rep l5J l5SigN l5SigInner)
    (.seq (.rep l5J l5SigNxt (.sto aL5Sig0 (.r l5J) (.ld aL5Sig1 (.r l5J))))
          (.asg l5SigN (.r l5SigNxt)))))))
  -- Filter entries with `cnt = entry / Z == j`, stripping `cnt` via `% Z`
  (.seq (.asg l5SigNxt (.k 0))
  (.seq (.rep l5J l5SigN
    (.seq (.asg l5E (.ld aL5Sig0 (.r l5J)))
    (.seq (.asg l5G (.bin .div (.r l5E) (.r l5Z)))
          (.ite (.r l5G) (.r l5V) .skip
            (.ite (.r l5V) (.r l5G) .skip
              (.seq (.sto aL5Sig1 (.r l5SigNxt) (.bin .rem (.r l5E) (.r l5Z)))
                    (.asg l5SigNxt (.bin .add (.r l5SigNxt) (.k 1)))))))))
  (.seq (.rep l5J l5SigNxt (.sto aL5Sig0 (.r l5J) (.ld aL5Sig1 (.r l5J))))
        (.asg l5SigN (.r l5SigNxt))))))))

theorem l5SignedC_wfB_M1 : wfcB 2300 (l5SignedC aL5M1) = true := by decide +kernel
theorem l5SignedC_wfB_M2 : wfcB 2300 (l5SignedC aL5M2) = true := by decide +kernel

/-! ## 3. Pure Mirror & Combinatorial Bijection with `signedVecs` -/

/-- Pure mirror of one ping-pong step in `l5SignedC`. -/
def sigStep (B j coord : ℕ) (L : List ℕ) : List ℕ :=
  let Z := B * B
  let bit := 2 ^ coord
  L.flatMap fun e =>
    if e / Z < j then [e, e + Z + bit * B, e + Z + bit * B + bit] else [e]

/-- Pure mirror of the ping-pong loop over coordinate list `cs`. -/
def sigBuild (B j : ℕ) : List ℕ → List ℕ
  | [] => [0]
  | c :: cs => sigStep B j c (sigBuild B j cs)

/-- Pure mirror of the final exact-weight-`j` output list of `l5SignedC` (reverse-order fold). -/
def sigFold (B j : ℕ) (cs : List ℕ) : List ℕ :=
  cs.foldl (fun L c => sigStep B j c L) [0]

def sigOut (B j : ℕ) (cs : List ℕ) : List ℕ :=
  let Z := B * B
  (sigFold B j cs).filterMap fun e => if e / Z = j then some (e % Z) else none

/-- Encode a pair `(S, P)` of subsets of `range m` into `|S| * 2^(2m) + mask(S) * 2^m + mask(P)`. -/
def packSig (m : ℕ) (S P : Finset ℕ) : ℕ :=
  S.card * (2 ^ m * 2 ^ m) + (∑ x ∈ S, 2 ^ x) * 2 ^ m + (∑ x ∈ P, 2 ^ x)

theorem packSig_div_mod {m : ℕ} {S P : Finset ℕ} (hS : S ⊆ range m) (hP : P ⊆ S) :
    let B := 2 ^ m
    let Z := B * B
    packSig m S P / Z = S.card ∧
    (packSig m S P % Z) / B = ∑ x ∈ S, 2 ^ x ∧
    (packSig m S P % Z) % B = ∑ x ∈ P, 2 ^ x := by
  intro B Z
  have hB : 0 < B := Nat.two_pow_pos m
  have hZ : 0 < Z := Nat.mul_pos hB hB
  have hSm : ∑ x ∈ S, 2 ^ x < B := lt_of_le_of_lt (sum_le_sum_of_subset hS) (sum_two_pow_lt m)
  have hPm : ∑ x ∈ P, 2 ^ x < B := lt_of_le_of_lt (sum_le_sum_of_subset (hP.trans hS)) (sum_two_pow_lt m)
  have hSP_lt : (∑ x ∈ S, 2 ^ x) * B + ∑ x ∈ P, 2 ^ x < Z := by
    have : (∑ x ∈ S, 2 ^ x) * B + B ≤ B * B := by
      have h1 : (∑ x ∈ S, 2 ^ x) + 1 ≤ B := hSm
      calc _ = ((∑ x ∈ S, 2 ^ x) + 1) * B := by ring
        _ ≤ B * B := Nat.mul_le_mul_right B h1
    omega
  unfold packSig
  have h1 : (S.card * Z + (∑ x ∈ S, 2 ^ x) * B + ∑ x ∈ P, 2 ^ x) =
      ((∑ x ∈ S, 2 ^ x) * B + ∑ x ∈ P, 2 ^ x) + Z * S.card := by ring
  rw [h1, Nat.add_mul_div_left _ _ hZ, Nat.div_eq_of_lt hSP_lt, zero_add,
      Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hSP_lt]
  have h2 : (∑ x ∈ S, 2 ^ x) * B + ∑ x ∈ P, 2 ^ x = (∑ x ∈ P, 2 ^ x) + B * (∑ x ∈ S, 2 ^ x) := by ring
  rw [h2, Nat.add_mul_div_left _ _ hB, Nat.div_eq_of_lt hPm, zero_add,
      Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hPm]
  exact ⟨rfl, rfl, rfl⟩

/-- Exact characterization of `sigFold (2^m) j cs`: duplicate-free list of `packSig m S P` for all
`S ⊆ cs.toFinset`, `S.card ≤ j`, `P ⊆ S`! -/
theorem sigFold_spec (m j : ℕ) : ∀ (cs : List ℕ), cs.Nodup → (∀ c ∈ cs, c < m) →
    (sigFold (2 ^ m) j cs).Nodup ∧
    (∀ e, e ∈ sigFold (2 ^ m) j cs ↔
      ∃ S P : Finset ℕ, S ⊆ cs.toFinset ∧ S.card ≤ j ∧ P ⊆ S ∧ e = packSig m S P) := by
  intro cs hnd hlt
  induction cs using List.reverseRecOn with
  | nil =>
    refine ⟨by simp [sigFold], fun e => ?_⟩
    simp only [sigFold, List.foldl_nil, List.mem_singleton, List.toFinset_nil, subset_empty]
    constructor
    · rintro rfl; exact ⟨∅, ∅, rfl, Nat.zero_le _, empty_subset _, by simp [packSig]⟩
    · rintro ⟨S, P, rfl, _, hP, rfl⟩; simp only [subset_empty] at hP; subst hP; simp [packSig]
  | append_singleton cs c ih =>
    have hnd_cs : cs.Nodup := List.Nodup.of_append_left hnd
    have hc_not : c ∉ cs := fun h => by
      rw [List.nodup_append] at hnd; exact hnd.2.2 c h c (by simp) rfl
    have hc_lt : c < m := hlt c (by simp)
    have hlt_cs : ∀ x ∈ cs, x < m := fun x hx => hlt x (List.mem_append_left _ hx)
    obtain ⟨ih_nd, ih_mem⟩ := ih hnd_cs hlt_cs
    have hfold : sigFold (2 ^ m) j (cs ++ [c]) = sigStep (2 ^ m) j c (sigFold (2 ^ m) j cs) := by
      simp [sigFold]
    rw [hfold]
    set B := 2 ^ m
    set Z := B * B
    have hpack_sub : ∀ {S P : Finset ℕ}, S ⊆ cs.toFinset → P ⊆ S → S ⊆ range m := fun hS _ x hx =>
      mem_range.mpr (hlt_cs x (List.mem_toFinset.mp (hS hx)))
    have hstep_ins : ∀ {S P : Finset ℕ}, S ⊆ cs.toFinset → P ⊆ S →
        c ∉ S ∧
        packSig m S P + Z + 2 ^ c * B = packSig m (insert c S) P ∧
        packSig m S P + Z + 2 ^ c * B + 2 ^ c = packSig m (insert c S) (insert c P) := by
      intro S P hS hP
      have hcS : c ∉ S := fun h => hc_not (List.mem_toFinset.mp (hS h))
      have hcP : c ∉ P := fun h => hcS (hP h)
      refine ⟨hcS, ?_, ?_⟩
      · unfold packSig; rw [card_insert_of_notMem hcS, sum_insert hcS]; ring
      · unfold packSig; rw [card_insert_of_notMem hcS, sum_insert hcS, sum_insert hcP]; ring
    have hpack_inj : ∀ {S1 P1 S2 P2 : Finset ℕ}, S1 ⊆ range m → P1 ⊆ S1 → S2 ⊆ range m → P2 ⊆ S2 →
        packSig m S1 P1 = packSig m S2 P2 → S1 = S2 ∧ P1 = P2 := by
      intro S1 P1 S2 P2 hS1 hP1 hS2 hP2 heq
      have d1 := packSig_div_mod hS1 hP1
      have d2 := packSig_div_mod hS2 hP2
      have hSm : ∑ x ∈ S1, 2 ^ x = ∑ x ∈ S2, 2 ^ x := by rw [← d1.2.1, ← d2.2.1, heq]
      have hPm : ∑ x ∈ P1, 2 ^ x = ∑ x ∈ P2, 2 ^ x := by rw [← d1.2.2, ← d2.2.2, heq]
      have hEqS : ∀ {A B : Finset ℕ}, ∑ x ∈ A, 2 ^ x = ∑ x ∈ B, 2 ^ x → A = B := fun {A B} h => by
        ext x; have := congrArg (fun k => k.testBit x) h
        simpa [l5_testBit_sum_two_pow] using this
      exact ⟨hEqS hSm, hEqS hPm⟩
    constructor
    · -- `Nodup` of `sigStep`
      unfold sigStep
      rw [List.nodup_flatMap]
      constructor
      · intro e he
        obtain ⟨S, P, hS, _, hP, rfl⟩ := (ih_mem e).mp he
        obtain ⟨hcS, he1, he2⟩ := hstep_ins hS hP
        split_ifs
        · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, not_false_eq_true, or_false,
            List.nodup_nil, and_true]
          have hZ0 : 0 < B * B := Nat.mul_pos (Nat.two_pow_pos m) (Nat.two_pow_pos m)
          have h2c : 0 < 2 ^ c := Nat.two_pow_pos c
          have h0 : 0 ≤ 2 ^ c * B := Nat.zero_le _
          refine ⟨?_, ?_⟩ <;> omega
        · simp
      · refine ih_nd.imp_of_mem (fun {e1 e2} he1 he2 hne => ?_)
        -- Use pairwise disjointness on distinct elements of `sigFold`
        obtain ⟨S1, P1, hS1, _, hP1, rfl⟩ := (ih_mem e1).mp he1
        obtain ⟨S2, P2, hS2, _, hP2, rfl⟩ := (ih_mem e2).mp he2
        obtain ⟨hc1, ha1, hb1⟩ := hstep_ins hS1 hP1
        obtain ⟨hc2, ha2, hb2⟩ := hstep_ins hS2 hP2
        have hsub1 := hpack_sub hS1 hP1; have hsub2 := hpack_sub hS2 hP2
        have hi1 : insert c S1 ⊆ range m := insert_subset (mem_range.mpr hc_lt) hsub1
        have hi2 : insert c S2 ⊆ range m := insert_subset (mem_range.mpr hc_lt) hsub2
        have hdisj_list : ∀ {L1 L2 : List ℕ}, (∀ x ∈ L1, ∀ y ∈ L2, x ≠ y) → List.Disjoint L1 L2 :=
          fun h x hx1 hx2 => h x hx1 x hx2 rfl
        apply hdisj_list; intro x hx y hy hxy
        have hmem1 : (x = packSig m S1 P1) ∨ (x = packSig m (insert c S1) P1) ∨ (x = packSig m (insert c S1) (insert c P1)) := by
          dsimp only at hx
          split_ifs at hx <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          · rcases hx with rfl | rfl | rfl
            · exact Or.inl rfl
            · exact Or.inr (Or.inl ha1)
            · exact Or.inr (Or.inr hb1)
          · exact Or.inl hx
        have hmem2 : (y = packSig m S2 P2) ∨ (y = packSig m (insert c S2) P2) ∨ (y = packSig m (insert c S2) (insert c P2)) := by
          dsimp only at hy
          split_ifs at hy <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
          · rcases hy with rfl | rfl | rfl
            · exact Or.inl rfl
            · exact Or.inr (Or.inl ha2)
            · exact Or.inr (Or.inr hb2)
          · exact Or.inl hy
        subst hxy
        have hneq_SP : S1 ≠ S2 ∨ P1 ≠ P2 := by
          by_contra hall; push Not at hall; exact hne (by rw [hall.1, hall.2])
        rcases hmem1 with rfl | rfl | rfl <;> rcases hmem2 with h | h | h
        · obtain ⟨hS, hP⟩ := hpack_inj hsub1 hP1 hsub2 hP2 h; exact hneq_SP.elim (· hS) (· hP)
        · obtain ⟨hS, _⟩ := hpack_inj hsub1 hP1 hi2 (hP2.trans (subset_insert _ _)) h
          exact hc1 (hS ▸ mem_insert_self c S2)
        · obtain ⟨hS, _⟩ := hpack_inj hsub1 hP1 hi2 (insert_subset_insert c hP2) h
          exact hc1 (hS ▸ mem_insert_self c S2)
        · obtain ⟨hS, _⟩ := hpack_inj hi1 (hP1.trans (subset_insert _ _)) hsub2 hP2 h
          exact hc2 (hS ▸ mem_insert_self c S1)
        · obtain ⟨hS, hP⟩ := hpack_inj hi1 (hP1.trans (subset_insert _ _)) hi2 (hP2.trans (subset_insert _ _)) h
          have hS' : S1 = S2 := by
            have := congrArg (fun T => T.erase c) hS
            rwa [erase_insert hc1, erase_insert hc2] at this
          exact hneq_SP.elim (· hS') (· hP)
        · obtain ⟨_, hP⟩ := hpack_inj hi1 (hP1.trans (subset_insert _ _)) hi2 (insert_subset_insert c hP2) h
          exact hc1 (hP1 (hP ▸ mem_insert_self c P2))
        · obtain ⟨hS, _⟩ := hpack_inj hi1 (insert_subset_insert c hP1) hsub2 hP2 h
          exact hc2 (hS ▸ mem_insert_self c S1)
        · obtain ⟨_, hP⟩ := hpack_inj hi1 (insert_subset_insert c hP1) hi2 (hP2.trans (subset_insert _ _)) h
          exact hc2 (hP2 (hP ▸ mem_insert_self c P1))
        · obtain ⟨hS, hP⟩ := hpack_inj hi1 (insert_subset_insert c hP1) hi2 (insert_subset_insert c hP2) h
          have hS' : S1 = S2 := by
            have := congrArg (fun T => T.erase c) hS; rwa [erase_insert hc1, erase_insert hc2] at this
          have hP' : P1 = P2 := by
            have hcP1 : c ∉ P1 := fun hm => hc1 (hP1 hm)
            have hcP2 : c ∉ P2 := fun hm => hc2 (hP2 hm)
            have := congrArg (fun T => T.erase c) hP; rwa [erase_insert hcP1, erase_insert hcP2] at this
          exact hneq_SP.elim (· hS') (· hP')
    · -- Membership iff
      intro e
      unfold sigStep
      simp only [List.mem_flatMap, List.toFinset_append, List.toFinset_cons, List.toFinset_nil,
        insert_empty_eq, union_singleton]
      constructor
      · rintro ⟨e0, he0, hmem⟩
        obtain ⟨S, P, hS, hSj, hP, rfl⟩ := (ih_mem e0).mp he0
        obtain ⟨hcS, ha, hb⟩ := hstep_ins hS hP
        have hdiv : packSig m S P / Z = S.card := (packSig_div_mod (hpack_sub hS hP) hP).1
        rw [hdiv] at hmem
        split_ifs at hmem with hltj
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
          rcases hmem with rfl | rfl | rfl
          · exact ⟨S, P, hS.trans (subset_insert _ _), hSj, hP, rfl⟩
          · exact ⟨insert c S, P, insert_subset_insert c hS, by rw [card_insert_of_notMem hcS]; omega,
              hP.trans (subset_insert _ _), ha⟩
          · exact ⟨insert c S, insert c P, insert_subset_insert c hS, by rw [card_insert_of_notMem hcS]; omega,
              insert_subset_insert c hP, hb⟩
        · simp only [List.mem_singleton] at hmem; subst hmem
          exact ⟨S, P, hS.trans (subset_insert _ _), hSj, hP, rfl⟩
      · rintro ⟨S, P, hS, hSj, hP, rfl⟩
        by_cases hcS : c ∈ S
        · set S0 := S.erase c
          have hS0 : S0 ⊆ cs.toFinset := by
            intro x hx; have hx' := mem_erase.mp hx
            rcases mem_insert.mp (hS hx'.2) with rfl | hmem
            · exact absurd rfl hx'.1
            · exact hmem
          have hS_ins : insert c S0 = S := insert_erase hcS
          have hS0_lt : S0.card < j := by
            have hcard : (insert c S0).card = S0.card + 1 := card_insert_of_notMem (notMem_erase c S)
            rw [hS_ins] at hcard; omega
          by_cases hcP : c ∈ P
          · set P0 := P.erase c
            have hP0 : P0 ⊆ S0 := erase_subset_erase c hP
            have hP_ins : insert c P0 = P := insert_erase hcP
            refine ⟨packSig m S0 P0, (ih_mem _).mpr ⟨S0, P0, hS0, hS0_lt.le, hP0, rfl⟩, ?_⟩
            rw [(packSig_div_mod (hpack_sub hS0 hP0) hP0).1, if_pos hS0_lt]
            obtain ⟨_, _, hb⟩ := hstep_ins hS0 hP0
            rw [hb, hS_ins, hP_ins]; simp
          · have hP0 : P ⊆ S0 := subset_erase.mpr ⟨hP, hcP⟩
            refine ⟨packSig m S0 P, (ih_mem _).mpr ⟨S0, P, hS0, hS0_lt.le, hP0, rfl⟩, ?_⟩
            rw [(packSig_div_mod (hpack_sub hS0 hP0) hP0).1, if_pos hS0_lt]
            obtain ⟨_, ha, _⟩ := hstep_ins hS0 hP0
            rw [ha, hS_ins]; simp
        · have hS0 : S ⊆ cs.toFinset := by
            intro x hx; rcases mem_insert.mp (hS hx) with rfl | hmem
            · exact absurd hx hcS
            · exact hmem
          refine ⟨packSig m S P, (ih_mem _).mpr ⟨S, P, hS0, hSj, hP, rfl⟩, ?_⟩
          split_ifs <;> simp

/-- Upper bound on length of `sigFold`: `≤ ∑_{r ≤ j} C(cs.length, r) * 2^r` (hence `≤ (j+1) * C(len, j) * 2^j`). -/
theorem sigFold_length_le (m j : ℕ) (cs : List ℕ) (hnd : cs.Nodup) (hlt : ∀ c ∈ cs, c < m) :
    (sigFold (2 ^ m) j cs).length ≤ ∑ r ∈ range (j + 1), cs.length.choose r * 2 ^ r := by
  obtain ⟨hndL, hmemL⟩ := sigFold_spec m j cs hnd hlt
  have hcard : (sigFold (2 ^ m) j cs).length = (sigFold (2 ^ m) j cs).toFinset.card :=
    (List.toFinset_card_of_nodup hndL).symm
  rw [hcard]
  let allSP : Finset (Finset ℕ × Finset ℕ) :=
    (range (j + 1)).biUnion fun r =>
      (cs.toFinset.powersetCard r).sigma (fun S => S.powerset) |>.map
        ⟨fun x => (x.1, x.2), fun _ _ h => Sigma.ext (congrArg Prod.fst h) (heq_of_eq (congrArg Prod.snd h))⟩
  have hsub : (sigFold (2 ^ m) j cs).toFinset ⊆ allSP.image (fun sp => packSig m sp.1 sp.2) := by
    intro e he
    obtain ⟨S, P, hS, hSj, hP, rfl⟩ := (hmemL e).mp (List.mem_toFinset.mp he)
    rw [mem_image]
    refine ⟨(S, P), ?_, rfl⟩
    simp only [allSP, mem_biUnion, mem_range, mem_map, mem_sigma, mem_powersetCard, mem_powerset]
    exact ⟨S.card, by omega, ⟨S, P⟩, ⟨⟨hS, rfl⟩, hP⟩, rfl⟩
  calc (sigFold (2 ^ m) j cs).toFinset.card
      ≤ (allSP.image (fun sp => packSig m sp.1 sp.2)).card := card_le_card hsub
    _ ≤ allSP.card := card_image_le
    _ ≤ ∑ r ∈ range (j + 1), (((cs.toFinset.powersetCard r).sigma (fun S => S.powerset)).map _).card :=
        card_biUnion_le
    _ = ∑ r ∈ range (j + 1), cs.length.choose r * 2 ^ r := by
        refine sum_congr rfl fun r _ => ?_
        rw [card_map, card_sigma]
        have h1 : ∀ S ∈ cs.toFinset.powersetCard r, S.powerset.card = 2 ^ r := fun S hS => by
          rw [card_powerset, (mem_powersetCard.mp hS).2]
        rw [sum_congr rfl h1, sum_const, card_powersetCard, List.toFinset_card_of_nodup hnd, smul_eq_mul]

/-- Exact characterization of `sigOut (2^m) j cs`: duplicate-free list of `mask(S) * 2^m + mask(P)`
for all `S ⊆ cs.toFinset`, `S.card = j`, `P ⊆ S`. -/
theorem sigOut_spec (m j : ℕ) (cs : List ℕ) (hnd : cs.Nodup) (hlt : ∀ c ∈ cs, c < m) :
    (sigOut (2 ^ m) j cs).Nodup ∧
    (∀ w, w ∈ sigOut (2 ^ m) j cs ↔
      ∃ S P : Finset ℕ, S ⊆ cs.toFinset ∧ S.card = j ∧ P ⊆ S ∧
        w = (∑ x ∈ S, 2 ^ x) * 2 ^ m + ∑ x ∈ P, 2 ^ x) := by
  obtain ⟨hndF, hmemF⟩ := sigFold_spec m j cs hnd hlt
  set B := 2 ^ m
  set Z := B * B
  have hmem_iff : ∀ w, w ∈ sigOut B j cs ↔
      ∃ S P : Finset ℕ, S ⊆ cs.toFinset ∧ S.card = j ∧ P ⊆ S ∧
        w = (∑ x ∈ S, 2 ^ x) * B + ∑ x ∈ P, 2 ^ x := by
    intro w
    unfold sigOut
    rw [List.mem_filterMap]
    constructor
    · rintro ⟨e, he, hfm⟩
      split_ifs at hfm with hdiv
      simp only [Option.some.injEq] at hfm; subst hfm
      obtain ⟨S, P, hS, _, hP, rfl⟩ := (hmemF e).mp he
      have hsub : S ⊆ range m := fun x hx => mem_range.mpr (hlt x (List.mem_toFinset.mp (hS hx)))
      have hd := packSig_div_mod hsub hP
      have hcard : S.card = j := by rw [← hd.1]; exact hdiv
      have hmod : packSig m S P % Z = (∑ x ∈ S, 2 ^ x) * B + ∑ x ∈ P, 2 ^ x := by
        have h1 := Nat.div_add_mod (packSig m S P % Z) B
        rw [hd.2.1, hd.2.2, mul_comm] at h1; exact h1.symm
      exact ⟨S, P, hS, hcard, hP, hmod⟩
    · rintro ⟨S, P, hS, hcard, hP, rfl⟩
      have hsub : S ⊆ range m := fun x hx => mem_range.mpr (hlt x (List.mem_toFinset.mp (hS hx)))
      have hd := packSig_div_mod hsub hP
      refine ⟨packSig m S P, (hmemF _).mpr ⟨S, P, hS, hcard.le, hP, rfl⟩, ?_⟩
      rw [if_pos (by rw [hd.1]; exact hcard)]
      congr 1
      have h1 := Nat.div_add_mod (packSig m S P % Z) B
      rw [hd.2.1, hd.2.2, mul_comm] at h1; exact h1.symm
  refine ⟨?_, hmem_iff⟩
  unfold sigOut
  refine List.Nodup.filterMap (f := fun e => if e / Z = j then some (e % Z) else none) ?_ hndF
  intro e1 e2 w h1 h2
  by_cases d1 : e1 / Z = j
  · by_cases d2 : e2 / Z = j
    · simp only [d1, d2, ↓reduceIte, Option.mem_def, Option.some.injEq] at h1 h2
      rw [← Nat.div_add_mod e1 Z, ← Nat.div_add_mod e2 Z, d1, d2, h1, h2]
    · simp [d2] at h2
  · simp [d1] at h1

/-! ## 4. Word-RAM Execution Proofs (`l5SplitMC_den`, `l5SignedC_den`) -/

section SignedExec
variable {E : Env}

/-- `l5SplitMC` splits `range m` by `mask.testBit j` into `aL5M1[0..l5X)` and `aL5M2[0..l5Y)`. -/
theorem l5SplitMC_den (m mask : ℕ) (σ : St)
    (hw : 1 ≤ E.w) (hmw : m < E.w) (hmask : mask < 2 ^ m)
    (hAm : E.A * (m + 1) ≤ 2 ^ (E.w - 1))
    (rm : σ.reg l5m = m) (rM1 : σ.reg l5M1 = mask) :
    ∃ τ c, den E l5SplitMC σ = (.ok τ, c) ∧
      c ≤ 35 * m + 20 ∧
      ArrL aL5M1 (splitCoords m mask true) τ ∧ τ.reg l5X = (splitCoords m mask true).length ∧
      ArrL aL5M2 (splitCoords m mask false) τ ∧ τ.reg l5Y = (splitCoords m mask false).length ∧
      (∀ y, y ∉ wr l5SplitMC → τ.reg y = σ.reg y) ∧
      (∀ a, a ≠ aL5M1 → a ≠ aL5M2 → τ.arr a = σ.arr a) ∧ τ.pos = σ.pos := by
  have h1w : 1 < 2 ^ E.w := lt_of_lt_of_le (by norm_num) (Nat.pow_le_pow_right (by norm_num) hw)
  have hmlt : m < 2 ^ E.w := lt_trans hmw Nat.lt_two_pow_self
  have hmask_w : mask < 2 ^ E.w := lt_trans hmask (Nat.pow_lt_pow_right (by norm_num) hmw)
  set σ1 := σ.set l5X 0
  have e1 : den E (.asg l5X (.k 0)) σ = (.ok σ1, 2) := by simp [den, ev, sf, ecost, cc, σ1]
  set σ2 := σ1.set l5Y 0
  have e2 : den E (.asg l5Y (.k 0)) σ1 = (.ok σ2, 2) := by simp [den, ev, sf, ecost, cc, σ2]
  set σ3 := σ2.set l5V mask
  have e3 : den E (.asg l5V (.r l5M1)) σ2 = (.ok σ3, 2) :=
    al_asg rfl (by simp [ev, σ2, σ1, rM1, Nat.mod_eq_of_lt hmask_w])
  let I : ℕ → St → Prop := fun t τ =>
    τ.reg l5m = m ∧ τ.reg l5V = mask >>> t ∧
    ArrL aL5M1 (splitCoords t mask true) τ ∧ τ.reg l5X = (splitCoords t mask true).length ∧
    ArrL aL5M2 (splitCoords t mask false) τ ∧ τ.reg l5Y = (splitCoords t mask false).length ∧
    (∀ a, a ≠ aL5M1 → a ≠ aL5M2 → τ.arr a = σ.arr a) ∧ τ.pos = σ.pos
  obtain ⟨τ, c', hrep, hc', hI⟩ := rep_inv (E := E) (c := l5I) (n := l5m) (σ := σ3)
    (by simp [σ3, σ2, σ1, rm, hmlt]) 30 I
    ⟨by simp [σ3, σ2, σ1, rm], by simp [σ3], fun _ hi => by simp [splitCoords] at hi,
     by simp [σ3, σ2, σ1, splitCoords], fun _ hi => by simp [splitCoords] at hi,
     by simp [σ3, σ2, splitCoords], fun _ _ _ => rfl, rfl⟩
    (by
      intro t ht τ ⟨rmt, rVt, hA1, hX, hA2, hY, ha, hp⟩
      have htm : t < m := by simp [σ3, σ2, σ1, rm] at ht; exact ht
      set τ0 := τ.set l5I t
      have ht_lt : t < 2 ^ E.w := lt_trans htm hmlt
      have hVt_lt : mask >>> t < 2 ^ E.w := lt_of_le_of_lt (Nat.shiftRight_le mask t) hmask_w
      have hlen1_le : (splitCoords t mask true).length ≤ t := by
        calc (splitCoords t mask true).length ≤ (List.range t).length := List.length_filter_le _ _
          _ = t := List.length_range
      have hlen2_le : (splitCoords t mask false).length ≤ t := by
        calc (splitCoords t mask false).length ≤ (List.range t).length := List.length_filter_le _ _
          _ = t := List.length_range
      have hsf1 : E.A * ((splitCoords t mask true).length + 1) ≤ 2 ^ (E.w - 1) :=
        le_trans (Nat.mul_le_mul_left _ (by omega)) hAm
      have hsf2 : E.A * ((splitCoords t mask false).length + 1) ≤ 2 ^ (E.w - 1) :=
        le_trans (Nat.mul_le_mul_left _ (by omega)) hAm
      have hX_lt : (splitCoords t mask true).length + 1 < 2 ^ E.w := by omega
      have hY_lt : (splitCoords t mask false).length + 1 < 2 ^ E.w := by omega
      have hbit : ((mask >>> t) &&& 1) = if mask.testBit t then 1 else 0 := l5_shr_and_one mask t
      have eAnd : ev E τ0 (.bin .and (.r l5V) (.k 1)) = if mask.testBit t then 1 else 0 := by
        simp only [ev, τ0, St.set_reg, show l5V ≠ l5I by decide, ↓reduceIte, rVt,
          Nat.mod_eq_of_lt hVt_lt, Nat.mod_eq_of_lt h1w, opv, hbit]
      have hsc_succ : ∀ b, splitCoords (t + 1) mask b =
          splitCoords t mask b ++ if mask.testBit t == b then [t] else [] := fun b => by
        unfold splitCoords; rw [List.range_succ, List.filter_append]
        cases hb : (mask.testBit t == b) <;> simp [hb]
      have eShr : ∀ ρ, ρ.reg l5V = mask >>> t →
          den E (.asg l5V (.bin .shr (.r l5V) (.k 1))) ρ = (.ok (ρ.set l5V (mask >>> (t + 1))), 6) := by
        intro ρ hV
        simpa [ecost, cc] using al_asg (E := E) (σ := ρ) (x := l5V)
          (e := .bin .shr (.r l5V) (.k 1)) (v := mask >>> (t + 1)) rfl (by
            simp only [ev, hV, Nat.mod_eq_of_lt hVt_lt, Nat.mod_eq_of_lt h1w, opv]
            rw [Nat.shiftRight_add, Nat.mod_eq_of_lt (lt_of_le_of_lt (Nat.shiftRight_le _ _) hVt_lt)])
      by_cases htb : mask.testBit t
      · set τ1 := τ0.setA aL5M1 (splitCoords t mask true).length t
        have s1 : den E (.sto aL5M1 (.r l5X) (.r l5I)) τ0 = (.ok τ1, 5) := by
          have heX : ev E τ0 (.r l5X) = (splitCoords t mask true).length := by
            simp [ev, τ0, hX, Nat.mod_eq_of_lt (by omega : (splitCoords t mask true).length < 2 ^ E.w)]
          have heI : ev E τ0 (.r l5I) = t := by simp [ev, τ0, Nat.mod_eq_of_lt ht_lt]
          simp only [den, sf, heX, heI, hsf1, decide_true, Bool.and_self, ↓reduceIte, ecost,
            Nat.mod_eq_of_lt ht_lt, τ1]
        set τ2 := τ1.set l5X ((splitCoords t mask true).length + 1)
        have s2 : den E (.asg l5X (.bin .add (.r l5X) (.k 1))) τ1 = (.ok τ2, 6) := by
          simpa [ecost, cc] using al_asg (E := E) (σ := τ1) (x := l5X)
            (e := .bin .add (.r l5X) (.k 1)) (v := (splitCoords t mask true).length + 1) rfl (by
              simp only [ev, τ1, τ0, St.setA_reg, St.set_reg, show l5X ≠ l5I by decide, ↓reduceIte, hX,
                Nat.mod_eq_of_lt (by omega : (splitCoords t mask true).length < 2 ^ E.w), Nat.mod_eq_of_lt h1w]
              rw [opv_add (by omega), Nat.mod_eq_of_lt hX_lt])
        have h0 : ev E τ0 (.k 0) = 0 := by simp [ev]
        have site := l5_den_ite_t (E := E) (σ := τ0) (e1 := .k 0) (e2 := .bin .and (.r l5V) (.k 1))
          (s1 := .seq (.sto aL5M1 (.r l5X) (.r l5I)) (.asg l5X (.bin .add (.r l5X) (.k 1))))
          (s2 := .seq (.sto aL5M2 (.r l5Y) (.r l5I)) (.asg l5Y (.bin .add (.r l5Y) (.k 1))))
          rfl rfl (by rw [h0, eAnd, if_pos htb]; norm_num) (den_seq s1 s2)
        have s3 := eShr τ2 (by simp [τ2, τ1, τ0, rVt])
        refine ⟨τ2.set l5V (mask >>> (t + 1)), _, den_seq site s3, by simp only [ecost]; simp [cc],
          by simp [τ2, τ1, τ0, rmt], by simp, ?_, ?_, ?_, ?_,
          fun a h1 h2 => by rw [show (τ2.set l5V _).arr a = τ1.arr a from rfl, l5_setA_arr_ne _ _ _ h1]; exact ha a h1 h2,
          by simp [τ2, τ1, τ0, hp]⟩
        · rw [hsc_succ true, show (mask.testBit t == true) = true by simp [htb], if_pos rfl]
          exact ArrL.set (ArrL.set (ArrL.push (ArrL.set hA1 _ _) t) _ _) _ _
        · rw [hsc_succ true, show (mask.testBit t == true) = true by simp [htb], if_pos rfl]
          simp [τ2]
        · rw [hsc_succ false, show (mask.testBit t == false) = false by simp [htb], if_neg Bool.false_ne_true,
              List.append_nil]
          intro k hk; simp [τ2, τ1, τ0, hA2 k hk]
        · rw [hsc_succ false, show (mask.testBit t == false) = false by simp [htb], if_neg Bool.false_ne_true,
              List.append_nil]
          simp [τ2, τ1, τ0, hY]
      · set τ1 := τ0.setA aL5M2 (splitCoords t mask false).length t
        have s1 : den E (.sto aL5M2 (.r l5Y) (.r l5I)) τ0 = (.ok τ1, 5) := by
          have heY : ev E τ0 (.r l5Y) = (splitCoords t mask false).length := by
            simp [ev, τ0, hY, Nat.mod_eq_of_lt (by omega : (splitCoords t mask false).length < 2 ^ E.w)]
          have heI : ev E τ0 (.r l5I) = t := by simp [ev, τ0, Nat.mod_eq_of_lt ht_lt]
          simp only [den, sf, heY, heI, hsf2, decide_true, Bool.and_self, ↓reduceIte, ecost,
            Nat.mod_eq_of_lt ht_lt, τ1]
        set τ2 := τ1.set l5Y ((splitCoords t mask false).length + 1)
        have s2 : den E (.asg l5Y (.bin .add (.r l5Y) (.k 1))) τ1 = (.ok τ2, 6) := by
          simpa [ecost, cc] using al_asg (E := E) (σ := τ1) (x := l5Y)
            (e := .bin .add (.r l5Y) (.k 1)) (v := (splitCoords t mask false).length + 1) rfl (by
              simp only [ev, τ1, τ0, St.setA_reg, St.set_reg, show l5Y ≠ l5I by decide, ↓reduceIte, hY,
                Nat.mod_eq_of_lt (by omega : (splitCoords t mask false).length < 2 ^ E.w), Nat.mod_eq_of_lt h1w]
              rw [opv_add (by omega), Nat.mod_eq_of_lt hY_lt])
        have h0 : ev E τ0 (.k 0) = 0 := by simp [ev]
        have site := l5_den_ite_f (E := E) (σ := τ0) (e1 := .k 0) (e2 := .bin .and (.r l5V) (.k 1))
          (s1 := .seq (.sto aL5M1 (.r l5X) (.r l5I)) (.asg l5X (.bin .add (.r l5X) (.k 1))))
          (s2 := .seq (.sto aL5M2 (.r l5Y) (.r l5I)) (.asg l5Y (.bin .add (.r l5Y) (.k 1))))
          rfl rfl (by rw [h0, eAnd, if_neg htb]; exact Nat.lt_irrefl 0) (den_seq s1 s2)
        have s3 := eShr τ2 (by simp [τ2, τ1, τ0, rVt])
        refine ⟨τ2.set l5V (mask >>> (t + 1)), _, den_seq site s3, by simp only [ecost]; simp [cc],
          by simp [τ2, τ1, τ0, rmt], by simp, ?_, ?_, ?_, ?_,
          fun a h1 h2 => by rw [show (τ2.set l5V _).arr a = τ1.arr a from rfl, l5_setA_arr_ne _ _ _ h2]; exact ha a h1 h2,
          by simp [τ2, τ1, τ0, hp]⟩
        · rw [hsc_succ true, show (mask.testBit t == true) = false by simp [htb], if_neg Bool.false_ne_true,
              List.append_nil]
          intro k hk; simp [τ2, τ1, St.setA_arr, τ0, hA1 k hk]
        · rw [hsc_succ true, show (mask.testBit t == true) = false by simp [htb], if_neg Bool.false_ne_true,
              List.append_nil]
          simp [τ2, τ1, τ0, hX]
        · rw [hsc_succ false, show (mask.testBit t == false) = true by simp [htb], if_pos rfl]
          exact ArrL.set (ArrL.set (ArrL.push (ArrL.set hA2 _ _) t) _ _) _ _
        · rw [hsc_succ false, show (mask.testBit t == false) = true by simp [htb], if_pos rfl]
          simp [τ2] )
  have rm3 : σ3.reg l5m = m := by simp [σ3, σ2, σ1, rm]
  rw [rm3] at hrep hc' hI
  have hall : den E l5SplitMC σ = (.ok (τ.set l5I m), 2 + (2 + (2 + c'))) := by
    unfold l5SplitMC; rw [den_seq_ok e1, den_seq_ok e2, den_seq_ok e3, hrep]
  refine ⟨τ.set l5I m, _, hall, by omega,
    ArrL.set hI.2.2.1 _ _, by simp [hI.2.2.2.1],
    ArrL.set hI.2.2.2.2.1 _ _, by simp [hI.2.2.2.2.2.1],
    fun y hy => den_frame (E := E) l5SplitMC σ _ (by rw [hall]) y hy,
    hI.2.2.2.2.2.2.1, hI.2.2.2.2.2.2.2⟩

/-- Helper: `sigFold` prefix length is bounded by `maxLen = ∑ r ≤ j, cs.length.choose r * 2^r`. -/
private theorem sigFold_take_length_le (m j : ℕ) (cs : List ℕ) (hnd : cs.Nodup)
    (hlt : ∀ c ∈ cs, c < m) (k : ℕ) :
    (sigFold (2 ^ m) j (cs.take k)).length ≤ ∑ r ∈ range (j + 1), cs.length.choose r * 2 ^ r := by
  have h1 := sigFold_length_le m j (cs.take k) (hnd.sublist (List.take_sublist k cs))
    (fun c hc => hlt c (List.mem_of_mem_take hc))
  refine h1.trans (sum_le_sum fun r _ => ?_)
  exact Nat.mul_le_mul_right _ (Nat.choose_le_choose r (by simp [List.length_take]))

/-- Helper: every entry `e ∈ sigFold (2^m) j cs'` is `< (j + 1) * (2^m * 2^m)`. -/
private theorem sigFold_elem_lt (m j : ℕ) (cs' : List ℕ) (hnd : cs'.Nodup)
    (hlt : ∀ c ∈ cs', c < m) {e : ℕ} (he : e ∈ sigFold (2 ^ m) j cs') :
    e < (j + 1) * (2 ^ m * 2 ^ m) := by
  obtain ⟨S, P, hS, hSj, hP, rfl⟩ := (sigFold_spec m j cs' hnd hlt).2 e |>.mp he
  have hsub : S ⊆ range m := fun x hx => mem_range.mpr (hlt x (List.mem_toFinset.mp (hS hx)))
  have hSm : ∑ x ∈ S, 2 ^ x < 2 ^ m := lt_of_le_of_lt (sum_le_sum_of_subset hsub) (sum_two_pow_lt m)
  have hPm : ∑ x ∈ P, 2 ^ x < 2 ^ m := lt_of_le_of_lt (sum_le_sum_of_subset (hP.trans hsub)) (sum_two_pow_lt m)
  have hSP : (∑ x ∈ S, 2 ^ x) * 2 ^ m + ∑ x ∈ P, 2 ^ x < 2 ^ m * 2 ^ m := by
    have : (∑ x ∈ S, 2 ^ x) + 1 ≤ 2 ^ m := hSm
    calc (∑ x ∈ S, 2 ^ x) * 2 ^ m + ∑ x ∈ P, 2 ^ x
        < (∑ x ∈ S, 2 ^ x) * 2 ^ m + 2 ^ m := by omega
      _ = ((∑ x ∈ S, 2 ^ x) + 1) * 2 ^ m := by ring
      _ ≤ 2 ^ m * 2 ^ m := Nat.mul_le_mul_right _ this
  unfold packSig
  have : S.card * (2 ^ m * 2 ^ m) ≤ j * (2 ^ m * 2 ^ m) := Nat.mul_le_mul_right _ hSj
  nlinarith

/-- Factored inner step for `l5SignedC`: executes `l5SigInner` on entry `e = aL5Sig0[k]`. -/
private theorem l5SigInner_den (m j c_i k e maxLen : ℕ) (outPre : List ℕ) (ρ0 : St)
    (hw : 1 ≤ E.w) (hmw : m < E.w) (hci_lt : c_i < m)
    (hZw : (j + 2) * (2 ^ m * 2 ^ m) < 2 ^ E.w)
    (hAmax : E.A * (maxLen + 2) ≤ 2 ^ (E.w - 1)) (hA : 1 ≤ E.A)
    (he_lt : e < (j + 1) * (2 ^ m * 2 ^ m)) (hk_le : k < maxLen)
    (hout_le : (outPre ++ if e / (2 ^ m * 2 ^ m) < j then
        [e, e + 2 ^ m * 2 ^ m + 2 ^ c_i * 2 ^ m, e + 2 ^ m * 2 ^ m + 2 ^ c_i * 2 ^ m + 2 ^ c_i] else [e]).length ≤ maxLen)
    (rPρ : ρ0.reg l5PowM = 2 ^ m) (rZρ : ρ0.reg l5Z = 2 ^ m * 2 ^ m) (rVρ : ρ0.reg l5V = j)
    (rDρ : ρ0.reg l5D = 2 ^ c_i) (rJρ : ρ0.reg l5J = k) (rNxtρ : ρ0.reg l5SigNxt = outPre.length)
    (he_arr : ρ0.arr aL5Sig0 k = e) (hA1ρ : ArrL aL5Sig1 outPre ρ0) :
    let B := 2 ^ m; let Z := B * B
    let outNext := outPre ++ if e / Z < j then [e, e + Z + 2 ^ c_i * B, e + Z + 2 ^ c_i * B + 2 ^ c_i] else [e]
    ∃ ρ' c', den E l5SigInner ρ0 = (.ok ρ', c') ∧ c' ≤ 72 ∧
      ArrL aL5Sig1 outNext ρ' ∧ ρ'.reg l5SigNxt = outNext.length ∧
      (∀ y, y ∉ wr l5SigInner → ρ'.reg y = ρ0.reg y) ∧
      (∀ a, a ≠ aL5Sig1 → ρ'.arr a = ρ0.arr a) ∧ ρ'.pos = ρ0.pos := by
  intro B Z outNext
  change (j + 2) * Z < 2 ^ E.w at hZw
  change e < (j + 1) * Z at he_lt
  change ρ0.reg l5PowM = B at rPρ
  change ρ0.reg l5Z = Z at rZρ
  have h1w : 1 < 2 ^ E.w := lt_of_lt_of_le (by norm_num) (Nat.pow_le_pow_right (by norm_num) hw)
  have hB_pos : 0 < B := Nat.two_pow_pos m
  have hZ_pos : 0 < Z := Nat.mul_pos hB_pos hB_pos
  have hB_lt : B < 2 ^ E.w := Nat.pow_lt_pow_right (by norm_num) hmw
  have hZ_lt : Z < 2 ^ E.w := lt_of_le_of_lt (Nat.le_mul_of_pos_left Z (by omega : 0 < j + 2)) hZw
  have h2ci_lt : 2 ^ c_i < B := Nat.pow_lt_pow_right (by norm_num) hci_lt
  have hj_lt : j < 2 ^ E.w := lt_of_le_of_lt (by
    calc j ≤ j + 2 := by omega
      _ ≤ (j + 2) * Z := Nat.le_mul_of_pos_right _ hZ_pos) hZw
  have he_w : e < 2 ^ E.w := lt_trans he_lt (lt_of_le_of_lt (Nat.mul_le_mul_right Z (by omega : j + 1 ≤ j + 2)) hZw)
  have hg_w : e / Z < 2 ^ E.w := lt_of_le_of_lt (Nat.div_le_self e Z) he_w
  have hmax_lt : maxLen + 1 < 2 ^ E.w := by
    have h1 : maxLen + 2 ≤ 2 ^ (E.w - 1) := le_trans (Nat.le_mul_of_pos_left _ hA) hAmax
    have h2 : 2 ^ (E.w - 1) < 2 ^ E.w := Nat.pow_lt_pow_right (by norm_num) (by omega)
    omega
  have hout_pre_le : outPre.length + 1 ≤ maxLen := by
    rw [List.length_append] at hout_le; split_ifs at hout_le <;> simp at hout_le <;> omega
  have hsf_k : E.A * (k + 1) ≤ 2 ^ (E.w - 1) := le_trans (Nat.mul_le_mul_left _ (by omega)) hAmax
  have hsf_o0 : E.A * (outPre.length + 1) ≤ 2 ^ (E.w - 1) := le_trans (Nat.mul_le_mul_left _ (by omega)) hAmax
  set ρ1 := ρ0.set l5E e
  have p1 : den E (.asg l5E (.ld aL5Sig0 (.r l5J))) ρ0 = (.ok ρ1, 5) := by
    simp only [den, sf, ev, rJρ, Nat.mod_eq_of_lt (by omega : k < 2 ^ E.w), hsf_k, decide_true,
      Bool.and_self, ↓reduceIte, he_arr, Nat.mod_eq_of_lt he_w, ecost, ρ1]
  set ρ2 := ρ1.set l5G (e / Z)
  have p2 : den E (.asg l5G (.bin .div (.r l5E) (.r l5Z))) ρ1 = (.ok ρ2, 4) := by
    simpa [ecost, cc] using al_asg (E := E) (σ := ρ1) (x := l5G)
      (e := .bin .div (.r l5E) (.r l5Z)) (v := e / Z) rfl (by
        simp only [ev, ρ1, St.set_reg, show l5Z ≠ l5E by decide, ↓reduceIte,
          rZρ, Nat.mod_eq_of_lt he_w, Nat.mod_eq_of_lt hZ_lt]
        rw [opv_div, Nat.mod_eq_of_lt hg_w])
  set ρ3 := ρ2.setA aL5Sig1 outPre.length e
  have p3 : den E (.sto aL5Sig1 (.r l5SigNxt) (.r l5E)) ρ2 = (.ok ρ3, 5) := by
    simp only [den, sf, ev, ρ2, ρ1, St.set_reg, show l5SigNxt ≠ l5G by decide, show l5SigNxt ≠ l5E by decide,
      show l5E ≠ l5G by decide, ↓reduceIte, rNxtρ, Nat.mod_eq_of_lt (by omega : outPre.length < 2 ^ E.w),
      hsf_o0, decide_true, Bool.and_self, Nat.mod_eq_of_lt he_w, ecost, ρ3]
  set ρ4 := ρ3.set l5SigNxt (outPre.length + 1)
  have p4 : den E (.asg l5SigNxt (.bin .add (.r l5SigNxt) (.k 1))) ρ3 = (.ok ρ4, 6) := by
    simpa [ecost, cc] using al_asg (E := E) (σ := ρ3) (x := l5SigNxt)
      (e := .bin .add (.r l5SigNxt) (.k 1)) (v := outPre.length + 1) rfl (by
        simp only [ev, ρ3, ρ2, ρ1, St.setA_reg, St.set_reg, show l5SigNxt ≠ l5G by decide,
          show l5SigNxt ≠ l5E by decide, ↓reduceIte, rNxtρ,
          Nat.mod_eq_of_lt (by omega : outPre.length < 2 ^ E.w), Nat.mod_eq_of_lt h1w]
        rw [opv_add (by omega), Nat.mod_eq_of_lt (by omega)])
  have eG4 : ev E ρ4 (.r l5G) = e / Z := by simp [ev, ρ4, ρ3, ρ2, Nat.mod_eq_of_lt hg_w]
  have eV4 : ev E ρ4 (.r l5V) = j := by simp [ev, ρ4, ρ3, ρ2, ρ1, rVρ, Nat.mod_eq_of_lt hj_lt]
  have rE4 : ρ4.reg l5E = e := by simp [ρ4, ρ3, ρ2, ρ1]
  have rZ4 : ρ4.reg l5Z = Z := by simp [ρ4, ρ3, ρ2, ρ1, rZρ]
  have rD4 : ρ4.reg l5D = 2 ^ c_i := by simp [ρ4, ρ3, ρ2, ρ1, rDρ]
  have rP4 : ρ4.reg l5PowM = B := by simp [ρ4, ρ3, ρ2, ρ1, rPρ]
  by_cases hltj : e / Z < j
  · have hout_3 : outPre.length + 3 ≤ maxLen := by
      rw [if_pos hltj, List.length_append] at hout_le; simp at hout_le; omega
    have hsf_o1 : E.A * (outPre.length + 1 + 1) ≤ 2 ^ (E.w - 1) := le_trans (Nat.mul_le_mul_left _ (by omega)) hAmax
    have hsf_o2 : E.A * (outPre.length + 2 + 1) ≤ 2 ^ (E.w - 1) := le_trans (Nat.mul_le_mul_left _ (by omega)) hAmax
    have h2cB_lt : 2 ^ c_i * B < Z := Nat.mul_lt_mul_of_pos_right h2ci_lt hB_pos
    have he_lt_jZ : e < j * Z := by
      have h1 : e = Z * (e / Z) + e % Z := (Nat.div_add_mod e Z).symm
      have h2 : e % Z < Z := Nat.mod_lt e hZ_pos
      have h3 : (e / Z + 1) * Z ≤ j * Z := Nat.mul_le_mul_right Z hltj
      have h4 : Z * (e / Z) + Z = (e / Z + 1) * Z := by ring
      omega
    have heZ_lt : e + Z < (j + 1) * Z := by
      have : (j + 1) * Z = j * Z + Z := by ring
      omega
    have hZ2_eq : (j + 2) * Z = (j + 1) * Z + Z := by ring
    have hH_lt : e + Z + 2 ^ c_i * B < 2 ^ E.w := by omega
    have h2cB_add_lt : 2 ^ c_i * B + 2 ^ c_i ≤ Z := by
      have h1 : 2 ^ c_i + 1 ≤ B := h2ci_lt
      have h2 : 2 ^ c_i * B + B = (2 ^ c_i + 1) * B := by ring
      have h3 : (2 ^ c_i + 1) * B ≤ B * B := Nat.mul_le_mul_right B h1
      change (2 ^ c_i + 1) * B ≤ Z at h3
      omega
    have hH2_lt : e + Z + 2 ^ c_i * B + 2 ^ c_i < 2 ^ E.w := by omega
    set ρ5 := ρ4.set l5H (e + Z + 2 ^ c_i * B)
    have p5 : den E (.asg l5H (.bin .add (.bin .add (.r l5E) (.r l5Z)) (.bin .mul (.r l5D) (.r l5PowM)))) ρ4 =
        (.ok ρ5, 8) := by
      simpa [ecost, cc] using al_asg (E := E) (σ := ρ4) (x := l5H)
        (e := .bin .add (.bin .add (.r l5E) (.r l5Z)) (.bin .mul (.r l5D) (.r l5PowM)))
        (v := e + Z + 2 ^ c_i * B) rfl (by
          simp only [ev, rE4, rZ4, rD4, rP4, Nat.mod_eq_of_lt he_w, Nat.mod_eq_of_lt hZ_lt,
            Nat.mod_eq_of_lt (lt_trans h2ci_lt hB_lt), Nat.mod_eq_of_lt hB_lt]
          rw [opv_add (x := e) (y := Z) (by omega), opv_mul (x := 2 ^ c_i) (y := B) (lt_trans h2cB_lt hZ_lt),
              opv_add hH_lt, Nat.mod_eq_of_lt hH_lt])
    set ρ6 := ρ5.setA aL5Sig1 (outPre.length + 1) (e + Z + 2 ^ c_i * B)
    have p6 : den E (.sto aL5Sig1 (.r l5SigNxt) (.r l5H)) ρ5 = (.ok ρ6, 5) := by
      simp only [den, sf, ev, ρ5, ρ4, St.set_reg, show l5SigNxt ≠ l5H by decide, ↓reduceIte,
        Nat.mod_eq_of_lt (by omega : outPre.length + 1 < 2 ^ E.w), hsf_o1, decide_true, Bool.and_self,
        Nat.mod_eq_of_lt hH_lt, ecost, ρ6]
    set ρ7 := ρ6.set l5SigNxt (outPre.length + 2)
    have p7 : den E (.asg l5SigNxt (.bin .add (.r l5SigNxt) (.k 1))) ρ6 = (.ok ρ7, 6) := by
      simpa [ecost, cc] using al_asg (E := E) (σ := ρ6) (x := l5SigNxt)
        (e := .bin .add (.r l5SigNxt) (.k 1)) (v := outPre.length + 2) rfl (by
          simp only [ev, ρ6, ρ5, ρ4, St.setA_reg, St.set_reg, show l5SigNxt ≠ l5H by decide, ↓reduceIte,
            Nat.mod_eq_of_lt (by omega : outPre.length + 1 < 2 ^ E.w), Nat.mod_eq_of_lt h1w]
          rw [opv_add (x := outPre.length + 1) (y := 1) (by omega), Nat.mod_eq_of_lt (by omega)])
    set ρ8 := ρ7.setA aL5Sig1 (outPre.length + 2) (e + Z + 2 ^ c_i * B + 2 ^ c_i)
    have p8 : den E (.sto aL5Sig1 (.r l5SigNxt) (.bin .add (.r l5H) (.r l5D))) ρ7 = (.ok ρ8, 7) := by
      have eNxt7 : ev E ρ7 (.r l5SigNxt) = outPre.length + 2 := by
        simp [ev, ρ7, Nat.mod_eq_of_lt (by omega : outPre.length + 2 < 2 ^ E.w)]
      have rH7 : ρ7.reg l5H = e + Z + 2 ^ c_i * B := by simp [ρ7, ρ6, ρ5]
      have rD7 : ρ7.reg l5D = 2 ^ c_i := by simp [ρ7, ρ6, ρ5, rD4]
      have eHD : ev E ρ7 (.bin .add (.r l5H) (.r l5D)) = e + Z + 2 ^ c_i * B + 2 ^ c_i := by
        simp only [ev, rH7, rD7, Nat.mod_eq_of_lt hH_lt, Nat.mod_eq_of_lt (lt_trans h2ci_lt hB_lt)]
        exact opv_add hH2_lt
      simp only [den, sf, eNxt7, eHD, hsf_o2, decide_true, Bool.and_self, ↓reduceIte, ecost, ρ8]
    set ρ9 := ρ8.set l5SigNxt (outPre.length + 3)
    have p9 : den E (.asg l5SigNxt (.bin .add (.r l5SigNxt) (.k 1))) ρ8 = (.ok ρ9, 6) := by
      simpa [ecost, cc] using al_asg (E := E) (σ := ρ8) (x := l5SigNxt)
        (e := .bin .add (.r l5SigNxt) (.k 1)) (v := outPre.length + 3) rfl (by
          simp only [ev, ρ8, ρ7, St.setA_reg, St.set_reg, ↓reduceIte,
            Nat.mod_eq_of_lt (by omega : outPre.length + 2 < 2 ^ E.w), Nat.mod_eq_of_lt h1w]
          rw [opv_add (x := outPre.length + 2) (y := 1) (by omega), Nat.mod_eq_of_lt (by omega)])
    have p59 := den_seq p5 (den_seq p6 (den_seq p7 (den_seq p8 p9)))
    have p_ite := l5_den_ite_t (E := E) (σ := ρ4) (e1 := .r l5G) (e2 := .r l5V) (s2 := .skip)
      rfl rfl (by rw [eG4, eV4]; exact hltj) p59
    have hall_in : den E l5SigInner ρ0 = (.ok ρ9, _) :=
      den_seq p1 (den_seq p2 (den_seq p3 (den_seq p4 p_ite)))
    refine ⟨ρ9, _, hall_in, by simp only [ecost, cc]; omega, ?_, ?_,
      fun y hy => den_frame (E := E) l5SigInner ρ0 ρ9 (by rw [hall_in]) y hy,
      fun a ha' => by
        rw [show ρ9.arr a = ρ8.arr a from rfl, l5_setA_arr_ne _ _ _ ha',
            show ρ7.arr a = ρ6.arr a from rfl, l5_setA_arr_ne _ _ _ ha',
            show ρ5.arr a = ρ3.arr a from rfl, l5_setA_arr_ne _ _ _ ha']; rfl, rfl⟩
    · simp only [outNext, if_pos hltj]
      have hA3 : ArrL aL5Sig1 (outPre ++ [e]) ρ3 := ArrL.push (ArrL.set (ArrL.set hA1ρ _ _) _ _) e
      have hA6 : ArrL aL5Sig1 ((outPre ++ [e]) ++ [e + Z + 2 ^ c_i * B]) ρ6 := by
        simpa [List.length_append] using ArrL.push (ArrL.set (ArrL.set hA3 _ _) _ _) (e + Z + 2 ^ c_i * B)
      have hlen6 : ((outPre ++ [e]) ++ [e + Z + 2 ^ c_i * B]).length = outPre.length + 2 := by simp
      have hA8 : ArrL aL5Sig1 (((outPre ++ [e]) ++ [e + Z + 2 ^ c_i * B]) ++ [e + Z + 2 ^ c_i * B + 2 ^ c_i]) ρ8 := by
        have := ArrL.push (ArrL.set hA6 l5SigNxt (outPre.length + 2)) (e + Z + 2 ^ c_i * B + 2 ^ c_i)
        rwa [hlen6] at this
      simpa [List.append_assoc] using ArrL.set hA8 _ _
    · simp only [outNext, if_pos hltj, List.length_append]; simp [ρ9]
  · have p_ite := l5_den_ite_f (E := E) (σ := ρ4) (e1 := .r l5G) (e2 := .r l5V)
      (s1 := .seq (.asg l5H (.bin .add (.bin .add (.r l5E) (.r l5Z)) (.bin .mul (.r l5D) (.r l5PowM))))
        (.seq (.sto aL5Sig1 (.r l5SigNxt) (.r l5H))
        (.seq (.asg l5SigNxt (.bin .add (.r l5SigNxt) (.k 1)))
        (.seq (.sto aL5Sig1 (.r l5SigNxt) (.bin .add (.r l5H) (.r l5D)))
              (.asg l5SigNxt (.bin .add (.r l5SigNxt) (.k 1)))))))
      (s2 := .skip) rfl rfl (by rw [eG4, eV4]; exact hltj) (rfl : den E .skip ρ4 = (.ok ρ4, 0))
    have hall_in : den E l5SigInner ρ0 = (.ok ρ4, _) :=
      den_seq p1 (den_seq p2 (den_seq p3 (den_seq p4 p_ite)))
    refine ⟨ρ4, _, hall_in, by simp only [ecost, cc]; omega, ?_, ?_,
      fun y hy => den_frame (E := E) l5SigInner ρ0 ρ4 (by rw [hall_in]) y hy,
      fun a ha' => by rw [show ρ4.arr a = ρ3.arr a from rfl, l5_setA_arr_ne _ _ _ ha']; rfl, rfl⟩
    · simp only [outNext, if_neg hltj]
      exact ArrL.set (ArrL.push (ArrL.set (ArrL.set hA1ρ _ _) _ _) e) _ _
    · simp only [outNext, if_neg hltj, List.length_append]; simp [ρ4]

/-- Factored copy-back loop `aL5Sig1[0..l5SigNxt) → aL5Sig0[0..l5SigNxt)`. -/
private theorem l5SigCopyBack_den (maxLen : ℕ) (L : List ℕ) (ρ : St)
    (hA : 1 ≤ E.A) (hw : 1 ≤ E.w)
    (hAmax : E.A * (maxLen + 2) ≤ 2 ^ (E.w - 1))
    (hLle : L.length ≤ maxLen) (hLlt : ∀ e ∈ L, e < 2 ^ E.w)
    (hA1' : ArrL aL5Sig1 L ρ) (rNxt : ρ.reg l5SigNxt = L.length) :
    ∃ ρ' c', den E (.rep l5J l5SigNxt (.sto aL5Sig0 (.r l5J) (.ld aL5Sig1 (.r l5J)))) ρ = (.ok ρ', c') ∧
      c' ≤ 12 * L.length + 5 ∧ ArrL aL5Sig0 L ρ' ∧
      (∀ y, y ≠ l5J → ρ'.reg y = ρ.reg y) ∧ (∀ a, a ≠ aL5Sig0 → ρ'.arr a = ρ.arr a) ∧ ρ'.pos = ρ.pos := by
  have hmax_lt : maxLen + 1 < 2 ^ E.w := by
    have h1 : maxLen + 2 ≤ 2 ^ (E.w - 1) := le_trans (Nat.le_mul_of_pos_left _ hA) hAmax
    have h2 : 2 ^ (E.w - 1) < 2 ^ E.w := Nat.pow_lt_pow_right (by norm_num) (by omega)
    omega
  let Ic : ℕ → St → Prop := fun t st =>
    (∀ k < t, (hk : k < L.length) → st.arr aL5Sig0 k = L[k]) ∧
    (∀ y, y ≠ l5J → st.reg y = ρ.reg y) ∧ (∀ a, a ≠ aL5Sig0 → st.arr a = ρ.arr a) ∧ st.pos = ρ.pos
  obtain ⟨ρ1, c1, hr, hc1, hIc⟩ := rep_inv (E := E) (s := .sto aL5Sig0 (.r l5J) (.ld aL5Sig1 (.r l5J)))
    (c := l5J) (n := l5SigNxt) (σ := ρ) (by rw [rNxt]; omega) 9 Ic
    ⟨fun _ hk => absurd hk (Nat.not_lt_zero _), fun _ _ => rfl, fun _ _ => rfl, rfl⟩
    (by
      intro t ht st ⟨hpr, hrg, ha, hp⟩
      rw [rNxt] at ht
      set st0 := st.set l5J t
      have hsf_t : E.A * (t + 1) ≤ 2 ^ (E.w - 1) := le_trans (Nat.mul_le_mul_left _ (by omega)) hAmax
      have hval : st0.arr aL5Sig1 t = L[t] := by
        rw [show st0.arr aL5Sig1 = ρ.arr aL5Sig1 from ha aL5Sig1 (by decide)]; exact hA1' t ht
      have hvl : L[t] < 2 ^ E.w := hLlt _ (List.getElem_mem ht)
      have hs : den E (.sto aL5Sig0 (.r l5J) (.ld aL5Sig1 (.r l5J))) st0 = (.ok (st0.setA aL5Sig0 t L[t]), 8) := by
        simp only [den, sf, ev, st0, St.set_reg, ↓reduceIte, Nat.mod_eq_of_lt (by omega : t < 2 ^ E.w),
          hsf_t, decide_true, Bool.and_self, hval, Nat.mod_eq_of_lt hvl, ecost]
      refine ⟨st0.setA aL5Sig0 t L[t], 8, hs, by omega, ?_,
        fun y hy => by simp [st0, hy, hrg y hy],
        fun a ha' => by rw [l5_setA_arr_ne _ _ _ ha']; exact ha a ha', by simp [st0, hp]⟩
      intro k hk hkl
      rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt' | hkeq
      · simp [hlt'.ne, st0, hpr k hlt' hkl]
      · subst hkeq; simp)
  rw [rNxt] at hr hc1 hIc
  exact ⟨ρ1.set l5J L.length, c1, hr, by omega, fun k hk => hIc.1 k hk hk,
    fun y hy => by simp [hy, hIc.2.1 y hy], hIc.2.2.1, hIc.2.2.2⟩

/-- Factored filter step for `l5SignedC`: keeps `e % Z` when `e / Z = j`. -/
private theorem l5SigFiltStep_den (m j k e maxLen : ℕ) (outPre : List ℕ) (ρ0 : St)
    (hA : 1 ≤ E.A) (hw : 1 ≤ E.w)
    (hZw : (j + 2) * (2 ^ m * 2 ^ m) < 2 ^ E.w)
    (hAmax : E.A * (maxLen + 2) ≤ 2 ^ (E.w - 1))
    (he_lt : e < (j + 1) * (2 ^ m * 2 ^ m)) (hk_lt : k < maxLen) (hout_le : outPre.length ≤ k)
    (rZρ : ρ0.reg l5Z = 2 ^ m * 2 ^ m) (rVρ : ρ0.reg l5V = j) (rJρ : ρ0.reg l5J = k)
    (rNxtρ : ρ0.reg l5SigNxt = outPre.length) (he_arr : ρ0.arr aL5Sig0 k = e)
    (hA1ρ : ArrL aL5Sig1 outPre ρ0) :
    let Z := 2 ^ m * 2 ^ m
    let outNext := outPre ++ if e / Z = j then [e % Z] else []
    ∃ ρ' c', den E (.seq (.asg l5E (.ld aL5Sig0 (.r l5J))) (.seq (.asg l5G (.bin .div (.r l5E) (.r l5Z)))
        (.ite (.r l5G) (.r l5V) .skip (.ite (.r l5V) (.r l5G) .skip
          (.seq (.sto aL5Sig1 (.r l5SigNxt) (.bin .rem (.r l5E) (.r l5Z)))
                (.asg l5SigNxt (.bin .add (.r l5SigNxt) (.k 1)))))))) ρ0 = (.ok ρ', c') ∧
      c' ≤ 40 ∧ ρ'.reg l5Z = Z ∧ ρ'.reg l5V = j ∧
      ArrL aL5Sig1 outNext ρ' ∧ ρ'.reg l5SigNxt = outNext.length ∧
      (∀ a, a ≠ aL5Sig1 → ρ'.arr a = ρ0.arr a) ∧ ρ'.pos = ρ0.pos := by
  intro Z outNext
  change (j + 2) * Z < 2 ^ E.w at hZw
  change e < (j + 1) * Z at he_lt
  change ρ0.reg l5Z = Z at rZρ
  have h1w : 1 < 2 ^ E.w := lt_of_lt_of_le (by norm_num) (Nat.pow_le_pow_right (by norm_num) hw)
  have hZ_pos : 0 < Z := Nat.mul_pos (Nat.two_pow_pos m) (Nat.two_pow_pos m)
  have hZ_lt : Z < 2 ^ E.w := lt_of_le_of_lt (Nat.le_mul_of_pos_left Z (by omega : 0 < j + 2)) hZw
  have hj_lt : j < 2 ^ E.w := lt_of_le_of_lt (by
    calc j ≤ j + 2 := by omega
      _ ≤ (j + 2) * Z := Nat.le_mul_of_pos_right _ hZ_pos) hZw
  have he_w : e < 2 ^ E.w := lt_trans he_lt (lt_of_le_of_lt (Nat.mul_le_mul_right Z (by omega : j + 1 ≤ j + 2)) hZw)
  have hg_w : e / Z < 2 ^ E.w := lt_of_le_of_lt (Nat.div_le_self e Z) he_w
  have hmod_w : e % Z < 2 ^ E.w := lt_trans (Nat.mod_lt e hZ_pos) hZ_lt
  have hmax_lt : maxLen + 1 < 2 ^ E.w := by
    have h1 : maxLen + 2 ≤ 2 ^ (E.w - 1) := le_trans (Nat.le_mul_of_pos_left _ hA) hAmax
    have h2 : 2 ^ (E.w - 1) < 2 ^ E.w := Nat.pow_lt_pow_right (by norm_num) (by omega)
    omega
  have hsf_k : E.A * (k + 1) ≤ 2 ^ (E.w - 1) := le_trans (Nat.mul_le_mul_left _ (by omega)) hAmax
  have hsf_o : E.A * (outPre.length + 1) ≤ 2 ^ (E.w - 1) := le_trans (Nat.mul_le_mul_left _ (by omega)) hAmax
  set ρ1 := ρ0.set l5E e
  have q1 : den E (.asg l5E (.ld aL5Sig0 (.r l5J))) ρ0 = (.ok ρ1, 5) := by
    simp only [den, sf, ev, rJρ, Nat.mod_eq_of_lt (by omega : k < 2 ^ E.w),
      hsf_k, decide_true, Bool.and_self, ↓reduceIte, he_arr, Nat.mod_eq_of_lt he_w, ecost, ρ1]
  set ρ2 := ρ1.set l5G (e / Z)
  have q2 : den E (.asg l5G (.bin .div (.r l5E) (.r l5Z))) ρ1 = (.ok ρ2, 4) := by
    simpa [ecost, cc] using al_asg (E := E) (σ := ρ1) (x := l5G)
      (e := .bin .div (.r l5E) (.r l5Z)) (v := e / Z) rfl (by
        simp only [ev, ρ1, St.set_reg, show l5Z ≠ l5E by decide, ↓reduceIte,
          rZρ, Nat.mod_eq_of_lt he_w, Nat.mod_eq_of_lt hZ_lt]
        rw [opv_div, Nat.mod_eq_of_lt hg_w])
  have eG2 : ev E ρ2 (.r l5G) = e / Z := by simp [ev, ρ2, Nat.mod_eq_of_lt hg_w]
  have eV2 : ev E ρ2 (.r l5V) = j := by simp [ev, ρ2, ρ1, rVρ, Nat.mod_eq_of_lt hj_lt]
  by_cases hlt1 : e / Z < j
  · have q3 := l5_den_ite_t (E := E) (σ := ρ2) (e1 := .r l5G) (e2 := .r l5V) (s1 := .skip)
      (s2 := .ite (.r l5V) (.r l5G) .skip
        (.seq (.sto aL5Sig1 (.r l5SigNxt) (.bin .rem (.r l5E) (.r l5Z)))
              (.asg l5SigNxt (.bin .add (.r l5SigNxt) (.k 1)))))
      rfl rfl (by rw [eG2, eV2]; exact hlt1) (rfl : den E .skip ρ2 = (.ok ρ2, 0))
    refine ⟨ρ2, _, den_seq q1 (den_seq q2 q3), by simp only [ecost, cc]; omega,
      by simp [ρ2, ρ1, rZρ], by simp [ρ2, ρ1, rVρ],
      by simp only [outNext, if_neg (by omega : ¬ e / Z = j), List.append_nil]; exact ArrL.set (ArrL.set hA1ρ _ _) _ _,
      by simp only [outNext, if_neg (by omega : ¬ e / Z = j), List.append_nil]; simp [ρ2, ρ1, rNxtρ],
      fun _ _ => rfl, rfl⟩
  · by_cases hlt2 : j < e / Z
    · have q3b := l5_den_ite_t (E := E) (σ := ρ2) (e1 := .r l5V) (e2 := .r l5G) (s1 := .skip)
        (s2 := .seq (.sto aL5Sig1 (.r l5SigNxt) (.bin .rem (.r l5E) (.r l5Z)))
                    (.asg l5SigNxt (.bin .add (.r l5SigNxt) (.k 1))))
        rfl rfl (by rw [eG2, eV2]; exact hlt2) (rfl : den E .skip ρ2 = (.ok ρ2, 0))
      have q3 := l5_den_ite_f (E := E) (σ := ρ2) (e1 := .r l5G) (e2 := .r l5V) (s1 := .skip)
        rfl rfl (by rw [eG2, eV2]; exact hlt1) q3b
      refine ⟨ρ2, _, den_seq q1 (den_seq q2 q3), by simp only [ecost, cc]; omega,
        by simp [ρ2, ρ1, rZρ], by simp [ρ2, ρ1, rVρ],
        by simp only [outNext, if_neg (by omega : ¬ e / Z = j), List.append_nil]; exact ArrL.set (ArrL.set hA1ρ _ _) _ _,
        by simp only [outNext, if_neg (by omega : ¬ e / Z = j), List.append_nil]; simp [ρ2, ρ1, rNxtρ],
        fun _ _ => rfl, rfl⟩
    · have heq : e / Z = j := by omega
      set ρ3 := ρ2.setA aL5Sig1 outPre.length (e % Z)
      have q3a : den E (.sto aL5Sig1 (.r l5SigNxt) (.bin .rem (.r l5E) (.r l5Z))) ρ2 = (.ok ρ3, 7) := by
        have eNxt2 : ev E ρ2 (.r l5SigNxt) = outPre.length := by
          simp [ev, ρ2, ρ1, rNxtρ, Nat.mod_eq_of_lt (by omega : outPre.length < 2 ^ E.w)]
        have eRem : ev E ρ2 (.bin .rem (.r l5E) (.r l5Z)) = e % Z := by
          simp only [ev, ρ2, ρ1, St.set_reg, show l5E ≠ l5G by decide, show l5Z ≠ l5G by decide,
            show l5Z ≠ l5E by decide, ↓reduceIte, rZρ, Nat.mod_eq_of_lt he_w, Nat.mod_eq_of_lt hZ_lt]
          exact opv_rem
        simp only [den, sf, eNxt2, eRem, hsf_o, decide_true, Bool.and_self, ↓reduceIte, ecost, ρ3]
      set ρ4 := ρ3.set l5SigNxt (outPre.length + 1)
      have q3b : den E (.asg l5SigNxt (.bin .add (.r l5SigNxt) (.k 1))) ρ3 = (.ok ρ4, 6) := by
        simpa [ecost, cc] using al_asg (E := E) (σ := ρ3) (x := l5SigNxt)
          (e := .bin .add (.r l5SigNxt) (.k 1)) (v := outPre.length + 1) rfl (by
            simp only [ev, ρ3, ρ2, ρ1, St.setA_reg, St.set_reg, show l5SigNxt ≠ l5G by decide,
              show l5SigNxt ≠ l5E by decide, ↓reduceIte, rNxtρ,
              Nat.mod_eq_of_lt (by omega : outPre.length < 2 ^ E.w), Nat.mod_eq_of_lt h1w]
            rw [opv_add (x := outPre.length) (y := 1) (by omega), Nat.mod_eq_of_lt (by omega)])
      have q3_in := l5_den_ite_f (E := E) (σ := ρ2) (e1 := .r l5V) (e2 := .r l5G) (s1 := .skip)
        rfl rfl (by rw [eG2, eV2]; exact hlt2) (den_seq q3a q3b)
      have q3 := l5_den_ite_f (E := E) (σ := ρ2) (e1 := .r l5G) (e2 := .r l5V) (s1 := .skip)
        rfl rfl (by rw [eG2, eV2]; exact hlt1) q3_in
      refine ⟨ρ4, _, den_seq q1 (den_seq q2 q3), by simp only [ecost, cc]; omega,
        by simp [ρ4, ρ3, ρ2, ρ1, rZρ], by simp [ρ4, ρ3, ρ2, ρ1, rVρ], ?_, ?_,
        fun a ha' => by rw [show ρ4.arr a = ρ3.arr a from rfl, l5_setA_arr_ne _ _ _ ha']; rfl, rfl⟩
      · simp only [outNext, if_pos heq]
        exact ArrL.set (ArrL.push (ArrL.set (ArrL.set hA1ρ _ _) _ _) (e % Z)) _ _
      · simp only [outNext, if_pos heq, List.length_append]; simp [ρ4]

/-- Factored outer-loop iteration for `l5SignedC`: advances `sigFold` by one coordinate `cs[i]`. -/
private theorem l5SigOuterStep_den (aCoords m j i : ℕ) (cs : List ℕ) (τ0 : St)
    (hne0 : aCoords ≠ aL5Sig0) (hne1 : aCoords ≠ aL5Sig1)
    (hA : 1 ≤ E.A) (hw : 1 ≤ E.w) (hmw : m < E.w)
    (hnd : cs.Nodup) (hlt : ∀ c ∈ cs, c < m) (hics : i < cs.length)
    (hZw : (j + 2) * (2 ^ m * 2 ^ m) < 2 ^ E.w)
    (hAmax : E.A * ((∑ r ∈ range (j + 1), cs.length.choose r * 2 ^ r) + 2) ≤ 2 ^ (E.w - 1))
    (hAcs : E.A * (cs.length + 1) ≤ 2 ^ (E.w - 1))
    (rPt : τ0.reg l5PowM = 2 ^ m) (rZt : τ0.reg l5Z = 2 ^ m * 2 ^ m)
    (rUt : τ0.reg l5U = cs.length) (rVt : τ0.reg l5V = j) (rIt : τ0.reg l5I = i)
    (hA0t : ArrL aL5Sig0 (sigFold (2 ^ m) j (cs.take i)) τ0)
    (rNt : τ0.reg l5SigN = (sigFold (2 ^ m) j (cs.take i)).length)
    (hArr : ArrL aCoords cs τ0) :
    let maxLen := ∑ r ∈ range (j + 1), cs.length.choose r * 2 ^ r
    ∃ τ' c', den E (.seq (.asg l5D (.bin .shl (.k 1) (.ld aCoords (.r l5I))))
        (.seq (.asg l5SigNxt (.k 0)) (.seq (.rep l5J l5SigN l5SigInner)
        (.seq (.rep l5J l5SigNxt (.sto aL5Sig0 (.r l5J) (.ld aL5Sig1 (.r l5J))))
              (.asg l5SigN (.r l5SigNxt)))))) τ0 = (.ok τ', c') ∧
      c' ≤ 95 * maxLen + 35 ∧
      τ'.reg l5PowM = 2 ^ m ∧ τ'.reg l5Z = 2 ^ m * 2 ^ m ∧
      τ'.reg l5U = cs.length ∧ τ'.reg l5V = j ∧
      ArrL aL5Sig0 (sigFold (2 ^ m) j (cs.take (i + 1))) τ' ∧
      τ'.reg l5SigN = (sigFold (2 ^ m) j (cs.take (i + 1))).length ∧
      (∀ a, a ≠ aL5Sig0 → a ≠ aL5Sig1 → τ'.arr a = τ0.arr a) ∧ τ'.pos = τ0.pos := by
  intro maxLen
  set B := 2 ^ m
  set Z := B * B
  set L := sigFold B j (cs.take i)
  set c_i := cs[i]
  have h1w : 1 < 2 ^ E.w := lt_of_lt_of_le (by norm_num) (Nat.pow_le_pow_right (by norm_num) hw)
  have hB_lt : B < 2 ^ E.w := Nat.pow_lt_pow_right (by norm_num) hmw
  have hci_lt : c_i < m := hlt c_i (List.getElem_mem hics)
  have h2ci_lt : 2 ^ c_i < B := Nat.pow_lt_pow_right (by norm_num) hci_lt
  have hmax_lt : maxLen + 1 < 2 ^ E.w := by
    have h1 : maxLen + 2 ≤ 2 ^ (E.w - 1) := le_trans (Nat.le_mul_of_pos_left _ hA) hAmax
    have h2 : 2 ^ (E.w - 1) < 2 ^ E.w := Nat.pow_lt_pow_right (by norm_num) (by omega)
    omega
  have hcs_lt : cs.length < 2 ^ E.w := by
    have h1 : cs.length + 1 ≤ 2 ^ (E.w - 1) := le_trans (Nat.le_mul_of_pos_left _ hA) hAcs
    have h2 : 2 ^ (E.w - 1) < 2 ^ E.w := Nat.pow_lt_pow_right (by norm_num) (by omega)
    omega
  have htake_succ : cs.take (i + 1) = cs.take i ++ [c_i] := List.take_succ_eq_append_getElem hics
  have hLnext_eq : sigFold B j (cs.take (i + 1)) = sigStep B j c_i L := by
    rw [htake_succ]; simp [sigFold, L]
  have hLle : L.length ≤ maxLen := sigFold_take_length_le m j cs hnd hlt i
  have hLnext_le : (sigStep B j c_i L).length ≤ maxLen := by
    rw [← hLnext_eq]; exact sigFold_take_length_le m j cs hnd hlt (i + 1)
  have hsf_i : E.A * (i + 1) ≤ 2 ^ (E.w - 1) := le_trans (Nat.mul_le_mul_left _ (by omega)) hAcs
  have hci_arr : τ0.arr aCoords i = c_i := hArr i hics
  set τa := τ0.set l5D (2 ^ c_i)
  have sa : den E (.asg l5D (.bin .shl (.k 1) (.ld aCoords (.r l5I)))) τ0 = (.ok τa, 9) := by
    simp only [den, sf, ev, rIt, Nat.mod_eq_of_lt (lt_trans hics hcs_lt),
      hsf_i, decide_true, Bool.and_self, ↓reduceIte, hci_arr, Nat.mod_eq_of_lt h1w, opv, Nat.shiftLeft_eq,
      one_mul, Nat.mod_eq_of_lt (lt_trans h2ci_lt hB_lt), ecost, τa]
    simp [cc]
  set τb := τa.set l5SigNxt 0
  have sb : den E (.asg l5SigNxt (.k 0)) τa = (.ok τb, 2) := by simp [den, ev, sf, ecost, τb]
  let Iin : ℕ → St → Prop := fun k ρ =>
    ρ.reg l5PowM = B ∧ ρ.reg l5Z = Z ∧ ρ.reg l5V = j ∧ ρ.reg l5D = 2 ^ c_i ∧
    ρ.reg l5U = cs.length ∧
    ArrL aL5Sig1 (sigStep B j c_i (L.take k)) ρ ∧
    ρ.reg l5SigNxt = (sigStep B j c_i (L.take k)).length ∧
    (∀ a, a ≠ aL5Sig1 → ρ.arr a = τ0.arr a) ∧ ρ.pos = τ0.pos
  obtain ⟨τc, c_in, hrin, hcin, hIin⟩ := rep_inv (E := E) (s := l5SigInner) (c := l5J) (n := l5SigN) (σ := τb)
    (by simp [τb, τa, rNt]; omega) 72 Iin
    ⟨by simp [τb, τa, rPt], by simp [τb, τa, rZt], by simp [τb, τa, rVt],
     by simp [τb, τa], by simp [τb, τa, rUt],
     fun _ h => by simp [sigStep] at h, by simp [τb, sigStep], fun _ _ => rfl, rfl⟩
    (by
      intro k hk ρ ⟨rPρ, rZρ, rVρ, rDρ, rUρ, hA1ρ, rNxtρ, haρ, hpρ⟩
      have hkL : k < L.length := by simp [τb, τa, rNt] at hk; exact hk
      set e := L[k]
      have he_lt : e < (j + 1) * Z :=
        sigFold_elem_lt m j (cs.take i) (hnd.sublist (List.take_sublist i cs))
          (fun x hx => hlt x (List.mem_of_mem_take hx)) (List.getElem_mem hkL)
      have hstep_succ : sigStep B j c_i (L.take (k + 1)) =
          sigStep B j c_i (L.take k) ++ (if e / Z < j then [e, e + Z + 2 ^ c_i * B, e + Z + 2 ^ c_i * B + 2 ^ c_i] else [e]) := by
        unfold sigStep
        rw [List.take_succ_eq_append_getElem hkL, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
      have hout_sub : (sigStep B j c_i (L.take (k + 1))).length ≤ maxLen := by
        have h1 : (sigStep B j c_i (L.take (k + 1))).length ≤ (sigStep B j c_i L).length := by
          unfold sigStep
          let f : ℕ → List ℕ := fun e =>
            if e / (B * B) < j then [e, e + B * B + 2 ^ c_i * B, e + B * B + 2 ^ c_i * B + 2 ^ c_i] else [e]
          change ((L.take (k + 1)).flatMap f).length ≤ (L.flatMap f).length
          have hcat : (L.take (k + 1)).flatMap f ++ (L.drop (k + 1)).flatMap f = L.flatMap f := by
            rw [← List.flatMap_append, List.take_append_drop]
          have hlen := congrArg List.length hcat
          rw [List.length_append] at hlen; omega
        exact h1.trans hLnext_le
      set ρ0 := ρ.set l5J k
      have he_arr : ρ0.arr aL5Sig0 k = e := by
        rw [show ρ0.arr aL5Sig0 = τ0.arr aL5Sig0 from haρ aL5Sig0 (by decide)]; exact hA0t k hkL
      obtain ⟨ρ', c', hstep, hc', hA1', hNxt', hfr', ha', hp'⟩ :=
        l5SigInner_den (E := E) m j c_i k e maxLen (sigStep B j c_i (L.take k)) ρ0
          hw hmw hci_lt hZw hAmax hA he_lt (lt_of_lt_of_le hkL hLle)
          (by simpa [B, Z, ← hstep_succ] using hout_sub)
          (by simp [ρ0, rPρ, B]) (by simp [ρ0, rZρ, Z, B]) (by simp [ρ0, rVρ]) (by simp [ρ0, rDρ])
          (by simp [ρ0]) (by simp [ρ0, rNxtρ]) he_arr (ArrL.set hA1ρ _ _)
      refine ⟨ρ', c', hstep, hc',
        by rw [hfr' l5PowM (by decide +kernel)]; simp [ρ0, rPρ],
        by rw [hfr' l5Z (by decide +kernel)]; simp [ρ0, rZρ],
        by rw [hfr' l5V (by decide +kernel)]; simp [ρ0, rVρ],
        by rw [hfr' l5D (by decide +kernel)]; simp [ρ0, rDρ],
        by rw [hfr' l5U (by decide +kernel)]; simp [ρ0, rUρ],
        by rw [hstep_succ]; exact hA1',
        by rw [hstep_succ]; exact hNxt',
        fun a ha'' => by rw [ha' a ha'']; exact haρ a ha'',
        by rw [hp']; exact hpρ⟩)
  have rNb : τb.reg l5SigN = L.length := by simp [τb, τa, rNt]
  rw [rNb] at hrin hcin hIin
  set τd := τc.set l5J L.length
  have htakeL : L.take L.length = L := List.take_length
  dsimp only [Iin] at hIin; rw [htakeL] at hIin
  have hLnext_lt : ∀ e ∈ sigStep B j c_i L, e < 2 ^ E.w := fun e he => by
    rw [← hLnext_eq] at he
    have h1 := sigFold_elem_lt m j (cs.take (i + 1)) (hnd.sublist (List.take_sublist (i + 1) cs))
      (fun x hx => hlt x (List.mem_of_mem_take hx)) he
    have h2 : (j + 1) * Z ≤ (j + 2) * Z := Nat.mul_le_mul_right Z (by omega)
    exact lt_trans h1 (lt_of_le_of_lt h2 hZw)
  obtain ⟨τe, c_cp, hcp, hccp, hA0e, hfre, hae, hpe⟩ :=
    l5SigCopyBack_den (E := E) maxLen (sigStep B j c_i L) τd hA hw hAmax hLnext_le hLnext_lt
      (ArrL.set hIin.2.2.2.2.2.1 _ _) (by simp [τd, hIin.2.2.2.2.2.2.1])
  set τf := τe.set l5SigN (sigStep B j c_i L).length
  have sf_asg : den E (.asg l5SigN (.r l5SigNxt)) τe = (.ok τf, 2) :=
    al_asg rfl (by
      have : τe.reg l5SigNxt = (sigStep B j c_i L).length := by
        rw [hfre l5SigNxt (by decide)]; simp [τd, hIin.2.2.2.2.2.2.1]
      simp [ev, this, Nat.mod_eq_of_lt (by omega : (sigStep B j c_i L).length < 2 ^ E.w)])
  have hall_step := den_seq sa (den_seq sb (den_seq hrin (den_seq hcp sf_asg)))
  refine ⟨τf, _, hall_step, by omega,
    by simp [τf, hfre l5PowM (by decide), τd, hIin.1],
    by simp [τf, hfre l5Z (by decide), τd, hIin.2.1],
    by simp [τf, hfre l5U (by decide), τd, hIin.2.2.2.2.1],
    by simp [τf, hfre l5V (by decide), τd, hIin.2.2.1],
    by rw [hLnext_eq]; exact ArrL.set hA0e _ _,
    by rw [hLnext_eq]; simp [τf],
    fun a h0 h1 => by rw [show τf.arr a = τe.arr a from rfl, hae a h0,
      show τd.arr a = τc.arr a from rfl, hIin.2.2.2.2.2.2.2.1 a h1],
    by rw [show τf.pos = τe.pos from rfl, hpe]; exact hIin.2.2.2.2.2.2.2.2⟩

/-- Full Word-RAM correctness + cost bound for `l5SignedC aCoords`: generates exact duplicate-free
`sigOut (2^m) j cs` in `aL5Sig0[0..l5SigN)`. -/
theorem l5SignedC_den (aCoords m j : ℕ) (cs : List ℕ) (σ : St)
    (hne0 : aCoords ≠ aL5Sig0) (hne1 : aCoords ≠ aL5Sig1)
    (hA : 1 ≤ E.A) (hw : 1 ≤ E.w) (hmw : m < E.w)
    (hnd : cs.Nodup) (hlt : ∀ c ∈ cs, c < m)
    (hZw : (j + 2) * (2 ^ m * 2 ^ m) < 2 ^ E.w)
    (hAmax : E.A * ((∑ r ∈ range (j + 1), cs.length.choose r * 2 ^ r) + 2) ≤ 2 ^ (E.w - 1))
    (hAcs : E.A * (cs.length + 1) ≤ 2 ^ (E.w - 1))
    (rPow : σ.reg l5PowM = 2 ^ m) (rU : σ.reg l5U = cs.length) (rV : σ.reg l5V = j)
    (hArr : ArrL aCoords cs σ) :
    ∃ τ c_st, den E (l5SignedC aCoords) σ = (.ok τ, c_st) ∧
      c_st ≤ (cs.length + 1) * (100 * (∑ r ∈ range (j + 1), cs.length.choose r * 2 ^ r) + 40) + 40 ∧
      ArrL aL5Sig0 (sigOut (2 ^ m) j cs) τ ∧ τ.reg l5SigN = (sigOut (2 ^ m) j cs).length ∧
      (∀ y, y ∉ wr (l5SignedC aCoords) → τ.reg y = σ.reg y) ∧
      (∀ a, a ≠ aL5Sig0 → a ≠ aL5Sig1 → τ.arr a = σ.arr a) ∧ τ.pos = σ.pos := by
  set B := 2 ^ m
  set Z := B * B
  set maxLen := ∑ r ∈ range (j + 1), cs.length.choose r * 2 ^ r
  have h1w : 1 < 2 ^ E.w := lt_of_lt_of_le (by norm_num) (Nat.pow_le_pow_right (by norm_num) hw)
  have hB_pos : 0 < B := Nat.two_pow_pos m
  have hZ_pos : 0 < Z := Nat.mul_pos hB_pos hB_pos
  have hB_lt : B < 2 ^ E.w := Nat.pow_lt_pow_right (by norm_num) hmw
  have hZ_lt : Z < 2 ^ E.w := lt_of_le_of_lt (Nat.le_mul_of_pos_left Z (by omega : 0 < j + 2)) hZw
  have hmax_lt : maxLen + 1 < 2 ^ E.w := by
    have h1 : maxLen + 2 ≤ 2 ^ (E.w - 1) := le_trans (Nat.le_mul_of_pos_left _ hA) hAmax
    have h2 : 2 ^ (E.w - 1) < 2 ^ E.w := Nat.pow_lt_pow_right (by norm_num) (by omega)
    omega
  have hcs_lt : cs.length < 2 ^ E.w := by
    have h1 : cs.length + 1 ≤ 2 ^ (E.w - 1) := le_trans (Nat.le_mul_of_pos_left _ hA) hAcs
    have h2 : 2 ^ (E.w - 1) < 2 ^ E.w := Nat.pow_lt_pow_right (by norm_num) (by omega)
    omega
  have hA1 : E.A * (0 + 1) ≤ 2 ^ (E.w - 1) := le_trans (Nat.mul_le_mul_left _ (by omega)) hAmax
  set σ1 := σ.set l5Z Z
  have e1 : den E (.asg l5Z (.bin .mul (.r l5PowM) (.r l5PowM))) σ = (.ok σ1, 4) := by
    simpa [ecost, cc] using al_asg (E := E) (σ := σ) (x := l5Z) (e := .bin .mul (.r l5PowM) (.r l5PowM))
      (v := Z) rfl (by simp only [ev, rPow, Nat.mod_eq_of_lt hB_lt]; rw [opv_mul hZ_lt, Nat.mod_eq_of_lt hZ_lt])
  set σ2 := σ1.setA aL5Sig0 0 0
  have e2 : den E (.sto aL5Sig0 (.k 0) (.k 0)) σ1 = (.ok σ2, 5) := by
    simp only [den, sf, ev, Nat.zero_mod, hA1, decide_true, Bool.and_self, ↓reduceIte, ecost, cc, σ2]
  set σ3 := σ2.set l5SigN 1
  have e3 : den E (.asg l5SigN (.k 1)) σ2 = (.ok σ3, 4) := by
    simpa [ecost, cc] using al_asg (E := E) (σ := σ2) (x := l5SigN) (e := .k 1) (v := 1) rfl (by simp [ev, Nat.mod_eq_of_lt h1w])
  let Iout : ℕ → St → Prop := fun i τ =>
    τ.reg l5PowM = B ∧ τ.reg l5Z = Z ∧ τ.reg l5U = cs.length ∧ τ.reg l5V = j ∧
    ArrL aL5Sig0 (sigFold B j (cs.take i)) τ ∧ τ.reg l5SigN = (sigFold B j (cs.take i)).length ∧
    (∀ a, a ≠ aL5Sig0 → a ≠ aL5Sig1 → τ.arr a = σ.arr a) ∧ τ.pos = σ.pos
  obtain ⟨τ1, c1, hrep1, hc1, hI1⟩ := rep_inv (E := E)
    (s := .seq (.asg l5D (.bin .shl (.k 1) (.ld aCoords (.r l5I))))
      (.seq (.asg l5SigNxt (.k 0)) (.seq (.rep l5J l5SigN l5SigInner)
      (.seq (.rep l5J l5SigNxt (.sto aL5Sig0 (.r l5J) (.ld aL5Sig1 (.r l5J))))
            (.asg l5SigN (.r l5SigNxt))))))
    (c := l5I) (n := l5U) (σ := σ3)
    (by simp [σ3, σ2, σ1, rU, hcs_lt]) (95 * maxLen + 35) Iout
    ⟨by simp [σ3, σ2, σ1, rPow], by simp [σ3, σ2, σ1], by simp [σ3, σ2, σ1, rU], by simp [σ3, σ2, σ1, rV],
     fun k hk => by simp [sigFold] at hk; subst hk; simp [σ3, σ2, sigFold],
     by simp [σ3, sigFold], fun a h0 _ => by rw [show σ3.arr a = σ2.arr a from rfl, l5_setA_arr_ne _ _ _ h0]; rfl, rfl⟩
    (by
      intro i hi τ ⟨rPt, rZt, rUt, rVt, hA0t, rNt, ha, hp⟩
      have hics : i < cs.length := by simp [σ3, σ2, σ1, rU] at hi; exact hi
      set τ0 := τ.set l5I i
      have hArr0 : ArrL aCoords cs τ0 := fun k hk => by
        rw [show τ0.arr aCoords = σ.arr aCoords from ha aCoords hne0 hne1]; exact hArr k hk
      obtain ⟨τ', c', hst, hc', rP', rZ', rU', rV', hA0', rN', ha', hp'⟩ :=
        l5SigOuterStep_den (E := E) aCoords m j i cs τ0 hne0 hne1 hA hw hmw hnd hlt hics hZw hAmax hAcs
          (by simp [τ0, rPt, B]) (by simp [τ0, rZt, Z, B]) (by simp [τ0, rUt]) (by simp [τ0, rVt]) (by simp [τ0])
          (ArrL.set hA0t _ _) (by simp [τ0, rNt, B]) hArr0
      exact ⟨τ', c', hst, hc', rP', rZ', rU', rV', hA0', rN',
        fun a h0 h1 => by rw [ha' a h0 h1]; exact ha a h0 h1, by rw [hp']; exact hp⟩)
  have hU3 : σ3.reg l5U = cs.length := by simp [σ3, σ2, σ1, rU]
  rw [hU3] at hrep1 hc1 hI1
  set τ2 := τ1.set l5I cs.length
  have htake_all : cs.take cs.length = cs := List.take_length
  dsimp only [Iout] at hI1; rw [htake_all] at hI1
  set Lfull := sigFold B j cs
  have hLfull_le : Lfull.length ≤ maxLen := sigFold_length_le m j cs hnd hlt
  set τ3 := τ2.set l5SigNxt 0
  have ef0 : den E (.asg l5SigNxt (.k 0)) τ2 = (.ok τ3, 2) := by simp [den, ev, sf, ecost, τ3]
  let filtFn : ℕ → Option ℕ := fun e => if e / Z = j then some (e % Z) else none
  let Ifilt : ℕ → St → Prop := fun k ρ =>
    ρ.reg l5Z = Z ∧ ρ.reg l5V = j ∧
    ArrL aL5Sig1 ((Lfull.take k).filterMap filtFn) ρ ∧
    ρ.reg l5SigNxt = ((Lfull.take k).filterMap filtFn).length ∧
    (∀ a, a ≠ aL5Sig1 → ρ.arr a = τ2.arr a) ∧ ρ.pos = σ.pos
  obtain ⟨τ4, c_flt, hrflt, hcflt, hIflt⟩ := rep_inv (E := E)
    (s := .seq (.asg l5E (.ld aL5Sig0 (.r l5J))) (.seq (.asg l5G (.bin .div (.r l5E) (.r l5Z)))
      (.ite (.r l5G) (.r l5V) .skip (.ite (.r l5V) (.r l5G) .skip
        (.seq (.sto aL5Sig1 (.r l5SigNxt) (.bin .rem (.r l5E) (.r l5Z)))
              (.asg l5SigNxt (.bin .add (.r l5SigNxt) (.k 1))))))))
    (c := l5J) (n := l5SigN) (σ := τ3)
    (by simp [τ3, τ2, hI1.2.2.2.2.2.1]; omega) 40 Ifilt
    ⟨by simp [τ3, τ2, hI1.2.1], by simp [τ3, τ2, hI1.2.2.2.1],
     fun _ h => by simp at h, by simp [τ3], fun _ _ => rfl, hI1.2.2.2.2.2.2.2⟩
    (by
      intro k hk ρ ⟨rZρ, rVρ, hA1ρ, rNxtρ, haρ, hpρ⟩
      have hkL : k < Lfull.length := by simp [τ3, τ2, hI1.2.2.2.2.2.1] at hk; exact hk
      set e := Lfull[k]
      have he_lt : e < (j + 1) * Z := sigFold_elem_lt m j cs hnd hlt (List.getElem_mem hkL)
      set outPre := (Lfull.take k).filterMap filtFn
      have hout_le : outPre.length ≤ k := by
        calc outPre.length ≤ (Lfull.take k).length := List.length_filterMap_le _ _
          _ ≤ k := List.length_take_le k Lfull
      have hfm_succ : (Lfull.take (k + 1)).filterMap filtFn =
          outPre ++ if e / Z = j then [e % Z] else [] := by
        rw [List.take_succ_eq_append_getElem hkL, List.filterMap_append]
        simp only [List.filterMap_cons, List.filterMap_nil, outPre, filtFn, e]
        split_ifs <;> rfl
      set ρ0 := ρ.set l5J k
      have he_arr : ρ0.arr aL5Sig0 k = e := by
        rw [show ρ0.arr aL5Sig0 = τ2.arr aL5Sig0 from haρ aL5Sig0 (by decide)]
        exact hI1.2.2.2.2.1 k hkL
      obtain ⟨ρ', c', hst, hc', rZ', rV', hA1', rNxt', ha', hp'⟩ :=
        l5SigFiltStep_den (E := E) m j k e maxLen outPre ρ0 hA hw hZw hAmax he_lt
          (lt_of_lt_of_le hkL hLfull_le) hout_le (by simp [ρ0, rZρ, Z, B]) (by simp [ρ0, rVρ])
          (by simp [ρ0]) (by simp [ρ0, rNxtρ]) he_arr (ArrL.set hA1ρ _ _)
      exact ⟨ρ', c', hst, hc', rZ', rV', by rw [hfm_succ]; simpa [Z, B] using hA1',
        by rw [hfm_succ]; simpa [Z, B] using rNxt',
        fun a ha'' => by rw [ha' a ha'']; exact haρ a ha'', by rw [hp']; exact hpρ⟩)
  have rN3 : τ3.reg l5SigN = Lfull.length := by simp [τ3, τ2, hI1.2.2.2.2.2.1]
  rw [rN3] at hrflt hcflt hIflt
  set τ5 := τ4.set l5J Lfull.length
  have htake_full : (Lfull.take Lfull.length).filterMap filtFn = sigOut B j cs := by
    rw [List.take_length]; rfl
  dsimp only [Ifilt] at hIflt; rw [htake_full] at hIflt
  have hout_le_full : (sigOut B j cs).length ≤ maxLen :=
    (List.length_filterMap_le _ _).trans hLfull_le
  have hout_lt_w : ∀ w ∈ sigOut B j cs, w < 2 ^ E.w := fun w hw => by
    obtain ⟨e, _, hfm⟩ := List.mem_filterMap.mp hw
    split_ifs at hfm; simp only [Option.some.injEq] at hfm; subst hfm
    exact lt_trans (Nat.mod_lt e hZ_pos) hZ_lt
  obtain ⟨τ6, c_cp2, hcp2, hccp2, hA0_fin, hfr6, ha6, hp6⟩ :=
    l5SigCopyBack_den (E := E) maxLen (sigOut B j cs) τ5 hA hw hAmax hout_le_full hout_lt_w
      (ArrL.set hIflt.2.2.1 _ _) (by simp [τ5, hIflt.2.2.2.1])
  set τ7 := τ6.set l5SigN (sigOut B j cs).length
  have efin : den E (.asg l5SigN (.r l5SigNxt)) τ6 = (.ok τ7, 2) :=
    al_asg rfl (by
      have : τ6.reg l5SigNxt = (sigOut B j cs).length := by
        rw [hfr6 l5SigNxt (by decide)]; simp [τ5, hIflt.2.2.2.1]
      simp [ev, this, Nat.mod_eq_of_lt (by omega : (sigOut B j cs).length < 2 ^ E.w)])
  have hall : den E (l5SignedC aCoords) σ = (.ok τ7, _) :=
    den_seq e1 (den_seq e2 (den_seq e3 (den_seq hrep1 (den_seq ef0 (den_seq hrflt (den_seq hcp2 efin))))))
  refine ⟨τ7, _, hall, ?_, ArrL.set hA0_fin _ _, by simp [τ7],
    fun y hy => den_frame (E := E) (l5SignedC aCoords) σ τ7 (by rw [hall]) y hy,
    fun a h0 h1 => by rw [show τ7.arr a = τ6.arr a from rfl, ha6 a h0,
      show τ5.arr a = τ4.arr a from rfl, hIflt.2.2.2.2.1 a h1,
      show τ2.arr a = τ1.arr a from rfl, hI1.2.2.2.2.2.2.1 a h0 h1],
    by rw [show τ7.pos = τ6.pos from rfl, hp6]; exact hIflt.2.2.2.2.2⟩
  have hlen_bound : (sigOut B j cs).length ≤ maxLen := hout_le_full
  nlinarith

end SignedExec

end SS.Fast.Impl.HL

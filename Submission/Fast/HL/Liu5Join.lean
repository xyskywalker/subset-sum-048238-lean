import Submission.Fast.HL.Liu5SideBij

/-!
# Liu §5 Word-RAM Oriented Join (`HL/Liu5Join.lean`)

Given the left retained records `(aL5RLKey, aL5RLDat)[0..l5LenL)` and right retained records
`(aL5RRKey, aL5RRDat)[0..l5LenR)` built by `l5SideC`:
1. Packs every right record into `aL5JKey[j] := ((kR % P) * keySpan + kR) * rCap + j`
   where `keySpan = 5 * W + Tgt + 2` and `rCap = lenR + 1`, and sorts `aL5JKey` via `sortC`.
2. For each left record `i < lenL` (`kL = aL5RLKey[i]`, `remL = kL % P`):
   runs 4 `bsC aL5JKey` queries to locate the two disjoint colliding nonzero-discrepancy slices
     `[lo1, hi1)` (`kR % P = remL ∧ kR < kL`) and `[lo2, hi2)` (`kR % P = remL ∧ kL < kR`).
3. Enforces the online cap `l5Tot ≤ l5Cap`: if `cap < l5Tot + (hi1 - lo1) + (hi2 - lo2)`, sets
   `l5Tot := cap + 1`; otherwise scans both ranges, advancing `l5Tot := l5Tot + 1` per pair,
   testing bitwise `binAddOK` on both halves of `M`, and appending packed alias class words
     `clWord = (((uIdx * 2^m + vIdx) * 2^m + zM) * 2^(n - 3*m) + bM)`
   into `aL5Fnd[l5Fnd++]`.

Exports:
- `l5JoinC`, `l5JoinC_wfB`
- `decodeClWord`, `decodeClWord_inj`
- `l5JoinC_den`: exact amortized worst-case cost, online-budget soundness, and uncapped completeness
- `l5Join_spec`: full bridge to `Liu5.l5CollPairs` and `Liu5.l5TrialFound`.
-/

open Finset SS.Fast SS.Fast.Liu5

namespace SS.Fast.Impl.HL

/-! ## 1. Pure Key Packing, Disjoint 2-Range Slice, `clWord` Codec, and `joinAccum` -/

/-- Packed right-side join key `((kR % P) * keySpan + kR) * rCap + j`. -/
def jKeyFn (P keySpan rCap kR j : ℕ) : ℕ :=
  ((kR % P) * keySpan + kR) * rCap + j

/-- Unsorted list of packed right-side join keys for `recsR`. -/
def jKeysRaw (P keySpan : ℕ) (recsR : List (ℕ × ℕ)) : List ℕ :=
  let rCap := recsR.length + 1
  (List.range recsR.length).map fun j => jKeyFn P keySpan rCap (recsR.getD j (0, 0)).1 j

theorem jKeyFn_div_mod {P keySpan rCap kR j : ℕ} (hks : kR < keySpan) (hj : j < rCap) :
    let w := jKeyFn P keySpan rCap kR j
    w % rCap = j ∧ (w / rCap) % keySpan = kR ∧ (w / rCap) / keySpan = kR % P := by
  have hr_pos : 0 < rCap := by omega
  have hks_pos : 0 < keySpan := by omega
  have hdiv : jKeyFn P keySpan rCap kR j / rCap = (kR % P) * keySpan + kR := by
    unfold jKeyFn
    rw [show ((kR % P) * keySpan + kR) * rCap + j = j + rCap * ((kR % P) * keySpan + kR) by ring,
        Nat.add_mul_div_left _ _ hr_pos, Nat.div_eq_of_lt hj, zero_add]
  refine ⟨?_, ?_, ?_⟩
  · unfold jKeyFn; rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hj]
  · rw [hdiv, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hks]
  · rw [hdiv, show (kR % P) * keySpan + kR = kR + keySpan * (kR % P) by ring,
        Nat.add_mul_div_left _ _ hks_pos, Nat.div_eq_of_lt hks, zero_add]

theorem jKeysRaw_nodup (P keySpan : ℕ) (recsR : List (ℕ × ℕ)) :
    (jKeysRaw P keySpan recsR).Nodup := by
  unfold jKeysRaw
  refine List.Nodup.map_on (fun idx1 hidx1 idx2 hidx2 heq => ?_) (List.nodup_range (n := recsR.length))
  have h1 : idx1 < recsR.length := List.mem_range.mp hidx1
  have h2 : idx2 < recsR.length := List.mem_range.mp hidx2
  have hm := congrArg (fun v => v % (recsR.length + 1)) heq
  dsimp only [jKeyFn] at hm
  rw [Nat.mul_add_mod_self_right, Nat.mul_add_mod_self_right,
      Nat.mod_eq_of_lt (by omega : idx1 < recsR.length + 1),
      Nat.mod_eq_of_lt (by omega : idx2 < recsR.length + 1)] at hm
  exact hm

private theorem filter_lt_len_mono (L : List ℕ) {u v : ℕ} (huv : u ≤ v) :
    (L.filter (· < u)).length ≤ (L.filter (· < v)).length := by
  induction L with
  | nil => simp
  | cons a l ih =>
    simp only [List.filter_cons, decide_eq_true_eq]
    split_ifs with h1 h2
    · simp only [List.length_cons]; omega
    · omega
    · simp only [List.length_cons]; omega
    · exact ih

/-- Exact 4-query `bsC` slice characterization for colliding nonzero-discrepancy right records. -/
theorem l5JoinSlice_spec {P keySpan : ℕ} {recsR : List (ℕ × ℕ)} {J : List ℕ}
    (hJperm : J.Perm (jKeysRaw P keySpan recsR)) (hJsort : J.Pairwise (· ≤ ·))
    (hKlt : ∀ r ∈ recsR, r.1 < keySpan)
    {kL : ℕ} (hkL : kL < keySpan) :
    let rCap := recsR.length + 1
    let remL := kL % P
    let lo1 := (J.filter (· < (remL * keySpan) * rCap)).length
    let hi1 := (J.filter (· < (remL * keySpan + kL) * rCap)).length
    let lo2 := (J.filter (· < (remL * keySpan + kL + 1) * rCap)).length
    let hi2 := (J.filter (· < ((remL + 1) * keySpan) * rCap)).length
    let slice := (J.drop lo1).take (hi1 - lo1) ++ (J.drop lo2).take (hi2 - lo2)
    lo1 ≤ hi1 ∧ hi1 ≤ lo2 ∧ lo2 ≤ hi2 ∧ hi2 ≤ J.length ∧
    slice.Nodup ∧
    (∀ w, w ∈ slice ↔ ∃ j < recsR.length,
      w = jKeyFn P keySpan rCap (recsR.getD j (0, 0)).1 j ∧
      (recsR.getD j (0, 0)).1 % P = remL ∧ (recsR.getD j (0, 0)).1 ≠ kL) := by
  intro rCap remL lo1 hi1 lo2 hi2 slice
  have hJnd : J.Nodup := hJperm.nodup_iff.mpr (jKeysRaw_nodup P keySpan recsR)
  have hr_pos : 0 < rCap := by omega
  have hmem_J : ∀ w, w ∈ J ↔ ∃ j < recsR.length, w = jKeyFn P keySpan rCap (recsR.getD j (0, 0)).1 j := by
    intro w; rw [hJperm.mem_iff]; simp only [jKeysRaw, List.mem_map, List.mem_range]
    exact ⟨fun ⟨j, hj, h⟩ => ⟨j, hj, h.symm⟩, fun ⟨j, hj, h⟩ => ⟨j, hj, h.symm⟩⟩
  have hlo1_hi1 : lo1 ≤ hi1 := filter_lt_len_mono J (Nat.mul_le_mul_right _ (by omega))
  have hhi1_lo2 : hi1 ≤ lo2 := filter_lt_len_mono J (Nat.mul_le_mul_right _ (by omega))
  have hlo2_hi2 : lo2 ≤ hi2 := filter_lt_len_mono J (Nat.mul_le_mul_right _ (by
    have : (remL + 1) * keySpan = remL * keySpan + keySpan := by ring
    omega))
  have hhi2_le : hi2 ≤ J.length := List.length_filter_le _ _
  have hmem_seg : ∀ a b (_hab : a ≤ b) (hb : b ≤ J.length) (x : ℕ),
      x ∈ (J.drop a).take (b - a) ↔ ∃ p, ∃ (hp : a ≤ p ∧ p < b), J[p]'(by omega) = x := by
    intro a b hab hb x
    constructor
    · intro hx
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
      rw [List.length_take, List.length_drop] at hi
      have hi' : i < b - a := by omega
      rw [List.getElem_take, List.getElem_drop]
      exact ⟨a + i, ⟨by omega, by omega⟩, rfl⟩
    · rintro ⟨p, ⟨hap, hpb⟩, rfl⟩
      have hi : p - a < ((J.drop a).take (b - a)).length := by
        rw [List.length_take, List.length_drop]; omega
      have hget : ((J.drop a).take (b - a))[p - a]'hi = J[p]'(by omega) := by
        rw [List.getElem_take, List.getElem_drop]; congr 1; omega
      rw [← hget]; exact List.getElem_mem hi
  have hseg_nd : ∀ a b, ((J.drop a).take (b - a)).Nodup := fun a b => hJnd.drop.take
  have hdisj : ∀ w1 ∈ (J.drop lo1).take (hi1 - lo1), ∀ w2 ∈ (J.drop lo2).take (hi2 - lo2), w1 ≠ w2 := by
    intro w1 hw1 w2 hw2 heqw
    subst heqw
    obtain ⟨p1, ⟨_, hp1⟩, rfl⟩ := (hmem_seg lo1 hi1 hlo1_hi1 (by omega) w1).mp hw1
    obtain ⟨p2, ⟨hp2, _⟩, heq⟩ := (hmem_seg lo2 hi2 hlo2_hi2 hhi2_le _).mp hw2
    have := (List.Nodup.getElem_inj_iff hJnd).mp heq; omega
  have hnd_sl : slice.Nodup := List.nodup_append.mpr ⟨hseg_nd lo1 hi1, hseg_nd lo2 hi2, hdisj⟩
  have hdiv_lt : ∀ w X : ℕ, w < X * rCap ↔ w / rCap < X := fun w X =>
    ⟨fun h => Nat.div_lt_of_lt_mul (by rwa [mul_comm]),
     fun h => by
      have h1 := Nat.div_add_mod w rCap
      have h2 := Nat.mod_lt w hr_pos
      have h3 : (w / rCap + 1) * rCap ≤ X * rCap := Nat.mul_le_mul_right rCap h
      have h4 : (w / rCap + 1) * rCap = rCap * (w / rCap) + rCap := by ring
      omega⟩
  refine ⟨hlo1_hi1, hhi1_lo2, hlo2_hi2, hhi2_le, hnd_sl, fun w => ?_⟩
  rw [List.mem_append, hmem_seg lo1 hi1 hlo1_hi1 (by omega), hmem_seg lo2 hi2 hlo2_hi2 hhi2_le]
  constructor
  · rintro (⟨p, ⟨hp1, hp2⟩, rfl⟩ | ⟨p, ⟨hp1, hp2⟩, rfl⟩)
    · have hp : p < J.length := by omega
      have hge := (not_iff_not.mpr (l5_sorted_lt_iff hJsort ((remL * keySpan) * rCap) hp)).mpr (by omega)
      have hlt := (l5_sorted_lt_iff hJsort ((remL * keySpan + kL) * rCap) hp).mpr hp2
      push Not at hge
      obtain ⟨j, hj, hJe⟩ := (hmem_J J[p]).mp (List.getElem_mem hp)
      have hkR_lt : (recsR.getD j (0, 0)).1 < keySpan := by
        rw [List.getD_eq_getElem _ _ hj]; exact hKlt _ (List.getElem_mem hj)
      have hdm := jKeyFn_div_mod (P := P) hkR_lt (by omega : j < rCap)
      have hdiv_eq : J[p] / rCap = ((recsR.getD j (0, 0)).1 % P) * keySpan + (recsR.getD j (0, 0)).1 := by
        rw [hJe]; unfold jKeyFn
        rw [show ((recsR.getD j (0, 0)).1 % P * keySpan + (recsR.getD j (0, 0)).1) * rCap + j =
            j + rCap * ((recsR.getD j (0, 0)).1 % P * keySpan + (recsR.getD j (0, 0)).1) by ring,
            Nat.add_mul_div_left _ _ hr_pos, Nat.div_eq_of_lt (by omega : j < rCap), zero_add]
      have hlo_div : remL * keySpan ≤ J[p] / rCap := by
        by_contra hlt'; push Not at hlt'; exact absurd ((hdiv_lt _ _).mpr hlt') (not_lt.mpr hge)
      have hhi_div : J[p] / rCap < remL * keySpan + kL := (hdiv_lt _ _).mp hlt
      rw [hdiv_eq] at hlo_div hhi_div
      have hrem_eq : (recsR.getD j (0, 0)).1 % P = remL := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with h1 | h2
        · have : ((recsR.getD j (0, 0)).1 % P + 1) * keySpan ≤ remL * keySpan := Nat.mul_le_mul_right _ h1
          nlinarith
        · have : (remL + 1) * keySpan ≤ ((recsR.getD j (0, 0)).1 % P) * keySpan := Nat.mul_le_mul_right _ h2
          nlinarith
      rw [hrem_eq] at hhi_div
      exact ⟨j, hj, hJe, hrem_eq, by omega⟩
    · have hp : p < J.length := by omega
      have hge := (not_iff_not.mpr (l5_sorted_lt_iff hJsort ((remL * keySpan + kL + 1) * rCap) hp)).mpr (by omega)
      have hlt := (l5_sorted_lt_iff hJsort (((remL + 1) * keySpan) * rCap) hp).mpr hp2
      push Not at hge
      obtain ⟨j, hj, hJe⟩ := (hmem_J J[p]).mp (List.getElem_mem hp)
      have hkR_lt : (recsR.getD j (0, 0)).1 < keySpan := by
        rw [List.getD_eq_getElem _ _ hj]; exact hKlt _ (List.getElem_mem hj)
      have hdiv_eq : J[p] / rCap = ((recsR.getD j (0, 0)).1 % P) * keySpan + (recsR.getD j (0, 0)).1 := by
        rw [hJe]; unfold jKeyFn
        rw [show ((recsR.getD j (0, 0)).1 % P * keySpan + (recsR.getD j (0, 0)).1) * rCap + j =
            j + rCap * ((recsR.getD j (0, 0)).1 % P * keySpan + (recsR.getD j (0, 0)).1) by ring,
            Nat.add_mul_div_left _ _ hr_pos, Nat.div_eq_of_lt (by omega : j < rCap), zero_add]
      have hlo_div : remL * keySpan + kL + 1 ≤ J[p] / rCap := by
        by_contra hlt'; push Not at hlt'; exact absurd ((hdiv_lt _ _).mpr hlt') (not_lt.mpr hge)
      have hhi_div : J[p] / rCap < (remL + 1) * keySpan := (hdiv_lt _ _).mp hlt
      rw [hdiv_eq] at hlo_div hhi_div
      have hrem_eq : (recsR.getD j (0, 0)).1 % P = remL := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with h1 | h2
        · have : ((recsR.getD j (0, 0)).1 % P + 1) * keySpan ≤ remL * keySpan := Nat.mul_le_mul_right _ h1
          nlinarith
        · have : (remL + 1) * keySpan ≤ ((recsR.getD j (0, 0)).1 % P) * keySpan := Nat.mul_le_mul_right _ h2
          nlinarith
      rw [hrem_eq] at hlo_div
      exact ⟨j, hj, hJe, hrem_eq, by omega⟩
  · rintro ⟨j, hj, rfl, hrem, hne⟩
    have hwJ : jKeyFn P keySpan rCap (recsR.getD j (0, 0)).1 j ∈ J := (hmem_J _).mpr ⟨j, hj, rfl⟩
    obtain ⟨p, hp, hpEq⟩ := List.getElem_of_mem hwJ
    have hkR_lt : (recsR.getD j (0, 0)).1 < keySpan := by
      rw [List.getD_eq_getElem _ _ hj]; exact hKlt _ (List.getElem_mem hj)
    have hdiv_eq : J[p] / rCap = remL * keySpan + (recsR.getD j (0, 0)).1 := by
      rw [hpEq, ← hrem]; unfold jKeyFn
      rw [show ((recsR.getD j (0, 0)).1 % P * keySpan + (recsR.getD j (0, 0)).1) * rCap + j =
          j + rCap * ((recsR.getD j (0, 0)).1 % P * keySpan + (recsR.getD j (0, 0)).1) by ring,
          Nat.add_mul_div_left _ _ hr_pos, Nat.div_eq_of_lt (by omega : j < rCap), zero_add]
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · left
      refine ⟨p, ⟨?_, ?_⟩, hpEq⟩
      · by_contra h1; push Not at h1
        have h2 := (hdiv_lt _ _).mp ((l5_sorted_lt_iff hJsort ((remL * keySpan) * rCap) hp).mpr h1)
        rw [hdiv_eq] at h2; omega
      · exact (l5_sorted_lt_iff hJsort ((remL * keySpan + kL) * rCap) hp).mp
          ((hdiv_lt _ _).mpr (by rw [hdiv_eq]; omega))
    · right
      refine ⟨p, ⟨?_, ?_⟩, hpEq⟩
      · by_contra h1; push Not at h1
        have h2 := (hdiv_lt _ _).mp ((l5_sorted_lt_iff hJsort ((remL * keySpan + kL + 1) * rCap) hp).mpr h1)
        rw [hdiv_eq] at h2; omega
      · exact (l5_sorted_lt_iff hJsort (((remL + 1) * keySpan) * rCap) hp).mp
          ((hdiv_lt _ _).mpr (by rw [hdiv_eq]; have h1 : (remL + 1) * keySpan = remL * keySpan + keySpan := by ring
                                 omega))

/-- Lightweight structural validity of a packed record `(key, dat)` for `l5JoinC`. -/
def L5RecValid (B extLim keySpan : ℕ) (r : ℕ × ℕ) : Prop :=
  r.1 < keySpan ∧ r.2 / B / B / B < extLim ∧
    ∀ d, (r.2 % B).testBit d = true → ((r.2 / B) % B).testBit d = true

/-- Bitwise compatibility predicate tested by `l5JoinPairC` on unpacked `(datL, datR)`. -/
def l5PairOK (m datL datR : ℕ) : Bool :=
  let B := 2 ^ m
  let P2M := datL % B
  let S2M := (datL / B) % B
  let x1M := (datL / B / B) % B
  let P1M := datR % B
  let S1M := (datR / B) % B
  let x2M := (datR / B / B) % B
  let n1M := S1M ^^^ P1M
  let n2M := S2M ^^^ P2M
  decide ((x1M &&& P1M) = 0 ∧ (n1M &&& x1M) = n1M ∧ (x2M &&& P2M) = 0 ∧ (n2M &&& x2M) = n2M)

/-- Packed alias-class word emitted by `l5JoinPairC` when `l5PairOK` holds. -/
def l5PairWord (m e₁ e₂ f datL datR : ℕ) : ℕ :=
  let B := 2 ^ m
  let P2M := datL % B
  let S2M := (datL / B) % B
  let x1M := (datL / B / B) % B
  let extL := datL / B / B / B
  let uIdx := extL / 2 ^ e₁
  let b1M := extL % 2 ^ e₁
  let P1M := datR % B
  let S1M := (datR / B) % B
  let x2M := (datR / B / B) % B
  let extR := datR / B / B / B
  let vIdx := extR / 2 ^ e₂
  let b2M := extR % 2 ^ e₂
  let z1M := (x1M ||| P1M) - (S1M ^^^ P1M)
  let z2M := (x2M ||| P2M) - (S2M ^^^ P2M)
  let zM := z1M + z2M
  let bM := b1M + b2M * 2 ^ e₁
  (((uIdx * B + vIdx) * B + zM) * 2 ^ f + bM)

/-- Decode a packed alias-class word `clWord` back into `AliasCl n`. -/
def decodeClWord (n m blkM : ℕ) (LA LB : List ℕ) (clWord : ℕ) : AliasCl n :=
  let B := 2 ^ m
  let f := n - 3 * m
  let powF := 2 ^ f
  let bM := clWord % powF
  let q1 := clWord / powF
  let zM := q1 % B
  let q2 := q1 / B
  let vIdx := q2 % B
  let uIdx := q2 / B
  ((LA.getD uIdx 0 : ℤ), (LB.getD vIdx 0 : ℤ), maskFin n (blkM * m) m zM, maskFin n (3 * m) f bM)

/-- Exact unpacking of `(((uIdx * B + vIdx) * B + zM) * powF + bM)`. -/
theorem unpack_clWord {B powF uIdx vIdx zM bM : ℕ}
    (hv : vIdx < B) (hz : zM < B) (hb : bM < powF) :
    let w := (((uIdx * B + vIdx) * B + zM) * powF + bM)
    w % powF = bM ∧ (w / powF) % B = zM ∧ (w / powF / B) % B = vIdx ∧ w / powF / B / B = uIdx := by
  have hB : 0 < B := by omega
  have hF : 0 < powF := by omega
  have d1 : (((uIdx * B + vIdx) * B + zM) * powF + bM) / powF = (uIdx * B + vIdx) * B + zM := by
    rw [show (((uIdx * B + vIdx) * B + zM) * powF + bM) = bM + powF * ((uIdx * B + vIdx) * B + zM) by ring,
        Nat.add_mul_div_left _ _ hF, Nat.div_eq_of_lt hb, zero_add]
  have d2 : ((uIdx * B + vIdx) * B + zM) / B = uIdx * B + vIdx := by
    rw [show (uIdx * B + vIdx) * B + zM = zM + B * (uIdx * B + vIdx) by ring,
        Nat.add_mul_div_left _ _ hB, Nat.div_eq_of_lt hz, zero_add]
  have d3 : (uIdx * B + vIdx) / B = uIdx := by
    rw [show uIdx * B + vIdx = vIdx + B * uIdx by ring,
        Nat.add_mul_div_left _ _ hB, Nat.div_eq_of_lt hv, zero_add]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hb]
  · rw [d1, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hz]
  · rw [d1, d2, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hv]
  · rw [d1, d2, d3]

/-- Validity of a packed `clWord` (used by `Liu5Dec.lean` for exact bijection on deduplicated words). -/
def ClWordValid (n m : ℕ) (LA LB : List ℕ) (w : ℕ) : Prop :=
  let B := 2 ^ m
  let powF := 2 ^ (n - 3 * m)
  w / powF / B % B < LB.length ∧ w / powF / B / B < LA.length

theorem decodeClWord_inj {n m blkM : ℕ} {LA LB : List ℕ}
    (hm3 : 3 * m ≤ n) (hblk : (blkM + 1) * m ≤ n)
    (hLA_nd : LA.Nodup) (hLB_nd : LB.Nodup)
    (hLB_le : LB.length ≤ 2 ^ m)
    {w1 w2 : ℕ} (hv1 : ClWordValid n m LA LB w1) (hv2 : ClWordValid n m LA LB w2)
    (heq : decodeClWord n m blkM LA LB w1 = decodeClWord n m blkM LA LB w2) :
    w1 = w2 := by
  set B := 2 ^ m
  set f := n - 3 * m
  set powF := 2 ^ f
  have hbm : blkM * m + m ≤ n := by nlinarith
  have hfm : 3 * m + f ≤ n := by omega
  unfold decodeClWord at heq; dsimp only at heq
  simp only [Prod.mk.injEq] at heq
  obtain ⟨hu, hv, hz, hb⟩ := heq
  have hb_eq : w1 % powF = w2 % powF :=
    maskFin_inj hfm (Nat.mod_lt _ (Nat.two_pow_pos f)) (Nat.mod_lt _ (Nat.two_pow_pos f)) hb
  have hz_eq : (w1 / powF) % B = (w2 / powF) % B :=
    maskFin_inj hbm (Nat.mod_lt _ (Nat.two_pow_pos m)) (Nat.mod_lt _ (Nat.two_pow_pos m)) hz
  have hv_eq : (w1 / powF / B) % B = (w2 / powF / B) % B := by
    have h1 : LB[(w1 / powF / B) % B]'(hv1.1) = LB[(w2 / powF / B) % B]'(hv2.1) := by
      rw [List.getD_eq_getElem _ _ hv1.1, List.getD_eq_getElem _ _ hv2.1] at hv
      exact_mod_cast hv
    exact (List.Nodup.getElem_inj_iff hLB_nd).mp h1
  have hu_eq : w1 / powF / B / B = w2 / powF / B / B := by
    have h1 : LA[w1 / powF / B / B]'(hv1.2) = LA[w2 / powF / B / B]'(hv2.2) := by
      rw [List.getD_eq_getElem _ _ hv1.2, List.getD_eq_getElem _ _ hv2.2] at hu
      exact_mod_cast hu
    exact (List.Nodup.getElem_inj_iff hLA_nd).mp h1
  have hq2 : w1 / powF / B = w2 / powF / B := by
    rw [← Nat.div_add_mod (w1 / powF / B) B, ← Nat.div_add_mod (w2 / powF / B) B, hu_eq, hv_eq]
  have hq1 : w1 / powF = w2 / powF := by
    rw [← Nat.div_add_mod (w1 / powF) B, ← Nat.div_add_mod (w2 / powF) B, hq2, hz_eq]
  rw [← Nat.div_add_mod w1 powF, ← Nat.div_add_mod w2 powF, hq1, hb_eq]

/-- Pure online budget accumulator for `l5JoinC`: each chunk is `(newFnds, pairCount)`. -/
def joinAccum (cap : ℕ) : List ℕ × ℕ → List (List ℕ × ℕ) → List ℕ × ℕ
  | st, [] => st
  | (acc, tot), (ch, cnt) :: rest =>
    if cap < tot + cnt then joinAccum cap (acc, cap + 1) rest
    else joinAccum cap (acc ++ ch, tot + cnt) rest

theorem joinAccum_append (cap : ℕ) (st : List ℕ × ℕ) (cs1 cs2 : List (List ℕ × ℕ)) :
    joinAccum cap st (cs1 ++ cs2) = joinAccum cap (joinAccum cap st cs1) cs2 := by
  induction cs1 generalizing st with
  | nil => rfl
  | cons p rest ih =>
    rcases st with ⟨acc, tot⟩; rcases p with ⟨ch, cnt⟩
    simp only [List.cons_append, joinAccum]
    split_ifs <;> exact ih _

theorem joinAccum_mono_tot (cap : ℕ) (acc0 : List ℕ) (tot0 : ℕ) (ht0 : tot0 ≤ cap + 1)
    (cs : List (List ℕ × ℕ)) :
    tot0 ≤ (joinAccum cap (acc0, tot0) cs).2 ∧ (joinAccum cap (acc0, tot0) cs).2 ≤ cap + 1 := by
  induction cs generalizing acc0 tot0 with
  | nil => exact ⟨le_rfl, ht0⟩
  | cons p rest ih =>
    rcases p with ⟨ch, cnt⟩
    simp only [joinAccum]
    split_ifs with hlt
    · have ⟨h1, h2⟩ := ih acc0 (cap + 1) le_rfl; exact ⟨by omega, h2⟩
    · have ⟨h1, h2⟩ := ih (acc0 ++ ch) (tot0 + cnt) (by omega); exact ⟨by omega, h2⟩

theorem joinAccum_props (cap : ℕ) (acc0 : List ℕ) (tot0 : ℕ)
    (ht0 : tot0 ≤ cap + 1) (ha0_t : acc0.length ≤ tot0) (ha0_c : acc0.length ≤ cap)
    (cs : List (List ℕ × ℕ)) (hlen : ∀ p ∈ cs, p.1.length ≤ p.2) :
    let res := joinAccum cap (acc0, tot0) cs
    res.1.length ≤ cap ∧ res.1.length ≤ res.2 ∧ res.2 ≤ cap + 1 ∧
    (∀ w ∈ res.1, w ∈ acc0 ∨ ∃ p ∈ cs, w ∈ p.1) ∧
    (tot0 + (cs.map Prod.snd).sum ≤ cap →
      res = (acc0 ++ (cs.map Prod.fst).flatten, tot0 + (cs.map Prod.snd).sum)) ∧
    (cap < tot0 + (cs.map Prod.snd).sum → res.2 = cap + 1) := by
  induction cs generalizing acc0 tot0 with
  | nil =>
    refine ⟨ha0_c, ha0_t, ht0, fun _ h => Or.inl h, fun _ => by simp [joinAccum], fun h => by simp [joinAccum] at h ⊢; omega⟩
  | cons p rest ih =>
    rcases p with ⟨ch, cnt⟩
    have hch : ch.length ≤ cnt := hlen (ch, cnt) List.mem_cons_self
    have hrest : ∀ q ∈ rest, q.1.length ≤ q.2 := fun q hq => hlen q (List.mem_cons_of_mem _ hq)
    simp only [joinAccum, List.map_cons, List.sum_cons, List.flatten_cons]
    split_ifs with hlt
    · have hih := ih acc0 (cap + 1) le_rfl (by omega) ha0_c hrest
      refine ⟨hih.1, hih.2.1, hih.2.2.1, fun w hw => ?_, fun hle => by omega, fun _ => hih.2.2.2.2.2 (by omega)⟩
      rcases hih.2.2.2.1 w hw with h0 | ⟨q, hq, hwq⟩
      · exact Or.inl h0
      · exact Or.inr ⟨q, List.mem_cons_of_mem _ hq, hwq⟩
    · have hih := ih (acc0 ++ ch) (tot0 + cnt) (by omega) (by rw [List.length_append]; omega)
        (by rw [List.length_append]; omega) hrest
      refine ⟨hih.1, hih.2.1, hih.2.2.1, fun w hw => ?_, fun hle => ?_, fun hgt => hih.2.2.2.2.2 (by omega)⟩
      · rcases hih.2.2.2.1 w hw with h0 | ⟨q, hq, hwq⟩
        · rcases List.mem_append.mp h0 with ha | hchm
          · exact Or.inl ha
          · exact Or.inr ⟨(ch, cnt), List.mem_cons_self, hchm⟩
        · exact Or.inr ⟨q, List.mem_cons_of_mem _ hq, hwq⟩
      · have h1 := hih.2.2.2.2.1 (by omega)
        rw [h1, List.append_assoc, Nat.add_assoc]

/-- Pure list of `clWord`s emitted for a fixed `datL` across a list `ws` of packed right keys. -/
def joinRangeWords (m e₁ e₂ f rCap datL : ℕ) (recsR : List (ℕ × ℕ)) (ws : List ℕ) : List ℕ :=
  ws.filterMap fun w =>
    if l5PairOK m datL (recsR.getD (w % rCap) (0, 0)).2 then
      some (l5PairWord m e₁ e₂ f datL (recsR.getD (w % rCap) (0, 0)).2)
    else none

theorem joinRangeWords_length_le (m e₁ e₂ f rCap datL : ℕ) (recsR : List (ℕ × ℕ)) (ws : List ℕ) :
    (joinRangeWords m e₁ e₂ f rCap datL recsR ws).length ≤ ws.length := by
  unfold joinRangeWords
  induction ws with
  | nil => simp
  | cons w rest ih =>
    simp only [List.filterMap_cons, List.length_cons]
    split_ifs <;> simp only [List.length_cons] <;> omega

theorem joinRangeWords_append (m e₁ e₂ f rCap datL : ℕ) (recsR : List (ℕ × ℕ)) (ws1 ws2 : List ℕ) :
    joinRangeWords m e₁ e₂ f rCap datL recsR (ws1 ++ ws2) =
      joinRangeWords m e₁ e₂ f rCap datL recsR ws1 ++ joinRangeWords m e₁ e₂ f rCap datL recsR ws2 :=
  List.filterMap_append

theorem mem_joinRangeWords {m e₁ e₂ f rCap datL : ℕ} {recsR : List (ℕ × ℕ)} {ws : List ℕ} {cw : ℕ} :
    cw ∈ joinRangeWords m e₁ e₂ f rCap datL recsR ws ↔
      ∃ w ∈ ws, l5PairOK m datL (recsR.getD (w % rCap) (0, 0)).2 = true ∧
        cw = l5PairWord m e₁ e₂ f datL (recsR.getD (w % rCap) (0, 0)).2 := by
  unfold joinRangeWords
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨w, hw, h⟩
    by_cases hok : l5PairOK m datL (recsR.getD (w % rCap) (0, 0)).2 = true
    · rw [if_pos hok] at h; simp only [Option.some.injEq] at h; exact ⟨w, hw, hok, h.symm⟩
    · rw [if_neg hok] at h; exact absurd h (by simp)
  · rintro ⟨w, hw, hok, rfl⟩; exact ⟨w, hw, by rw [if_pos hok]⟩

/-! ## 2. Word-RAM Commands (`l5JoinBuildC`, `l5JoinPairC`, `l5JoinRangeC`, `l5JoinStepC`, `l5JoinC`) -/

/-- Build packed right-side join keys `aL5JKey[j] := ((aL5RRKey[j] % P) * keySpan + aL5RRKey[j]) * rCap + j`
and sort `aL5JKey` via `sortC`. Sets `l5J3 = keySpan`, `l5J4 = rCap`, `l5J5 = 2^e₁`, `l5J6 = 2^e₂`. -/
def l5JoinBuildC : Cm :=
  .seq (.asg l5J3 (.bin .add (.bin .add (.bin .mul (.k 5) (.r l5Wtot)) (.r l5Tgt)) (.k 2)))
  (.seq (.asg l5J4 (.bin .add (.r l5LenR) (.k 1)))
  (.seq (.asg l5J5 (.bin .shl (.k 1) (.r l5e1)))
  (.seq (.asg l5J6 (.bin .shl (.k 1) (.r l5e2)))
  (.seq (.rep l5J0 l5LenR
          (.seq (.asg l5U (.ld aL5RRKey (.r l5J0)))
                (.sto aL5JKey (.r l5J0)
                  (.bin .add
                    (.bin .mul
                      (.bin .add (.bin .mul (.bin .rem (.r l5U) (.r l5P)) (.r l5J3)) (.r l5U))
                      (.r l5J4))
                    (.r l5J0)))))
  (.seq (.asg oN (.r l5LenR))
        (sortC aL5JKey aL5Tmp))))))

/-- Process one colliding right record at `aL5JKey[rLo + l5J1]`:
advances `l5Tot := l5Tot + 1`, tests bitwise `binAddOK` on both sides, and appends `clWord` to `aL5Fnd`. -/
def l5JoinPairC (rLo : ℕ) : Cm :=
  .seq (.asg l5U (.bin .rem (.ld aL5JKey (.bin .add (.r rLo) (.r l5J1))) (.r l5J4)))
  (.seq (.asg l5V (.ld aL5RRDat (.r l5U)))
  (.seq (.asg l5X (.bin .rem (.r l5V) (.r l5PowM)))
  (.seq (.asg l5V (.bin .div (.r l5V) (.r l5PowM)))
  (.seq (.asg l5Y (.bin .rem (.r l5V) (.r l5PowM)))
  (.seq (.asg l5V (.bin .div (.r l5V) (.r l5PowM)))
  (.seq (.asg l5Z (.bin .rem (.r l5V) (.r l5PowM)))
  (.seq (.asg l5V (.bin .div (.r l5V) (.r l5PowM)))
  (.seq (.asg l5G (.bin .div (.r l5V) (.r l5J6)))
  (.seq (.asg l5H (.bin .rem (.r l5V) (.r l5J6)))
  (.seq (.asg l5C (.bin .xor (.r l5Y) (.r l5X)))
  (.seq (.asg l5Tot (.bin .add (.r l5Tot) (.k 1)))
    (.ite (.k 0) (.bin .and (.r l5J11) (.r l5X)) .skip
      (.ite (.bin .and (.r l5C) (.r l5J11)) (.r l5C) .skip
        (.ite (.k 0) (.bin .and (.r l5Z) (.r l5J9)) .skip
          (.ite (.bin .and (.r l5J14) (.r l5Z)) (.r l5J14) .skip
            (.seq (.asg l5D (.bin .add
                              (.bin .sub (.bin .or (.r l5J11) (.r l5X)) (.r l5C))
                              (.bin .sub (.bin .or (.r l5Z) (.r l5J9)) (.r l5J14))))
            (.seq (.asg l5E (.bin .add (.r l5J13) (.bin .mul (.r l5H) (.r l5J5))))
            (.seq (.asg l5Q (.bin .add
                              (.bin .mul
                                (.bin .add
                                  (.bin .mul
                                    (.bin .add (.bin .mul (.r l5J12) (.r l5PowM)) (.r l5G))
                                    (.r l5PowM))
                                  (.r l5D))
                                (.r l5PowF))
                              (.r l5E)))
            (.seq (.sto aL5Fnd (.r l5Fnd) (.r l5Q))
                  (.asg l5Fnd (.bin .add (.r l5Fnd) (.k 1))))))))))))))))))))))

/-- Scan contiguous range `[rLo, rHi)` of sorted `aL5JKey`. -/
def l5JoinRangeC (rLo rHi : ℕ) : Cm :=
  .seq (.asg l5J2 (.bin .sub (.r rHi) (.r rLo)))
       (.rep l5J1 l5J2 (l5JoinPairC rLo))

/-- Unpack left record `l5J0` into `l5J7..l5J14` and set `bN, bS`. -/
def l5JoinUnpackLC : Cm :=
  .seq (.asg l5J7 (.ld aL5RLKey (.r l5J0)))
  (.seq (.asg l5J8 (.bin .rem (.r l5J7) (.r l5P)))
  (.seq (.asg l5V (.ld aL5RLDat (.r l5J0)))
  (.seq (.asg l5J9 (.bin .rem (.r l5V) (.r l5PowM)))
  (.seq (.asg l5V (.bin .div (.r l5V) (.r l5PowM)))
  (.seq (.asg l5J10 (.bin .rem (.r l5V) (.r l5PowM)))
  (.seq (.asg l5V (.bin .div (.r l5V) (.r l5PowM)))
  (.seq (.asg l5J11 (.bin .rem (.r l5V) (.r l5PowM)))
  (.seq (.asg l5V (.bin .div (.r l5V) (.r l5PowM)))
  (.seq (.asg l5J12 (.bin .div (.r l5V) (.r l5J5)))
  (.seq (.asg l5J13 (.bin .rem (.r l5V) (.r l5J5)))
  (.seq (.asg l5J14 (.bin .xor (.r l5J10) (.r l5J9)))
  (.seq (.asg bN (.r l5LenR))
        (.asg bS (.r l5LogCap))))))))))))))

/-- Run the 4 `bsC aL5JKey` queries into `l5Lo1, l5Hi1, l5Lo2, l5Hi2` and store total colliding count in `l5T0`. -/
def l5JoinSearchC : Cm :=
  .seq (.asg l5T1 (.bin .mul (.r l5J8) (.r l5J3)))
  (.seq (.asg bV (.bin .mul (.r l5T1) (.r l5J4)))
  (.seq (bsC aL5JKey)
  (.seq (.asg l5Lo1 (.r bLo))
  (.seq (.asg bV (.bin .mul (.bin .add (.r l5T1) (.r l5J7)) (.r l5J4)))
  (.seq (bsC aL5JKey)
  (.seq (.asg l5Hi1 (.r bLo))
  (.seq (.asg bV (.bin .mul (.bin .add (.bin .add (.r l5T1) (.r l5J7)) (.k 1)) (.r l5J4)))
  (.seq (bsC aL5JKey)
  (.seq (.asg l5Lo2 (.r bLo))
  (.seq (.asg bV (.bin .mul (.bin .mul (.bin .add (.r l5J8) (.k 1)) (.r l5J3)) (.r l5J4)))
  (.seq (bsC aL5JKey)
  (.seq (.asg l5Hi2 (.r bLo))
        (.asg l5T0 (.bin .add (.bin .sub (.r l5Hi1) (.r l5Lo1))
                              (.bin .sub (.r l5Hi2) (.r l5Lo2))))))))))))))))

/-- Unpack left record `l5J0` into `l5J7..l5J14`, run 4 `bsC aL5JKey` queries into `l5Lo1, l5Hi1, l5Lo2, l5Hi2`,
and store total colliding-pair count in `l5T0`. -/
def l5JoinStepPreC : Cm := .seq l5JoinUnpackLC l5JoinSearchC

/-- One outer iteration of `l5JoinC` for left record `l5J0`. -/
def l5JoinStepC : Cm :=
  .seq l5JoinStepPreC
    (.ite (.r l5Cap) (.bin .add (.r l5Tot) (.r l5T0))
      (.asg l5Tot (.bin .add (.r l5Cap) (.k 1)))
      (.seq (l5JoinRangeC l5Lo1 l5Hi1) (l5JoinRangeC l5Lo2 l5Hi2)))

/-- Full oriented join command `l5JoinC`. -/
def l5JoinC : Cm :=
  .seq l5JoinBuildC (.rep l5J0 l5LenL l5JoinStepC)

theorem l5JoinC_wfB : wfcB 2300 l5JoinC = true := by decide +kernel

/-! ## 3. Factored Denotational Correctness Proofs -/

section JoinProofs
variable {E : Env}

private theorem l5JoinBuildC_den (W Tgt P e₁ e₂ : ℕ) (recsR : List (ℕ × ℕ)) (σ : St)
    (hA : 1 ≤ E.A) (hw : 1 ≤ E.w) (hP : 0 < P)
    (he1w : e₁ < E.w) (he2w : e₂ < E.w)
    (hKeySpan : P * (5 * W + Tgt + 2) * (recsR.length + 1) < 2 ^ E.w)
    (hAr : E.A * (4 * recsR.length + 4) ≤ 2 ^ (E.w - 1))
    (hKlt : ∀ r ∈ recsR, r.1 < 5 * W + Tgt + 2)
    (rW : σ.reg l5Wtot = W) (rTgt : σ.reg l5Tgt = Tgt) (rP : σ.reg l5P = P)
    (rLR : σ.reg l5LenR = recsR.length) (re1 : σ.reg l5e1 = e₁) (re2 : σ.reg l5e2 = e₂)
    (hArrRK : ArrL aL5RRKey (recsR.map Prod.fst) σ) :
    ∃ τ c J, den E l5JoinBuildC σ = (.ok τ, c) ∧
      c ≤ 350 * (recsR.length * (Nat.log 2 recsR.length + 1) + 1) + 32 * recsR.length + 80 ∧
      J.Perm (jKeysRaw P (5 * W + Tgt + 2) recsR) ∧ J.Pairwise (· ≤ ·) ∧
      ArrL aL5JKey J τ ∧
      τ.reg l5J3 = 5 * W + Tgt + 2 ∧ τ.reg l5J4 = recsR.length + 1 ∧
      τ.reg l5J5 = 2 ^ e₁ ∧ τ.reg l5J6 = 2 ^ e₂ ∧
      (∀ y, y ∉ wr l5JoinBuildC → τ.reg y = σ.reg y) ∧
      (∀ a, a ≠ aL5JKey → a ≠ aL5Tmp → τ.arr a = σ.arr a) ∧ τ.pos = σ.pos := by
  set keySpan := 5 * W + Tgt + 2
  set rCap := recsR.length + 1
  have h1w : 1 < 2 ^ E.w := lt_of_lt_of_le (by norm_num) (Nat.pow_le_pow_right (by norm_num) hw)
  have hks_w : keySpan < 2 ^ E.w := by
    have : 1 * keySpan * 1 ≤ P * keySpan * rCap := Nat.mul_le_mul (Nat.mul_le_mul hP le_rfl) (by omega)
    omega
  have hr_w : rCap < 2 ^ E.w := by
    have : 1 * 1 * rCap ≤ P * keySpan * rCap := Nat.mul_le_mul (Nat.mul_le_mul hP (by omega)) le_rfl
    omega
  have hP_w : P < 2 ^ E.w := by
    have : P * 1 * 1 ≤ P * keySpan * rCap := Nat.mul_le_mul (Nat.mul_le_mul le_rfl (by omega)) (by omega)
    omega
  have h5_w : 5 < 2 ^ E.w := by
    have : 2 ≤ keySpan := by omega
    have hPks : 1 * keySpan * 1 ≤ P * keySpan * rCap := Nat.mul_le_mul (Nat.mul_le_mul hP le_rfl) (by omega)
    have : 5 * 1 ≤ 2 ^ E.w ∨ 2 ^ E.w ≤ 4 := by omega
    -- Actually E.w ≥ 3 since keySpan ≥ 2 and P ≥ 1; wait what if W=0,Tgt=0,P=1,rCap=1?
    -- Handle directly: if W = 0, we still need 5 < 2^E.w? Wait: 5 < 2^E.w follows if 3 ≤ E.w!
    -- Wait: what if E.w = 2? P=1, W=0, Tgt=0, lenR=0 gives P*keySpan*rCap = 2 < 4!
    -- Good catch! Check hAr: E.A * 4 ≤ 2^(E.w - 1) and 1 ≤ E.A → 4 ≤ 2^(E.w - 1) → 8 ≤ 2^E.w!
    have h2w : 2 ^ E.w = 2 * 2 ^ (E.w - 1) := by rw [← pow_succ']; congr 1; omega
    have h4 : 4 ≤ 2 ^ (E.w - 1) := le_trans (by omega) (le_trans (Nat.le_mul_of_pos_left _ hA) hAr)
    omega
  have he1_lt : 2 ^ e₁ < 2 ^ E.w := Nat.pow_lt_pow_right (by norm_num) he1w
  have he2_lt : 2 ^ e₂ < 2 ^ E.w := Nat.pow_lt_pow_right (by norm_num) he2w
  set σ1 := σ.set l5J3 keySpan
  have d1 : den E (.asg l5J3 (.bin .add (.bin .add (.bin .mul (.k 5) (.r l5Wtot)) (.r l5Tgt)) (.k 2))) σ =
      (.ok σ1, 16) := by
    simpa [ecost, cc] using al_asg (E := E) (σ := σ) (x := l5J3)
      (e := .bin .add (.bin .add (.bin .mul (.k 5) (.r l5Wtot)) (.r l5Tgt)) (.k 2)) (v := keySpan) rfl (by
        simp only [ev, rW, rTgt, Nat.mod_eq_of_lt h5_w, Nat.mod_eq_of_lt (by omega : W < 2 ^ E.w),
          Nat.mod_eq_of_lt (by omega : Tgt < 2 ^ E.w), Nat.mod_eq_of_lt (by omega : 2 < 2 ^ E.w)]
        rw [opv_mul (by omega : 5 * W < 2 ^ E.w), opv_add (by omega : 5 * W + Tgt < 2 ^ E.w),
            opv_add (by omega : 5 * W + Tgt + 2 < 2 ^ E.w), Nat.mod_eq_of_lt (by omega : 5 * W + Tgt + 2 < 2 ^ E.w)])
  set σ2 := σ1.set l5J4 rCap
  have d2 : den E (.asg l5J4 (.bin .add (.r l5LenR) (.k 1))) σ1 = (.ok σ2, 6) := by
    simpa [ecost, cc] using al_asg (E := E) (σ := σ1) (x := l5J4)
      (e := .bin .add (.r l5LenR) (.k 1)) (v := rCap) rfl (by
        simp only [ev, σ1, St.set_reg, show l5LenR ≠ l5J3 by decide, ↓reduceIte, rLR,
          Nat.mod_eq_of_lt (by omega : recsR.length < 2 ^ E.w), Nat.mod_eq_of_lt h1w]
        rw [opv_add hr_w, Nat.mod_eq_of_lt hr_w])
  set σ3 := σ2.set l5J5 (2 ^ e₁)
  have d3 : den E (.asg l5J5 (.bin .shl (.k 1) (.r l5e1))) σ2 = (.ok σ3, 6) := by
    simpa [ecost, cc] using al_asg (E := E) (σ := σ2) (x := l5J5)
      (e := .bin .shl (.k 1) (.r l5e1)) (v := 2 ^ e₁) rfl (by
        simp only [ev, σ2, σ1, St.set_reg, show l5e1 ≠ l5J4 by decide, show l5e1 ≠ l5J3 by decide, ↓reduceIte,
          re1, Nat.mod_eq_of_lt h1w, Nat.mod_eq_of_lt (lt_trans he1w Nat.lt_two_pow_self), opv,
          Nat.shiftLeft_eq, one_mul, Nat.mod_eq_of_lt he1_lt])
  set σ4 := σ3.set l5J6 (2 ^ e₂)
  have d4 : den E (.asg l5J6 (.bin .shl (.k 1) (.r l5e2))) σ3 = (.ok σ4, 6) := by
    simpa [ecost, cc] using al_asg (E := E) (σ := σ3) (x := l5J6)
      (e := .bin .shl (.k 1) (.r l5e2)) (v := 2 ^ e₂) rfl (by
        simp only [ev, σ3, σ2, σ1, St.set_reg, show l5e2 ≠ l5J5 by decide, show l5e2 ≠ l5J4 by decide,
          show l5e2 ≠ l5J3 by decide, ↓reduceIte, re2, Nat.mod_eq_of_lt h1w,
          Nat.mod_eq_of_lt (lt_trans he2w Nat.lt_two_pow_self), opv, Nat.shiftLeft_eq, one_mul,
          Nat.mod_eq_of_lt he2_lt])
  let I : ℕ → St → Prop := fun j τ =>
    τ.reg l5LenR = recsR.length ∧ τ.reg l5P = P ∧ τ.reg l5J3 = keySpan ∧ τ.reg l5J4 = rCap ∧
    τ.reg l5J5 = 2 ^ e₁ ∧ τ.reg l5J6 = 2 ^ e₂ ∧
    (∀ i < j, τ.arr aL5JKey i = jKeyFn P keySpan rCap (recsR.getD i (0, 0)).1 i) ∧
    (∀ a, a ≠ aL5JKey → τ.arr a = σ.arr a) ∧ τ.pos = σ.pos
  have hI0 : I 0 σ4 := ⟨by simp [σ4, σ3, σ2, σ1, rLR], by simp [σ4, σ3, σ2, σ1, rP],
    by simp [σ4, σ3, σ2, σ1], by simp [σ4, σ3, σ2], by simp [σ4, σ3], by simp [σ4],
    fun _ hi => absurd hi (Nat.not_lt_zero _), fun _ _ => rfl, rfl⟩
  obtain ⟨τ5, c5, d5, hc5, hI5⟩ := rep_inv (E := E)
    (s := .seq (.asg l5U (.ld aL5RRKey (.r l5J0)))
      (.sto aL5JKey (.r l5J0)
        (.bin .add (.bin .mul (.bin .add (.bin .mul (.bin .rem (.r l5U) (.r l5P)) (.r l5J3)) (.r l5U)) (.r l5J4))
          (.r l5J0))))
    (c := l5J0) (n := l5LenR) (σ := σ4) (by simp [σ4, σ3, σ2, σ1, rLR]; omega) 28 I hI0 (by
      intro j hj τ ⟨rLRτ, rPτ, r3τ, r4τ, r5τ, r6τ, hArrJ, hArrNe, hposτ⟩
      have hj' : j < recsR.length := by simp [σ4, σ3, σ2, σ1, rLR] at hj; exact hj
      set τ0 := τ.set l5J0 j
      have hsf_j : E.A * (j + 1) ≤ 2 ^ (E.w - 1) := le_trans (Nat.mul_le_mul_left _ (by omega)) hAr
      have hkR_val : τ0.arr aL5RRKey j = (recsR.getD j (0, 0)).1 := by
        rw [show τ0.arr aL5RRKey = σ.arr aL5RRKey from hArrNe aL5RRKey (by decide), List.getD_eq_getElem _ _ hj']
        have := hArrRK j (by simp [hj'])
        simp only [List.getElem_map] at this; exact this
      set kR := (recsR.getD j (0, 0)).1
      have hkR_lt : kR < keySpan := by
        simp only [kR]; rw [List.getD_eq_getElem _ _ hj']; exact hKlt _ (List.getElem_mem hj')
      have hkR_w : kR < 2 ^ E.w := lt_trans hkR_lt hks_w
      set τ1 := τ0.set l5U kR
      have s1 : den E (.asg l5U (.ld aL5RRKey (.r l5J0))) τ0 = (.ok τ1, 5) := by
        simpa [ecost] using al_asg (E := E) (σ := τ0) (x := l5U) (e := .ld aL5RRKey (.r l5J0)) (v := kR)
          (by simp [sf, ev, τ0, Nat.mod_eq_of_lt (by omega : j < 2 ^ E.w), hsf_j])
          (by simp [ev, τ0, Nat.mod_eq_of_lt (by omega : j < 2 ^ E.w), hkR_val, Nat.mod_eq_of_lt hkR_w])
      have hmul1 : (kR % P) * keySpan + kR < P * keySpan := by
        have h1 : (kR % P + 1) * keySpan ≤ P * keySpan := Nat.mul_le_mul_right _ (Nat.mod_lt kR hP)
        have h2 : (kR % P + 1) * keySpan = (kR % P) * keySpan + keySpan := by ring
        omega
      have hmul2 : ((kR % P) * keySpan + kR) * rCap + j < 2 ^ E.w := by
        have h1 : (((kR % P) * keySpan + kR) + 1) * rCap ≤ P * keySpan * rCap := Nat.mul_le_mul_right _ hmul1
        have h2 : (((kR % P) * keySpan + kR) + 1) * rCap = ((kR % P) * keySpan + kR) * rCap + rCap := by ring
        omega
      have hmul1_w : (kR % P) * keySpan + kR < 2 ^ E.w := by
        have h1 : ((kR % P) * keySpan + kR) * 1 ≤ ((kR % P) * keySpan + kR) * rCap := Nat.mul_le_mul_left _ (by omega)
        omega
      have s2 : den E (.sto aL5JKey (.r l5J0)
          (.bin .add (.bin .mul (.bin .add (.bin .mul (.bin .rem (.r l5U) (.r l5P)) (.r l5J3)) (.r l5U)) (.r l5J4))
            (.r l5J0))) τ1 = (.ok (τ1.setA aL5JKey j (jKeyFn P keySpan rCap kR j)), 15) := by
        have rP1 : τ1.reg l5P = P := by simp [τ1, τ0, rPτ]
        have r31 : τ1.reg l5J3 = keySpan := by simp [τ1, τ0, r3τ]
        have r41 : τ1.reg l5J4 = rCap := by simp [τ1, τ0, r4τ]
        have rJ01 : τ1.reg l5J0 = j := by simp [τ1, τ0]
        have rU1 : τ1.reg l5U = kR := by simp [τ1]
        have h1_mul : (kR % P) * keySpan < 2 ^ E.w := by omega
        have h2_mul : ((kR % P) * keySpan + kR) * rCap < 2 ^ E.w := by omega
        simp only [den, sf, ev, rJ01, rU1, rP1, r31, r41, Nat.mod_eq_of_lt (by omega : j < 2 ^ E.w), hsf_j,
          decide_true, Bool.and_self, ↓reduceIte, Nat.mod_eq_of_lt hkR_w, Nat.mod_eq_of_lt hP_w,
          Nat.mod_eq_of_lt hks_w, Nat.mod_eq_of_lt hr_w, ecost]
        have hop : opv E.w .add (opv E.w .mul (opv E.w .add (opv E.w .mul (opv E.w .rem kR P) keySpan) kR) rCap) j =
            jKeyFn P keySpan rCap kR j := by
          unfold jKeyFn
          rw [show opv E.w .rem kR P = kR % P from rfl, opv_mul h1_mul, opv_add hmul1_w,
              opv_mul h2_mul, opv_add hmul2]
        rw [hop]
      refine ⟨τ1.setA aL5JKey j (jKeyFn P keySpan rCap kR j), 20, den_seq s1 s2, by omega,
        by simp [τ1, τ0, rLRτ], by simp [τ1, τ0, rPτ], by simp [τ1, τ0, r3τ], by simp [τ1, τ0, r4τ],
        by simp [τ1, τ0, r5τ], by simp [τ1, τ0, r6τ], ?_,
        fun a ha => by rw [l5_setA_arr_ne _ _ _ ha]; exact hArrNe a ha, by simp [τ1, τ0, hposτ]⟩
      intro i hi
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
      · simp [τ1, τ0, hlt.ne, hArrJ i hlt]
      · simp [kR])
  have rLR4 : σ4.reg l5LenR = recsR.length := by simp [σ4, σ3, σ2, σ1, rLR]
  rw [rLR4] at d5 hc5 hI5
  set σ5 := τ5.set l5J0 recsR.length
  set σ6 := σ5.set oN recsR.length
  have d6 : den E (.asg oN (.r l5LenR)) σ5 = (.ok σ6, 2) := by
    simpa [ecost] using al_asg (E := E) (σ := σ5) (x := oN) (e := .r l5LenR) (v := recsR.length) rfl (by
      simp [ev, σ5, hI5.1, Nat.mod_eq_of_lt (by omega : recsR.length < 2 ^ E.w)])
  have hArrRaw : ArrL aL5JKey (jKeysRaw P keySpan recsR) σ6 := by
    intro i hi
    simp only [jKeysRaw, List.length_map, List.length_range] at hi
    simp only [σ6, σ5, St.set_arr, jKeysRaw, List.getElem_map, List.getElem_range]
    exact hI5.2.2.2.2.2.2.1 i hi
  have hraw_len : (jKeysRaw P keySpan recsR).length = recsR.length := by simp [jKeysRaw]
  obtain ⟨τ7, c7, d7, hc7, ⟨J, hArrJ, hJperm, hJsort⟩, hreg7, harr7, hpos7⟩ :=
    sort_den (E := E) aL5JKey aL5Tmp (jKeysRaw P keySpan recsR) σ6 (by decide) hA hw
      (by rw [hraw_len]; exact hAr) hArrRaw (by simp [σ6, hraw_len])
  have hall : den E l5JoinBuildC σ = (.ok τ7, 16 + (6 + (6 + (6 + (c5 + (2 + c7)))))) :=
    den_seq d1 (den_seq d2 (den_seq d3 (den_seq d4 (den_seq d5 (den_seq d6 d7)))))
  refine ⟨τ7, _, J, hall, ?_, hJperm, hJsort, hArrJ,
    by rw [hreg7 l5J3 (by decide)]; simp [σ6, σ5, hI5.2.2.1],
    by rw [hreg7 l5J4 (by decide)]; simp [σ6, σ5, hI5.2.2.2.1],
    by rw [hreg7 l5J5 (by decide)]; simp [σ6, σ5, hI5.2.2.2.2.1],
    by rw [hreg7 l5J6 (by decide)]; simp [σ6, σ5, hI5.2.2.2.2.2.1],
    fun y hy => den_frame (E := E) l5JoinBuildC σ _ (by rw [hall]) y hy,
    fun a h1 h2 => by rw [harr7 a h1 h2]; exact hI5.2.2.2.2.2.2.2.1 a h1,
    by rw [hpos7]; exact hI5.2.2.2.2.2.2.2.2⟩
  rw [hraw_len] at hc7; omega

private theorem l5JoinPairC_den (rLo m e₁ e₂ f uIdx b1M x1M S2M P2M lo t w datL tot fnd : ℕ)
    (recsR : List (ℕ × ℕ)) (fndL : List ℕ) (σ : St)
    (hLoR : rLo = l5Lo1 ∨ rLo = l5Lo2)
    (hw : 1 ≤ E.w) (hmw : m < E.w) (hf_w : f < E.w)
    (hrCap_w : recsR.length + 1 < 2 ^ E.w)
    (hClW : ((uIdx * 2 ^ m + 2 ^ m) * 2 ^ m + 2 * 2 ^ m) * 2 ^ f + 2 ^ f < 2 ^ E.w)
    (hb1_lt : b1M < 2 ^ e₁) (hb2_lt : ∀ r ∈ recsR, (r.2 / 2 ^ m / 2 ^ m / 2 ^ m) % 2 ^ e₂ < 2 ^ e₂)
    (he_sum : e₁ + e₂ = f)
    (hV_lt : ∀ r ∈ recsR, r.2 / 2 ^ m / 2 ^ m / 2 ^ m / 2 ^ e₂ < 2 ^ m)
    (hPS_L : ∀ d, P2M.testBit d = true → S2M.testBit d = true)
    (hPS_R : ∀ r ∈ recsR, ∀ d, (r.2 % 2 ^ m).testBit d = true → ((r.2 / 2 ^ m) % 2 ^ m).testBit d = true)
    (hDatR_w : ∀ r ∈ recsR, r.2 < 2 ^ E.w)
    (hTotW : tot + 1 < 2 ^ E.w) (hFndW : fnd + 1 < 2 ^ E.w)
    (hAfnd : E.A * (fnd + 1) ≤ 2 ^ (E.w - 1))
    (hAjk : E.A * (lo + t + 1) ≤ 2 ^ (E.w - 1))
    (hAr : E.A * (recsR.length + 1) ≤ 2 ^ (E.w - 1))
    (hw_w : w < 2 ^ E.w) (hw_mod : w % (recsR.length + 1) < recsR.length)
    (hlo_w : lo + t < 2 ^ E.w)
    (hx1M : x1M < 2 ^ m) (hS2M : S2M < 2 ^ m) (hP2M : P2M < 2 ^ m)
    (hdatL_eq : P2M = datL % 2 ^ m ∧ S2M = (datL / 2 ^ m) % 2 ^ m ∧ x1M = (datL / 2 ^ m / 2 ^ m) % 2 ^ m ∧
      uIdx = (datL / 2 ^ m / 2 ^ m / 2 ^ m) / 2 ^ e₁ ∧ b1M = (datL / 2 ^ m / 2 ^ m / 2 ^ m) % 2 ^ e₁)
    (rPowM : σ.reg l5PowM = 2 ^ m) (rPowF : σ.reg l5PowF = 2 ^ f)
    (rJ4 : σ.reg l5J4 = recsR.length + 1) (rJ5 : σ.reg l5J5 = 2 ^ e₁) (rJ6 : σ.reg l5J6 = 2 ^ e₂)
    (rLo_v : σ.reg rLo = lo) (rJ1 : σ.reg l5J1 = t)
    (rJ9 : σ.reg l5J9 = P2M) (rJ11 : σ.reg l5J11 = x1M)
    (rJ12 : σ.reg l5J12 = uIdx) (rJ13 : σ.reg l5J13 = b1M) (rJ14 : σ.reg l5J14 = S2M ^^^ P2M)
    (rTot : σ.reg l5Tot = tot) (rFnd : σ.reg l5Fnd = fnd) (hfndL : fndL.length = fnd)
    (hJK_val : σ.arr aL5JKey (lo + t) = w)
    (hArrRD : ArrL aL5RRDat (recsR.map Prod.snd) σ)
    (hArrFnd : ArrL aL5Fnd fndL σ) :
    let datR := (recsR.getD (w % (recsR.length + 1)) (0, 0)).2
    let fndL' := if l5PairOK m datL datR then fndL ++ [l5PairWord m e₁ e₂ f datL datR] else fndL
    ∃ τ c, den E (l5JoinPairC rLo) σ = (.ok τ, c) ∧ c ≤ 140 ∧
      τ.reg l5Tot = tot + 1 ∧ τ.reg l5Fnd = fndL'.length ∧
      ArrL aL5Fnd fndL' τ ∧
      (∀ y, y ∉ wr (l5JoinPairC rLo) → τ.reg y = σ.reg y) ∧
      (∀ a, a ≠ aL5Fnd → τ.arr a = σ.arr a) ∧ τ.pos = σ.pos := by
  set B := 2 ^ m
  set rCap := recsR.length + 1
  set j := w % rCap
  have hj_mem : recsR[j]'hw_mod ∈ recsR := List.getElem_mem hw_mod
  set datR := (recsR.getD j (0, 0)).2
  have hdatR_eq : datR = (recsR[j]'hw_mod).2 := by simp only [datR, List.getD_eq_getElem _ _ hw_mod]
  have hdatR_w : datR < 2 ^ E.w := hdatR_eq ▸ hDatR_w _ hj_mem
  have hB_pos : 0 < B := Nat.two_pow_pos m
  have hB_w : B < 2 ^ E.w := Nat.pow_lt_pow_right (by norm_num) hmw
  have hF_w : 2 ^ f < 2 ^ E.w := Nat.pow_lt_pow_right (by norm_num) hf_w
  have he1_w : 2 ^ e₁ < 2 ^ E.w := lt_of_le_of_lt (Nat.pow_le_pow_right (by norm_num) (by omega : e₁ ≤ f)) hF_w
  have he2_w : 2 ^ e₂ < 2 ^ E.w := lt_of_le_of_lt (Nat.pow_le_pow_right (by norm_num) (by omega : e₂ ≤ f)) hF_w
  have h1w : 1 < 2 ^ E.w := lt_of_lt_of_le (by norm_num) (Nat.pow_le_pow_right (by norm_num) hw)
  have hsf_j : E.A * (j + 1) ≤ 2 ^ (E.w - 1) := le_trans (Nat.mul_le_mul_left _ (by omega)) hAr
  have hu_lt : uIdx < 2 ^ E.w := by
    have h1 : uIdx * 1 ≤ uIdx * B := Nat.mul_le_mul_left _ hB_pos
    have h2 : (uIdx * B) * 1 ≤ (uIdx * B + B) * B := Nat.mul_le_mul (by omega) hB_pos
    have h3 : ((uIdx * B + B) * B) * 1 ≤ ((uIdx * B + B) * B + 2 * B) * 2 ^ f :=
      Nat.mul_le_mul (by omega) (Nat.two_pow_pos f)
    omega
  have hJ14_lt : S2M ^^^ P2M < 2 ^ E.w := lt_trans (Nat.xor_lt_two_pow hS2M hP2M) hB_w
  have hb1_w : b1M < 2 ^ E.w := lt_trans hb1_lt he1_w
  have hrLo_ne : ∀ r, r ∈ [l5U, l5V, l5X, l5Y, l5Z, l5G, l5H, l5C, l5Tot, l5D, l5E, l5Q, l5Fnd] → rLo ≠ r := by
    intro r hr; rcases hLoR with rfl | rfl <;>
    (simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  -- Step 1: l5U := aL5JKey[rLo + l5J1] % l5J4 = j
  set σ1 := σ.set l5U j
  have d1 : den E (.asg l5U (.bin .rem (.ld aL5JKey (.bin .add (.r rLo) (.r l5J1))) (.r l5J4))) σ = (.ok σ1, 9) := by
    simpa [ecost] using al_asg (E := E) (σ := σ) (x := l5U)
      (e := .bin .rem (.ld aL5JKey (.bin .add (.r rLo) (.r l5J1))) (.r l5J4)) (v := j)
      (by simp [sf, ev, rLo_v, rJ1, Nat.mod_eq_of_lt (by omega : lo < 2 ^ E.w),
            Nat.mod_eq_of_lt (by omega : t < 2 ^ E.w), opv_add hlo_w, hAjk])
      (by simp only [ev, rLo_v, rJ1, rJ4, Nat.mod_eq_of_lt (by omega : lo < 2 ^ E.w),
            Nat.mod_eq_of_lt (by omega : t < 2 ^ E.w), opv_add hlo_w, hJK_val, Nat.mod_eq_of_lt hw_w,
            Nat.mod_eq_of_lt hrCap_w, opv, Nat.mod_eq_of_lt (by omega : j < 2 ^ E.w)]
          rw [Nat.mod_eq_of_lt hlo_w, hJK_val]; exact Nat.mod_eq_of_lt (by omega : j < 2 ^ E.w))
  -- Step 2: l5V := aL5RRDat[j] = datR
  have hRD_j : σ1.arr aL5RRDat j = datR := by
    have := hArrRD j (by simp [hw_mod])
    rw [List.getElem_map] at this; exact this.trans hdatR_eq.symm
  set σ2 := σ1.set l5V datR
  have d2 : den E (.asg l5V (.ld aL5RRDat (.r l5U))) σ1 = (.ok σ2, 5) := by
    simpa [ecost] using al_asg (E := E) (σ := σ1) (x := l5V) (e := .ld aL5RRDat (.r l5U)) (v := datR)
      (by simp [sf, ev, σ1, Nat.mod_eq_of_lt (by omega : j < 2 ^ E.w), hsf_j])
      (by simp [ev, σ1, Nat.mod_eq_of_lt (by omega : j < 2 ^ E.w), hRD_j, Nat.mod_eq_of_lt hdatR_w])
  set P1M := datR % B
  set q1 := datR / B
  set S1M := q1 % B
  set q2 := q1 / B
  set x2M := q2 % B
  set extR := q2 / B
  set vIdx := extR / 2 ^ e₂
  set b2M := extR % 2 ^ e₂
  set n1M := S1M ^^^ P1M
  have hP1M_lt : P1M < B := Nat.mod_lt _ hB_pos
  have hS1M_lt : S1M < B := Nat.mod_lt _ hB_pos
  have hx2M_lt : x2M < B := Nat.mod_lt _ hB_pos
  have hvIdx_lt : vIdx < B := by simpa only [vIdx, extR, q2, q1, B, hdatR_eq] using hV_lt _ hj_mem
  have hb2M_lt : b2M < 2 ^ e₂ := by simpa only [b2M, extR, q2, q1, B, hdatR_eq] using hb2_lt _ hj_mem
  have hq1_w : q1 < 2 ^ E.w := lt_of_le_of_lt (Nat.div_le_self _ _) hdatR_w
  have hq2_w : q2 < 2 ^ E.w := lt_of_le_of_lt (Nat.div_le_self _ _) hq1_w
  have hextR_w : extR < 2 ^ E.w := lt_of_le_of_lt (Nat.div_le_self _ _) hq2_w
  have hn1M_lt : n1M < B := Nat.xor_lt_two_pow hS1M_lt hP1M_lt
  set σ3 := σ2.set l5X P1M
  have d3 : den E (.asg l5X (.bin .rem (.r l5V) (.r l5PowM))) σ2 = (.ok σ3, 4) := by
    simpa [ecost] using al_asg (E := E) (σ := σ2) (x := l5X) (e := .bin .rem (.r l5V) (.r l5PowM)) (v := P1M) rfl
      (by simp [ev, σ2, σ1, rPowM, Nat.mod_eq_of_lt hdatR_w, Nat.mod_eq_of_lt hB_w, opv, Nat.mod_eq_of_lt (lt_trans hP1M_lt hB_w), P1M])
  set σ4 := σ3.set l5V q1
  have d4 : den E (.asg l5V (.bin .div (.r l5V) (.r l5PowM))) σ3 = (.ok σ4, 4) := by
    simpa [ecost] using al_asg (E := E) (σ := σ3) (x := l5V) (e := .bin .div (.r l5V) (.r l5PowM)) (v := q1) rfl
      (by simp [ev, σ3, σ2, σ1, rPowM, Nat.mod_eq_of_lt hdatR_w, Nat.mod_eq_of_lt hB_w, opv, Nat.mod_eq_of_lt hq1_w, q1])
  set σ5 := σ4.set l5Y S1M
  have d5 : den E (.asg l5Y (.bin .rem (.r l5V) (.r l5PowM))) σ4 = (.ok σ5, 4) := by
    simpa [ecost] using al_asg (E := E) (σ := σ4) (x := l5Y) (e := .bin .rem (.r l5V) (.r l5PowM)) (v := S1M) rfl
      (by simp [ev, σ4, σ3, σ2, σ1, rPowM, Nat.mod_eq_of_lt hq1_w, Nat.mod_eq_of_lt hB_w, opv, Nat.mod_eq_of_lt (lt_trans hS1M_lt hB_w), S1M])
  set σ6 := σ5.set l5V q2
  have d6 : den E (.asg l5V (.bin .div (.r l5V) (.r l5PowM))) σ5 = (.ok σ6, 4) := by
    simpa [ecost] using al_asg (E := E) (σ := σ5) (x := l5V) (e := .bin .div (.r l5V) (.r l5PowM)) (v := q2) rfl
      (by simp [ev, σ5, σ4, σ3, σ2, σ1, rPowM, Nat.mod_eq_of_lt hq1_w, Nat.mod_eq_of_lt hB_w, opv, Nat.mod_eq_of_lt hq2_w, q2])
  set σ7 := σ6.set l5Z x2M
  have d7 : den E (.asg l5Z (.bin .rem (.r l5V) (.r l5PowM))) σ6 = (.ok σ7, 4) := by
    simpa [ecost] using al_asg (E := E) (σ := σ6) (x := l5Z) (e := .bin .rem (.r l5V) (.r l5PowM)) (v := x2M) rfl
      (by simp [ev, σ6, σ5, σ4, σ3, σ2, σ1, rPowM, Nat.mod_eq_of_lt hq2_w, Nat.mod_eq_of_lt hB_w, opv, Nat.mod_eq_of_lt (lt_trans hx2M_lt hB_w), x2M])
  set σ8 := σ7.set l5V extR
  have d8 : den E (.asg l5V (.bin .div (.r l5V) (.r l5PowM))) σ7 = (.ok σ8, 4) := by
    simpa [ecost] using al_asg (E := E) (σ := σ7) (x := l5V) (e := .bin .div (.r l5V) (.r l5PowM)) (v := extR) rfl
      (by simp [ev, σ7, σ6, σ5, σ4, σ3, σ2, σ1, rPowM, Nat.mod_eq_of_lt hq2_w, Nat.mod_eq_of_lt hB_w, opv, Nat.mod_eq_of_lt hextR_w, extR])
  set σ9 := σ8.set l5G vIdx
  have d9 : den E (.asg l5G (.bin .div (.r l5V) (.r l5J6))) σ8 = (.ok σ9, 4) := by
    simpa [ecost] using al_asg (E := E) (σ := σ8) (x := l5G) (e := .bin .div (.r l5V) (.r l5J6)) (v := vIdx) rfl
      (by simp [ev, σ8, σ7, σ6, σ5, σ4, σ3, σ2, σ1, rJ6, Nat.mod_eq_of_lt hextR_w, Nat.mod_eq_of_lt he2_w, opv, Nat.mod_eq_of_lt (lt_trans hvIdx_lt hB_w), vIdx])
  set σ10 := σ9.set l5H b2M
  have d10 : den E (.asg l5H (.bin .rem (.r l5V) (.r l5J6))) σ9 = (.ok σ10, 4) := by
    simpa [ecost] using al_asg (E := E) (σ := σ9) (x := l5H) (e := .bin .rem (.r l5V) (.r l5J6)) (v := b2M) rfl
      (by simp [ev, σ9, σ8, σ7, σ6, σ5, σ4, σ3, σ2, σ1, rJ6, Nat.mod_eq_of_lt hextR_w, Nat.mod_eq_of_lt he2_w, opv, Nat.mod_eq_of_lt (lt_trans hb2M_lt he2_w), b2M])
  set σ11 := σ10.set l5C n1M
  have d11 : den E (.asg l5C (.bin .xor (.r l5Y) (.r l5X))) σ10 = (.ok σ11, 4) := by
    simpa [ecost] using al_asg (E := E) (σ := σ10) (x := l5C) (e := .bin .xor (.r l5Y) (.r l5X)) (v := n1M) rfl
      (by simp [ev, σ10, σ9, σ8, σ7, σ6, σ5, σ4, σ3, σ2, σ1, Nat.mod_eq_of_lt (lt_trans hS1M_lt hB_w),
            Nat.mod_eq_of_lt (lt_trans hP1M_lt hB_w), opv, Nat.mod_eq_of_lt (lt_trans hn1M_lt hB_w), n1M])
  set σ12 := σ11.set l5Tot (tot + 1)
  have d12 : den E (.asg l5Tot (.bin .add (.r l5Tot) (.k 1))) σ11 = (.ok σ12, 6) := by
    simpa [ecost, cc] using al_asg (E := E) (σ := σ11) (x := l5Tot) (e := .bin .add (.r l5Tot) (.k 1)) (v := tot + 1) rfl
      (by simp [ev, σ11, σ10, σ9, σ8, σ7, σ6, σ5, σ4, σ3, σ2, σ1, rTot, Nat.mod_eq_of_lt (by omega : tot < 2 ^ E.w),
            Nat.mod_eq_of_lt h1w, opv_add hTotW, Nat.mod_eq_of_lt hTotW])
  -- Helper evaluations on σ12
  have ev_x1P1 : ev E σ12 (.bin .and (.r l5J11) (.r l5X)) = x1M &&& P1M := by
    simp [ev, σ12, σ11, σ10, σ9, σ8, σ7, σ6, σ5, σ4, σ3, σ2, σ1, rJ11,
      Nat.mod_eq_of_lt (lt_trans hx1M hB_w), Nat.mod_eq_of_lt (lt_trans hP1M_lt hB_w), opv]
  have ev_n1x1 : ev E σ12 (.bin .and (.r l5C) (.r l5J11)) = n1M &&& x1M := by
    simp [ev, σ12, σ11, σ10, σ9, σ8, σ7, σ6, σ5, σ4, σ3, σ2, σ1, rJ11,
      Nat.mod_eq_of_lt (lt_trans hn1M_lt hB_w), Nat.mod_eq_of_lt (lt_trans hx1M hB_w), opv]
  have ev_n1 : ev E σ12 (.r l5C) = n1M := by
    simp [ev, σ12, σ11, Nat.mod_eq_of_lt (lt_trans hn1M_lt hB_w)]
  have ev_x2P2 : ev E σ12 (.bin .and (.r l5Z) (.r l5J9)) = x2M &&& P2M := by
    simp [ev, σ12, σ11, σ10, σ9, σ8, σ7, σ6, σ5, σ4, σ3, σ2, σ1, rJ9,
      Nat.mod_eq_of_lt (lt_trans hx2M_lt hB_w), Nat.mod_eq_of_lt (lt_trans hP2M hB_w), opv]
  have ev_n2x2 : ev E σ12 (.bin .and (.r l5J14) (.r l5Z)) = (S2M ^^^ P2M) &&& x2M := by
    simp [ev, σ12, σ11, σ10, σ9, σ8, σ7, σ6, σ5, σ4, σ3, σ2, σ1, rJ14,
      Nat.mod_eq_of_lt hJ14_lt, Nat.mod_eq_of_lt (lt_trans hx2M_lt hB_w), opv]
  have ev_n2 : ev E σ12 (.r l5J14) = S2M ^^^ P2M := by
    simp [ev, σ12, σ11, σ10, σ9, σ8, σ7, σ6, σ5, σ4, σ3, σ2, σ1, rJ14, Nat.mod_eq_of_lt hJ14_lt]
  have hok_iff : l5PairOK m datL datR = true ↔
      (x1M &&& P1M) = 0 ∧ (n1M &&& x1M) = n1M ∧ (x2M &&& P2M) = 0 ∧ ((S2M ^^^ P2M) &&& x2M) = (S2M ^^^ P2M) := by
    unfold l5PairOK; simp only [decide_eq_true_eq]
    rw [hdatL_eq.1, hdatL_eq.2.1, hdatL_eq.2.2.1]
  set branchC : Cm :=
    .ite (.k 0) (.bin .and (.r l5J11) (.r l5X)) .skip
      (.ite (.bin .and (.r l5C) (.r l5J11)) (.r l5C) .skip
        (.ite (.k 0) (.bin .and (.r l5Z) (.r l5J9)) .skip
          (.ite (.bin .and (.r l5J14) (.r l5Z)) (.r l5J14) .skip
            (.seq (.asg l5D (.bin .add (.bin .sub (.bin .or (.r l5J11) (.r l5X)) (.r l5C))
                                       (.bin .sub (.bin .or (.r l5Z) (.r l5J9)) (.r l5J14))))
            (.seq (.asg l5E (.bin .add (.r l5J13) (.bin .mul (.r l5H) (.r l5J5))))
            (.seq (.asg l5Q (.bin .add (.bin .mul (.bin .add (.bin .mul
                                (.bin .add (.bin .mul (.r l5J12) (.r l5PowM)) (.r l5G)) (.r l5PowM)) (.r l5D))
                                (.r l5PowF)) (.r l5E)))
            (.seq (.sto aL5Fnd (.r l5Fnd) (.r l5Q))
                  (.asg l5Fnd (.bin .add (.r l5Fnd) (.k 1))))))))))
  have ev_k0 : ev E σ12 (.k 0) = 0 := by simp [ev]
  have hbranch :
      let fndL' := if l5PairOK m datL datR then fndL ++ [l5PairWord m e₁ e₂ f datL datR] else fndL
      ∃ τ cB, den E branchC σ12 = (.ok τ, cB) ∧ cB ≤ 80 ∧
        τ.reg l5Tot = tot + 1 ∧ τ.reg l5Fnd = fndL'.length ∧
        ArrL aL5Fnd fndL' τ ∧ (∀ a, a ≠ aL5Fnd → τ.arr a = σ.arr a) ∧ τ.pos = σ.pos := by
    by_cases h1 : 0 < x1M &&& P1M
    · have hokF : l5PairOK m datL datR = false := by
        cases h : l5PairOK m datL datR with
        | false => rfl
        | true => have := (hok_iff.mp h).1; omega
      refine ⟨σ12, _, l5_den_ite_t (e1 := .k 0) (e2 := .bin .and (.r l5J11) (.r l5X)) rfl rfl
          (by rw [ev_k0, ev_x1P1]; exact h1) rfl,
        by simp [ecost, cc], by simp [σ12], by simp [hokF, σ12, σ11, σ10, σ9, σ8, σ7, σ6, σ5, σ4, σ3, σ2, σ1, rFnd, hfndL],
        by simp only [hokF, Bool.false_eq_true, ↓reduceIte]; exact hArrFnd, fun _ _ => rfl, rfl⟩
    · have h1_eq : (x1M &&& P1M) = 0 := by omega
      have h1_nf : ¬ (ev E σ12 (.k 0) < ev E σ12 (.bin .and (.r l5J11) (.r l5X))) := by rw [ev_k0, ev_x1P1]; exact h1
      by_cases h2 : n1M &&& x1M < n1M
      · have hokF : l5PairOK m datL datR = false := by
          cases h : l5PairOK m datL datR with
          | false => rfl
          | true => have := (hok_iff.mp h).2.1; omega
        refine ⟨σ12, _, l5_den_ite_f rfl rfl h1_nf
            (l5_den_ite_t rfl rfl (by rw [ev_n1x1, ev_n1]; exact h2) rfl),
          by simp [ecost, cc], by simp [σ12], by simp [hokF, σ12, σ11, σ10, σ9, σ8, σ7, σ6, σ5, σ4, σ3, σ2, σ1, rFnd, hfndL],
          by simp only [hokF, Bool.false_eq_true, ↓reduceIte]; exact hArrFnd, fun _ _ => rfl, rfl⟩
      · have h2_eq : (n1M &&& x1M) = n1M := le_antisymm Nat.and_le_left (not_lt.mp h2)
        have h2_nf : ¬ (ev E σ12 (.bin .and (.r l5C) (.r l5J11)) < ev E σ12 (.r l5C)) := by rw [ev_n1x1, ev_n1]; exact h2
        by_cases h3 : 0 < x2M &&& P2M
        · have hokF : l5PairOK m datL datR = false := by
            cases h : l5PairOK m datL datR with
            | false => rfl
            | true => have := (hok_iff.mp h).2.2.1; omega
          refine ⟨σ12, _, l5_den_ite_f rfl rfl h1_nf
              (l5_den_ite_f rfl rfl h2_nf
                (l5_den_ite_t rfl rfl (by rw [ev_k0, ev_x2P2]; exact h3) rfl)),
            by simp [ecost, cc], by simp [σ12], by simp [hokF, σ12, σ11, σ10, σ9, σ8, σ7, σ6, σ5, σ4, σ3, σ2, σ1, rFnd, hfndL],
            by simp only [hokF, Bool.false_eq_true, ↓reduceIte]; exact hArrFnd, fun _ _ => rfl, rfl⟩
        · have h3_eq : (x2M &&& P2M) = 0 := by omega
          have h3_nf : ¬ (ev E σ12 (.k 0) < ev E σ12 (.bin .and (.r l5Z) (.r l5J9))) := by rw [ev_k0, ev_x2P2]; exact h3
          by_cases h4 : (S2M ^^^ P2M) &&& x2M < S2M ^^^ P2M
          · have hokF : l5PairOK m datL datR = false := by
              cases h : l5PairOK m datL datR with
              | false => rfl
              | true => have := (hok_iff.mp h).2.2.2; omega
            refine ⟨σ12, _, l5_den_ite_f rfl rfl h1_nf
                (l5_den_ite_f rfl rfl h2_nf
                  (l5_den_ite_f rfl rfl h3_nf
                    (l5_den_ite_t rfl rfl (by rw [ev_n2x2, ev_n2]; exact h4) rfl))),
              by simp [ecost, cc], by simp [σ12], by simp [hokF, σ12, σ11, σ10, σ9, σ8, σ7, σ6, σ5, σ4, σ3, σ2, σ1, rFnd, hfndL],
              by simp only [hokF, Bool.false_eq_true, ↓reduceIte]; exact hArrFnd, fun _ _ => rfl, rfl⟩
          · have h4_eq : ((S2M ^^^ P2M) &&& x2M) = (S2M ^^^ P2M) := le_antisymm Nat.and_le_left (not_lt.mp h4)
            have h4_nf : ¬ (ev E σ12 (.bin .and (.r l5J14) (.r l5Z)) < ev E σ12 (.r l5J14)) := by rw [ev_n2x2, ev_n2]; exact h4
            have hokT : l5PairOK m datL datR = true := hok_iff.mpr ⟨h1_eq, h2_eq, h3_eq, h4_eq⟩
            -- Both subtractions have zero underflow by `binAddSet_maskFin_eq`!
            have hPS1 : ∀ d, P1M.testBit d = true → S1M.testBit d = true := by
              simpa only [P1M, S1M, q1, B, hdatR_eq] using hPS_R _ hj_mem
            have hb1 := binAddSet_maskFin_eq (n := m) (base := 0) (by omega) hx1M hS1M_lt hP1M_lt hPS1 h1_eq h2_eq
            have hb2 := binAddSet_maskFin_eq (n := m) (base := 0) (by omega) hx2M_lt hS2M hP2M hPS_L h3_eq h4_eq
            have hle1 : n1M ≤ x1M ||| P1M := by simpa only [n1M, ← hb1.2.1] using hb1.2.2.1
            have hle2 : S2M ^^^ P2M ≤ x2M ||| P2M := by simpa only [← hb2.2.1] using hb2.2.2.1
            have hz1_lt : (x1M ||| P1M) - n1M < B := by simpa only [n1M, ← hb1.2.1] using hb1.2.2.2.1
            have hz2_lt : (x2M ||| P2M) - (S2M ^^^ P2M) < B := by simpa only [← hb2.2.1] using hb2.2.2.2.1
            set zM := ((x1M ||| P1M) - n1M) + ((x2M ||| P2M) - (S2M ^^^ P2M))
            set bM := b1M + b2M * 2 ^ e₁
            have hzM_lt : zM < 2 * B := by omega
            have hbM_lt : bM < 2 ^ f := by
              have h1' : (b2M + 1) * 2 ^ e₁ ≤ 2 ^ e₂ * 2 ^ e₁ := Nat.mul_le_mul_right _ hb2M_lt
              have h2' : 2 ^ e₂ * 2 ^ e₁ = 2 ^ f := by rw [← pow_add, show e₂ + e₁ = f by omega]
              have h3' : (b2M + 1) * 2 ^ e₁ = b2M * 2 ^ e₁ + 2 ^ e₁ := by ring
              omega
            set cw := (((uIdx * B + vIdx) * B + zM) * 2 ^ f + bM)
            have hcw_eq : cw = l5PairWord m e₁ e₂ f datL datR := by
              unfold l5PairWord; dsimp only [cw, zM, bM, n1M, B, P1M, S1M, x2M, extR, q2, q1, vIdx, b2M]
              rw [← hdatL_eq.1, ← hdatL_eq.2.1, ← hdatL_eq.2.2.1, ← hdatL_eq.2.2.2.1, ← hdatL_eq.2.2.2.2]
            have hcw_w : cw < 2 ^ E.w := by
              have h1' : uIdx * B + vIdx ≤ uIdx * B + B := by omega
              have h2' : (uIdx * B + vIdx) * B + zM ≤ (uIdx * B + B) * B + 2 * B :=
                Nat.add_le_add (Nat.mul_le_mul_right B h1') hzM_lt.le
              have h3' : ((uIdx * B + vIdx) * B + zM) * 2 ^ f ≤ ((uIdx * B + B) * B + 2 * B) * 2 ^ f :=
                Nat.mul_le_mul_right _ h2'
              omega
            have hq_mid2 : (uIdx * B + vIdx) * B + zM < 2 ^ E.w := by
              have h1' : ((uIdx * B + vIdx) * B + zM) * 1 ≤ ((uIdx * B + vIdx) * B + zM) * 2 ^ f :=
                Nat.mul_le_mul_left _ (Nat.two_pow_pos f)
              omega
            have hq_mid1 : uIdx * B + vIdx < 2 ^ E.w := by
              have h1' : (uIdx * B + vIdx) * 1 ≤ (uIdx * B + vIdx) * B := Nat.mul_le_mul_left _ hB_pos
              omega
            have hzM_w : zM < 2 ^ E.w := by omega
            have hbM_w : bM < 2 ^ E.w := lt_trans hbM_lt hF_w
            have hor1_lt : (x1M ||| P1M) < 2 ^ E.w := lt_trans (Nat.or_lt_two_pow hx1M hP1M_lt) hB_w
            have hor2_lt : (x2M ||| P2M) < 2 ^ E.w := lt_trans (Nat.or_lt_two_pow hx2M_lt hP2M) hB_w
            set σ13 := σ12.set l5D zM
            have d13 : den E (.asg l5D (.bin .add (.bin .sub (.bin .or (.r l5J11) (.r l5X)) (.r l5C))
                (.bin .sub (.bin .or (.r l5Z) (.r l5J9)) (.r l5J14)))) σ12 = (.ok σ13, 12) := by
              simpa [ecost] using al_asg (E := E) (σ := σ12) (x := l5D)
                (e := .bin .add (.bin .sub (.bin .or (.r l5J11) (.r l5X)) (.r l5C))
                  (.bin .sub (.bin .or (.r l5Z) (.r l5J9)) (.r l5J14))) (v := zM) rfl (by
                  simp only [ev, σ12, σ11, σ10, σ9, σ8, σ7, σ6, σ5, σ4, σ3, σ2, σ1, St.set_reg,
                    rJ11, rJ9, rJ14, Nat.mod_eq_of_lt (lt_trans hx1M hB_w), Nat.mod_eq_of_lt (lt_trans hP1M_lt hB_w),
                    Nat.mod_eq_of_lt (lt_trans hn1M_lt hB_w), Nat.mod_eq_of_lt (lt_trans hx2M_lt hB_w),
                    Nat.mod_eq_of_lt (lt_trans hP2M hB_w), Nat.mod_eq_of_lt hJ14_lt,
                    show l5J11 ≠ l5Tot by decide, show l5J11 ≠ l5C by decide, show l5J11 ≠ l5H by decide,
                    show l5J11 ≠ l5G by decide, show l5J11 ≠ l5V by decide, show l5J11 ≠ l5Z by decide,
                    show l5J11 ≠ l5Y by decide, show l5J11 ≠ l5X by decide, show l5J11 ≠ l5U by decide,
                    show l5X ≠ l5Tot by decide, show l5X ≠ l5C by decide, show l5X ≠ l5H by decide,
                    show l5X ≠ l5G by decide, show l5X ≠ l5V by decide, show l5X ≠ l5Z by decide,
                    show l5X ≠ l5Y by decide, show l5C ≠ l5Tot by decide,
                    show l5Z ≠ l5Tot by decide, show l5Z ≠ l5C by decide, show l5Z ≠ l5H by decide,
                    show l5Z ≠ l5G by decide, show l5Z ≠ l5V by decide,
                    show l5J9 ≠ l5Tot by decide, show l5J9 ≠ l5C by decide, show l5J9 ≠ l5H by decide,
                    show l5J9 ≠ l5G by decide, show l5J9 ≠ l5V by decide, show l5J9 ≠ l5Z by decide,
                    show l5J9 ≠ l5Y by decide, show l5J9 ≠ l5X by decide, show l5J9 ≠ l5U by decide,
                    show l5J14 ≠ l5Tot by decide, show l5J14 ≠ l5C by decide, show l5J14 ≠ l5H by decide,
                    show l5J14 ≠ l5G by decide, show l5J14 ≠ l5V by decide, show l5J14 ≠ l5Z by decide,
                    show l5J14 ≠ l5Y by decide, show l5J14 ≠ l5X by decide, show l5J14 ≠ l5U by decide, ↓reduceIte]
                  rw [show opv E.w .or x1M P1M = x1M ||| P1M from rfl,
                      show opv E.w .or x2M P2M = x2M ||| P2M from rfl,
                      opv_sub hle1 hor1_lt, opv_sub hle2 hor2_lt, opv_add hzM_w, Nat.mod_eq_of_lt hzM_w])
            set σ14 := σ13.set l5E bM
            have d14 : den E (.asg l5E (.bin .add (.r l5J13) (.bin .mul (.r l5H) (.r l5J5)))) σ13 = (.ok σ14, 6) := by
              simpa [ecost] using al_asg (E := E) (σ := σ13) (x := l5E)
                (e := .bin .add (.r l5J13) (.bin .mul (.r l5H) (.r l5J5))) (v := bM) rfl (by
                  simp only [ev, σ13, σ12, σ11, σ10, σ9, σ8, σ7, σ6, σ5, σ4, σ3, σ2, σ1, St.set_reg,
                    rJ13, rJ5, Nat.mod_eq_of_lt hb1_w, Nat.mod_eq_of_lt (lt_trans hb2M_lt he2_w), Nat.mod_eq_of_lt he1_w,
                    show l5J13 ≠ l5D by decide, show l5J13 ≠ l5Tot by decide, show l5J13 ≠ l5C by decide,
                    show l5J13 ≠ l5H by decide, show l5J13 ≠ l5G by decide, show l5J13 ≠ l5V by decide,
                    show l5J13 ≠ l5Z by decide, show l5J13 ≠ l5Y by decide, show l5J13 ≠ l5X by decide,
                    show l5J13 ≠ l5U by decide, show l5H ≠ l5D by decide, show l5H ≠ l5Tot by decide,
                    show l5H ≠ l5C by decide, show l5J5 ≠ l5D by decide, show l5J5 ≠ l5Tot by decide,
                    show l5J5 ≠ l5C by decide, show l5J5 ≠ l5H by decide, show l5J5 ≠ l5G by decide,
                    show l5J5 ≠ l5V by decide, show l5J5 ≠ l5Z by decide, show l5J5 ≠ l5Y by decide,
                    show l5J5 ≠ l5X by decide, show l5J5 ≠ l5U by decide, ↓reduceIte]
                  rw [opv_mul (by omega), opv_add hbM_w, Nat.mod_eq_of_lt hbM_w])
            set σ15 := σ14.set l5Q cw
            have d15 : den E (.asg l5Q (.bin .add (.bin .mul (.bin .add (.bin .mul
                (.bin .add (.bin .mul (.r l5J12) (.r l5PowM)) (.r l5G)) (.r l5PowM)) (.r l5D))
                (.r l5PowF)) (.r l5E))) σ14 = (.ok σ15, 14) := by
              simpa [ecost] using al_asg (E := E) (σ := σ14) (x := l5Q)
                (e := .bin .add (.bin .mul (.bin .add (.bin .mul
                  (.bin .add (.bin .mul (.r l5J12) (.r l5PowM)) (.r l5G)) (.r l5PowM)) (.r l5D))
                  (.r l5PowF)) (.r l5E)) (v := cw) rfl (by
                  simp only [ev, σ14, σ13, σ12, σ11, σ10, σ9, σ8, σ7, σ6, σ5, σ4, σ3, σ2, σ1, St.set_reg,
                    rJ12, rPowM, rPowF, Nat.mod_eq_of_lt hu_lt, Nat.mod_eq_of_lt hB_w,
                    Nat.mod_eq_of_lt (lt_trans hvIdx_lt hB_w), Nat.mod_eq_of_lt hzM_w,
                    Nat.mod_eq_of_lt hF_w, Nat.mod_eq_of_lt hbM_w,
                    show l5J12 ≠ l5E by decide, show l5J12 ≠ l5D by decide, show l5J12 ≠ l5Tot by decide,
                    show l5J12 ≠ l5C by decide, show l5J12 ≠ l5H by decide, show l5J12 ≠ l5G by decide,
                    show l5J12 ≠ l5V by decide, show l5J12 ≠ l5Z by decide, show l5J12 ≠ l5Y by decide,
                    show l5J12 ≠ l5X by decide, show l5J12 ≠ l5U by decide,
                    show l5PowM ≠ l5E by decide, show l5PowM ≠ l5D by decide, show l5PowM ≠ l5Tot by decide,
                    show l5PowM ≠ l5C by decide, show l5PowM ≠ l5H by decide, show l5PowM ≠ l5G by decide,
                    show l5PowM ≠ l5V by decide, show l5PowM ≠ l5Z by decide, show l5PowM ≠ l5Y by decide,
                    show l5PowM ≠ l5X by decide, show l5PowM ≠ l5U by decide,
                    show l5G ≠ l5E by decide, show l5G ≠ l5D by decide, show l5G ≠ l5Tot by decide,
                    show l5G ≠ l5C by decide, show l5G ≠ l5H by decide,
                    show l5D ≠ l5E by decide,
                    show l5PowF ≠ l5E by decide, show l5PowF ≠ l5D by decide, show l5PowF ≠ l5Tot by decide,
                    show l5PowF ≠ l5C by decide, show l5PowF ≠ l5H by decide, show l5PowF ≠ l5G by decide,
                    show l5PowF ≠ l5V by decide, show l5PowF ≠ l5Z by decide, show l5PowF ≠ l5Y by decide,
                    show l5PowF ≠ l5X by decide, show l5PowF ≠ l5U by decide, ↓reduceIte]
                  have hcw_w' : ((uIdx * B + vIdx) * B + zM) * 2 ^ f + bM < 2 ^ E.w := hcw_w
                  have hmid_u : uIdx * B < 2 ^ E.w := lt_of_le_of_lt (Nat.le_add_right _ vIdx) hq_mid1
                  have hmid_mul : (uIdx * B + vIdx) * B < 2 ^ E.w := lt_of_le_of_lt (Nat.le_add_right _ zM) hq_mid2
                  have hmid_mul2 : ((uIdx * B + vIdx) * B + zM) * 2 ^ f < 2 ^ E.w := lt_of_le_of_lt (Nat.le_add_right _ bM) hcw_w'
                  rw [opv_mul hmid_u, opv_add hq_mid1,
                      opv_mul hmid_mul, opv_add hq_mid2,
                      opv_mul hmid_mul2, opv_add hcw_w',
                      Nat.mod_eq_of_lt hcw_w'])
            have rFnd15 : σ15.reg l5Fnd = fnd := by
              simp [σ15, σ14, σ13, σ12, σ11, σ10, σ9, σ8, σ7, σ6, σ5, σ4, σ3, σ2, σ1, rFnd]
            have rQ15 : σ15.reg l5Q = cw := by simp [σ15]
            set σ16 := σ15.setA aL5Fnd fnd cw
            have d16 : den E (.sto aL5Fnd (.r l5Fnd) (.r l5Q)) σ15 = (.ok σ16, 5) := by
              simp only [den, sf, ev, rFnd15, rQ15, Nat.mod_eq_of_lt (by omega : fnd < 2 ^ E.w), hAfnd,
                decide_true, Bool.and_self, ↓reduceIte, Nat.mod_eq_of_lt hcw_w, ecost]; rfl
            set σ17 := σ16.set l5Fnd (fnd + 1)
            have d17 : den E (.asg l5Fnd (.bin .add (.r l5Fnd) (.k 1))) σ16 = (.ok σ17, 6) := by
              simpa [ecost, cc] using al_asg (E := E) (σ := σ16) (x := l5Fnd)
                (e := .bin .add (.r l5Fnd) (.k 1)) (v := fnd + 1) rfl (by
                  simp [ev, σ16, rFnd15, Nat.mod_eq_of_lt (by omega : fnd < 2 ^ E.w),
                    Nat.mod_eq_of_lt h1w, opv_add hFndW, Nat.mod_eq_of_lt hFndW])
            refine ⟨σ17, _, l5_den_ite_f rfl rfl h1_nf
                (l5_den_ite_f rfl rfl h2_nf
                  (l5_den_ite_f rfl rfl h3_nf
                    (l5_den_ite_f rfl rfl h4_nf
                      (den_seq d13 (den_seq d14 (den_seq d15 (den_seq d16 d17))))))),
              by simp [ecost, cc], by simp [σ17, σ16, σ15, σ14, σ13, σ12],
              by simp [hokT, σ17, hfndL], ?_,
              fun a ha => by rw [show σ17.arr a = σ16.arr a from rfl, l5_setA_arr_ne _ _ _ ha]; rfl, rfl⟩
            simp only [hokT, ↓reduceIte, ← hcw_eq]
            intro i hi
            rw [List.length_append, List.length_singleton, hfndL] at hi
            rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
            · simp only [σ17, St.set_arr, σ16, St.setA_arr, ↓reduceIte, hlt.ne]
              rw [List.getElem_append_left (by omega)]
              exact hArrFnd i (by omega)
            · simp only [σ17, St.set_arr, σ16, St.setA_arr, ↓reduceIte]
              rw [List.getElem_append_right (by omega)]
              simp [hfndL]
  obtain ⟨τ, cB, denB, hcB, hTot', hFnd', hArr', hNe', hPos'⟩ := hbranch
  have hall : den E (l5JoinPairC rLo) σ =
      (.ok τ, 9 + (5 + (4 + (4 + (4 + (4 + (4 + (4 + (4 + (4 + (4 + (6 + cB)))))))))))) :=
    den_seq d1 (den_seq d2 (den_seq d3 (den_seq d4 (den_seq d5 (den_seq d6
      (den_seq d7 (den_seq d8 (den_seq d9 (den_seq d10 (den_seq d11 (den_seq d12 denB)))))))))))
  exact ⟨τ, _, hall, by omega, hTot', hFnd', hArr',
    fun y hy => den_frame (E := E) (l5JoinPairC rLo) σ _ (by rw [hall]) y hy, hNe', hPos'⟩

private theorem l5JoinRangeC_den (rLo rHi m e₁ e₂ f uIdx b1M x1M S2M P2M lo hi datL tot0 cap : ℕ)
    (recsR : List (ℕ × ℕ)) (J fndL0 : List ℕ) (σ : St)
    (hLoHi : (rLo = l5Lo1 ∧ rHi = l5Hi1) ∨ (rLo = l5Lo2 ∧ rHi = l5Hi2))
    (hw : 1 ≤ E.w) (hmw : m < E.w) (hf_w : f < E.w)
    (hrCap_w : recsR.length + 1 < 2 ^ E.w)
    (hClW : ((uIdx * 2 ^ m + 2 ^ m) * 2 ^ m + 2 * 2 ^ m) * 2 ^ f + 2 ^ f < 2 ^ E.w)
    (hb1_lt : b1M < 2 ^ e₁) (hb2_lt : ∀ r ∈ recsR, (r.2 / 2 ^ m / 2 ^ m / 2 ^ m) % 2 ^ e₂ < 2 ^ e₂)
    (he_sum : e₁ + e₂ = f)
    (hV_lt : ∀ r ∈ recsR, r.2 / 2 ^ m / 2 ^ m / 2 ^ m / 2 ^ e₂ < 2 ^ m)
    (hPS_L : ∀ d, P2M.testBit d = true → S2M.testBit d = true)
    (hPS_R : ∀ r ∈ recsR, ∀ d, (r.2 % 2 ^ m).testBit d = true → ((r.2 / 2 ^ m) % 2 ^ m).testBit d = true)
    (hDatR_w : ∀ r ∈ recsR, r.2 < 2 ^ E.w)
    (hCapW : cap + 2 < 2 ^ E.w)
    (hAcap : E.A * (cap + 2) ≤ 2 ^ (E.w - 1))
    (hAr : E.A * (recsR.length + 2) ≤ 2 ^ (E.w - 1))
    (hJlen : J.length = recsR.length)
    (hJ_w : ∀ w ∈ J, w < 2 ^ E.w) (hJ_mod : ∀ w ∈ J, w % (recsR.length + 1) < recsR.length)
    (hlo_hi : lo ≤ hi) (hhi_le : hi ≤ J.length)
    (htot_le : tot0 + (hi - lo) ≤ cap) (hfnd0_le : fndL0.length ≤ tot0)
    (hx1M : x1M < 2 ^ m) (hS2M : S2M < 2 ^ m) (hP2M : P2M < 2 ^ m)
    (hdatL_eq : P2M = datL % 2 ^ m ∧ S2M = (datL / 2 ^ m) % 2 ^ m ∧ x1M = (datL / 2 ^ m / 2 ^ m) % 2 ^ m ∧
      uIdx = (datL / 2 ^ m / 2 ^ m / 2 ^ m) / 2 ^ e₁ ∧ b1M = (datL / 2 ^ m / 2 ^ m / 2 ^ m) % 2 ^ e₁)
    (rPowM : σ.reg l5PowM = 2 ^ m) (rPowF : σ.reg l5PowF = 2 ^ f)
    (rJ4 : σ.reg l5J4 = recsR.length + 1) (rJ5 : σ.reg l5J5 = 2 ^ e₁) (rJ6 : σ.reg l5J6 = 2 ^ e₂)
    (rLo_v : σ.reg rLo = lo) (rHi_v : σ.reg rHi = hi)
    (rJ9 : σ.reg l5J9 = P2M) (rJ11 : σ.reg l5J11 = x1M)
    (rJ12 : σ.reg l5J12 = uIdx) (rJ13 : σ.reg l5J13 = b1M) (rJ14 : σ.reg l5J14 = S2M ^^^ P2M)
    (rTot : σ.reg l5Tot = tot0) (rFnd : σ.reg l5Fnd = fndL0.length)
    (hArrJK : ArrL aL5JKey J σ) (hArrRD : ArrL aL5RRDat (recsR.map Prod.snd) σ)
    (hArrFnd : ArrL aL5Fnd fndL0 σ) :
    let seg := (J.drop lo).take (hi - lo)
    let fndL' := fndL0 ++ joinRangeWords m e₁ e₂ f (recsR.length + 1) datL recsR seg
    ∃ τ c, den E (l5JoinRangeC rLo rHi) σ = (.ok τ, c) ∧ c ≤ 144 * (hi - lo) + 12 ∧
      τ.reg l5Tot = tot0 + (hi - lo) ∧ τ.reg l5Fnd = fndL'.length ∧
      ArrL aL5Fnd fndL' τ ∧
      (∀ y, y ∉ wr (l5JoinRangeC rLo rHi) → τ.reg y = σ.reg y) ∧
      (∀ a, a ≠ aL5Fnd → τ.arr a = σ.arr a) ∧ τ.pos = σ.pos := by
  have hlo_w : lo < 2 ^ E.w := by omega
  have hhi_w : hi < 2 ^ E.w := by omega
  have hlen_w : hi - lo < 2 ^ E.w := by omega
  set σ1 := σ.set l5J2 (hi - lo)
  have d1 : den E (.asg l5J2 (.bin .sub (.r rHi) (.r rLo))) σ = (.ok σ1, 4) := by
    simpa [ecost] using al_asg (E := E) (σ := σ) (x := l5J2) (e := .bin .sub (.r rHi) (.r rLo)) (v := hi - lo) rfl (by
      simp only [ev, rHi_v, rLo_v, Nat.mod_eq_of_lt hhi_w, Nat.mod_eq_of_lt hlo_w]
      rw [opv_sub hlo_hi hhi_w, Nat.mod_eq_of_lt hlen_w])
  have hPair_pres : ∀ r, r ∈ [l5PowM, l5PowF, l5J4, l5J5, l5J6, rLo, l5J9, l5J11, l5J12, l5J13, l5J14] →
      r ∉ wr (l5JoinPairC rLo) := by
    intro r hr
    rcases hLoHi with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have hall : ([l5PowM, l5PowF, l5J4, l5J5, l5J6, l5Lo1, l5J9, l5J11, l5J12, l5J13, l5J14]).all
          (fun x => decide (x ∉ wr (l5JoinPairC l5Lo1))) = true := by decide +kernel
      exact of_decide_eq_true (List.all_eq_true.mp hall r hr)
    · have hall : ([l5PowM, l5PowF, l5J4, l5J5, l5J6, l5Lo2, l5J9, l5J11, l5J12, l5J13, l5J14]).all
          (fun x => decide (x ∉ wr (l5JoinPairC l5Lo2))) = true := by decide +kernel
      exact of_decide_eq_true (List.all_eq_true.mp hall r hr)
  have hLoR : rLo = l5Lo1 ∨ rLo = l5Lo2 := hLoHi.imp And.left And.left
  let pref : ℕ → List ℕ := fun t => fndL0 ++ joinRangeWords m e₁ e₂ f (recsR.length + 1) datL recsR ((J.drop lo).take t)
  let I : ℕ → St → Prop := fun t τ =>
    τ.reg l5PowM = 2 ^ m ∧ τ.reg l5PowF = 2 ^ f ∧ τ.reg l5J4 = recsR.length + 1 ∧
    τ.reg l5J5 = 2 ^ e₁ ∧ τ.reg l5J6 = 2 ^ e₂ ∧ τ.reg rLo = lo ∧
    τ.reg l5J9 = P2M ∧ τ.reg l5J11 = x1M ∧ τ.reg l5J12 = uIdx ∧ τ.reg l5J13 = b1M ∧
    τ.reg l5J14 = S2M ^^^ P2M ∧ τ.reg l5Tot = tot0 + t ∧ τ.reg l5Fnd = (pref t).length ∧
    ArrL aL5Fnd (pref t) τ ∧ (∀ a, a ≠ aL5Fnd → τ.arr a = σ.arr a) ∧ τ.pos = σ.pos
  have hI0 : I 0 σ1 := by
    have hne : rLo ≠ l5J2 := by rcases hLoR with rfl | rfl <;> decide
    refine ⟨by simp [σ1, rPowM], by simp [σ1, rPowF], by simp [σ1, rJ4], by simp [σ1, rJ5],
      by simp [σ1, rJ6], by simp [σ1, hne, rLo_v], by simp [σ1, rJ9], by simp [σ1, rJ11],
      by simp [σ1, rJ12], by simp [σ1, rJ13], by simp [σ1, rJ14], by simp [σ1, rTot],
      by simp [σ1, rFnd, pref, joinRangeWords], by simpa [pref, joinRangeWords] using ArrL.set hArrFnd l5J2 (hi - lo),
      fun _ _ => rfl, rfl⟩
  obtain ⟨τ2, c2, d2, hc2, hI2⟩ := rep_inv (E := E) (s := l5JoinPairC rLo) (c := l5J1) (n := l5J2) (σ := σ1)
    (by simp [σ1, hlen_w]) 140 I hI0 (by
      intro t ht τ ⟨p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, pTot, pFnd, pArr, pNe, pPos⟩
      have ht' : t < hi - lo := by simp [σ1] at ht; exact ht
      have hltJ : lo + t < J.length := by omega
      have hpref_len : (pref t).length ≤ tot0 + t := by
        have h1 := joinRangeWords_length_le m e₁ e₂ f (recsR.length + 1) datL recsR ((J.drop lo).take t)
        have h2 : ((J.drop lo).take t).length ≤ t := List.length_take_le _ _
        simp only [pref, List.length_append]; omega
      set τ0 := τ.set l5J1 t
      have hne_lo : rLo ≠ l5J1 := by rcases hLoR with rfl | rfl <;> decide
      have hw_mem : J[lo + t]'hltJ ∈ J := List.getElem_mem hltJ
      obtain ⟨τ', cP, denP, hcP, hTot', hFnd', hArr', hfrP, hNe', hPos'⟩ :=
        l5JoinPairC_den (E := E) rLo m e₁ e₂ f uIdx b1M x1M S2M P2M lo t (J[lo + t]'hltJ) datL (tot0 + t)
          (pref t).length recsR (pref t) τ0 hLoR hw hmw hf_w hrCap_w hClW hb1_lt hb2_lt he_sum hV_lt
          hPS_L hPS_R hDatR_w (by omega) (by omega)
          (le_trans (Nat.mul_le_mul_left _ (by omega)) hAcap)
          (le_trans (Nat.mul_le_mul_left _ (by omega)) hAr)
          (le_trans (Nat.mul_le_mul_left _ (by omega)) hAr)
          (hJ_w _ hw_mem) (hJ_mod _ hw_mem) (by omega) hx1M hS2M hP2M hdatL_eq
          (by simp [τ0, p1]) (by simp [τ0, p2]) (by simp [τ0, p3]) (by simp [τ0, p4]) (by simp [τ0, p5])
          (by simp [τ0, hne_lo, p6]) (by simp [τ0]) (by simp [τ0, p7]) (by simp [τ0, p8])
          (by simp [τ0, p9]) (by simp [τ0, p10]) (by simp [τ0, p11]) (by simp [τ0, pTot])
          (by simp [τ0, pFnd]) rfl
          (by rw [show τ0.arr aL5JKey = σ.arr aL5JKey from pNe aL5JKey (by decide)]; exact hArrJK (lo + t) hltJ)
          (by intro k hk; rw [show τ0.arr aL5RRDat = σ.arr aL5RRDat from pNe aL5RRDat (by decide)]; exact hArrRD k hk)
          (ArrL.set pArr _ _)
      have htake_succ : (J.drop lo).take (t + 1) = (J.drop lo).take t ++ [J[lo + t]'hltJ] := by
        have ht_drop : t < (J.drop lo).length := by rw [List.length_drop]; omega
        rw [List.take_succ_eq_append_getElem ht_drop, List.getElem_drop]
      have hpref_succ : pref (t + 1) =
          if l5PairOK m datL (recsR.getD (J[lo + t]'hltJ % (recsR.length + 1)) (0, 0)).2 then
            pref t ++ [l5PairWord m e₁ e₂ f datL (recsR.getD (J[lo + t]'hltJ % (recsR.length + 1)) (0, 0)).2]
          else pref t := by
        simp only [pref, htake_succ, joinRangeWords_append]
        unfold joinRangeWords; simp only [List.filterMap_cons, List.filterMap_nil]
        split_ifs <;> simp [List.append_assoc]
      refine ⟨τ', cP, denP, hcP,
        by rw [hfrP _ (hPair_pres l5PowM (by simp))]; simp [τ0, p1],
        by rw [hfrP _ (hPair_pres l5PowF (by simp))]; simp [τ0, p2],
        by rw [hfrP _ (hPair_pres l5J4 (by simp))]; simp [τ0, p3],
        by rw [hfrP _ (hPair_pres l5J5 (by simp))]; simp [τ0, p4],
        by rw [hfrP _ (hPair_pres l5J6 (by simp))]; simp [τ0, p5],
        by rw [hfrP _ (hPair_pres rLo (by simp))]; simp [τ0, hne_lo, p6],
        by rw [hfrP _ (hPair_pres l5J9 (by simp))]; simp [τ0, p7],
        by rw [hfrP _ (hPair_pres l5J11 (by simp))]; simp [τ0, p8],
        by rw [hfrP _ (hPair_pres l5J12 (by simp))]; simp [τ0, p9],
        by rw [hfrP _ (hPair_pres l5J13 (by simp))]; simp [τ0, p10],
        by rw [hfrP _ (hPair_pres l5J14 (by simp))]; simp [τ0, p11],
        by rw [hTot']; omega, by rw [hpref_succ]; exact hFnd',
        by rw [hpref_succ]; exact hArr',
        fun a ha => by rw [hNe' a ha]; exact pNe a ha, hPos'.trans pPos⟩)
  have rJ2_1 : σ1.reg l5J2 = hi - lo := by simp [σ1]
  rw [rJ2_1] at d2 hc2 hI2
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hTot2, hFnd2, hArr2, hNe2, hPos2⟩ := hI2
  have hall : den E (l5JoinRangeC rLo rHi) σ = (.ok (τ2.set l5J1 (hi - lo)), 4 + c2) := den_seq d1 d2
  refine ⟨τ2.set l5J1 (hi - lo), _, hall, by omega,
    by simp [hTot2], by simp [hFnd2, pref], by simpa [pref] using ArrL.set hArr2 l5J1 (hi - lo),
    fun y hy => den_frame (E := E) (l5JoinRangeC rLo rHi) σ _ (by rw [hall]) y hy,
    hNe2, hPos2⟩

private theorem l5JoinUnpackLC_den (m e₁ P lenR logCap i kL datL : ℕ) (σ : St)
    (hA : 1 ≤ E.A) (hw : 1 ≤ E.w) (hP : 0 < P) (hmw : m < E.w) (he1w : e₁ < E.w)
    (hP_w : P < 2 ^ E.w) (hkL_w : kL < 2 ^ E.w) (hDatL_w : datL < 2 ^ E.w)
    (hLenR_w : lenR < 2 ^ E.w) (hLogW : logCap < 2 ^ E.w)
    (hAl : E.A * (i + 1) ≤ 2 ^ (E.w - 1))
    (rPowM : σ.reg l5PowM = 2 ^ m) (rP : σ.reg l5P = P) (rLenR : σ.reg l5LenR = lenR)
    (rLogCap : σ.reg l5LogCap = logCap) (rJ0 : σ.reg l5J0 = i) (rJ5 : σ.reg l5J5 = 2 ^ e₁)
    (hLK : σ.arr aL5RLKey i = kL) (hLD : σ.arr aL5RLDat i = datL) :
    let B := 2 ^ m
    ∃ τ c, den E l5JoinUnpackLC σ = (.ok τ, c) ∧ c ≤ 60 ∧
      τ.reg l5J7 = kL ∧ τ.reg l5J8 = kL % P ∧
      τ.reg l5J9 = datL % B ∧ τ.reg l5J11 = (datL / B / B) % B ∧
      τ.reg l5J12 = (datL / B / B / B) / 2 ^ e₁ ∧ τ.reg l5J13 = (datL / B / B / B) % 2 ^ e₁ ∧
      τ.reg l5J14 = ((datL / B) % B) ^^^ (datL % B) ∧
      τ.reg bN = lenR ∧ τ.reg bS = logCap ∧
      (∀ y, y ∉ wr l5JoinUnpackLC → τ.reg y = σ.reg y) ∧ τ.arr = σ.arr ∧ τ.pos = σ.pos := by
  set B := 2 ^ m
  set remL := kL % P
  have hB_pos : 0 < B := Nat.two_pow_pos m
  have hB_w : B < 2 ^ E.w := Nat.pow_lt_pow_right (by norm_num) hmw
  have he1_w : 2 ^ e₁ < 2 ^ E.w := Nat.pow_lt_pow_right (by norm_num) he1w
  have hi_w : i < 2 ^ E.w := lt_of_A hA hw hAl
  have hremL_w : remL < 2 ^ E.w := lt_trans (Nat.mod_lt kL hP) hP_w
  set P2M := datL % B; set q1 := datL / B; set S2M := q1 % B; set q2 := q1 / B
  set x1M := q2 % B; set extL := q2 / B; set uIdx := extL / 2 ^ e₁; set b1M := extL % 2 ^ e₁
  set n2M := S2M ^^^ P2M
  have hq1_w : q1 < 2 ^ E.w := lt_of_le_of_lt (Nat.div_le_self _ _) hDatL_w
  have hq2_w : q2 < 2 ^ E.w := lt_of_le_of_lt (Nat.div_le_self _ _) hq1_w
  have hextL_w : extL < 2 ^ E.w := lt_of_le_of_lt (Nat.div_le_self _ _) hq2_w
  have hu_w : uIdx < 2 ^ E.w := lt_of_le_of_lt (Nat.div_le_self _ _) hextL_w
  have hb1_w : b1M < 2 ^ E.w := lt_trans (Nat.mod_lt _ (Nat.two_pow_pos e₁)) he1_w
  have hP2_w : P2M < 2 ^ E.w := lt_trans (Nat.mod_lt _ hB_pos) hB_w
  have hS2_w : S2M < 2 ^ E.w := lt_trans (Nat.mod_lt _ hB_pos) hB_w
  have hx1_w : x1M < 2 ^ E.w := lt_trans (Nat.mod_lt _ hB_pos) hB_w
  have hn2_w : n2M < 2 ^ E.w := lt_trans (Nat.xor_lt_two_pow (Nat.mod_lt _ hB_pos) (Nat.mod_lt _ hB_pos)) hB_w
  set σ1 := σ.set l5J7 kL
  have d1 : den E (.asg l5J7 (.ld aL5RLKey (.r l5J0))) σ = (.ok σ1, 5) := by
    simpa [ecost] using al_asg (E := E) (σ := σ) (x := l5J7) (e := .ld aL5RLKey (.r l5J0)) (v := kL)
      (by simp [sf, ev, rJ0, Nat.mod_eq_of_lt hi_w, hAl])
      (by simp [ev, rJ0, Nat.mod_eq_of_lt hi_w, hLK, Nat.mod_eq_of_lt hkL_w])
  set σ2 := σ1.set l5J8 remL
  have d2 : den E (.asg l5J8 (.bin .rem (.r l5J7) (.r l5P))) σ1 = (.ok σ2, 4) := by
    simpa [ecost] using al_asg (E := E) (σ := σ1) (x := l5J8) (e := .bin .rem (.r l5J7) (.r l5P)) (v := remL) rfl
      (by simp [ev, σ1, rP, Nat.mod_eq_of_lt hkL_w, Nat.mod_eq_of_lt hP_w, opv, Nat.mod_eq_of_lt hremL_w, remL])
  set σ3 := σ2.set l5V datL
  have d3 : den E (.asg l5V (.ld aL5RLDat (.r l5J0))) σ2 = (.ok σ3, 5) := by
    simpa [ecost] using al_asg (E := E) (σ := σ2) (x := l5V) (e := .ld aL5RLDat (.r l5J0)) (v := datL)
      (by simp [sf, ev, σ2, σ1, rJ0, Nat.mod_eq_of_lt hi_w, hAl])
      (by simp [ev, σ2, σ1, rJ0, Nat.mod_eq_of_lt hi_w, hLD, Nat.mod_eq_of_lt hDatL_w])
  set σ4 := σ3.set l5J9 P2M
  have d4 : den E (.asg l5J9 (.bin .rem (.r l5V) (.r l5PowM))) σ3 = (.ok σ4, 4) := by
    simpa [ecost] using al_asg (E := E) (σ := σ3) (x := l5J9) (e := .bin .rem (.r l5V) (.r l5PowM)) (v := P2M) rfl
      (by simp [ev, σ3, σ2, σ1, rPowM, Nat.mod_eq_of_lt hDatL_w, Nat.mod_eq_of_lt hB_w, opv, Nat.mod_eq_of_lt hP2_w, P2M])
  set σ5 := σ4.set l5V q1
  have d5 : den E (.asg l5V (.bin .div (.r l5V) (.r l5PowM))) σ4 = (.ok σ5, 4) := by
    simpa [ecost] using al_asg (E := E) (σ := σ4) (x := l5V) (e := .bin .div (.r l5V) (.r l5PowM)) (v := q1) rfl
      (by simp [ev, σ4, σ3, σ2, σ1, rPowM, Nat.mod_eq_of_lt hDatL_w, Nat.mod_eq_of_lt hB_w, opv, Nat.mod_eq_of_lt hq1_w, q1])
  set σ6 := σ5.set l5J10 S2M
  have d6 : den E (.asg l5J10 (.bin .rem (.r l5V) (.r l5PowM))) σ5 = (.ok σ6, 4) := by
    simpa [ecost] using al_asg (E := E) (σ := σ5) (x := l5J10) (e := .bin .rem (.r l5V) (.r l5PowM)) (v := S2M) rfl
      (by simp [ev, σ5, σ4, σ3, σ2, σ1, rPowM, Nat.mod_eq_of_lt hq1_w, Nat.mod_eq_of_lt hB_w, opv, Nat.mod_eq_of_lt hS2_w, S2M])
  set σ7 := σ6.set l5V q2
  have d7 : den E (.asg l5V (.bin .div (.r l5V) (.r l5PowM))) σ6 = (.ok σ7, 4) := by
    simpa [ecost] using al_asg (E := E) (σ := σ6) (x := l5V) (e := .bin .div (.r l5V) (.r l5PowM)) (v := q2) rfl
      (by simp [ev, σ6, σ5, σ4, σ3, σ2, σ1, rPowM, Nat.mod_eq_of_lt hq1_w, Nat.mod_eq_of_lt hB_w, opv, Nat.mod_eq_of_lt hq2_w, q2])
  set σ8 := σ7.set l5J11 x1M
  have d8 : den E (.asg l5J11 (.bin .rem (.r l5V) (.r l5PowM))) σ7 = (.ok σ8, 4) := by
    simpa [ecost] using al_asg (E := E) (σ := σ7) (x := l5J11) (e := .bin .rem (.r l5V) (.r l5PowM)) (v := x1M) rfl
      (by simp [ev, σ7, σ6, σ5, σ4, σ3, σ2, σ1, rPowM, Nat.mod_eq_of_lt hq2_w, Nat.mod_eq_of_lt hB_w, opv, Nat.mod_eq_of_lt hx1_w, x1M])
  set σ9 := σ8.set l5V extL
  have d9 : den E (.asg l5V (.bin .div (.r l5V) (.r l5PowM))) σ8 = (.ok σ9, 4) := by
    simpa [ecost] using al_asg (E := E) (σ := σ8) (x := l5V) (e := .bin .div (.r l5V) (.r l5PowM)) (v := extL) rfl
      (by simp [ev, σ8, σ7, σ6, σ5, σ4, σ3, σ2, σ1, rPowM, Nat.mod_eq_of_lt hq2_w, Nat.mod_eq_of_lt hB_w, opv, Nat.mod_eq_of_lt hextL_w, extL])
  have rV_9 : σ9.reg l5V = extL := by simp [σ9]
  have rJ5_9 : σ9.reg l5J5 = 2 ^ e₁ := by simp [σ9, σ8, σ7, σ6, σ5, σ4, σ3, σ2, σ1, rJ5]
  set σ10 := σ9.set l5J12 uIdx
  have d10 : den E (.asg l5J12 (.bin .div (.r l5V) (.r l5J5))) σ9 = (.ok σ10, 4) := by
    simpa [ecost] using al_asg (E := E) (σ := σ9) (x := l5J12) (e := .bin .div (.r l5V) (.r l5J5)) (v := uIdx) rfl
      (by simp [ev, rV_9, rJ5_9, Nat.mod_eq_of_lt hextL_w, Nat.mod_eq_of_lt he1_w, opv, Nat.mod_eq_of_lt hu_w, uIdx])
  have rV_10 : σ10.reg l5V = extL := by simp [σ10, rV_9]
  have rJ5_10 : σ10.reg l5J5 = 2 ^ e₁ := by simp [σ10, rJ5_9]
  set σ11 := σ10.set l5J13 b1M
  have d11 : den E (.asg l5J13 (.bin .rem (.r l5V) (.r l5J5))) σ10 = (.ok σ11, 4) := by
    simpa [ecost] using al_asg (E := E) (σ := σ10) (x := l5J13) (e := .bin .rem (.r l5V) (.r l5J5)) (v := b1M) rfl
      (by simp [ev, rV_10, rJ5_10, Nat.mod_eq_of_lt hextL_w, Nat.mod_eq_of_lt he1_w, opv, Nat.mod_eq_of_lt hb1_w, b1M])
  have rJ9_11 : σ11.reg l5J9 = P2M := by simp [σ11, σ10, σ9, σ8, σ7, σ6, σ5, σ4]
  have rJ10_11 : σ11.reg l5J10 = S2M := by simp [σ11, σ10, σ9, σ8, σ7, σ6]
  set σ12 := σ11.set l5J14 n2M
  have d12 : den E (.asg l5J14 (.bin .xor (.r l5J10) (.r l5J9))) σ11 = (.ok σ12, 4) := by
    simpa [ecost] using al_asg (E := E) (σ := σ11) (x := l5J14) (e := .bin .xor (.r l5J10) (.r l5J9)) (v := n2M) rfl
      (by simp [ev, rJ10_11, rJ9_11, Nat.mod_eq_of_lt hS2_w, Nat.mod_eq_of_lt hP2_w, opv, Nat.mod_eq_of_lt hn2_w, n2M])
  have rLR_12 : σ12.reg l5LenR = lenR := by
    have h1 : σ12.reg l5LenR = σ6.reg l5LenR := by simp [σ12, σ11, σ10, σ9, σ8, σ7]
    rw [h1]; simp [σ6, σ5, σ4, σ3, σ2, σ1, rLenR]
  set σ13 := σ12.set bN lenR
  have d13 : den E (.asg bN (.r l5LenR)) σ12 = (.ok σ13, 2) := by
    simpa [ecost] using al_asg (E := E) (σ := σ12) (x := bN) (e := .r l5LenR) (v := lenR) rfl
      (by simp [ev, rLR_12, Nat.mod_eq_of_lt hLenR_w])
  have rLog_13 : σ13.reg l5LogCap = logCap := by
    have h1 : σ13.reg l5LogCap = σ6.reg l5LogCap := by simp [σ13, σ12, σ11, σ10, σ9, σ8, σ7]
    rw [h1]; simp [σ6, σ5, σ4, σ3, σ2, σ1, rLogCap]
  set σ14 := σ13.set bS logCap
  have d14 : den E (.asg bS (.r l5LogCap)) σ13 = (.ok σ14, 2) := by
    simpa [ecost] using al_asg (E := E) (σ := σ13) (x := bS) (e := .r l5LogCap) (v := logCap) rfl
      (by simp [ev, rLog_13, Nat.mod_eq_of_lt hLogW])
  have hall : den E l5JoinUnpackLC σ = (.ok σ14, 5 + (4 + (5 + (4 + (4 + (4 + (4 + (4 + (4 + (4 + (4 + (4 + (2 + 2))))))))))))) :=
    den_seq d1 (den_seq d2 (den_seq d3 (den_seq d4 (den_seq d5 (den_seq d6 (den_seq d7 (den_seq d8
      (den_seq d9 (den_seq d10 (den_seq d11 (den_seq d12 (den_seq d13 d14))))))))))))
  have h14_7 : ∀ r, r ≠ bS → r ≠ bN → r ≠ l5J14 → r ≠ l5J13 → r ≠ l5J12 → r ≠ l5V → r ≠ l5J11 → σ14.reg r = σ7.reg r :=
    fun r h1 h2 h3 h4 h5 h6 h7 => by simp [σ14, σ13, σ12, σ11, σ10, σ9, σ8, h1, h2, h3, h4, h5, h6, h7]
  refine ⟨σ14, _, hall, by omega,
    by rw [h14_7 l5J7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; simp [σ7, σ6, σ5, σ4, σ3, σ2, σ1],
    by rw [h14_7 l5J8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; simp [σ7, σ6, σ5, σ4, σ3, σ2],
    by simp [σ14, σ13, σ12, rJ9_11, P2M],
    by simp [σ14, σ13, σ12, σ11, σ10, σ9, σ8, x1M, q2, q1],
    by simp [σ14, σ13, σ12, σ11, σ10, uIdx, extL, q2, q1],
    by simp [σ14, σ13, σ12, σ11, b1M, extL, q2, q1],
    by simp [σ14, σ13, σ12, n2M, S2M, P2M, q1],
    by simp [σ14, σ13], by simp [σ14],
    fun y hy => den_frame (E := E) l5JoinUnpackLC σ _ (by rw [hall]) y hy, rfl, rfl⟩

private theorem l5JoinSearchC_den (P keySpan logCap kL : ℕ) (recsR : List (ℕ × ℕ)) (J : List ℕ) (σ : St)
    (hA : 1 ≤ E.A) (hw : 1 ≤ E.w) (hP : 0 < P)
    (hKeySpan : P * keySpan * (recsR.length + 1) < 2 ^ E.w) (hkL : kL < keySpan)
    (hJlen : J.length = recsR.length) (hJsort : J.Pairwise (· ≤ ·))
    (hLogW : logCap < 2 ^ E.w) (hRLog : recsR.length < 2 ^ logCap)
    (hAr : E.A * (2 * recsR.length + 2) ≤ 2 ^ (E.w - 1))
    (rJ7 : σ.reg l5J7 = kL) (rJ8 : σ.reg l5J8 = kL % P)
    (rJ3 : σ.reg l5J3 = keySpan) (rJ4 : σ.reg l5J4 = recsR.length + 1)
    (rbN : σ.reg bN = recsR.length) (rbS : σ.reg bS = logCap)
    (hArrJK : ArrL aL5JKey J σ) :
    let rCap := recsR.length + 1
    let remL := kL % P
    let lo1 := (J.filter (· < (remL * keySpan) * rCap)).length
    let hi1 := (J.filter (· < (remL * keySpan + kL) * rCap)).length
    let lo2 := (J.filter (· < (remL * keySpan + kL + 1) * rCap)).length
    let hi2 := (J.filter (· < ((remL + 1) * keySpan) * rCap)).length
    ∃ τ c, den E l5JoinSearchC σ = (.ok τ, c) ∧ c ≤ 172 * logCap + 110 ∧
      τ.reg l5Lo1 = lo1 ∧ τ.reg l5Hi1 = hi1 ∧ τ.reg l5Lo2 = lo2 ∧ τ.reg l5Hi2 = hi2 ∧
      τ.reg l5T0 = (hi1 - lo1) + (hi2 - lo2) ∧
      (∀ y, y ∉ wr l5JoinSearchC → τ.reg y = σ.reg y) ∧ τ.arr = σ.arr ∧ τ.pos = σ.pos := by
  set rCap := recsR.length + 1
  set remL := kL % P
  have h1w : 1 < 2 ^ E.w := lt_of_lt_of_le (by norm_num) (Nat.pow_le_pow_right (by norm_num) hw)
  have hks_w : keySpan < 2 ^ E.w := by
    have : 1 * keySpan * 1 ≤ P * keySpan * rCap := Nat.mul_le_mul (Nat.mul_le_mul hP le_rfl) (by omega)
    omega
  have hr_w : rCap < 2 ^ E.w := by
    have : 1 * 1 * rCap ≤ P * keySpan * rCap := Nat.mul_le_mul (Nat.mul_le_mul hP (by omega)) le_rfl
    omega
  have hP_w : P < 2 ^ E.w := by
    have : P * 1 * 1 ≤ P * keySpan * rCap := Nat.mul_le_mul (Nat.mul_le_mul le_rfl (by omega)) (by omega)
    omega
  have hkL_w : kL < 2 ^ E.w := lt_trans hkL hks_w
  have hremL_lt : remL < P := Nat.mod_lt kL hP
  have hremL_w : remL < 2 ^ E.w := lt_trans hremL_lt hP_w
  have hT1_lt : (remL + 1) * keySpan * rCap < 2 ^ E.w :=
    lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hremL_lt)) hKeySpan
  have h1r : 1 ≤ rCap := by omega
  have hr1_eq : (remL + 1) * keySpan = remL * keySpan + keySpan := by ring
  have hT1k1_le : remL * keySpan + kL + 1 ≤ (remL + 1) * keySpan := by omega
  have hr1ks_w : (remL + 1) * keySpan < 2 ^ E.w := by
    have : (remL + 1) * keySpan * 1 ≤ (remL + 1) * keySpan * rCap := Nat.mul_le_mul_left _ h1r
    omega
  have hT1_w : remL * keySpan < 2 ^ E.w := by omega
  have hT1k_w : remL * keySpan + kL < 2 ^ E.w := by omega
  have hT1k1_w : remL * keySpan + kL + 1 < 2 ^ E.w := by omega
  have hv3_w : (remL * keySpan + kL + 1) * rCap < 2 ^ E.w :=
    lt_of_le_of_lt (Nat.mul_le_mul_right rCap hT1k1_le) hT1_lt
  have hv2_w : (remL * keySpan + kL) * rCap < 2 ^ E.w :=
    lt_of_le_of_lt (Nat.mul_le_mul_right rCap (by omega : remL * keySpan + kL ≤ remL * keySpan + kL + 1)) hv3_w
  have hv1_w : (remL * keySpan) * rCap < 2 ^ E.w :=
    lt_of_le_of_lt (Nat.mul_le_mul_right rCap (by omega : remL * keySpan ≤ remL * keySpan + kL)) hv2_w
  set lo1 := (J.filter (· < (remL * keySpan) * rCap)).length
  set hi1 := (J.filter (· < (remL * keySpan + kL) * rCap)).length
  set lo2 := (J.filter (· < (remL * keySpan + kL + 1) * rCap)).length
  set hi2 := (J.filter (· < ((remL + 1) * keySpan) * rCap)).length
  have hlo1_hi1 : lo1 ≤ hi1 := filter_lt_len_mono J (Nat.mul_le_mul_right _ (by omega))
  have hlo2_hi2 : lo2 ≤ hi2 := filter_lt_len_mono J (Nat.mul_le_mul_right _ hT1k1_le)
  have hhi1_le : hi1 ≤ recsR.length := hJlen ▸ List.length_filter_le _ _
  have hhi2_le : hi2 ≤ recsR.length := hJlen ▸ List.length_filter_le _ _
  have h2R_w : 2 * recsR.length < 2 ^ E.w := by have := lt_of_A hA hw hAr; omega
  set σ1 := σ.set l5T1 (remL * keySpan)
  have d1 : den E (.asg l5T1 (.bin .mul (.r l5J8) (.r l5J3))) σ = (.ok σ1, 4) := by
    simpa [ecost] using al_asg (E := E) (σ := σ) (x := l5T1) (e := .bin .mul (.r l5J8) (.r l5J3)) (v := remL * keySpan) rfl
      (by simp [ev, rJ8, rJ3, Nat.mod_eq_of_lt hremL_w, Nat.mod_eq_of_lt hks_w, opv_mul hT1_w, Nat.mod_eq_of_lt hT1_w])
  set σ2 := σ1.set bV ((remL * keySpan) * rCap)
  have d2 : den E (.asg bV (.bin .mul (.r l5T1) (.r l5J4))) σ1 = (.ok σ2, 4) := by
    simpa [ecost] using al_asg (E := E) (σ := σ1) (x := bV) (e := .bin .mul (.r l5T1) (.r l5J4))
      (v := (remL * keySpan) * rCap) rfl
      (by simp [ev, σ1, rJ4, Nat.mod_eq_of_lt hT1_w, Nat.mod_eq_of_lt hr_w, opv_mul hv1_w, Nat.mod_eq_of_lt hv1_w])
  obtain ⟨σ3, c3, d3, hc3, rLo3, hfr3, ha3, hp3⟩ :=
    bs_den (E := E) aL5JKey J ((remL * keySpan) * rCap) logCap σ2 hA hw (by rw [hJlen]; exact hAr)
      hArrJK hJsort (by simp [σ2, σ1, rbN, hJlen]) (by simp [σ2]) hv1_w (by simp [σ2, σ1, rbS]) hLogW (by rw [hJlen]; exact hRLog)
  set σ4 := σ3.set l5Lo1 lo1
  have d4 : den E (.asg l5Lo1 (.r bLo)) σ3 = (.ok σ4, 2) := by
    simpa [ecost] using al_asg (E := E) (σ := σ3) (x := l5Lo1) (e := .r bLo) (v := lo1) rfl
      (by simp only [ev, rLo3]; rw [Nat.mod_mod]; exact Nat.mod_eq_of_lt (by change lo1 < 2 ^ E.w; omega))
  have h4_o : ∀ r, r ≠ bLo → r ≠ bHi → r ≠ bMid → r ≠ bR → r ≠ bV → r ≠ l5Lo1 → σ4.reg r = σ1.reg r :=
    fun r h1 h2 h3 h4 h5 h6 => by simp [σ4, h6, hfr3 r h1 h2 h3 h4, σ2, h5]
  set σ5 := σ4.set bV ((remL * keySpan + kL) * rCap)
  have d5 : den E (.asg bV (.bin .mul (.bin .add (.r l5T1) (.r l5J7)) (.r l5J4))) σ4 = (.ok σ5, 6) := by
    simpa [ecost] using al_asg (E := E) (σ := σ4) (x := bV)
      (e := .bin .mul (.bin .add (.r l5T1) (.r l5J7)) (.r l5J4)) (v := (remL * keySpan + kL) * rCap) rfl (by
        simp only [ev, h4_o l5T1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
          h4_o l5J7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
          h4_o l5J4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
          σ1, St.set_reg, show l5J7 ≠ l5T1 by decide, show l5J4 ≠ l5T1 by decide, ↓reduceIte, rJ7, rJ4,
          Nat.mod_eq_of_lt hT1_w, Nat.mod_eq_of_lt hkL_w, Nat.mod_eq_of_lt hr_w]
        rw [opv_add hT1k_w, opv_mul hv2_w, Nat.mod_eq_of_lt hv2_w])
  have ha5 : σ5.arr = σ.arr := by simp [σ5, σ4, ha3]; rfl
  obtain ⟨σ6, c6, d6, hc6, rLo6, hfr6, ha6, hp6⟩ :=
    bs_den (E := E) aL5JKey J ((remL * keySpan + kL) * rCap) logCap σ5 hA hw (by rw [hJlen]; exact hAr)
      (fun k hk => by rw [ha5]; exact hArrJK k hk) hJsort
      (by simp [σ5, h4_o bN (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), σ1, rbN, hJlen])
      (by simp [σ5]) hv2_w
      (by simp [σ5, h4_o bS (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), σ1, rbS])
      hLogW (by rw [hJlen]; exact hRLog)
  set σ7 := σ6.set l5Hi1 hi1
  have d7 : den E (.asg l5Hi1 (.r bLo)) σ6 = (.ok σ7, 2) := by
    simpa [ecost] using al_asg (E := E) (σ := σ6) (x := l5Hi1) (e := .r bLo) (v := hi1) rfl
      (by simp only [ev, rLo6]; rw [Nat.mod_mod]; exact Nat.mod_eq_of_lt (by change hi1 < 2 ^ E.w; omega))
  have h7_o : ∀ r, r ≠ bLo → r ≠ bHi → r ≠ bMid → r ≠ bR → r ≠ bV → r ≠ l5Hi1 → σ7.reg r = σ4.reg r :=
    fun r h1 h2 h3 h4 h5 h6 => by simp [σ7, h6, hfr6 r h1 h2 h3 h4, σ5, h5]
  set σ8 := σ7.set bV ((remL * keySpan + kL + 1) * rCap)
  have d8 : den E (.asg bV (.bin .mul (.bin .add (.bin .add (.r l5T1) (.r l5J7)) (.k 1)) (.r l5J4))) σ7 = (.ok σ8, 10) := by
    simpa [ecost, cc] using al_asg (E := E) (σ := σ7) (x := bV)
      (e := .bin .mul (.bin .add (.bin .add (.r l5T1) (.r l5J7)) (.k 1)) (.r l5J4))
      (v := (remL * keySpan + kL + 1) * rCap) rfl (by
        simp only [ev,
          h7_o l5T1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
          h7_o l5J7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
          h7_o l5J4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
          h4_o l5T1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
          h4_o l5J7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
          h4_o l5J4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
          σ1, St.set_reg, show l5J7 ≠ l5T1 by decide, show l5J4 ≠ l5T1 by decide, ↓reduceIte, rJ7, rJ4,
          Nat.mod_eq_of_lt hT1_w, Nat.mod_eq_of_lt hkL_w, Nat.mod_eq_of_lt h1w, Nat.mod_eq_of_lt hr_w]
        rw [opv_add hT1k_w, opv_add hT1k1_w, opv_mul hv3_w, Nat.mod_eq_of_lt hv3_w])
  have ha8 : σ8.arr = σ.arr := by simp [σ8, σ7, ha6, ha5]
  obtain ⟨σ9, c9, d9, hc9, rLo9, hfr9, ha9, hp9⟩ :=
    bs_den (E := E) aL5JKey J ((remL * keySpan + kL + 1) * rCap) logCap σ8 hA hw (by rw [hJlen]; exact hAr)
      (fun k hk => by rw [ha8]; exact hArrJK k hk) hJsort
      (by simp [σ8, h7_o bN (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
          h4_o bN (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), σ1, rbN, hJlen])
      (by simp [σ8]) hv3_w
      (by simp [σ8, h7_o bS (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
          h4_o bS (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), σ1, rbS])
      hLogW (by rw [hJlen]; exact hRLog)
  set σ10 := σ9.set l5Lo2 lo2
  have d10 : den E (.asg l5Lo2 (.r bLo)) σ9 = (.ok σ10, 2) := by
    simpa [ecost] using al_asg (E := E) (σ := σ9) (x := l5Lo2) (e := .r bLo) (v := lo2) rfl
      (by simp only [ev, rLo9]; rw [Nat.mod_mod]; exact Nat.mod_eq_of_lt (by change lo2 < 2 ^ E.w; omega))
  have h10_o : ∀ r, r ≠ bLo → r ≠ bHi → r ≠ bMid → r ≠ bR → r ≠ bV → r ≠ l5Lo2 → σ10.reg r = σ7.reg r :=
    fun r h1 h2 h3 h4 h5 h6 => by simp [σ10, h6, hfr9 r h1 h2 h3 h4, σ8, h5]
  set σ11 := σ10.set bV (((remL + 1) * keySpan) * rCap)
  have d11 : den E (.asg bV (.bin .mul (.bin .mul (.bin .add (.r l5J8) (.k 1)) (.r l5J3)) (.r l5J4))) σ10 = (.ok σ11, 10) := by
    simpa [ecost, cc] using al_asg (E := E) (σ := σ10) (x := bV)
      (e := .bin .mul (.bin .mul (.bin .add (.r l5J8) (.k 1)) (.r l5J3)) (.r l5J4))
      (v := ((remL + 1) * keySpan) * rCap) rfl (by
        simp only [ev,
          h10_o l5J8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
          h10_o l5J3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
          h10_o l5J4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
          h7_o l5J8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
          h7_o l5J3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
          h7_o l5J4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
          h4_o l5J8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
          h4_o l5J3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
          h4_o l5J4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
          σ1, St.set_reg, show l5J8 ≠ l5T1 by decide, show l5J3 ≠ l5T1 by decide, show l5J4 ≠ l5T1 by decide,
          ↓reduceIte, rJ8, rJ3, rJ4, Nat.mod_eq_of_lt hremL_w, Nat.mod_eq_of_lt h1w,
          Nat.mod_eq_of_lt hks_w, Nat.mod_eq_of_lt hr_w]
        rw [opv_add (by omega), opv_mul hr1ks_w, opv_mul hT1_lt, Nat.mod_eq_of_lt hT1_lt])
  have ha11 : σ11.arr = σ.arr := by simp [σ11, σ10, ha9, ha8]
  obtain ⟨σ12, c12, d12, hc12, rLo12, hfr12, ha12, hp12⟩ :=
    bs_den (E := E) aL5JKey J (((remL + 1) * keySpan) * rCap) logCap σ11 hA hw (by rw [hJlen]; exact hAr)
      (fun k hk => by rw [ha11]; exact hArrJK k hk) hJsort
      (by simp [σ11, h10_o bN (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
          h7_o bN (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
          h4_o bN (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), σ1, rbN, hJlen])
      (by simp [σ11]) hT1_lt
      (by simp [σ11, h10_o bS (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
          h7_o bS (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
          h4_o bS (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), σ1, rbS])
      hLogW (by rw [hJlen]; exact hRLog)
  set σ13 := σ12.set l5Hi2 hi2
  have d13 : den E (.asg l5Hi2 (.r bLo)) σ12 = (.ok σ13, 2) := by
    simpa [ecost] using al_asg (E := E) (σ := σ12) (x := l5Hi2) (e := .r bLo) (v := hi2) rfl
      (by simp only [ev, rLo12]; rw [Nat.mod_mod]; exact Nat.mod_eq_of_lt (by change hi2 < 2 ^ E.w; omega))
  have h13_o : ∀ r, r ≠ bLo → r ≠ bHi → r ≠ bMid → r ≠ bR → r ≠ bV → r ≠ l5Hi2 → σ13.reg r = σ10.reg r :=
    fun r h1 h2 h3 h4 h5 h6 => by simp [σ13, h6, hfr12 r h1 h2 h3 h4, σ11, h5]
  have h13_lo1 : σ13.reg l5Lo1 = lo1 := by
    rw [h13_o l5Lo1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        h10_o l5Lo1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        h7_o l5Lo1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; simp [σ4]
  have h13_hi1 : σ13.reg l5Hi1 = hi1 := by
    rw [h13_o l5Hi1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        h10_o l5Hi1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; simp [σ7]
  have h13_lo2 : σ13.reg l5Lo2 = lo2 := by
    rw [h13_o l5Lo2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; simp [σ10]
  set σ14 := σ13.set l5T0 ((hi1 - lo1) + (hi2 - lo2))
  have d14 : den E (.asg l5T0 (.bin .add (.bin .sub (.r l5Hi1) (.r l5Lo1)) (.bin .sub (.r l5Hi2) (.r l5Lo2)))) σ13 =
      (.ok σ14, 8) := by
    simpa [ecost] using al_asg (E := E) (σ := σ13) (x := l5T0)
      (e := .bin .add (.bin .sub (.r l5Hi1) (.r l5Lo1)) (.bin .sub (.r l5Hi2) (.r l5Lo2)))
      (v := (hi1 - lo1) + (hi2 - lo2)) rfl (by
        simp only [ev, h13_hi1, h13_lo1, h13_lo2, σ13, St.set_reg, ↓reduceIte,
          Nat.mod_eq_of_lt (by omega : hi1 < 2 ^ E.w), Nat.mod_eq_of_lt (by omega : lo1 < 2 ^ E.w),
          Nat.mod_eq_of_lt (by omega : hi2 < 2 ^ E.w), Nat.mod_eq_of_lt (by omega : lo2 < 2 ^ E.w)]
        rw [opv_sub hlo1_hi1 (by omega), opv_sub hlo2_hi2 (by omega), opv_add (by omega),
            Nat.mod_eq_of_lt (by omega)])
  have hall : den E l5JoinSearchC σ =
      (.ok σ14, 4 + (4 + (c3 + (2 + (6 + (c6 + (2 + (10 + (c9 + (2 + (10 + (c12 + (2 + 8))))))))))))) :=
    den_seq d1 (den_seq d2 (den_seq d3 (den_seq d4 (den_seq d5 (den_seq d6 (den_seq d7 (den_seq d8
      (den_seq d9 (den_seq d10 (den_seq d11 (den_seq d12 (den_seq d13 d14))))))))))))
  have hp5 : σ5.pos = σ.pos := by simp [σ5, σ4, hp3]; rfl
  have hp8 : σ8.pos = σ.pos := by simp [σ8, σ7, hp6, hp5]
  have hp11 : σ11.pos = σ.pos := by simp [σ11, σ10, hp9, hp8]
  refine ⟨σ14, _, hall, by omega,
    by simp [σ14, h13_lo1]; rfl, by simp [σ14, h13_hi1]; rfl, by simp [σ14, h13_lo2]; rfl, by simp [σ14, σ13]; rfl, by simp [σ14]; rfl,
    fun y hy => den_frame (E := E) l5JoinSearchC σ _ (by rw [hall]) y hy,
    by simp [σ14, σ13, ha12, ha11], by simp [σ14, σ13, hp12, hp11]⟩

private theorem l5JoinStepPreC_den (m e₁ P keySpan logCap i kL datL : ℕ)
    (recsR : List (ℕ × ℕ)) (J : List ℕ) (σ : St)
    (hA : 1 ≤ E.A) (hw : 1 ≤ E.w) (hP : 0 < P) (hmw : m < E.w) (he1w : e₁ < E.w)
    (hKeySpan : P * keySpan * (recsR.length + 1) < 2 ^ E.w)
    (hDatL_w : datL < 2 ^ E.w) (hkL : kL < keySpan)
    (hJlen : J.length = recsR.length) (hJsort : J.Pairwise (· ≤ ·))
    (hLogW : logCap < 2 ^ E.w) (hRLog : recsR.length < 2 ^ logCap)
    (hAl : E.A * (i + 1) ≤ 2 ^ (E.w - 1)) (hAr : E.A * (2 * recsR.length + 2) ≤ 2 ^ (E.w - 1))
    (rPowM : σ.reg l5PowM = 2 ^ m) (rP : σ.reg l5P = P) (rLenR : σ.reg l5LenR = recsR.length)
    (rLogCap : σ.reg l5LogCap = logCap) (rJ0 : σ.reg l5J0 = i)
    (rJ3 : σ.reg l5J3 = keySpan) (rJ4 : σ.reg l5J4 = recsR.length + 1) (rJ5 : σ.reg l5J5 = 2 ^ e₁)
    (hLK : σ.arr aL5RLKey i = kL) (hLD : σ.arr aL5RLDat i = datL) (hArrJK : ArrL aL5JKey J σ) :
    let B := 2 ^ m
    let rCap := recsR.length + 1
    let remL := kL % P
    let lo1 := (J.filter (· < (remL * keySpan) * rCap)).length
    let hi1 := (J.filter (· < (remL * keySpan + kL) * rCap)).length
    let lo2 := (J.filter (· < (remL * keySpan + kL + 1) * rCap)).length
    let hi2 := (J.filter (· < ((remL + 1) * keySpan) * rCap)).length
    ∃ τ c, den E l5JoinStepPreC σ = (.ok τ, c) ∧ c ≤ 172 * logCap + 180 ∧
      τ.reg l5J9 = datL % B ∧ τ.reg l5J11 = (datL / B / B) % B ∧
      τ.reg l5J12 = (datL / B / B / B) / 2 ^ e₁ ∧ τ.reg l5J13 = (datL / B / B / B) % 2 ^ e₁ ∧
      τ.reg l5J14 = ((datL / B) % B) ^^^ (datL % B) ∧
      τ.reg l5Lo1 = lo1 ∧ τ.reg l5Hi1 = hi1 ∧ τ.reg l5Lo2 = lo2 ∧ τ.reg l5Hi2 = hi2 ∧
      τ.reg l5T0 = (hi1 - lo1) + (hi2 - lo2) ∧
      (∀ y, y ∉ wr l5JoinStepPreC → τ.reg y = σ.reg y) ∧ τ.arr = σ.arr ∧ τ.pos = σ.pos := by
  have hks_w : keySpan < 2 ^ E.w := by
    have : 1 * keySpan * 1 ≤ P * keySpan * (recsR.length + 1) := Nat.mul_le_mul (Nat.mul_le_mul hP le_rfl) (by omega)
    omega
  have hr_w : recsR.length < 2 ^ E.w := by
    have : 1 * 1 * (recsR.length + 1) ≤ P * keySpan * (recsR.length + 1) := Nat.mul_le_mul (Nat.mul_le_mul hP (by omega)) le_rfl
    omega
  have hP_w : P < 2 ^ E.w := by
    have : P * 1 * 1 ≤ P * keySpan * (recsR.length + 1) := Nat.mul_le_mul (Nat.mul_le_mul le_rfl (by omega)) (by omega)
    omega
  obtain ⟨σ1, c1, d1, hc1, rJ7_1, rJ8_1, rJ9_1, rJ11_1, rJ12_1, rJ13_1, rJ14_1, rbN_1, rbS_1, hfr1, ha1, hp1⟩ :=
    l5JoinUnpackLC_den (E := E) m e₁ P recsR.length logCap i kL datL σ hA hw hP hmw he1w hP_w (lt_trans hkL hks_w)
      hDatL_w hr_w hLogW hAl rPowM rP rLenR rLogCap rJ0 rJ5 hLK hLD
  have hUnp_pres : ∀ r, r ∈ [l5J3, l5J4] → r ∉ wr l5JoinUnpackLC := by
    intro r hr; have h : ([l5J3, l5J4]).all (fun x => decide (x ∉ wr l5JoinUnpackLC)) = true := by decide +kernel
    exact of_decide_eq_true (List.all_eq_true.mp h r hr)
  have hSrc_pres : ∀ r, r ∈ [l5J9, l5J11, l5J12, l5J13, l5J14] → r ∉ wr l5JoinSearchC := by
    intro r hr; have h : ([l5J9, l5J11, l5J12, l5J13, l5J14]).all (fun x => decide (x ∉ wr l5JoinSearchC)) = true := by decide +kernel
    exact of_decide_eq_true (List.all_eq_true.mp h r hr)
  obtain ⟨σ2, c2, d2, hc2, rLo1_2, rHi1_2, rLo2_2, rHi2_2, rT0_2, hfr2, ha2, hp2⟩ :=
    l5JoinSearchC_den (E := E) P keySpan logCap kL recsR J σ1 hA hw hP hKeySpan hkL hJlen hJsort hLogW hRLog hAr
      rJ7_1 rJ8_1 (by rw [hfr1 _ (hUnp_pres l5J3 (by simp))]; exact rJ3)
      (by rw [hfr1 _ (hUnp_pres l5J4 (by simp))]; exact rJ4) rbN_1 rbS_1 (fun k hk => by rw [ha1]; exact hArrJK k hk)
  have hall : den E l5JoinStepPreC σ = (.ok σ2, c1 + c2) := den_seq d1 d2
  refine ⟨σ2, c1 + c2, hall, by omega,
    by rw [hfr2 _ (hSrc_pres l5J9 (by simp))]; exact rJ9_1,
    by rw [hfr2 _ (hSrc_pres l5J11 (by simp))]; exact rJ11_1,
    by rw [hfr2 _ (hSrc_pres l5J12 (by simp))]; exact rJ12_1,
    by rw [hfr2 _ (hSrc_pres l5J13 (by simp))]; exact rJ13_1,
    by rw [hfr2 _ (hSrc_pres l5J14 (by simp))]; exact rJ14_1,
    rLo1_2, rHi1_2, rLo2_2, rHi2_2, rT0_2,
    fun y hy => den_frame (E := E) l5JoinStepPreC σ _ (by rw [hall]) y hy,
    ha2.trans ha1, hp2.trans hp1⟩

/-- Full denotational specification of `l5JoinC`:
1. Exact worst-case amortized cost `O(lenR * (log lenR + 1) + lenL * (logCap + 1) + (cap + 1 - tot0))`.
2. Unconditional soundness & online budget bounds (`fndEnd ≤ cap`, `totEnd ≤ cap + 1`).
3. Exact `joinAccum` equality (yielding uncapped completeness when `tot0 + ∑ slice_i.length ≤ cap`). -/
theorem l5JoinC_den (m e₁ e₂ f W Tgt P cap logCap tot0 : ℕ)
    (recsL recsR : List (ℕ × ℕ)) (fndL0 : List ℕ) (σ : St)
    (hA : 1 ≤ E.A) (hw : 1 ≤ E.w) (hP : 0 < P) (hmw : m < E.w) (hf_w : f < E.w)
    (he_sum : e₁ + e₂ = f)
    (hKeySpan : P * (5 * W + Tgt + 2) * (recsR.length + 1) < 2 ^ E.w)
    (hClW : ((2 ^ m * 2 ^ m + 2 ^ m) * 2 ^ m + 2 * 2 ^ m) * 2 ^ f + 2 ^ f < 2 ^ E.w)
    (hCapW : cap + 2 * recsR.length + 2 < 2 ^ E.w)
    (hLogW : logCap < 2 ^ E.w) (hRLog : recsR.length < 2 ^ logCap)
    (hAl : E.A * (recsL.length + 2) ≤ 2 ^ (E.w - 1))
    (hAr : E.A * (4 * recsR.length + 4) ≤ 2 ^ (E.w - 1))
    (hAcap : E.A * (cap + 2) ≤ 2 ^ (E.w - 1))
    (hLVal : ∀ r ∈ recsL, L5RecValid (2 ^ m) (2 ^ m * 2 ^ e₁) (5 * W + Tgt + 2) r ∧ r.2 < 2 ^ E.w)
    (hRVal : ∀ r ∈ recsR, L5RecValid (2 ^ m) (2 ^ m * 2 ^ e₂) (5 * W + Tgt + 2) r ∧ r.2 < 2 ^ E.w)
    (hTot0 : tot0 ≤ cap + 1) (hFnd0_t : fndL0.length ≤ tot0) (hFnd0_c : fndL0.length ≤ cap)
    (rPowM : σ.reg l5PowM = 2 ^ m) (rPowF : σ.reg l5PowF = 2 ^ f)
    (rW : σ.reg l5Wtot = W) (rTgt : σ.reg l5Tgt = Tgt) (rP : σ.reg l5P = P)
    (rCapReg : σ.reg l5Cap = cap) (rLogCap : σ.reg l5LogCap = logCap)
    (re1 : σ.reg l5e1 = e₁) (re2 : σ.reg l5e2 = e₂)
    (rLL : σ.reg l5LenL = recsL.length) (rLR : σ.reg l5LenR = recsR.length)
    (rTot : σ.reg l5Tot = tot0) (rFnd : σ.reg l5Fnd = fndL0.length)
    (hArrLK : ArrL aL5RLKey (recsL.map Prod.fst) σ) (hArrLD : ArrL aL5RLDat (recsL.map Prod.snd) σ)
    (hArrRK : ArrL aL5RRKey (recsR.map Prod.fst) σ) (hArrRD : ArrL aL5RRDat (recsR.map Prod.snd) σ)
    (hArrFnd : ArrL aL5Fnd fndL0 σ) :
    let keySpan := 5 * W + Tgt + 2
    let rCap := recsR.length + 1
    ∃ (τ : St) (c : ℕ) (J : List ℕ),
      let sliceOf : ℕ → List ℕ := fun i =>
        let kL := (recsL.getD i (0, 0)).1
        let remL := kL % P
        let lo1 := (J.filter (· < (remL * keySpan) * rCap)).length
        let hi1 := (J.filter (· < (remL * keySpan + kL) * rCap)).length
        let lo2 := (J.filter (· < (remL * keySpan + kL + 1) * rCap)).length
        let hi2 := (J.filter (· < ((remL + 1) * keySpan) * rCap)).length
        (J.drop lo1).take (hi1 - lo1) ++ (J.drop lo2).take (hi2 - lo2)
      let chunks : List (List ℕ × ℕ) := (List.range recsL.length).map fun i =>
        (joinRangeWords m e₁ e₂ f rCap (recsL.getD i (0, 0)).2 recsR (sliceOf i), (sliceOf i).length)
      let res := joinAccum cap (fndL0, tot0) chunks
      den E l5JoinC σ = (.ok τ, c) ∧
      J.Perm (jKeysRaw P keySpan recsR) ∧ J.Pairwise (· ≤ ·) ∧
      c ≤ 350 * (recsR.length * (Nat.log 2 recsR.length + 1) + 1) + 32 * recsR.length +
          recsL.length * (172 * logCap + 225) + 144 * (res.2 - tot0) + 100 ∧
      ArrL aL5Fnd res.1 τ ∧ τ.reg l5Fnd = res.1.length ∧ τ.reg l5Tot = res.2 ∧
      res.1.length ≤ cap ∧ res.1.length ≤ res.2 ∧ res.2 ≤ cap + 1 ∧
      (∀ y, y ∉ wr l5JoinC → τ.reg y = σ.reg y) ∧
      (∀ a, a ≠ aL5JKey → a ≠ aL5Tmp → a ≠ aL5Fnd → τ.arr a = σ.arr a) ∧ τ.pos = σ.pos := by
  intro keySpan rCap
  have he1w : e₁ < E.w := by omega
  have he2w : e₂ < E.w := by omega
  have hB_pos : 0 < 2 ^ m := Nat.two_pow_pos m
  have h1w : 1 < 2 ^ E.w := lt_of_lt_of_le (by norm_num) (Nat.pow_le_pow_right (by norm_num) hw)
  have hRL_w : recsL.length < 2 ^ E.w := lt_of_A hA hw (le_trans (Nat.mul_le_mul_left _ (by omega)) hAl)
  have hrCap_w : rCap < 2 ^ E.w := by
    have : 1 * 1 * rCap ≤ P * keySpan * rCap := Nat.mul_le_mul (Nat.mul_le_mul hP (by omega)) le_rfl
    omega
  obtain ⟨σ1, c1, J, d1, hc1, hJperm, hJsort, hArrJ1, rJ3_1, rJ4_1, rJ5_1, rJ6_1, hfr1, ha1, hp1⟩ :=
    l5JoinBuildC_den (E := E) W Tgt P e₁ e₂ recsR σ hA hw hP he1w he2w hKeySpan hAr
      (fun r hr => (hRVal r hr).1.1) rW rTgt rP rLR re1 re2 hArrRK
  have hJlen : J.length = recsR.length := by rw [hJperm.length_eq]; simp [jKeysRaw]
  have hJ_props : ∀ w ∈ J, w < 2 ^ E.w ∧ w % rCap < recsR.length := by
    intro w hwJ
    rw [hJperm.mem_iff] at hwJ
    simp only [jKeysRaw, List.mem_map, List.mem_range] at hwJ
    obtain ⟨j, hj, rfl⟩ := hwJ
    have hkR_lt : (recsR.getD j (0, 0)).1 < keySpan := by
      rw [List.getD_eq_getElem _ _ hj]; exact (hRVal _ (List.getElem_mem hj)).1.1
    have hdm := jKeyFn_div_mod (P := P) hkR_lt (by omega : j < rCap)
    have hw_lt : jKeyFn P keySpan rCap (recsR.getD j (0, 0)).1 j < 2 ^ E.w := by
      unfold jKeyFn
      have h1 : ((recsR.getD j (0, 0)).1 % P + 1) * keySpan ≤ P * keySpan :=
        Nat.mul_le_mul_right _ (Nat.mod_lt _ hP)
      have h1' : ((recsR.getD j (0, 0)).1 % P + 1) * keySpan = (recsR.getD j (0, 0)).1 % P * keySpan + keySpan := by ring
      have h2 : (recsR.getD j (0, 0)).1 % P * keySpan + (recsR.getD j (0, 0)).1 < P * keySpan := by omega
      have h3 : (recsR.getD j (0, 0)).1 % P * keySpan + (recsR.getD j (0, 0)).1 + 1 ≤ P * keySpan := h2
      have h4 := Nat.mul_le_mul_right rCap h3
      have h5 : ((recsR.getD j (0, 0)).1 % P * keySpan + (recsR.getD j (0, 0)).1 + 1) * rCap =
          ((recsR.getD j (0, 0)).1 % P * keySpan + (recsR.getD j (0, 0)).1) * rCap + rCap := by ring
      have hKS : P * keySpan * rCap < 2 ^ E.w := hKeySpan
      omega
    exact ⟨hw_lt, by rw [hdm.1]; exact hj⟩
  let sliceOf : ℕ → List ℕ := fun i =>
    let kL := (recsL.getD i (0, 0)).1
    let remL := kL % P
    let lo1 := (J.filter (· < (remL * keySpan) * rCap)).length
    let hi1 := (J.filter (· < (remL * keySpan + kL) * rCap)).length
    let lo2 := (J.filter (· < (remL * keySpan + kL + 1) * rCap)).length
    let hi2 := (J.filter (· < ((remL + 1) * keySpan) * rCap)).length
    (J.drop lo1).take (hi1 - lo1) ++ (J.drop lo2).take (hi2 - lo2)
  let chunks : List (List ℕ × ℕ) := (List.range recsL.length).map fun i =>
    (joinRangeWords m e₁ e₂ f rCap (recsL.getD i (0, 0)).2 recsR (sliceOf i), (sliceOf i).length)
  let stateAt : ℕ → List ℕ × ℕ := fun i => joinAccum cap (fndL0, tot0) (chunks.take i)
  have hchunks_len : ∀ p ∈ chunks, p.1.length ≤ p.2 := by
    intro p hp; simp only [chunks, List.mem_map, List.mem_range] at hp
    obtain ⟨i, _, rfl⟩ := hp; exact joinRangeWords_length_le _ _ _ _ _ _ _ _
  have hState_props : ∀ i, (stateAt i).1.length ≤ cap ∧ (stateAt i).1.length ≤ (stateAt i).2 ∧ (stateAt i).2 ≤ cap + 1 := by
    intro i
    have hp := joinAccum_props cap fndL0 tot0 hTot0 hFnd0_t hFnd0_c (chunks.take i)
      (fun p hp => hchunks_len p (List.mem_of_mem_take hp))
    exact ⟨hp.1, hp.2.1, hp.2.2.1⟩
  have hStep_eq : ∀ i (hi : i < recsL.length),
      stateAt (i + 1) =
        let cnt := (sliceOf i).length
        let ch := joinRangeWords m e₁ e₂ f rCap (recsL.getD i (0, 0)).2 recsR (sliceOf i)
        if cap < (stateAt i).2 + cnt then ((stateAt i).1, cap + 1)
        else ((stateAt i).1 ++ ch, (stateAt i).2 + cnt) := by
    intro i hi
    have hlt : i < chunks.length := by simp [chunks, hi]
    simp only [stateAt, List.take_succ_eq_append_getElem hlt, joinAccum_append]
    have hget : chunks[i]'hlt = (joinRangeWords m e₁ e₂ f rCap (recsL.getD i (0, 0)).2 recsR (sliceOf i), (sliceOf i).length) := by
      simp [chunks]
    rw [hget]; rfl
  have hTot_mono : ∀ i < recsL.length, (stateAt i).2 ≤ (stateAt (i + 1)).2 := by
    intro i hi; rw [hStep_eq i hi]; dsimp only
    split_ifs <;> have := (hState_props i).2.2 <;> omega
  let stepCnt : ℕ → ℕ := fun i => if cap < (stateAt i).2 + (sliceOf i).length then 0 else (sliceOf i).length
  have hStepCnt_le : ∀ i < recsL.length, stepCnt i ≤ (stateAt (i + 1)).2 - (stateAt i).2 := by
    intro i hi; rw [hStep_eq i hi]; dsimp only [stepCnt]; split_ifs <;> omega
  have hBuild_pres : ∀ r, r ∈ [l5PowM, l5PowF, l5P, l5Cap, l5LogCap, l5LenL, l5LenR, l5Tot, l5Fnd] →
      r ∉ wr l5JoinBuildC := by
    intro r hr
    have hall : ([l5PowM, l5PowF, l5P, l5Cap, l5LogCap, l5LenL, l5LenR, l5Tot, l5Fnd]).all
        (fun x => decide (x ∉ wr l5JoinBuildC)) = true := by decide +kernel
    exact of_decide_eq_true (List.all_eq_true.mp hall r hr)
  have hStep_pres : ∀ r, r ∈ [l5PowM, l5PowF, l5P, l5Cap, l5LogCap, l5LenL, l5LenR, l5J3, l5J4, l5J5, l5J6] →
      r ∉ wr l5JoinStepC := by
    intro r hr
    have hall : ([l5PowM, l5PowF, l5P, l5Cap, l5LogCap, l5LenL, l5LenR, l5J3, l5J4, l5J5, l5J6]).all
        (fun x => decide (x ∉ wr l5JoinStepC)) = true := by decide +kernel
    exact of_decide_eq_true (List.all_eq_true.mp hall r hr)
  let I : ℕ → St → Prop := fun i τ =>
    (∀ r ∈ [l5PowM, l5PowF, l5P, l5Cap, l5LogCap, l5LenL, l5LenR, l5J3, l5J4, l5J5, l5J6], τ.reg r = σ1.reg r) ∧
    τ.reg l5Tot = (stateAt i).2 ∧ τ.reg l5Fnd = (stateAt i).1.length ∧
    ArrL aL5Fnd (stateAt i).1 τ ∧
    (∀ a, a ≠ aL5Fnd → τ.arr a = σ1.arr a) ∧ τ.pos = σ1.pos
  have hI0 : I 0 σ1 := ⟨fun _ _ => rfl, by rw [hfr1 l5Tot (hBuild_pres l5Tot (by simp))]; exact rTot,
    by rw [hfr1 l5Fnd (hBuild_pres l5Fnd (by simp))]; exact rFnd,
    by intro k hk; simp only [stateAt, List.take_zero, joinAccum] at hk ⊢; rw [ha1 aL5Fnd (by decide) (by decide)]; exact hArrFnd k hk,
    fun _ _ => rfl, rfl⟩
  have hσ1_pers : σ1.reg l5PowM = 2 ^ m ∧ σ1.reg l5PowF = 2 ^ f ∧ σ1.reg l5P = P ∧ σ1.reg l5Cap = cap ∧
      σ1.reg l5LogCap = logCap ∧ σ1.reg l5LenL = recsL.length ∧ σ1.reg l5LenR = recsR.length :=
    ⟨by rw [hfr1 _ (hBuild_pres l5PowM (by simp))]; exact rPowM,
     by rw [hfr1 _ (hBuild_pres l5PowF (by simp))]; exact rPowF,
     by rw [hfr1 _ (hBuild_pres l5P (by simp))]; exact rP,
     by rw [hfr1 _ (hBuild_pres l5Cap (by simp))]; exact rCapReg,
     by rw [hfr1 _ (hBuild_pres l5LogCap (by simp))]; exact rLogCap,
     by rw [hfr1 _ (hBuild_pres l5LenL (by simp))]; exact rLL,
     by rw [hfr1 _ (hBuild_pres l5LenR (by simp))]; exact rLR⟩
  obtain ⟨τ2, c2, d2, hc2, hI2⟩ := rep_invV (E := E) (s := l5JoinStepC) (c := l5J0) (n := l5LenL) (σ := σ1)
    (by rw [hσ1_pers.2.2.2.2.2.1]; exact hRL_w)
    (fun i => 172 * logCap + 220 + 144 * stepCnt i) I hI0 (by
      intro i hi τ ⟨hPers, rTotτ, rFndτ, hArrFτ, haτ, hpτ⟩
      have hi' : i < recsL.length := by rw [hσ1_pers.2.2.2.2.2.1] at hi; exact hi
      have hL_i := hLVal (recsL[i]'hi') (List.getElem_mem hi')
      set kL := (recsL.getD i (0, 0)).1
      set datL := (recsL.getD i (0, 0)).2
      have hkL_eq : kL = (recsL[i]'hi').1 := by simp only [kL, List.getD_eq_getElem _ _ hi']
      have hdatL_eq' : datL = (recsL[i]'hi').2 := by simp only [datL, List.getD_eq_getElem _ _ hi']
      have hkL_lt : kL < keySpan := hkL_eq ▸ hL_i.1.1
      have hdatL_w : datL < 2 ^ E.w := hdatL_eq' ▸ hL_i.2
      have hSl := l5JoinSlice_spec (P := P) (keySpan := keySpan) hJperm hJsort
        (fun r hr => (hRVal r hr).1.1) hkL_lt
      set remL := kL % P
      set lo1 := (J.filter (· < (remL * keySpan) * rCap)).length
      set hi1 := (J.filter (· < (remL * keySpan + kL) * rCap)).length
      set lo2 := (J.filter (· < (remL * keySpan + kL + 1) * rCap)).length
      set hi2 := (J.filter (· < ((remL + 1) * keySpan) * rCap)).length
      have hSl_bd : lo1 ≤ hi1 ∧ hi1 ≤ lo2 ∧ lo2 ≤ hi2 ∧ hi2 ≤ J.length :=
        ⟨hSl.1, hSl.2.1, hSl.2.2.1, hSl.2.2.2.1⟩
      have hSl_len : (sliceOf i).length = (hi1 - lo1) + (hi2 - lo2) := by
        change ((J.drop lo1).take (hi1 - lo1) ++ (J.drop lo2).take (hi2 - lo2)).length = (hi1 - lo1) + (hi2 - lo2)
        simp only [List.length_append, List.length_take, List.length_drop]
        omega
      set τ0 := τ.set l5J0 i
      have hLK_i : τ0.arr aL5RLKey i = kL := by
        rw [show τ0.arr aL5RLKey = σ1.arr aL5RLKey from haτ aL5RLKey (by decide),
            ha1 aL5RLKey (by decide) (by decide)]
        have := hArrLK i (by simp [hi']); rw [List.getElem_map] at this; exact this.trans hkL_eq.symm
      have hLD_i : τ0.arr aL5RLDat i = datL := by
        rw [show τ0.arr aL5RLDat = σ1.arr aL5RLDat from haτ aL5RLDat (by decide),
            ha1 aL5RLDat (by decide) (by decide)]
        have := hArrLD i (by simp [hi']); rw [List.getElem_map] at this; exact this.trans hdatL_eq'.symm
      obtain ⟨τ1, cPre, dPre, hcPre, r9_1, r11_1, r12_1, r13_1, r14_1, rLo1_1, rHi1_1, rLo2_1, rHi2_1,
          rT0_1, hfrPre, haPre, hpPre⟩ :=
        l5JoinStepPreC_den (E := E) m e₁ P keySpan logCap i kL datL recsR J τ0 hA hw hP hmw he1w hKeySpan
          hdatL_w hkL_lt hJlen hJsort hLogW hRLog
          (le_trans (Nat.mul_le_mul_left _ (by omega)) hAl)
          (le_trans (Nat.mul_le_mul_left _ (by omega)) hAr)
          (by simp [τ0, hPers l5PowM (by simp), hσ1_pers.1])
          (by simp [τ0, hPers l5P (by simp), hσ1_pers.2.2.1])
          (by simp [τ0, hPers l5LenR (by simp), hσ1_pers.2.2.2.2.2.2])
          (by simp [τ0, hPers l5LogCap (by simp), hσ1_pers.2.2.2.2.1])
          (by simp [τ0]) (by simp [τ0, hPers l5J3 (by simp), rJ3_1]; rfl)
          (by simp [τ0, hPers l5J4 (by simp), rJ4_1]) (by simp [τ0, hPers l5J5 (by simp), rJ5_1])
          hLK_i hLD_i (by intro k hk; rw [show τ0.arr aL5JKey = σ1.arr aL5JKey from haτ aL5JKey (by decide)]; exact hArrJ1 k hk)
      have hPre_pres : ∀ r, r ∈ [l5PowM, l5PowF, l5P, l5Cap, l5LogCap, l5LenL, l5LenR, l5J3, l5J4, l5J5, l5J6, l5Tot, l5Fnd] →
          r ∉ wr l5JoinStepPreC := by
        intro r hr
        have hall : ([l5PowM, l5PowF, l5P, l5Cap, l5LogCap, l5LenL, l5LenR, l5J3, l5J4, l5J5, l5J6, l5Tot, l5Fnd]).all
            (fun x => decide (x ∉ wr l5JoinStepPreC)) = true := by decide +kernel
        exact of_decide_eq_true (List.all_eq_true.mp hall r hr)
      have rCap1 : τ1.reg l5Cap = cap := by rw [hfrPre _ (hPre_pres l5Cap (by simp))]; simp [τ0, hPers l5Cap (by simp), hσ1_pers.2.2.2.1]
      have rTot1 : τ1.reg l5Tot = (stateAt i).2 := by rw [hfrPre _ (hPre_pres l5Tot (by simp))]; simp [τ0, rTotτ]
      have rFnd1 : τ1.reg l5Fnd = (stateAt i).1.length := by rw [hfrPre _ (hPre_pres l5Fnd (by simp))]; simp [τ0, rFndτ]
      have rLo1_eq : τ1.reg l5Lo1 = lo1 := rLo1_1
      have rHi1_eq : τ1.reg l5Hi1 = hi1 := rHi1_1
      have rLo2_eq : τ1.reg l5Lo2 = lo2 := rLo2_1
      have rHi2_eq : τ1.reg l5Hi2 = hi2 := rHi2_1
      have rT0_eq : τ1.reg l5T0 = (hi1 - lo1) + (hi2 - lo2) := rT0_1
      have hcnt_le : (hi1 - lo1) + (hi2 - lo2) ≤ 2 * recsR.length := by omega
      have hsum_w : (stateAt i).2 + ((hi1 - lo1) + (hi2 - lo2)) < 2 ^ E.w := by
        have := (hState_props i).2.2; omega
      have ev_cap : ev E τ1 (.r l5Cap) = cap := by simp [ev, rCap1, Nat.mod_eq_of_lt (by omega : cap < 2 ^ E.w)]
      have ev_sum : ev E τ1 (.bin .add (.r l5Tot) (.r l5T0)) = (stateAt i).2 + (sliceOf i).length := by
        rw [hSl_len]
        simp only [ev, rTot1, rT0_eq, Nat.mod_eq_of_lt (by have := (hState_props i).2.2; omega : (stateAt i).2 < 2 ^ E.w),
          Nat.mod_eq_of_lt (by omega : (hi1 - lo1) + (hi2 - lo2) < 2 ^ E.w)]
        exact opv_add hsum_w
      by_cases hovf : cap < (stateAt i).2 + (sliceOf i).length
      · set τ2' := τ1.set l5Tot (cap + 1)
        have dOvf : den E (.asg l5Tot (.bin .add (.r l5Cap) (.k 1))) τ1 = (.ok τ2', 6) := by
          simpa [ecost, cc] using al_asg (E := E) (σ := τ1) (x := l5Tot) (e := .bin .add (.r l5Cap) (.k 1))
            (v := cap + 1) rfl (by
              simp only [ev, rCap1, Nat.mod_eq_of_lt (by omega : cap < 2 ^ E.w), Nat.mod_eq_of_lt h1w]
              rw [opv_add (by omega : cap + 1 < 2 ^ E.w), Nat.mod_eq_of_lt (by omega)])
        have dStep : den E l5JoinStepC τ0 = (.ok τ2', _) :=
          den_seq dPre (l5_den_ite_t (e1 := .r l5Cap) (e2 := .bin .add (.r l5Tot) (.r l5T0))
            (s2 := .seq (l5JoinRangeC l5Lo1 l5Hi1) (l5JoinRangeC l5Lo2 l5Hi2))
            rfl rfl (by rw [ev_cap, ev_sum]; exact hovf) dOvf)
        refine ⟨τ2', _, dStep, by simp [ecost, stepCnt, hovf]; omega,
          fun r hr => by
            have hne0 : r ≠ l5J0 := by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
            have hneT : r ≠ l5Tot := by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
            have hrPre : r ∈ [l5PowM, l5PowF, l5P, l5Cap, l5LogCap, l5LenL, l5LenR, l5J3, l5J4, l5J5, l5J6, l5Tot, l5Fnd] := by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp
            simp [τ2', hneT, hfrPre r (hPre_pres r hrPre), τ0, hne0, hPers r hr],
          by rw [hStep_eq i hi']; simp [hovf, τ2'],
          by rw [hStep_eq i hi']; simp [hovf, τ2', rFnd1],
          by rw [hStep_eq i hi']; simp only [hovf, ↓reduceIte]; exact fun k hk => by rw [show τ2'.arr aL5Fnd = τ1.arr aL5Fnd from rfl, haPre]; exact hArrFτ k hk,
          fun a ha => by rw [show τ2'.arr a = τ1.arr a from rfl, haPre]; exact haτ a ha,
          hpPre.trans hpτ⟩
      · -- Within budget: scan `[lo1, hi1)` then `[lo2, hi2)`
        have htot_ok : (stateAt i).2 + (sliceOf i).length ≤ cap := not_lt.mp hovf
        have hExtL_lt : datL / 2 ^ m / 2 ^ m / 2 ^ m < 2 ^ m * 2 ^ e₁ := hdatL_eq' ▸ hL_i.1.2.1
        have huIdx_lt : (datL / 2 ^ m / 2 ^ m / 2 ^ m) / 2 ^ e₁ < 2 ^ m :=
          Nat.div_lt_of_lt_mul (by rwa [mul_comm] at hExtL_lt)
        have hClW_i : (((datL / 2 ^ m / 2 ^ m / 2 ^ m) / 2 ^ e₁ * 2 ^ m + 2 ^ m) * 2 ^ m + 2 * 2 ^ m) * 2 ^ f + 2 ^ f < 2 ^ E.w := by
          have h1 : (datL / 2 ^ m / 2 ^ m / 2 ^ m) / 2 ^ e₁ * 2 ^ m ≤ 2 ^ m * 2 ^ m := Nat.mul_le_mul_right _ huIdx_lt.le
          have h2 := Nat.mul_le_mul_right (2 ^ m) (Nat.add_le_add_right h1 (2 ^ m))
          have h3 := Nat.mul_le_mul_right (2 ^ f) (Nat.add_le_add_right h2 (2 * 2 ^ m))
          omega
        have hV_lt : ∀ r ∈ recsR, r.2 / 2 ^ m / 2 ^ m / 2 ^ m / 2 ^ e₂ < 2 ^ m := fun r hr =>
          Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact (hRVal r hr).1.2.1)
        have hPS_L : ∀ d, (datL % 2 ^ m).testBit d = true → ((datL / 2 ^ m) % 2 ^ m).testBit d = true :=
          hdatL_eq' ▸ hL_i.1.2.2
        have hPS_R : ∀ r ∈ recsR, ∀ d, (r.2 % 2 ^ m).testBit d = true → ((r.2 / 2 ^ m) % 2 ^ m).testBit d = true :=
          fun r hr => (hRVal r hr).1.2.2
        have hArrRD1 : ArrL aL5RRDat (recsR.map Prod.snd) τ1 := by
          intro k hk; rw [haPre, show τ0.arr aL5RRDat = σ1.arr aL5RRDat from haτ aL5RRDat (by decide),
            ha1 aL5RRDat (by decide) (by decide)]; exact hArrRD k hk
        have hArrJK1 : ArrL aL5JKey J τ1 := by
          intro k hk; rw [haPre, show τ0.arr aL5JKey = σ1.arr aL5JKey from haτ aL5JKey (by decide)]; exact hArrJ1 k hk
        obtain ⟨τA, cA, dA, hcA, rTotA, rFndA, hArrFA, hfrA, haA, hpA⟩ :=
          l5JoinRangeC_den (E := E) l5Lo1 l5Hi1 m e₁ e₂ f
            ((datL / 2 ^ m / 2 ^ m / 2 ^ m) / 2 ^ e₁) ((datL / 2 ^ m / 2 ^ m / 2 ^ m) % 2 ^ e₁)
            ((datL / 2 ^ m / 2 ^ m) % 2 ^ m) ((datL / 2 ^ m) % 2 ^ m) (datL % 2 ^ m)
            lo1 hi1 datL (stateAt i).2 cap recsR J (stateAt i).1 τ1 (Or.inl ⟨rfl, rfl⟩)
            hw hmw hf_w hrCap_w hClW_i (Nat.mod_lt _ (Nat.two_pow_pos e₁))
            (fun _ _ => Nat.mod_lt _ (Nat.two_pow_pos e₂)) he_sum hV_lt hPS_L hPS_R (fun r hr => (hRVal r hr).2)
            (by omega) hAcap (le_trans (Nat.mul_le_mul_left _ (by omega)) hAr) hJlen
            (fun w hwJ => (hJ_props w hwJ).1) (fun w hwJ => (hJ_props w hwJ).2)
            hSl_bd.1 (by omega) (by rw [hSl_len] at htot_ok; omega) (hState_props i).2.1
            (Nat.mod_lt _ hB_pos) (Nat.mod_lt _ hB_pos) (Nat.mod_lt _ hB_pos) ⟨rfl, rfl, rfl, rfl, rfl⟩
            (by rw [hfrPre _ (hPre_pres l5PowM (by simp))]; simp [τ0, hPers l5PowM (by simp), hσ1_pers.1])
            (by rw [hfrPre _ (hPre_pres l5PowF (by simp))]; simp [τ0, hPers l5PowF (by simp), hσ1_pers.2.1])
            (by rw [hfrPre _ (hPre_pres l5J4 (by simp))]; simp [τ0, hPers l5J4 (by simp), rJ4_1])
            (by rw [hfrPre _ (hPre_pres l5J5 (by simp))]; simp [τ0, hPers l5J5 (by simp), rJ5_1])
            (by rw [hfrPre _ (hPre_pres l5J6 (by simp))]; simp [τ0, hPers l5J6 (by simp), rJ6_1])
            rLo1_eq rHi1_eq r9_1 r11_1 r12_1 r13_1 r14_1 rTot1 rFnd1 hArrJK1 hArrRD1
            (fun k hk => by rw [haPre]; exact hArrFτ k hk)
        have hRange1_pres : ∀ r, r ∈ [l5PowM, l5PowF, l5J4, l5J5, l5J6, l5Lo2, l5Hi2, l5J9, l5J11, l5J12, l5J13, l5J14] →
            r ∉ wr (l5JoinRangeC l5Lo1 l5Hi1) := by
          intro r hr
          have hall : ([l5PowM, l5PowF, l5J4, l5J5, l5J6, l5Lo2, l5Hi2, l5J9, l5J11, l5J12, l5J13, l5J14]).all
              (fun x => decide (x ∉ wr (l5JoinRangeC l5Lo1 l5Hi1))) = true := by decide +kernel
          exact of_decide_eq_true (List.all_eq_true.mp hall r hr)
        set fndA := (stateAt i).1 ++ joinRangeWords m e₁ e₂ f rCap datL recsR ((J.drop lo1).take (hi1 - lo1))
        have hfndA_le : fndA.length ≤ (stateAt i).2 + (hi1 - lo1) := by
          have h1 := joinRangeWords_length_le m e₁ e₂ f rCap datL recsR ((J.drop lo1).take (hi1 - lo1))
          have h2 : ((J.drop lo1).take (hi1 - lo1)).length ≤ hi1 - lo1 := List.length_take_le _ _
          have h3 := (hState_props i).2.1
          simp only [fndA, List.length_append]; omega
        obtain ⟨τB, cB, denB, hcB, rTotB, rFndB, hArrFB, hfrB, haB, hpB⟩ :=
          l5JoinRangeC_den (E := E) l5Lo2 l5Hi2 m e₁ e₂ f
            ((datL / 2 ^ m / 2 ^ m / 2 ^ m) / 2 ^ e₁) ((datL / 2 ^ m / 2 ^ m / 2 ^ m) % 2 ^ e₁)
            ((datL / 2 ^ m / 2 ^ m) % 2 ^ m) ((datL / 2 ^ m) % 2 ^ m) (datL % 2 ^ m)
            lo2 hi2 datL ((stateAt i).2 + (hi1 - lo1)) cap recsR J fndA τA (Or.inr ⟨rfl, rfl⟩)
            hw hmw hf_w hrCap_w hClW_i (Nat.mod_lt _ (Nat.two_pow_pos e₁))
            (fun _ _ => Nat.mod_lt _ (Nat.two_pow_pos e₂)) he_sum hV_lt hPS_L hPS_R (fun r hr => (hRVal r hr).2)
            (by omega) hAcap (le_trans (Nat.mul_le_mul_left _ (by omega)) hAr) hJlen
            (fun w hwJ => (hJ_props w hwJ).1) (fun w hwJ => (hJ_props w hwJ).2)
            hSl_bd.2.2.1 hSl_bd.2.2.2 (by rw [hSl_len] at htot_ok; omega) hfndA_le
            (Nat.mod_lt _ hB_pos) (Nat.mod_lt _ hB_pos) (Nat.mod_lt _ hB_pos) ⟨rfl, rfl, rfl, rfl, rfl⟩
            (by rw [hfrA _ (hRange1_pres l5PowM (by simp)), hfrPre _ (hPre_pres l5PowM (by simp))]; simp [τ0, hPers l5PowM (by simp), hσ1_pers.1])
            (by rw [hfrA _ (hRange1_pres l5PowF (by simp)), hfrPre _ (hPre_pres l5PowF (by simp))]; simp [τ0, hPers l5PowF (by simp), hσ1_pers.2.1])
            (by rw [hfrA _ (hRange1_pres l5J4 (by simp)), hfrPre _ (hPre_pres l5J4 (by simp))]; simp [τ0, hPers l5J4 (by simp), rJ4_1])
            (by rw [hfrA _ (hRange1_pres l5J5 (by simp)), hfrPre _ (hPre_pres l5J5 (by simp))]; simp [τ0, hPers l5J5 (by simp), rJ5_1])
            (by rw [hfrA _ (hRange1_pres l5J6 (by simp)), hfrPre _ (hPre_pres l5J6 (by simp))]; simp [τ0, hPers l5J6 (by simp), rJ6_1])
            (by rw [hfrA _ (hRange1_pres l5Lo2 (by simp))]; exact rLo2_eq)
            (by rw [hfrA _ (hRange1_pres l5Hi2 (by simp))]; exact rHi2_eq)
            (by rw [hfrA _ (hRange1_pres l5J9 (by simp))]; exact r9_1)
            (by rw [hfrA _ (hRange1_pres l5J11 (by simp))]; exact r11_1)
            (by rw [hfrA _ (hRange1_pres l5J12 (by simp))]; exact r12_1)
            (by rw [hfrA _ (hRange1_pres l5J13 (by simp))]; exact r13_1)
            (by rw [hfrA _ (hRange1_pres l5J14 (by simp))]; exact r14_1)
            rTotA rFndA
            (by intro k hk; rw [haA aL5JKey (by decide)]; exact hArrJK1 k hk)
            (by intro k hk; rw [haA aL5RRDat (by decide)]; exact hArrRD1 k hk) hArrFA
        have dStep : den E l5JoinStepC τ0 = (.ok τB, _) :=
          den_seq dPre (l5_den_ite_f (e1 := .r l5Cap) (e2 := .bin .add (.r l5Tot) (.r l5T0))
            (s1 := .asg l5Tot (.bin .add (.r l5Cap) (.k 1)))
            rfl rfl (by rw [ev_cap, ev_sum]; exact hovf) (den_seq dA denB))
        have hfndB_eq : fndA ++ joinRangeWords m e₁ e₂ f rCap datL recsR ((J.drop lo2).take (hi2 - lo2)) =
            (stateAt (i + 1)).1 := by
          rw [hStep_eq i hi']; dsimp only; rw [if_neg hovf]
          simp only [fndA, List.append_assoc, ← joinRangeWords_append]; rfl
        have htotB_eq : (stateAt i).2 + (hi1 - lo1) + (hi2 - lo2) = (stateAt (i + 1)).2 := by
          rw [hStep_eq i hi']; dsimp only; rw [if_neg hovf, hSl_len]; omega
        refine ⟨τB, _, dStep, by simp only [ecost, stepCnt, if_neg hovf, hSl_len]; omega,
          fun r hr => by
            have hne0 : r ≠ l5J0 := by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
            rw [den_frame (E := E) l5JoinStepC τ0 _ (by rw [dStep]) r (hStep_pres r hr)]; simp [τ0, hne0, hPers r hr],
          by rw [rTotB, htotB_eq], by rw [rFndB, hfndB_eq], by rw [← hfndB_eq]; exact hArrFB,
          fun a ha => by rw [haB a ha, haA a ha, haPre]; exact haτ a ha,
          hpB.trans (hpA.trans (hpPre.trans hpτ))⟩)
  rw [hσ1_pers.2.2.2.2.2.1] at d2 hc2 hI2
  have hStEnd : stateAt recsL.length = joinAccum cap (fndL0, tot0) chunks := by
    simp only [stateAt]; congr 1; exact List.take_of_length_le (by simp [chunks])
  have hSum_le : ∑ i ∈ range recsL.length, (172 * logCap + 220 + 144 * stepCnt i + 3) ≤
      recsL.length * (172 * logCap + 225) + 144 * ((stateAt recsL.length).2 - tot0) := by
    have h1 : ∀ i ∈ range recsL.length, 172 * logCap + 220 + 144 * stepCnt i + 3 =
        (172 * logCap + 223) + 144 * stepCnt i := fun _ _ => by omega
    rw [sum_congr rfl h1, sum_add_distrib, sum_const, card_range, smul_eq_mul, ← mul_sum]
    have h2 : ∑ i ∈ range recsL.length, stepCnt i ≤ ∑ i ∈ range recsL.length, ((stateAt (i + 1)).2 - (stateAt i).2) :=
      sum_le_sum fun i hi => hStepCnt_le i (mem_range.mp hi)
    have htel := sum_sub_telescope (fun i => (stateAt i).2) recsL.length hTot_mono
    have hst0 : (stateAt 0).2 = tot0 := rfl
    rw [htel, hst0] at h2
    have h3 : recsL.length * (172 * logCap + 223) ≤ recsL.length * (172 * logCap + 225) :=
      Nat.mul_le_mul_left _ (by omega)
    omega
  have hall : den E l5JoinC σ = (.ok (τ2.set l5J0 recsL.length), c1 + c2) := den_seq d1 d2
  have hEndProps := hState_props recsL.length
  refine ⟨τ2.set l5J0 recsL.length, c1 + c2, J, hall, hJperm, hJsort,
    by rw [← hStEnd]; omega,
    by rw [← hStEnd]; exact ArrL.set hI2.2.2.2.1 _ _,
    by rw [← hStEnd]; simp [hI2.2.2.1],
    by rw [← hStEnd]; simp [hI2.2.1],
    by rw [← hStEnd]; exact hEndProps.1,
    by rw [← hStEnd]; exact hEndProps.2.1,
    by rw [← hStEnd]; exact hEndProps.2.2,
    fun y hy => den_frame (E := E) l5JoinC σ _ (by rw [hall]) y hy,
    fun a h1 h2 h3 => by rw [show (τ2.set l5J0 _).arr a = τ2.arr a from rfl, hI2.2.2.2.2.1 a h3, ha1 a h1 h2],
    hI2.2.2.2.2.2.trans hp1⟩

end JoinProofs

/-! ## 4. High-Level Combinatorial Bridge (`l5Join_spec`) to `l5CollPairs` & `l5TrialFound` -/

/-- Exact validity of every record in `sideAllRecs` (left or right). -/
theorem sideAllRecs_recValid {isRight : Bool} {W Tgt P a s_sh L eStart eLen baseM m jSide : ℕ}
    {c : ℕ → ℕ} {LSum csX csSig K : List ℕ}
    (hP : 0 < P) (hLP : L ≤ P) (hndX : csX.Nodup) (hltX : ∀ d ∈ csX, d < m)
    (hndSig : csSig.Nodup) (hltSig : ∀ d ∈ csSig, d < m)
    (hKperm : K.Perm (l5ExtKeysRaw isRight W P a eStart eLen c LSum))
    (hKsort : K.Pairwise (· ≤ ·)) (hKnd : K.Nodup)
    (hSumW : ∑ i ∈ range (baseM + m), c i ≤ W)
    (hRawLe : ∀ idx < LSum.length, ∀ bM < 2 ^ eLen, LSum.getD idx 0 + blkMaskSum c eStart eLen bM ≤ W)
    {r : ℕ × ℕ} (hr : r ∈ sideAllRecs isRight W Tgt P a s_sh L eStart eLen baseM m jSide c LSum csX csSig K) :
    L5RecValid (2 ^ m) (LSum.length * 2 ^ eLen) (5 * W + Tgt + 2) r := by
  set B := 2 ^ m
  have hB_pos : 0 < B := Nat.two_pow_pos m
  obtain ⟨_, hmem⟩ := sideAllRecs_mem_and_nodup isRight W Tgt P a s_sh L eStart eLen baseM m jSide c LSum csX csSig K
    hP hLP hndX hltX hndSig hltSig hKperm hKsort hKnd
  obtain ⟨xPos, _, sigW, hsigW, extIdx, hext, _, rfl⟩ := (hmem r).mp hr
  have hSigSpec := sigOut_spec m jSide csSig hndSig hltSig
  obtain ⟨S, Pset, hSsub, _, hPsub, rfl⟩ := (hSigSpec.2 sigW).mp hsigW
  have hS_rng : S ⊆ range m := fun x hx => mem_range.mpr (hltSig x (List.mem_toFinset.mp (hSsub hx)))
  have hP_rng : Pset ⊆ range m := hPsub.trans hS_rng
  have hSm_lt : ∑ x ∈ S, 2 ^ x < B := lt_of_le_of_lt (sum_le_sum_of_subset hS_rng) (sum_two_pow_lt m)
  have hPm_lt : ∑ x ∈ Pset, 2 ^ x < B := lt_of_le_of_lt (sum_le_sum_of_subset hP_rng) (sum_two_pow_lt m)
  have hdiv : ((∑ x ∈ S, 2 ^ x) * B + ∑ x ∈ Pset, 2 ^ x) / B = ∑ x ∈ S, 2 ^ x := by
    rw [mul_comm, Nat.mul_add_div hB_pos, Nat.div_eq_of_lt hPm_lt, add_zero]
  have hmod : ((∑ x ∈ S, 2 ^ x) * B + ∑ x ∈ Pset, 2 ^ x) % B = ∑ x ∈ Pset, 2 ^ x := by
    rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hPm_lt]
  have hxM_lt := maskFin_sideXMask_lt csX hndX hltX xPos
  have hu := unpack_dat4 (B := B) (Sm := ((∑ x ∈ S, 2 ^ x) * B + ∑ x ∈ Pset, 2 ^ x) / B)
    (Pm := ((∑ x ∈ S, 2 ^ x) * B + ∑ x ∈ Pset, 2 ^ x) % B) hxM_lt (by rw [hdiv]; exact hSm_lt)
    (by rw [hmod]; exact hPm_lt) (extIdx := extIdx)
  have hext_le : l5ExtValFn isRight W eStart eLen c LSum extIdx ≤ W := by
    have hv_lt : extIdx / 2 ^ eLen < LSum.length := Nat.div_lt_of_lt_mul (by rwa [mul_comm] at hext)
    have hb_lt : extIdx % 2 ^ eLen < 2 ^ eLen := Nat.mod_lt _ (Nat.two_pow_pos eLen)
    have hraw := hRawLe _ hv_lt _ hb_lt
    cases isRight <;> simp only [l5ExtValFn, Bool.false_eq_true, ↓reduceIte] <;> omega
  have hX_le : sideXSum c baseM csX xPos ≤ W := by
    have h1 : sideXSum c baseM csX xPos =
        ∑ x ∈ ((range csX.length).filter fun d => xPos.testBit d).image (fun d => baseM + csX.getD d 0), c x := by
      unfold sideXSum; rw [sum_image]
      intro a ha b hb h
      have ha' := mem_range.mp (mem_filter.mp ha).1; have hb' := mem_range.mp (mem_filter.mp hb).1
      have h' := Nat.add_left_cancel h; rw [List.getD_eq_getElem _ _ ha', List.getD_eq_getElem _ _ hb'] at h'
      exact (List.Nodup.getElem_inj_iff hndX).mp h'
    rw [h1]
    refine le_trans (sum_le_sum_of_subset ?_) hSumW
    intro x hx; obtain ⟨d, hd, rfl⟩ := mem_image.mp hx
    have hd' := mem_range.mp (mem_filter.mp hd).1
    rw [List.getD_eq_getElem _ _ hd']; have := hltX _ (List.getElem_mem hd'); exact mem_range.mpr (by omega)
  set sigW := (∑ x ∈ S, 2 ^ x) * B + ∑ x ∈ Pset, 2 ^ x
  have hPos_le : sidePosSum c baseM m (sigW % B) ≤ W := by
    have h1 : sidePosSum c baseM m (sigW % B) =
        ∑ x ∈ ((range m).filter fun d => (sigW % B).testBit d).image (fun d => baseM + d), c x := by
      unfold sidePosSum; rw [sum_image]; intro _ _ _ _ h; exact Nat.add_left_cancel h
    rw [h1]
    refine le_trans (sum_le_sum_of_subset ?_) hSumW
    intro x hx; obtain ⟨d, hd, rfl⟩ := mem_image.mp hx
    have := mem_range.mp (mem_filter.mp hd).1; exact mem_range.mpr (by omega)
  have hNeg_le : sideNegSum c baseM m (sigW / B) (sigW % B) ≤ W := by
    have h1 : sideNegSum c baseM m (sigW / B) (sigW % B) =
        ∑ x ∈ ((range m).filter fun d => !(sigW % B).testBit d && (sigW / B).testBit d).image (fun d => baseM + d), c x := by
      unfold sideNegSum; rw [sum_image]; intro _ _ _ _ h; exact Nat.add_left_cancel h
    rw [h1]
    refine le_trans (sum_le_sum_of_subset ?_) hSumW
    intro x hx; obtain ⟨d, hd, rfl⟩ := mem_image.mp hx
    have := mem_range.mp (mem_filter.mp hd).1; exact mem_range.mpr (by omega)
  have hint_le : sideIntVal isRight W Tgt baseM m c csX xPos sigW ≤ 4 * W + Tgt := by
    dsimp only [B] at hPos_le hNeg_le
    unfold sideIntVal; cases isRight <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega
  unfold L5RecValid; dsimp only
  refine ⟨by omega, by rw [hu.2.2.2]; exact hext, fun d hd => ?_⟩
  rw [hu.1, hmod, l5_testBit_sum_two_pow, decide_eq_true_eq] at hd
  rw [hu.2.1, hdiv, l5_testBit_sum_two_pow, decide_eq_true_eq]
  exact hPsub hd

private theorem e1Layer_le_f (cfg : Liu5Cfg) (n m k : ℕ) : e1Layer cfg n m k ≤ n - 3 * m := by
  unfold e1Layer; dsimp only
  have hdiv : (n - 3 * m) / 2 ≤ n - 3 * m := Nat.div_le_self _ _
  split_ifs
  · exact Nat.zero_le _
  · exact le_trans (Nat.sub_le _ _) hdiv
  · exact Nat.min_le_left _ _

/-- Pair-level exact bridge between `(l5PairOK, l5PairWord)` and `(binAddOK, binAddSet, decodeClWord)`. -/
theorem l5Pair_spec {n m blkM k W Tgt : ℕ} {LA LB : List ℕ} {M₁ M₂ : Finset (Fin n)}
    (hm3 : 3 * m ≤ n) (hblk : (blkM + 1) * m ≤ n) (hDisjM : Disjoint M₁ M₂)
    (_hLA_le : LA.length ≤ 2 ^ m) (hLB_le : LB.length ≤ 2 ^ m)
    {rL_rec rR_rec : ℕ × ℕ}
    (hLVal : L5RecValid (2 ^ m) (LA.length * 2 ^ e1Layer cfgR3 n m k) (5 * W + Tgt + 2) rL_rec)
    (hRVal : L5RecValid (2 ^ m) (LB.length * 2 ^ (n - 3 * m - e1Layer cfgR3 n m k)) (5 * W + Tgt + 2) rR_rec)
    (hL_sub : (decodeLRec n m blkM (e1Layer cfgR3 n m k) LA rL_rec.2).2.2.1 ⊆ M₁ ∧
      (decodeLRec n m blkM (e1Layer cfgR3 n m k) LA rL_rec.2).2.2.2.1 ⊆ M₂)
    (hR_sub : (decodeRRec n m blkM (e1Layer cfgR3 n m k) LB rR_rec.2).2.2.1 ⊆ M₂ ∧
      (decodeRRec n m blkM (e1Layer cfgR3 n m k) LB rR_rec.2).2.2.2.1 ⊆ M₁) :
    let e₁ := e1Layer cfgR3 n m k
    let e₂ := n - 3 * m - e₁
    let f := n - 3 * m
    let rL := decodeLRec n m blkM e₁ LA rL_rec.2
    let rR := decodeRRec n m blkM e₁ LB rR_rec.2
    (l5PairOK m rL_rec.2 rR_rec.2 = true ↔ binAddOK rL.2.2.1 rR.2.2.2 ∧ binAddOK rR.2.2.1 rL.2.2.2) ∧
    (l5PairOK m rL_rec.2 rR_rec.2 = true →
      let cw := l5PairWord m e₁ e₂ f rL_rec.2 rR_rec.2
      ClWordValid n m LA LB cw ∧
      decodeClWord n m blkM LA LB cw =
        (rL.1, rR.1, binAddSet rL.2.2.1 rR.2.2.2 ∪ binAddSet rR.2.2.1 rL.2.2.2, rL.2.1 ∪ rR.2.1)) := by
  intro e₁ e₂ f rL rR
  set B := 2 ^ m
  have hB_pos : 0 < B := Nat.two_pow_pos m
  have hbm : blkM * m + m ≤ n := by nlinarith
  have he1_le : e₁ ≤ f := e1Layer_le_f cfgR3 n m k
  have he1_bd : 3 * m + e₁ ≤ n := by omega
  set P2M := rL_rec.2 % B; set S2M := (rL_rec.2 / B) % B; set x1M := (rL_rec.2 / B / B) % B
  set extL := rL_rec.2 / B / B / B; set uIdx := extL / 2 ^ e₁; set b1M := extL % 2 ^ e₁
  set P1M := rR_rec.2 % B; set S1M := (rR_rec.2 / B) % B; set x2M := (rR_rec.2 / B / B) % B
  set extR := rR_rec.2 / B / B / B; set vIdx := extR / 2 ^ e₂; set b2M := extR % 2 ^ e₂
  have hP2_lt : P2M < B := Nat.mod_lt _ hB_pos; have hS2_lt : S2M < B := Nat.mod_lt _ hB_pos
  have hx1_lt : x1M < B := Nat.mod_lt _ hB_pos
  have hP1_lt : P1M < B := Nat.mod_lt _ hB_pos; have hS1_lt : S1M < B := Nat.mod_lt _ hB_pos
  have hx2_lt : x2M < B := Nat.mod_lt _ hB_pos
  have hu_lt : uIdx < LA.length := Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hLVal.2.1)
  have hv_lt : vIdx < LB.length := Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hRVal.2.1)
  have hb1_lt : b1M < 2 ^ e₁ := Nat.mod_lt _ (Nat.two_pow_pos e₁)
  have hb2_lt : b2M < 2 ^ e₂ := Nat.mod_lt _ (Nat.two_pow_pos e₂)
  have hok1 := binAddOK_maskFin_iff (n := n) (base := blkM * m) (m := m) hbm hx1_lt hS1_lt hP1_lt hRVal.2.2
  have hok2 := binAddOK_maskFin_iff (n := n) (base := blkM * m) (m := m) hbm hx2_lt hS2_lt hP2_lt hLVal.2.2
  have hiff : l5PairOK m rL_rec.2 rR_rec.2 = true ↔ binAddOK rL.2.2.1 rR.2.2.2 ∧ binAddOK rR.2.2.1 rL.2.2.2 := by
    unfold l5PairOK; simp only [decide_eq_true_eq]
    change ((x1M &&& P1M) = 0 ∧ ((S1M ^^^ P1M) &&& x1M) = (S1M ^^^ P1M) ∧
      (x2M &&& P2M) = 0 ∧ ((S2M ^^^ P2M) &&& x2M) = (S2M ^^^ P2M)) ↔
      (binAddOK (maskFin n (blkM * m) m x1M) (maskFin n (blkM * m) m S1M, maskFin n (blkM * m) m P1M) ∧
       binAddOK (maskFin n (blkM * m) m x2M) (maskFin n (blkM * m) m S2M, maskFin n (blkM * m) m P2M))
    rw [hok1, hok2]; tauto
  refine ⟨hiff, fun hok => ?_⟩
  have hok_p := hok
  unfold l5PairOK at hok_p; simp only [decide_eq_true_eq] at hok_p
  obtain ⟨ha1, hn1, ha2, hn2⟩ := hok_p
  have hbs1 := binAddSet_maskFin_eq (n := n) (base := blkM * m) (m := m) hbm hx1_lt hS1_lt hP1_lt hRVal.2.2 ha1 hn1
  have hbs2 := binAddSet_maskFin_eq (n := n) (base := blkM * m) (m := m) hbm hx2_lt hS2_lt hP2_lt hLVal.2.2 ha2 hn2
  set z1M := (x1M ||| P1M) - (S1M ^^^ P1M)
  set z2M := (x2M ||| P2M) - (S2M ^^^ P2M)
  have hz1_lt : z1M < B := by simpa only [z1M, ← hbs1.2.1] using hbs1.2.2.2.1
  have hz2_lt : z2M < B := by simpa only [z2M, ← hbs2.2.1] using hbs2.2.2.2.1
  have hz1_eq : binAddSet rL.2.2.1 rR.2.2.2 = maskFin n (blkM * m) m z1M := by
    simpa only [z1M, ← hbs1.2.1, rL, rR, decodeLRec, decodeRRec] using hbs1.2.2.2.2
  have hz2_eq : binAddSet rR.2.2.1 rL.2.2.2 = maskFin n (blkM * m) m z2M := by
    simpa only [z2M, ← hbs2.2.1, rL, rR, decodeLRec, decodeRRec] using hbs2.2.2.2.2
  have hP1_sub_S1 : rR.2.2.2.2 ⊆ rR.2.2.2.1 := fun i hi => by
    simp only [rR, decodeRRec, mem_maskFin] at hi ⊢; exact ⟨hi.1, hi.2.1, hRVal.2.2 _ hi.2.2⟩
  have hP2_sub_S2 : rL.2.2.2.2 ⊆ rL.2.2.2.1 := fun i hi => by
    simp only [rL, decodeLRec, mem_maskFin] at hi ⊢; exact ⟨hi.1, hi.2.1, hLVal.2.2 _ hi.2.2⟩
  have hz1_M1 : maskFin n (blkM * m) m z1M ⊆ M₁ := by
    rw [← hz1_eq]; exact sdiff_subset.trans (union_subset hL_sub.1 (hP1_sub_S1.trans hR_sub.2))
  have hz2_M2 : maskFin n (blkM * m) m z2M ⊆ M₂ := by
    rw [← hz2_eq]; exact sdiff_subset.trans (union_subset hR_sub.1 (hP2_sub_S2.trans hL_sub.2))
  have hdisj_z : Disjoint (maskFin n (blkM * m) m z1M) (maskFin n (blkM * m) m z2M) :=
    hDisjM.mono hz1_M1 hz2_M2
  obtain ⟨hzM_lt, hzM_eq⟩ := maskFin_union_disj hbm hz1_lt hz2_lt hdisj_z
  obtain ⟨hbM_lt, hbM_eq⟩ := maskFin_concat_E he1_bd hb1_lt hb2_lt
  have hu_cw := unpack_clWord (B := B) (powF := 2 ^ f) (uIdx := uIdx) (vIdx := vIdx) (zM := z1M + z2M)
    (bM := b1M + b2M * 2 ^ e₁) (lt_of_lt_of_le hv_lt hLB_le) hzM_lt hbM_lt
  have hcw_def : l5PairWord m e₁ e₂ f rL_rec.2 rR_rec.2 =
      (((uIdx * B + vIdx) * B + (z1M + z2M)) * 2 ^ f + (b1M + b2M * 2 ^ e₁)) := rfl
  refine ⟨?_, ?_⟩
  · unfold ClWordValid; dsimp only; rw [hcw_def, hu_cw.2.2.1, hu_cw.2.2.2]; exact ⟨hv_lt, hu_lt⟩
  · unfold decodeClWord; dsimp only; rw [hcw_def, hu_cw.1, hu_cw.2.1, hu_cw.2.2.1, hu_cw.2.2.2]
    rw [hz1_eq, hz2_eq, hzM_eq, ← hbM_eq]; rfl

/-- Full combinatorial bridge for `l5JoinC` on retained record lists `recsL ⊆ allL` and `recsR ⊆ allR`:
1. Unconditional soundness: every emitted word in `chunks` is `ClWordValid` and decodes into `l5TrialFound`.
2. When uncapped on Left and Right (`recsL = allL`, `recsR = allR`):
   - Total pair count `(chunks.map Prod.snd).sum` equals `(l5CollPairs ...).card`.
   - Every `cl ∈ l5TrialFound ...` appears as `decodeClWord ... cw` for some `cw ∈ (chunks.map Prod.fst).flatten`. -/
theorem l5Join_spec {n m blkM k W Tgt P a s : ℕ} [NeZero P]
    {c : ℕ → ℕ} {LA LB cs1 cs2 KL KR : List ℕ} {recsL recsR : List (ℕ × ℕ)} {J : List ℕ}
    {bp : BlockPart n}
    (hm3 : 3 * m ≤ n) (hblk : (blkM + 1) * m ≤ n) (hM_eq : bp.M = blockFin n m blkM)
    (hE_eq : bp.E = blockE n m)
    (hP : 0 < P) (ha : a < P) (hs : s < P)
    (hLA_nd : LA.Nodup) (hLB_nd : LB.Nodup) (hLA_le : LA.length ≤ 2 ^ m) (hLB_le : LB.length ≤ 2 ^ m)
    (hLA_eq : ∀ u : ℤ, u ∈ sumSet (fun i : Fin n => (c i.val : ℤ)) bp.A ↔ ∃ v ∈ LA, (v : ℤ) = u)
    (hLB_eq : ∀ v : ℤ, v ∈ sumSet (fun i : Fin n => (c i.val : ℤ)) bp.B ↔ ∃ u ∈ LB, (u : ℤ) = v)
    (hnd1 : cs1.Nodup) (hlt1 : ∀ d ∈ cs1, d < m)
    (hnd2 : cs2.Nodup) (hlt2 : ∀ d ∈ cs2, d < m)
    (hDisj12 : ∀ d, d ∈ cs1 → d ∉ cs2)
    (hM1_eq : shiftSub n m blkM cs1.toFinset ⊆ bp.M)
    (hM2_eq : bp.M \ shiftSub n m blkM cs1.toFinset = shiftSub n m blkM cs2.toFinset)
    (hSumW : ∑ i ∈ range n, c i ≤ W)
    (hRawLeA : ∀ idx < LA.length, ∀ bM < 2 ^ e1Layer cfgR3 n m k,
      LA.getD idx 0 + blkMaskSum c (3 * m) (e1Layer cfgR3 n m k) bM ≤ W)
    (hRawLeB : ∀ idx < LB.length, ∀ bM < 2 ^ (n - 3 * m - e1Layer cfgR3 n m k),
      LB.getD idx 0 + blkMaskSum c (3 * m + e1Layer cfgR3 n m k) (n - 3 * m - e1Layer cfgR3 n m k) bM ≤ W)
    (hKLperm : KL.Perm (l5ExtKeysRaw false W P a (3 * m) (e1Layer cfgR3 n m k) c LA))
    (hKLsort : KL.Pairwise (· ≤ ·)) (hKLnd : KL.Nodup)
    (hKRperm : KR.Perm (l5ExtKeysRaw true W P a (3 * m + e1Layer cfgR3 n m k) (n - 3 * m - e1Layer cfgR3 n m k) c LB))
    (hKRsort : KR.Pairwise (· ≤ ·)) (hKRnd : KR.Nodup)
    (hSubL : ∀ r ∈ recsL, r ∈ sideAllRecs false W Tgt P a
      ((P - (s + (a * ((2 * W) % P)) % P) % P) % P) (intervalLen P (l5LayerK m k))
      (3 * m) (e1Layer cfgR3 n m k) (blkM * m) m (j2Layer cfgR3 m k) c LA cs1 cs2 KL)
    (hSubR : ∀ r ∈ recsR, r ∈ sideAllRecs true W Tgt P a
      ((P - (s + (a * ((2 * W) % P)) % P) % P) % P) (intervalLen P (l5LayerK m k))
      (3 * m + e1Layer cfgR3 n m k) (n - 3 * m - e1Layer cfgR3 n m k) (blkM * m) m (j1Layer cfgR3 m k) c LB cs2 cs1 KR)
    (hJperm : J.Perm (jKeysRaw P (5 * W + Tgt + 2) recsR)) (hJsort : J.Pairwise (· ≤ ·)) :
    let w : Fin n → ℤ := fun i => (c i.val : ℤ)
    let e₁ := e1Layer cfgR3 n m k
    let e₂ := n - 3 * m - e₁
    let f := n - 3 * m
    let M₁ := shiftSub n m blkM cs1.toFinset
    let keySpan := 5 * W + Tgt + 2
    let rCap := recsR.length + 1
    let sliceOf : ℕ → List ℕ := fun i =>
      let kL := (recsL.getD i (0, 0)).1
      let remL := kL % P
      let lo1 := (J.filter (· < (remL * keySpan) * rCap)).length
      let hi1 := (J.filter (· < (remL * keySpan + kL) * rCap)).length
      let lo2 := (J.filter (· < (remL * keySpan + kL + 1) * rCap)).length
      let hi2 := (J.filter (· < ((remL + 1) * keySpan) * rCap)).length
      (J.drop lo1).take (hi1 - lo1) ++ (J.drop lo2).take (hi2 - lo2)
    let chunks : List (List ℕ × ℕ) := (List.range recsL.length).map fun i =>
      (joinRangeWords m e₁ e₂ f rCap (recsL.getD i (0, 0)).2 recsR (sliceOf i), (sliceOf i).length)
    (∀ p ∈ chunks, ∀ cw ∈ p.1,
      ClWordValid n m LA LB cw ∧
      decodeClWord n m blkM LA LB cw ∈ l5TrialFound w P (Tgt : ℤ) bp m k M₁ (a : ZMod P) (s : ZMod P)) ∧
    (recsL = sideAllRecs false W Tgt P a
        ((P - (s + (a * ((2 * W) % P)) % P) % P) % P) (intervalLen P (l5LayerK m k))
        (3 * m) e₁ (blkM * m) m (j2Layer cfgR3 m k) c LA cs1 cs2 KL →
      recsR = sideAllRecs true W Tgt P a
        ((P - (s + (a * ((2 * W) % P)) % P) % P) % P) (intervalLen P (l5LayerK m k))
        (3 * m + e₁) e₂ (blkM * m) m (j1Layer cfgR3 m k) c LB cs2 cs1 KR →
      (chunks.map Prod.snd).sum = (l5CollPairs w P (Tgt : ℤ) bp m k M₁ (a : ZMod P) (s : ZMod P)).card ∧
      ∀ cl ∈ l5TrialFound w P (Tgt : ℤ) bp m k M₁ (a : ZMod P) (s : ZMod P),
        ∃ cw ∈ (chunks.map Prod.fst).flatten, decodeClWord n m blkM LA LB cw = cl) := by
  intro w e₁ e₂ f M₁ keySpan rCap sliceOf chunks
  set s_sh := (P - (s + (a * ((2 * W) % P)) % P) % P) % P
  set L := intervalLen P (l5LayerK m k)
  set allL := sideAllRecs false W Tgt P a s_sh L (3 * m) e₁ (blkM * m) m (j2Layer cfgR3 m k) c LA cs1 cs2 KL
  set allR := sideAllRecs true W Tgt P a s_sh L (3 * m + e₁) e₂ (blkM * m) m (j1Layer cfgR3 m k) c LB cs2 cs1 KR
  have hLP : L ≤ P := by
    unfold L intervalLen
    cases hK : l5LayerK m k with
    | zero => simp
    | succ k' =>
      refine Nat.div_le_of_le_mul ?_
      have : (k' + 1) * P = k' * P + P := by ring
      have : k' ≤ k' * P := Nat.le_mul_of_pos_right k' hP
      omega
  have hSumBm : ∑ i ∈ range (blkM * m + m), c i ≤ W :=
    le_trans (sum_le_sum_of_subset fun i hi => mem_range.mpr (by have := mem_range.mp hi; nlinarith)) hSumW
  have he1_bd : 3 * m + e₁ ≤ n := by have := e1Layer_le_f cfgR3 n m k; omega
  have hSpecL := sideAllRecs_left_spec (n := n) (m := m) (blkM := blkM) (k := k) (W := W) (Tgt := Tgt)
    (P := P) (a := a) (s := s) c bp M₁ LA cs1 cs2 KL
    hm3 hblk hM_eq he1_bd hP ha hs hLA_nd hLA_eq hnd1 hlt1 rfl hnd2 hlt2 hM2_eq hSumW hKLperm hKLsort hKLnd
  have hSpecR := sideAllRecs_right_spec (n := n) (m := m) (blkM := blkM) (k := k) (W := W) (Tgt := Tgt)
    (P := P) (a := a) (s := s) c bp M₁ LB cs2 cs1 KR
    hm3 hblk hM_eq he1_bd hP ha hs hLB_nd hLB_eq hnd2 hlt2 hM2_eq hnd1 hlt1 rfl (fun d h1 h2 => hDisj12 d h2 h1)
    hSumW hRawLeB hKRperm hKRsort hKRnd
  have hValL : ∀ r ∈ allL, L5RecValid (2 ^ m) (LA.length * 2 ^ e₁) keySpan r := fun r hr =>
    sideAllRecs_recValid hP hLP hnd1 hlt1 hnd2 hlt2 hKLperm hKLsort hKLnd hSumBm hRawLeA hr
  have hValR : ∀ r ∈ allR, L5RecValid (2 ^ m) (LB.length * 2 ^ e₂) keySpan r := fun r hr =>
    sideAllRecs_recValid hP hLP hnd2 hlt2 hnd1 hlt1 hKRperm hKRsort hKRnd hSumBm hRawLeB hr
  have hRecL_sub : ∀ r ∈ allL,
      (decodeLRec n m blkM e₁ LA r.2).2.2.1 ⊆ M₁ ∧ (decodeLRec n m blkM e₁ LA r.2).2.2.2.1 ⊆ bp.M \ M₁ := by
    intro r hr
    have hm := (hSpecL.2.1 r hr).1
    simp only [l5RetLeft, mem_filter, l5LeftRecs, mem_product, mem_powerset, signedVecs, mem_map, mem_sigma,
      mem_powersetCard] at hm
    obtain ⟨⟨_, _, hx1, ⟨⟨T, pos⟩, ⟨⟨hT, _⟩, _⟩, heq⟩⟩, _⟩ := hm
    exact ⟨hx1, by rw [← congrArg Prod.fst heq]; exact hT⟩
  have hRecR_sub : ∀ r ∈ allR,
      (decodeRRec n m blkM e₁ LB r.2).2.2.1 ⊆ bp.M \ M₁ ∧ (decodeRRec n m blkM e₁ LB r.2).2.2.2.1 ⊆ M₁ := by
    intro r hr
    have hm := (hSpecR.2.1 r hr).1
    simp only [l5RetRight, mem_filter, l5RightRecs, mem_product, mem_powerset, signedVecs, mem_map, mem_sigma,
      mem_powersetCard] at hm
    obtain ⟨⟨_, _, hx2, ⟨⟨T, pos⟩, ⟨⟨hT, _⟩, _⟩, heq⟩⟩, _⟩ := hm
    exact ⟨hx2, by rw [← congrArg Prod.fst heq]; exact hT⟩
  have hKltR : ∀ r ∈ recsR, r.1 < keySpan := fun r hr => (hValR r (hSubR r hr)).1
  have hModEq_iff : ∀ (rL_rec rR_rec : ℕ × ℕ), rL_rec ∈ allL → rR_rec ∈ allR →
      ((rR_rec.1 % P = rL_rec.1 % P ∧ rR_rec.1 ≠ rL_rec.1) ↔
      (l5LeftKey w (decodeLRec n m blkM e₁ LA rL_rec.2) ≠ l5RightKey w (Tgt : ℤ) (decodeRRec n m blkM e₁ LB rR_rec.2) ∧
       ((l5LeftKey w (decodeLRec n m blkM e₁ LA rL_rec.2) : ℤ) : ZMod P) =
         ((l5RightKey w (Tgt : ℤ) (decodeRRec n m blkM e₁ LB rR_rec.2) : ℤ) : ZMod P))) := by
    intro rL_rec rR_rec hL hR
    have hkL : (rL_rec.1 : ℤ) = l5LeftKey w (decodeLRec n m blkM e₁ LA rL_rec.2) + 2 * (W : ℤ) :=
      (hSpecL.2.1 rL_rec hL).2.1
    have hkR : (rR_rec.1 : ℤ) = l5RightKey w (Tgt : ℤ) (decodeRRec n m blkM e₁ LB rR_rec.2) + 2 * (W : ℤ) :=
      (hSpecR.2.1 rR_rec hR).2.1
    have hne_iff : rR_rec.1 ≠ rL_rec.1 ↔
        l5LeftKey w (decodeLRec n m blkM e₁ LA rL_rec.2) ≠ l5RightKey w (Tgt : ℤ) (decodeRRec n m blkM e₁ LB rR_rec.2) := by
      constructor <;> intro h heq <;> apply h <;> omega
    have hzm_iff : rR_rec.1 % P = rL_rec.1 % P ↔
        ((l5LeftKey w (decodeLRec n m blkM e₁ LA rL_rec.2) : ℤ) : ZMod P) =
          ((l5RightKey w (Tgt : ℤ) (decodeRRec n m blkM e₁ LB rR_rec.2) : ℤ) : ZMod P) := by
      have hz1 : ((rL_rec.1 : ℕ) : ZMod P) = ((l5LeftKey w (decodeLRec n m blkM e₁ LA rL_rec.2) : ℤ) : ZMod P) + (2 * W : ZMod P) := by
        have := congrArg (fun x : ℤ => (x : ZMod P)) hkL; push_cast at this; exact this
      have hz2 : ((rR_rec.1 : ℕ) : ZMod P) = ((l5RightKey w (Tgt : ℤ) (decodeRRec n m blkM e₁ LB rR_rec.2) : ℤ) : ZMod P) + (2 * W : ZMod P) := by
        have := congrArg (fun x : ℤ => (x : ZMod P)) hkR; push_cast at this; exact this
      have hnat_zm : rR_rec.1 % P = rL_rec.1 % P ↔ ((rL_rec.1 : ℕ) : ZMod P) = ((rR_rec.1 : ℕ) : ZMod P) := by
        rw [eq_comm, ZMod.natCast_eq_natCast_iff']
      rw [hnat_zm, hz1, hz2]; constructor <;> intro h
      · exact add_right_cancel h
      · rw [h]
    rw [hne_iff, hzm_iff]; tauto
  constructor
  · -- Part 1: Unconditional soundness
    intro p hp cw hcw
    simp only [chunks, List.mem_map, List.mem_range] at hp
    obtain ⟨i, hi, rfl⟩ := hp
    obtain ⟨jw, hjw, hok, rfl⟩ := mem_joinRangeWords.mp hcw
    have hi_mem : recsL.getD i (0, 0) ∈ allL := by
      rw [List.getD_eq_getElem _ _ hi]; exact hSubL _ (List.getElem_mem hi)
    have hSl := l5JoinSlice_spec (P := P) (keySpan := keySpan) hJperm hJsort hKltR (hValL _ hi_mem).1
    obtain ⟨j, hj, rfl, hrem, hne⟩ := (hSl.2.2.2.2.2 jw).mp hjw
    have hj_mem : recsR.getD j (0, 0) ∈ allR := by
      rw [List.getD_eq_getElem _ _ hj]; exact hSubR _ (List.getElem_mem hj)
    have hdm := jKeyFn_div_mod (P := P) (hValR _ hj_mem).1 (by omega : j < rCap)
    rw [hdm.1] at hok ⊢
    obtain ⟨hpair_ok, hpair_cw⟩ := l5Pair_spec (W := W) (Tgt := Tgt) hm3 hblk disjoint_sdiff_self_right
      hLA_le hLB_le (hValL _ hi_mem) (hValR _ hj_mem) (hRecL_sub _ hi_mem) (hRecR_sub _ hj_mem)
    obtain ⟨hvalid, hdec⟩ := hpair_cw hok
    refine ⟨hvalid, ?_⟩
    rw [hdec, l5TrialFound, mem_image]
    refine ⟨(decodeLRec n m blkM e₁ LA (recsL.getD i (0, 0)).2, decodeRRec n m blkM e₁ LB (recsR.getD j (0, 0)).2), ?_, rfl⟩
    rw [mem_filter]
    refine ⟨?_, hpair_ok.mp hok⟩
    rw [l5CollPairs, mem_filter, mem_product]
    exact ⟨⟨(hSpecL.2.1 _ hi_mem).1, (hSpecR.2.1 _ hj_mem).1⟩, (hModEq_iff _ _ hi_mem hj_mem).mp ⟨hrem, hne⟩⟩
  · -- Part 2: Exact pair count + completeness when Left and Right are uncapped
    intro hEqL hEqR
    have hndL : recsL.Nodup := hEqL ▸ hSpecL.1
    have hndR : recsR.Nodup := hEqR ▸ hSpecR.1
    constructor
    · -- Exact pair count: `(chunks.map Prod.snd).sum = (l5CollPairs ...).card`
      have hsum_range : ∀ (N : ℕ) (g : ℕ → ℕ), ((List.range N).map g).sum = ∑ i ∈ range N, g i := by
        intro N g; induction N with
        | zero => simp
        | succ k ih => rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton, ih, Finset.sum_range_succ]
      have hsum_eq : (chunks.map Prod.snd).sum = ∑ i ∈ range recsL.length, (sliceOf i).length := by
        simp only [chunks, List.map_map, Function.comp_def]; exact hsum_range _ _
      rw [hsum_eq]
      -- Bijection between `Σ i : range recsL.length, sliceOf i` and `l5CollPairs`
      have hcard_sl : ∀ i ∈ range recsL.length,
          (sliceOf i).length = ((l5RetRight w P (Tgt : ℤ) bp m k M₁ (a : ZMod P) (s : ZMod P)).filter fun rR =>
            l5LeftKey w (decodeLRec n m blkM e₁ LA (recsL.getD i (0, 0)).2) ≠ l5RightKey w (Tgt : ℤ) rR ∧
            ((l5LeftKey w (decodeLRec n m blkM e₁ LA (recsL.getD i (0, 0)).2) : ℤ) : ZMod P) =
              ((l5RightKey w (Tgt : ℤ) rR : ℤ) : ZMod P)).card := by
        intro i hi
        have hi' := mem_range.mp hi
        have hi_mem : recsL.getD i (0, 0) ∈ allL := by
          rw [List.getD_eq_getElem _ _ hi']; exact hSubL _ (List.getElem_mem hi')
        have hSl := l5JoinSlice_spec (P := P) (keySpan := keySpan) hJperm hJsort hKltR (hValL _ hi_mem).1
        rw [← List.toFinset_card_of_nodup hSl.2.2.2.2.1]
        refine card_bij (fun jw _ => decodeRRec n m blkM e₁ LB (recsR.getD (jw % rCap) (0, 0)).2) ?_ ?_ ?_
        · intro jw hjw
          obtain ⟨j, hj, rfl, hrem, hne⟩ := (hSl.2.2.2.2.2 jw).mp (List.mem_toFinset.mp hjw)
          have hj_mem : recsR.getD j (0, 0) ∈ allR := by
            rw [List.getD_eq_getElem _ _ hj]; exact hSubR _ (List.getElem_mem hj)
          have hdm := jKeyFn_div_mod (P := P) (hValR _ hj_mem).1 (by omega : j < rCap)
          rw [hdm.1, mem_filter]
          exact ⟨(hSpecR.2.1 _ hj_mem).1, (hModEq_iff _ _ hi_mem hj_mem).mp ⟨hrem, hne⟩⟩
        · intro w1 hw1 w2 hw2 heq
          obtain ⟨idx1, hidx1, rfl, _, _⟩ := (hSl.2.2.2.2.2 w1).mp (List.mem_toFinset.mp hw1)
          obtain ⟨idx2, hidx2, rfl, _, _⟩ := (hSl.2.2.2.2.2 w2).mp (List.mem_toFinset.mp hw2)
          have h1m : recsR.getD idx1 (0, 0) ∈ allR := by rw [List.getD_eq_getElem _ _ hidx1]; exact hSubR _ (List.getElem_mem hidx1)
          have h2m : recsR.getD idx2 (0, 0) ∈ allR := by rw [List.getD_eq_getElem _ _ hidx2]; exact hSubR _ (List.getElem_mem hidx2)
          have hdm1 := jKeyFn_div_mod (P := P) (hValR _ h1m).1 (by omega : idx1 < rCap)
          have hdm2 := jKeyFn_div_mod (P := P) (hValR _ h2m).1 (by omega : idx2 < rCap)
          rw [hdm1.1, hdm2.1] at heq
          have hr_eq := hSpecR.2.2.1 (List.mem_toFinset.mpr h1m) (List.mem_toFinset.mpr h2m) heq
          rw [List.getD_eq_getElem _ _ hidx1, List.getD_eq_getElem _ _ hidx2] at hr_eq
          have hj_eq : idx1 = idx2 := (List.Nodup.getElem_inj_iff hndR).mp hr_eq
          subst hj_eq; rfl
        · intro rR hrR
          rw [mem_filter] at hrR
          obtain ⟨recR, hrecR, hdecR⟩ := hSpecR.2.2.2.1 rR hrR.1
          change recR ∈ allR at hrecR
          rw [← hEqR] at hrecR
          obtain ⟨j, hj, hjEq⟩ := List.getElem_of_mem hrecR
          have hj_get : recsR.getD j (0, 0) = recR := by rw [List.getD_eq_getElem _ _ hj]; exact hjEq
          have hj_mem : recsR.getD j (0, 0) ∈ allR := hj_get ▸ (hEqR ▸ hrecR)
          have hcond := (hModEq_iff _ _ hi_mem hj_mem).mpr (by rw [hj_get, hdecR]; exact hrR.2)
          set jw := jKeyFn P keySpan rCap (recsR.getD j (0, 0)).1 j
          have hdm := jKeyFn_div_mod (P := P) (hValR _ hj_mem).1 (by omega : j < rCap)
          exact ⟨jw, List.mem_toFinset.mpr ((hSl.2.2.2.2.2 jw).mpr ⟨j, hj, rfl, hcond.1, hcond.2⟩),
            by rw [hdm.1, hj_get, hdecR]⟩
      rw [sum_congr rfl hcard_sl]
      have hcoll_sum : (l5CollPairs w P (Tgt : ℤ) bp m k M₁ (a : ZMod P) (s : ZMod P)).card =
          ∑ rL ∈ l5RetLeft w P bp m k M₁ (a : ZMod P) (s : ZMod P),
            ((l5RetRight w P (Tgt : ℤ) bp m k M₁ (a : ZMod P) (s : ZMod P)).filter fun rR =>
              l5LeftKey w rL ≠ l5RightKey w (Tgt : ℤ) rR ∧
              ((l5LeftKey w rL : ℤ) : ZMod P) = ((l5RightKey w (Tgt : ℤ) rR : ℤ) : ZMod P)).card := by
        unfold l5CollPairs
        rw [card_filter, sum_product]
        refine sum_congr rfl fun rL _ => ?_
        rw [card_filter]
      rw [hcoll_sum]
      refine sum_bij (fun i _ => decodeLRec n m blkM e₁ LA (recsL.getD i (0, 0)).2) ?_ ?_ ?_ ?_
      · intro i hi
        have hi' := mem_range.mp hi
        exact (hSpecL.2.1 _ (by rw [List.getD_eq_getElem _ _ hi']; exact hSubL _ (List.getElem_mem hi'))).1
      · intro i1 h1 i2 h2 heq
        have h1' := mem_range.mp h1; have h2' := mem_range.mp h2
        have hm1 : recsL.getD i1 (0, 0) ∈ allL := by rw [List.getD_eq_getElem _ _ h1']; exact hSubL _ (List.getElem_mem h1')
        have hm2 : recsL.getD i2 (0, 0) ∈ allL := by rw [List.getD_eq_getElem _ _ h2']; exact hSubL _ (List.getElem_mem h2')
        have hr_eq := hSpecL.2.2.1 (List.mem_toFinset.mpr hm1) (List.mem_toFinset.mpr hm2) heq
        rw [List.getD_eq_getElem _ _ h1', List.getD_eq_getElem _ _ h2'] at hr_eq
        exact (List.Nodup.getElem_inj_iff hndL).mp hr_eq
      · intro rL hrL
        obtain ⟨recL, hrecL, hdecL⟩ := hSpecL.2.2.2.1 rL hrL
        change recL ∈ allL at hrecL
        rw [← hEqL] at hrecL
        obtain ⟨i, hi, hiEq⟩ := List.getElem_of_mem hrecL
        exact ⟨i, mem_range.mpr hi, by rw [List.getD_eq_getElem _ _ hi, hiEq, hdecL]⟩
      · intro _ _; rfl
    · -- Uncapped completeness: every `cl ∈ l5TrialFound` appears in `(chunks.map Prod.fst).flatten`
      intro cl hcl
      simp only [l5TrialFound, mem_image, mem_filter, l5CollPairs, mem_product] at hcl
      obtain ⟨⟨rL, rR⟩, ⟨⟨⟨hrL, hrR⟩, hne, hmod⟩, hok1, hok2⟩, rfl⟩ := hcl
      obtain ⟨recL, hrecL, hdecL⟩ := hSpecL.2.2.2.1 rL hrL
      obtain ⟨recR, hrecR, hdecR⟩ := hSpecR.2.2.2.1 rR hrR
      have hrecL_in : recL ∈ recsL := hEqL.symm ▸ hrecL
      have hrecR_in : recR ∈ recsR := hEqR.symm ▸ hrecR
      obtain ⟨i, hi, hiEq⟩ := List.getElem_of_mem hrecL_in
      obtain ⟨j, hj, hjEq⟩ := List.getElem_of_mem hrecR_in
      have hi_get : recsL.getD i (0, 0) = recL := by rw [List.getD_eq_getElem _ _ hi]; exact hiEq
      have hj_get : recsR.getD j (0, 0) = recR := by rw [List.getD_eq_getElem _ _ hj]; exact hjEq
      have hSl := l5JoinSlice_spec (P := P) (keySpan := keySpan) hJperm hJsort hKltR (hi_get ▸ (hValL recL hrecL).1)
      have hcond := (hModEq_iff recL recR hrecL hrecR).mpr (by rw [hdecL, hdecR]; exact ⟨hne, hmod⟩)
      set jw := jKeyFn P keySpan rCap recR.1 j
      have hjw_sl : jw ∈ sliceOf i := (hSl.2.2.2.2.2 jw).mpr ⟨j, hj, by rw [hj_get], by rw [hj_get, hi_get]; exact hcond.1,
        by rw [hj_get, hi_get]; exact hcond.2⟩
      have hdm := jKeyFn_div_mod (P := P) (hValR recR hrecR).1 (by omega : j < rCap)
      obtain ⟨hpair_ok, hpair_cw⟩ := l5Pair_spec (W := W) (Tgt := Tgt) hm3 hblk disjoint_sdiff_self_right
        hLA_le hLB_le (hValL recL hrecL) (hValR recR hrecR) (hRecL_sub recL hrecL) (hRecR_sub recR hrecR)
      have hokT : l5PairOK m recL.2 recR.2 = true := hpair_ok.mpr (by rw [hdecL, hdecR]; exact ⟨hok1, hok2⟩)
      refine ⟨l5PairWord m e₁ e₂ f recL.2 recR.2, ?_, by rw [(hpair_cw hokT).2, hdecL, hdecR]⟩
      rw [List.mem_flatten]
      refine ⟨joinRangeWords m e₁ e₂ f rCap (recsL.getD i (0, 0)).2 recsR (sliceOf i), ?_, ?_⟩
      · simp only [chunks, List.map_map, Function.comp_def, List.mem_map, List.mem_range]
        exact ⟨i, hi, rfl⟩
      · rw [mem_joinRangeWords]
        exact ⟨jw, hjw_sl, by rw [hi_get, hdm.1, hj_get]; exact hokT, by rw [hi_get, hdm.1, hj_get]⟩

end SS.Fast.Impl.HL

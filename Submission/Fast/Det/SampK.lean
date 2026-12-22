import Submission.Fast.Det.Rank
import Submission.Fast.Det.Nth

/-!
# The `t`-th match from two sorted key lists

High keys `hk = h R + code r` (one per whole table `r` passing every high test at digit `h`) and low keys
`lk = code r · B + ℓ` (one per whole table passing every low test at digit `ℓ`), both strictly sorted. The keys of
the matches, in increasing order, are the flattened list `allK`: for each high key, the low keys with the same
table, mapped to `hk B + ℓ`. So the match with rank `t` is read off `allK[t]`, which prefix sums of the group
sizes and a lookup in the low keys find.
-/

open Finset SS.Fast.Checksum

namespace SS.Fast.Det

/-- The low keys in the group of high key `hk`. -/
def grp (B Rq : ℕ) (LK : List ℕ) (hk : ℕ) : List ℕ :=
  LK.filter (fun lk => decide (hk % Rq * B ≤ lk ∧ lk < hk % Rq * B + B))

/-- The groups, one per high key. -/
def grps (B Rq : ℕ) (HK LK : List ℕ) : List (List ℕ) :=
  HK.map fun hk => (grp B Rq LK hk).map fun lk => hk * B + lk % B

/-- All match keys in increasing order. -/
def allK (B Rq : ℕ) (HK LK : List ℕ) : List ℕ := (grps B Rq HK LK).flatten

theorem mem_grp_iff {B Rq : ℕ} (hB : 0 < B) (LK : List ℕ) (hk lk : ℕ) :
    lk ∈ grp B Rq LK hk ↔ lk ∈ LK ∧ lk / B = hk % Rq := by
  unfold grp
  simp only [List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, ?_⟩
    rw [Nat.div_eq_iff hB]
    omega
  · rintro ⟨h1, h2⟩
    refine ⟨h1, ?_, ?_⟩
    · rw [← h2]; exact Nat.div_mul_le_self lk B
    · rw [← h2]; exact Nat.lt_div_mul_add hB

theorem mem_allK {B Rq : ℕ} (hB : 0 < B) (HK LK : List ℕ) (x : ℕ) :
    x ∈ allK B Rq HK LK ↔ ∃ hk ∈ HK, ∃ lk ∈ LK, lk / B = hk % Rq ∧ x = hk * B + lk % B := by
  unfold allK grps
  simp only [List.mem_flatten, List.mem_map]
  constructor
  · rintro ⟨_, ⟨hk, hhk, rfl⟩, hx⟩
    rw [List.mem_map] at hx
    obtain ⟨lk, hlk, rfl⟩ := hx
    rw [mem_grp_iff hB] at hlk
    exact ⟨hk, hhk, lk, hlk.1, hlk.2, rfl⟩
  · rintro ⟨hk, hhk, lk, hlk, he, rfl⟩
    exact ⟨_, ⟨hk, hhk, rfl⟩, List.mem_map.2 ⟨lk, (mem_grp_iff hB LK hk lk).2 ⟨hlk, he⟩, rfl⟩⟩

theorem allK_sorted {B Rq : ℕ} (hB : 0 < B) (HK LK : List ℕ) (hH : SSorted HK) (hL : SSorted LK) :
    SSorted (allK B Rq HK LK) := by
  unfold allK grps SSorted
  rw [List.pairwise_flatten]
  constructor
  · intro l hl
    simp only [List.mem_map] at hl
    obtain ⟨hk, _, rfl⟩ := hl
    rw [List.pairwise_map]
    have hs : (grp B Rq LK hk).Pairwise (· < ·) := hL.sublist List.filter_sublist
    refine hs.imp_of_mem fun {a c} ha hc hac => ?_
    rw [mem_grp_iff hB] at ha hc
    have hq : a / B = c / B := by rw [ha.2, hc.2]
    have e1 : a = B * (c / B) + a % B := by rw [← hq]; exact (Nat.div_add_mod a B).symm
    have e2 : c = B * (c / B) + c % B := (Nat.div_add_mod c B).symm
    omega
  · rw [List.pairwise_map]
    refine hH.imp fun {h1 h2} h12 => ?_
    intro x hx y hy
    simp only [List.mem_map] at hx hy
    obtain ⟨a, _, rfl⟩ := hx
    obtain ⟨c, _, rfl⟩ := hy
    have := Nat.mod_lt a hB
    have : (h1 + 1) * B ≤ h2 * B := Nat.mul_le_mul_right _ h12
    rw [Nat.succ_mul] at this
    omega

/-- Locating the `t`-th match key. -/
theorem allK_getElem {B Rq : ℕ} (HK LK : List ℕ) (hL : SSorted LK) (i t : ℕ) (hi : i < HK.length)
    (h1 : preLen (grps B Rq HK LK) i ≤ t)
    (h2 : t < preLen (grps B Rq HK LK) i + (grp B Rq LK HK[i]).length) :
    ∃ h : t < (allK B Rq HK LK).length, ∃ h' : (LK.filter (· < HK[i] % Rq * B)).length +
        (t - preLen (grps B Rq HK LK) i) < LK.length,
      (allK B Rq HK LK)[t] = HK[i] * B + LK[(LK.filter (· < HK[i] % Rq * B)).length +
        (t - preLen (grps B Rq HK LK) i)] % B := by
  have hlen : i < (grps B Rq HK LK).length := by simp [grps, hi]
  have hgi : (grps B Rq HK LK)[i] = (grp B Rq LK HK[i]).map fun lk => HK[i] * B + lk % B := by
    simp [grps]
  obtain ⟨h, he⟩ := flatten_getElem (grps B Rq HK LK) i t hlen h1 (by rw [hgi, List.length_map]; exact h2)
  obtain ⟨h', he'⟩ := hL.getElem_filter_interval LK (HK[i] % Rq * B) (HK[i] % Rq * B + B)
    (t - preLen (grps B Rq HK LK) i) (by unfold grp at h2; omega)
  refine ⟨h, h', ?_⟩
  unfold allK
  rw [he]
  simp only [hgi, List.getElem_map]
  congr 2

/-! ## Matches -/

variable {P : ℕ} [NeZero P] {q d s : ℕ}

section
variable (b φ : Co q d s → ZMod P) (ω : LI q d → Option (ZMod P)) (pt : Pat q d)

/-- A high entry. -/
def HiOK (h : ℕ) (r : Fin q → Fin (Rmax d)) : Prop :=
  h < Hc P (Bz s pt) ∧ ∀ j, (r j).val < Rz s pt j ∧ hiPass b φ ω pt j (r j) h

/-- A low entry. -/
def LoOK (r : Fin q → Fin (Rmax d)) (l : ℕ) : Prop :=
  l < Bz s pt ∧ ∀ j, (r j).val < Rz s pt j ∧ loPass b ω pt j (r j) l

/-- The key lists are correct. -/
structure KeysOK (HK LK : List ℕ) : Prop where
  hs : SSorted HK
  ls : SSorted LK
  hm : ∀ x, x ∈ HK ↔ ∃ h r, HiOK b φ ω pt h r ∧ x = h * Rmax d ^ q + rcode r
  lm : ∀ x, x ∈ LK ↔ ∃ r l, LoOK b ω pt r l ∧ x = rcode r * Bz s pt + l

end

theorem MP_iff (b φ : Co q d s → ZMod P) (ω : LI q d → Option (ZMod P)) (pt : Pat q d)
    (m : MC (P := P) (s := s) pt) :
    MP b φ ω pt m ↔ HiOK b φ ω pt m.2.1.val m.1 ∧ LoOK b ω pt m.1 m.2.2.val := by
  unfold MP HiOK LoOK
  constructor
  · intro h
    exact ⟨⟨m.2.1.isLt, fun j => ⟨(h j).1, (h j).2.1⟩⟩, ⟨m.2.2.isLt, fun j => ⟨(h j).1, (h j).2.2⟩⟩⟩
  · rintro ⟨⟨_, h1⟩, ⟨_, h2⟩⟩ j
    exact ⟨(h1 j).1, (h1 j).2, (h2 j).2⟩

theorem rcode_mod_eq (r : Fin q → Fin (Rmax d)) (h : ℕ) :
    (h * Rmax d ^ q + rcode r) % Rmax d ^ q = rcode r := by
  rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (rcode_lt r)]

theorem rcode_div_eq (r : Fin q → Fin (Rmax d)) (h : ℕ) :
    (h * Rmax d ^ q + rcode r) / Rmax d ^ q = h := by
  have hR : 0 < Rmax d ^ q := by unfold Rmax; positivity
  rw [Nat.add_comm, Nat.add_mul_div_right _ _ hR, Nat.div_eq_of_lt (rcode_lt r), zero_add]

theorem lk_div_eq (r : Fin q → Fin (Rmax d)) {B l : ℕ} (hl : l < B) : (rcode r * B + l) / B = rcode r := by
  have hB : 0 < B := by omega
  rw [Nat.add_comm, Nat.add_mul_div_right _ _ hB, Nat.div_eq_of_lt hl, zero_add]

theorem lk_mod_eq (r : Fin q → Fin (Rmax d)) {B l : ℕ} (hl : l < B) : (rcode r * B + l) % B = l := by
  rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hl]

/-- The match keys are exactly `allK`. -/
theorem mem_allK_iff (b φ : Co q d s → ZMod P) (ω : LI q d → Option (ZMod P)) (pt : Pat q d)
    (HK LK : List ℕ) (hK : KeysOK b φ ω pt HK LK) (x : ℕ) :
    x ∈ allK (Bz s pt) (Rmax d ^ q) HK LK ↔ ∃ m : Mt b φ ω pt, ordM pt m.1 = x := by
  have hB := Bz_pos (s := s) pt
  rw [mem_allK hB]
  constructor
  · rintro ⟨hk, hhk, lk, hlk, he, rfl⟩
    obtain ⟨h, r, hh, rfl⟩ := (hK.hm _).1 hhk
    obtain ⟨r', l, hl, rfl⟩ := (hK.lm _).1 hlk
    rw [lk_div_eq r' hl.1, rcode_mod_eq] at he
    have hr : r' = r := rcode_inj he
    subst hr
    refine ⟨⟨(r', ⟨h, hh.1⟩, ⟨l, hl.1⟩), (MP_iff b φ ω pt _).2 ⟨hh, hl⟩⟩, ?_⟩
    simp only [ordM]
    rw [lk_mod_eq r' hl.1]
  · rintro ⟨⟨m, hm⟩, rfl⟩
    rw [MP_iff] at hm
    refine ⟨m.2.1.val * Rmax d ^ q + rcode m.1, (hK.hm _).2 ⟨_, _, hm.1, rfl⟩,
      rcode m.1 * Bz s pt + m.2.2.val, (hK.lm _).2 ⟨_, _, hm.2, rfl⟩, ?_, ?_⟩
    · rw [lk_div_eq _ m.2.2.isLt, rcode_mod_eq]
    · simp only [ordM]; rw [lk_mod_eq _ m.2.2.isLt]

open Classical in
theorem allK_toFinset (b φ : Co q d s → ZMod P) (ω : LI q d → Option (ZMod P)) (pt : Pat q d)
    (HK LK : List ℕ) (hK : KeysOK b φ ω pt HK LK) :
    (allK (Bz s pt) (Rmax d ^ q) HK LK).toFinset = univ.image fun m : Mt b φ ω pt => ordM pt m.1 := by
  ext x
  rw [List.mem_toFinset, mem_allK_iff b φ ω pt HK LK hK]
  simp

theorem ordM_mt_inj (b φ : Co q d s → ZMod P) (ω : LI q d → Option (ZMod P)) (pt : Pat q d) :
    Function.Injective fun m : Mt b φ ω pt => ordM pt m.1 :=
  fun a b h => Subtype.ext (ordM_inj pt h)

/-- The number of matches is the length of `allK`. -/
theorem length_allK (b φ : Co q d s → ZMod P) (ω : LI q d → Option (ZMod P)) (pt : Pat q d)
    (HK LK : List ℕ) (hK : KeysOK b φ ω pt HK LK) :
    (allK (Bz s pt) (Rmax d ^ q) HK LK).length = Mc b φ ω pt := by
  classical
  have hs := allK_sorted (Rq := Rmax d ^ q) (Bz_pos (s := s) pt) HK LK hK.hs hK.ls
  have hnd : (allK (Bz s pt) (Rmax d ^ q) HK LK).Nodup := hs.imp (fun h => Nat.ne_of_lt h)
  rw [← List.toFinset_card_of_nodup hnd, allK_toFinset b φ ω pt HK LK hK,
    card_image_of_injective _ (ordM_mt_inj b φ ω pt), card_univ]
  rfl

/-- The match of rank `t` has key `allK[t]`. -/
theorem enM_symm_ordM (b φ : Co q d s → ZMod P) (ω : LI q d → Option (ZMod P)) (pt : Pat q d)
    (HK LK : List ℕ) (hK : KeysOK b φ ω pt HK LK) (t : ℕ) (ht : t < Mc b φ ω pt) :
    ordM pt ((enM b φ ω pt).symm ⟨t, ht⟩).1 =
      (allK (Bz s pt) (Rmax d ^ q) HK LK)[t]'(by rw [length_allK b φ ω pt HK LK hK]; exact ht) := by
  classical
  have hs := allK_sorted (Rq := Rmax d ^ q) (Bz_pos (s := s) pt) HK LK hK.hs hK.ls
  have htl : t < (allK (Bz s pt) (Rmax d ^ q) HK LK).length := by rw [length_allK b φ ω pt HK LK hK]; exact ht
  set x := (allK (Bz s pt) (Rmax d ^ q) HK LK)[t]
  obtain ⟨m0, hm0⟩ := (mem_allK_iff b φ ω pt HK LK hK x).1 (List.getElem_mem htl)
  suffices hm : (enM b φ ω pt) m0 = ⟨t, ht⟩ by
    rw [← hm, Equiv.symm_apply_apply]; exact hm0
  apply Fin.ext
  have hv : ((enM b φ ω pt) m0).val = rk (fun m : Mt b φ ω pt => ordM pt m.1) m0 := rfl
  rw [hv]
  show rk _ m0 = t
  unfold rk
  have := card_filter_lt_getElem _ hs t htl
  rw [allK_toFinset b φ ω pt HK LK hK, Finset.filter_image, card_image_of_injective _ (ordM_mt_inj b φ ω pt)] at this
  rw [← this]
  congr 1
  ext m
  simp [hm0, x]

end SS.Fast.Det

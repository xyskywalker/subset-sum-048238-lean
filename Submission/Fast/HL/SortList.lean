import Submission.Fast.HL.Int

/-!
# The list model of bottom-up merge sort

`segE l a e` is the slice `l[a, e)`. One pass of width `W` merges the slices `[2Wk, 2Wk + W)` and
`[2Wk + W, 2Wk + 2W)` (clamped at `N`) for each pair `k < npr W N`. `RS W l`: every slice `[Wk, Wk + W)` is
sorted. A pass keeps the multiset and turns `RS W` into `RS (2W)`. `ddL` drops repeats of a sorted list.
-/

namespace SS.Fast.Impl.HL.SortM

def leB (x y : ℕ) : Bool := decide (x ≤ y)
def mrg (a b : List ℕ) : List ℕ := List.merge a b leB
def segE (l : List ℕ) (a e : ℕ) : List ℕ := (l.drop a).take (e - a)
def npr (W N : ℕ) : ℕ := (N + 2 * W - 1) / (2 * W)
def oo (W k : ℕ) : ℕ := 2 * W * k
def e1 (W N k : ℕ) : ℕ := min (oo W k + W) N
def e2 (W N k : ℕ) : ℕ := min (oo W k + 2 * W) N
def G (W : ℕ) (l : List ℕ) (k : ℕ) : List ℕ :=
  mrg (segE l (oo W k) (e1 W l.length k)) (segE l (e1 W l.length k) (e2 W l.length k))
def FF (W : ℕ) (l : List ℕ) (m : ℕ) : List ℕ := (List.range m).flatMap (G W l)
def passL (W : ℕ) (l : List ℕ) : List ℕ := FF W l (npr W l.length)
def RS (W : ℕ) (l : List ℕ) : Prop := ∀ k, (segE l (W * k) (W * k + W)).Pairwise (· ≤ ·)

theorem FF_succ (W : ℕ) (l : List ℕ) (m : ℕ) : FF W l (m + 1) = FF W l m ++ G W l m := by
  simp [FF, List.range_succ, List.flatMap_append]

theorem take_segE (l : List ℕ) (a e : ℕ) (h : a ≤ e) : l.take a ++ segE l a e = l.take e := by
  unfold segE
  rw [← List.take_add]; congr 1; omega

theorem length_segE (l : List ℕ) (a e : ℕ) : (segE l a e).length = min (e - a) (l.length - a) := by
  simp [segE]

theorem segE_append (l : List ℕ) (a b c : ℕ) (hab : a ≤ b) (hbc : b ≤ c) :
    segE l a b ++ segE l b c = segE l a c := by
  apply List.append_cancel_left (as := l.take a)
  rw [← List.append_assoc, take_segE _ _ _ hab, take_segE _ _ _ hbc, take_segE _ _ _ (by omega)]

theorem segE_perm (l : List ℕ) (W k : ℕ) :
    (G W l k).Perm (segE l (oo W k) (e2 W l.length k)) := by
  unfold G mrg
  refine (List.merge_perm_append _).trans ?_
  by_cases ho : oo W k ≤ l.length
  · rw [segE_append _ _ _ _ (by unfold e1; omega) (by unfold e1 e2; omega)]
  · have h1 : segE l (oo W k) (e1 W l.length k) = [] := by
      unfold segE; rw [List.drop_eq_nil_of_le (by omega)]; simp
    have h2 : segE l (e1 W l.length k) (e2 W l.length k) = [] := by
      unfold segE; rw [List.take_eq_nil_iff]; left; unfold e1 e2; omega
    have h3 : segE l (oo W k) (e2 W l.length k) = [] := by
      unfold segE; rw [List.drop_eq_nil_of_le (by omega)]; simp
    rw [h1, h2, h3]; simp

/-- Facts on the number of pairs. -/
theorem npr_mul_le (W N : ℕ) (hW : 0 < W) : npr W N * (2 * W) ≤ N + 2 * W - 1 := Nat.div_mul_le_self _ _

theorem lt_npr_mul (W N : ℕ) (hW : 0 < W) : N + 2 * W - 1 < npr W N * (2 * W) + 2 * W :=
  Nat.lt_div_mul_add (by omega)

theorem oo_lt (W N k : ℕ) (hW : 0 < W) (hk : k < npr W N) : oo W k < N := by
  have h := npr_mul_le W N hW
  have : (k + 1) * (2 * W) ≤ npr W N * (2 * W) := Nat.mul_le_mul_right _ hk
  have e : (k + 1) * (2 * W) = 2 * W * k + 2 * W := by ring
  unfold oo; omega

theorem le_npr (W N : ℕ) (hW : 0 < W) : N ≤ oo W (npr W N) := by
  have := lt_npr_mul W N hW
  have e : npr W N * (2 * W) = 2 * W * npr W N := by ring
  unfold oo; omega

theorem length_G (W : ℕ) (l : List ℕ) (k : ℕ) (hW : 0 < W) (hk : oo W k < l.length) :
    (G W l k).length = e2 W l.length k - oo W k := by
  rw [(segE_perm l W k).length_eq, length_segE]; unfold e2; omega

theorem length_FF (W : ℕ) (l : List ℕ) (hW : 0 < W) :
    ∀ m, m ≤ npr W l.length → (FF W l m).length = min (oo W m) l.length
  | 0, _ => by simp [FF, oo]
  | m + 1, hm => by
    rw [FF_succ, List.length_append, length_FF W l hW m (by omega),
      length_G W l m hW (oo_lt W l.length m hW (by omega))]
    have := oo_lt W l.length m hW (by omega)
    unfold e2 oo at *; rw [Nat.mul_succ]; omega

theorem FF_perm (W : ℕ) (l : List ℕ) : ∀ m, (FF W l m).Perm (l.take (oo W m))
  | 0 => by simp [FF, oo]
  | m + 1 => by
    rw [FF_succ]
    refine ((FF_perm W l m).append (segE_perm l W m)).trans ?_
    by_cases ho : oo W m ≤ l.length
    · rw [take_segE _ _ _ (by unfold e2; omega)]
      unfold e2 oo; rw [Nat.mul_succ]
      by_cases h : 2 * W * m + 2 * W ≤ l.length
      · rw [min_eq_left h]
      · rw [min_eq_right (by omega), List.take_of_length_le (le_refl _),
          List.take_of_length_le (by omega)]
    · have h3 : segE l (oo W m) (e2 W l.length m) = [] := by
        unfold segE; rw [List.drop_eq_nil_of_le (by omega)]; simp
      rw [h3, List.append_nil, List.take_of_length_le (by omega), List.take_of_length_le]
      unfold oo at *; rw [Nat.mul_succ]; omega

theorem passL_perm (W : ℕ) (l : List ℕ) (hW : 0 < W) : (passL W l).Perm l := by
  unfold passL
  refine (FF_perm W l _).trans ?_
  rw [List.take_of_length_le (le_npr W _ hW)]

theorem length_passL (W : ℕ) (l : List ℕ) (hW : 0 < W) : (passL W l).length = l.length :=
  (passL_perm W l hW).length_eq

theorem FF_prefix (W : ℕ) (l : List ℕ) (m : ℕ) : ∀ m', m ≤ m' → FF W l m <+: FF W l m'
  | 0, h => by
    have : m = 0 := by omega
    subst this; exact List.prefix_refl _
  | m' + 1, h => by
    rcases Nat.lt_or_ge m (m' + 1) with h' | h'
    · rw [FF_succ]; exact (FF_prefix W l m m' (by omega)).trans (List.prefix_append _ _)
    · have : m = m' + 1 := by omega
      subst this; exact List.prefix_refl _

/-- Entries of a pass. -/
theorem getElem_passL (W : ℕ) (l : List ℕ) (hW : 0 < W) (k : ℕ) (hk : k < npr W l.length) (t : ℕ)
    (ht : t < (G W l k).length) (h : oo W k + t < (passL W l).length) :
    (passL W l)[oo W k + t] = (G W l k)[t] := by
  have hp := FF_prefix W l (k + 1) (npr W l.length) hk
  have hl := length_FF W l hW k (by omega)
  have hlo := oo_lt W _ k hW hk
  have hlk : (FF W l k).length = oo W k := by rw [hl]; omega
  have hi : oo W k + t < (FF W l (k + 1)).length := by
    rw [FF_succ, List.length_append]; omega
  unfold passL at h ⊢
  rw [← hp.getElem hi]
  simp only [FF_succ]
  rw [List.getElem_append_right (by omega)]
  congr 1; omega

theorem segE_sublist (l : List ℕ) (a a' e e' : ℕ) (ha : a ≤ a') (he : e' ≤ e) :
    (segE l a' e').Sublist (segE l a e) := by
  unfold segE
  by_cases hae : a' ≤ e'
  · have h1 : l.drop a' = (l.drop a).drop (a' - a) := by rw [List.drop_drop]; congr 1; omega
    rw [h1]
    have h2 : (l.drop a).take ((a' - a) + (e' - a')) =
        (l.drop a).take (a' - a) ++ ((l.drop a).drop (a' - a)).take (e' - a') := List.take_add
    have h3 : (((l.drop a).drop (a' - a)).take (e' - a')).Sublist ((l.drop a).take ((a' - a) + (e' - a'))) := by
      rw [h2]; exact List.sublist_append_right _ _
    exact h3.trans (List.take_sublist_take_left (by omega))
  · rw [show e' - a' = 0 by omega]; simp

theorem pw_leB : ∀ l : List ℕ, l.Pairwise (fun x y => leB x y = true) ↔ l.Pairwise (· ≤ ·) := by
  intro l; simp [leB]

theorem RS_pass (W : ℕ) (l : List ℕ) (hW : 0 < W) (h : RS W l) : RS (2 * W) (passL W l) := by
  intro k
  by_cases hk : k < npr W l.length
  · have hlen := length_passL W l hW
    have hlo := oo_lt W _ k hW hk
    have hG : segE (passL W l) (2 * W * k) (2 * W * k + 2 * W) = G W l k := by
      apply List.ext_getElem
      · rw [length_segE, length_G W l k hW hlo, hlen]; unfold e2 oo; omega
      · intro t h1 h2
        simp only [segE, List.getElem_take, List.getElem_drop]
        exact getElem_passL W l hW k hk t h2 _
    rw [hG]
    unfold G mrg
    rw [← pw_leB]
    refine List.pairwise_merge (fun a b c h1 h2 => by simp [leB] at *; omega)
      (fun a b => by simp [leB]; omega) _ _ ?_ ?_
    · rw [pw_leB]
      have := h (2 * k)
      have e : W * (2 * k) = oo W k := by unfold oo; ring
      refine this.sublist (segE_sublist _ _ _ _ _ (by omega) ?_)
      unfold e1; omega
    · rw [pw_leB]
      by_cases hN : oo W k + W ≤ l.length
      · have := h (2 * k + 1)
        have e : W * (2 * k + 1) = oo W k + W := by unfold oo; ring
        refine this.sublist (segE_sublist _ _ _ _ _ (by unfold e1; omega) ?_)
        unfold e2; omega
      · have : segE l (e1 W l.length k) (e2 W l.length k) = [] := by
          unfold segE e1 e2; rw [List.drop_eq_nil_of_le (by omega)]; simp
        rw [this]; exact List.Pairwise.nil
  · have : segE (passL W l) (2 * W * k) (2 * W * k + 2 * W) = [] := by
      unfold segE
      rw [List.drop_eq_nil_of_le]; · simp
      rw [length_passL W l hW]
      have := le_npr W l.length hW
      have : oo W (npr W l.length) ≤ oo W k := by unfold oo; exact Nat.mul_le_mul_left _ (by omega)
      unfold oo at *; omega
    rw [this]; exact List.Pairwise.nil

theorem RS_one (l : List ℕ) : RS 1 l := by
  intro k
  unfold segE
  rw [show 1 * k + 1 - 1 * k = 1 by omega]
  rcases h : (l.drop (1 * k)) with _ | ⟨x, r⟩ <;> simp

theorem RS_sorted (W : ℕ) (l : List ℕ) (h : RS W l) (hW : l.length ≤ W) : l.Pairwise (· ≤ ·) := by
  have := h 0
  simp only [mul_zero, zero_add, segE, List.drop_zero, Nat.sub_zero] at this
  rwa [List.take_of_length_le hW] at this

/-! ## Dropping repeats of a sorted list -/

def ddStep (acc : List ℕ) (x : ℕ) : List ℕ := if acc.getLast? = some x then acc else acc ++ [x]

def ddL (l : List ℕ) : List ℕ := l.foldl ddStep []

theorem dd_mem : ∀ (l acc : List ℕ) (x : ℕ), x ∈ l.foldl ddStep acc ↔ x ∈ acc ∨ x ∈ l
  | [], acc, x => by simp
  | y :: l, acc, x => by
    rw [List.foldl_cons, dd_mem l (ddStep acc y) x]
    unfold ddStep
    split_ifs with h
    · have : y ∈ acc := List.mem_of_getLast? h
      simp only [List.mem_cons]; constructor
      · rintro (h1 | h1) <;> simp [h1]
      · rintro (h1 | rfl | h1)
        · exact Or.inl h1
        · exact Or.inl this
        · exact Or.inr h1
    · simp only [List.mem_append, List.mem_singleton, List.mem_cons]; tauto

/-- Sorted `l`, accumulator strictly sorted with every entry `≤` the next of `l`. -/
theorem dd_sorted : ∀ (l acc : List ℕ), l.Pairwise (· ≤ ·) → acc.Pairwise (· < ·) →
    (∀ a ∈ acc, ∀ x ∈ l, a ≤ x) → (l.foldl ddStep acc).Pairwise (· < ·)
  | [], acc, _, ha, _ => ha
  | y :: l, acc, hl, ha, hle => by
    rw [List.foldl_cons]
    rw [List.pairwise_cons] at hl
    apply dd_sorted l _ hl.2
    · unfold ddStep
      split_ifs with h
      · exact ha
      · rw [List.pairwise_append]
        refine ⟨ha, List.pairwise_singleton _ _, ?_⟩
        intro a haa b hb
        rw [List.mem_singleton] at hb; subst hb
        have h1 := hle a haa b (List.mem_cons_self ..)
        rcases Nat.lt_or_ge a b with h2 | h2
        · exact h2
        · exfalso
          have hab : a = b := by omega
          subst hab
          -- `a` is in acc and `≤` everything; the last of acc is `≥ a` and `≤ a`
          obtain ⟨z, hz⟩ : ∃ z, acc.getLast? = some z := by
            cases hc : acc.getLast? with
            | none => rw [List.getLast?_eq_none_iff] at hc; subst hc; simp at haa
            | some z => exact ⟨z, rfl⟩
          have hzm : z ∈ acc := List.mem_of_getLast? hz
          have hz1 := hle z hzm a (List.mem_cons_self ..)
          have hz2 : a ≤ z := by
            obtain ⟨ys, hys⟩ := List.getLast?_eq_some_iff.1 hz
            rw [hys, List.mem_append, List.mem_singleton] at haa
            rcases haa with h3 | h3
            · rw [hys, List.pairwise_append] at ha
              exact le_of_lt (ha.2.2 a h3 z (List.mem_singleton_self _))
            · omega
          exact h (by rw [hz]; congr 1; omega)
    · intro a haa x hx
      unfold ddStep at haa
      split_ifs at haa with h
      · exact hle a haa x (List.mem_cons_of_mem _ hx)
      · rw [List.mem_append, List.mem_singleton] at haa
        rcases haa with h1 | rfl
        · exact hle a h1 x (List.mem_cons_of_mem _ hx)
        · exact hl.1 x hx

theorem ddL_mem (l : List ℕ) (x : ℕ) : x ∈ ddL l ↔ x ∈ l := by
  unfold ddL; rw [dd_mem]; simp

theorem ddL_sorted (l : List ℕ) (h : l.Pairwise (· ≤ ·)) : (ddL l).Pairwise (· < ·) :=
  dd_sorted l [] h List.Pairwise.nil (by simp)

end SS.Fast.Impl.HL.SortM

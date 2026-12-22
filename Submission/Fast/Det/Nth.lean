import Mathlib.Data.List.Sort
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Group.List.Basic

/-!
# Indexing into sorted lists and flattened lists

Generic facts used to locate the `t`-th match: the `t`-th entry of a strictly sorted list has exactly `t`
smaller entries; the `t`-th entry of a flattened list is found through prefix sums of lengths; and the entries of
a strictly sorted list lying in an interval form a contiguous block.
-/

namespace SS.Fast.Det

open List

/-- Strictly increasing list. -/
abbrev SSorted (L : List ℕ) : Prop := L.Pairwise (· < ·)

theorem SSorted.lt_iff {L : List ℕ} (hL : SSorted L) {i j : ℕ} (hi : i < L.length) (hj : j < L.length) :
    L[i] < L[j] ↔ i < j := by
  unfold SSorted at hL
  rw [List.pairwise_iff_getElem] at hL
  constructor
  · intro h
    by_contra hc
    rcases Nat.lt_or_eq_of_le (not_lt.mp hc) with h' | h'
    · have := hL j i hj hi h'; omega
    · subst h'; omega
  · intro h; exact hL i j hi hj h

/-- The `t`-th entry of a strictly sorted list has `t` smaller entries. -/
theorem card_filter_lt_getElem (L : List ℕ) (hL : SSorted L) (t : ℕ) (ht : t < L.length) :
    (L.toFinset.filter (· < L[t])).card = t := by
  have hnd : (L.take t).Nodup := (hL.sublist (List.take_sublist _ _)).imp (fun h => Nat.ne_of_lt h)
  have : L.toFinset.filter (· < L[t]) = (L.take t).toFinset := by
    ext y
    simp only [Finset.mem_filter, List.mem_toFinset]
    constructor
    · rintro ⟨hy, hlt⟩
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hy
      have := (hL.lt_iff hi ht).mp hlt
      rw [List.mem_iff_getElem]
      exact ⟨i, by simp; omega, by simp⟩
    · intro hy
      rw [List.mem_iff_getElem] at hy
      obtain ⟨i, hi, rfl⟩ := hy
      simp only [List.length_take] at hi
      rw [List.getElem_take]
      exact ⟨List.getElem_mem _, (hL.lt_iff _ ht).mpr (by omega)⟩
  rw [this, List.toFinset_card_of_nodup hnd, List.length_take]; omega

/-! ## Flattened lists -/

/-- Prefix sum of the lengths of the first `i` lists. -/
def preLen {α : Type*} (L : List (List α)) (i : ℕ) : ℕ := ((L.take i).map List.length).sum

theorem preLen_zero {α : Type*} (L : List (List α)) : preLen L 0 = 0 := by simp [preLen]

theorem preLen_succ {α : Type*} (L : List (List α)) (i : ℕ) (hi : i < L.length) :
    preLen L (i + 1) = preLen L i + L[i].length := by
  simp only [preLen]
  rw [List.take_succ, List.map_append, List.sum_append, List.getElem?_eq_getElem hi]
  simp

theorem preLen_cons_succ {α : Type*} (a : List α) (L : List (List α)) (i : ℕ) :
    preLen (a :: L) (i + 1) = a.length + preLen L i := by
  simp [preLen]

theorem preLen_length {α : Type*} (L : List (List α)) : preLen L L.length = L.flatten.length := by
  simp [preLen, List.length_flatten]

theorem preLen_mono {α : Type*} (L : List (List α)) {i j : ℕ} (h : i ≤ j) : preLen L i ≤ preLen L j := by
  induction L generalizing i j with
  | nil => simp [preLen]
  | cons a L ih =>
    cases i with
    | zero => simp [preLen_zero]
    | succ i =>
      cases j with
      | zero => omega
      | succ j => rw [preLen_cons_succ, preLen_cons_succ]; have := ih (i := i) (j := j) (by omega); omega

/-- The `t`-th entry of a flattened list, located by prefix sums. -/
theorem flatten_getElem {α : Type*} (L : List (List α)) (i t : ℕ) (hi : i < L.length)
    (h1 : preLen L i ≤ t) (h2 : t < preLen L i + L[i].length) :
    ∃ h : t < L.flatten.length, L.flatten[t] = L[i][t - preLen L i]'(by omega) := by
  induction L generalizing i t with
  | nil => simp at hi
  | cons a L ih =>
    cases i with
    | zero =>
      simp only [preLen_zero, zero_add, List.getElem_cons_zero] at h2 ⊢
      refine ⟨by simp; omega, ?_⟩
      simp only [List.flatten_cons, Nat.sub_zero]
      rw [List.getElem_append_left h2]
    | succ i =>
      have hi' : i < L.length := by simpa using hi
      have hg : (a :: L)[i + 1] = L[i] := rfl
      have h1' : a.length + preLen L i ≤ t := by rw [← preLen_cons_succ]; exact h1
      have h2' : t < a.length + preLen L i + L[i].length := by rw [← preLen_cons_succ, ← hg]; exact h2
      obtain ⟨h, he⟩ := ih i (t - a.length) hi' (by omega) (by omega)
      refine ⟨by simp only [List.flatten_cons, List.length_append]; omega, ?_⟩
      simp only [List.flatten_cons]
      rw [List.getElem_append_right (by omega)]
      simp only [he, hg, preLen_cons_succ]
      congr 1; omega

/-- Among prefix sums, the block containing `t` exists. -/
theorem exists_block {α : Type*} (L : List (List α)) (t : ℕ) (ht : t < L.flatten.length) :
    ∃ i, ∃ hi : i < L.length, preLen L i ≤ t ∧ t < preLen L i + L[i].length := by
  induction L generalizing t with
  | nil => simp at ht
  | cons a L ih =>
    by_cases h : t < a.length
    · exact ⟨0, by simp, by simp [preLen_zero], by simpa [preLen_zero] using h⟩
    · simp only [List.flatten_cons, List.length_append] at ht
      obtain ⟨i, hi, h1, h2⟩ := ih (t - a.length) (by omega)
      refine ⟨i + 1, by simpa using hi, ?_, ?_⟩
      · rw [preLen_cons_succ]; omega
      · rw [preLen_cons_succ]; simp only [List.getElem_cons_succ]; omega

/-! ## Interval blocks of a sorted list -/

theorem SSorted.filter_lt_prefix (L : List ℕ) (hL : SSorted L) (b : ℕ) : L.filter (· < b) <+: L := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    have hxs : SSorted xs := hL.of_cons
    by_cases hx : x < b
    · rw [List.filter_cons_of_pos (by simpa using hx)]
      exact List.cons_prefix_cons.2 ⟨rfl, ih hxs⟩
    · have : xs.filter (· < b) = [] := by
        rw [List.filter_eq_nil_iff]
        intro y hy
        have := List.rel_of_pairwise_cons hL hy
        simp; omega
      rw [List.filter_cons_of_neg (by simpa using hx), this]
      exact List.nil_prefix

/-- Entries in `[a, b)` of a strictly sorted list. -/
theorem SSorted.filter_interval (L : List ℕ) (hL : SSorted L) (a b : ℕ) :
    L.filter (fun x => decide (a ≤ x ∧ x < b)) = (L.drop (L.filter (· < a)).length).filter (· < b) := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    have hxs : SSorted xs := hL.of_cons
    by_cases hx : x < a
    · rw [List.filter_cons_of_neg (by simp; omega), List.filter_cons_of_pos (by simpa using hx),
        List.length_cons, List.drop_succ_cons, ih hxs]
    · have hall : ∀ y ∈ x :: xs, a ≤ y := by
        intro y hy
        rcases List.mem_cons.mp hy with rfl | hy
        · omega
        · have := List.rel_of_pairwise_cons hL hy; omega
      have h0 : (x :: xs).filter (· < a) = [] := by
        rw [List.filter_eq_nil_iff]; intro y hy; have := hall y hy; simp; omega
      rw [h0, List.length_nil, List.drop_zero]
      apply List.filter_congr
      intro y hy; have := hall y hy; simp; omega

theorem SSorted.drop (L : List ℕ) (hL : SSorted L) (k : ℕ) : SSorted (L.drop k) :=
  hL.sublist (List.drop_sublist _ _)

/-- The `o`-th entry in `[a, b)` of a strictly sorted list. -/
theorem SSorted.getElem_filter_interval (L : List ℕ) (hL : SSorted L) (a b o : ℕ)
    (ho : o < (L.filter (fun x => decide (a ≤ x ∧ x < b))).length) :
    ∃ h : (L.filter (· < a)).length + o < L.length,
      (L.filter (fun x => decide (a ≤ x ∧ x < b)))[o] = L[(L.filter (· < a)).length + o] := by
  have he := hL.filter_interval L a b
  have hp := (hL.drop _ (L.filter (· < a)).length).filter_lt_prefix _ b
  have ho' : o < ((L.drop (L.filter (· < a)).length).filter (· < b)).length := by rw [← he]; exact ho
  have hlen := hp.length_le
  simp only [List.length_drop] at hlen
  refine ⟨by omega, ?_⟩
  have e1 : (L.filter (fun x => decide (a ≤ x ∧ x < b)))[o] =
      ((L.drop (L.filter (· < a)).length).filter (· < b))[o]'ho' := by
    simp only [he]
  rw [e1, hp.getElem, List.getElem_drop]

end SS.Fast.Det

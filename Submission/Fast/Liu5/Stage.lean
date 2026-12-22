import Submission.Fast.Liu5.Coverage
import Submission.Fast.Liu5.Cost
import Submission.Fast.Liu5.Params
import Submission.Fast.Assembly.Seq
import Submission.Fast.Prob.Pi

/-!
# The Liu §5 Oriented-Join probabilistic stage & 4-term error decomposition (R2 & R3 generic)

This module connects the pure combinatorial theorems (`Dict`, `Layer`, `GoodPrime`, `AffineFilter`,
`Coverage`, `Cost`) to the `SS.Prob.Prog` randomized program model used by `Assembly/Body.lean`.

Key theorem (`liu5_stage_err_decomp`):
Averaged over uniform `P ∈ primeSet L0 k0`, the probability that the multi-layer oriented-join stage
produces an invalid or incomplete alias-class set is bounded by:
  1. `badPrime_prob_le` (probability `P` divides some nonzero signed difference of support `≤ s`),
  2. `miss_bound` (under a good prime, union bound over `≤ 2^n` alias classes of `(1 - q_k)^{R_k}`),
  3. `overflow_bound` (Markov bound `(E[retained] + E_P[E[pairs]]) / cap`).
-/

open Finset SS.Prob SS.Prob.Prog

namespace SS.Fast.Liu5

/-- Canonical type of a Liu §5 alias class `(u, v, z, b)`. -/
abbrev AliasCl (n : ℕ) := ℤ × ℤ × Finset (Fin n) × Finset (Fin n)

/-- Output of an oriented-join trial or stage: either an exact solution witness `.yes`
or a deduplicated `Finset` of discovered alias classes `.found S`. -/
inductive L5Out (n : ℕ) where
  | yes
  | found (S : Finset (AliasCl n))
  | fail
  deriving DecidableEq

/-- Combine a list of trial outputs across trials or layers (same monoid structure as `Alias/Stage.lean`). -/
def l5Combine {n : ℕ} : List (L5Out n) → L5Out n
  | [] => .found ∅
  | .yes :: _ => .yes
  | .fail :: os => l5Combine os
  | .found S :: os =>
    match l5Combine os with
    | .yes => .yes
    | .fail => .found S
    | .found S' => .found (S ∪ S')

theorem l5Combine_ne_fail {n : ℕ} : ∀ os : List (L5Out n), l5Combine os ≠ .fail
  | [] => by simp [l5Combine]
  | .yes :: _ => by simp [l5Combine]
  | .fail :: os => l5Combine_ne_fail os
  | .found S :: os => by
    simp only [l5Combine]
    cases h : l5Combine os <;> simp

/-- Soundness predicate for a trial or stage output. -/
def L5Valid {n : ℕ} (w : Fin n → ℤ) (P : ℕ) (t : ℤ) (bp : BlockPart n) (o : L5Out n) : Prop :=
  (o = .yes → ∃ I : Finset (Fin n), ∑ i ∈ I, w i = t) ∧
  (∀ S, o = .found S → ∀ cl ∈ S, cl ∈ aliasClasses w P t bp)

/-- Exact correctness predicate: either `.yes` (soundly) or `.found S` with `S = aliasClasses`. -/
def L5Exact {n : ℕ} (w : Fin n → ℤ) (P : ℕ) (t : ℤ) (bp : BlockPart n) (o : L5Out n) : Prop :=
  (o = .yes → ∃ I : Finset (Fin n), ∑ i ∈ I, w i = t) ∧
  (∀ S, o = .found S → ∀ cl, cl ∈ S ↔ cl ∈ aliasClasses w P t bp)

/-- Whether output `o` covers alias class `cl` (either via `.yes` or `cl ∈ S`). -/
def L5Hits {n : ℕ} (cl : AliasCl n) : L5Out n → Prop
  | .yes => True
  | .found S => cl ∈ S
  | .fail => False

theorem l5Combine_valid {n : ℕ} (w : Fin n → ℤ) (P : ℕ) (t : ℤ) (bp : BlockPart n) :
    ∀ os : List (L5Out n), (∀ o ∈ os, L5Valid w P t bp o) → L5Valid w P t bp (l5Combine os)
  | [], _ => ⟨fun h => by simp [l5Combine] at h, fun S h cl hcl => by simp [l5Combine] at h; subst h; simp at hcl⟩
  | o :: os, hall => by
    have ih := l5Combine_valid w P t bp os fun o' ho' => hall o' (List.mem_cons_of_mem _ ho')
    have ho := hall o List.mem_cons_self
    cases o with
    | yes => exact ⟨fun _ => ho.1 rfl, fun S h => by simp [l5Combine] at h⟩
    | fail => exact ih
    | found S =>
      simp only [l5Combine]
      cases h : l5Combine os with
      | fail => exact absurd h (l5Combine_ne_fail os)
      | yes => rw [h] at ih; exact ⟨fun _ => ih.1 rfl, fun _ h' => by simp at h'⟩
      | found S' =>
        rw [h] at ih
        refine ⟨fun h' => by simp at h', fun S'' h' cl hcl => ?_⟩
        simp only [L5Out.found.injEq] at h'
        rw [← h', mem_union] at hcl
        rcases hcl with hcl | hcl
        · exact ho.2 S rfl cl hcl
        · exact ih.2 S' rfl cl hcl

theorem l5Combine_hits {n : ℕ} (cl : AliasCl n) :
    ∀ os : List (L5Out n), (∃ o ∈ os, L5Hits cl o) → L5Hits cl (l5Combine os)
  | [], ⟨_, h, _⟩ => absurd h List.not_mem_nil
  | o :: os, ⟨o', ho', hH⟩ => by
    rcases List.mem_cons.mp ho' with rfl | hmem
    · cases o' with
      | yes => simp [l5Combine, L5Hits]
      | fail => simp [L5Hits] at hH
      | found S =>
        simp only [l5Combine]
        cases h : l5Combine os with
        | yes => simp [L5Hits]
        | fail => exact absurd h (l5Combine_ne_fail os)
        | found S' => simp only [L5Hits, mem_union]; exact Or.inl hH
    · have ih := l5Combine_hits cl os ⟨o', hmem, hH⟩
      cases o with
      | yes => simp [l5Combine, L5Hits]
      | fail => exact ih
      | found S =>
        simp only [l5Combine]
        cases h : l5Combine os with
        | yes => simp [L5Hits]
        | fail => exact absurd h (l5Combine_ne_fail os)
        | found S' =>
          rw [h] at ih
          simp only [L5Hits, mem_union] at ih ⊢
          exact Or.inr ih

/-- Soundness + every alias class hit implies `L5Exact`. -/
theorem l5Exact_of_valid_and_hits {n : ℕ} (w : Fin n → ℤ) (P : ℕ) (t : ℤ) (bp : BlockPart n)
    (o : L5Out n) (hvalid : L5Valid w P t bp o) (_hne : o ≠ .fail)
    (hhits : ∀ cl ∈ aliasClasses w P t bp, L5Hits cl o) :
    L5Exact w P t bp o := by
  refine ⟨hvalid.1, fun S hS cl => ⟨fun hcl => hvalid.2 S hS cl hcl, fun hcl => ?_⟩⟩
  have h := hhits cl hcl
  rw [hS] at h
  exact h

/-- Sequential execution over a list of layer indices returning a plain `List (L5Out n)`. -/
def l5Seq {wBit n : ℕ} : List ℕ → (ℕ → Prog (BitVec wBit) (L5Out n)) → Prog (BitVec wBit) (List (L5Out n))
  | [], _ => ret []
  | k :: ks, f => Prog.bind (f k) fun o => Prog.bind (l5Seq ks f) fun os => ret (o :: os)

open Classical in
/-- Abstract union bound for multi-layer combined output:
if every layer `k ∈ layers` produces valid outputs and every alias class `cl` has some witness
layer `k ∈ layers` whose layer-program `layerProg k` misses `cl` with probability `≤ missErr`,
then the combined program across all layers fails `L5Exact` with probability at most
`|aliasClasses| * missErr`. -/
theorem l5Stage_miss_le {wBit n : ℕ} (w : Fin n → ℤ) (P : ℕ) (t : ℤ) (bp : BlockPart n)
    (layers : List ℕ) (layerProg : ℕ → Prog (BitVec wBit) (L5Out n))
    (hvalid : ∀ k ∈ layers, AllQ (layerProg k) (L5Valid w P t bp))
    (missErr : ℝ)
    (hmiss : ∀ cl ∈ aliasClasses w P t bp, ∃ k ∈ layers,
      E (layerProg k) (fun o => if L5Hits cl o then (0 : ℝ) else 1) ≤ missErr) :
    E (Prog.bind (l5Seq layers layerProg) fun os => ret (l5Combine os))
      (fun o => if L5Exact w P t bp o then (0 : ℝ) else 1) ≤
      ((aliasClasses w P t bp).card : ℝ) * missErr := by
  have hall_seq : ∀ (L : List ℕ), (∀ k ∈ L, AllQ (layerProg k) (L5Valid w P t bp)) →
      AllQ (l5Seq L layerProg) (fun os => ∀ o ∈ os, L5Valid w P t bp o) := by
    intro L
    induction L with
    | nil => intro _; exact allQ_ret _ _ (fun _ h => absurd h List.not_mem_nil)
    | cons k L ih =>
      intro hv
      exact allQ_bind _ _ _ _ (hv k List.mem_cons_self) fun o ho =>
        allQ_bind _ _ _ _ (ih fun k' hk' => hv k' (List.mem_cons_of_mem _ hk')) fun os hos =>
          allQ_ret _ _ fun o' ho' => by
            rcases List.mem_cons.mp ho' with rfl | hmem
            · exact ho
            · exact hos o' hmem
  have hmiss_single : ∀ (L : List ℕ) (cl : AliasCl n) (k : ℕ), k ∈ L →
      E (l5Seq L layerProg) (fun os => if ∀ o ∈ os, ¬ L5Hits cl o then (1 : ℝ) else 0) ≤
        E (layerProg k) (fun o => if L5Hits cl o then (0 : ℝ) else 1) := by
    intro L cl k hk
    induction L with
    | nil => exact absurd hk List.not_mem_nil
    | cons a L ih =>
      rcases List.mem_cons.mp hk with rfl | hmem
      · simp only [l5Seq, E_bind, E_ret]
        refine E_mono _ fun o => ?_
        by_cases hH : L5Hits cl o
        · simp only [hH, ↓reduceIte]
          have h0 : E (l5Seq L layerProg) (fun os => if ∀ o' ∈ o :: os, ¬ L5Hits cl o' then (1 : ℝ) else 0) = 0 := by
            trans E (l5Seq L layerProg) (fun _ => 0)
            · congr 1; funext os
              have hne : ¬ (∀ o' ∈ o :: os, ¬ L5Hits cl o') := fun h => h o List.mem_cons_self hH
              simp only [hne, ↓reduceIte]
            · exact E_const _ 0
          rw [h0]
        · simp only [hH, ↓reduceIte]
          calc E (l5Seq L layerProg) (fun os => if ∀ o' ∈ o :: os, ¬ L5Hits cl o' then (1 : ℝ) else 0)
              ≤ E (l5Seq L layerProg) (fun _ => 1) := E_mono _ fun os => by split_ifs <;> norm_num
            _ = 1 := E_const _ 1
      · simp only [l5Seq, E_bind, E_ret]
        calc E (layerProg a) (fun o => E (l5Seq L layerProg) (fun os =>
                if ∀ o' ∈ o :: os, ¬ L5Hits cl o' then (1 : ℝ) else 0))
            ≤ E (layerProg a) (fun _ => E (l5Seq L layerProg) (fun os =>
                if ∀ o' ∈ os, ¬ L5Hits cl o' then (1 : ℝ) else 0)) := by
              refine E_mono _ fun o => E_mono _ fun os => ?_
              split_ifs with h1 h2
              · exact le_rfl
              · exact False.elim (h2 fun o' ho' => h1 o' (List.mem_cons_of_mem _ ho'))
              · norm_num
              · exact le_rfl
          _ = E (l5Seq L layerProg) (fun os => if ∀ o' ∈ os, ¬ L5Hits cl o' then (1 : ℝ) else 0) :=
              E_const _ _
          _ ≤ E (layerProg k) (fun o => if L5Hits cl o then (0 : ℝ) else 1) := ih hmem
  rw [E_bind]
  simp only [E_ret]
  set A := aliasClasses w P t bp
  calc E (l5Seq layers layerProg) (fun os => if L5Exact w P t bp (l5Combine os) then (0 : ℝ) else 1)
      ≤ E (l5Seq layers layerProg) (fun os =>
          ∑ cl ∈ A, if ∀ o ∈ os, ¬ L5Hits cl o then (1 : ℝ) else 0) := by
        refine E_mono_allQ _ _ (hall_seq layers hvalid) fun os hos => ?_
        by_cases hex : L5Exact w P t bp (l5Combine os)
        · simp only [hex, ↓reduceIte]
          exact sum_nonneg fun _ _ => by split_ifs <;> norm_num
        · simp only [hex, ↓reduceIte]
          have hv := l5Combine_valid w P t bp os hos
          have hne := l5Combine_ne_fail os
          have hex_miss : ∃ cl ∈ A, ∀ o ∈ os, ¬ L5Hits cl o := by
            by_contra hno
            push Not at hno
            apply hex
            refine l5Exact_of_valid_and_hits w P t bp (l5Combine os) hv hne fun cl hcl => ?_
            obtain ⟨o, ho, hH⟩ := hno cl hcl
            exact l5Combine_hits cl os ⟨o, ho, hH⟩
          obtain ⟨cl, hclA, hcl_miss⟩ := hex_miss
          calc (1 : ℝ) = if ∀ o ∈ os, ¬ L5Hits cl o then 1 else 0 := by
                split_ifs
                rfl
            _ ≤ ∑ cl' ∈ A, if ∀ o ∈ os, ¬ L5Hits cl' o then 1 else 0 :=
                single_le_sum (f := fun cl' => if ∀ o ∈ os, ¬ L5Hits cl' o then (1 : ℝ) else 0)
                  (fun _ _ => by split_ifs <;> norm_num) hclA
    _ = ∑ cl ∈ A, E (l5Seq layers layerProg) (fun os => if ∀ o ∈ os, ¬ L5Hits cl o then (1 : ℝ) else 0) :=
        E_sum _ _ _
    _ ≤ ∑ _cl ∈ A, missErr := by
        refine sum_le_sum fun cl hcl => ?_
        obtain ⟨k, hk, hkm⟩ := hmiss cl hcl
        exact (hmiss_single layers cl k hk).trans hkm
    _ = (A.card : ℝ) * missErr := by rw [sum_const, nsmul_eq_mul]

/-- Cardinality of `aliasClasses w P t bp` is at most `2^n` whenever `bp` partitions `Fin n`. -/
theorem card_aliasClasses_le_two_pow {n : ℕ} (w : Fin n → ℤ) (P : ℕ) (t : ℤ) (bp : BlockPart n) :
    (aliasClasses w P t bp).card ≤ 2 ^ n := by
  have h1 : (aliasClasses w P t bp).card ≤ (allClasses w bp).card := card_filter_le _ _
  have h2 : (allClasses w bp).card =
      (sumSet w bp.A).card * (sumSet w bp.B).card * 2 ^ bp.M.card * 2 ^ bp.E.card := by
    simp only [allClasses, card_product, card_powerset]; ring
  have h3 : (sumSet w bp.A).card ≤ 2 ^ bp.A.card := card_sumSet_le_two_pow w bp.A
  have h4 : (sumSet w bp.B).card ≤ 2 ^ bp.B.card := card_sumSet_le_two_pow w bp.B
  have hsum_card : bp.A.card + bp.B.card + bp.M.card + bp.E.card = n := by
    have dAB := bp.disj_AB
    have dM : Disjoint (bp.A ∪ bp.B) bp.M := disjoint_union_left.mpr ⟨bp.disj_AM, bp.disj_BM⟩
    have dE : Disjoint (bp.A ∪ bp.B ∪ bp.M) bp.E :=
      disjoint_union_left.mpr ⟨disjoint_union_left.mpr ⟨bp.disj_AE, bp.disj_BE⟩, bp.disj_ME⟩
    have htot := card_union_of_disjoint dE
    rw [bp.cover, card_univ, Fintype.card_fin, card_union_of_disjoint dM, card_union_of_disjoint dAB] at htot
    omega
  calc (aliasClasses w P t bp).card
      ≤ (sumSet w bp.A).card * (sumSet w bp.B).card * 2 ^ bp.M.card * 2 ^ bp.E.card := h2 ▸ h1
    _ ≤ 2 ^ bp.A.card * 2 ^ bp.B.card * 2 ^ bp.M.card * 2 ^ bp.E.card := by
        exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul h3 h4))
    _ = 2 ^ (bp.A.card + bp.B.card + bp.M.card + bp.E.card) := by simp only [pow_add]
    _ = 2 ^ n := by rw [hsum_card]

end SS.Fast.Liu5

import Submission.Fast.Alias.TrialProg
import Submission.Fast.Alias.Size

/-!
# The alias stage: many trials, and what they find

A trial's deterministic part is any function `out` from the drawn `(M, F, k, p', j')` to an outcome
(`fail`, `yes`, or a found set of aliases) meeting `OutSpec`: `fail` only when a list or the visited pairs
exceed the cap, `yes` only when an exact solution exists, and `found S` holds aliases only and every set the
trial represents.  `stage_miss`: the probability that the stage returns a found set missing some alias is
at most `Σ_alias (1 - q_I)^N`, where `q_I ≥ fac·(trialP I - overP)`.
-/

open Finset SS.Prob SS.Prob.Prog

namespace SS.Fast

variable {w : ℕ}

/-- Every result of the program satisfies `Q`. -/
def AllQ {W α : Type} : Prog W α → (α → Prop) → Prop
  | ret a, Q => Q a
  | draw k, Q => ∀ v, AllQ (k v) Q

theorem allQ_ret {W α : Type} (a : α) (Q : α → Prop) (h : Q a) : AllQ (ret a : Prog W α) Q := h

theorem allQ_bind {W α β : Type} (p : Prog W α) (Q : α → Prop) (g : α → Prog W β) (R : β → Prop)
    (hp : AllQ p Q) (hg : ∀ a, Q a → AllQ (g a) R) : AllQ (Prog.bind p g) R := by
  induction p with
  | ret a => exact hg a hp
  | draw k ih => intro v; exact ih v (hp v)

theorem allQ_true {W α : Type} (p : Prog W α) : AllQ p (fun _ => True) := by
  induction p with
  | ret a => trivial
  | draw k ih => exact fun v => ih v

theorem E_mono_allQ {W α : Type} [Fintype W] (p : Prog W α) (Q : α → Prop) (hp : AllQ p Q) {f g : α → ℝ}
    (h : ∀ a, Q a → f a ≤ g a) : E p f ≤ E p g := by
  induction p with
  | ret a => exact h a hp
  | draw k ih =>
    simp only [E_draw]
    exact div_le_div_of_nonneg_right (sum_le_sum fun v _ => ih v (hp v)) (Nat.cast_nonneg _)

theorem allQ_iter {β : Type} (p : Prog (BitVec w) β) (Q : β → Prop) (hp : AllQ p Q) :
    ∀ N, AllQ (iterP p N) (fun xs => ∀ x ∈ xs, Q x) := by
  intro N
  induction N with
  | zero => exact allQ_ret _ _ (by simp)
  | succ N ih =>
    exact allQ_bind _ _ _ _ hp fun x hx => allQ_bind _ _ _ _ ih fun xs hxs =>
      allQ_ret _ _ (by intro y hy; rcases List.mem_cons.mp hy with rfl | hy; exacts [hx, hxs y hy])

inductive TOut (n : ℕ) : Type where
  | fail : TOut n
  | yes : TOut n
  | found : Finset (Finset (Fin n)) → TOut n

abbrev Draw (n : ℕ) := Finset (Fin n) × Finset (Fin n) × ℕ × ℕ × ℕ

section
variable {n : ℕ} (c : Fin n → ℤ) (P t T : ℤ) (Lsel : Finset (Fin n) → ℕ → Finset (Fin n)) (h cap : ℕ)

/-- The drawn trial represents `I`. -/
def RecD (d : Draw n) (I : Finset (Fin n)) : Prop :=
  Rec c P t T Lsel h d.1 d.2.1 d.2.2.1 d.2.2.2.1 d.2.2.2.2 I

/-- A list or the visited pairs exceed the cap. -/
def over (d : Draw n) : Prop :=
  cap < (leftList c P (Lsel d.1 d.2.2.1) d.1 d.2.1 d.2.2.1 d.2.2.2.1 d.2.2.2.2).card ∨
  cap < (rightList c P T (Rset Lsel d.1 d.2.2.1) d.1 d.2.1 (h - d.2.2.1) d.2.2.2.1 d.2.2.2.2).card ∨
  cap < (visited c P t T (Lsel d.1 d.2.2.1) (Rset Lsel d.1 d.2.2.1) d.1 d.2.1 d.2.2.1 (h - d.2.2.1)
    d.2.2.2.1 d.2.2.2.2).card

/-- An alias of the carry target `T`. -/
def IsAlias (I : Finset (Fin n)) : Prop := ∑ i ∈ I, bred c P i = T ∧ ∑ i ∈ I, c i ≠ t

/-- What the deterministic part of a trial must satisfy. -/
def OutSpec (out : Draw n → TOut n) : Prop :=
  ∀ d : Draw n,
    (out d = .fail → over c P t T Lsel h cap d) ∧
    (out d = .yes → ∃ I : Finset (Fin n), ∑ i ∈ I, c i = t) ∧
    ∀ S, out d = .found S → (∀ I ∈ S, IsAlias c P t T I) ∧ ∀ I, RecD c P t T Lsel h d I → I ∈ S

end

/-- An outcome that answers for `I`. -/
def Hits {n : ℕ} (I : Finset (Fin n)) (o : TOut n) : Prop := o = .yes ∨ ∃ S, o = .found S ∧ I ∈ S

/-- One trial: draw, then the deterministic part. -/
def trialRun (n m h L' k' K : ℕ) (out : Draw n → TOut n) : Prog (BitVec w) (TOut n) :=
  Prog.bind (trialDraw n m h L' k' K) fun o => ret (match o with
    | none => .fail
    | some d => out d)

/-- Nested uniform average over a trial's draws. -/
noncomputable def navg (n m h L' k' : ℕ) (φ : Draw n → ℝ) : ℝ :=
  avg ((univ : Finset (Fin n)).powersetCard m) (fun M => avg (univ : Finset (Fin n)).powerset fun F =>
    avg (range (h + 1)) fun k => avg (primeSet L' k') fun p' => avg (range p') fun j' => φ (M, F, k, p', j'))

theorem avg_sub' {β : Type*} (s : Finset β) (f g : β → ℝ) : avg s (fun x => f x - g x) = avg s f - avg s g := by
  unfold avg; rw [sum_sub_distrib, sub_div]

theorem navg_sub (n m h L' k' : ℕ) (φ ψ : Draw n → ℝ) :
    navg n m h L' k' (fun d => φ d - ψ d) = navg n m h L' k' φ - navg n m h L' k' ψ := by
  unfold navg; simp only [avg_sub']

theorem navg_mono (n m h L' k' : ℕ) (φ ψ : Draw n → ℝ) (hle : ∀ d, φ d ≤ ψ d) :
    navg n m h L' k' φ ≤ navg n m h L' k' ψ := by
  unfold navg
  refine avg_le_avg _ _ _ fun M _ => avg_le_avg _ _ _ fun F _ => avg_le_avg _ _ _ fun k _ =>
    avg_le_avg _ _ _ fun p' _ => avg_le_avg _ _ _ fun j' _ => hle _

theorem E_trialDraw_ge' (n m h L' k' K : ℕ) (hmn : m ≤ n) (hw1 : 1 ≤ w)
    (hwn : ∀ c, c ≤ n → bitsFor c ≤ w) (hwh : bitsFor (h + 1) ≤ w) (hw' : L' + k' ≤ w)
    (hL' : 2 ≤ L') (hk' : 2 * (L' + k') ≤ 2 ^ k') (g : Option (Draw n) → ℝ) (hg : ∀ o, 0 ≤ g o) :
    trialFac m L' k' K * navg n m h L' k' (fun d => g (some d)) ≤ E (trialDraw (w := w) n m h L' k' K) g :=
  E_trialDraw_ge n m h L' k' K hmn hw1 hwn hwh hw' hL' hk' g hg

open Classical in
theorem trialP_eq_navg {n : ℕ} (c : Fin n → ℤ) (P t T : ℤ) (Lsel : Finset (Fin n) → ℕ → Finset (Fin n))
    (m h L' k' : ℕ) (I : Finset (Fin n)) :
    trialP c P t T Lsel m h L' k' I = navg n m h L' k' (fun d => if RecD c P t T Lsel h d I then 1 else 0) := rfl

open Classical in
/-- One trial answers for `I` with probability at least `fac·(trialP I - overP)`. -/
theorem trial_hit {n : ℕ} (c : Fin n → ℤ) (P t T : ℤ) (Lsel : Finset (Fin n) → ℕ → Finset (Fin n))
    (m h L' k' K cap : ℕ) (out : Draw n → TOut n) (hout : OutSpec c P t T Lsel h cap out)
    (hmn : m ≤ n) (hw1 : 1 ≤ w) (hwn : ∀ c, c ≤ n → bitsFor c ≤ w) (hwh : bitsFor (h + 1) ≤ w)
    (hw' : L' + k' ≤ w) (hL' : 2 ≤ L') (hk' : 2 * (L' + k') ≤ 2 ^ k') (I : Finset (Fin n)) :
    trialFac m L' k' K * (trialP c P t T Lsel m h L' k' I -
        navg n m h L' k' (fun d => if over c P t T Lsel h cap d then 1 else 0)) ≤
      E (trialRun (w := w) n m h L' k' K out) (fun o => if Hits I o then 1 else 0) := by
  unfold trialRun
  rw [E_bind]
  simp only [E_ret]
  have key := E_trialDraw_ge' (w := w) n m h L' k' K hmn hw1 hwn hwh hw' hL' hk'
    (fun o : Option (Draw n) => match o with
        | none => (0 : ℝ)
        | some d => if Hits I (out d) then 1 else 0)
    (fun o => by cases o <;> simp; split_ifs <;> norm_num)
  refine le_trans ?_ (le_trans key (E_mono _ fun o => ?_))
  swap
  · cases o <;> simp [Hits]
  apply mul_le_mul_of_nonneg_left _ ?_
  · rw [trialP_eq_navg, ← navg_sub]
    apply navg_mono
    intro d
    obtain ⟨hf, _, hfo⟩ := hout d
    simp only
    by_cases hR : RecD c P t T Lsel h d I
    · by_cases hov : over c P t T Lsel h cap d
      · simp only [hR, hov, if_true, sub_self]; split_ifs <;> norm_num
      · have hH : Hits I (out d) := by
          cases ho : out d with
          | fail => exact absurd (hf ho) hov
          | yes => exact Or.inl rfl
          | found S => exact Or.inr ⟨S, rfl, (hfo S ho).2 I hR⟩
        simp [hR, hov, hH]
    · simp only [hR, if_false]; split_ifs <;> norm_num
  · unfold trialFac
    have h1 : (1 / 2 : ℝ) ^ K ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    apply mul_nonneg (pow_nonneg (by linarith) _)
    have hc : ((primeSet L' k').card : ℝ) ≤ 2 ^ (L' + k') := by
      have hsub : primeSet L' k' ⊆ (Finset.Ioc (2 ^ L') (2 ^ (L' + k'))) := by
        intro p hp; have hp := mem_primeSet hp; exact mem_Ioc.mpr ⟨hp.2.1, hp.2.2⟩
      have := card_le_card hsub
      rw [Nat.card_Ioc] at this
      exact_mod_cast this.trans (Nat.sub_le _ _)
    have h0 : 0 ≤ ((2 ^ (L' + k') - (primeSet L' k').card : ℝ) / 2 ^ (L' + k')) := by
      apply div_nonneg (by linarith) (by positivity)
    have h1' : ((2 ^ (L' + k') - (primeSet L' k').card : ℝ) / 2 ^ (L' + k')) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) (primeSet L' k').card]
    have := pow_le_one₀ h0 h1' (n := K)
    linarith

/-- Merge the trials' outcomes. -/
def combine {n : ℕ} : List (TOut n) → TOut n
  | [] => .found ∅
  | o :: os => match o, combine os with
    | .yes, _ => .yes
    | _, .yes => .yes
    | .found S, .found S' => .found (S ∪ S')
    | .found S, .fail => .found S
    | .fail, r => r

theorem combine_ne_fail {n : ℕ} : ∀ os : List (TOut n), combine os ≠ .fail
  | [] => by simp [combine]
  | o :: os => by
    have ih := combine_ne_fail os
    cases o <;> cases h : combine os <;> simp_all [combine]

theorem combine_hits {n : ℕ} (I : Finset (Fin n)) : ∀ os : List (TOut n), (∃ o ∈ os, Hits I o) → Hits I (combine os)
  | [] => by simp
  | o :: os => by
    intro ⟨o', ho', hH⟩
    rcases List.mem_cons.mp ho' with rfl | hmem
    · cases o' with
      | fail => simp [Hits] at hH
      | yes => simp [combine, Hits]
      | found S =>
        obtain ⟨S1, hS1, hI⟩ := hH.resolve_left (by simp)
        cases hS1
        cases h : combine os with
        | fail => exact absurd h (combine_ne_fail os)
        | yes => simp [combine, h, Hits]
        | found S' => simp [combine, h, Hits, hI]
    · have ih := combine_hits I os ⟨o', hmem, hH⟩
      cases o with
      | yes => simp [combine, Hits]
      | fail => cases h : combine os <;> simp_all [combine]
      | found S =>
        cases h : combine os with
        | fail => exact absurd h (combine_ne_fail os)
        | yes => simp [combine, h, Hits]
        | found S' =>
          rw [h] at ih
          obtain ⟨S2, hS2, hI⟩ := ih.resolve_left (by simp)
          cases hS2
          simp [combine, h, Hits, hI]

/-- Valid outcome of a trial. -/
def Valid {n : ℕ} (c : Fin n → ℤ) (P t T : ℤ) (o : TOut n) : Prop :=
  (o = .yes → ∃ I : Finset (Fin n), ∑ i ∈ I, c i = t) ∧ ∀ S, o = .found S → ∀ I ∈ S, IsAlias c P t T I

theorem combine_valid {n : ℕ} (c : Fin n → ℤ) (P t T : ℤ) :
    ∀ os : List (TOut n), (∀ o ∈ os, Valid c P t T o) → Valid c P t T (combine os)
  | [] => fun _ => by simp [combine, Valid]
  | o :: os => by
    intro hall
    have ih := combine_valid c P t T os fun o' ho' => hall o' (List.mem_cons_of_mem _ ho')
    have ho := hall o (List.mem_cons_self)
    cases o with
    | yes => exact ⟨fun _ => ho.1 rfl, fun S h => by simp [combine] at h⟩
    | fail => cases h : combine os <;> simp_all [combine]
    | found S =>
      cases h : combine os with
      | fail => exact absurd h (combine_ne_fail os)
      | yes => rw [h] at ih; exact ⟨fun _ => ih.1 rfl, fun S h' => by simp [combine, h] at h'⟩
      | found S' =>
        rw [h] at ih
        refine ⟨fun h' => by simp [combine, h] at h', fun S'' h' I hI => ?_⟩
        simp only [combine, h, TOut.found.injEq] at h'
        rw [← h', mem_union] at hI
        rcases hI with hI | hI
        · exact ho.2 S rfl I hI
        · exact ih.2 S' rfl I hI

/-- The alias stage. -/
def stage (n m h L' k' K N : ℕ) (out : Draw n → TOut n) : Prog (BitVec w) (TOut n) :=
  Prog.bind (iterP (trialRun n m h L' k' K out) N) fun os => ret (combine os)

theorem allQ_trialRun {n : ℕ} (c : Fin n → ℤ) (P t T : ℤ) (Lsel : Finset (Fin n) → ℕ → Finset (Fin n))
    (m h L' k' K cap : ℕ) (out : Draw n → TOut n) (hout : OutSpec c P t T Lsel h cap out) :
    AllQ (trialRun (w := w) n m h L' k' K out) (Valid c P t T) := by
  unfold trialRun
  refine allQ_bind _ _ _ _ (allQ_true _) fun o _ => allQ_ret _ _ ?_
  cases o with
  | none => exact ⟨fun h => by simp at h, fun S h => by simp at h⟩
  | some d =>
    obtain ⟨_, hy, hfo⟩ := hout d
    exact ⟨hy, fun S h => (hfo S h).1⟩

open Classical in
/-- The stage is wrong only by missing an alias, with probability at most `Σ_alias (1-q_I)^N`. -/
theorem stage_miss {n : ℕ} (c : Fin n → ℤ) (P t T : ℤ) (Lsel : Finset (Fin n) → ℕ → Finset (Fin n))
    (m h L' k' K cap N : ℕ) (out : Draw n → TOut n) (hout : OutSpec c P t T Lsel h cap out)
    (q : Finset (Fin n) → ℝ)
    (hq : ∀ I, IsAlias c P t T I → q I ≤ E (trialRun (w := w) n m h L' k' K out) (fun o => if Hits I o then 1 else 0)) :
    E (stage (w := w) n m h L' k' K N out) (fun o =>
        if (o = .yes → ∃ I : Finset (Fin n), ∑ i ∈ I, c i = t) ∧
           (∀ S, o = .found S → ∀ I, I ∈ S ↔ IsAlias c P t T I) then 0 else 1) ≤
      ∑ I ∈ (univ : Finset (Finset (Fin n))).filter (IsAlias c P t T), (1 - q I) ^ N := by
  unfold stage
  rw [E_bind]
  simp only [E_ret]
  have hall := allQ_iter _ _ (allQ_trialRun (w := w) c P t T Lsel m h L' k' K cap out hout) N
  set A := (univ : Finset (Finset (Fin n))).filter (IsAlias c P t T)
  calc E (iterP (trialRun n m h L' k' K out) N) (fun os =>
        if (combine os = .yes → ∃ I : Finset (Fin n), ∑ i ∈ I, c i = t) ∧
           (∀ S, combine os = .found S → ∀ I, I ∈ S ↔ IsAlias c P t T I) then (0 : ℝ) else 1)
      ≤ E (iterP (trialRun n m h L' k' K out) N) (fun os =>
          ∑ I ∈ A, if ∀ o ∈ os, ¬ Hits I o then (1 : ℝ) else 0) := by
        refine E_mono_allQ _ _ hall fun os hos => ?_
        have hv := combine_valid c P t T os hos
        split_ifs with hgood
        · exact sum_nonneg fun _ _ => by split_ifs <;> norm_num
        · -- some alias is missed by every trial
          have : ∃ I ∈ A, ∀ o ∈ os, ¬ Hits I o := by
            by_contra hno
            push_neg at hno
            apply hgood
            refine ⟨hv.1, fun S hS I => ⟨fun hI => hv.2 S hS I hI, fun hI => ?_⟩⟩
            obtain ⟨o, ho, hH⟩ := hno I (mem_filter.mpr ⟨mem_univ _, hI⟩)
            have := combine_hits I os ⟨o, ho, hH⟩
            rw [hS] at this
            rcases this with h1 | ⟨S', h1, h2⟩
            · simp at h1
            · simp only [TOut.found.injEq] at h1; rw [h1]; exact h2
          obtain ⟨I, hI, hmiss⟩ := this
          calc (1 : ℝ) = if ∀ o ∈ os, ¬ Hits I o then 1 else 0 := by rw [if_pos hmiss]
            _ ≤ ∑ J ∈ A, if ∀ o ∈ os, ¬ Hits J o then (1 : ℝ) else 0 :=
              single_le_sum (f := fun J => if ∀ o ∈ os, ¬ Hits J o then (1 : ℝ) else 0)
                (fun J _ => by split_ifs <;> norm_num) hI
    _ = ∑ I ∈ A, E (iterP (trialRun n m h L' k' K out) N) (fun os => if ∀ o ∈ os, ¬ Hits I o then (1 : ℝ) else 0) :=
        E_sum _ _ _
    _ ≤ ∑ I ∈ A, (1 - q I) ^ N := by
        refine sum_le_sum fun I hI => ?_
        exact Pr_none_iter _ (Hits I) (q I) (hq I (mem_filter.mp hI).2) N

end SS.Fast

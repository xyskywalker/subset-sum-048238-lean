import Submission.Fast.Assembly.Target
import Submission.Fast.Prob.Vec
import Submission.Fast.Prelim.Stage

/-!
# The whole randomized algorithm, above the per-prime body

`mainRun`: the preliminary search; if it gives no answer, draw the tie vector `u` and the main prime `P`, and run
`body u P`. Two error bounds:
* `mainRun_err_high`: at most the chance that the preliminary search gives no answer (its answers are right);
* `mainRun_err_low`: at most the chance that `u` fails or has no unique lightest solution, plus the chance the
  prime draw fails, plus the body's error averaged over the primes (for every good `u`).
-/

open Finset SS.Prob SS.Prob.Prog

namespace SS.Fast

variable {w : ℕ}

def mainRun (n Kp Nv Lv Kv L0 k0 K0 : ℕ) (pOut : Finset (Fin n) → Option Bool)
    (body : (Fin n → Fin (Nv + 1)) → ℕ → Prog (BitVec w) Bool) : Prog (BitVec w) Bool :=
  Prog.bind (prelimRun n Kp pOut) fun o => o.elim
    (Prog.bind (drawVec Nv Lv Kv n) fun ou => ou.elim (ret false) fun u =>
      Prog.bind (primeDraw L0 k0 K0) fun oP => oP.elim (ret false) fun P => body u P)
    ret

/-- The isolation event fails for `u` (only matters when there is a solution). -/
def IsoBad {n Nv : ℕ} (a : Fin n → ℤ) (s : ℤ) (u : Fin n → Fin (Nv + 1)) : Prop :=
  (univ.filter fun I : Finset (Fin n) => ∑ i ∈ I, a i = s).Nonempty ∧
    ¬ ∃ I ∈ univ.filter (fun I : Finset (Fin n) => ∑ i ∈ I, a i = s),
        ∀ J ∈ univ.filter (fun I : Finset (Fin n) => ∑ i ∈ I, a i = s), tw u J ≤ tw u I → J = I

section
variable {n : ℕ} (a : Fin n → ℤ) (s : ℤ)

open Classical in
noncomputable def wrongInd (v : Bool) : ℝ :=
  if (v = true ↔ ∃ I : Finset (Fin n), ∑ i ∈ I, a i = s) then 0 else 1

theorem wrongInd_nonneg (v : Bool) : 0 ≤ wrongInd a s v := by unfold wrongInd; split_ifs <;> norm_num
theorem wrongInd_le_one (v : Bool) : wrongInd a s v ≤ 1 := by unfold wrongInd; split_ifs <;> norm_num

theorem E_wrong_le_one {α : Type} (p : Prog (BitVec w) α) (k : α → Prog (BitVec w) Bool) :
    E (Prog.bind p k) (wrongInd a s) ≤ 1 := by
  calc E (Prog.bind p k) (wrongInd a s) ≤ E (Prog.bind p k) (fun _ => 1) := E_mono _ (wrongInd_le_one a s)
    _ = 1 := E_const _ 1

theorem E_wrong_nonneg (p : Prog (BitVec w) Bool) : 0 ≤ E p (wrongInd a s) := E_nonneg _ (wrongInd_nonneg a s)

open Classical in
theorem mainRun_err_high (Kp Nv Lv Kv L0 k0 K0 cap : ℕ) (pOut : Finset (Fin n) → Option Bool)
    (hp : PrelimSpec a s cap pOut) (body : (Fin n → Fin (Nv + 1)) → ℕ → Prog (BitVec w) Bool) :
    E (mainRun n Kp Nv Lv Kv L0 k0 K0 pOut body) (wrongInd a s) ≤
      E (prelimRun (w := w) n Kp pOut) (fun o => if o = none then 1 else 0) := by
  unfold mainRun
  rw [E_bind]
  refine E_mono_allQ _ _ (prelim_valid a s cap Kp pOut hp) fun o ho => ?_
  cases o with
  | none =>
    simp only [Option.elim, if_true]
    exact E_wrong_le_one a s _ _
  | some v =>
    simp only [Option.elim, E_ret, reduceCtorEq, if_false]
    have := ho v rfl
    unfold wrongInd; rw [if_pos this]

open Classical in
theorem mainRun_err_low (Kp Nv Lv Kv L0 k0 K0 cap : ℕ) (pOut : Finset (Fin n) → Option Bool)
    (hp : PrelimSpec a s cap pOut) (body : (Fin n → Fin (Nv + 1)) → ℕ → Prog (BitVec w) Bool)
    (hNL : Nv + 1 ≤ 2 ^ Lv) (hL2 : 2 ^ Lv ≤ 2 * (Nv + 1)) (hLw : Lv ≤ w)
    (hw0 : L0 + k0 ≤ w) (hL0 : 2 ≤ L0) (hk0 : 2 * (L0 + k0) ≤ 2 ^ k0)
    (R : ℝ) (hR0 : 0 ≤ R) (hbody : ∀ u, ¬ IsoBad a s u →
      avg (primeSet L0 k0) (fun P => E (body u P) (wrongInd a s)) ≤ R) :
    E (mainRun n Kp Nv Lv Kv L0 k0 K0 pOut body) (wrongInd a s) ≤
      (1 - (1 - (1 / 2 : ℝ) ^ Kv) ^ n) + n / ((Nv : ℝ) + 1) +
        ((2 ^ (L0 + k0) - (primeSet L0 k0).card : ℝ) / 2 ^ (L0 + k0)) ^ K0 + R := by
  set qP := ((2 ^ (L0 + k0) - (primeSet L0 k0).card : ℝ) / 2 ^ (L0 + k0)) ^ K0 with hqP
  have hqP0 : 0 ≤ qP := by
    have hsub : primeSet L0 k0 ⊆ (Finset.Ioc (2 ^ L0) (2 ^ (L0 + k0))) := by
      intro p hp; have hp := mem_primeSet hp; exact mem_Ioc.mpr ⟨hp.2.1, hp.2.2⟩
    have := card_le_card hsub
    rw [Nat.card_Ioc] at this
    have : ((primeSet L0 k0).card : ℝ) ≤ 2 ^ (L0 + k0) := by exact_mod_cast this.trans (Nat.sub_le _ _)
    exact pow_nonneg (div_nonneg (by linarith) (by positivity)) _
  -- the rest after a silent preliminary search
  set rest := Prog.bind (drawVec (w := w) Nv Lv Kv n) fun ou => ou.elim (ret false) fun u =>
      Prog.bind (primeDraw (w := w) L0 k0 K0) fun oP => oP.elim (ret false) fun P => body u P
  have hfac0 : 0 ≤ (1 - (1 / 2 : ℝ) ^ Kv) ^ n := by
    have : (1 / 2 : ℝ) ^ Kv ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    exact pow_nonneg (by linarith) _
  -- step 1: the preliminary search
  have step1 : E (mainRun n Kp Nv Lv Kv L0 k0 K0 pOut body) (wrongInd a s) ≤ E rest (wrongInd a s) := by
    unfold mainRun
    rw [E_bind]
    calc E (prelimRun (w := w) n Kp pOut) (fun o => E (o.elim rest ret) (wrongInd a s))
        ≤ E (prelimRun (w := w) n Kp pOut) (fun _ => E rest (wrongInd a s)) := by
          refine E_mono_allQ _ _ (prelim_valid a s cap Kp pOut hp) fun o ho => ?_
          cases o with
          | none => exact le_rfl
          | some v =>
            simp only [Option.elim, E_ret]
            have := ho v rfl
            unfold wrongInd; rw [if_pos this]; exact E_wrong_nonneg a s _
      _ = E rest (wrongInd a s) := E_const _ _
  -- step 2: the tie vector and the prime
  set B : Option (Fin n → Fin (Nv + 1)) → ℝ := fun o => match o with
    | none => (1 : ℝ)
    | some u => if IsoBad a s u then 1 else 0 with hB
  have step2 : E rest (wrongInd a s) ≤ E (drawVec (w := w) Nv Lv Kv n) (fun o => B o + (R + qP)) := by
    simp only [rest]
    rw [E_bind]
    refine E_mono _ fun ou => ?_
    cases ou with
    | none =>
      simp only [Option.elim, E_ret, hB]
      have := wrongInd_le_one a s false
      linarith
    | some u =>
      simp only [Option.elim, hB]
      by_cases hu : IsoBad a s u
      · rw [if_pos hu]
        have := E_wrong_le_one a s (primeDraw (w := w) L0 k0 K0)
          (fun oP => oP.elim (ret false) fun P => body u P)
        simp only [Option.elim] at this
        linarith
      · rw [if_neg hu, zero_add, E_bind]
        have hg : ∀ oP : Option ℕ, 0 ≤ E (oP.elim (ret false) fun P => body u P) (wrongInd a s) :=
          fun oP => E_wrong_nonneg a s _
        have h1 := E_primeDraw_le (w := w) L0 k0 K0 hw0 hL0 hk0 _ hg
        simp only [Option.elim, E_ret] at h1
        have h2 := hbody u hu
        have h3 : qP * wrongInd a s false ≤ qP := by
          have := wrongInd_le_one a s false
          nlinarith
        linarith
  -- step 3: the isolation bound
  have step3 : E (drawVec (w := w) Nv Lv Kv n) B ≤ (1 - (1 - (1 / 2 : ℝ) ^ Kv) ^ n) + n / ((Nv : ℝ) + 1) := by
    by_cases hF : (univ.filter fun I : Finset (Fin n) => ∑ i ∈ I, a i = s).Nonempty
    · refine le_trans (le_of_eq ?_) (drawVec_isolation (w := w) Nv Lv Kv hNL hL2 hLw n _ hF)
      congr 1; funext o
      cases o with
      | none => rfl
      | some u =>
        simp only [hB, IsoBad, hF, true_and]
    · have h := drawVec_bad_le (w := w) Nv Lv Kv hNL hL2 hLw n (fun _ => False) 0 (by simp)
      refine le_trans (le_of_eq ?_) (h.trans ?_)
      · congr 1; funext o
        cases o with
        | none => rfl
        | some u => simp only [hB, IsoBad, hF, false_and, if_false]
      · have : (0 : ℝ) ≤ n / ((Nv : ℝ) + 1) := by positivity
        linarith
  calc E (mainRun n Kp Nv Lv Kv L0 k0 K0 pOut body) (wrongInd a s)
      ≤ E (drawVec (w := w) Nv Lv Kv n) (fun o => B o + (R + qP)) := step1.trans step2
    _ = E (drawVec (w := w) Nv Lv Kv n) B + (R + qP) := by rw [E_add, E_const]
    _ ≤ _ := by linarith

end

end SS.Fast

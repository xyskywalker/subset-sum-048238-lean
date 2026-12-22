import Submission.Fast.Prob.Vec
import Submission.Fast.Checksum.Prod

/-!
# Product laws as programs

`drawPi m p` runs the coordinate samplers `p i` in turn and returns the tuple. If each `p i` reaches the
coordinate law `μ i` up to a success factor `c` (for nonnegative tests), the tuple reaches the product law `PE μ`
up to `c^m`. `drawFun` transports this to any finite index type through an enumeration.
-/

open Finset SS.Prob SS.Prob.Prog SS.Fast.Checksum

namespace SS.Fast

variable {w : ℕ}

/-- Weighted form of the optional bind lower bound. -/
theorem E_obind_ge_w {α β : Type} [Fintype α] (p : Prog (BitVec w) (Option α))
    (k : α → Prog (BitVec w) (Option β)) (g : Option β → ℝ) (hg : ∀ o, 0 ≤ g o) (c : ℝ) (μ : α → ℝ)
    (hp : ∀ f : Option α → ℝ, (∀ o, 0 ≤ f o) → c * ∑ x, μ x * f (some x) ≤ E p f) :
    c * ∑ x, μ x * E (k x) g ≤ E (obind p k) g := by
  unfold obind
  rw [E_bind]
  have h2 := hp (fun o => E (match o with | none => ret none | some x => k x) g)
    (fun o => E_nonneg _ fun b => hg b)
  refine le_trans (le_of_eq ?_) (le_trans h2 (le_of_eq ?_))
  · rfl
  · exact congrArg (E p) (funext fun o => by cases o <;> rfl)

theorem E_obind_ret {α β : Type} (q : Prog (BitVec w) (Option α)) (h : α → β) (g : Option β → ℝ) :
    E (obind q fun f => ret (some (h f))) g =
      E q (fun o => o.elim (g none) (fun f => g (some (h f)))) := by
  unfold obind; rw [E_bind]; congr 1; funext o; cases o <;> rfl

def drawPi {Ω : Type} : (m : ℕ) → (Fin m → Prog (BitVec w) (Option Ω)) → Prog (BitVec w) (Option (Fin m → Ω))
  | 0, _ => ret (some Fin.elim0)
  | m + 1, p => obind (p 0) fun x => obind (drawPi m (fun i => p i.succ)) fun f =>
      ret (some (Fin.cons x f : Fin (m + 1) → Ω))

theorem PE_fin_succ {Ω : Type} [Fintype Ω] [DecidableEq Ω] (m : ℕ) (μ : Fin (m + 1) → Ω → ℝ)
    (G : (Fin (m + 1) → Ω) → ℝ) :
    PE μ G = ∑ x, μ 0 x * PE (fun i => μ i.succ) (fun f => G (Fin.cons x f : Fin (m + 1) → Ω)) := by
  unfold PE pw
  rw [← (Fin.consEquiv (fun _ : Fin (m + 1) => Ω)).sum_comp, Fintype.sum_prod_type]
  refine sum_congr rfl fun x _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun f _ => ?_
  simp only [Fin.consEquiv_apply, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
  rw [mul_assoc]; rfl

theorem PE_fin_zero {Ω : Type} [Fintype Ω] (μ : Fin 0 → Ω → ℝ) (G : (Fin 0 → Ω) → ℝ) :
    PE μ G = G Fin.elim0 := by
  unfold PE pw
  have : (univ : Finset (Fin 0 → Ω)) = {Fin.elim0} := by
    ext f; simp only [mem_univ, mem_singleton, true_iff]; funext i; exact i.elim0
  rw [this, sum_singleton]; simp

theorem PE_nonneg' {ι Ω : Type*} [Fintype ι] [DecidableEq ι] [Fintype Ω] {μ : ι → Ω → ℝ}
    (hμ : ∀ i x, 0 ≤ μ i x) {G : (ι → Ω) → ℝ} (hG : ∀ f, 0 ≤ G f) : 0 ≤ PE μ G :=
  sum_nonneg fun f _ => mul_nonneg (prod_nonneg fun i _ => hμ i _) (hG f)

theorem E_drawPi_ge {Ω : Type} [Fintype Ω] [DecidableEq Ω] (c : ℝ) (hc : 0 ≤ c) :
    ∀ (m : ℕ) (p : Fin m → Prog (BitVec w) (Option Ω)) (μ : Fin m → Ω → ℝ), (∀ i x, 0 ≤ μ i x) →
      (∀ i (f : Option Ω → ℝ), (∀ o, 0 ≤ f o) → c * ∑ x, μ i x * f (some x) ≤ E (p i) f) →
      ∀ g : Option (Fin m → Ω) → ℝ, (∀ o, 0 ≤ g o) →
        c ^ m * PE μ (fun f => g (some f)) ≤ E (drawPi m p) g := by
  intro m
  induction m with
  | zero =>
    intro p μ _ _ g _
    simp only [drawPi, E_ret, pow_zero, one_mul, PE_fin_zero]
    exact le_of_eq (congrArg g (congrArg some (funext fun i => i.elim0)))
  | succ m ih =>
    intro p μ hμ hp g hg
    have step := E_obind_ge_w (p 0) (fun x => obind (drawPi m (fun i => p i.succ)) fun f =>
        ret (some (Fin.cons x f : Fin (m + 1) → Ω))) g hg c (μ 0) (hp 0)
    refine le_trans ?_ step
    rw [PE_fin_succ, pow_succ, mul_comm (c ^ m) c, mul_assoc, mul_sum]
    refine mul_le_mul_of_nonneg_left (sum_le_sum fun x _ => ?_) hc
    rw [mul_left_comm]
    refine mul_le_mul_of_nonneg_left ?_ (hμ 0 x)
    rw [E_obind_ret]
    have := ih (fun i => p i.succ) (fun i => μ i.succ) (fun i x => hμ _ _) (fun i => hp _)
      (fun o => o.elim (g none) (fun f => g (some (Fin.cons x f : Fin (m + 1) → Ω))))
      (fun o => by cases o <;> exact hg _)
    simpa using this

theorem PE_sub_eq {ι Ω : Type*} [Fintype ι] [DecidableEq ι] [Fintype Ω] (μ : ι → Ω → ℝ)
    (F G : (ι → Ω) → ℝ) : PE μ F - PE μ G = PE μ (fun f => F f - G f) := by
  unfold PE; rw [← sum_sub_distrib]; refine sum_congr rfl fun f _ => by ring

/-- Draw a function on a finite index type through an enumeration `e`. -/
def drawFun {ι Ω : Type} {m : ℕ} (e : ι ≃ Fin m) (p : ι → Prog (BitVec w) (Option Ω)) :
    Prog (BitVec w) (Option (ι → Ω)) :=
  obind (drawPi m (fun j => p (e.symm j))) fun f => ret (some (fun i => f (e i)))

theorem E_drawFun_ge {ι Ω : Type} [Fintype ι] [DecidableEq ι] [Fintype Ω] [DecidableEq Ω] {m : ℕ}
    (e : ι ≃ Fin m) (p : ι → Prog (BitVec w) (Option Ω)) (μ : ι → Ω → ℝ) (hμ : ∀ i x, 0 ≤ μ i x)
    (c : ℝ) (hc : 0 ≤ c)
    (hp : ∀ i (f : Option Ω → ℝ), (∀ o, 0 ≤ f o) → c * ∑ x, μ i x * f (some x) ≤ E (p i) f)
    (g : Option (ι → Ω) → ℝ) (hg : ∀ o, 0 ≤ g o) :
    c ^ m * PE μ (fun f => g (some f)) ≤ E (drawFun e p) g := by
  unfold drawFun
  rw [E_obind_ret]
  have := E_drawPi_ge (w := w) c hc m (fun j => p (e.symm j)) (fun j => μ (e.symm j)) (fun _ _ => hμ _ _)
    (fun j => hp _) (fun o => o.elim (g none) (fun f => g (some (fun i => f (e i)))))
    (fun o => by cases o <;> exact hg _)
  refine le_trans (le_of_eq ?_) this
  rw [PE_equiv e.symm μ]
  rfl

/-- Failure or a bad outcome has probability at most the sampler loss plus the law's bad mass. -/
theorem drawFun_bad_le {ι Ω : Type} [Fintype ι] [DecidableEq ι] [Fintype Ω] [DecidableEq Ω] {m : ℕ}
    (e : ι ≃ Fin m) (p : ι → Prog (BitVec w) (Option Ω)) (μ : ι → Ω → ℝ) (hμ : IsLaw μ)
    (c : ℝ) (hc : 0 ≤ c) (hc1 : c ≤ 1)
    (hp : ∀ i (f : Option Ω → ℝ), (∀ o, 0 ≤ f o) → c * ∑ x, μ i x * f (some x) ≤ E (p i) f)
    (B : (ι → Ω) → Prop) [DecidablePred B] :
    E (drawFun e p) (fun o => o.elim (1 : ℝ) (fun f => if B f then 1 else 0)) ≤
      (1 - c ^ m) + PE μ (fun f => if B f then 1 else 0) := by
  let good : Option (ι → Ω) → ℝ := fun o => o.elim 0 (fun f => if B f then 0 else 1)
  have hg0 : ∀ o, 0 ≤ good o := fun o => by cases o <;> simp only [good, Option.elim] <;> (try split_ifs) <;> norm_num
  have hlow := E_drawFun_ge e p μ hμ.nonneg c hc hp good hg0
  have heq : (fun o : Option (ι → Ω) => o.elim (1 : ℝ) (fun f => if B f then 1 else 0)) = fun o => 1 - good o := by
    funext o; cases o <;> simp only [good, Option.elim] <;> (try split_ifs) <;> norm_num
  rw [heq, E_sub, E_const]
  have hcm0 : 0 ≤ c ^ m := pow_nonneg hc _
  have hcm1 : c ^ m ≤ 1 := pow_le_one₀ hc hc1
  have hsplit : PE μ (fun f => good (some f)) = 1 - PE μ (fun f => if B f then 1 else 0) := by
    have h := PE_sub_eq μ (fun _ => (1 : ℝ)) (fun f => if B f then (1 : ℝ) else 0)
    rw [PE_one hμ] at h
    rw [h]; congr 1; funext f; simp only [good, Option.elim]; split_ifs <;> norm_num
  have hB0 : 0 ≤ PE μ (fun f => if B f then (1 : ℝ) else 0) :=
    PE_nonneg' hμ.nonneg fun f => by split_ifs <;> norm_num
  have hB1 : PE μ (fun f => if B f then (1 : ℝ) else 0) ≤ 1 := by
    calc _ ≤ PE μ (fun _ => (1 : ℝ)) := PE_mono hμ fun f => by split_ifs <;> norm_num
      _ = 1 := PE_one hμ
  rw [hsplit] at hlow
  nlinarith

end SS.Fast

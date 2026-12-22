import Submission.Fast.Alias.TrialProg
import Submission.Fast.Isolation

/-!
# A uniform vector of small numbers

`drawVec N L K n`: `n` independent capped draws from `[0, N]`, as a tuple `Fin n → Fin (N+1)`.
`E_drawVec_ge`: a nonnegative test's expectation is at least `(1 - 2^{-K})^n` times its uniform average.
-/

open Finset SS.Prob SS.Prob.Prog

namespace SS.Fast

variable {w : ℕ}

def drawVec (N L K : ℕ) : (n : ℕ) → Prog (BitVec w) (Option (Fin n → Fin (N + 1)))
  | 0 => ret (some Fin.elim0)
  | n + 1 => obind (unifCapped (N + 1) L K) fun v => obind (drawVec N L K n) fun f =>
      ret (some (Fin.cons (⟨v % (N + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩ : Fin (N + 1)) f))

theorem sum_fin_succ_pi {β : Type*} [Fintype β] [DecidableEq β] (n : ℕ) (φ : (Fin (n + 1) → β) → ℝ) :
    ∑ f : Fin (n + 1) → β, φ f = ∑ x : β, ∑ f : Fin n → β, φ (Fin.cons x f) := by
  rw [← (Fin.consEquiv (fun _ : Fin (n + 1) => β)).sum_comp, Fintype.sum_prod_type]
  rfl

theorem avg_fin_succ_pi (N n : ℕ) (φ : (Fin (n + 1) → Fin (N + 1)) → ℝ) :
    avg (univ : Finset (Fin (n + 1) → Fin (N + 1))) φ =
      avg (range (N + 1)) (fun v => avg (univ : Finset (Fin n → Fin (N + 1)))
        (fun f => φ (Fin.cons (⟨v % (N + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩ : Fin (N + 1)) f))) := by
  have e : ∑ v ∈ range (N + 1), ∑ f : Fin n → Fin (N + 1),
      φ (Fin.cons (⟨v % (N + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩ : Fin (N + 1)) f) =
      ∑ x : Fin (N + 1), ∑ f : Fin n → Fin (N + 1), φ (Fin.cons x f) := by
    rw [← Fin.sum_univ_eq_sum_range (fun v => ∑ f : Fin n → Fin (N + 1),
      φ (Fin.cons (⟨v % (N + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩ : Fin (N + 1)) f))]
    refine sum_congr rfl fun x _ => ?_
    have : (⟨x.val % (N + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩ : Fin (N + 1)) = x := by
      ext; exact Nat.mod_eq_of_lt x.2
    rw [this]
  have c1 : ((univ : Finset (Fin (n + 1) → Fin (N + 1))).card : ℝ) = ((N : ℝ) + 1) ^ (n + 1) := by
    rw [card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]; push_cast; ring
  have c2 : ((univ : Finset (Fin n → Fin (N + 1))).card : ℝ) = ((N : ℝ) + 1) ^ n := by
    rw [card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]; push_cast; ring
  have c3 : ((range (N + 1)).card : ℝ) = (N : ℝ) + 1 := by
    rw [card_range]; push_cast; ring
  unfold avg
  rw [sum_fin_succ_pi n φ, c1, c2, c3, ← sum_div, e, pow_succ, div_div]

theorem E_drawVec_ge (N L K : ℕ) (hNL : N + 1 ≤ 2 ^ L) (hL2 : 2 ^ L ≤ 2 * (N + 1)) (hL : L ≤ w) :
    ∀ (n : ℕ) (g : Option (Fin n → Fin (N + 1)) → ℝ), (∀ o, 0 ≤ g o) →
      (1 - (1 / 2 : ℝ) ^ K) ^ n * avg (univ : Finset (Fin n → Fin (N + 1))) (fun f => g (some f)) ≤
        E (drawVec (w := w) N L K n) g := by
  intro n
  induction n with
  | zero =>
    intro g _
    simp only [drawVec, E_ret, pow_zero, one_mul]
    unfold avg
    have : (univ : Finset (Fin 0 → Fin (N + 1))) = {Fin.elim0} := by
      ext f; simp only [mem_univ, mem_singleton, true_iff]; funext i; exact i.elim0
    rw [this, sum_singleton, card_singleton, Nat.cast_one, div_one]
  | succ n ih =>
    intro g hg
    have ha : 0 ≤ 1 - (1 / 2 : ℝ) ^ K := by
      have : (1 / 2 : ℝ) ^ K ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      linarith
    have step := E_obind_ge (unifCapped (w := w) (N + 1) L K) (fun v => obind (drawVec N L K n) fun f =>
        ret (some (Fin.cons (⟨v % (N + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩ : Fin (N + 1)) f))) g hg
      (1 - (1 / 2 : ℝ) ^ K) (range (N + 1))
      (fun f hf => E_unifCapped_ge (N + 1) L (Nat.succ_pos _) hNL hL2 hL f hf K)
    refine le_trans ?_ step
    rw [avg_fin_succ_pi, pow_succ, mul_comm ((1 - (1 / 2 : ℝ) ^ K) ^ n), mul_assoc]
    apply mul_le_mul_of_nonneg_left _ ha
    unfold avg
    rw [mul_div_assoc', mul_sum]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    refine sum_le_sum fun v _ => ?_
    have := E_obind_ge (drawVec (w := w) N L K n)
      (fun f => ret (some (Fin.cons (⟨v % (N + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩ : Fin (N + 1)) f)))
      g hg ((1 - (1 / 2 : ℝ) ^ K) ^ n) univ (fun f hf => ih f hf)
    simpa [avg] using this

/-- Bad vectors (plus a capped-draw failure) have probability at most `(1 - fac) + D`. -/
theorem drawVec_bad_le (N L K : ℕ) (hNL : N + 1 ≤ 2 ^ L) (hL2 : 2 ^ L ≤ 2 * (N + 1)) (hL : L ≤ w)
    (n : ℕ) (Bad : (Fin n → Fin (N + 1)) → Prop) [DecidablePred Bad] (D : ℝ)
    (hD : (((univ : Finset (Fin n → Fin (N + 1))).filter Bad).card : ℝ) ≤ D * ((N : ℝ) + 1) ^ n) :
    E (drawVec (w := w) N L K n) (fun o => match o with | none => (1 : ℝ) | some u => if Bad u then 1 else 0)
      ≤ (1 - (1 - (1 / 2 : ℝ) ^ K) ^ n) + D := by
  set fac := (1 - (1 / 2 : ℝ) ^ K) ^ n with hfac
  have hK1 : (1 / 2 : ℝ) ^ K ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hK0 : 0 ≤ (1 / 2 : ℝ) ^ K := by positivity
  have hf0 : 0 ≤ fac := pow_nonneg (by linarith) _
  have hf1 : fac ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
  let good : Option (Fin n → Fin (N + 1)) → ℝ := fun o => match o with | none => 0 | some u => if Bad u then 0 else 1
  have hgood0 : ∀ o, 0 ≤ good o := fun o => by cases o <;> simp only [good] <;> (try split_ifs) <;> norm_num
  have hlow := E_drawVec_ge (w := w) N L K hNL hL2 hL n good hgood0
  have heq : (fun o : Option (Fin n → Fin (N + 1)) => match o with | none => (1 : ℝ) | some u => if Bad u then 1 else 0)
      = fun o => 1 - good o := by
    funext o; cases o <;> simp only [good] <;> (try split_ifs) <;> norm_num
  rw [heq, E_sub, E_const]
  have hpos : (0 : ℝ) < ((N : ℝ) + 1) ^ n := by positivity
  have hcard : ((univ : Finset (Fin n → Fin (N + 1))).card : ℝ) = ((N : ℝ) + 1) ^ n := by
    rw [card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]; push_cast; ring
  have hsplit : ∑ u : Fin n → Fin (N + 1), good (some u) +
      (((univ : Finset (Fin n → Fin (N + 1))).filter Bad).card : ℝ) = ((N : ℝ) + 1) ^ n := by
    rw [← hcard, ← Finset.sum_boole, ← sum_add_distrib, card_eq_sum_ones, Nat.cast_sum]
    refine sum_congr rfl fun u _ => ?_
    simp only [good]; split_ifs <;> norm_num
  have havg : avg (univ : Finset (Fin n → Fin (N + 1))) (fun u => good (some u)) ≥ 1 - D := by
    unfold avg; rw [hcard, ge_iff_le, le_div_iff₀ hpos]; nlinarith
  have hD0 : 0 ≤ D := by
    have : (0 : ℝ) ≤ D * ((N : ℝ) + 1) ^ n := le_trans (Nat.cast_nonneg _) hD
    exact nonneg_of_mul_nonneg_left this hpos
  have : fac - D ≤ fac * avg (univ : Finset (Fin n → Fin (N + 1))) (fun u => good (some u)) := by
    nlinarith [mul_le_mul_of_nonneg_left havg hf0]
  linarith

/-- Isolation as a program: drawn tie weights leave a nonempty family without a unique minimum with probability
at most `(1 - fac) + n/(N+1)`. -/
theorem drawVec_isolation (N L K : ℕ) (hNL : N + 1 ≤ 2 ^ L) (hL2 : 2 ^ L ≤ 2 * (N + 1)) (hL : L ≤ w)
    (n : ℕ) (F : Finset (Finset (Fin n))) (hF : F.Nonempty) [DecidablePred
      (fun u : Fin n → Fin (N + 1) => ¬ ∃ I ∈ F, ∀ J ∈ F, tw u J ≤ tw u I → J = I)] :
    E (drawVec (w := w) N L K n) (fun o => match o with | none => (1 : ℝ) | some u => if ¬ ∃ I ∈ F, ∀ J ∈ F, tw u J ≤ tw u I → J = I then 1 else 0)
      ≤ (1 - (1 - (1 / 2 : ℝ) ^ K) ^ n) + n / ((N : ℝ) + 1) := by
  apply drawVec_bad_le N L K hNL hL2 hL n _ _
  have h := isolation (N := N + 1) F hF
  have hN : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  calc ((((univ : Finset (Fin n → Fin (N + 1))).filter
        fun u => ¬ ∃ I ∈ F, ∀ J ∈ F, tw u J ≤ tw u I → J = I).card : ℕ) : ℝ)
      ≤ ((n * (N + 1) ^ (n - 1) : ℕ) : ℝ) := by
        exact_mod_cast (by convert h)
    _ ≤ n / ((N : ℝ) + 1) * ((N : ℝ) + 1) ^ n := by
        rcases Nat.eq_zero_or_pos n with h0 | h0
        · subst h0; simp
        · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
          push_cast
          apply le_of_eq
          field_simp
          ring

end SS.Fast

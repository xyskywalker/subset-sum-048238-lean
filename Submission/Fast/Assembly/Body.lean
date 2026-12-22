import Submission.Fast.Assembly.Top

/-!
# The body for a tie vector and a prime: every target, and its error averaged over the primes

`bodyRun`: for a prime `P`, every target `j ≤ n N` with its checksum program `chk P j` and carry stages `st P j r`.
`body_err`: if each checksum errs at most `EC` and each carry stage, averaged over the primes, at most `ES`, the body
errs on average at most `(n N + 1)(EC + n ES)`, as long as the lightest solution is unique.
-/

open Finset SS.Prob SS.Prob.Prog SS.Fast.Checksum

namespace SS.Fast

variable {w : ℕ}

theorem avg_add' {β : Type*} (s : Finset β) (f g : β → ℝ) : avg s (fun x => f x + g x) = avg s f + avg s g := by
  unfold avg; rw [sum_add_distrib, add_div]

theorem avg_const' {β : Type*} (s : Finset β) (hs : s.Nonempty) (c : ℝ) : avg s (fun _ => c) = c := by
  unfold avg; rw [sum_const, nsmul_eq_mul]; field_simp [(show (s.card : ℝ) ≠ 0 by exact_mod_cast hs.card_pos.ne')]

theorem avg_list_sum {β ι : Type*} (s : Finset β) (L : List ι) (f : β → ι → ℝ) :
    avg s (fun x => (L.map (f x)).sum) = (L.map fun j => avg s (fun x => f x j)).sum := by
  induction L with
  | nil => unfold avg; simp
  | cons j L ih => simp only [List.map_cons, List.sum_cons]; rw [avg_add', ih]

theorem avg_le_avg' {β : Type*} (s : Finset β) (f g : β → ℝ) (h : ∀ x ∈ s, f x ≤ g x) : avg s f ≤ avg s g := by
  unfold avg; exact div_le_div_of_nonneg_right (sum_le_sum h) (Nat.cast_nonneg _)

theorem list_sum_le_const {ι : Type*} (L : List ι) (f : ι → ℝ) (c : ℝ) (h : ∀ j ∈ L, f j ≤ c) :
    (L.map f).sum ≤ L.length * c := by
  induction L with
  | nil => simp
  | cons j L ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    have := ih fun i hi => h i (List.mem_cons_of_mem _ hi)
    have := h j List.mem_cons_self
    push_cast; linarith

open Classical in
theorem stageOK_le_wrong {n : ℕ} (c : Fin n → ℤ) (P : ℕ) (t : ℤ) (r : ℕ) (p : Prog (BitVec w) (TOut n))
    (hp : AllQ p (fun o => o ≠ .fail)) :
    E p (fun o => if StageOK c P t r o then 0 else 1) ≤
      E p (fun o => if stageWrong c (P : ℤ) t (t % P + r * P) o then 1 else 0) := by
  refine E_mono_allQ _ _ hp fun o ho => ?_
  unfold StageOK
  by_cases hw : stageWrong c (P : ℤ) t (t % P + r * P) o
  · simp only [hw, not_true_eq_false, false_and, if_false, if_true]; norm_num
  · simp [hw, ho]

section
variable {n : ℕ} (Nv : ℕ) {Φ : ℕ → Type}

/-- Every target for the prime `P`. -/
def bodyRun (chk : (P : ℕ) → ℕ → Prog (BitVec w) (Option (Φ P × ℂ)))
    (st : ℕ → ℕ → ℕ → Prog (BitVec w) (TOut n)) (toφ : (P : ℕ) → Φ P → Fin n → ZMod P)
    (dec : (P : ℕ) → (Fin n → ZMod P) → ℂ → Finset (Finset (Fin n)) → Bool) (P : ℕ) : Prog (BitVec w) Bool :=
  if h : P = 0 then ret false else
    haveI : NeZero P := ⟨h⟩
    allRun Nv n fun j => targetRun (chk P j) (st P j) (toφ P) (dec P)

open Classical in
theorem body_err (hn : 0 < n) (a : Fin n → ℤ) (u : Fin n → Fin (Nv + 1)) (s : ℤ) (hiso : ¬ IsoBad a s u)
    (chk : (P : ℕ) → ℕ → Prog (BitVec w) (Option (Φ P × ℂ)))
    (st : ℕ → ℕ → ℕ → Prog (BitVec w) (TOut n)) (toφ : (P : ℕ) → Φ P → Fin n → ZMod P)
    (dec : (P : ℕ) → (Fin n → ZMod P) → ℂ → Finset (Finset (Fin n)) → Bool)
    (L0 k0 : ℕ) (hne : (primeSet L0 k0).Nonempty) (hP0 : ∀ P ∈ primeSet L0 k0, P ≠ 0)
    (hdec : ∀ P [NeZero P], DecSpec (dec P))
    (hfail : ∀ P j r, AllQ (st P j r) (fun o => o ≠ .fail))
    (EC : ℝ) (hC : ∀ P [NeZero P], P ∈ primeSet L0 k0 → ∀ j ≤ n * Nv,
      E (chk P j) (fun o => o.elim 1 (fun r =>
        if ‖r.2 - Vc (fun i => ((cOf Nv a u i : ℤ) : ZMod P)) (toφ P r.1) ((tOf n Nv s j : ℤ) : ZMod P)‖ < 1 / 4
        then 0 else 1)) ≤ EC)
    (ES : ℝ) (hS : ∀ j ≤ n * Nv, ∀ r < n, avg (primeSet L0 k0) (fun P => E (st P j r) (fun o =>
        if stageWrong (cOf Nv a u) (P : ℤ) (tOf n Nv s j) (tOf n Nv s j % P + r * P) o then 1 else 0)) ≤ ES) :
    avg (primeSet L0 k0) (fun P => E (bodyRun Nv chk st toφ dec P) (wrongInd a s)) ≤
      ((n * Nv + 1 : ℕ) : ℝ) * (EC + n * ES) := by
  set c := cOf Nv a u
  set e : ℕ → ℕ → ℕ → ℝ := fun P j r => E (st P j r) (fun o =>
    if stageWrong c (P : ℤ) (tOf n Nv s j) (tOf n Nv s j % P + r * P) o then 1 else 0) with he
  have hiso' : (univ.filter fun I : Finset (Fin n) => ∑ i ∈ I, a i = s).Nonempty →
      ∃ I ∈ univ.filter (fun I : Finset (Fin n) => ∑ i ∈ I, a i = s),
        ∀ J ∈ univ.filter (fun I : Finset (Fin n) => ∑ i ∈ I, a i = s), tw u J ≤ tw u I → J = I := by
    intro hF; by_contra hno; exact hiso ⟨hF, hno⟩
  have hP : ∀ P ∈ primeSet L0 k0, E (bodyRun Nv chk st toφ dec P) (wrongInd a s) ≤
      ((List.range (n * Nv + 1)).map fun j => EC + ((List.range n).map (e P j)).sum).sum := by
    intro P hPm
    haveI : NeZero P := ⟨hP0 P hPm⟩
    unfold bodyRun
    rw [dif_neg (hP0 P hPm)]
    have := allRun_err (w := w) Nv a u s _ hiso' (fun j => EC + ((List.range n).map (e P j)).sum) (fun j hj => by
      have hj' : j ≤ n * Nv := by rw [List.mem_range] at hj; omega
      exact targetRun_err hn c (tOf n Nv s j) (dec P) (hdec P) (chk P j) (st P j) (toφ P) EC (hC P hPm j hj')
        (e P j) fun r _ => stageOK_le_wrong c P (tOf n Nv s j) r (st P j r) (hfail P j r))
    unfold wrongInd; exact this
  calc avg (primeSet L0 k0) (fun P => E (bodyRun Nv chk st toφ dec P) (wrongInd a s))
      ≤ avg (primeSet L0 k0) (fun P =>
          ((List.range (n * Nv + 1)).map fun j => EC + ((List.range n).map (e P j)).sum).sum) :=
        avg_le_avg' _ _ _ hP
    _ = ((List.range (n * Nv + 1)).map fun j =>
          EC + ((List.range n).map fun r => avg (primeSet L0 k0) fun P => e P j r).sum).sum := by
        rw [avg_list_sum]
        congr 1; refine List.map_congr_left fun j _ => ?_
        rw [avg_add', avg_const' _ hne, avg_list_sum]
    _ ≤ ((List.range (n * Nv + 1)).length : ℝ) * (EC + (List.range n).length * ES) := by
        apply list_sum_le_const
        intro j hj
        have hj' : j ≤ n * Nv := by rw [List.mem_range] at hj; omega
        have := list_sum_le_const (List.range n) (fun r => avg (primeSet L0 k0) fun P => e P j r) ES
          (fun r hr => hS j hj' r (List.mem_range.1 hr))
        linarith
    _ = _ := by simp

end

end SS.Fast

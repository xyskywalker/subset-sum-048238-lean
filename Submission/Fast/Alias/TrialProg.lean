import Submission.Fast.Prob.Flip
import Submission.Fast.Alias.PrimeDraw
import Submission.Fast.Alias.Trial

/-!
# One alias trial as a randomized program, and repetition

`trialDraw` draws `(M, F, k, p', j')` with the samplers; `E_trialDraw_ge` bounds its expectation of a
nonnegative test from below by the nested uniform average of `trialP`, times the sampler success factor.
`iterP` repeats a program; `Pr_none_iter`: if each run hits `S` with probability ≥ q, all `N` runs miss with
probability ≤ (1 - q)^N.
-/

open Finset SS.Prob SS.Prob.Prog

namespace SS.Fast

variable {w : ℕ}

/-- Bind on an optional result: a failure stays a failure. -/
def obind {α β : Type} (p : Prog (BitVec w) (Option α)) (k : α → Prog (BitVec w) (Option β)) :
    Prog (BitVec w) (Option β) :=
  Prog.bind p fun o => match o with
    | none => ret none
    | some x => k x

theorem E_obind_ge {α β : Type} (p : Prog (BitVec w) (Option α)) (k : α → Prog (BitVec w) (Option β))
    (g : Option β → ℝ) (hg : ∀ o, 0 ≤ g o) (a : ℝ) (s : Finset α)
    (hp : ∀ f : Option α → ℝ, (∀ o, 0 ≤ f o) → a * avg s (fun x => f (some x)) ≤ E p f) :
    a * avg s (fun x => E (k x) g) ≤ E (obind p k) g := by
  unfold obind
  rw [E_bind]
  have := hp (fun o => E (match o with | none => ret none | some x => k x) g)
    (fun o => E_nonneg _ fun b => hg b)
  simpa using this

theorem bitsFor_le_of (c L : ℕ) (h1 : 1 ≤ c) (hL : 1 ≤ L) (hc : c ≤ 2 ^ L) : bitsFor c ≤ L := by
  unfold bitsFor
  by_cases h0 : c - 1 = 0
  · rw [h0]; simp; omega
  · have : (c - 1).log2 < L := (Nat.log2_lt h0).mpr (by omega)
    omega

/-- One alias trial's random choices. -/
def trialDraw (n m h L' k' K : ℕ) :
    Prog (BitVec w) (Option (Finset (Fin n) × Finset (Fin n) × ℕ × ℕ × ℕ)) :=
  obind (pickSub (range n) m K) fun M =>
    Prog.bind (flipSub n) fun F =>
      obind (unifCapped (h + 1) (bitsFor (h + 1)) K) fun k =>
        obind (primeDraw L' k' K) fun p' =>
          obind (unifCapped p' (bitsFor p') K) fun j' =>
            ret (some (toFin n M, toFin n F, k, p', j'))

/-- The sampler success factor of a trial. -/
noncomputable def trialFac (m L' k' K : ℕ) : ℝ :=
  (1 - (1 / 2 : ℝ) ^ K) ^ (m + 2) *
    (1 - ((2 ^ (L' + k') - (primeSet L' k').card : ℝ) / 2 ^ (L' + k')) ^ K)

theorem E_trialDraw_ge (n m h L' k' K : ℕ) (hmn : m ≤ n) (hw1 : 1 ≤ w)
    (hwn : ∀ c, c ≤ n → bitsFor c ≤ w) (hwh : bitsFor (h + 1) ≤ w) (hw' : L' + k' ≤ w)
    (hL' : 2 ≤ L') (hk' : 2 * (L' + k') ≤ 2 ^ k')
    (g : Option (Finset (Fin n) × Finset (Fin n) × ℕ × ℕ × ℕ) → ℝ) (hg : ∀ o, 0 ≤ g o) :
    trialFac m L' k' K *
      avg ((univ : Finset (Fin n)).powersetCard m) (fun M => avg (univ : Finset (Fin n)).powerset fun F =>
        avg (range (h + 1)) fun k => avg (primeSet L' k') fun p' => avg (range p') fun j' =>
          g (some (M, F, k, p', j'))) ≤
      E (trialDraw (w := w) n m h L' k' K) g := by
  set a := (1 - (1 / 2 : ℝ) ^ K)
  set b := (1 - ((2 ^ (L' + k') - (primeSet L' k').card : ℝ) / 2 ^ (L' + k')) ^ K)
  have ha : 0 ≤ a := by
    have : (1 / 2 : ℝ) ^ K ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    simp only [a]; linarith
  have hb : 0 ≤ b := by
    have hc : ((primeSet L' k').card : ℝ) ≤ 2 ^ (L' + k') := by
      have : (primeSet L' k').card ≤ 2 ^ (L' + k') := by
        have hsub : primeSet L' k' ⊆ (Finset.Ioc (2 ^ L') (2 ^ (L' + k'))) := by
          intro p hp; have hp := mem_primeSet hp; exact mem_Ioc.mpr ⟨hp.2.1, hp.2.2⟩
        have := card_le_card hsub
        rw [Nat.card_Ioc] at this; exact this.trans (Nat.sub_le _ _)
      exact_mod_cast this
    have h0 : 0 ≤ ((2 ^ (L' + k') - (primeSet L' k').card : ℝ) / 2 ^ (L' + k')) := by
      apply div_nonneg (by linarith) (by positivity)
    have h1 : ((2 ^ (L' + k') - (primeSet L' k').card : ℝ) / 2 ^ (L' + k')) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) (primeSet L' k').card]
    have := pow_le_one₀ h0 h1 (n := K)
    simp only [b]; linarith
  -- innermost: j'
  have hJ : ∀ M F k p', p' ∈ primeSet L' k' →
      a * avg (range p') (fun j' => g (some (toFin n M, toFin n F, k, p', j'))) ≤
        E (obind (unifCapped (w := w) p' (bitsFor p') K) fun j' =>
          ret (some (toFin n M, toFin n F, k, p', j'))) g := by
    intro M F k p' hp
    have hp := mem_primeSet hp
    have hp1 : 1 ≤ p' := hp.1.one_lt.le
    have hle : p' ≤ 2 ^ (L' + k') := hp.2.2
    have hbits : bitsFor p' ≤ w := (bitsFor_le_of p' (L' + k') hp1 (by omega) hle).trans hw'
    have := E_obind_ge (unifCapped (w := w) p' (bitsFor p') K)
      (fun j' => ret (some (toFin n M, toFin n F, k, p', j'))) g hg a (range p')
      (fun f hf => E_unifCapped_ge p' (bitsFor p') hp1 (bitsFor_le _) (bitsFor_ge _ hp1) hbits f hf K)
    simpa [E_ret] using this
  -- p'
  have hP : ∀ M F k, a * b * avg (primeSet L' k') (fun p' => avg (range p') fun j' =>
        g (some (toFin n M, toFin n F, k, p', j'))) ≤
      E (obind (primeDraw (w := w) L' k' K) fun p' => obind (unifCapped p' (bitsFor p') K) fun j' =>
          ret (some (toFin n M, toFin n F, k, p', j'))) g := by
    intro M F k
    have := E_obind_ge (primeDraw (w := w) L' k' K) (fun p' => obind (unifCapped p' (bitsFor p') K) fun j' =>
          ret (some (toFin n M, toFin n F, k, p', j'))) g hg b (primeSet L' k')
      (fun f hf => E_primeDraw_ge L' k' K hw' hL' hk' f hf)
    refine le_trans ?_ this
    rw [mul_comm a b, mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hb
    unfold avg
    rw [mul_div_assoc', mul_sum]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    exact sum_le_sum fun p' hp' => hJ M F k p' hp'
  -- k
  have hK : ∀ M F, a * (a * b) * avg (range (h + 1)) (fun k => avg (primeSet L' k') fun p' => avg (range p') fun j' =>
        g (some (toFin n M, toFin n F, k, p', j'))) ≤
      E (obind (unifCapped (w := w) (h + 1) (bitsFor (h + 1)) K) fun k => obind (primeDraw L' k' K) fun p' =>
          obind (unifCapped p' (bitsFor p') K) fun j' => ret (some (toFin n M, toFin n F, k, p', j'))) g := by
    intro M F
    have := E_obind_ge (unifCapped (w := w) (h + 1) (bitsFor (h + 1)) K) (fun k => obind (primeDraw L' k' K) fun p' =>
          obind (unifCapped p' (bitsFor p') K) fun j' => ret (some (toFin n M, toFin n F, k, p', j'))) g hg a (range (h + 1))
      (fun f hf => E_unifCapped_ge (h + 1) _ (by omega) (bitsFor_le _) (bitsFor_ge _ (by omega)) hwh f hf K)
    refine le_trans ?_ this
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ ha
    unfold avg
    rw [mul_div_assoc', mul_sum]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    exact sum_le_sum fun k _ => hP M F k
  -- F
  have hF : ∀ M, a * (a * b) * avg (range n).powerset (fun F => avg (range (h + 1)) fun k =>
        avg (primeSet L' k') fun p' => avg (range p') fun j' => g (some (toFin n M, toFin n F, k, p', j'))) ≤
      E (Prog.bind (flipSub (w := w) n) fun F => obind (unifCapped (h + 1) (bitsFor (h + 1)) K) fun k =>
          obind (primeDraw L' k' K) fun p' => obind (unifCapped p' (bitsFor p') K) fun j' =>
            ret (some (toFin n M, toFin n F, k, p', j'))) g := by
    intro M
    rw [E_bind, E_flipSub hw1]
    unfold avg
    rw [mul_div_assoc', mul_sum]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    exact sum_le_sum fun F _ => hK M F
  -- M
  have := E_obind_ge (pickSub (w := w) (range n) m K) (fun M => Prog.bind (flipSub n) fun F =>
      obind (unifCapped (h + 1) (bitsFor (h + 1)) K) fun k => obind (primeDraw L' k' K) fun p' =>
        obind (unifCapped p' (bitsFor p') K) fun j' => ret (some (toFin n M, toFin n F, k, p', j'))) g hg
      ((1 - (1 / 2 : ℝ) ^ K) ^ m) ((range n).powersetCard m)
      (fun f hf => E_pickSub_ge K n hwn m (range n) f hf (by simpa using hmn) (by simp))
  refine le_trans ?_ this
  have e1 : trialFac m L' k' K = a ^ m * (a * (a * b)) := by
    unfold trialFac; simp only [a, b]; ring
  rw [e1, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg ha _)
  rw [← avg_toFin_powersetCard n m]
  have hF' : ∀ M, a * (a * b) * avg (univ : Finset (Fin n)).powerset (fun F => avg (range (h + 1)) fun k =>
        avg (primeSet L' k') fun p' => avg (range p') fun j' => g (some (toFin n M, F, k, p', j'))) ≤
      E (Prog.bind (flipSub (w := w) n) fun F => obind (unifCapped (h + 1) (bitsFor (h + 1)) K) fun k =>
          obind (primeDraw L' k' K) fun p' => obind (unifCapped p' (bitsFor p') K) fun j' =>
            ret (some (toFin n M, toFin n F, k, p', j'))) g := by
    intro M
    rw [← avg_toFin_powerset n (fun F' => avg (range (h + 1)) fun k => avg (primeSet L' k') fun p' =>
      avg (range p') fun j' => g (some (toFin n M, F', k, p', j')))]
    exact hF M
  unfold avg
  rw [mul_div_assoc', mul_sum]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact sum_le_sum fun M _ => hF' M

/-- Repeat a program `N` times, collecting the results. -/
def iterP {β : Type} (p : Prog (BitVec w) β) : ℕ → Prog (BitVec w) (List β)
  | 0 => ret []
  | N + 1 => Prog.bind p fun x => Prog.bind (iterP p N) fun xs => ret (x :: xs)

theorem Pr_none_iter {β : Type} (p : Prog (BitVec w) β) (S : β → Prop) [DecidablePred S] (q : ℝ)
    (hq : q ≤ E p (fun x => if S x then 1 else 0)) :
    ∀ N : ℕ, E (iterP p N) (fun xs => if ∀ x ∈ xs, ¬ S x then 1 else 0) ≤ (1 - q) ^ N := by
  intro N
  induction N with
  | zero => simp [iterP, E_ret]
  | succ N ih =>
    simp only [iterP, E_bind, E_ret]
    have hpt : ∀ x, E (iterP p N) (fun xs => if ∀ y ∈ x :: xs, ¬ S y then (1 : ℝ) else 0) ≤
        (1 - (if S x then 1 else 0)) * (1 - q) ^ N := by
      intro x
      by_cases hx : S x
      · simp [hx, E_zero]
      · simp only [hx, if_false, sub_zero, one_mul]
        refine le_trans (le_of_eq ?_) ih
        congr 1; funext xs
        simp [hx]
    calc E p (fun x => E (iterP p N) (fun xs => if ∀ y ∈ x :: xs, ¬ S y then (1 : ℝ) else 0))
        ≤ E p (fun x => (1 - (if S x then 1 else 0)) * (1 - q) ^ N) := E_mono _ hpt
      _ = (1 - E p (fun x => if S x then 1 else 0)) * (1 - q) ^ N := by
          rw [show (fun x => (1 - (if S x then (1 : ℝ) else 0)) * (1 - q) ^ N) =
            fun x => (1 - q) ^ N * 1 - (1 - q) ^ N * (if S x then (1 : ℝ) else 0) from by funext x; ring]
          rw [E_sub, E_smul, E_smul, E_const]; ring
      _ ≤ (1 - q) * (1 - q) ^ N := by
          by_cases hN : 0 ≤ (1 - q) ^ N
          · exact mul_le_mul_of_nonneg_right (by linarith) hN
          · -- (1-q)^N < 0 is impossible to use; handle via ih with nonneg expectation
            have h0 : 0 ≤ E (iterP p N) (fun xs => if ∀ x ∈ xs, ¬ S x then (1 : ℝ) else 0) :=
              E_nonneg _ fun _ => by split_ifs <;> norm_num
            exact absurd (h0.trans ih) hN
      _ = (1 - q) ^ (N + 1) := by ring

end SS.Fast

import Submission.Fast.Alias.Final
import Submission.Fast.Preliminary

/-!
# The preliminary search as a randomized program

Draw a uniform `⌊n/2⌋`-subset `V`; the deterministic part (any `out` meeting `PrelimSpec`) either answers
exactly, or gives up, which it may only do when the distinct subset sums of `V` or of `Vᶜ` exceed `cap`.
`prelim_none_le`: if the mean deficiency over `⌊n/2⌋`-subsets is at least `a > b` and `2^(⌈n/2⌉ - b) ≤ cap`,
the search gives up with probability at most `(1 - (1-2^{-K})^{⌊n/2⌋}) + n/(a-b)²`.
-/

open Finset SS.Prob SS.Prob.Prog

namespace SS.Fast

variable {w : ℕ}

theorem avg_mono_le {α : Type*} [DecidableEq α] (G : Finset α) (f : Finset α → ℝ)
    (hmono : ∀ W ⊆ G, ∀ i ∈ G, i ∉ W → f W ≤ f (insert i W)) (q : ℕ) :
    ∀ r, q + r ≤ G.card → avg (G.powersetCard q) f ≤ avg (G.powersetCard (q + r)) f := by
  intro r
  induction r with
  | zero => intro _; rfl
  | succ r ih =>
    intro h
    exact (ih (by omega)).trans (avg_mono G f hmono (q + r) (by omega))

theorem card_filter_compl {n : ℕ} (k : ℕ) (hk : k ≤ n) (p : Finset (Fin n) → Prop) [DecidablePred p] :
    (((univ : Finset (Fin n)).powersetCard k).filter fun V => p Vᶜ).card =
      (((univ : Finset (Fin n)).powersetCard (n - k)).filter p).card := by
  apply card_bij (fun V _ => Vᶜ)
  · intro V hV
    simp only [mem_filter, mem_powersetCard, subset_univ, true_and] at hV ⊢
    refine ⟨?_, hV.2⟩
    rw [card_compl, Fintype.card_fin, hV.1]
  · intro V _ W _ h; exact compl_injective h
  · intro W hW
    simp only [mem_filter, mem_powersetCard, subset_univ, true_and] at hW
    refine ⟨Wᶜ, ?_, compl_compl W⟩
    simp only [mem_filter, mem_powersetCard, subset_univ, true_and, compl_compl]
    refine ⟨?_, hW.2⟩
    rw [card_compl, Fintype.card_fin, hW.1]; omega

/-- Few balanced splits have a low-deficiency side. -/
theorem split_low_frac {n : ℕ} (c : Fin n → ℤ) (k : ℕ) (hk : 2 * k ≤ n) (a b : ℝ) (hab : b < a)
    (hmean : a ≤ avg ((univ : Finset (Fin n)).powersetCard k) (defi c)) :
    avg ((univ : Finset (Fin n)).powersetCard k) (fun V => if defi c V < b ∨ defi c Vᶜ < b then 1 else 0) ≤
      n / (a - b) ^ 2 := by
  classical
  have hpos : (0 : ℝ) < (a - b) ^ 2 := by nlinarith
  have hN : (0 : ℝ) < ((univ : Finset (Fin n)).powersetCard k).card := by
    exact_mod_cast card_pos.mpr (powersetCard_nonempty.mpr (by simp; omega))
  have hN' : ((univ : Finset (Fin n)).powersetCard (n - k)).card = ((univ : Finset (Fin n)).powersetCard k).card := by
    rw [card_powersetCard, card_powersetCard, card_univ, Fintype.card_fin, Nat.choose_symm (show k ≤ n by omega)]
  -- side V
  have h1 := low_defi_count c univ k a b hab hmean
  -- side Vᶜ
  have hmean' : a ≤ avg ((univ : Finset (Fin n)).powersetCard (n - k)) (defi c) := by
    refine hmean.trans ?_
    have := avg_mono_le univ (defi c) (fun W _ i _ hi => defi_mono c W i hi) k (n - 2 * k)
      (by simp; omega)
    rwa [show k + (n - 2 * k) = n - k by omega] at this
  have h2 := low_defi_count c univ (n - k) a b hab hmean'
  rw [← card_filter_compl k (by omega) (fun V => defi c V < b)] at h2
  rw [hN'] at h2
  unfold avg
  rw [div_le_div_iff₀ hN hpos]
  set N0 : ℝ := (((univ : Finset (Fin n)).powersetCard k).card : ℝ)
  set c1 : ℝ := ((((univ : Finset (Fin n)).powersetCard k).filter fun V => defi c V < b).card : ℝ)
  set c2 : ℝ := ((((univ : Finset (Fin n)).powersetCard k).filter fun V => defi c Vᶜ < b).card : ℝ)
  have hsum : (∑ V ∈ (univ : Finset (Fin n)).powersetCard k,
      (fun V => if defi c V < b ∨ defi c Vᶜ < b then (1 : ℝ) else 0) V) ≤ c1 + c2 := by
    simp only [c1, c2]
    rw [card_filter, card_filter]; push_cast
    rw [← sum_add_distrib]
    refine sum_le_sum fun V _ => ?_
    by_cases h1 : defi c V < b <;> by_cases h2 : defi c Vᶜ < b <;> simp [h1, h2]
  have hk' : ((n - k : ℕ) : ℝ) = (n : ℝ) - k := by push_cast [show k ≤ n by omega]; ring
  rw [hk'] at h2
  calc (∑ V ∈ (univ : Finset (Fin n)).powersetCard k,
        (fun V => if defi c V < b ∨ defi c Vᶜ < b then (1 : ℝ) else 0) V) * (a - b) ^ 2
      ≤ (c1 + c2) * (a - b) ^ 2 := mul_le_mul_of_nonneg_right hsum hpos.le
    _ ≤ N0 * k + N0 * ((n : ℝ) - k) := by rw [add_mul]; exact add_le_add h1 h2
    _ = n * N0 := by ring

/-- A large support means a low deficiency. -/
theorem defi_lt_of_card {n : ℕ} (c : Fin n → ℤ) (V : Finset (Fin n)) (cap : ℕ) (b : ℝ)
    (hcap : (2 : ℝ) ^ ((V.card : ℝ) - b) ≤ cap) (h : cap < (supp c V).card) : defi c V < b := by
  unfold defi
  have h0 : (0 : ℝ) < (2 : ℝ) ^ ((V.card : ℝ) - b) := by positivity
  have hlt : (2 : ℝ) ^ ((V.card : ℝ) - b) < (supp c V).card := lt_of_le_of_lt hcap (by exact_mod_cast h)
  have := Real.logb_lt_logb (by norm_num : (1 : ℝ) < 2) h0 hlt
  rw [Real.logb_rpow (by norm_num) (by norm_num)] at this
  linarith

/-- The preliminary search. -/
def prelimRun (n K : ℕ) (out : Finset (Fin n) → Option Bool) : Prog (BitVec w) (Option Bool) :=
  Prog.bind (pickSub (range n) (n / 2) K) fun o => ret (match o with
    | none => none
    | some V => out (toFin n V))

/-- What its deterministic part must satisfy. -/
def PrelimSpec {n : ℕ} (a : Fin n → ℤ) (t : ℤ) (cap : ℕ) (out : Finset (Fin n) → Option Bool) : Prop :=
  ∀ V, (∀ r, out V = some r → (r = true ↔ ∃ I : Finset (Fin n), ∑ i ∈ I, a i = t)) ∧
    (out V = none → cap < (supp a V).card ∨ cap < (supp a Vᶜ).card)

theorem prelim_valid {n : ℕ} (a : Fin n → ℤ) (t : ℤ) (cap K : ℕ) (out : Finset (Fin n) → Option Bool)
    (hout : PrelimSpec a t cap out) :
    AllQ (prelimRun (w := w) n K out) (fun o => ∀ r, o = some r → (r = true ↔ ∃ I : Finset (Fin n), ∑ i ∈ I, a i = t)) := by
  unfold prelimRun
  refine allQ_bind _ _ _ _ (allQ_true _) fun o _ => allQ_ret _ _ ?_
  cases o with
  | none => intro r h; simp at h
  | some V => exact (hout _).1

theorem prelim_none_le {n : ℕ} (a : Fin n → ℤ) (t : ℤ) (cap K : ℕ) (out : Finset (Fin n) → Option Bool)
    (hout : PrelimSpec a t cap out) (hwn : ∀ c, c ≤ n → bitsFor c ≤ w)
    (A B : ℝ) (hAB : B < A) (hmean : A ≤ avg ((univ : Finset (Fin n)).powersetCard (n / 2)) (defi a))
    (hcap : (2 : ℝ) ^ (((n - n / 2 : ℕ) : ℝ) - B) ≤ cap) :
    E (prelimRun (w := w) n K out) (fun o => if o = none then 1 else 0) ≤
      (1 - (1 - (1 / 2 : ℝ) ^ K) ^ (n / 2)) + n / (A - B) ^ 2 := by
  classical
  unfold prelimRun
  rw [E_bind]
  simp only [E_ret]
  set fac := (1 - (1 / 2 : ℝ) ^ K) ^ (n / 2)
  have hf1 : fac ≤ 1 := by
    have h1 : (1 / 2 : ℝ) ^ K ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have h0 : (0 : ℝ) ≤ (1 / 2) ^ K := by positivity
    exact pow_le_one₀ (by linarith) (by linarith)
  -- lower bound on the probability of an answer
  set g : Option (Finset ℕ) → ℝ := fun o => match o with
    | none => 0
    | some V => if out (toFin n V) = none then 0 else 1
  have hg : ∀ o, 0 ≤ g o := fun o => by cases o <;> simp [g]; split_ifs <;> norm_num
  have hlow := E_pickSub_ge (w := w) K n hwn (n / 2) (range n) g hg (by simp; omega) (by simp)
  have hsum : ∀ o : Option (Finset ℕ), (if (match o with | none => none | some V => out (toFin n V)) = none
      then (1 : ℝ) else 0) = 1 - g o := by
    intro o; cases o with
    | none => simp [g]
    | some V => simp only [g]; split_ifs <;> norm_num
  rw [show (fun o : Option (Finset ℕ) => if (match o with | none => none | some V => out (toFin n V)) = none
      then (1 : ℝ) else 0) = fun o => 1 - g o from funext hsum, E_sub, E_const]
  -- the uniform average of g
  have havg : avg ((range n).powersetCard (n / 2)) (fun S => g (some S)) ≥
      1 - n / (A - B) ^ 2 := by
    have e : avg ((range n).powersetCard (n / 2)) (fun S => g (some S)) =
        avg ((univ : Finset (Fin n)).powersetCard (n / 2)) (fun V => if out V = none then 0 else 1) := by
      rw [← avg_toFin_powersetCard n (n / 2) (fun V => if out V = none then (0 : ℝ) else 1)]
    rw [e]
    have hfrac := split_low_frac a (n / 2) (by omega) A B hAB hmean
    have hpt : ∀ V ∈ (univ : Finset (Fin n)).powersetCard (n / 2),
        1 - (if defi a V < B ∨ defi a Vᶜ < B then (1 : ℝ) else 0) ≤ if out V = none then 0 else 1 := by
      intro V hV
      have hVc : V.card = n / 2 := (mem_powersetCard.mp hV).2
      by_cases ho : out V = none
      · rw [if_pos ho]
        have hd : defi a V < B ∨ defi a Vᶜ < B := by
          rcases (hout V).2 ho with h | h
          · left
            apply defi_lt_of_card a V cap B _ h
            refine le_trans ?_ hcap
            apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
            rw [hVc]; have : n / 2 ≤ n - n / 2 := by omega
            have : ((n / 2 : ℕ) : ℝ) ≤ ((n - n / 2 : ℕ) : ℝ) := by exact_mod_cast this
            linarith
          · right
            apply defi_lt_of_card a Vᶜ cap B _ h
            refine le_trans (le_of_eq ?_) hcap
            rw [card_compl, Fintype.card_fin, hVc]
        rw [if_pos hd]; norm_num
      · rw [if_neg ho]; split_ifs <;> norm_num
    have := avg_le_avg _ _ _ hpt
    rw [avg_sub'] at this
    have hone : avg ((univ : Finset (Fin n)).powersetCard (n / 2)) (fun _ => (1 : ℝ)) = 1 := by
      unfold avg
      rw [sum_const, nsmul_eq_mul, mul_one]
      have : (0 : ℝ) < ((univ : Finset (Fin n)).powersetCard (n / 2)).card := by
        exact_mod_cast card_pos.mpr (powersetCard_nonempty.mpr (by simp; omega))
      field_simp
    rw [hone] at this
    linarith
  have hfac0 : 0 ≤ fac := by
    have : (1 / 2 : ℝ) ^ K ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    exact pow_nonneg (by linarith) _
  have hg1 : avg ((range n).powersetCard (n / 2)) (fun S => g (some S)) ≤ 1 := by
    apply avg_le_const _ _ _ (by norm_num); intro S _; simp only [g]; split_ifs <;> norm_num
  have : fac * (1 - n / (A - B) ^ 2) ≤ E (pickSub (w := w) (range n) (n / 2) K) g := by
    refine le_trans ?_ hlow
    exact mul_le_mul_of_nonneg_left havg hfac0
  have hnA : 0 ≤ (n : ℝ) / (A - B) ^ 2 := by positivity
  nlinarith

end SS.Fast

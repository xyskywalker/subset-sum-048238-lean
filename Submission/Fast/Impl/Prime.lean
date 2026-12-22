import Submission.Fast.Impl.Samp
import Submission.Fast.Alias.PrimeDraw

/-!
# Trial division on the machine

`trialCode`: with `c ≥ 2` in register `pC`, sets `uA` to `1` if `c` is prime and to `0` if not, trying the divisors
`2, 3, …` while `d² ≤ c`; at most `√c` passes of cost at most `12`.
-/

open SS.Prob SS.Prob.Prog

namespace SS.Fast.Impl

scoped notation "uA" => (78 : ℕ)
scoped notation "pC" => (80 : ℕ)
scoped notation "pD" => (81 : ℕ)
scoped notation "pS" => (82 : ℕ)
scoped notation "pR" => (83 : ℕ)
scoped notation "pG" => (84 : ℕ)

def trialBody : Stmt :=
  .seq (.op .mul pS pD pD)
    (.ite pC pS (clr pG) (.seq (.op .rem pR pC pD) (.ite 0 pR (inc pD) (.seq (clr pG) (clr uA)))))

def trialCode : Stmt :=
  .seq (.op .add pD 1 1) (.seq (.op .add pG 1 0) (.seq (.op .add uA 1 0) (.loop 0 pG trialBody)))

theorem prime_of_noDiv {c D : ℕ} (hc : 2 ≤ c) (hD : c < D * D) (h : ∀ e, 2 ≤ e → e < D → ¬ e ∣ c) : c.Prime := by
  by_contra hp
  have h1 := Nat.minFac_sq_le_self (by omega) hp
  have h2 := Nat.minFac_prime (n := c) (by omega)
  have h3 : c.minFac < D := by
    by_contra h4; rw [not_lt] at h4
    have := Nat.mul_le_mul h4 h4
    rw [sq] at h1; omega
  exact h _ h2.two_le h3 (Nat.minFac_dvd c)

theorem not_prime_of_dvd {c D : ℕ} (hD : 2 ≤ D) (hDD : D * D ≤ c) (h : D ∣ c) : ¬ c.Prime := by
  intro hp
  rcases hp.eq_one_or_self_of_dvd D h with h1 | h1
  · omega
  · subst h1
    have : D * 2 ≤ D * D := Nat.mul_le_mul_left _ hD
    omega

section
variable (E : Env)

theorem Ok.op' {o : Op} {i j k : ℕ} {σ σ' : St} (h : σ' = σ.set i (opv E.w o (σ.reg j) (σ.reg k))) :
    Ok E (.op o i j k) σ σ' 1 := h ▸ Ok.op o i j k σ

theorem sq_le_four (c D : ℕ) (hc : 2 ≤ c) (hD : D ≤ c.sqrt + 1) : D * D ≤ 4 * c := by
  have h1 := Nat.sqrt_le' c
  have h2 : c.sqrt ≤ c := Nat.sqrt_le_self c
  have h3 := Nat.mul_le_mul hD hD
  have : (c.sqrt + 1) * (c.sqrt + 1) = c.sqrt ^ 2 + 2 * c.sqrt + 1 := by ring
  omega

theorem trial_loop (c : ℕ) (hc : 2 ≤ c) (hw : 4 * c < 2 ^ E.w) :
    ∀ (j : ℕ) (σ : St), σ.reg 0 = 0 → σ.reg 1 = 1 → σ.reg pC = c → σ.reg pG = 1 → σ.reg uA = 1 →
      2 ≤ σ.reg pD → (∀ e, 2 ≤ e → e < σ.reg pD → ¬ e ∣ c) → σ.reg pD + j = c.sqrt + 1 →
      ∃ σ', Ok E (.loop 0 pG trialBody) σ σ' (12 * j + 12) ∧ σ'.pos = σ.pos ∧
        σ'.reg uA = (if c.Prime then 1 else 0) ∧ Frame [pD, pS, pR, pG, uA] σ σ' := by
  intro j
  induction j with
  | zero =>
    intro σ h0 h1 hC hG hA hD2 hnd hj
    generalize hDdef : σ.reg pD = D at *
    have hlt : c < D * D := by
      have := Nat.lt_succ_sqrt c
      rw [show D = c.sqrt.succ by omega]; exact this
    have hDw : D * D < 2 ^ E.w := lt_of_le_of_lt (sq_le_four c D hc (by omega)) hw
    have hpr : c.Prime := prime_of_noDiv hc hlt hnd
    have hB : Ok E trialBody σ ((σ.set pS (D * D)).set pG 0) 4 := by
      refine Ok.congr (Ok.seq (Ok.op .mul pS pD pD σ) (Ok.iteT ?_ (Ok.op .add pG 0 0 _))) ?_
      · simp [hDdef, opv_mul hDw, hC]; omega
      · simp [hDdef, opv_mul hDw, h0, opv_add (show 0 + 0 < 2 ^ E.w by omega)]
    refine ⟨_, Ok.mono (Ok.loop_step (by simp [hG, h0]) hB (Ok.loop_exit (by simp))) (by omega),
      by simp, by simp [hA, hpr], ⟨by simp, fun x hx => ?_⟩⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hx
    simp [hx.2.1, hx.2.2.2.1]
  | succ j ih =>
    intro σ h0 h1 hC hG hA hD2 hnd hj
    generalize hDdef : σ.reg pD = D at *
    have hle : D * D ≤ c := Nat.le_sqrt.mp (by omega)
    have hDw : D * D < 2 ^ E.w := by omega
    have hDc : D ≤ c := le_trans (Nat.le_mul_self D) hle
    by_cases hdv : c % D = 0
    · have hnp : ¬ c.Prime := not_prime_of_dvd hD2 hle (Nat.dvd_of_mod_eq_zero hdv)
      have hB : Ok E trialBody σ ((((σ.set pS (D * D)).set pR (c % D)).set pG 0).set uA 0) 8 := by
        refine Ok.congr (Ok.seq (Ok.op .mul pS pD pD σ) (Ok.iteF ?_ (Ok.seq (Ok.op .rem pR pC pD _)
          (Ok.iteF ?_ (Ok.seq (Ok.op .add pG 0 0 _) (Ok.op .add uA 0 0 _)))))) ?_
        · simp [hDdef, opv_mul hDw, hC]; omega
        · simp [hDdef, opv_rem, hC, h0, hdv]
        · simp [hDdef, opv_mul hDw, opv_rem, hC, h0, opv_add (show 0 + 0 < 2 ^ E.w by omega)]
      refine ⟨_, Ok.mono (Ok.loop_step (by simp [hG, h0]) hB (Ok.loop_exit (by simp))) (by omega),
        by simp, by simp [hnp], ⟨by simp, fun x hx => ?_⟩⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hx
      simp [hx.2.1, hx.2.2.1, hx.2.2.2.1, hx.2.2.2.2]
    · set σ3 := ((σ.set pS (D * D)).set pR (c % D)).set pD (D + 1) with hσ3
      have hB : Ok E trialBody σ σ3 7 := by
        refine Ok.congr (Ok.seq (Ok.op .mul pS pD pD σ) (Ok.iteF ?_ (Ok.seq (Ok.op .rem pR pC pD _)
          (Ok.iteT ?_ (Ok.op .add pD pD 1 _))))) ?_
        · simp [hDdef, opv_mul hDw, hC]; omega
        · simp [hDdef, opv_rem, hC, h0]; omega
        · simp [hDdef, hσ3, opv_mul hDw, opv_rem, hC, h1, opv_add (show D + 1 < 2 ^ E.w by omega)]
      obtain ⟨σ', h', hp', ha', hf'⟩ := ih σ3 (by simp [hσ3, h0]) (by simp [hσ3, h1]) (by simp [hσ3, hC])
        (by simp [hσ3, hG]) (by simp [hσ3, hA]) (by simp [hσ3, hDdef]; omega)
        (by
          intro e he1 he2 hd
          simp [hσ3, hDdef] at he2
          rcases Nat.lt_or_eq_of_le he2 with he | he
          · exact hnd e he1 he hd
          · subst he; exact hdv (Nat.mod_eq_zero_of_dvd hd))
        (by simp [hσ3, hDdef]; omega)
      refine ⟨σ', Ok.mono (Ok.loop_step (by simp [hG, h0]) hB h') (by omega), by rw [hp']; simp [hσ3], ha',
        Frame.trans ⟨by simp [hσ3], fun x hx => ?_⟩ hf'⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hx
      simp [hσ3, hx.1, hx.2.1, hx.2.2.1]

/-- Trial division: cost at most `12 √c + 17`. -/
theorem trial_code (c : ℕ) (hc : 2 ≤ c) (hw : 4 * c < 2 ^ E.w) (σ : St) (h0 : σ.reg 0 = 0) (h1 : σ.reg 1 = 1)
    (hC : σ.reg pC = c) :
    ∃ σ', Ok E trialCode σ σ' (12 * c.sqrt + 17) ∧ σ'.pos = σ.pos ∧
      σ'.reg uA = (if c.Prime then 1 else 0) ∧ Frame [pD, pS, pR, pG, uA] σ σ' := by
  have hw2 : 2 + 1 < 2 ^ E.w := by omega
  set σ3 := ((σ.set pD 2).set pG 1).set uA 1 with hσ3
  have hsq : 1 ≤ c.sqrt := Nat.le_sqrt.mpr (by omega)
  obtain ⟨σ', h', hp', ha', hf'⟩ := trial_loop E c hc hw (c.sqrt - 1) σ3 (by simp [hσ3, h0]) (by simp [hσ3, h1])
    (by simp [hσ3, hC]) (by simp [hσ3]) (by simp [hσ3]) (by simp [hσ3])
    (by intro e he1 he2; simp [hσ3] at he2; omega) (by simp [hσ3]; omega)
  have e1 : opv E.w .add 1 1 = 2 := opv_add (by omega)
  have e2 : opv E.w .add 1 0 = 1 := opv_add (by omega)
  refine ⟨σ', Ok.mono (Ok.seq (Ok.op' E (σ' := σ.set pD 2) (by simp [h1, e1]))
    (Ok.seq (Ok.op' E (σ' := (σ.set pD 2).set pG 1) (by simp [h0, h1, e2]))
    (Ok.seq (Ok.op' E (σ' := σ3) (by simp [hσ3, h0, h1, e2])) h'))) (by omega), by rw [hp']; simp [hσ3], ha', ?_⟩
  refine ⟨by rw [hf'.1]; simp [hσ3], fun x hx => ?_⟩
  rw [hf'.2 x hx]
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hx
  simp [hσ3, hx.1, hx.2.2.2.1, hx.2.2.2.2]

end

end SS.Fast.Impl

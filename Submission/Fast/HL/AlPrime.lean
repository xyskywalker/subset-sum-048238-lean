import Submission.Fast.HL.AlPick
import Submission.Fast.Alias.PrimeDraw

/-!
# `primeDraw L k K` on the machine

Up to `K` tries: read a word, keep its residue mod `B = 2^(L+k)`, accept it if below `B - A` (`A = 2^L`)
and `A + 1 + x` is prime, by trial division with `d = 2 .. R+1` (`B < (R+2)^2`).  Registers 1340–1352.
-/

open Finset SS.Prob SS.Prob.Prog

namespace SS.Fast

theorem prime_iff_trial (p : ℕ) (hp : 2 ≤ p) :
    p.Prime ↔ ∀ d, 2 ≤ d → d * d ≤ p → p % d ≠ 0 := by
  constructor
  · intro hpr d hd hdd h0
    have hdv : d ∣ p := Nat.dvd_of_mod_eq_zero h0
    rcases hpr.eq_one_or_self_of_dvd d hdv with h | h
    · omega
    · subst h; nlinarith
  · intro h
    by_contra hpr
    have h1 := Nat.minFac_sq_le_self (by omega) hpr
    have h2 := Nat.minFac_dvd p
    have h3 : 2 ≤ p.minFac := (Nat.minFac_prime (by omega)).two_le
    exact h p.minFac h3 (by nlinarith [h1]) (Nat.mod_eq_zero_of_dvd h2)

theorem al_runP_unifSet_succ {w : ℕ} (ρ : ℕ → BitVec w) (A : ℕ → Bool) (L K p : ℕ) :
    runP (unifSet (w := w) A L (K + 1)) ρ p =
      if A ((ρ p).toNat % 2 ^ L) then (some ((ρ p).toNat % 2 ^ L), p + 1) else runP (unifSet (w := w) A L K) ρ (p + 1) := by
  simp only [unifSet, lowBits, word, bind_draw, bind_ret, runP_draw]
  split_ifs <;> rfl

theorem runP_primeDraw {w : ℕ} (ρ : ℕ → BitVec w) (L k K p : ℕ) :
    runP (primeDraw (w := w) L k K) ρ p =
      ((runP (unifSet (w := w) (primeAcc L k) (L + k) K) ρ p).1.map (fun x => 2 ^ L + 1 + x),
        (runP (unifSet (w := w) (primeAcc L k) (L + k) K) ρ p).2) := by
  simp [primeDraw, runP_bind]

end SS.Fast

namespace SS.Fast.Impl.HL

open SS.Fast

scoped notation "aqA" => (1340 : ℕ)
scoped notation "aqB" => (1341 : ℕ)
scoped notation "aqK" => (1342 : ℕ)
scoped notation "aqR" => (1343 : ℕ)
scoped notation "aqF" => (1344 : ℕ)
scoped notation "aqI" => (1345 : ℕ)
scoped notation "aqX" => (1346 : ℕ)
scoped notation "aqP" => (1347 : ℕ)
scoped notation "aqJ" => (1348 : ℕ)
scoped notation "aqD" => (1349 : ℕ)
scoped notation "aqC" => (1350 : ℕ)
scoped notation "aqV" => (1351 : ℕ)

def ptBody : Cm :=
  .seq (.asg aqD (.bin .add (.r aqJ) (.k 2)))
    (.ite (.bin .mul (.r aqD) (.r aqD)) (.bin .add (.r aqP) (.k 1))
      (.ite (.bin .rem (.r aqP) (.r aqD)) (.k 1) (.asg aqC (.k 1)) .skip) .skip)

def ptC : Cm := .seq (.asg aqC (.k 0)) (.rep aqJ aqR ptBody)

def pqAcc : Cm :=
  .seq (.asg aqP (.bin .add (.bin .add (.r aqA) (.k 1)) (.r aqX)))
    (.seq ptC (.ite (.r aqC) (.k 1) (.seq (.asg aqV (.r aqP)) (.asg aqF (.k 1))) .skip))

def pqTry : Cm :=
  .ite (.r aqF) (.k 1)
    (.seq (.rnd aqX) (.seq (.asg aqX (.bin .rem (.r aqX) (.r aqB)))
      (.ite (.r aqX) (.bin .sub (.r aqB) (.r aqA)) pqAcc .skip))) .skip

def primeC : Cm := .seq (.asg aqF (.k 0)) (.rep aqI aqK pqTry)

section
variable {E : Env}

/-- A divisor in `[2, j+2)` with square at most `p`. -/
def hasDiv (p j : ℕ) : Prop := ∃ d, 2 ≤ d ∧ d < j + 2 ∧ d * d ≤ p ∧ p % d = 0

instance (p j : ℕ) : Decidable (hasDiv p j) := by
  unfold hasDiv
  exact decidable_of_iff (∃ d ∈ range (j + 2), 2 ≤ d ∧ d * d ≤ p ∧ p % d = 0)
    ⟨fun ⟨d, hd, h⟩ => ⟨d, h.1, mem_range.mp hd, h.2⟩, fun ⟨d, h1, h2, h3⟩ => ⟨d, mem_range.mpr h2, h1, h3⟩⟩

theorem hasDiv_succ (p j : ℕ) : hasDiv p (j + 1) ↔ hasDiv p j ∨ ((j + 2) * (j + 2) ≤ p ∧ p % (j + 2) = 0) := by
  unfold hasDiv
  constructor
  · rintro ⟨d, h1, h2, h3, h4⟩
    rcases Nat.lt_or_ge d (j + 2) with h | h
    · exact Or.inl ⟨d, h1, h, h3, h4⟩
    · have : d = j + 2 := by omega
      subst this; exact Or.inr ⟨h3, h4⟩
  · rintro (⟨d, h1, h2, h3, h4⟩ | ⟨h3, h4⟩)
    · exact ⟨d, h1, by omega, h3, h4⟩
    · exact ⟨j + 2, by omega, by omega, h3, h4⟩

theorem al_cc2 : cc 2 = 4 := by rw [cc, cc_one]; rfl

theorem ptC_den (σ : St) (p R : ℕ) (hw : 1 ≤ E.w) (hP : σ.reg aqP = p) (hR : σ.reg aqR = R)
    (hpw : p + 1 < 2 ^ E.w) (hRw : (R + 2) * (R + 2) < 2 ^ E.w) :
    ∃ τ c, den E ptC σ = (.ok τ, c) ∧ c ≤ 40 * R + 5 ∧ τ.reg aqC = (if hasDiv p R then 1 else 0) ∧
      (∀ y, y ≠ aqC → y ≠ aqJ → y ≠ aqD → τ.reg y = σ.reg y) ∧ τ.arr = σ.arr ∧ τ.pos = σ.pos := by
  have m1 : 1 < 2 ^ E.w := Nat.one_lt_two_pow (by omega)
  have m2 : 2 < 2 ^ E.w := by nlinarith
  have hd1 : den E (.asg aqC (.k 0)) σ = (.ok (σ.set aqC 0), ecost (.k 0) + 1) := al_asg rfl (by simp [ev])
  have hN : (σ.set aqC 0).reg aqR = R := by simp [hR]
  have h0 : ¬ hasDiv p 0 := by rintro ⟨d, h1, h2, -⟩; omega
  obtain ⟨τ, c', hr, hc, hI⟩ := rep_inv (E := E) (s := ptBody) (c := aqJ) (n := aqR) (σ := σ.set aqC 0)
    (by rw [hN]; nlinarith) 35
    (fun j τ => τ.reg aqC = (if hasDiv p j then 1 else 0) ∧ (∀ y, y ≠ aqC → y ≠ aqJ → y ≠ aqD → τ.reg y = σ.reg y) ∧
      τ.arr = σ.arr ∧ τ.pos = σ.pos)
    ⟨by simp [h0], by intro y h1 _ _; simp [h1], rfl, rfl⟩
    (by
      intro j hj τ ⟨hC, hfr, ha, hp⟩
      rw [hN] at hj
      set τ0 := τ.set aqJ j
      have hjw : j + 2 < 2 ^ E.w := by nlinarith
      set τ1 := τ0.set aqD (j + 2)
      have s1 : den E (.asg aqD (.bin .add (.r aqJ) (.k 2))) τ0 = (.ok τ1, ecost (.bin .add (.r aqJ) (.k 2)) + 1) := by
        refine al_asg ?_ ?_
        · rfl
        rw [evB, al_evr τ0 aqJ (by simp [τ0]; omega), evK _ _ m2]
        simp only [τ0, St.set_reg, if_true]
        rw [opv_add' _ _ _ hjw, Nat.mod_eq_of_lt hjw]
      have hvd : τ1.reg aqD = j + 2 := by simp [τ1]
      have hvp : τ1.reg aqP = p := by simp [τ1, τ0, hfr aqP (by decide) (by decide) (by decide), hP]
      have eDD : ev E τ1 (.bin .mul (.r aqD) (.r aqD)) = (j + 2) * (j + 2) := by
        rw [evB, al_evr τ1 aqD (by rw [hvd]; omega), hvd]; simp only [opv]; exact Nat.mod_eq_of_lt (by nlinarith)
      have eP1 : ev E τ1 (.bin .add (.r aqP) (.k 1)) = p + 1 := by
        rw [evB, al_evr τ1 aqP (by rw [hvp]; omega), hvp, evK _ _ m1, opv_add' _ _ _ hpw]
      have eRm : ev E τ1 (.bin .rem (.r aqP) (.r aqD)) = p % (j + 2) := by
        rw [evB, al_evr τ1 aqP (by rw [hvp]; omega), al_evr τ1 aqD (by rw [hvd]; omega), hvp, hvd]; rfl
      have eK1 : ev E τ1 (.k 1) = 1 := evK _ _ m1
      have hsuc := hasDiv_succ p j
      have hfr1 : ∀ y, y ≠ aqC → y ≠ aqJ → y ≠ aqD → τ1.reg y = σ.reg y := by
        intro y h1 h2 h3; simp [τ1, τ0, h2, h3]; exact hfr y h1 h2 h3
      have hc1 : ecost (.bin .add (.r aqJ) (.k 2)) + 1 = 7 := by simp [al_cc2]
      by_cases hsq : (j + 2) * (j + 2) < p + 1
      · by_cases hm0 : p % (j + 2) < 1
        · have q1 : (den E (.ite (.bin .mul (.r aqD) (.r aqD)) (.bin .add (.r aqP) (.k 1))
              (.ite (.bin .rem (.r aqP) (.r aqD)) (.k 1) (.asg aqC (.k 1)) .skip) .skip) τ1).1 =
              .ok (τ1.set aqC 1) := by
            simp only [den, sf, eDD, eP1, eRm, eK1, hsq, hm0, if_true, Bool.and_self]
            simp [ev, Nat.mod_eq_of_lt m1]
          have q2 : (den E (.ite (.bin .mul (.r aqD) (.r aqD)) (.bin .add (.r aqP) (.k 1))
              (.ite (.bin .rem (.r aqP) (.r aqD)) (.k 1) (.asg aqC (.k 1)) .skip) .skip) τ1).2 ≤ 25 := by
            simp only [den, sf, eDD, eP1, eRm, eK1, hsq, hm0, if_true, Bool.and_self]
            simp [ev, Nat.mod_eq_of_lt m1]
          refine ⟨_, _, by rw [ptBody, den_seq_ok s1, al_fst q1], by rw [hc1]; omega, ?_, ?_, by simp [τ1, τ0, ha], by simp [τ1, τ0, hp]⟩
          · have : hasDiv p (j + 1) := hsuc.mpr (Or.inr ⟨by omega, by omega⟩)
            simp [this]
          · intro y h1 h2 h3; simp [h1]; exact hfr1 y h1 h2 h3
        · have q1 : (den E (.ite (.bin .mul (.r aqD) (.r aqD)) (.bin .add (.r aqP) (.k 1))
              (.ite (.bin .rem (.r aqP) (.r aqD)) (.k 1) (.asg aqC (.k 1)) .skip) .skip) τ1).1 = .ok τ1 := by
            simp only [den, sf, eDD, eP1, eRm, eK1, hsq, hm0, if_true, if_false, Bool.and_self]
          have q2 : (den E (.ite (.bin .mul (.r aqD) (.r aqD)) (.bin .add (.r aqP) (.k 1))
              (.ite (.bin .rem (.r aqP) (.r aqD)) (.k 1) (.asg aqC (.k 1)) .skip) .skip) τ1).2 ≤ 25 := by
            simp only [den, sf, eDD, eP1, eRm, eK1, hsq, hm0, if_true, if_false, Bool.and_self]
            simp [ev, Nat.mod_eq_of_lt m1]
          refine ⟨_, _, by rw [ptBody, den_seq_ok s1, al_fst q1], by rw [hc1]; omega, ?_, hfr1, by simp [τ1, τ0, ha], by simp [τ1, τ0, hp]⟩
          have e : hasDiv p (j + 1) ↔ hasDiv p j := by
            rw [hsuc]; constructor
            · rintro (h | h); exact h; omega
            · exact Or.inl
          rw [show τ1.reg aqC = τ.reg aqC by simp [τ1, τ0], hC]; simp [e]
      · have q1 : (den E (.ite (.bin .mul (.r aqD) (.r aqD)) (.bin .add (.r aqP) (.k 1))
            (.ite (.bin .rem (.r aqP) (.r aqD)) (.k 1) (.asg aqC (.k 1)) .skip) .skip) τ1).1 = .ok τ1 := by
          simp only [den, sf, eDD, eP1, hsq, if_false, Bool.and_self]
          simp
        have q2 : (den E (.ite (.bin .mul (.r aqD) (.r aqD)) (.bin .add (.r aqP) (.k 1))
            (.ite (.bin .rem (.r aqP) (.r aqD)) (.k 1) (.asg aqC (.k 1)) .skip) .skip) τ1).2 ≤ 25 := by
          simp only [den, sf, eDD, eP1, hsq, if_false, Bool.and_self]
          simp [ev, Nat.mod_eq_of_lt m1]
        refine ⟨_, _, by rw [ptBody, den_seq_ok s1, al_fst q1], by rw [hc1]; omega, ?_, hfr1, by simp [τ1, τ0, ha], by simp [τ1, τ0, hp]⟩
        have e : hasDiv p (j + 1) ↔ hasDiv p j := by
          rw [hsuc]; constructor
          · rintro (h | h); exact h; omega
          · exact Or.inl
        rw [show τ1.reg aqC = τ.reg aqC by simp [τ1, τ0], hC]; simp [e])
  rw [hN] at hc hI hr
  obtain ⟨hC, hfr, ha, hp⟩ := hI
  refine ⟨τ.set aqJ R, _, by rw [ptC, den_seq_ok hd1, hr], by simp; nlinarith, by simp [hC], ?_, by simp [ha],
    by simp [hp]⟩
  intro y h1 h2 h3; simp [h2]; exact hfr y h1 h2 h3

theorem al_ite_t {a b : Ex} {s t : Cm} {σ : St} (hs : sf E σ a = true) (hs' : sf E σ b = true)
    (h : ev E σ a < ev E σ b) : den E (.ite a b s t) σ = ((den E s σ).1, ecost a + ecost b + 1 + (den E s σ).2) := by
  simp [den, hs, hs', h]

theorem al_ite_f {a b : Ex} {s t : Cm} {σ : St} (hs : sf E σ a = true) (hs' : sf E σ b = true)
    (h : ¬ ev E σ a < ev E σ b) : den E (.ite a b s t) σ = ((den E t σ).1, ecost a + ecost b + 2 + (den E t σ).2) := by
  simp [den, hs, hs', h]

theorem hasDiv_iff (p R : ℕ) (hp : 2 ≤ p) (hR : p < (R + 2) * (R + 2)) : hasDiv p R ↔ ¬ p.Prime := by
  rw [prime_iff_trial p hp]
  constructor
  · rintro ⟨d, h1, _, h3, h4⟩ h; exact h d h1 h3 h4
  · intro h; push_neg at h
    obtain ⟨d, h1, h3, h4⟩ := h
    refine ⟨d, h1, ?_, h3, h4⟩
    by_contra hc; push_neg at hc; nlinarith

/-- One try of the prime sampler, from a state that has not yet accepted. -/
theorem pqTry_try (σ : St) (L k R : ℕ) (hw : 1 ≤ E.w) (hF : σ.reg aqF = 0) (hA : σ.reg aqA = 2 ^ L)
    (hB : σ.reg aqB = 2 ^ (L + k)) (hR : σ.reg aqR = R) (hBw : 2 ^ (L + k) + 2 < 2 ^ E.w)
    (hRw : (R + 2) * (R + 2) < 2 ^ E.w) (hRB : 2 ^ (L + k) < (R + 2) * (R + 2)) (hρw : E.ρ σ.pos < 2 ^ E.w) :
    ∃ τ c, den E pqTry σ = (.ok τ, c) ∧ c ≤ 40 * R + 60 ∧ τ.pos = σ.pos + 1 ∧
      (∀ y, y ≠ aqF → y ≠ aqX → y ≠ aqP → y ≠ aqC → y ≠ aqJ → y ≠ aqD → y ≠ aqV → τ.reg y = σ.reg y) ∧
      τ.arr = σ.arr ∧
      (if primeAcc L k (E.ρ σ.pos % 2 ^ (L + k)) then τ.reg aqF = 1 ∧ τ.reg aqV = 2 ^ L + 1 + E.ρ σ.pos % 2 ^ (L + k)
        else τ.reg aqF = 0) := by
  have m1 : 1 < 2 ^ E.w := Nat.one_lt_two_pow (by omega)
  have hAB : 2 ^ L ≤ 2 ^ (L + k) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hA1 : 1 ≤ 2 ^ L := Nat.one_le_two_pow
  set ρ0 := E.ρ σ.pos
  set x := ρ0 % 2 ^ (L + k)
  have hx : x < 2 ^ (L + k) := Nat.mod_lt _ (by positivity)
  -- rnd; X := X % B
  set τ1 := (σ.set aqX ρ0).adv
  have s1 : den E (.rnd aqX) σ = (.ok τ1, 1) := rfl
  set τ2 := τ1.set aqX x
  have s2 : den E (.asg aqX (.bin .rem (.r aqX) (.r aqB))) τ1 = (.ok τ2, ecost (.bin .rem (.r aqX) (.r aqB)) + 1) := by
    refine al_asg ?_ ?_
    · rfl
    rw [evB, al_evr τ1 aqX (by simp [τ1]; exact hρw), al_evr τ1 aqB (by simp [τ1, hB]; omega)]
    simp only [τ1, St.adv_reg, St.set_reg, if_true, if_neg (show aqB ≠ aqX by decide), hB, opv]
    exact Nat.mod_eq_of_lt (by omega)
  have g2 : ∀ y, y ≠ aqX → τ2.reg y = σ.reg y := fun y hy => by simp [τ2, τ1, hy]
  have hF0 : τ1.reg aqF = 0 := by simp [τ1, hF]
  have eX2 : ev E τ2 (.r aqX) = x := by rw [al_evr τ2 aqX (by simp [τ2]; omega)]; simp [τ2]
  have eBA : ev E τ2 (.bin .sub (.r aqB) (.r aqA)) = 2 ^ (L + k) - 2 ^ L := by
    rw [evB, al_evr τ2 aqB (by rw [g2 _ (by decide), hB]; omega), al_evr τ2 aqA (by rw [g2 _ (by decide), hA]; omega),
      g2 _ (by decide), g2 _ (by decide), hA, hB, opv_sub' _ _ _ hAB (by omega)]
  have hpre : ∀ (τ' : St) (c' : ℕ), den E (.ite (.r aqX) (.bin .sub (.r aqB) (.r aqA)) pqAcc .skip) τ2 = (.ok τ', c') →
      den E pqTry σ = (.ok τ', 1 + (ecost (.bin .rem (.r aqX) (.r aqB)) + 1) + c' + 5) := by
    intro τ' c' h
    have : den E (.seq (.rnd aqX) (.seq (.asg aqX (.bin .rem (.r aqX) (.r aqB)))
        (.ite (.r aqX) (.bin .sub (.r aqB) (.r aqA)) pqAcc .skip))) σ = (.ok τ', 1 + ((ecost (.bin .rem (.r aqX) (.r aqB)) + 1) + c')) := by
      rw [den_seq_ok s1, den_seq_ok s2, h]
    have e0 : ev E σ (.r aqF) = 0 := by rw [al_evr σ aqF (by rw [hF]; omega), hF]
    rw [pqTry, al_ite_t rfl rfl (by rw [e0, evK _ _ m1]; norm_num), this]
    simp only [ecost_r, ecost_k, cc_one]; congr 1; omega
  by_cases hlt : x < 2 ^ (L + k) - 2 ^ L
  · -- pqAcc
    set p := 2 ^ L + 1 + x with hpdef
    have hpw : p + 1 < 2 ^ E.w := by rw [hpdef]; omega
    set τ3 := τ2.set aqP p
    have s3 : den E (.asg aqP (.bin .add (.bin .add (.r aqA) (.k 1)) (.r aqX))) τ2 =
        (.ok τ3, ecost (.bin .add (.bin .add (.r aqA) (.k 1)) (.r aqX)) + 1) := by
      refine al_asg ?_ ?_
      · rfl
      rw [evB, evB, al_evr τ2 aqA (by rw [g2 _ (by decide), hA]; omega), evK _ _ m1, eX2, g2 _ (by decide), hA,
        opv_add' E.w (2 ^ L) 1 (by omega), opv_add' E.w (2 ^ L + 1) x (by omega),
        Nat.mod_eq_of_lt (by rw [hpdef] at hpw; omega)]
    obtain ⟨τ4, c4, s4, hc4, hC4, hf4, ha4, hp4⟩ := ptC_den (E := E) τ3 p R hw (by simp [τ3])
      (by simp [τ3, g2 aqR (by decide), hR]) hpw hRw
    have hp2 : 2 ≤ p := by rw [hpdef]; omega
    have hpR : p < (R + 2) * (R + 2) := by rw [hpdef]; omega
    have hdiv := hasDiv_iff p R hp2 hpR
    have hacc : primeAcc L k x = decide (p.Prime) := by simp [primeAcc, hlt, p]
    have r4 : ∀ y, y ≠ aqC → y ≠ aqJ → y ≠ aqD → y ≠ aqP → y ≠ aqX → τ4.reg y = σ.reg y := by
      intro y h1 h2 h3 h4 h5; rw [hf4 y h1 h2 h3]; simp [τ3, h4]; exact g2 y h5
    have eP4 : τ4.reg aqP = p := by rw [hf4 aqP (by decide) (by decide) (by decide)]; simp [τ3]
    have hI2 : ev E τ2 (.r aqX) < ev E τ2 (.bin .sub (.r aqB) (.r aqA)) := by rw [eX2, eBA]; exact hlt
    by_cases hpr : p.Prime
    · have hC0 : τ4.reg aqC = 0 := by rw [hC4]; simp [hdiv, hpr]
      set τ5 := (τ4.set aqV p).set aqF 1
      have q5 : den E (.ite (.r aqC) (.k 1) (.seq (.asg aqV (.r aqP)) (.asg aqF (.k 1))) .skip) τ4 =
          (.ok τ5, 1 + 3 + 1 + (2 + (cc 1 + 1))) := by
        simp [den, sf, ev, hC0, Nat.mod_eq_of_lt m1, eP4, Nat.mod_eq_of_lt (by omega : p < 2 ^ E.w), τ5]
      have hacc' : den E pqAcc τ2 = (.ok τ5, (ecost (.bin .add (.bin .add (.r aqA) (.k 1)) (.r aqX)) + 1) +
          (c4 + (1 + 3 + 1 + (2 + (cc 1 + 1))))) := by
        rw [pqAcc, den_seq_ok s3, den_seq_ok s4, q5]
      have hite : den E (.ite (.r aqX) (.bin .sub (.r aqB) (.r aqA)) pqAcc .skip) τ2 = (.ok τ5,
          ecost (.r aqX) + ecost (.bin .sub (.r aqB) (.r aqA)) + 1 + ((ecost (.bin .add (.bin .add (.r aqA) (.k 1)) (.r aqX)) + 1) +
          (c4 + (1 + 3 + 1 + (2 + (cc 1 + 1)))))) := by
        simp only [den, sf, Bool.and_self, if_true, hI2, hacc']
      refine ⟨τ5, _, hpre _ _ hite, by simp only [ecost_bin, ecost_r, ecost_k, cc_one] ; omega, by simp [τ5, hp4, τ3, τ2, τ1],
        ?_, by simp [τ5, ha4, τ3, τ2, τ1], ?_⟩
      · intro y h1 h2 h3 h4 h5 h6 h7; simp [τ5, h1, h7]; exact r4 y h4 h5 h6 h3 h2
      · rw [hacc]; simp [hpr, τ5]
    · have hC1 : τ4.reg aqC = 1 := by rw [hC4]; simp [hdiv, hpr]
      have q5 : den E (.ite (.r aqC) (.k 1) (.seq (.asg aqV (.r aqP)) (.asg aqF (.k 1))) .skip) τ4 =
          (.ok τ4, 1 + 3 + 2 + 0) := by
        simp [den, sf, ev, hC1, Nat.mod_eq_of_lt m1]
      have hacc' : den E pqAcc τ2 = (.ok τ4, (ecost (.bin .add (.bin .add (.r aqA) (.k 1)) (.r aqX)) + 1) +
          (c4 + (1 + 3 + 2 + 0))) := by
        rw [pqAcc, den_seq_ok s3, den_seq_ok s4, q5]
      have hite : den E (.ite (.r aqX) (.bin .sub (.r aqB) (.r aqA)) pqAcc .skip) τ2 = (.ok τ4,
          ecost (.r aqX) + ecost (.bin .sub (.r aqB) (.r aqA)) + 1 + ((ecost (.bin .add (.bin .add (.r aqA) (.k 1)) (.r aqX)) + 1) +
          (c4 + (1 + 3 + 2 + 0)))) := by
        simp only [den, sf, Bool.and_self, if_true, hI2, hacc']
      refine ⟨τ4, _, hpre _ _ hite, by simp only [ecost_bin, ecost_r, ecost_k, cc_one] ; omega, by simp [hp4, τ3, τ2, τ1],
        ?_, by simp [ha4, τ3, τ2, τ1], ?_⟩
      · intro y h1 h2 h3 h4 h5 h6 h7; exact r4 y h4 h5 h6 h3 h2
      · rw [hacc]; simp only [hpr, decide_false]; simp only [Bool.false_eq_true, if_false]
        rw [r4 aqF (by decide) (by decide) (by decide) (by decide) (by decide), hF]
  · have hI2 : ¬ ev E τ2 (.r aqX) < ev E τ2 (.bin .sub (.r aqB) (.r aqA)) := by rw [eX2, eBA]; exact hlt
    have hite : den E (.ite (.r aqX) (.bin .sub (.r aqB) (.r aqA)) pqAcc .skip) τ2 = (.ok τ2,
        ecost (.r aqX) + ecost (.bin .sub (.r aqB) (.r aqA)) + 2 + 0) := by
      simp only [den, sf, Bool.and_self, if_true, hI2, if_false]
    refine ⟨τ2, _, hpre _ _ hite, by simp only [ecost_bin, ecost_r]; omega, by simp [τ2, τ1], ?_, by simp [τ2, τ1], ?_⟩
    · intro y _ h2 _ _ _ _ _; exact g2 y h2
    · have : primeAcc L k x = false := by simp [primeAcc, hlt]
      rw [this]; simp only [Bool.false_eq_true, if_false]; rw [g2 _ (by decide), hF]

theorem pqTry_done (σ : St) (hw : 1 ≤ E.w) (hF : σ.reg aqF = 1) : ∃ c, den E pqTry σ = (.ok σ, c) ∧ c ≤ 10 := by
  have m1 : 1 < 2 ^ E.w := Nat.one_lt_two_pow (by omega)
  refine ⟨_, al_fst (by simp [pqTry, den, sf, ev, hF, Nat.mod_eq_of_lt m1]), ?_⟩
  simp [pqTry, den, sf, ev, hF, Nat.mod_eq_of_lt m1]

section
variable (ρw : ℕ → BitVec E.w) (hρ : ∀ r, (ρw r).toNat = E.ρ r)

include hρ in
/-- `primeDraw L k K` on the machine. -/
theorem primeC_den (σ : St) (L k R K : ℕ) (hw : 1 ≤ E.w) (hA : σ.reg aqA = 2 ^ L) (hB : σ.reg aqB = 2 ^ (L + k))
    (hR : σ.reg aqR = R) (hK : σ.reg aqK = K) (hKw : K < 2 ^ E.w) (hBw : 2 ^ (L + k) + 2 < 2 ^ E.w)
    (hRw : (R + 2) * (R + 2) < 2 ^ E.w) (hRB : 2 ^ (L + k) < (R + 2) * (R + 2)) (hρw : ∀ p, E.ρ p < 2 ^ E.w) :
    ∃ τ c, den E primeC σ = (.ok τ, c) ∧ c ≤ K * (40 * R + 63) + 5 ∧
      τ.pos = (runP (primeDraw (w := E.w) L k K) ρw σ.pos).2 ∧
      τ.reg aqF = (if (runP (primeDraw (w := E.w) L k K) ρw σ.pos).1.isSome then 1 else 0) ∧
      (∀ v, (runP (primeDraw (w := E.w) L k K) ρw σ.pos).1 = some v → τ.reg aqV = v) ∧
      (∀ y, y ∉ wr primeC → τ.reg y = σ.reg y) ∧ τ.arr = σ.arr := by
  have ha : den E (.asg aqF (.k 0)) σ = (.ok (σ.set aqF 0), ecost (.k 0) + 1) := al_asg rfl (by simp [ev])
  set us := fun j p => runP (unifSet (w := E.w) (primeAcc L k) (L + k) j) ρw p with hus
  let I : ℕ → St → Prop := fun j τ => τ.reg aqA = 2 ^ L ∧ τ.reg aqB = 2 ^ (L + k) ∧ τ.reg aqR = R ∧
    τ.arr = σ.arr ∧
    ((τ.reg aqF = 0 ∧ us K σ.pos = us (K - j) τ.pos) ∨
     (τ.reg aqF = 1 ∧ ∃ x, us K σ.pos = (some x, τ.pos) ∧ τ.reg aqV = 2 ^ L + 1 + x))
  have hN : (σ.set aqF 0).reg aqK < 2 ^ E.w := by simp [hK, hKw]
  obtain ⟨τ, c', hr, hc, hI⟩ := rep_inv (E := E) (s := pqTry) (c := aqI) (n := aqK) hN (40 * R + 60) I
    ⟨by simp [hA], by simp [hB], by simp [hR], rfl, Or.inl ⟨by simp, by simp⟩⟩
    (by
      intro j hj τ ⟨hτA, hτB, hτR, hτa, hτ⟩
      simp only [St.set_reg, hK, show aqK ≠ aqF from by decide, if_false] at hj
      rcases hτ with ⟨hF, hu⟩ | ⟨hF, x, hu, hV⟩
      · obtain ⟨τ', c1, hd, hc1, hpos, hfr, harr, hres⟩ := pqTry_try (τ.set aqI j) L k R hw (by simp [hF])
          (by simp [hτA]) (by simp [hτB]) (by simp [hτR]) hBw hRw hRB (hρw _)
        refine ⟨τ', c1, hd, hc1, ?_⟩
        have g : ∀ y, y ≠ aqF → y ≠ aqX → y ≠ aqP → y ≠ aqC → y ≠ aqJ → y ≠ aqD → y ≠ aqV → y ≠ aqI →
            τ'.reg y = τ.reg y := by
          intro y h1 h2 h3 h4 h5 h6 h7 h8; rw [hfr y h1 h2 h3 h4 h5 h6 h7]; simp [h8]
        refine ⟨by rw [g aqA (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide), hτA],
          by rw [g aqB (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide), hτB],
          by rw [g aqR (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide), hτR], by rw [harr]; simpa using hτa, ?_⟩
        rw [show (τ.set aqI j).pos = τ.pos from rfl] at hpos hres
        have hKj : K - j = (K - (j + 1)) + 1 := by omega
        have hstep := al_runP_unifSet_succ ρw (primeAcc L k) (L + k) (K - (j + 1)) τ.pos
        rw [← hKj, hρ] at hstep
        by_cases hacc : primeAcc L k (E.ρ τ.pos % 2 ^ (L + k)) = true
        · rw [if_pos hacc] at hres
          right; refine ⟨hres.1, E.ρ τ.pos % 2 ^ (L + k), ?_, hres.2⟩
          rw [hu, hus]; simp only; rw [hstep, if_pos hacc, hpos]
        · rw [if_neg hacc] at hres
          left; refine ⟨hres, ?_⟩
          rw [hu, hus]; simp only; rw [hstep, if_neg hacc, hpos]
      · obtain ⟨c1, hd, hc1⟩ := pqTry_done (τ.set aqI j) hw (by simp [hF])
        refine ⟨τ.set aqI j, c1, hd, by omega, by simp [hτA], by simp [hτB], by simp [hτR], by simpa using hτa,
          Or.inr ⟨by simp [hF], x, by simp [hu], by simp [hV]⟩⟩)
  have hden : den E primeC σ = (.ok (τ.set aqI ((σ.set aqF 0).reg aqK)), ecost (.k 0) + 1 + c') := by
    rw [primeC, den_seq_ok ha, hr]
  obtain ⟨_, _, _, harr, hτ⟩ := hI
  have hKK : (σ.set aqF 0).reg aqK = K := by simp [hK]
  rw [hKK] at hc hτ hden
  have hrun := runP_primeDraw ρw L k K σ.pos
  refine ⟨_, _, hden, by simp only [ecost_k, cc_zero]; nlinarith, ?_, ?_, ?_,
    fun y hy => den_frame primeC σ _ (by rw [hden]) y hy, by simpa using harr⟩
  · rw [hrun]; simp only [Nat.sub_self] at hτ
    rcases hτ with ⟨_, hu⟩ | ⟨_, x, hu, _⟩
    · have : us 0 τ.pos = (none, τ.pos) := by simp [hus, unifSet]
      rw [this] at hu; simp only [hus] at hu; rw [hu]; simp
    · simp only [hus] at hu; rw [hu]; simp
  · rw [hrun]; simp only [Nat.sub_self] at hτ
    rcases hτ with ⟨hF, hu⟩ | ⟨hF, x, hu, _⟩
    · have : us 0 τ.pos = (none, τ.pos) := by simp [hus, unifSet]
      rw [this] at hu; simp only [hus] at hu; rw [hu]; simp [hF]
    · simp only [hus] at hu; rw [hu]; simp [hF]
  · intro v hv; rw [hrun] at hv; simp only [Nat.sub_self] at hτ
    rcases hτ with ⟨_, hu⟩ | ⟨_, x, hu, hV⟩
    · have : us 0 τ.pos = (none, τ.pos) := by simp [hus, unifSet]
      rw [this] at hu; simp only [hus] at hu; rw [hu] at hv; simp at hv
    · simp only [hus] at hu; rw [hu] at hv; simp at hv; rw [← hv]; simp [hV]

end

end

end SS.Fast.Impl.HL

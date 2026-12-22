import Submission.Fast.HL.Fold
import Mathlib.Data.Nat.Log

/-!
# Lower-bound binary search on the machine

Array `a` holds a sorted list `l` (length in `bN`); `bS` is the number of halving rounds (`bN < 2 ^ bS`,
e.g. `Nat.log 2 bN + 1`). Afterwards `bLo` holds the number of entries below `bV`.
Registers 616–621.
-/

namespace SS.Fast.Impl.HL

scoped notation "bN" => (616 : ℕ)
scoped notation "bV" => (617 : ℕ)
scoped notation "bLo" => (618 : ℕ)
scoped notation "bHi" => (619 : ℕ)
scoped notation "bMid" => (620 : ℕ)
scoped notation "bR" => (621 : ℕ)
scoped notation "bS" => (622 : ℕ)

def bsStep (a : ℕ) : Cm :=
  .seq (.asg bMid (.bin .div (.bin .add (.r bLo) (.r bHi)) (.k 2)))
    (.ite (.ld a (.r bMid)) (.r bV) (.asg bLo (.bin .add (.r bMid) (.k 1))) (.asg bHi (.r bMid)))

def bsBody (a : ℕ) : Cm := .ite (.r bLo) (.r bHi) (bsStep a) .skip

/-- `bLo := #{i < bN : a[i] < bV}` for sorted `a`, in `bS` rounds. -/
def bsC (a : ℕ) : Cm := .seq (.asg bLo (.k 0)) (.seq (.asg bHi (.r bN)) (.rep bR bS (bsBody a)))

section
variable {E : Env}

theorem bs_cc2 : cc 2 = 4 := by rw [cc, cc_one]; rfl

theorem bs_den_fst {s : Cm} {σ τ : St} (h : (den E s σ).1 = .ok τ) : den E s σ = (.ok τ, (den E s σ).2) := by
  rw [← h]

theorem filter_lt_len (l : List ℕ) (v lo : ℕ) (hlo : lo ≤ l.length) (h1 : ∀ i (hi : i < l.length), i < lo → l[i] < v)
    (h2 : ∀ i (hi : i < l.length), lo ≤ i → v ≤ l[i]) : (l.filter (· < v)).length = lo := by
  rw [← List.take_append_drop lo l, List.filter_append]
  have ht : (l.take lo).filter (· < v) = l.take lo := by
    rw [List.filter_eq_self]
    intro x hx
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
    rw [List.getElem_take]; simp only [decide_eq_true_eq]
    rw [List.length_take] at hi; exact h1 i (by omega) (by omega)
  have hd : (l.drop lo).filter (· < v) = [] := by
    rw [List.filter_eq_nil_iff]
    intro x hx
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
    rw [List.getElem_drop]; simp only [decide_eq_true_eq, not_lt]
    rw [List.length_drop] at hi; exact h2 _ (by omega) (by omega)
  rw [ht, hd, List.append_nil, List.length_take]; omega

def BInv (a : ℕ) (l : List ℕ) (v K : ℕ) (σ : St) (t : ℕ) (τ : St) : Prop :=
  ∃ lo hi, τ.reg bLo = lo ∧ τ.reg bHi = hi ∧ lo ≤ hi ∧ hi ≤ l.length ∧ hi - lo < 2 ^ (K - t) ∧
    (∀ i (h : i < l.length), i < lo → l[i] < v) ∧ (∀ i (h : i < l.length), hi ≤ i → v ≤ l[i]) ∧
    (∀ y, y ≠ bLo → y ≠ bHi → y ≠ bMid → y ≠ bR → τ.reg y = σ.reg y) ∧ τ.arr = σ.arr ∧ τ.pos = σ.pos

theorem bs_step (a : ℕ) (l : List ℕ) (v K : ℕ) (σ : St) (hA : 1 ≤ E.A) (hw : 1 ≤ E.w)
    (hNw : E.A * (2 * l.length + 2) ≤ 2 ^ (E.w - 1)) (hla : ArrL a l σ) (hs : l.Pairwise (· ≤ ·))
    (hV : σ.reg bV = v) (hv : v < 2 ^ E.w) (t : ℕ) (ht : t < K) (τ : St) (hI : BInv a l v K σ t τ) :
    ∃ τ' c1, den E (bsBody a) (τ.set bR t) = (.ok τ', c1) ∧ c1 ≤ 40 ∧ BInv a l v K σ (t + 1) τ' := by
  obtain ⟨lo, hi, hlo, hhi, h1, h2, h3, hL, hH, hreg, harr, hpos⟩ := hI
  have e : 2 ^ E.w = 2 * 2 ^ (E.w - 1) := by rw [← pow_succ']; congr 1; omega
  have hNw' : 2 * l.length + 2 ≤ 2 ^ (E.w - 1) := le_trans (Nat.le_mul_of_pos_left _ hA) hNw
  have hp : 2 ^ (K - t) = 2 * 2 ^ (K - (t + 1)) := by
    rw [← pow_succ']; congr 1; omega
  have mlo : lo % 2 ^ E.w = lo := Nat.mod_eq_of_lt (by omega)
  have mhi : hi % 2 ^ E.w = hi := Nat.mod_eq_of_lt (by omega)
  have mv : v % 2 ^ E.w = v := Nat.mod_eq_of_lt hv
  have hτV : τ.reg bV = v := by rw [hreg _ (by decide) (by decide) (by decide) (by decide), hV]
  by_cases hc : lo < hi
  · have mad : (lo + hi) % 2 ^ E.w = lo + hi := Nat.mod_eq_of_lt (by omega)
    have m2 : 2 % 2 ^ E.w = 2 := Nat.mod_eq_of_lt (by omega)
    set m := (lo + hi) / 2 with hm
    have hm1 : lo ≤ m := by omega
    have hm2 : m < hi := by omega
    have mm : m % 2 ^ E.w = m := Nat.mod_eq_of_lt (by omega)
    have mm1 : (m + 1) % 2 ^ E.w = m + 1 := Nat.mod_eq_of_lt (by omega)
    have hmA : E.A * (m + 1) ≤ 2 ^ (E.w - 1) := le_trans (Nat.mul_le_mul_left _ (by omega)) hNw
    have ham : τ.arr a m = l[m] := by rw [harr]; exact hla m (by omega)
    by_cases hlt : l[m] < v
    · have hd1 : (den E (bsBody a) (τ.set bR t)).1 = .ok (((τ.set bR t).set bMid m).set bLo (m + 1)) := by
        simp [bsBody, bsStep, den, ev, sf, opv, hlo, hhi, mlo, mhi, mv, hτV, hc, mad, m2, ← hm, mm, mm1, hmA, ham, hlt, bs_cc2]
      have hd2 : (den E (bsBody a) (τ.set bR t)).2 ≤ 40 := by
        simp [bsBody, bsStep, den, ev, sf, opv, hlo, hhi, mlo, mhi, mv, hτV, hc, mad, m2, ← hm, mm, mm1, hmA, ham, hlt, bs_cc2]
      refine ⟨_, _, bs_den_fst hd1, hd2, m + 1, hi, by simp, by simp [hhi], by omega, h2, by omega, ?_, hH, ?_,
        by simp [harr], by simp [hpos]⟩
      · intro i hi' him
        by_cases hie : i < lo
        · exact hL i hi' hie
        · have : l[i] ≤ l[m] := by
            rcases Nat.lt_or_ge i m with h | h
            · exact List.pairwise_iff_getElem.mp hs i m hi' (by omega) h
            · have : i = m := by omega
              subst this; exact le_refl _
          omega
      · intro y h1 h2 h3 h4; simp [h1, h2, h3, h4]; exact hreg y h1 h2 h3 h4
    · have hd1 : (den E (bsBody a) (τ.set bR t)).1 = .ok (((τ.set bR t).set bMid m).set bHi m) := by
        simp [bsBody, bsStep, den, ev, sf, opv, hlo, hhi, mlo, mhi, mv, hτV, hc, mad, m2, ← hm, mm, mm1, hmA, ham, hlt, bs_cc2]
      have hd2 : (den E (bsBody a) (τ.set bR t)).2 ≤ 40 := by
        simp [bsBody, bsStep, den, ev, sf, opv, hlo, hhi, mlo, mhi, mv, hτV, hc, mad, m2, ← hm, mm, mm1, hmA, ham, hlt, bs_cc2]
      refine ⟨_, _, bs_den_fst hd1, hd2, lo, m, by simp [hlo], by simp, by omega, by omega, by omega, hL, ?_, ?_,
        by simp [harr], by simp [hpos]⟩
      · intro i hi' him
        rcases Nat.lt_or_ge m i with h | h
        · have := List.pairwise_iff_getElem.mp hs m i (by omega) hi' h; omega
        · have : i = m := by omega
          subst this; omega
      · intro y h1 h2 h3 h4; simp [h1, h2, h3, h4]; exact hreg y h1 h2 h3 h4
  · have hd : den E (bsBody a) (τ.set bR t) = (.ok (τ.set bR t), 4) := by
      simp [bsBody, den, ev, sf, hlo, hhi, mlo, mhi, hc]
    refine ⟨_, _, hd, by omega, lo, hi, by simp [hlo], by simp [hhi], h1, h2, by omega, hL, hH, ?_,
      by simp [harr], by simp [hpos]⟩
    intro y h1 h2 h3 h4; simp [h4]; exact hreg y h1 h2 h3 h4

/-- Lower-bound binary search in `K` rounds, for any `K` with `l.length < 2 ^ K`. -/
theorem bs_den (a : ℕ) (l : List ℕ) (v K : ℕ) (σ : St) (hA : 1 ≤ E.A) (hw : 1 ≤ E.w)
    (hNw : E.A * (2 * l.length + 2) ≤ 2 ^ (E.w - 1)) (hla : ArrL a l σ) (hs : l.Pairwise (· ≤ ·))
    (hN : σ.reg bN = l.length) (hV : σ.reg bV = v) (hv : v < 2 ^ E.w) (hK : σ.reg bS = K) (hKw : K < 2 ^ E.w)
    (hlK : l.length < 2 ^ K) :
    ∃ τ c, den E (bsC a) σ = (.ok τ, c) ∧ c ≤ 43 * K + 7 ∧ τ.reg bLo = (l.filter (· < v)).length ∧
      (∀ y, y ≠ bLo → y ≠ bHi → y ≠ bMid → y ≠ bR → τ.reg y = σ.reg y) ∧ τ.arr = σ.arr ∧ τ.pos = σ.pos := by
  have e : 2 ^ E.w = 2 * 2 ^ (E.w - 1) := by rw [← pow_succ']; congr 1; omega
  have hNw' : 2 * l.length + 2 ≤ 2 ^ (E.w - 1) := le_trans (Nat.le_mul_of_pos_left _ hA) hNw
  have mN : l.length % 2 ^ E.w = l.length := Nat.mod_eq_of_lt (by omega)
  have hd1 : den E (.asg bLo (.k 0)) σ = (.ok (σ.set bLo 0), 2) := by simp [den, ev, sf]
  have hd2 : den E (.asg bHi (.r bN)) (σ.set bLo 0) = (.ok ((σ.set bLo 0).set bHi l.length), 2) := by
    simp [den, ev, sf, hN, mN]
  have hK1 : ((σ.set bLo 0).set bHi l.length).reg bS = K := by simp [hK]
  obtain ⟨τ, c', hd, hc', hI⟩ := rep_inv (E := E) (s := bsBody a) (c := bR) (n := bS)
    (σ := (σ.set bLo 0).set bHi l.length) (by rw [hK1]; exact hKw) 40 (BInv a l v K σ)
    ⟨0, l.length, by simp, by simp, by omega, le_refl _, by simpa using hlK, fun _ _ h => absurd h (by omega),
      fun i h h' => absurd h (by omega), by intro y h1 h2 _ _; simp [h1, h2], by simp, by simp⟩
    (fun t ht τ hI => bs_step a l v K σ hA hw hNw hla hs hV hv t (by rw [hK1] at ht; exact ht) τ hI)
  rw [hK1] at hd hc' hI
  obtain ⟨lo, hi, hlo, hhi, h1, h2, h3, hL, hH, hreg, harr, hpos⟩ := hI
  simp only [Nat.sub_self, pow_zero] at h3
  refine ⟨τ.set bR K, _, by rw [bsC, den_seq_ok hd1, den_seq_ok hd2, hd], by dsimp only; omega, ?_, ?_,
    by simp [harr], by simp [hpos]⟩
  · simp only [St.set_reg]; rw [if_neg (by decide), hlo]
    exact (filter_lt_len l v lo (by omega) hL (fun i h h' => hH i h (by omega))).symm
  · intro y h1 h2 h3 h4; simp [h4]; exact hreg y h1 h2 h3 h4

/-- With `Nat.log 2 N + 1` rounds the cost is logarithmic. -/
theorem bs_den_log (a : ℕ) (l : List ℕ) (v : ℕ) (σ : St) (hA : 1 ≤ E.A) (hw : 1 ≤ E.w)
    (hNw : E.A * (2 * l.length + 2) ≤ 2 ^ (E.w - 1)) (hla : ArrL a l σ) (hs : l.Pairwise (· ≤ ·))
    (hN : σ.reg bN = l.length) (hV : σ.reg bV = v) (hv : v < 2 ^ E.w)
    (hK : σ.reg bS = Nat.log 2 l.length + 1) :
    ∃ τ c, den E (bsC a) σ = (.ok τ, c) ∧ c ≤ 43 * (Nat.log 2 l.length + 2) ∧
      τ.reg bLo = (l.filter (· < v)).length ∧
      (∀ y, y ≠ bLo → y ≠ bHi → y ≠ bMid → y ≠ bR → τ.reg y = σ.reg y) ∧ τ.arr = σ.arr ∧ τ.pos = σ.pos := by
  have e : 2 ^ E.w = 2 * 2 ^ (E.w - 1) := by rw [← pow_succ']; congr 1; omega
  have hNw' : 2 * l.length + 2 ≤ 2 ^ (E.w - 1) := le_trans (Nat.le_mul_of_pos_left _ hA) hNw
  have hlog : Nat.log 2 l.length + 1 ≤ l.length + 1 := by
    have := Nat.log_le_self 2 l.length; omega
  obtain ⟨τ, c, hd, hc, h⟩ := bs_den a l v _ σ hA hw hNw hla hs hN hV hv hK (by omega)
    (Nat.lt_pow_succ_log_self (by norm_num) _)
  exact ⟨τ, c, hd, by omega, h⟩

/-! ## Prefix sums: `b[i] := l[0] + … + l[i-1]` for `i ≤ pN` -/

scoped notation "pN" => (623 : ℕ)
scoped notation "pS" => (624 : ℕ)
scoped notation "pI" => (625 : ℕ)

def psBody (a b : ℕ) : Cm :=
  .seq (.asg pS (.bin .add (.r pS) (.ld a (.r pI)))) (.sto b (.bin .add (.r pI) (.k 1)) (.r pS))

def psC (a b : ℕ) : Cm := .seq (.asg pS (.k 0)) (.seq (.sto b (.k 0) (.r pS)) (.rep pI pN (psBody a b)))

theorem sum_take_le (l : List ℕ) (t : ℕ) : (l.take t).sum ≤ l.sum := by
  conv_rhs => rw [← List.take_append_drop t l]
  rw [List.sum_append]; omega

theorem ps_den (a b : ℕ) (l : List ℕ) (σ : St) (hab : a ≠ b) (hA : 1 ≤ E.A) (hw : 1 ≤ E.w)
    (hNw : E.A * (l.length + 2) ≤ 2 ^ (E.w - 1)) (hla : ArrL a l σ) (hN : σ.reg pN = l.length)
    (hsum : l.sum < 2 ^ E.w) :
    ∃ τ c, den E (psC a b) σ = (.ok τ, c) ∧ c ≤ 30 * l.length + 10 ∧
      (∀ i, i ≤ l.length → τ.arr b i = (l.take i).sum) ∧ (∀ i, l.length < i → τ.arr b i = σ.arr b i) ∧
      (∀ c, c ≠ b → τ.arr c = σ.arr c) ∧ (∀ y, y ≠ pS → y ≠ pI → τ.reg y = σ.reg y) ∧ τ.pos = σ.pos := by
  have e : 2 ^ E.w = 2 * 2 ^ (E.w - 1) := by rw [← pow_succ']; congr 1; omega
  have hNw' : l.length + 2 ≤ 2 ^ (E.w - 1) := le_trans (Nat.le_mul_of_pos_left _ hA) hNw
  have hA1 : E.A ≤ 2 ^ (E.w - 1) := le_trans (Nat.le_mul_of_pos_right _ (by omega)) hNw
  have hd1 : den E (.asg pS (.k 0)) σ = (.ok (σ.set pS 0), 2) := by simp [den, ev, sf]
  have hd2a : (den E (.sto b (.k 0) (.r pS)) (σ.set pS 0)).1 = .ok ((σ.set pS 0).setA b 0 0) := by
    simp [den, ev, sf, hA1]
  have hc2 : (den E (.sto b (.k 0) (.r pS)) (σ.set pS 0)).2 ≤ 5 := by
    simp [den, ev, sf, hA1]
  have hd2 := bs_den_fst hd2a
  have hN1 : ((σ.set pS 0).setA b 0 0).reg pN = l.length := by simp [hN]
  obtain ⟨τ, c', hd, hc', hI⟩ := rep_inv (E := E) (s := psBody a b) (c := pI) (n := pN)
    (σ := (σ.set pS 0).setA b 0 0) (by rw [hN1]; omega) 25
    (fun t τ => τ.reg pS = (l.take t).sum ∧ (∀ i, i ≤ t → τ.arr b i = (l.take i).sum) ∧
      (∀ i, t < i → τ.arr b i = σ.arr b i) ∧ (∀ c, c ≠ b → τ.arr c = σ.arr c) ∧
      (∀ y, y ≠ pS → y ≠ pI → τ.reg y = σ.reg y) ∧ τ.pos = σ.pos)
    ⟨by simp, by intro i hi; have : i = 0 := by omega
                 subst this; simp,
     by intro i hi; simp; omega, by intro c hc; funext k; simp [hc], by intro y h1 _; simp [h1], by simp⟩
    (by
      intro t ht τ ⟨hS, hb, hb', harr, hreg, hpos⟩
      rw [hN1] at ht
      have hS1 : (l.take (t + 1)).sum = (l.take t).sum + l[t] := by
        rw [List.take_succ_eq_append_getElem ht, List.sum_append]; simp
      have hle := sum_take_le l (t + 1)
      have hle0 := sum_take_le l t
      have mS : (l.take t).sum % 2 ^ E.w = (l.take t).sum := Nat.mod_eq_of_lt (by omega)
      have mS1 : ((l.take t).sum + l[t]) % 2 ^ E.w = (l.take t).sum + l[t] := Nat.mod_eq_of_lt (by omega)
      have mt : t % 2 ^ E.w = t := Nat.mod_eq_of_lt (by omega)
      have mt1 : (t + 1) % 2 ^ E.w = t + 1 := Nat.mod_eq_of_lt (by omega)
      have m1 : 1 % 2 ^ E.w = 1 := Nat.mod_eq_of_lt (by omega)
      have htA : E.A * (t + 1) ≤ 2 ^ (E.w - 1) := le_trans (Nat.mul_le_mul_left _ (by omega)) hNw
      have ht2A : E.A * (t + 1 + 1) ≤ 2 ^ (E.w - 1) := le_trans (Nat.mul_le_mul_left _ (by omega)) hNw
      have hat : τ.arr a t = l[t] := by rw [harr a hab]; exact hla t ht
      have hq1 : (den E (psBody a b) (τ.set pI t)).1 =
          .ok (((τ.set pI t).set pS ((l.take t).sum + l[t])).setA b (t + 1) ((l.take t).sum + l[t])) := by
        simp [psBody, den, ev, sf, opv, hS, mS, mS1, mt, mt1, m1, htA, ht2A, hat]
      have hq2 : (den E (psBody a b) (τ.set pI t)).2 ≤ 25 := by
        simp [psBody, den, ev, sf, opv, hS, mS, mS1, mt, mt1, m1, htA, ht2A, hat]
      refine ⟨_, _, bs_den_fst hq1, hq2, by simp [hS1], ?_, ?_, ?_, ?_, by simp [hpos]⟩
      · intro i hi
        rcases Nat.lt_or_ge i (t + 1) with h | h
        · simp; rw [if_neg (by omega)]; exact hb i (by omega)
        · have : i = t + 1 := by omega
          subst this; simp [hS1]
      · intro i hi; simp; rw [if_neg (by omega)]; exact hb' i (by omega)
      · intro c hc; funext k; simp [hc]; exact congrFun (harr c hc) k
      · intro y h1 h2; simp [h1, h2]; exact hreg y h1 h2)
  rw [hN1] at hd hc' hI
  obtain ⟨hS, hb, hb', harr, hreg, hpos⟩ := hI
  refine ⟨τ.set pI l.length, _, by rw [psC, den_seq_ok hd1, den_seq_ok hd2, hd], by dsimp only; omega,
    by simpa using hb, by simpa using hb', by simpa using harr, ?_, by simp [hpos]⟩
  intro y h1 h2; simp [h2]; exact hreg y h1 h2

end

end SS.Fast.Impl.HL

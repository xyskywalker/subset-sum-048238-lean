import Submission.Fast.HL.SortList
import Mathlib.Data.Nat.Log
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Merge sort and dropping repeats on the machine

Bottom-up merge sort of array `a` (scratch array `b`), then the repeats are dropped into array `b`.
Registers 600–615.
-/

namespace SS.Fast.Impl.HL

open SortM

scoped notation "oN" => (600 : ℕ)
scoped notation "oW" => (601 : ℕ)
scoped notation "oP" => (602 : ℕ)
scoped notation "oK" => (603 : ℕ)
scoped notation "oQ" => (604 : ℕ)
scoped notation "oO" => (605 : ℕ)
scoped notation "oE1" => (606 : ℕ)
scoped notation "oE2" => (607 : ℕ)
scoped notation "oI" => (608 : ℕ)
scoped notation "oJ" => (609 : ℕ)
scoped notation "oT" => (610 : ℕ)
scoped notation "oC" => (611 : ℕ)
scoped notation "oM" => (612 : ℕ)
scoped notation "oX" => (613 : ℕ)
scoped notation "oD" => (614 : ℕ)
scoped notation "oL" => (615 : ℕ)

section
variable {E : Env}

/-! ## Loops with a cost per pass -/

theorem repD_invV (f : St → R × ℕ) (c N : ℕ) (C : ℕ → ℕ) (I : ℕ → St → Prop)
    (hstep : ∀ k < N, ∀ τ, I k τ → ∃ τ' c1, f (τ.set c k) = (.ok τ', c1) ∧ c1 ≤ C k ∧ I (k + 1) τ') :
    ∀ r k τ, k + r = N → I k τ → ∃ τ' c', repD f c r k τ = (.ok (τ'.set c N), c') ∧
      c' ≤ (∑ i ∈ Finset.range r, (C (k + i) + 3)) + 2 ∧ I N τ'
  | 0, k, τ, hk, hI => ⟨τ, 2, by simp only [repD]; rw [show k = N by omega],
      by simp, by rw [← show k = N by omega]; exact hI⟩
  | r + 1, k, τ, hk, hI => by
    obtain ⟨τ1, c1, hf, hc1, hI1⟩ := hstep k (by omega) τ hI
    obtain ⟨τ', c', hr, hc', hI'⟩ := repD_invV f c N C I hstep r (k + 1) τ1 (by omega) hI1
    refine ⟨τ', c1 + 3 + c', ?_, ?_, hI'⟩
    · simp only [repD, hf, hr]
    · rw [Finset.sum_range_succ', add_zero]
      have : ∑ i ∈ Finset.range r, (C (k + (i + 1)) + 3) = ∑ i ∈ Finset.range r, (C (k + 1 + i) + 3) := by
        apply Finset.sum_congr rfl; intro i _; rw [show k + (i + 1) = k + 1 + i by omega]
      omega

theorem rep_invV {s : Cm} {c n : ℕ} {σ : St} (hN : σ.reg n < 2 ^ E.w) (C : ℕ → ℕ) (I : ℕ → St → Prop)
    (hI0 : I 0 σ)
    (hstep : ∀ k < σ.reg n, ∀ τ, I k τ → ∃ τ' c1, den E s (τ.set c k) = (.ok τ', c1) ∧ c1 ≤ C k ∧ I (k + 1) τ') :
    ∃ τ c', den E (.rep c n s) σ = (.ok (τ.set c (σ.reg n)), c') ∧
      c' ≤ (∑ i ∈ Finset.range (σ.reg n), (C i + 3)) + 3 ∧ I (σ.reg n) τ := by
  obtain ⟨τ, c', hr, hc, hI⟩ := repD_invV (den E s) c (σ.reg n) C I hstep (σ.reg n) 0 σ (by omega) hI0
  refine ⟨τ, 1 + c', ?_, ?_, hI⟩
  · simp only [den, if_pos hN, hr]
  · simp only [zero_add] at hc; omega

theorem den_fst {s : Cm} {σ τ : St} (h : (den E s σ).1 = .ok τ) : den E s σ = (.ok τ, (den E s σ).2) := by
  rw [← h]

end

/-! ## Merging two runs -/

def tkI (a b : ℕ) : Cm :=
  .seq (.sto b (.r oT) (.ld a (.r oI))) (.seq (.asg oI (.bin .add (.r oI) (.k 1))) (.asg oT (.bin .add (.r oT) (.k 1))))

def tkJ (a b : ℕ) : Cm :=
  .seq (.sto b (.r oT) (.ld a (.r oJ))) (.seq (.asg oJ (.bin .add (.r oJ) (.k 1))) (.asg oT (.bin .add (.r oT) (.k 1))))

def mrgB (a b : ℕ) : Cm :=
  .ite (.r oI) (.r oE1) (.ite (.r oJ) (.r oE2) (.ite (.ld a (.r oJ)) (.ld a (.r oI)) (tkJ a b) (tkI a b)) (tkI a b))
    (tkJ a b)

section
variable {E : Env}

theorem tkI_den (a b : ℕ) (τ : St) (i t : ℕ) (hi : τ.reg oI = i) (ht : τ.reg oT = t)
    (hiw : E.A * (i + 1) ≤ 2 ^ (E.w - 1)) (htw : E.A * (t + 1) ≤ 2 ^ (E.w - 1)) (hA : 1 ≤ E.A) (hw : 1 ≤ E.w) :
    den E (tkI a b) τ = (.ok (((τ.setA b t (τ.arr a i)).set oI (i + 1)).set oT (t + 1)), 20) := by
  have e : 2 ^ E.w = 2 * 2 ^ (E.w - 1) := by rw [← pow_succ']; congr 1; omega
  have h1 : 1 % 2 ^ E.w = 1 := Nat.mod_eq_of_lt (Nat.one_lt_two_pow (by omega))
  have hi' : i % 2 ^ E.w = i := Nat.mod_eq_of_lt (by nlinarith)
  have ht' : t % 2 ^ E.w = t := Nat.mod_eq_of_lt (by nlinarith)
  have hi1 : (i + 1) % 2 ^ E.w = i + 1 := Nat.mod_eq_of_lt (by nlinarith)
  have ht1 : (t + 1) % 2 ^ E.w = t + 1 := Nat.mod_eq_of_lt (by nlinarith)
  simp [tkI, den, ev, sf, opv, hi, ht, hi', ht', h1, hi1, ht1, hiw, htw]


theorem tkJ_den (a b : ℕ) (τ : St) (j t : ℕ) (hj : τ.reg oJ = j) (ht : τ.reg oT = t)
    (hjw : E.A * (j + 1) ≤ 2 ^ (E.w - 1)) (htw : E.A * (t + 1) ≤ 2 ^ (E.w - 1)) (hA : 1 ≤ E.A) (hw : 1 ≤ E.w) :
    den E (tkJ a b) τ = (.ok (((τ.setA b t (τ.arr a j)).set oJ (j + 1)).set oT (t + 1)), 20) := by
  have e : 2 ^ E.w = 2 * 2 ^ (E.w - 1) := by rw [← pow_succ']; congr 1; omega
  have h1 : 1 % 2 ^ E.w = 1 := Nat.mod_eq_of_lt (Nat.one_lt_two_pow (by omega))
  have hj' : j % 2 ^ E.w = j := Nat.mod_eq_of_lt (by nlinarith)
  have ht' : t % 2 ^ E.w = t := Nat.mod_eq_of_lt (by nlinarith)
  have hj1 : (j + 1) % 2 ^ E.w = j + 1 := Nat.mod_eq_of_lt (by nlinarith)
  have ht1 : (t + 1) % 2 ^ E.w = t + 1 := Nat.mod_eq_of_lt (by nlinarith)
  simp [tkJ, den, ev, sf, opv, hj, ht, hj', ht', h1, hj1, ht1, hjw, htw]

theorem segE_cons (l : List ℕ) (i e : ℕ) (hi : i < e) (hl : i < l.length) :
    segE l i e = l[i] :: segE l (i + 1) e := by
  unfold segE
  rw [List.drop_eq_getElem_cons hl, show e - i = (e - (i + 1)) + 1 by omega, List.take_succ_cons]

theorem segE_nil (l : List ℕ) (i e : ℕ) (hi : e ≤ i) : segE l i e = [] := by
  unfold segE; rw [show e - i = 0 by omega]; simp

theorem drop_cons_eq {L r : List ℕ} {m x : ℕ} (h : L.drop m = x :: r) :
    ∃ hm : m < L.length, L[m] = x ∧ L.drop (m + 1) = r := by
  have hm : m < L.length := by
    by_contra hc; rw [List.drop_eq_nil_of_le (by omega)] at h; simp at h
  rw [List.drop_eq_getElem_cons hm] at h
  simp only [List.cons.injEq] at h
  exact ⟨hm, h.1, h.2⟩

/-- The merge loop's state after `m` outputs. -/
def MInv (a b : ℕ) (l Fk : List ℕ) (o e1 e2 : ℕ) (σ : St) (m : ℕ) (τ : St) : Prop :=
  ∃ i j, τ.reg oI = i ∧ τ.reg oJ = j ∧ o ≤ i ∧ i ≤ e1 ∧ e1 ≤ j ∧ j ≤ e2 ∧ i - o + (j - e1) = m ∧
    τ.reg oT = o + m ∧
    (mrg (segE l o e1) (segE l e1 e2)).drop m = mrg (segE l i e1) (segE l j e2) ∧
    ArrL b (Fk ++ (mrg (segE l o e1) (segE l e1 e2)).take m) τ ∧
    (∀ y, y ≠ oI → y ≠ oJ → y ≠ oT → y ≠ oM → τ.reg y = σ.reg y) ∧
    (∀ c, c ≠ b → τ.arr c = σ.arr c) ∧ τ.pos = σ.pos

theorem lt_of_A (hA : 1 ≤ E.A) (hw : 1 ≤ E.w) {x : ℕ} (h : E.A * (x + 1) ≤ 2 ^ (E.w - 1)) : x < 2 ^ E.w := by
  have e : 2 ^ E.w = 2 * 2 ^ (E.w - 1) := by rw [← pow_succ']; congr 1; omega
  have : x + 1 ≤ E.A * (x + 1) := Nat.le_mul_of_pos_left _ hA
  omega

theorem A_le {N : ℕ} (hNw : E.A * (N + 2) ≤ 2 ^ (E.w - 1)) {x : ℕ} (hx : x ≤ N + 1) : E.A * (x + 1) ≤ 2 ^ (E.w - 1) :=
  le_trans (Nat.mul_le_mul_left _ (by omega)) hNw

theorem minv_push (a b : ℕ) (l Fk : List ℕ) (o e1 e2 : ℕ) (σ : St) (hab : a ≠ b) (m : ℕ) (τ : St)
    (hF : Fk.length = o) (i' j' x : ℕ) (hoi : o ≤ i') (hie : i' ≤ e1) (hej : e1 ≤ j') (hje : j' ≤ e2)
    (hm : i' - o + (j' - e1) = m + 1)
    (hdrop : (mrg (segE l o e1) (segE l e1 e2)).drop m = x :: mrg (segE l i' e1) (segE l j' e2))
    (hb : ArrL b (Fk ++ (mrg (segE l o e1) (segE l e1 e2)).take m) τ)
    (hreg : ∀ y, y ≠ oI → y ≠ oJ → y ≠ oT → y ≠ oM → τ.reg y = σ.reg y)
    (harr : ∀ c, c ≠ b → τ.arr c = σ.arr c) (hpos : τ.pos = σ.pos) (τ' : St)
    (h1 : τ'.reg oI = i') (h2 : τ'.reg oJ = j') (h3 : τ'.reg oT = o + (m + 1))
    (h4 : ∀ L, ArrL b L τ → L.length = o + m → ArrL b (L ++ [x]) τ')
    (h5 : ∀ y, y ≠ oI → y ≠ oJ → y ≠ oT → y ≠ oM → τ'.reg y = τ.reg y)
    (h6 : ∀ c, c ≠ b → τ'.arr c = τ.arr c) (h7 : τ'.pos = τ.pos) :
    MInv a b l Fk o e1 e2 σ (m + 1) τ' := by
  obtain ⟨hmL, hx, hr⟩ := drop_cons_eq hdrop
  refine ⟨i', j', h1, h2, hoi, hie, hej, hje, hm, h3, hr, ?_, ?_, ?_, by rw [h7, hpos]⟩
  · rw [List.take_succ_eq_append_getElem hmL, ← List.append_assoc, hx]
    apply h4 _ hb
    rw [List.length_append, List.length_take, hF]; omega
  · intro y a1 a2 a3 a4; rw [h5 y a1 a2 a3 a4, hreg y a1 a2 a3 a4]
  · intro c hc; rw [h6 c hc, harr c hc]

theorem mrg_step (a b : ℕ) (l Fk : List ℕ) (o e1 e2 : ℕ) (σ : St) (hab : a ≠ b) (hA : 1 ≤ E.A) (hw : 1 ≤ E.w)
    (hNw : E.A * (l.length + 2) ≤ 2 ^ (E.w - 1)) (hla : ArrL a l σ) (hF : Fk.length = o)
    (he1 : σ.reg oE1 = e1) (he2 : σ.reg oE2 = e2) (h12 : e1 ≤ e2) (h2l : e2 ≤ l.length)
    (m : ℕ) (hm : m < e2 - o) (τ : St) (hI : MInv a b l Fk o e1 e2 σ m τ) :
    ∃ τ' c1, den E (mrgB a b) (τ.set oM m) = (.ok τ', c1) ∧ c1 ≤ 40 ∧ MInv a b l Fk o e1 e2 σ (m + 1) τ' := by
  obtain ⟨i, j, hi, hj, hoi, hie, hej, hje, hm', ht, hdrop, hb, hreg, harr, hpos⟩ := hI
  have hi1 : (τ.set oM m).reg oI = i := by simp [hi]
  have hj1 : (τ.set oM m).reg oJ = j := by simp [hj]
  have ht1 : (τ.set oM m).reg oT = o + m := by simp [ht]
  have he1' : (τ.set oM m).reg oE1 = e1 := by
    simp only [St.set_reg]; rw [if_neg (by decide), hreg _ (by decide) (by decide) (by decide) (by decide), he1]
  have he2' : (τ.set oM m).reg oE2 = e2 := by
    simp only [St.set_reg]; rw [if_neg (by decide), hreg _ (by decide) (by decide) (by decide) (by decide), he2]
  have hiA : E.A * (i + 1) ≤ 2 ^ (E.w - 1) := A_le hNw (by omega)
  have hjA : E.A * (j + 1) ≤ 2 ^ (E.w - 1) := A_le hNw (by omega)
  have htA : E.A * (o + m + 1) ≤ 2 ^ (E.w - 1) := A_le hNw (by omega)
  have he1A : E.A * (e1 + 1) ≤ 2 ^ (E.w - 1) := A_le hNw (by omega)
  have he2A : E.A * (e2 + 1) ≤ 2 ^ (E.w - 1) := A_le hNw (by omega)
  have hiw : i % 2 ^ E.w = i := Nat.mod_eq_of_lt (lt_of_A hA hw hiA)
  have hjw : j % 2 ^ E.w = j := Nat.mod_eq_of_lt (lt_of_A hA hw hjA)
  have he1w : e1 % 2 ^ E.w = e1 := Nat.mod_eq_of_lt (lt_of_A hA hw he1A)
  have he2w : e2 % 2 ^ E.w = e2 := Nat.mod_eq_of_lt (lt_of_A hA hw he2A)
  have hta : τ.arr a = σ.arr a := harr a hab
  have hE1 : τ.reg oE1 = e1 := by rw [hreg _ (by decide) (by decide) (by decide) (by decide), he1]
  have hE2 : τ.reg oE2 = e2 := by rw [hreg _ (by decide) (by decide) (by decide) (by decide), he2]
  by_cases hie' : i < e1
  · by_cases hje' : j < e2
    · have hli : τ.arr a i = l[i]'(by omega) := by rw [hta]; exact hla i _
      have hlj : τ.arr a j = l[j]'(by omega) := by rw [hta]; exact hla j _
      by_cases hc : l[j]'(by omega) < l[i]'(by omega)
      · have hd : den E (mrgB a b) (τ.set oM m) =
            ((den E (tkJ a b) (τ.set oM m)).1, 15 + (den E (tkJ a b) (τ.set oM m)).2) := by
          simp [mrgB, den, ev, sf, hi, hj, hE1, hE2, hiw, hjw, he1w, he2w, hie', hje', hli, hlj, hc, hiA, hjA] <;> omega
        rw [tkJ_den a b _ j (o + m) hj1 ht1 hjA htA hA hw] at hd
        refine ⟨_, _, hd, by norm_num, ?_⟩
        apply minv_push a b l Fk o e1 e2 σ hab m τ hF i (j + 1) (l[j]'(by omega)) hoi hie (by omega) (by omega)
          (by omega) ?_ hb hreg harr hpos
        · simp [hi]
        · simp
        · simp <;> omega
        · intro L hL hLl; rw [← hLl]; simp only [St.set_arr]; rw [hlj]
          exact ArrL.set (ArrL.set (ArrL.push (ArrL.set hL _ _) _) _ _) _ _
        · intro y a1 a2 a3 a4; simp [a1, a2, a3, a4]
        · intro c hc; funext k; simp [St.setA_arr, hc]
        · simp
        · rw [hdrop, segE_cons l i e1 hie' (by omega), segE_cons l j e2 hje' (by omega)]
          unfold mrg
          rw [List.cons_merge_cons_neg _ _ _ (by simp [leB]; omega), ← segE_cons l i e1 hie' (by omega)]
      · have hd : den E (mrgB a b) (τ.set oM m) =
            ((den E (tkI a b) (τ.set oM m)).1, 16 + (den E (tkI a b) (τ.set oM m)).2) := by
          simp [mrgB, den, ev, sf, hi, hj, hE1, hE2, hiw, hjw, he1w, he2w, hie', hje', hli, hlj, hc, hiA, hjA] <;> omega
        rw [tkI_den a b _ i (o + m) hi1 ht1 hiA htA hA hw] at hd
        refine ⟨_, _, hd, by norm_num, ?_⟩
        apply minv_push a b l Fk o e1 e2 σ hab m τ hF (i + 1) j (l[i]'(by omega)) (by omega) (by omega) hej hje
          (by omega) ?_ hb hreg harr hpos
        · simp
        · simp [hj]
        · simp <;> omega
        · intro L hL hLl; rw [← hLl]; simp only [St.set_arr]; rw [hli]
          exact ArrL.set (ArrL.set (ArrL.push (ArrL.set hL _ _) _) _ _) _ _
        · intro y a1 a2 a3 a4; simp [a1, a2, a3, a4]
        · intro c hc; funext k; simp [St.setA_arr, hc]
        · simp
        · rw [hdrop, segE_cons l i e1 hie' (by omega), segE_cons l j e2 hje' (by omega)]
          unfold mrg
          rw [List.cons_merge_cons_pos _ _ _ (by simp [leB]; omega), ← segE_cons l j e2 hje' (by omega)]
    · have hli : τ.arr a i = l[i]'(by omega) := by rw [hta]; exact hla i _
      have hd : den E (mrgB a b) (τ.set oM m) =
          ((den E (tkI a b) (τ.set oM m)).1, 7 + (den E (tkI a b) (τ.set oM m)).2) := by
        simp [mrgB, den, ev, sf, hi, hj, hE1, hE2, hiw, hjw, he1w, he2w, hie', hje'] <;> omega
      rw [tkI_den a b _ i (o + m) hi1 ht1 hiA htA hA hw] at hd
      refine ⟨_, _, hd, by norm_num, ?_⟩
      apply minv_push a b l Fk o e1 e2 σ hab m τ hF (i + 1) j (l[i]'(by omega)) (by omega) (by omega) hej hje
        (by omega) ?_ hb hreg harr hpos
      · simp
      · simp [hj]
      · simp <;> omega
      · intro L hL hLl; rw [← hLl]; simp only [St.set_arr]; rw [hli]
        exact ArrL.set (ArrL.set (ArrL.push (ArrL.set hL _ _) _) _ _) _ _
      · intro y a1 a2 a3 a4; simp [a1, a2, a3, a4]
      · intro c hc; funext k; simp [St.setA_arr, hc]
      · simp
      · rw [hdrop, segE_cons l i e1 hie' (by omega), segE_nil l j e2 (by omega)]
        unfold mrg
        simp
  · have hie2 : i = e1 := by omega
    have hje' : j < e2 := by omega
    have hlj : τ.arr a j = l[j]'(by omega) := by rw [hta]; exact hla j _
    have hd : den E (mrgB a b) (τ.set oM m) =
        ((den E (tkJ a b) (τ.set oM m)).1, 4 + (den E (tkJ a b) (τ.set oM m)).2) := by
      simp [mrgB, den, ev, sf, hi, hj, hE1, hE2, hiw, hjw, he1w, he2w, hie'] <;> omega
    rw [tkJ_den a b _ j (o + m) hj1 ht1 hjA htA hA hw] at hd
    refine ⟨_, _, hd, by norm_num, ?_⟩
    apply minv_push a b l Fk o e1 e2 σ hab m τ hF i (j + 1) (l[j]'(by omega)) hoi hie (by omega) (by omega)
      (by omega) ?_ hb hreg harr hpos
    · simp [hi]
    · simp
    · simp <;> omega
    · intro L hL hLl; rw [← hLl]; simp only [St.set_arr]; rw [hlj]
      exact ArrL.set (ArrL.set (ArrL.push (ArrL.set hL _ _) _) _ _) _ _
    · intro y a1 a2 a3 a4; simp [a1, a2, a3, a4]
    · intro c hc; funext k; simp [St.setA_arr, hc]
    · simp
    · rw [hdrop, segE_nil l i e1 (by omega), segE_cons l j e2 hje' (by omega)]
      unfold mrg
      simp

theorem length_mrg_segE (l : List ℕ) (o e1 e2 : ℕ) (h1 : o ≤ e1) (h2 : e1 ≤ e2) (h3 : e2 ≤ l.length) :
    (mrg (segE l o e1) (segE l e1 e2)).length = e2 - o := by
  unfold mrg; rw [List.length_merge, length_segE, length_segE]; omega

/-- **The merge loop.** -/
theorem mrg_loop (a b : ℕ) (l Fk : List ℕ) (o e1 e2 : ℕ) (σ : St) (hab : a ≠ b) (hA : 1 ≤ E.A) (hw : 1 ≤ E.w)
    (hNw : E.A * (l.length + 2) ≤ 2 ^ (E.w - 1)) (hla : ArrL a l σ) (hlb : ArrL b Fk σ) (hF : Fk.length = o)
    (hi : σ.reg oI = o) (hj : σ.reg oJ = e1) (ht : σ.reg oT = o) (hC : σ.reg oC = e2 - o)
    (he1 : σ.reg oE1 = e1) (he2 : σ.reg oE2 = e2) (h01 : o ≤ e1) (h12 : e1 ≤ e2) (h2l : e2 ≤ l.length) :
    ∃ τ c, den E (.rep oM oC (mrgB a b)) σ = (.ok τ, c) ∧ c ≤ (e2 - o) * 43 + 3 ∧
      ArrL b (Fk ++ mrg (segE l o e1) (segE l e1 e2)) τ ∧
      (∀ y, y ≠ oI → y ≠ oJ → y ≠ oT → y ≠ oM → τ.reg y = σ.reg y) ∧
      (∀ c, c ≠ b → τ.arr c = σ.arr c) ∧ τ.pos = σ.pos := by
  have hCw : σ.reg oC < 2 ^ E.w := by rw [hC]; have := lt_of_A hA hw (A_le hNw (x := l.length) (by omega)); omega
  obtain ⟨τ, c, hd, hc, hI⟩ := rep_inv (s := mrgB a b) (c := oM) (n := oC) hCw 40
    (MInv a b l Fk o e1 e2 σ)
    ⟨o, e1, hi, hj, le_refl _, h01, le_refl _, h12, by omega, by rw [ht]; rfl, by simp, by simpa using hlb,
      fun _ _ _ _ _ => rfl, fun _ _ => rfl, rfl⟩
    (fun m hm τ hI => mrg_step a b l Fk o e1 e2 σ hab hA hw hNw hla hF he1 he2 h12 h2l m (by omega) τ hI)
  obtain ⟨i, j, -, -, -, -, -, -, -, -, -, hb, hreg, harr, hpos⟩ := hI
  refine ⟨τ.set oM (σ.reg oC), c, hd, by rw [hC] at hc; omega, ?_, ?_, ?_, by simp [hpos]⟩
  · rw [hC, List.take_of_length_le (by rw [length_mrg_segE l o e1 e2 h01 h12 h2l])] at hb
    exact ArrL.set hb _ _
  · intro y a1 a2 a3 a4; simp only [St.set_reg, a4, if_false]; exact hreg y a1 a2 a3 a4
  · intro c hc'; simp only [St.set_arr]; exact harr c hc'

end

/-! ## One pass -/

/-- Set up the merge of pair `oK`: `o = 2 W k`, `e1 = min (o + W) N`, `e2 = min (o + 2W) N`. -/
def msSetP : Cm :=
  .seq (.asg oO (.bin .mul (.bin .mul (.k 2) (.r oW)) (.r oK)))
  (.seq (.asg oE1 (.bin .add (.r oO) (.r oW)))
  (.seq (.ite (.r oE1) (.r oN) .skip (.asg oE1 (.r oN)))
  (.seq (.asg oE2 (.bin .add (.r oO) (.bin .mul (.k 2) (.r oW))))
  (.seq (.ite (.r oE2) (.r oN) .skip (.asg oE2 (.r oN)))
  (.seq (.asg oC (.bin .sub (.r oE2) (.r oO)))
  (.seq (.asg oI (.r oO)) (.seq (.asg oJ (.r oE1)) (.asg oT (.r oO)))))))))

def pairB (a b : ℕ) : Cm := .seq msSetP (.rep oM oC (mrgB a b))

theorem cc_two : cc 2 = 4 := by rw [cc]; simp

theorem opv_sub_le (w x y : ℕ) (h : y ≤ x) (hx : x < 2 ^ w) : opv w .sub x y = x - y := by
  simp only [opv]
  rw [show 2 ^ w - y + x = (x - y) + 2 ^ w by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

section
variable {E : Env}

theorem setP_den (τ : St) (W N k : ℕ) (hW : τ.reg oW = W) (hN : τ.reg oN = N) (hk : τ.reg oK = k)
    (hW0 : 0 < W) (hWN : W < N) (hkN : 2 * W * k < N) (hNw : 4 * N + 4 ≤ 2 ^ (E.w - 1)) (hw : 1 ≤ E.w) :
    ∃ c, den E msSetP τ = (.ok (((((((τ.set oO (oo W k)).set oE1 (e1 W N k)).set oE2 (e2 W N k)).set oC
        (e2 W N k - oo W k)).set oI (oo W k)).set oJ (e1 W N k)).set oT (oo W k)), c) ∧ c ≤ 60 := by
  have e : 2 ^ E.w = 2 * 2 ^ (E.w - 1) := by rw [← pow_succ']; congr 1; omega
  have m2 : 2 % 2 ^ E.w = 2 := Nat.mod_eq_of_lt (by omega)
  have mW : W % 2 ^ E.w = W := Nat.mod_eq_of_lt (by omega)
  have mN : N % 2 ^ E.w = N := Nat.mod_eq_of_lt (by omega)
  have hk' : k ≤ 2 * W * k := by nlinarith
  have mk : k % 2 ^ E.w = k := Nat.mod_eq_of_lt (by omega)
  have m2W : 2 * W % 2 ^ E.w = 2 * W := Nat.mod_eq_of_lt (by omega)
  have mo : 2 * W * k % 2 ^ E.w = 2 * W * k := Nat.mod_eq_of_lt (by omega)
  have mo1 : (2 * W * k + W) % 2 ^ E.w = 2 * W * k + W := Nat.mod_eq_of_lt (by omega)
  have mo2 : (2 * W * k + 2 * W) % 2 ^ E.w = 2 * W * k + 2 * W := Nat.mod_eq_of_lt (by omega)
  have he1 : e1 W N k = min (2 * W * k + W) N := rfl
  have he2 : e2 W N k = min (2 * W * k + 2 * W) N := rfl
  have hoo : oo W k = 2 * W * k := rfl
  have me1 : e1 W N k % 2 ^ E.w = e1 W N k := Nat.mod_eq_of_lt (by rw [he1]; omega)
  have me2 : e2 W N k % 2 ^ E.w = e2 W N k := Nat.mod_eq_of_lt (by rw [he2]; omega)
  have hsub : opv E.w .sub (e2 W N k) (2 * W * k) = e2 W N k - 2 * W * k :=
    opv_sub_le _ _ _ (by rw [he2]; omega) (by rw [he2]; omega)
  have msub : (e2 W N k - 2 * W * k) % 2 ^ E.w = e2 W N k - 2 * W * k := Nat.mod_eq_of_lt (by rw [he2]; omega)
  refine ⟨(den E msSetP τ).2, ?_, ?_⟩
  · apply den_fst
    by_cases c1 : 2 * W * k + W < N <;> by_cases c2 : 2 * W * k + 2 * W < N
    all_goals
      have h1 : e1 W N k = (if 2 * W * k + W < N then 2 * W * k + W else N) := by rw [he1]; split_ifs <;> omega
      have h2 : e2 W N k = (if 2 * W * k + 2 * W < N then 2 * W * k + 2 * W else N) := by rw [he2]; split_ifs <;> omega
      simp [msSetP, den, ev, sf, opv, hW, hN, hk, m2, mW, mN, mk, m2W, mo, mo1, mo2, hoo, c1, c2, St.set_set, cc_two]
      have hs : ∀ x y, x ≤ y → y < 2 ^ E.w → (2 ^ E.w - x + y) % 2 ^ E.w = y - x :=
        fun x y h1 h2 => opv_sub_le E.w y x h1 h2
      rw [hs _ _ (by omega) (by omega), h1, h2]
      simp [c1, c2]
  · by_cases c1 : 2 * W * k + W < N <;> by_cases c2 : 2 * W * k + 2 * W < N <;>
      simp [msSetP, den, ev, sf, opv, hW, hN, hk, m2, mW, mN, mk, m2W, mo, mo1, mo2, hoo, c1, c2, St.set_set, cc_two]


/-- State of a pass after `k` pairs. -/
def msPInv (b : ℕ) (W : ℕ) (l : List ℕ) (σ : St) (k : ℕ) (τ : St) : Prop :=
  ArrL b (FF W l k) τ ∧ (∀ y, y ≠ oK → (y < oO ∨ oM < y) → τ.reg y = σ.reg y) ∧
    (∀ c, c ≠ b → τ.arr c = σ.arr c) ∧ τ.pos = σ.pos

theorem pair_step (a b : ℕ) (l : List ℕ) (W : ℕ) (σ : St) (hab : a ≠ b) (hA : 1 ≤ E.A) (hw : 1 ≤ E.w)
    (hNw : E.A * (4 * l.length + 4) ≤ 2 ^ (E.w - 1)) (hla : ArrL a l σ) (hN : σ.reg oN = l.length)
    (hW : σ.reg oW = W) (hW0 : 0 < W) (hWN : W < l.length)
    (k : ℕ) (hk : k < npr W l.length) (τ : St) (hI : msPInv b W l σ k τ) :
    ∃ τ' c1, den E (pairB a b) (τ.set oK k) = (.ok τ', c1) ∧ c1 ≤ 63 + 86 * W ∧ msPInv b W l σ (k + 1) τ' := by
  obtain ⟨hb, hreg, harr, hpos⟩ := hI
  have hNw' : 4 * l.length + 4 ≤ 2 ^ (E.w - 1) := le_trans (Nat.le_mul_of_pos_left _ hA) hNw
  have hNw2 : E.A * (l.length + 2) ≤ 2 ^ (E.w - 1) := le_trans (Nat.mul_le_mul_left _ (by omega)) hNw
  have hlo := oo_lt W l.length k hW0 hk
  have hτW : (τ.set oK k).reg oW = W := by
    simp only [St.set_reg]; rw [if_neg (by decide), hreg _ (by decide) (by decide), hW]
  have hτN : (τ.set oK k).reg oN = l.length := by
    simp only [St.set_reg]; rw [if_neg (by decide), hreg _ (by decide) (by decide), hN]
  have hτK : (τ.set oK k).reg oK = k := by simp
  obtain ⟨c0, hs, hc0⟩ := setP_den (E := E) (τ.set oK k) W l.length k hτW hτN hτK hW0 hWN hlo hNw' hw
  set σm := (((((((τ.set oK k).set oO (oo W k)).set oE1 (e1 W l.length k)).set oE2 (e2 W l.length k)).set oC
        (e2 W l.length k - oo W k)).set oI (oo W k)).set oJ (e1 W l.length k)).set oT (oo W k) with hσm
  have hlen := length_FF W l hW0 k (by omega)
  have hma : ArrL a l σm := by
    intro i hi; simp only [σm, St.set_arr]; rw [harr a hab]; exact hla i hi
  have hmb : ArrL b (FF W l k) σm := by
    intro i hi; simp only [σm, St.set_arr]; exact hb i hi
  have he1 : oo W k ≤ e1 W l.length k := by unfold e1; omega
  have he12 : e1 W l.length k ≤ e2 W l.length k := by unfold e1 e2; omega
  have he2l : e2 W l.length k ≤ l.length := by unfold e2; omega
  obtain ⟨τ2, c2, hd2, hc2, hb2, hreg2, harr2, hpos2⟩ := mrg_loop (E := E) a b l (FF W l k) (oo W k)
    (e1 W l.length k) (e2 W l.length k) σm hab hA hw hNw2 hma hmb (by rw [hlen]; omega)
    (by simp [σm]) (by simp [σm]) (by simp [σm]) (by simp [σm]) (by simp [σm]) (by simp [σm]) he1 he12 he2l
  refine ⟨τ2, c0 + c2, by rw [pairB, den_seq_ok hs, hd2], ?_, ?_, ?_, ?_, ?_⟩
  · have : e2 W l.length k - oo W k ≤ 2 * W := by unfold e2; omega
    have : (e2 W l.length k - oo W k) * 43 ≤ 2 * W * 43 := Nat.mul_le_mul_right _ this
    omega
  · rw [FF_succ]; exact hb2
  · intro y h1 h2
    rw [hreg2 y (by omega) (by omega) (by omega) (by omega)]
    simp only [σm, St.set_reg]
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
      if_neg (by omega), if_neg (by omega), if_neg h1]
    exact hreg y h1 h2
  · intro c hc; rw [harr2 c hc]; simp only [σm, St.set_arr]; exact harr c hc
  · rw [hpos2]; simp [σm, hpos]

end

def nprE : Ex := .bin .div (.bin .sub (.bin .add (.r oN) (.bin .mul (.k 2) (.r oW))) (.k 1)) (.bin .mul (.k 2) (.r oW))

def msPassC (a b : ℕ) : Cm := .seq (.asg oQ nprE) (.rep oK oQ (pairB a b))

section
variable {E : Env}

theorem npr_den (σ : St) (W N : ℕ) (hW : σ.reg oW = W) (hN : σ.reg oN = N) (hW0 : 0 < W) (hWN : W < N)
    (hNw : 4 * N + 4 ≤ 2 ^ (E.w - 1)) (hw : 1 ≤ E.w) :
    den E (.asg oQ nprE) σ = (.ok (σ.set oQ (npr W N)), 20) := by
  have e : 2 ^ E.w = 2 * 2 ^ (E.w - 1) := by rw [← pow_succ']; congr 1; omega
  have m1 : 1 % 2 ^ E.w = 1 := Nat.mod_eq_of_lt (by omega)
  have m2 : 2 % 2 ^ E.w = 2 := Nat.mod_eq_of_lt (by omega)
  have mW : W % 2 ^ E.w = W := Nat.mod_eq_of_lt (by omega)
  have mN : N % 2 ^ E.w = N := Nat.mod_eq_of_lt (by omega)
  have m2W : 2 * W % 2 ^ E.w = 2 * W := Nat.mod_eq_of_lt (by omega)
  have mNW : (N + 2 * W) % 2 ^ E.w = N + 2 * W := Nat.mod_eq_of_lt (by omega)
  have hsub : opv E.w .sub (N + 2 * W) 1 = N + 2 * W - 1 := opv_sub_le _ _ _ (by omega) (by omega)
  have hle : npr W N ≤ N + 2 * W - 1 := Nat.div_le_self _ _
  have mq : npr W N % 2 ^ E.w = npr W N := Nat.mod_eq_of_lt (by omega)
  simp only [opv] at hsub
  simp [den, ev, sf, opv, hW, hN, m1, m2, mW, mN, m2W, mNW, hsub, nprE, cc_two]
  exact congrArg _ mq

theorem pass_den (a b : ℕ) (l : List ℕ) (W : ℕ) (σ : St) (hab : a ≠ b) (hA : 1 ≤ E.A) (hw : 1 ≤ E.w)
    (hNw : E.A * (4 * l.length + 4) ≤ 2 ^ (E.w - 1)) (hla : ArrL a l σ) (hN : σ.reg oN = l.length)
    (hW : σ.reg oW = W) (hW0 : 0 < W) (hWN : W < l.length) :
    ∃ τ c, den E (msPassC a b) σ = (.ok τ, c) ∧ c ≤ 23 + npr W l.length * (66 + 86 * W) ∧
      ArrL b (passL W l) τ ∧ (∀ y, (y < oK ∨ oM < y) → τ.reg y = σ.reg y) ∧
      (∀ c, c ≠ b → τ.arr c = σ.arr c) ∧ τ.pos = σ.pos := by
  have hNw' : 4 * l.length + 4 ≤ 2 ^ (E.w - 1) := le_trans (Nat.le_mul_of_pos_left _ hA) hNw
  have e : 2 ^ E.w = 2 * 2 ^ (E.w - 1) := by rw [← pow_succ']; congr 1; omega
  have hq := npr_den (E := E) σ W l.length hW hN hW0 hWN hNw' hw
  have hle : npr W l.length ≤ l.length + 2 * W - 1 := Nat.div_le_self _ _
  set σq := σ.set oQ (npr W l.length) with hσq
  have hQ : σq.reg oQ < 2 ^ E.w := by simp [σq]; omega
  obtain ⟨τ, c, hd, hc, hI⟩ := rep_inv (s := pairB a b) (c := oK) (n := oQ) hQ (63 + 86 * W)
    (msPInv b W l σq) ⟨by intro i hi; simp [FF] at hi, fun _ _ _ => rfl, fun _ _ => rfl, rfl⟩
    (fun k hk τ hI => pair_step a b l W σq hab hA hw hNw (fun i hi => by simpa [σq] using hla i hi)
      (by simp [σq, hN]) (by simp [σq, hW]) hW0 hWN k (by simpa [σq] using hk) τ hI)
  obtain ⟨hb, hreg, harr, hpos⟩ := hI
  have hQv : σq.reg oQ = npr W l.length := by simp [σq]
  rw [hQv] at hd hc hb
  refine ⟨τ.set oK (npr W l.length), 20 + c, by rw [msPassC, den_seq_ok hq, hd], ?_, ?_, ?_, ?_, ?_⟩
  · have : npr W l.length * (63 + 86 * W + 3) = npr W l.length * (66 + 86 * W) := by ring
    omega
  · exact ArrL.set hb _ _
  · intro y hy
    simp only [St.set_reg]
    rw [if_neg (by omega), hreg y (by omega) (by omega)]
    simp only [σq, St.set_reg]; rw [if_neg (by omega)]
  · intro c hc'; simp only [St.set_arr]; rw [harr c hc']; rfl
  · simp [hpos, σq]
end

def copyC (a b : ℕ) : Cm := .rep oX oN (.sto a (.r oX) (.ld b (.r oX)))

section
variable {E : Env}

theorem copy_den (a b : ℕ) (L : List ℕ) (σ : St) (hab : a ≠ b) (hA : 1 ≤ E.A) (hw : 1 ≤ E.w)
    (hNw : E.A * (L.length + 2) ≤ 2 ^ (E.w - 1)) (hlb : ArrL b L σ) (hN : σ.reg oN = L.length) :
    ∃ τ c, den E (copyC a b) σ = (.ok τ, c) ∧ c ≤ L.length * 11 + 3 ∧ ArrL a L τ ∧
      (∀ y, y ≠ oX → τ.reg y = σ.reg y) ∧ (∀ c, c ≠ a → τ.arr c = σ.arr c) ∧ τ.pos = σ.pos := by
  have hNw' : σ.reg oN < 2 ^ E.w := by rw [hN]; exact lt_of_A hA hw (A_le hNw (by omega))
  obtain ⟨τ, c, hd, hc, hI⟩ := rep_inv (s := .sto a (.r oX) (.ld b (.r oX))) (c := oX) (n := oN) hNw' 8
    (fun x τ => ArrL a (L.take x) τ ∧ (∀ y, y ≠ oX → τ.reg y = σ.reg y) ∧ (∀ c, c ≠ a → τ.arr c = σ.arr c) ∧
      τ.pos = σ.pos)
    ⟨by intro i hi; simp at hi, fun _ _ => rfl, fun _ _ => rfl, rfl⟩
    (by
      intro x hx τ ⟨ha, hreg, harr, hpos⟩
      rw [hN] at hx
      have hxA : E.A * (x + 1) ≤ 2 ^ (E.w - 1) := A_le hNw (by omega)
      have hxw : x % 2 ^ E.w = x := Nat.mod_eq_of_lt (lt_of_A hA hw hxA)
      have hbx : τ.arr b x = L[x] := by rw [harr b hab.symm]; exact hlb x hx
      refine ⟨(τ.set oX x).setA a x (L[x]), 8, ?_, le_refl _, ?_, ?_, ?_, ?_⟩
      · simp [den, ev, sf, hxw, hxA, hbx]
      · rw [List.take_succ_eq_append_getElem hx]
        have := ArrL.push (ArrL.set ha oX x) (L[x])
        rwa [List.length_take, min_eq_left (by omega)] at this
      · intro y hy; simp [hy]; exact hreg y hy
      · intro c hc; funext k; simp [hc]; exact congrFun (harr c hc) k
      · simp [hpos])
  obtain ⟨ha, hreg, harr, hpos⟩ := hI
  refine ⟨τ.set oX (σ.reg oN), c, hd, by rw [hN] at hc; omega, ?_, ?_, ?_, by simp [hpos]⟩
  · rw [hN, List.take_of_length_le (le_refl _)] at ha; exact ArrL.set ha _ _
  · intro y hy; simp [hy]; exact hreg y hy
  · intro c hc; simp only [St.set_arr]; exact harr c hc

end

def outerB (a b : ℕ) : Cm :=
  .ite (.r oW) (.r oN) (.seq (msPassC a b) (.seq (copyC a b) (.asg oW (.bin .mul (.k 2) (.r oW))))) .skip

def sortC (a b : ℕ) : Cm := .seq (.asg oW (.k 1)) (.rep oP oN (outerB a b))

section
variable {E : Env}

theorem npr_le (W N : ℕ) (hW : 0 < W) : npr W N ≤ N := by
  have h := npr_mul_le W N hW
  by_contra hc; push_neg at hc
  have : (N + 1) * (2 * W) ≤ npr W N * (2 * W) := Nat.mul_le_mul_right _ hc
  have e : (N + 1) * (2 * W) = 2 * W * N + 2 * W := by ring
  have : N ≤ 2 * W * N := by nlinarith
  omega

theorem npr_cost (W N : ℕ) (hW : 0 < W) (hWN : W < N) : npr W N * (66 + 86 * W) ≤ 195 * N := by
  have h1 := npr_mul_le W N hW
  have h2 := npr_le W N hW
  have e : npr W N * (66 + 86 * W) = 66 * npr W N + 43 * (npr W N * (2 * W)) := by ring
  omega

/-- The sort's state after `p` passes of the outer loop. -/
def SInv (a b : ℕ) (L : List ℕ) (σ : St) (p : ℕ) (τ : St) : Prop :=
  ∃ l W, τ.reg oW = W ∧ 0 < W ∧ W ≤ 2 ^ p ∧ W ≤ 2 * L.length + 1 ∧ (W < L.length → W = 2 ^ p) ∧
    ArrL a l τ ∧ l.Perm L ∧ RS W l ∧ (∀ y, (y < oW ∨ oX < y) → τ.reg y = σ.reg y) ∧
    (∀ c, c ≠ a → c ≠ b → τ.arr c = σ.arr c) ∧ τ.pos = σ.pos

theorem outer_step (a b : ℕ) (L : List ℕ) (σ : St) (hab : a ≠ b) (hA : 1 ≤ E.A) (hw : 1 ≤ E.w)
    (hNw : E.A * (4 * L.length + 4) ≤ 2 ^ (E.w - 1)) (hN : σ.reg oN = L.length)
    (p : ℕ) (τ : St) (hI : SInv a b L σ p τ) :
    ∃ τ' c1, den E (outerB a b) (τ.set oP p) = (.ok τ', c1) ∧
      c1 ≤ (if 2 ^ p < L.length then 206 * L.length + 36 else 4) ∧ SInv a b L σ (p + 1) τ' := by
  obtain ⟨l, W, hW, hW0, hWp, hW2, hWe, hla, hperm, hrs, hreg, harr, hpos⟩ := hI
  have hNw' : 4 * L.length + 4 ≤ 2 ^ (E.w - 1) := le_trans (Nat.le_mul_of_pos_left _ hA) hNw
  have e : 2 ^ E.w = 2 * 2 ^ (E.w - 1) := by rw [← pow_succ']; congr 1; omega
  have hll : l.length = L.length := hperm.length_eq
  have hτN : (τ.set oP p).reg oN = L.length := by
    simp only [St.set_reg]; rw [if_neg (by decide), hreg _ (by decide), hN]
  have hτW : (τ.set oP p).reg oW = W := by simp [hW]
  have hτN0 : τ.reg oN = L.length := by rw [hreg _ (by decide), hN]
  have mW : W % 2 ^ E.w = W := Nat.mod_eq_of_lt (by omega)
  have mN : L.length % 2 ^ E.w = L.length := Nat.mod_eq_of_lt (by omega)
  have p2 : 2 ^ (p + 1) = 2 * 2 ^ p := by rw [pow_succ]; ring
  by_cases hc : W < L.length
  · have hWp' := hWe hc
    -- the pass
    obtain ⟨τ2, c2, hd2, hc2, hb2, hreg2, harr2, hpos2⟩ := pass_den (E := E) a b l W (τ.set oP p) hab hA hw
      (by rw [hll]; exact hNw) (by intro i hi; simpa using hla i hi) (by rw [hτN, hll]) hτW hW0 (by omega)
    have hlen := length_passL W l hW0
    obtain ⟨τ3, c3, hd3, hc3, ha3, hreg3, harr3, hpos3⟩ := copy_den (E := E) a b (passL W l) τ2 hab hA hw
      (by rw [hlen, hll]; exact le_trans (Nat.mul_le_mul_left _ (by omega)) hNw) hb2
      (by rw [hreg2 _ (by decide), hτN, hlen, hll])
    have h3W : τ3.reg oW = W := by rw [hreg3 _ (by decide), hreg2 _ (by decide), hτW]
    have m2 : 2 % 2 ^ E.w = 2 := Nat.mod_eq_of_lt (by omega)
    have m2W : 2 * W % 2 ^ E.w = 2 * W := Nat.mod_eq_of_lt (by omega)
    have hd4 : den E (.asg oW (.bin .mul (.k 2) (.r oW))) τ3 = (.ok (τ3.set oW (2 * W)), 7) := by
      simp [den, ev, sf, opv, h3W, m2, mW, m2W, cc_two]
    have hite : den E (outerB a b) (τ.set oP p) =
        ((den E (.seq (msPassC a b) (.seq (copyC a b) (.asg oW (.bin .mul (.k 2) (.r oW))))) (τ.set oP p)).1,
          3 + (den E (.seq (msPassC a b) (.seq (copyC a b) (.asg oW (.bin .mul (.k 2) (.r oW))))) (τ.set oP p)).2) := by
      simp [outerB, den, ev, sf, hτW, hτN, hτN0, hW, mW, mN, hc]
    rw [den_seq_ok hd2, den_seq_ok hd3, hd4] at hite
    refine ⟨τ3.set oW (2 * W), _, hite, ?_, ?_⟩
    · have := npr_cost W L.length hW0 hc
      rw [hll] at hc2
      rw [if_pos (by rw [← hWp']; exact hc)]
      rw [hlen, hll] at hc3
      dsimp only
      omega
    · refine ⟨passL W l, 2 * W, by simp, by omega, by omega, by omega, fun _ => by omega,
        ArrL.set ha3 _ _, (passL_perm W l hW0).trans hperm, RS_pass W l hW0 hrs, ?_, ?_, ?_⟩
      · intro y hy
        simp only [St.set_reg]
        rw [if_neg (by omega), hreg3 y (by omega), hreg2 y (by omega)]
        simp only [St.set_reg]; rw [if_neg (by omega)]; exact hreg y hy
      · intro c hca hcb; simp only [St.set_arr]; rw [harr3 c hca, harr2 c hcb]; exact harr c hca hcb
      · simp [hpos3, hpos2, hpos]
  · have hite : den E (outerB a b) (τ.set oP p) = (.ok (τ.set oP p), 4) := by
      simp [outerB, den, ev, sf, hτW, hτN, hτN0, hW, mW, mN, hc]
    refine ⟨τ.set oP p, 4, hite, by split_ifs <;> omega, ?_⟩
    refine ⟨l, W, by simp [hW], hW0, by omega, hW2, fun h => absurd h hc, ?_, hperm, hrs, ?_, ?_, by simp [hpos]⟩
    · intro i hi; simpa using hla i hi
    · intro y hy; simp only [St.set_reg]; rw [if_neg (by omega)]; exact hreg y hy
    · intro c hca hcb; simp only [St.set_arr]; exact harr c hca hcb

theorem sum_ite_lt (m K : ℕ) : ∀ n, (∑ i ∈ Finset.range n, (if i < m then K else 0)) ≤ m * K
  | 0 => by simp
  | n + 1 => by
    rw [Finset.sum_range_succ]
    have ih := sum_ite_lt m K n
    by_cases h : n < m
    · rw [if_pos h]
      have : (∑ i ∈ Finset.range n, (if i < m then K else 0)) ≤ n * K := by
        calc (∑ i ∈ Finset.range n, (if i < m then K else 0)) ≤ ∑ i ∈ Finset.range n, K :=
              Finset.sum_le_sum (fun i _ => by split_ifs <;> omega)
          _ = n * K := by simp
      have : (n + 1) * K ≤ m * K := Nat.mul_le_mul_right _ h
      nlinarith
    · rw [if_neg h]; omega

theorem sort_sum (N : ℕ) :
    (∑ i ∈ Finset.range N, ((if 2 ^ i < N then 206 * N + 36 else 4) + 3)) + 7 ≤
      300 * (N * (Nat.log 2 N + 1) + 1) := by
  have h1 : (∑ i ∈ Finset.range N, ((if 2 ^ i < N then 206 * N + 36 else 4) + 3)) ≤
      ∑ i ∈ Finset.range N, ((if i < Nat.log 2 N + 1 then 206 * N + 36 else 0) + 7) := by
    apply Finset.sum_le_sum; intro i _
    by_cases h : 2 ^ i < N
    · have := Nat.le_log_of_pow_le (by norm_num : 1 < 2) (le_of_lt h)
      rw [if_pos h, if_pos (by omega)]; omega
    · rw [if_neg h]; split_ifs <;> omega
  have h1' : (∑ i ∈ Finset.range N, ((if i < Nat.log 2 N + 1 then 206 * N + 36 else 0) + 7)) =
      (∑ i ∈ Finset.range N, (if i < Nat.log 2 N + 1 then 206 * N + 36 else 0)) + 7 * N := by
    rw [Finset.sum_add_distrib]; simp [mul_comm]
  have h2 := sum_ite_lt (Nat.log 2 N + 1) (206 * N + 36) N
  have e : (Nat.log 2 N + 1) * (206 * N + 36) = 206 * (N * (Nat.log 2 N + 1)) + 36 * (Nat.log 2 N + 1) := by ring
  have h4 : Nat.log 2 N + 1 ≤ N * (Nat.log 2 N + 1) + 1 := by
    rcases Nat.eq_zero_or_pos N with h | h
    · subst h; simp
    · have := Nat.le_mul_of_pos_left (Nat.log 2 N + 1) h; omega
  have h5 : N ≤ N * (Nat.log 2 N + 1) := Nat.le_mul_of_pos_right _ (by omega)
  rw [h1'] at h1
  generalize N * (Nat.log 2 N + 1) = X at *
  omega

/-- Merge sort (no dedup): array `a` holding `L` (length in `oN`) is sorted in place, using `b` as scratch. -/
theorem sort_den (a b : ℕ) (L : List ℕ) (σ : St) (hab : a ≠ b) (hA : 1 ≤ E.A) (hw : 1 ≤ E.w)
    (hNw : E.A * (4 * L.length + 4) ≤ 2 ^ (E.w - 1)) (hla : ArrL a L σ) (hN : σ.reg oN = L.length) :
    ∃ τ c, den E (sortC a b) σ = (.ok τ, c) ∧ c ≤ 300 * (L.length * (Nat.log 2 L.length + 1) + 1) ∧
      (∃ l, ArrL a l τ ∧ l.Perm L ∧ l.Pairwise (· ≤ ·)) ∧
      (∀ y, (y < oW ∨ oX < y) → τ.reg y = σ.reg y) ∧
      (∀ c, c ≠ a → c ≠ b → τ.arr c = σ.arr c) ∧ τ.pos = σ.pos := by
  have hNw' : 4 * L.length + 4 ≤ 2 ^ (E.w - 1) := le_trans (Nat.le_mul_of_pos_left _ hA) hNw
  have e : 2 ^ E.w = 2 * 2 ^ (E.w - 1) := by rw [← pow_succ']; congr 1; omega
  have m1 : 1 % 2 ^ E.w = 1 := Nat.mod_eq_of_lt (by omega)
  have hd1 : den E (.asg oW (.k 1)) σ = (.ok (σ.set oW 1), cc 1 + 1) := by
    simp [den, ev, sf, m1]
  have hN1 : (σ.set oW 1).reg oN = L.length := by simp [hN]
  obtain ⟨τ, c', hd, hc', hI⟩ := rep_invV (E := E) (s := outerB a b) (c := oP) (n := oN) (σ := σ.set oW 1)
    (by rw [hN1]; omega) (fun p => if 2 ^ p < L.length then 206 * L.length + 36 else 4) (SInv a b L σ)
    ⟨L, 1, by simp, by omega, by simp, by omega, fun _ => by simp, by intro i hi; simpa using hla i hi,
      List.Perm.refl _, RS_one L, by intro y hy; simp only [St.set_reg]; rw [if_neg (by omega)],
      by intro c _ _; simp, by simp⟩
    (fun p _ τ hI => outer_step a b L σ hab hA hw hNw hN p τ hI)
  rw [hN1] at hd hc' hI
  obtain ⟨l, W, hW, hW0, hWp, hW2, hWe, hla', hperm, hrs, hreg, harr, hpos⟩ := hI
  have hll : l.length = L.length := hperm.length_eq
  refine ⟨τ.set oP L.length, _, by rw [sortC, den_seq_ok hd1, hd], ?_, ⟨l, ArrL.set hla' _ _, hperm, ?_⟩, ?_, ?_, ?_⟩
  · have := sort_sum L.length
    rw [cc_one]; dsimp only; omega
  · apply RS_sorted W l hrs
    rw [hll]
    by_contra hc; push_neg at hc
    have := hWe hc
    have : L.length < 2 ^ L.length := Nat.lt_two_pow_self
    omega
  · intro y hy; simp only [St.set_reg]; rw [if_neg (by omega)]; exact hreg y hy
  · intro c hca hcb; simp only [St.set_arr]; exact harr c hca hcb
  · simp [hpos]

end

theorem ddStep_last (acc : List ℕ) (y : ℕ) : (ddStep acc y).getLast? = some y := by
  unfold ddStep; split_ifs with h
  · exact h
  · exact List.getLast?_concat

theorem dd_len : ∀ (l acc : List ℕ), (l.foldl ddStep acc).length ≤ acc.length + l.length
  | [], acc => by simp
  | y :: l, acc => by
    rw [List.foldl_cons]
    have := dd_len l (ddStep acc y)
    have : (ddStep acc y).length ≤ acc.length + 1 := by unfold ddStep; split_ifs <;> simp
    simp only [List.length_cons]; omega

theorem ddL_take_succ (l : List ℕ) (D : ℕ) (hD : D < l.length) :
    ddL (l.take (D + 1)) = ddStep (ddL (l.take D)) l[D] := by
  unfold ddL; rw [List.take_succ_eq_append_getElem hD, List.foldl_append]; simp

theorem ddL_take_last (l : List ℕ) (D : ℕ) (hD : D < l.length) :
    (ddL (l.take (D + 1))).getLast? = some l[D] := by
  rw [ddL_take_succ l D hD]; exact ddStep_last _ _

theorem ddL_take_len (l : List ℕ) (D : ℕ) : (ddL (l.take D)).length ≤ D := by
  have := dd_len (l.take D) []; unfold ddL; simp at this ⊢; omega

def wrB (a b : ℕ) : Cm := .seq (.sto b (.r oL) (.ld a (.r oD))) (.asg oL (.bin .add (.r oL) (.k 1)))

def ddB (a b : ℕ) : Cm :=
  .ite (.r oD) (.k 1) (wrB a b) (.ite (.ld a (.bin .sub (.r oD) (.k 1))) (.ld a (.r oD)) (wrB a b) .skip)

def ddC (a b : ℕ) : Cm := .seq (.asg oL (.k 0)) (.rep oD oN (ddB a b))

section
variable {E : Env}

theorem dd_den (a b : ℕ) (l : List ℕ) (σ : St) (hab : a ≠ b) (hA : 1 ≤ E.A) (hw : 1 ≤ E.w)
    (hNw : E.A * (l.length + 2) ≤ 2 ^ (E.w - 1)) (hla : ArrL a l σ) (hs : l.Pairwise (· ≤ ·))
    (hN : σ.reg oN = l.length) :
    ∃ τ c, den E (ddC a b) σ = (.ok τ, c) ∧ c ≤ l.length * 43 + 5 ∧ ArrL b (ddL l) τ ∧
      τ.reg oL = (ddL l).length ∧ (∀ y, y ≠ oL → y ≠ oD → τ.reg y = σ.reg y) ∧
      (∀ c, c ≠ b → τ.arr c = σ.arr c) ∧ τ.pos = σ.pos := by
  have e : 2 ^ E.w = 2 * 2 ^ (E.w - 1) := by rw [← pow_succ']; congr 1; omega
  have hNw' : l.length + 2 ≤ 2 ^ (E.w - 1) := le_trans (Nat.le_mul_of_pos_left _ hA) hNw
  have m0 : 0 % 2 ^ E.w = 0 := Nat.zero_mod _
  have m1 : 1 % 2 ^ E.w = 1 := Nat.mod_eq_of_lt (by omega)
  have hd1 : den E (.asg oL (.k 0)) σ = (.ok (σ.set oL 0), 2) := by simp [den, ev, sf, m0]
  have hN1 : (σ.set oL 0).reg oN = l.length := by simp [hN]
  obtain ⟨τ, c', hd, hc', hI⟩ := rep_inv (E := E) (s := ddB a b) (c := oD) (n := oN) (σ := σ.set oL 0)
    (by rw [hN1]; omega) 40
    (fun D τ => ArrL b (ddL (l.take D)) τ ∧ τ.reg oL = (ddL (l.take D)).length ∧
      (∀ y, y ≠ oL → y ≠ oD → τ.reg y = σ.reg y) ∧ (∀ c, c ≠ b → τ.arr c = σ.arr c) ∧ τ.pos = σ.pos)
    ⟨by intro i hi; simp [ddL] at hi, by simp [ddL], by intro y h1 _; simp [h1], by intro c _; simp, by simp⟩
    (by
      intro D hD τ ⟨hb, hL, hreg, harr, hpos⟩
      rw [hN1] at hD
      have hLc := ddL_take_len l D
      generalize hacc : ddL (l.take D) = acc at hb hL hLc
      have hDA : E.A * (D + 1) ≤ 2 ^ (E.w - 1) := A_le hNw (by omega)
      have hLA : E.A * (acc.length + 1) ≤ 2 ^ (E.w - 1) := A_le hNw (by omega)
      have mD : D % 2 ^ E.w = D := Nat.mod_eq_of_lt (by omega)
      have mL : acc.length % 2 ^ E.w = acc.length := Nat.mod_eq_of_lt (by omega)
      have mL1 : (acc.length + 1) % 2 ^ E.w = acc.length + 1 := Nat.mod_eq_of_lt (by omega)
      have haD : ∀ i (hi : i < l.length), τ.arr a i = l[i] := by
        intro i hi; rw [harr a hab]; exact hla i hi
      have hstep := ddL_take_succ l D hD
      rw [hacc] at hstep
      have hb1 : ArrL b acc (τ.set oD D) := ArrL.set hb _ _
      -- the write branch, as a state
      have post_w : ddL (l.take (D + 1)) = acc ++ [l[D]] →
          (ArrL b (ddL (l.take (D + 1))) (((τ.set oD D).setA b acc.length l[D]).set oL (acc.length + 1)) ∧
            (((τ.set oD D).setA b acc.length l[D]).set oL (acc.length + 1)).reg oL =
              (ddL (l.take (D + 1))).length ∧
            (∀ y, y ≠ oL → y ≠ oD →
              (((τ.set oD D).setA b acc.length l[D]).set oL (acc.length + 1)).reg y = σ.reg y) ∧
            (∀ c, c ≠ b → (((τ.set oD D).setA b acc.length l[D]).set oL (acc.length + 1)).arr c = σ.arr c) ∧
            (((τ.set oD D).setA b acc.length l[D]).set oL (acc.length + 1)).pos = σ.pos) := by
        intro hq
        rw [hq]
        refine ⟨ArrL.set (ArrL.push hb1 _) _ _, by simp, ?_, ?_, by simp [hpos]⟩
        · intro y h1 h2; simp [h1, h2]; exact hreg y h1 h2
        · intro c hc; funext k; simp [hc]; exact congrFun (harr c hc) k
      rcases Nat.eq_zero_or_pos D with h0 | h0
      · subst h0
        have hacc0 : acc = [] := by rw [← hacc]; simp [ddL]
        have hA1 : E.A ≤ 2 ^ (E.w - 1) := by simpa using hDA
        subst hacc0
        have h1 : (den E (ddB a b) (τ.set oD 0)).1 =
            .ok ((((τ.set oD 0).setA b ([] : List ℕ).length l[0]).set oL (([] : List ℕ).length + 1))) := by
          simp [ddB, wrB, den, ev, sf, opv, m1, m0, hL, haD 0 hD, hA1]
        have h2 : (den E (ddB a b) (τ.set oD 0)).2 ≤ 40 := by
          simp [ddB, wrB, den, ev, sf, opv, m1, m0, hL, haD 0 hD, hA1]
        refine ⟨_, _, den_fst h1, h2, post_w ?_⟩
        rw [hstep]; simp [ddStep]
      · have hlast : acc.getLast? = some l[D - 1] := by
          rw [← hacc]; have := ddL_take_last l (D - 1) (by omega)
          rwa [Nat.sub_add_cancel h0] at this
        have hsub : opv E.w .sub D 1 = D - 1 := opv_sub_le E.w D 1 h0 (by omega)
        have mD1 : (D - 1) % 2 ^ E.w = D - 1 := Nat.mod_eq_of_lt (by omega)
        have hDA1 : E.A * (D - 1 + 1) ≤ 2 ^ (E.w - 1) := by
          have : D - 1 + 1 = D := by omega
          rw [this]; exact le_trans (Nat.mul_le_mul_left _ (by omega)) hDA
        have hnl : ¬ D < 1 := by omega
        have hsub' : (2 ^ E.w - 1 + D) % 2 ^ E.w = D - 1 := by
          rw [show 2 ^ E.w - 1 + D = (D - 1) + 2 ^ E.w by omega, Nat.add_mod_right, mD1]
        have ha1 := haD (D - 1) (by omega)
        have ha2 := haD D hD
        by_cases hlt : l[D - 1] < l[D]
        · have h1 : (den E (ddB a b) (τ.set oD D)).1 =
              .ok ((((τ.set oD D).setA b acc.length l[D]).set oL (acc.length + 1))) := by
            simp [ddB, wrB, den, ev, sf, opv, m1, mD, mL, mL1, hL, ha1, ha2, hLA, hDA, hDA1, hsub', mD1, hlt, hnl]
          have h2 : (den E (ddB a b) (τ.set oD D)).2 ≤ 40 := by
            simp [ddB, wrB, den, ev, sf, opv, m1, mD, mL, mL1, hL, ha1, ha2, hLA, hDA, hDA1, hsub', mD1, hlt, hnl]
          refine ⟨_, _, den_fst h1, h2, post_w ?_⟩
          rw [hstep, ddStep, if_neg]
          rw [hlast]; intro h; injection h with h; omega
        · have hle : l[D - 1] ≤ l[D] :=
            List.pairwise_iff_getElem.mp hs (D - 1) D (by omega) hD (by omega)
          have heq : l[D - 1] = l[D] := by omega
          have h1 : (den E (ddB a b) (τ.set oD D)).1 = .ok (τ.set oD D) := by
            simp [ddB, wrB, den, ev, sf, opv, m1, mD, mL, mL1, hL, ha1, ha2, hLA, hDA, hDA1, hsub', mD1, hlt, hnl]
          have h2 : (den E (ddB a b) (τ.set oD D)).2 ≤ 40 := by
            simp [ddB, wrB, den, ev, sf, opv, m1, mD, mL, mL1, hL, ha1, ha2, hLA, hDA, hDA1, hsub', mD1, hlt, hnl]
          refine ⟨_, _, den_fst h1, h2, ?_⟩
          have hq : ddL (l.take (D + 1)) = acc := by
            rw [hstep, ddStep, if_pos]; rw [hlast, heq]
          rw [hq]
          refine ⟨hb1, by simp [hL], ?_, ?_, by simp [hpos]⟩
          · intro y h1 h2; simp [h2]; exact hreg y h1 h2
          · intro c hc; simp only [St.set_arr]; exact harr c hc)
  rw [hN1] at hd hc' hI
  obtain ⟨hb, hL, hreg, harr, hpos⟩ := hI
  rw [List.take_of_length_le (le_refl _)] at hb hL
  refine ⟨τ.set oD l.length, _, by rw [ddC, den_seq_ok hd1, hd], by dsimp only; omega,
    ArrL.set hb _ _, by simp [hL], ?_, ?_, by simp [hpos]⟩
  · intro y h1 h2; simp [h2]; exact hreg y h1 h2
  · intro c hc; simp only [St.set_arr]; exact harr c hc

/-- Sort with dedup: `a` holds `L` (length in `oN`); afterwards `b[0, oL)` is the strictly sorted
list of the distinct values of `L`. `a` is overwritten (sorted copy). -/
def sortDD (a b : ℕ) : Cm := .seq (sortC a b) (ddC a b)

theorem sortDD_den (a b : ℕ) (L : List ℕ) (σ : St) (hab : a ≠ b) (hA : 1 ≤ E.A) (hw : 1 ≤ E.w)
    (hNw : E.A * (4 * L.length + 4) ≤ 2 ^ (E.w - 1)) (hla : ArrL a L σ) (hN : σ.reg oN = L.length) :
    ∃ τ c, den E (sortDD a b) σ = (.ok τ, c) ∧ c ≤ 350 * (L.length * (Nat.log 2 L.length + 1) + 1) ∧
      (∃ L', ArrL b L' τ ∧ τ.reg oL = L'.length ∧ L'.Pairwise (· < ·) ∧ (∀ x, x ∈ L' ↔ x ∈ L)) ∧
      (∀ y, (y < oW ∨ oL < y) → τ.reg y = σ.reg y) ∧
      (∀ c, c ≠ a → c ≠ b → τ.arr c = σ.arr c) ∧ τ.pos = σ.pos := by
  obtain ⟨τ1, c1, hd1, hc1, ⟨l, hla1, hperm, hsort⟩, hreg1, harr1, hpos1⟩ :=
    sort_den a b L σ hab hA hw hNw hla hN
  have hll : l.length = L.length := hperm.length_eq
  obtain ⟨τ2, c2, hd2, hc2, hb2, hL2, hreg2, harr2, hpos2⟩ := dd_den (E := E) a b l τ1 hab hA hw
    (by rw [hll]; exact le_trans (Nat.mul_le_mul_left _ (by omega)) hNw) hla1 hsort
    (by rw [hreg1 _ (by decide), hN, hll])
  refine ⟨τ2, c1 + c2, by rw [sortDD, den_seq_ok hd1, hd2], ?_,
    ⟨ddL l, hb2, hL2, ddL_sorted l hsort, fun x => by rw [ddL_mem]; exact hperm.mem_iff⟩, ?_, ?_, ?_⟩
  · rw [hll] at hc2
    have : L.length ≤ L.length * (Nat.log 2 L.length + 1) := Nat.le_mul_of_pos_right _ (by omega)
    omega
  · intro y hy; rw [hreg2 y (by omega) (by omega)]; exact hreg1 y (by omega)
  · intro c hca hcb; rw [harr2 c hcb]; exact harr1 c hca hcb
  · rw [hpos2, hpos1]

end
end SS.Fast.Impl.HL

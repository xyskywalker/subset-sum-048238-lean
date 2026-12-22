import Submission.Fast.HL.AlFlip
import Submission.Fast.HL.AlMathPick
import Submission.Fast.HL.Draw

/-!
# `pickSub (range n) m K` on the machine

The remaining elements are kept sorted in `aE[0 .. apC)`; a draw `d` (by `unifC`, with `2^bitsFor c` from
`p2C`) moves `aE[d]` into the mask `apM` and shifts the tail down.  After a failed draw nothing more is drawn
(`apOK = 0`), as in `pickSub`.  Registers 1320–1330.
-/

open Finset SS.Prob SS.Prob.Prog

namespace SS.Fast

theorem sum_pow_or_insert (S : Finset ℕ) (y : ℕ) (hy : y ∉ S) :
    (∑ x ∈ S, 2 ^ x) ||| 2 ^ y = ∑ x ∈ insert y S, 2 ^ x := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_or, testBit_sum_two_pow, testBit_sum_two_pow, Nat.testBit_two_pow]
  by_cases h : j = y
  · subst h; simp
  · simp [h, Ne.symm h, mem_insert]

theorem runP_pickSub_succ' {w : ℕ} (ρ : ℕ → BitVec w) (G : Finset ℕ) (m K r : ℕ) :
    runP (pickSub (w := w) G (m + 1) K) ρ r =
      match (runP (unifCapped (w := w) G.card (bitsFor G.card) K) ρ r) with
      | (none, q) => (none, q)
      | (some d, q) => ((runP (pickSub (w := w) (G.erase (nth G d)) m K) ρ q).1.map (insert (nth G d)),
          (runP (pickSub (w := w) (G.erase (nth G d)) m K) ρ q).2) := by
  simp only [pickSub, runP_bind]
  rcases runP (unifCapped (w := w) G.card (bitsFor G.card) K) ρ r with ⟨_ | d, q⟩ <;> simp [runP_bind]

theorem bitsFor_le_self (c : ℕ) (hc : 1 ≤ c) : bitsFor c ≤ c := by
  unfold bitsFor
  have := Nat.log2_lt (n := c - 1) (k := c - 1)
  rcases Nat.eq_or_lt_of_le hc with h | h
  · subst h; simp
  · have h2 : (c - 1).log2 < c - 1 := by
      rw [Nat.log2_lt (by omega)]; exact Nat.lt_two_pow_self
    omega

end SS.Fast

namespace SS.Fast.Impl.HL

open SS.Fast

scoped notation "apN" => (1320 : ℕ)
scoped notation "apK" => (1321 : ℕ)
scoped notation "apC" => (1322 : ℕ)
scoped notation "apOK" => (1323 : ℕ)
scoped notation "apM" => (1324 : ℕ)
scoped notation "apI" => (1325 : ℕ)
scoped notation "apD" => (1326 : ℕ)
scoped notation "apS" => (1327 : ℕ)
scoped notation "apJ" => (1328 : ℕ)
scoped notation "apX" => (1329 : ℕ)
scoped notation "apm" => (1330 : ℕ)

def initA (aE : ℕ) : Cm := .rep apJ apN (.sto aE (.r apJ) (.r apJ))

def shB (aE : ℕ) : Cm :=
  .sto aE (.bin .add (.r apD) (.r apJ)) (.ld aE (.bin .add (.bin .add (.r apD) (.r apJ)) (.k 1)))

def shC (aE : ℕ) : Cm := .rep apJ apS (shB aE)

def pkHit (aE : ℕ) : Cm :=
  .seq (.asg apD (.r sV)) (.seq (.asg apX (.ld aE (.r apD)))
    (.seq (.asg apM (.bin .or (.r apM) (.bin .shl (.k 1) (.r apX))))
      (.seq (.asg apS (.bin .sub (.bin .sub (.r apC) (.k 1)) (.r apD)))
        (.seq (shC aE) (.asg apC (.bin .sub (.r apC) (.k 1)))))))

def pkTry (aE : ℕ) : Cm :=
  .seq (.asg dM (.r apC)) (.seq (.asg dLc (.r apN)) (.seq p2C (.seq (.asg sP (.r dT))
    (.seq (.asg sM (.r apC)) (.seq (.asg sK (.r apK)) (.seq unifC
      (.ite (.k 0) (.r sF) (pkHit aE) (.asg apOK (.k 0)))))))))

def pkBody (aE : ℕ) : Cm := .ite (.k 0) (.r apOK) (pkTry aE) .skip

def pickC (aE : ℕ) : Cm :=
  .seq (initA aE) (.seq (.asg apC (.r apN)) (.seq (.asg apOK (.k 1)) (.seq (.asg apM (.k 0))
    (.rep apI apm (pkBody aE)))))

section
variable {E : Env}

theorem al_asg {x : ℕ} {e : Ex} {σ : St} {v : ℕ} (hs : sf E σ e = true) (hv : ev E σ e % 2 ^ E.w = v) :
    den E (.asg x e) σ = (.ok (σ.set x v), ecost e + 1) := by
  simp [den, hs, hv]

theorem al_evr (σ : St) (y : ℕ) (h : σ.reg y < 2 ^ E.w) : ev E σ (.r y) = σ.reg y := by
  simp [ev, Nat.mod_eq_of_lt h]

theorem opv_sub' (w x y : ℕ) (h : y ≤ x) (hx : x < 2 ^ w) : opv w .sub x y = x - y := by
  simp only [opv]
  rw [show 2 ^ w - y + x = (x - y) + 2 ^ w by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

theorem opv_add' (w x y : ℕ) (h : x + y < 2 ^ w) : opv w .add x y = x + y := by
  simp only [opv]; exact Nat.mod_eq_of_lt h

theorem initA_den (aE n : ℕ) (σ : St) (hN : σ.reg apN = n) (hnw : n < 2 ^ E.w) (hA : E.A * (n + 1) ≤ 2 ^ (E.w - 1)) :
    ∃ τ c, den E (initA aE) σ = (.ok τ, c) ∧ c ≤ 10 * n + 3 ∧ (∀ j < n, τ.arr aE j = j) ∧
      (∀ a, a ≠ aE → τ.arr a = σ.arr a) ∧ (∀ y, y ≠ apJ → τ.reg y = σ.reg y) ∧ τ.pos = σ.pos := by
  obtain ⟨τ, c', hr, hc, hI⟩ := rep_inv (E := E) (s := .sto aE (.r apJ) (.r apJ)) (c := apJ) (n := apN) (σ := σ)
    (by rw [hN]; exact hnw) 7
    (fun j τ => (∀ t < j, τ.arr aE t = t) ∧ (∀ a, a ≠ aE → τ.arr a = σ.arr a) ∧
      (∀ y, y ≠ apJ → τ.reg y = σ.reg y) ∧ τ.pos = σ.pos)
    ⟨by simp, by simp, by simp, rfl⟩
    (by
      intro j hj τ ⟨h1, h2, h3, h4⟩
      rw [hN] at hj
      have hjw : j < 2 ^ E.w := by omega
      have hA' : E.A * (j + 1) ≤ 2 ^ (E.w - 1) := le_trans (Nat.mul_le_mul_left _ (by omega)) hA
      refine ⟨(τ.set apJ j).setA aE j j, 5, ?_, by norm_num, ?_, ?_, ?_, by simp [h4]⟩
      · simp [den, sf, ev, Nat.mod_eq_of_lt hjw, hA']
      · intro t ht; simp only [St.setA_arr]
        by_cases e : t = j
        · simp [e]
        · simp [e]; exact h1 t (by omega)
      · intro a ha; funext k; simp [ha]; rw [h2 a ha]
      · intro y hy; simp [hy]; exact h3 y hy)
  rw [hN] at hc hI
  obtain ⟨h1, h2, h3, h4⟩ := hI
  refine ⟨τ.set apJ (σ.reg apN), c', hr, by omega, by simpa using h1, by simpa using h2, ?_, by simp [h4]⟩
  intro y hy; simp [hy]; exact h3 y hy

theorem shC_den (aE : ℕ) (L : List ℕ) (d s : ℕ) (σ : St) (hD : σ.reg apD = d) (hS : σ.reg apS = s)
    (hlen : d + s + 1 ≤ L.length) (hw' : d + s + 1 < 2 ^ E.w) (hA : E.A * (d + s + 2) ≤ 2 ^ (E.w - 1))
    (hL : ∀ t < L.length, σ.arr aE t = L.getD t 0) :
    ∃ τ c, den E (shC aE) σ = (.ok τ, c) ∧ c ≤ 25 * s + 3 ∧
      (∀ t < L.length, τ.arr aE t = L.getD (if d ≤ t ∧ t < d + s then t + 1 else t) 0) ∧
      (∀ a, a ≠ aE → τ.arr a = σ.arr a) ∧ (∀ y, y ≠ apJ → τ.reg y = σ.reg y) ∧ τ.pos = σ.pos := by
  have m1 : 1 % 2 ^ E.w = 1 := Nat.mod_eq_of_lt (by omega)
  obtain ⟨τ, c', hr, hc, hI⟩ := rep_inv (E := E) (s := shB aE) (c := apJ) (n := apS) (σ := σ)
    (by rw [hS]; omega) 22
    (fun j τ => (∀ t < L.length, τ.arr aE t = L.getD (if d ≤ t ∧ t < d + j then t + 1 else t) 0) ∧
      (∀ a, a ≠ aE → τ.arr a = σ.arr a) ∧ (∀ y, y ≠ apJ → τ.reg y = σ.reg y) ∧ τ.pos = σ.pos)
    ⟨by intro t ht; rw [hL t ht]; congr 1; split_ifs <;> omega, by simp, by simp, rfl⟩
    (by
      intro j hj τ ⟨h1, h2, h3, h4⟩
      rw [hS] at hj
      set τ1 := τ.set apJ j
      have qD : τ1.reg apD = d := by simp [τ1, h3 apD (by decide), hD]
      have qJ : τ1.reg apJ = j := by simp [τ1]
      have e1 : ev E τ1 (.bin .add (.r apD) (.r apJ)) = d + j := by
        simp only [ev]; rw [Nat.mod_eq_of_lt (by rw [qD]; omega), Nat.mod_eq_of_lt (by rw [qJ]; omega), qD, qJ,
          opv_add' _ _ _ (by omega)]
      have e2 : ev E τ1 (.bin .add (.bin .add (.r apD) (.r apJ)) (.k 1)) = d + j + 1 := by
        rw [show ev E τ1 (.bin .add (.bin .add (.r apD) (.r apJ)) (.k 1)) =
          opv E.w .add (ev E τ1 (.bin .add (.r apD) (.r apJ))) (ev E τ1 (.k 1)) from rfl, e1]
        simp only [ev, m1]; exact opv_add' _ _ _ (by omega)
      have hv : τ1.arr aE (d + j + 1) = L.getD (d + j + 1) 0 := by
        simp only [τ1, St.set_arr]; rw [h1 _ (by omega)]; congr 1; split_ifs <;> omega
      have hA1 : E.A * (d + j + 1 + 1) ≤ 2 ^ (E.w - 1) := le_trans (Nat.mul_le_mul_left _ (by omega)) hA
      have hA2 : E.A * (d + j + 1) ≤ 2 ^ (E.w - 1) := le_trans (Nat.mul_le_mul_left _ (by omega)) hA
      have o1 : opv E.w .add (d + j) 1 = d + j + 1 := opv_add' _ _ _ (by omega)
      have hv' : τ1.arr aE (d + j + 1) = L[d + j + 1]?.getD 0 := by rw [hv]; simp [List.getD_eq_getElem?_getD]
      have q1 : (den E (shB aE) τ1).1 = .ok (τ1.setA aE (d + j) (L.getD (d + j + 1) 0)) := by
        simp only [shB, den, sf, ev] at e1 e2 ⊢
        simp [e1, o1, hv', hA1, hA2, m1, List.getD_eq_getElem?_getD]
      have q2 : (den E (shB aE) τ1).2 ≤ 22 := by
        simp only [shB, den, sf, ev] at e1 e2 ⊢
        simp [e1, o1, hv', hA1, hA2, m1]
      refine ⟨_, _, al_fst q1, q2, ?_, ?_, ?_, by simp [τ1, h4]⟩
      · intro t ht; simp only [St.setA_arr]
        by_cases e : t = d + j
        · simp [e]
        · simp only [e, and_false, ite_false, τ1, St.set_arr]
          rw [h1 t ht]; congr 1; split_ifs <;> omega
      · intro a ha; funext k; simp [ha, τ1]; rw [h2 a ha]
      · intro y hy; simp [τ1, hy]; exact h3 y hy)
  rw [hS] at hc hI
  obtain ⟨h1, h2, h3, h4⟩ := hI
  refine ⟨τ.set apJ (σ.reg apS), c', hr, by omega, by simpa using h1, by simpa using h2, ?_, by simp [h4]⟩
  intro y hy; simp [hy]; exact h3 y hy

theorem evB (σ : St) (o : Op) (a b : Ex) : ev E σ (.bin o a b) = opv E.w o (ev E σ a) (ev E σ b) := rfl
theorem evL (σ : St) (a : ℕ) (e : Ex) : ev E σ (.ld a e) = σ.arr a (ev E σ e) := rfl
theorem evK (σ : St) (v : ℕ) (h : v < 2 ^ E.w) : ev E σ (.k v) = v := by simp [ev, Nat.mod_eq_of_lt h]

theorem eraseIdx_getD (L : List ℕ) (d t : ℕ) (hd : d < L.length) (ht : t < L.length - 1) :
    (L.eraseIdx d).getD t 0 = L.getD (if d ≤ t ∧ t < d + (L.length - 1 - d) then t + 1 else t) 0 := by
  have hl : (L.eraseIdx d).length = L.length - 1 := by rw [List.length_eraseIdx]; simp [hd]
  rw [getD_of_lt _ _ (by omega), List.getElem_eraseIdx]
  split_ifs with h1 h2 h2
  · omega
  · rw [getD_of_lt _ _ (by omega)]
  · rw [getD_of_lt _ _ (by omega)]
  · omega

/-- The alive part of the picker's state: `G` remains, `S` is picked. -/
def PkA (aE n : ℕ) (G S : Finset ℕ) (τ : St) : Prop :=
  G ⊆ range n ∧ S ⊆ range n ∧ Disjoint S G ∧ τ.reg apC = G.card ∧ τ.reg apOK = 1 ∧
    τ.reg apM = ∑ x ∈ S, 2 ^ x ∧ ∀ t < G.card, τ.arr aE t = (elems G).getD t 0

theorem pkHit_den (aE n : ℕ) (G S : Finset ℕ) (d : ℕ) (τ : St) (hw : 1 ≤ E.w) (hnw : n < E.w)
    (hA : E.A * (n + 1) ≤ 2 ^ (E.w - 1)) (hP : PkA aE n G S τ) (hV : τ.reg sV = d) (hd : d < G.card) :
    ∃ τ' c, den E (pkHit aE) τ = (.ok τ', c) ∧ c ≤ 25 * n + 60 ∧
      PkA aE n (G.erase (nth G d)) (insert (nth G d) S) τ' ∧
      (∀ a, a ≠ aE → τ'.arr a = τ.arr a) ∧
      (∀ y, y ≠ apD → y ≠ apX → y ≠ apM → y ≠ apS → y ≠ apJ → y ≠ apC → τ'.reg y = τ.reg y) ∧ τ'.pos = τ.pos := by
  obtain ⟨hG, hS, hdis, hC, hOK, hM, harr⟩ := hP
  set c := G.card with hc
  have hcn : c ≤ n := by have := card_le_card hG; simpa using this
  have hnw' : n < 2 ^ E.w := lt_trans hnw Nat.lt_two_pow_self
  have m1 : 1 < 2 ^ E.w := Nat.one_lt_two_pow (by omega)
  set x := nth G d with hx
  have hxn : x < n := nth_lt G n d hG hd
  have hxG : x ∈ G := nth_mem G d hd
  have hxS : x ∉ S := fun h => (disjoint_left.mp hdis h) hxG
  have hlen : (elems G).length = c := length_elems G
  have hMl : ∑ y ∈ S, 2 ^ y < 2 ^ n := sum_two_pow_lt S n fun i hi => mem_range.mp (hS hi)
  have hMw : ∑ y ∈ S, 2 ^ y < 2 ^ E.w := lt_trans hMl (Nat.pow_lt_pow_right (by norm_num) hnw)
  -- 1. apD := d
  set τa := τ.set apD d
  have s1 : den E (.asg apD (.r sV)) τ = (.ok τa, 2) :=
    al_asg (by simp [sf]) (by rw [al_evr τ sV (by rw [hV]; omega), hV, Nat.mod_eq_of_lt (by omega)])
  -- 2. apX := aE[d]
  have hAd : E.A * (d + 1) ≤ 2 ^ (E.w - 1) := le_trans (Nat.mul_le_mul_left _ (by omega)) hA
  have hxa : τa.arr aE d = x := by
    simp only [τa, St.set_arr]; rw [harr d hd, hx, nth]
  set τb := τa.set apX x
  have s2 : den E (.asg apX (.ld aE (.r apD))) τa = (.ok τb, 5) := by
    have e : ev E τa (.r apD) = d := by rw [al_evr τa apD (by simp [τa]; omega)]; simp [τa]
    refine al_asg (by simp [sf, e, hAd]) ?_
    rw [evL, e, hxa, Nat.mod_eq_of_lt (by omega)]
  -- 3. apM := M ||| 2^x
  have hor : (∑ y ∈ S, 2 ^ y) ||| 2 ^ x < 2 ^ E.w :=
    Nat.or_lt_two_pow hMw (Nat.pow_lt_pow_right (by norm_num) (by omega))
  set τc := τb.set apM (∑ y ∈ insert x S, 2 ^ y)
  have s3 : den E (.asg apM (.bin .or (.r apM) (.bin .shl (.k 1) (.r apX)))) τb =
      (.ok τc, ecost (.bin .or (.r apM) (.bin .shl (.k 1) (.r apX))) + 1) := by
    have hvM : ev E τb (.r apM) = ∑ y ∈ S, 2 ^ y := by
      rw [al_evr τb apM (by simp [τb, τa, hM]; exact hMw)]; simp [τb, τa, hM]
    have hvX : ev E τb (.r apX) = x := by rw [al_evr τb apX (by simp [τb]; omega)]; simp [τb]
    refine al_asg ?_ ?_
    · rfl
    rw [evB, evB, hvM, hvX, evK _ _ m1]
    simp only [opv]
    rw [Nat.shiftLeft_eq, one_mul, Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by norm_num) (by omega) : 2 ^ x < 2 ^ E.w),
      Nat.mod_eq_of_lt hor, sum_pow_or_insert S x hxS]
  -- 4. apS := c - 1 - d
  set τd := τc.set apS (c - 1 - d)
  have s4 : den E (.asg apS (.bin .sub (.bin .sub (.r apC) (.k 1)) (.r apD))) τc =
      (.ok τd, ecost (.bin .sub (.bin .sub (.r apC) (.k 1)) (.r apD)) + 1) := by
    have hvC : ev E τc (.r apC) = c := by
      rw [al_evr τc apC (by simp [τc, τb, τa, hC]; omega)]; simp [τc, τb, τa, hC]
    have hvD : ev E τc (.r apD) = d := by rw [al_evr τc apD (by simp [τc, τb, τa]; omega)]; simp [τc, τb, τa]
    refine al_asg ?_ ?_
    · rfl
    rw [evB, evB, hvC, hvD, evK _ _ m1, opv_sub' E.w c 1 (by omega) (by omega), opv_sub' E.w (c - 1) d (by omega) (by omega),
      Nat.mod_eq_of_lt (by omega)]
  -- 5. shift
  have hτd : ∀ t < (elems G).length, τd.arr aE t = (elems G).getD t 0 := by
    intro t ht; exact harr t (by omega)
  obtain ⟨τe, c5, s5, hc5, he1, he2, he3, he4⟩ := shC_den (E := E) aE (elems G) d (c - 1 - d) τd
    (by simp [τd, τc, τb, τa]) (by simp [τd]) (by omega) (by omega)
    (le_trans (Nat.mul_le_mul_left _ (by omega)) hA) hτd
  -- 6. apC := c - 1
  have hvC' : τe.reg apC = c := by rw [he3 apC (by decide)]; simp [τd, τc, τb, τa, hC]
  set τf := τe.set apC (c - 1)
  have s6 : den E (.asg apC (.bin .sub (.r apC) (.k 1))) τe = (.ok τf, ecost (.bin .sub (.r apC) (.k 1)) + 1) := by
    refine al_asg ?_ ?_
    · rfl
    rw [evB, al_evr τe apC (by rw [hvC']; omega), hvC', evK _ _ m1, opv_sub' _ _ _ (by omega) (by omega),
      Nat.mod_eq_of_lt (by omega)]
  refine ⟨τf, 2 + (5 + ((ecost (.bin .or (.r apM) (.bin .shl (.k 1) (.r apX))) + 1) +
    ((ecost (.bin .sub (.bin .sub (.r apC) (.k 1)) (.r apD)) + 1) + (c5 + (ecost (.bin .sub (.r apC) (.k 1)) + 1))))),
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [pkHit, den_seq_ok s1, den_seq_ok s2, den_seq_ok s3, den_seq_ok s4, den_seq_ok s5, s6]
  · simp only [ecost_bin, ecost_r, ecost_k, cc_one]; omega
  · have hcard : (G.erase x).card = c - 1 := card_erase_of_mem hxG
    refine ⟨fun y hy => hG (mem_of_mem_erase hy), ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro y hy; rcases mem_insert.mp hy with rfl | hy
      · exact mem_range.mpr hxn
      · exact hS hy
    · rw [disjoint_insert_left]; refine ⟨fun h => (notMem_erase x G) h, ?_⟩
      exact disjoint_of_subset_right (erase_subset _ _) hdis
    · simp [τf, hcard]
    · simp only [τf, St.set_reg, show apOK ≠ apC from by decide, ite_false]
      rw [he3 apOK (by decide)]; simp [τd, τc, τb, τa, hOK]
    · simp only [τf, St.set_reg, show apM ≠ apC from by decide, ite_false]
      rw [he3 apM (by decide)]; simp [τd, τc]
    · intro t ht
      rw [hcard] at ht
      rw [show τf.arr = τe.arr from rfl, he1 t (by omega), hx, elems_erase_nth G d hd, eraseIdx_getD _ _ _ (by omega) (by omega), hlen]
  · intro a ha; rw [show τf.arr = τe.arr from rfl, he2 a ha]; rfl
  · intro y h1 h2 h3 h4 h5 h6
    simp only [τf, St.set_reg, h6, ite_false]; rw [he3 y h5]; simp [τd, τc, τb, τa, h1, h2, h3, h4]
  · simp [τf, he4, τd, τc, τb, τa]

end

section
variable {E : Env} (ρw : ℕ → BitVec E.w) (hρ : ∀ r, (ρw r).toNat = E.ρ r)

/-- The picker's state after `i` passes of its loop. -/
def PkI (aE n m K : ℕ) (σ0 : St) (i : ℕ) (τ : St) : Prop :=
  τ.reg apN = n ∧ τ.reg apK = K ∧ τ.reg apm = m ∧ (∀ a, a ≠ aE → τ.arr a = σ0.arr a) ∧
  ((∃ G S, PkA aE n G S τ ∧ G.card + i = n ∧ runP (pickSub (w := E.w) (range n) m K) ρw σ0.pos =
      ((runP (pickSub (w := E.w) G (m - i) K) ρw τ.pos).1.map (S ∪ ·),
        (runP (pickSub (w := E.w) G (m - i) K) ρw τ.pos).2)) ∨
   (τ.reg apOK = 0 ∧ runP (pickSub (w := E.w) (range n) m K) ρw σ0.pos = (none, τ.pos)))

theorem wr_unifC : wr unifC = [sF, sI, sX, sX, sV, sF] := by simp [wr, unifC, unifB]

include hρ in
theorem pk_step (aE n m K : ℕ) (σ0 : St) (hw : 1 ≤ E.w) (hnw : n < E.w) (hmn : m ≤ n) (hKw : K < 2 ^ E.w)
    (hA : E.A * (n + 1) ≤ 2 ^ (E.w - 1)) (hρw : ∀ p, E.ρ p < 2 ^ E.w) (i : ℕ) (hi : i < m) (τ : St)
    (hI : PkI ρw aE n m K σ0 i τ) :
    ∃ τ' c1, den E (pkBody aE) (τ.set apI i) = (.ok τ', c1) ∧ c1 ≤ 50 * n + 23 * K + 200 ∧
      PkI ρw aE n m K σ0 (i + 1) τ' := by
  obtain ⟨hN, hK, hm, harr0, hτ⟩ := hI
  have hnw' : n < 2 ^ E.w := lt_trans hnw Nat.lt_two_pow_self
  set τ0 := τ.set apI i
  rcases hτ with ⟨G, S, hP, hGc, hrun⟩ | ⟨hOK, hrun⟩
  · obtain ⟨hG, hS, hdis, hC, hOK, hM, harr⟩ := hP
    set c := G.card with hc
    have hc1 : 1 ≤ c := by omega
    have hcn : c ≤ n := by omega
    have r0 : ∀ y, y ≠ apI → τ0.reg y = τ.reg y := fun y hy => by simp [τ0, hy]
    -- 1, 2
    set τ1 := τ0.set dM c
    have s1 : den E (.asg dM (.r apC)) τ0 = (.ok τ1, ecost (.r apC) + 1) :=
      al_asg rfl (by rw [al_evr τ0 apC (by rw [r0 _ (by decide), hC]; omega), r0 _ (by decide), hC,
        Nat.mod_eq_of_lt (by omega)])
    set τ2 := τ1.set dLc n
    have s2 : den E (.asg dLc (.r apN)) τ1 = (.ok τ2, ecost (.r apN) + 1) :=
      al_asg rfl (by rw [al_evr τ1 apN (by simp [τ1, τ0, hN]; omega)]; simp [τ1, τ0, hN, Nat.mod_eq_of_lt hnw'])
    -- 3. p2C
    have hbc : bitsFor c ≤ c := bitsFor_le_self c hc1
    obtain ⟨τ3, c3, s3, hc3, hT3, hfr3, ha3, hp3⟩ := p2C_run (E := E) τ2 c n (by simp [τ2, τ1]) (by simp [τ2])
      (by omega) hnw' (by omega) (by omega)
    have f3 : ∀ y, y ≠ dT → y ≠ dW → y ≠ dLc → y ≠ dM → y ≠ apI → τ3.reg y = τ.reg y := by
      intro y h1 h2 h3 h4 h5; rw [hfr3 y h1 h2]; simp [τ2, τ1, τ0, h3, h4, h5]
    have hPw : 2 ^ bitsFor c < 2 ^ E.w := Nat.pow_lt_pow_right (by norm_num) (by omega)
    -- 4, 5, 6
    set τ4 := τ3.set sP (2 ^ bitsFor c)
    have s4 : den E (.asg sP (.r dT)) τ3 = (.ok τ4, ecost (.r dT) + 1) :=
      al_asg rfl (by rw [al_evr τ3 dT (by rw [hT3]; exact hPw), hT3, Nat.mod_eq_of_lt hPw])
    set τ5 := τ4.set sM c
    have s5 : den E (.asg sM (.r apC)) τ4 = (.ok τ5, ecost (.r apC) + 1) := by
      have e : τ4.reg apC = c := by
        simp only [τ4, St.set_reg]; rw [if_neg (by decide), f3 apC (by decide) (by decide) (by decide) (by decide)
          (by decide), hC]
      exact al_asg rfl (by rw [al_evr τ4 apC (by rw [e]; omega), e, Nat.mod_eq_of_lt (by omega)])
    set τ6 := τ5.set sK K
    have s6 : den E (.asg sK (.r apK)) τ5 = (.ok τ6, ecost (.r apK) + 1) := by
      have e : τ5.reg apK = K := by
        simp only [τ5, τ4, St.set_reg]; rw [if_neg (by decide), if_neg (by decide),
          f3 apK (by decide) (by decide) (by decide) (by decide) (by decide), hK]
      exact al_asg rfl (by rw [al_evr τ5 apK (by rw [e]; omega), e, Nat.mod_eq_of_lt hKw])
    -- 7. unifC
    obtain ⟨τ7, c7, s7, hc7, hp7, hF7, hV7⟩ := unifC_den E ρw hρ τ6 c (bitsFor c) K (by simp [τ6, τ5, τ4])
      (by omega) (by simp [τ6, τ5]) (by omega) (by simp [τ6]) hKw hρw
    have f7 : ∀ y, y ∉ wr unifC → τ7.reg y = τ6.reg y := den_frame unifC τ6 τ7 (by rw [s7])
    have a7 : τ7.arr = τ6.arr := den_arr unifC τ6 τ7 noSto_unifC (by rw [s7])
    have f7' : ∀ y, y ≠ sF → y ≠ sI → y ≠ sX → y ≠ sV → y ≠ sP → y ≠ sM → y ≠ sK → y ≠ dT → y ≠ dW →
        y ≠ dLc → y ≠ dM → y ≠ apI → τ7.reg y = τ.reg y := by
      intro y h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12
      rw [f7 y (by rw [wr_unifC]; simp [h1, h2, h3, h4])]
      simp only [τ6, τ5, τ4, St.set_reg, h5, h6, h7, if_false]
      exact f3 y h8 h9 h10 h11 h12
    have hpos6 : τ6.pos = τ.pos := by simp [τ6, τ5, τ4, hp3, τ2, τ1, τ0]
    have harr7 : τ7.arr = τ.arr := by rw [a7]; simp [τ6, τ5, τ4, ha3, τ2, τ1, τ0]
    have hPA7 : PkA aE n G S τ7 := by
      refine ⟨hG, hS, hdis, ?_, ?_, ?_, ?_⟩
      · rw [f7' apC (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide), hC]
      · rw [f7' apOK (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide), hOK]
      · rw [f7' apM (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide), hM]
      · intro t ht; rw [harr7]; exact harr t ht
    have hrun' : m - i = (m - (i + 1)) + 1 := by omega
    rw [hrun', runP_pickSub_succ', hpos6.symm] at hrun
    -- The outer `ite` on `apOK` and the inner on `sF`.
    have hOK0 : τ0.reg apOK = 1 := by rw [r0 _ (by decide), hOK]
    have hT : den E (pkTry aE) τ0 = ((den E (.ite (.k 0) (.r sF) (pkHit aE) (.asg apOK (.k 0))) τ7).1,
        (ecost (.r apC) + 1) + ((ecost (.r apN) + 1) + (c3 + ((ecost (.r dT) + 1) + ((ecost (.r apC) + 1) +
          ((ecost (.r apK) + 1) + (c7 + (den E (.ite (.k 0) (.r sF) (pkHit aE) (.asg apOK (.k 0))) τ7).2))))))) := by
      rw [pkTry, den_seq_ok s1, den_seq_ok s2, den_seq_ok s3, den_seq_ok s4, den_seq_ok s5, den_seq_ok s6,
        den_seq_ok s7]
    have hB : den E (pkBody aE) τ0 = ((den E (pkTry aE) τ0).1, 1 + 1 + 1 + (den E (pkTry aE) τ0).2) := by
      simp [pkBody, den, sf, ev, hOK0, Nat.mod_eq_of_lt (Nat.one_lt_two_pow (by omega) : 1 < 2 ^ E.w)]
    have m1 : 1 < 2 ^ E.w := Nat.one_lt_two_pow (by omega)
    rcases ho : runP (unifCapped (w := E.w) c (bitsFor c) K) ρw τ6.pos with ⟨_ | d, q⟩
    · -- the draw failed
      rw [ho] at hF7 hp7 hrun
      simp only [Option.isSome_none] at hF7
      have hF0 : τ7.reg sF = 0 := by simpa using hF7
      set τ8 := τ7.set apOK 0
      have hI8 : den E (.ite (.k 0) (.r sF) (pkHit aE) (.asg apOK (.k 0))) τ7 = (.ok τ8, 1 + 1 + 2 + (1 + 1)) := by
        simp [den, sf, ev, hF0, τ8]
      rw [hI8] at hT
      refine ⟨τ8, _, by rw [hB, hT], ?_, ?_⟩
      · simp only [ecost_r]; omega
      · refine ⟨?_, ?_, ?_, ?_, Or.inr ⟨by simp [τ8], ?_⟩⟩
        · simp only [τ8, St.set_reg, if_neg (show apN ≠ apOK by decide)]
          rw [f7' apN (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide) (by decide) (by decide) (by decide), hN]
        · simp only [τ8, St.set_reg, if_neg (show apK ≠ apOK by decide)]
          rw [f7' apK (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide) (by decide) (by decide) (by decide), hK]
        · simp only [τ8, St.set_reg, if_neg (show apm ≠ apOK by decide)]
          rw [f7' apm (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide) (by decide) (by decide) (by decide), hm]
        · intro a ha; rw [show τ8.arr = τ7.arr from rfl, harr7]; exact harr0 a ha
        · rw [hrun]; simp [τ8, hp7]
    · -- the draw gave `d`
      rw [ho] at hF7 hp7 hrun hV7
      have hF1 : τ7.reg sF = 1 := by simpa using hF7
      have hV : τ7.reg sV = d := hV7 d rfl
      have hdc : d < c := runP_unifCapped_lt E ρw c (bitsFor c) K τ6.pos d (by rw [ho])
      obtain ⟨τ8, c8, s8, hc8, hP8, ha8, hf8, hp8⟩ := pkHit_den aE n G S d τ7 hw hnw hA hPA7 hV hdc
      have hI8 : den E (.ite (.k 0) (.r sF) (pkHit aE) (.asg apOK (.k 0))) τ7 = (.ok τ8, 1 + 1 + 1 + c8) := by
        simp [den, sf, ev, hF1, Nat.mod_eq_of_lt m1, s8]
      rw [hI8] at hT
      refine ⟨τ8, _, by rw [hB, hT], ?_, ?_⟩
      · simp only [ecost_r]; omega
      · have g : ∀ y, y ≠ apD → y ≠ apX → y ≠ apM → y ≠ apS → y ≠ apJ → y ≠ apC → y ≠ sF → y ≠ sI → y ≠ sX →
            y ≠ sV → y ≠ sP → y ≠ sM → y ≠ sK → y ≠ dT → y ≠ dW → y ≠ dLc → y ≠ dM → y ≠ apI →
            τ8.reg y = τ.reg y := by
          intro y h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18
          rw [hf8 y h1 h2 h3 h4 h5 h6]; exact f7' y h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18
        refine ⟨by rw [g apN (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide) (by decide), hN],
          by rw [g apK (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide) (by decide), hK],
          by rw [g apm (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide) (by decide), hm], ?_, Or.inl ⟨G.erase (nth G d), insert (nth G d) S, hP8, ?_, ?_⟩⟩
        · intro a ha; rw [ha8 a ha, harr7]; exact harr0 a ha
        · rw [card_erase_of_mem (nth_mem G d hdc)]; omega
        · rw [hrun, hp8, hp7]
          simp only [Option.map_map]
          congr 2
          funext R; simp [Function.comp, union_insert, insert_union]
  · -- dead: nothing happens
    have hOK0 : τ0.reg apOK = 0 := by rw [show τ0.reg apOK = τ.reg apOK by simp [τ0], hOK]
    refine ⟨τ0, _, al_fst (by simp [pkBody, den, sf, ev, hOK0]), by simp [pkBody, den, sf, ev, hOK0] <;> omega, ?_⟩
    refine ⟨by simp [τ0, hN], by simp [τ0, hK], by simp [τ0, hm], fun a ha => by simp [τ0]; exact harr0 a ha,
      Or.inr ⟨hOK0, by rw [hrun]; simp [τ0]⟩⟩

include hρ in
/-- `pickSub (range n) m K` on the machine. -/
theorem pickC_den (aE n m K : ℕ) (σ : St) (hw : 1 ≤ E.w) (hnw : n < E.w) (hmn : m ≤ n) (hKw : K < 2 ^ E.w)
    (hA : E.A * (n + 1) ≤ 2 ^ (E.w - 1)) (hρw : ∀ p, E.ρ p < 2 ^ E.w)
    (hN : σ.reg apN = n) (hK : σ.reg apK = K) (hm : σ.reg apm = m) :
    ∃ τ c, den E (pickC aE) σ = (.ok τ, c) ∧ c ≤ m * (50 * n + 23 * K + 203) + 10 * n + 40 ∧
      τ.pos = (runP (pickSub (w := E.w) (range n) m K) ρw σ.pos).2 ∧
      τ.reg apOK = (if (runP (pickSub (w := E.w) (range n) m K) ρw σ.pos).1.isSome then 1 else 0) ∧
      (∀ S, (runP (pickSub (w := E.w) (range n) m K) ρw σ.pos).1 = some S → τ.reg apM = ∑ x ∈ S, 2 ^ x) ∧
      (∀ y, y ∉ wr (pickC aE) → τ.reg y = σ.reg y) ∧ (∀ a, a ≠ aE → τ.arr a = σ.arr a) := by
  have hnw' : n < 2 ^ E.w := lt_trans hnw Nat.lt_two_pow_self
  obtain ⟨τa, ca, sa, hca, ha1, ha2, ha3, ha4⟩ := initA_den (E := E) aE n σ hN hnw' hA
  set τb := τa.set apC n
  have sb : den E (.asg apC (.r apN)) τa = (.ok τb, ecost (.r apN) + 1) :=
    al_asg rfl (by rw [al_evr τa apN (by rw [ha3 _ (by decide), hN]; exact hnw'), ha3 _ (by decide), hN,
      Nat.mod_eq_of_lt hnw'])
  set τc := τb.set apOK 1
  have sc : den E (.asg apOK (.k 1)) τb = (.ok τc, ecost (.k 1) + 1) :=
    al_asg rfl (by simp [ev, Nat.mod_eq_of_lt (Nat.one_lt_two_pow (by omega) : 1 < 2 ^ E.w)])
  set τd := τc.set apM 0
  have sd : den E (.asg apM (.k 0)) τc = (.ok τd, ecost (.k 0) + 1) := al_asg rfl (by simp [ev])
  have hd : ∀ y, y ≠ apM → y ≠ apOK → y ≠ apC → y ≠ apJ → τd.reg y = σ.reg y := by
    intro y h1 h2 h3 h4; simp [τd, τc, τb, h1, h2, h3]; exact ha3 y h4
  have hmw : τd.reg apm < 2 ^ E.w := by rw [hd _ (by decide) (by decide) (by decide) (by decide), hm]; omega
  obtain ⟨τ, c', hr, hc, hI⟩ := rep_inv (E := E) (s := pkBody aE) (c := apI) (n := apm) (σ := τd) hmw
    (50 * n + 23 * K + 200) (PkI ρw aE n m K τd)
    (by
      refine ⟨by rw [hd _ (by decide) (by decide) (by decide) (by decide), hN],
        by rw [hd _ (by decide) (by decide) (by decide) (by decide), hK],
        by rw [hd _ (by decide) (by decide) (by decide) (by decide), hm], fun _ _ => rfl,
        Or.inl ⟨range n, ∅, ⟨subset_refl _, by simp, by simp, by simp [τd, τc, τb], by simp [τd, τc], by simp [τd],
          ?_⟩, by simp, by simp⟩⟩
      intro t ht
      rw [elems_range, show τd.arr = τa.arr from rfl, ha1 t (by simpa using ht)]
      simp at ht; simp [List.getD_eq_getElem?_getD, ht])
    (by
      intro i hi τ' hI'
      rw [hd _ (by decide) (by decide) (by decide) (by decide), hm] at hi
      exact pk_step ρw hρ aE n m K τd hw hnw hmn hKw hA hρw i hi τ' hI')
  have hmm : τd.reg apm = m := by rw [hd _ (by decide) (by decide) (by decide) (by decide), hm]
  rw [hmm] at hc hI
  have hden : den E (pickC aE) σ = (.ok (τ.set apI m), ca + ((ecost (.r apN) + 1) + ((ecost (.k 1) + 1) +
      ((ecost (.k 0) + 1) + c')))) := by
    rw [pickC, den_seq_ok sa, den_seq_ok sb, den_seq_ok sc, den_seq_ok sd, hr, hmm]
  obtain ⟨_, _, _, harr, hτ⟩ := hI
  have hpos : τd.pos = σ.pos := by simp [τd, τc, τb, ha4]
  rw [hpos] at hτ
  refine ⟨τ.set apI m, _, hden, by simp only [ecost_r, ecost_k, cc_one, cc_zero]; nlinarith, ?_, ?_, ?_,
    fun y hy => den_frame (pickC aE) σ _ (by rw [hden]) y hy, ?_⟩
  · rcases hτ with ⟨G, S, _, _, hrun⟩ | ⟨_, hrun⟩
    · rw [hrun, Nat.sub_self]; simp [pickSub]
    · rw [hrun]; simp
  · rcases hτ with ⟨G, S, hP, _, hrun⟩ | ⟨hOK, hrun⟩
    · rw [hrun, Nat.sub_self]; simp [pickSub, hP.2.2.2.2.1]
    · rw [hrun]; simp [hOK]
  · intro S hS
    rcases hτ with ⟨G, S', hP, _, hrun⟩ | ⟨_, hrun⟩
    · rw [hrun, Nat.sub_self] at hS; simp [pickSub] at hS; subst hS; simp [hP.2.2.2.2.2.1]
    · rw [hrun] at hS; simp at hS
  · intro a ha; rw [show (τ.set apI m).arr = τ.arr from rfl, harr a ha]
    rw [show τd.arr = τa.arr from rfl, ha2 a ha]

end

end SS.Fast.Impl.HL

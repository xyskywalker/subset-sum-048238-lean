import Submission.Fast.HL.DecMath
import Submission.Fast.HL.Fix
import Submission.Fast.HL.Sort
import Submission.Fast.Det.Out

/-!
# The decision rule on the machine

Registers 1500–1599. `dcDecC aM aU aPhi aRe aIm` reads the found sets as `n`-bit masks in `aM`
(count in `dcN`), `φ` in `aPhi`, `z = scl n P * toC G A` as `(zenc A.1, zenc A.2)` in `dA1, dA2`
(`G` in `dG`, `n` in `dn`), and leaves `decR P φ z (mset masks)` in `dO`.
-/

open Finset SS.Fast.Det SS.Fast.Checksum

namespace SS.Fast.Impl.HL

/-! ## Masks as sets -/

/-- The set of a mask. -/
def setOf (n x : ℕ) : Finset (Fin n) := univ.filter (fun i => x.testBit i)

/-- The sets of a list of masks. -/
def mset (n : ℕ) (l : List ℕ) : Finset (Finset (Fin n)) := (l.map (setOf n)).toFinset

theorem setOf_inj (n : ℕ) {x y : ℕ} (hx : x < 2 ^ n) (hy : y < 2 ^ n) (h : setOf n x = setOf n y) : x = y := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < n
  · have := congrArg (fun s => (⟨i, hi⟩ : Fin n) ∈ s) h
    simpa [setOf] using this
  · rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hx (Nat.pow_le_pow_right (by norm_num) (by omega))),
      Nat.testBit_lt_two_pow (lt_of_lt_of_le hy (Nat.pow_le_pow_right (by norm_num) (by omega)))]

theorem mset_nodup (n : ℕ) (l : List ℕ) (hl : l.Nodup) (hb : ∀ x ∈ l, x < 2 ^ n) : (l.map (setOf n)).Nodup :=
  List.Nodup.map_on (fun x hx y hy h => setOf_inj n (hb x hx) (hb y hy) h) hl

theorem mset_card (n : ℕ) (l : List ℕ) (hl : l.Nodup) (hb : ∀ x ∈ l, x < 2 ^ n) : (mset n l).card = l.length := by
  rw [mset, List.toFinset_card_of_nodup (mset_nodup n l hl hb), List.length_map]

theorem mset_sum {M : Type*} [AddCommMonoid M] (n : ℕ) (l : List ℕ) (hl : l.Nodup) (hb : ∀ x ∈ l, x < 2 ^ n)
    (f : Finset (Fin n) → M) : ∑ I ∈ mset n l, f I = (l.map (fun x => f (setOf n x))).sum := by
  rw [mset, List.sum_toFinset _ (mset_nodup n l hl hb), List.map_map]; rfl

theorem mset_congr (n : ℕ) {l l' : List ℕ} (h : ∀ x, x ∈ l' ↔ x ∈ l) : mset n l' = mset n l := by
  ext I; simp [mset, h]

/-- Partial sums of the bits. -/
def bS {P : ℕ} (n : ℕ) (φ : Fin n → ZMod P) (x i : ℕ) : ZMod P :=
  ∑ j ∈ range i, if h : j < n then (if x.testBit j then φ ⟨j, h⟩ else 0) else 0

theorem bS_n {P : ℕ} (n : ℕ) (φ : Fin n → ZMod P) (x : ℕ) : bS n φ x n = ∑ i ∈ setOf n x, φ i := by
  rw [bS, setOf, Finset.sum_filter, ← Fin.sum_univ_eq_sum_range (fun j => if h : j < n then
    (if x.testBit j then φ ⟨j, h⟩ else 0) else 0)]
  apply Finset.sum_congr rfl; intro i _; simp

/-! ## Registers -/

scoped notation "dcN" => (1500 : ℕ)
scoped notation "dn" => (1501 : ℕ)
scoped notation "dG" => (1502 : ℕ)
scoped notation "dA1" => (1503 : ℕ)
scoped notation "dA2" => (1504 : ℕ)
scoped notation "dO" => (1505 : ℕ)
scoped notation "dS" => (1510 : ℕ)
scoped notation "dY" => (1511 : ℕ)
scoped notation "dcI" => (1512 : ℕ)
scoped notation "dU" => (1513 : ℕ)
scoped notation "dR1" => (1514 : ℕ)
scoped notation "dR2" => (1515 : ℕ)
scoped notation "dk" => (1516 : ℕ)
scoped notation "dV" => (1517 : ℕ)
scoped notation "dcT" => (1518 : ℕ)
scoped notation "dC" => (1519 : ℕ)
scoped notation "dJ" => (1520 : ℕ)
scoped notation "dX1" => (1521 : ℕ)
scoped notation "dX2" => (1522 : ℕ)
scoped notation "dQ" => (1523 : ℕ)
scoped notation "dZ1" => (1524 : ℕ)
scoped notation "dZ2" => (1525 : ℕ)
scoped notation "dD1" => (1526 : ℕ)
scoped notation "dD2" => (1527 : ℕ)
scoped notation "dB1" => (1528 : ℕ)
scoped notation "dB2" => (1529 : ℕ)
scoped notation "dcW" => (1530 : ℕ)

/-! ## `∑_{i ∈ setOf x} φ i` -/

def dcSumB (aPhi : ℕ) : Cm :=
  .seq (.asg dS (.bin .rem (.bin .add (.r dS) (.bin .mul (.bin .rem (.r dY) (.k 2)) (.ld aPhi (.r dcI)))) (.r fP)))
    (.asg dY (.bin .div (.r dY) (.k 2)))

/-- `dS := (∑_{i ∈ setOf x} φ i).val` for `x` in `dY` (which is destroyed). -/
def dcSumC (aPhi : ℕ) : Cm := .seq (.asg dS (.k 0)) (.rep dcI dn (dcSumB aPhi))

section
variable (E : Env)

theorem bS_succ {P : ℕ} [NeZero P] (n : ℕ) (φ : Fin n → ZMod P) (x i : ℕ) (hi : i < n) :
    ((((bS n φ x i).val + (x / 2 ^ i % 2) * (φ ⟨i, hi⟩).val) % P : ℕ) : ZMod P).val = (bS n φ x (i + 1)).val := by
  have e : bS n φ x (i + 1) = bS n φ x i + (if x.testBit i then φ ⟨i, hi⟩ else 0) := by
    rw [bS, bS, Finset.sum_range_succ]; simp [hi]
  rw [e, ZMod.natCast_mod]
  congr 1
  push_cast
  rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, Nat.testBit_eq_decide_div_mod_eq]
  rcases Nat.mod_two_eq_zero_or_one (x / 2 ^ i) with h | h <;> simp [h]

theorem dcSumC_den (σ : St) (aPhi n P x : ℕ) [NeZero P] (φ : Fin n → ZMod P) (hx : σ.reg dY = x)
    (hxw : x < 2 ^ E.w) (rn : σ.reg dn = n) (rP : σ.reg fP = P) (hP : 2 * P < 2 ^ E.w)
    (hφ : ∀ i (h : i < n), σ.arr aPhi i = (φ ⟨i, h⟩).val) (hA : 1 ≤ E.A) (hAn : E.A * n ≤ 2 ^ (E.w - 1)) :
    ∃ τ c, den E (dcSumC aPhi) σ = (.ok τ, c) ∧ c ≤ 26 * n + 5 ∧ τ.reg dS = (∑ i ∈ setOf n x, φ i).val ∧
      (∀ v, v ∉ wr (dcSumC aPhi) → τ.reg v = σ.reg v) ∧ τ.arr = σ.arr ∧ τ.pos = σ.pos := by
  have hP0 : 0 < P := Nat.pos_of_ne_zero (NeZero.ne P)
  have h2 : 2 < 2 ^ E.w := by omega
  have hw1 : 2 ^ (E.w - 1) < 2 ^ E.w := Nat.pow_lt_pow_right (by norm_num) (by
    rcases Nat.eq_zero_or_pos E.w with h | h
    · rw [h] at h2; norm_num at h2
    · omega)
  have hnw : n < 2 ^ E.w := by nlinarith
  have d1 := den_asg_eq (E := E) (σ := σ) (x := dS) (e := .k 0) (by simp [sf]) (ev_k (by omega)) (by omega)
  set σ1 := σ.set dS 0
  let I : ℕ → St → Prop := fun i τ => τ.reg dS = (bS n φ x i).val ∧ τ.reg dY = x / 2 ^ i ∧
    τ.reg fP = P ∧ τ.arr = σ.arr
  have rn1 : σ1.reg dn = n := by simp [σ1, rn]
  obtain ⟨τ, c', hr, hc', hI⟩ := rep_inv (E := E) (s := dcSumB aPhi) (c := dcI) (n := dn) (σ := σ1)
    (by rw [rn1]; exact hnw) 23 I ⟨by simp [σ1, bS], by simp [σ1, hx], by simp [σ1, rP], by simp [σ1]⟩
    (by
      intro i hi τ ⟨t1, t2, t3, t4⟩
      rw [rn1] at hi
      set τ0 := τ.set dcI i
      have hs : (bS n φ x i).val < P := ZMod.val_lt _
      have hv : (φ ⟨i, hi⟩).val < P := ZMod.val_lt _
      have hy : x / 2 ^ i < 2 ^ E.w := lt_of_le_of_lt (Nat.div_le_self _ _) hxw
      have ei : ev E τ0 (.r dcI) = i := ev_r' (by simp [τ0]) (by omega)
      have eY : ev E τ0 (.r dY) = x / 2 ^ i := ev_r' (by simp [τ0, t2]) hy
      have hb : x / 2 ^ i % 2 ≤ 1 := by have := Nat.mod_lt (x / 2 ^ i) (by norm_num : 0 < 2); omega
      have hbv : x / 2 ^ i % 2 * (φ ⟨i, hi⟩).val ≤ (φ ⟨i, hi⟩).val := by
        calc _ ≤ 1 * (φ ⟨i, hi⟩).val := Nat.mul_le_mul_right _ hb
          _ = _ := one_mul _
      have e1 : ev E τ0 (.bin .rem (.bin .add (.r dS) (.bin .mul (.bin .rem (.r dY) (.k 2)) (.ld aPhi (.r dcI))))
          (.r fP)) = ((bS n φ x i).val + (x / 2 ^ i % 2) * (φ ⟨i, hi⟩).val) % P := by
        refine ev_rem (ev_add (ev_r' (by simp [τ0, t1]) (by omega)) (ev_mul (ev_rem eY (ev_k h2))
          (by rw [ev_ld ei]; simp [τ0, t4, hφ i hi]) (by omega)) (by omega)) (ev_r' (by simp [τ0, t3]) (by omega))
      have hlt := Nat.mod_lt ((bS n φ x i).val + (x / 2 ^ i % 2) * (φ ⟨i, hi⟩).val) hP0
      have hi1 : E.A * (i + 1) ≤ 2 ^ (E.w - 1) := le_trans (Nat.mul_le_mul_left _ (by omega)) hAn
      have s1 := den_asg_eq (E := E) (σ := τ0) (x := dS) (by simp [sf, ei, hi1]) e1 (by omega)
      set τ1 := τ0.set dS (((bS n φ x i).val + (x / 2 ^ i % 2) * (φ ⟨i, hi⟩).val) % P)
      have e2 : ev E τ1 (.bin .div (.r dY) (.k 2)) = x / 2 ^ i / 2 :=
        ev_div (ev_r' (by simp [τ1, τ0, t2]) hy) (ev_k h2)
      have s2 := den_asg_eq (E := E) (σ := τ1) (x := dY) (by simp [sf]) e2
        (lt_of_le_of_lt (Nat.div_le_self _ _) hy)
      refine ⟨_, _, den_seq s1 s2, ?_, ?_, ?_, ?_, ?_⟩
      · simp only [ecost_bin, ecost_r, ecost_k, ecost_ld, cc_two]; omega
      · have := bS_succ n φ x i hi
        rw [ZMod.val_natCast, Nat.mod_mod] at this
        simp [τ1, this]
      · simp [Nat.div_div_eq_div_mul, pow_succ]
      · simp [τ1, τ0, t3]
      · simp [τ1, τ0, t4])
  have hd : den E (dcSumC aPhi) σ = (.ok (τ.set dcI (σ1.reg dn)), _) := den_seq d1 hr
  obtain ⟨h1, -, -, -⟩ := hI
  rw [rn1] at h1 hc' hd
  refine ⟨_, _, hd, ?_, by simp [h1, bS_n], ?_, ?_, ?_⟩
  · simp only [ecost_k, cc_zero]; nlinarith
  · intro v hv; exact den_frame (E := E) (dcSumC aPhi) σ _ (by rw [hd]) v hv
  · exact den_arr (E := E) (dcSumC aPhi) σ _ (by simp [dcSumC, dcSumB, noSto]) (by rw [hd])
  · exact den_pos (E := E) (dcSumC aPhi) σ _ (by simp [dcSumC, dcSumB, noRnd]) (by rw [hd])

end

/-! ## The rounded sum over the masks -/

/-- The rounded sum over a list of masks. -/
def rS {P : ℕ} (n F L : ℕ) (φ : Fin n → ZMod P) (l : List ℕ) : ℤ × ℤ :=
  (l.map (fun x => eeA F L P (∑ i ∈ setOf n x, φ i).val)).sum

theorem rS_take {P : ℕ} (n F L : ℕ) (φ : Fin n → ZMod P) (l : List ℕ) (u : ℕ) (hu : u < l.length) :
    rS n F L φ (l.take (u + 1)) = rS n F L φ (l.take u) + eeA F L P (∑ i ∈ setOf n l[u], φ i).val := by
  rw [rS, rS, List.take_add_one, List.getElem?_eq_getElem hu, Option.toList_some, List.map_append,
    List.sum_append]; simp

def maskB (aU aPhi aRe aIm : ℕ) : Cm :=
  .seq (.asg dY (.ld aU (.r dU))) (.seq (dcSumC aPhi) (.seq (.asg eX (.r dS)) (.seq (eeC aRe aIm)
    (.seq (.asg dR1 (.bin .add (.r dR1) (.r ez1))) (.asg dR2 (.bin .add (.r dR2) (.r ez2)))))))

/-- `(dR1, dR2) := rS n F L φ l`, the masks `l` in `aU`, their number in `oL`. -/
def dcMaskL (aU aPhi aRe aIm : ℕ) : Cm :=
  .seq (.asg dR1 (.k 0)) (.seq (.asg dR2 (.k 0)) (.rep dU oL (maskB aU aPhi aRe aIm)))

section
variable (E : Env)

theorem dcMaskL_den (σ : St) (aU aPhi aRe aIm n F L P : ℕ) [NeZero P] (φ : Fin n → ZMod P) (l : List ℕ)
    (hx : FixH E σ F L) (hT : TabP E aRe aIm F L σ) (hAL : E.A * (L + 2) ≤ 2 ^ (E.w - 1))
    (rP : σ.reg fP = P) (hPw : P * 2 ^ L < 2 ^ E.w) (hP2 : 2 * P < 2 ^ E.w) (rn : σ.reg dn = n)
    (hφ : ∀ i (h : i < n), σ.arr aPhi i = (φ ⟨i, h⟩).val) (hA : 1 ≤ E.A) (hAn : E.A * n ≤ 2 ^ (E.w - 1))
    (hU : ArrL aU l σ) (rN : σ.reg oL = l.length) (hAN : E.A * l.length ≤ 2 ^ (E.w - 1))
    (hl : ∀ x ∈ l, x < 2 ^ E.w) :
    ∃ τ c, den E (dcMaskL aU aPhi aRe aIm) σ = (.ok τ, c) ∧ c ≤ l.length * (26 * n + 103 * L + 53) + 7 ∧
      τ.reg dR1 = zenc E.w (rS n F L φ l).1 ∧ τ.reg dR2 = zenc E.w (rS n F L φ l).2 ∧
      (∀ v, v ∉ wr (dcMaskL aU aPhi aRe aIm) → τ.reg v = σ.reg v) ∧ τ.arr = σ.arr ∧ τ.pos = σ.pos := by
  have hw := hx.hw
  have hw1 : 2 ^ (E.w - 1) < 2 ^ E.w := Nat.pow_lt_pow_right (by norm_num) (by omega)
  have hNw : l.length < 2 ^ E.w := by nlinarith
  have d1 := den_asg_eq (E := E) (σ := σ) (x := dR1) (e := .k 0) (by simp [sf]) (ev_k (by positivity))
    (by positivity)
  have d2 := den_asg_eq (E := E) (σ := σ.set dR1 0) (x := dR2) (e := .k 0) (by simp [sf])
    (ev_k (by positivity)) (by positivity)
  set σ2 := (σ.set dR1 0).set dR2 0
  have m3 : ∀ v ∈ [fF, fQ, fH, fL, fP, dn, dR1, dR2], v ∉ wr (eeC aRe aIm) := by
    simp [wr, eeC, expC, expB, cmulC, sdivC]
  have ms : ∀ v ∈ [fF, fQ, fH, fL, fP, dn, dR1, dR2], v ∉ wr (dcSumC aPhi) := by
    simp [wr, dcSumC, dcSumB]
  have rN2 : σ2.reg oL = l.length := by simp [σ2, rN]
  let I : ℕ → St → Prop := fun u τ => FixH E τ F L ∧ τ.reg fP = P ∧ τ.reg dn = n ∧ τ.arr = σ.arr ∧
    τ.reg dR1 = zenc E.w (rS n F L φ (l.take u)).1 ∧ τ.reg dR2 = zenc E.w (rS n F L φ (l.take u)).2
  obtain ⟨τ, c', hr, hc', hI⟩ := rep_inv (E := E) (s := maskB aU aPhi aRe aIm) (c := dU) (n := oL) (σ := σ2)
    (by rw [rN2]; exact hNw) (26 * n + 103 * L + 50) I
    ⟨hx.of (by simp [σ2]) (by simp [σ2]) (by simp [σ2]) (by simp [σ2]), by simp [σ2, rP], by simp [σ2, rn],
      by simp [σ2], by simp [σ2, rS, zenc], by simp [σ2, rS, zenc]⟩
    (by
      intro u hu τ ⟨tx, tP, tn, ta, t1, t2⟩
      rw [rN2] at hu
      set τ0 := τ.set dU u
      have eu : ev E τ0 (.r dU) = u := ev_r' (by simp [τ0]) (by omega)
      have hu1 : E.A * (u + 1) ≤ 2 ^ (E.w - 1) := le_trans (Nat.mul_le_mul_left _ (by omega)) hAN
      have gx : ev E τ0 (.ld aU (.r dU)) = l[u] := by rw [ev_ld eu]; simp [τ0, ta, hU u hu]
      have hxu := hl l[u] (List.getElem_mem hu)
      have s1 := den_asg_eq (E := E) (σ := τ0) (x := dY) (by simp [sf, eu, hu1]) gx hxu
      set τ1 := τ0.set dY l[u]
      obtain ⟨τ2, c2, s2, hc2, h2S, hf2, ha2, -⟩ := dcSumC_den E τ1 aPhi n P l[u] φ (by simp [τ1]) hxu
        (by simp [τ1, τ0, tn]) (by simp [τ1, τ0, tP]) hP2 (by intro i hi; simp [τ1, τ0, ta, hφ i hi]) hA hAn
      have g2 : ∀ v ∈ [fF, fQ, fH, fL, fP, dn, dR1, dR2], τ2.reg v = τ1.reg v := fun v hv => hf2 v (ms v hv)
      have hsP : (∑ i ∈ setOf n l[u], φ i).val < P := ZMod.val_lt _
      have s3 := den_asg_eq (E := E) (σ := τ2) (x := eX) (by simp [sf]) (ev_r' h2S (by omega)) (by omega)
      set τ3 := τ2.set eX (∑ i ∈ setOf n l[u], φ i).val
      have y3 : FixH E τ3 F L := tx.of (by simp [τ3, g2 fF (by simp), τ1, τ0]) (by simp [τ3, g2 fQ (by simp), τ1, τ0])
        (by simp [τ3, g2 fH (by simp), τ1, τ0]) (by simp [τ3, g2 fL (by simp), τ1, τ0])
      obtain ⟨τ4, c4, s4, hc4, h41, h42, hf4, ha4, -⟩ := eeC_den E τ3 aRe aIm F L P _ y3
        (hT.of_arr (by simp [τ3, ha2, τ1, τ0, ta])) hAL (by simp [τ3, g2 fP (by simp), τ1, τ0, tP]) hPw
        (by simp [τ3]) hsP
      have g4 : ∀ v ∈ [fF, fQ, fH, fL, fP, dn, dR1, dR2], τ4.reg v = τ3.reg v := fun v hv => hf4 v (m3 v hv)
      have e5 : ev E τ4 (.bin .add (.r dR1) (.r ez1)) = zenc E.w ((rS n F L φ (l.take u)).1 +
          (eeA F L P (∑ i ∈ setOf n l[u], φ i).val).1) :=
        ev_zadd (ev_zr (by rw [g4 dR1 (by simp)]; simp [τ3, g2 dR1 (by simp), τ1, τ0, t1])) (ev_zr h41)
      have s5 := den_asg_eq (E := E) (σ := τ4) (x := dR1) (by simp [sf]) e5 (zenc_lt _ _)
      set τ5 := τ4.set dR1 (zenc E.w ((rS n F L φ (l.take u)).1 + (eeA F L P (∑ i ∈ setOf n l[u], φ i).val).1))
      have e6 : ev E τ5 (.bin .add (.r dR2) (.r ez2)) = zenc E.w ((rS n F L φ (l.take u)).2 +
          (eeA F L P (∑ i ∈ setOf n l[u], φ i).val).2) :=
        ev_zadd (ev_zr (by simp [τ5]; rw [g4 dR2 (by simp)]; simp [τ3, g2 dR2 (by simp), τ1, τ0, t2]))
          (ev_zr (by simp [τ5, h42]))
      have s6 := den_asg_eq (E := E) (σ := τ5) (x := dR2) (by simp [sf]) e6 (zenc_lt _ _)
      have hst := rS_take n F L φ l u hu
      refine ⟨_, _, den_seq s1 (den_seq s2 (den_seq s3 (den_seq s4 (den_seq s5 s6)))), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp only [ecost_bin, ecost_r, ecost_ld]; omega
      · refine y3.of ?_ ?_ ?_ ?_ <;> simp [τ5, g4 fF (by simp), g4 fQ (by simp), g4 fH (by simp), g4 fL (by simp)]
      · simp [τ5, g4 fP (by simp), τ3, g2 fP (by simp), τ1, τ0, tP]
      · simp [τ5, g4 dn (by simp), τ3, g2 dn (by simp), τ1, τ0, tn]
      · simp [τ5, ha4, τ3, ha2, τ1, τ0, ta]
      · simp [τ5, hst]
      · simp [hst])
  have hd : den E (dcMaskL aU aPhi aRe aIm) σ = (.ok (τ.set dU (σ2.reg oL)), _) := den_seq d1 (den_seq d2 hr)
  obtain ⟨_, _, _, ha, h1, h2⟩ := hI
  rw [rN2, List.take_length] at h1 h2
  rw [rN2] at hc'
  refine ⟨_, _, hd, ?_, by simp [h1], by simp [h2], ?_, by simp [ha], ?_⟩
  · simp only [ecost_k, cc_zero]; nlinarith
  · intro v hv; exact den_frame (E := E) (dcMaskL aU aPhi aRe aIm) σ _ (by rw [hd]) v hv
  · exact den_pos (E := E) (dcMaskL aU aPhi aRe aIm) σ _
      (by simp [dcMaskL, maskB, dcSumC, dcSumB, eeC, expC, expB, cmulC, sdivC, noRnd]) (by rw [hd])

end

/-! ## The precision -/

def logB : Cm :=
  .ite (.r dcT) (.r dV) .skip (.seq (.asg dV (.bin .add (.r dV) (.r dV))) (.asg dk (.bin .add (.r dk) (.k 1))))

/-- `fF := dcF m`, `fQ := 2^fF`, `fL := dL m` for `m` in `oL`. -/
def prmC : Cm :=
  .seq (.asg dcT (.bin .add (.r oL) (.k 2))) (.seq (.asg dC (.bin .add (.r oL) (.k 3))) (.seq (.asg dk (.k 0))
    (.seq (.asg dV (.k 1)) (.seq (.rep dJ dC logB) (.seq (.asg fF (.bin .add (.bin .add (.r dk) (.r dk)) (.k 12)))
      (.seq (.asg fQ (.bin .shl (.k 1) (.r fF))) (.asg fL (.bin .add (.r dk) (.k 6)))))))))

theorem dK_le (m : ℕ) : dK m ≤ m + 3 := by
  have h1 := Nat.pow_log_le_self 2 (show m + 2 ≠ 0 by omega)
  have h2 : Nat.log 2 (m + 2) < 2 ^ Nat.log 2 (m + 2) := Nat.lt_two_pow_self
  simp only [dK]; omega

theorem pow_lt_dK {m i : ℕ} (hi : i < dK m) : 2 ^ i ≤ m + 2 := by
  have h1 := Nat.pow_log_le_self 2 (show m + 2 ≠ 0 by omega)
  have : i ≤ Nat.log 2 (m + 2) := by simp only [dK] at hi; omega
  exact le_trans (Nat.pow_le_pow_right (by norm_num) this) h1

section
variable (E : Env)

theorem prmC_den (σ : St) (m : ℕ) (rm : σ.reg oL = m) (hw : 2 * dcF m + 6 ≤ E.w) :
    ∃ τ c, den E prmC σ = (.ok τ, c) ∧ c ≤ 17 * m + 150 ∧ τ.reg fF = dcF m ∧ τ.reg fQ = 2 ^ dcF m ∧
      τ.reg fL = dL m ∧ (∀ v, v ∉ wr prmC → τ.reg v = σ.reg v) ∧ τ.arr = σ.arr ∧ τ.pos = σ.pos := by
  have hK := dK_lt m
  have hKl := dK_le m
  have hFw : 2 ^ dcF m < 2 ^ E.w := Nat.pow_lt_pow_right (by norm_num) (by omega)
  have hKF : 2 ^ dK m ≤ 2 ^ dcF m := Nat.pow_le_pow_right (by norm_num) (by simp [dcF]; omega)
  have hFF : dcF m < 2 ^ dcF m := Nat.lt_two_pow_self
  have hdF : dcF m = 2 * dK m + 12 := rfl
  have hdL : dL m = dK m + 6 := rfl
  have hK2 : 2 * 2 ^ dK m ≤ 2 ^ dcF m := by
    rw [← pow_succ']; exact Nat.pow_le_pow_right (by norm_num) (by simp [dcF]; omega)
  have hc2 := cc_le 2
  have hc3 := cc_le 3
  have hc6 := cc_le 6
  have hc12 := cc_le 12
  have em : ev E σ (.r oL) = m := ev_r' rm (by omega)
  have d1 := den_asg_eq (E := E) (σ := σ) (x := dcT) (e := .bin .add (.r oL) (.k 2)) (by simp [sf]) (ev_add em (ev_k (v := 2) (by omega)) (by omega))
    (by omega)
  set σ1 := σ.set dcT (m + 2)
  have d2 := den_asg_eq (E := E) (σ := σ1) (x := dC) (e := .bin .add (.r oL) (.k 3)) (by simp [sf])
    (ev_add (ev_r' (v := m) (by simp [σ1, rm]) (by omega)) (ev_k (v := 3) (by omega)) (by omega)) (by omega)
  set σ2 := σ1.set dC (m + 3)
  have d3 := den_asg_eq (E := E) (σ := σ2) (x := dk) (e := .k 0) (by simp [sf]) (ev_k (by omega)) (by omega)
  set σ3 := σ2.set dk 0
  have d4 := den_asg_eq (E := E) (σ := σ3) (x := dV) (e := .k 1) (by simp [sf]) (ev_k (by omega)) (by omega)
  set σ4 := σ3.set dV 1
  have rC : σ4.reg dC = m + 3 := by simp [σ4, σ3, σ2]
  let I : ℕ → St → Prop := fun i τ => τ.reg dk = min i (dK m) ∧ τ.reg dV = 2 ^ min i (dK m) ∧
    τ.reg dcT = m + 2 ∧ τ.arr = σ.arr ∧ τ.pos = σ.pos ∧ ∀ v, v ∉ wr prmC → τ.reg v = σ.reg v
  obtain ⟨τ, c', hr, hc', hI⟩ := rep_inv (E := E) (s := logB) (c := dJ) (n := dC) (σ := σ4)
    (by rw [rC]; omega) 14 I
    ⟨by simp [σ4, σ3], by simp [σ4], by simp [σ4, σ3, σ2, σ1], by simp [σ4, σ3, σ2, σ1],
      by simp [σ4, σ3, σ2, σ1], by intro v hv; simp [prmC, wr, logB] at hv; simp [σ4, σ3, σ2, σ1, hv]⟩
    (by
      intro i hi τ ⟨t1, t2, t3, ta, tp, tf⟩
      set τ0 := τ.set dJ i
      have hmin : 2 ^ min i (dK m) ≤ 2 ^ dK m := Nat.pow_le_pow_right (by norm_num) (min_le_right _ _)
      have eT : ev E τ0 (.r dcT) = m + 2 := ev_r' (by simp [τ0, t3]) (by omega)
      have eV : ev E τ0 (.r dV) = 2 ^ min i (dK m) := ev_r' (by simp [τ0, t2]) (by omega)
      by_cases hlt : m + 2 < 2 ^ min i (dK m)
      · have hmK : min i (dK m) = dK m := by
          by_contra hne
          have : min i (dK m) < dK m := lt_of_le_of_ne (min_le_right _ _) hne
          have := pow_lt_dK this; omega
        have hmK' : min (i + 1) (dK m) = dK m := by omega
        refine ⟨τ0, _, den_ite_lt (by simp [sf]) (by simp [sf]) eT eV hlt, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · simp [den]
        · simp [τ0, t1]; omega
        · simp [τ0, t2, hmK, hmK']
        · simp [τ0, t3]
        · simp [τ0, ta]
        · simp [τ0, tp]
        · intro v hv
          have : v ≠ dJ := by intro h; subst h; simp [prmC, wr] at hv
          simp [τ0, this, tf v hv]
      · have hmi : min i (dK m) = i := by
          by_contra hne
          have : min i (dK m) = dK m := by omega
          rw [this] at hlt; omega
        rw [hmi] at t1 t2 eV hlt
        have hiK : i < dK m := by
          by_contra h; have : 2 ^ dK m ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) (by omega)
          omega
        have hi2 : 2 ^ i ≤ m + 2 := by omega
        have s1 := den_asg_eq (E := E) (σ := τ0) (x := dV) (e := .bin .add (.r dV) (.r dV)) (by simp [sf]) (ev_add eV eV (by omega)) (by omega)
        set τ1 := τ0.set dV (2 ^ i + 2 ^ i)
        have s2 := den_asg_eq (E := E) (σ := τ1) (x := dk) (e := .bin .add (.r dk) (.k 1)) (by simp [sf])
          (ev_add (ev_r' (v := i) (by simp [τ1, τ0, t1]) (by omega)) (ev_k (v := 1) (by omega)) (by omega)) (by omega)
        have hd := den_ite_ge (E := E) (a := .r dcT) (b := .r dV) (s := .skip)
          (t := .seq (.asg dV (.bin .add (.r dV) (.r dV))) (.asg dk (.bin .add (.r dk) (.k 1))))
          (by simp [sf]) (by simp [sf]) eT eV hlt
        rw [den_seq s1 s2] at hd
        refine ⟨_, _, hd, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · simp only [ecost_bin, ecost_r, ecost_k, cc_one]; omega
        · simp; omega
        · simp [τ1]; rw [min_eq_left (by omega), pow_succ]; ring
        · simp [τ1, τ0, t3]
        · simp [τ1, τ0, ta]
        · simp [τ1, τ0, tp]
        · intro v hv
          have h1 : v ≠ dJ := by intro h; subst h; simp [prmC, wr] at hv
          have h2 : v ≠ dV := by intro h; subst h; simp [prmC, wr] at hv
          have h3 : v ≠ dk := by intro h; subst h; simp [prmC, wr] at hv
          simp [τ1, τ0, h1, h2, h3, tf v hv])
  obtain ⟨t1, -, -, -, -, -⟩ := hI
  rw [rC, min_eq_right hKl] at t1
  rw [rC] at hr hc'
  set τ5 := τ.set dJ (m + 3)
  have e6 : ev E τ5 (.bin .add (.bin .add (.r dk) (.r dk)) (.k 12)) = dcF m := by
    have ek : ev E τ5 (.r dk) = dK m := ev_r' (by simp [τ5, t1]) (by omega)
    rw [ev_add (ev_add ek ek (by omega)) (ev_k (v := 12) (by omega)) (by omega)]
    omega
  have s6 := den_asg_eq (E := E) (σ := τ5) (x := fF) (by simp [sf]) e6 (by omega)
  set τ6 := τ5.set fF (dcF m)
  have e7 : ev E τ6 (.bin .shl (.k 1) (.r fF)) = 1 * 2 ^ dcF m :=
    ev_shl (ev_k (v := 1) (by omega)) (ev_r' (by simp [τ6]) (by omega)) (by omega)
  have s7 := den_asg_eq (E := E) (σ := τ6) (x := fQ) (by simp [sf]) e7 (by omega)
  set τ7 := τ6.set fQ (1 * 2 ^ dcF m)
  have e8 : ev E τ7 (.bin .add (.r dk) (.k 6)) = dL m := by
    rw [ev_add (ev_r' (v := dK m) (by simp [τ7, τ6, τ5, t1]) (by omega)) (ev_k (v := 6) (by omega))
      (by omega)]
    omega
  have s8 := den_asg_eq (E := E) (σ := τ7) (x := fL) (by simp [sf]) e8 (by omega)
  have hd : den E prmC σ = (.ok (τ7.set fL (dL m)), _) :=
    den_seq d1 (den_seq d2 (den_seq d3 (den_seq d4 (den_seq hr (den_seq s6 (den_seq s7 s8))))))
  refine ⟨_, _, hd, ?_, by simp [τ7, τ6], by simp [τ7], by simp, ?_, ?_, ?_⟩
  · simp only [ecost_bin, ecost_r, ecost_k, cc_zero, cc_one, cc_two]; omega
  · intro v hv; exact den_frame (E := E) prmC σ _ (by rw [hd]) v hv
  · exact den_arr (E := E) prmC σ _ (by simp [prmC, logB, noSto]) (by rw [hd])
  · exact den_pos (E := E) prmC σ _ (by simp [prmC, logB, noRnd]) (by rw [hd])

end

/-! ## Absolute values, the rounded `z`, the test -/

/-- `t := |x|` for a signed word `x`. -/
def absC (t x : ℕ) : Cm := .ite (.r x) (.r fH) (.asg t (.r x)) (.asg t (.bin .sub (.k 0) (.r x)))

section
variable (E : Env)

theorem absC_den (σ : St) (t x : ℕ) (D : ℤ) (hw : 1 ≤ E.w) (rx : σ.reg x = zenc E.w D)
    (rH : σ.reg fH = 2 ^ (E.w - 1)) (hD : |D| < 2 ^ (E.w - 1)) :
    ∃ c, den E (absC t x) σ = (.ok (σ.set t |D|.toNat), c) ∧ c ≤ 8 := by
  have hw1 : 2 ^ (E.w - 1) < 2 ^ E.w := Nat.pow_lt_pow_right (by norm_num) (by omega)
  have hD1 : -2 ^ (E.w - 1) ≤ D := by rw [abs_lt] at hD; linarith
  have hD2 : D < 2 ^ (E.w - 1) := by rw [abs_lt] at hD; linarith
  have hsg := zenc_nonneg_iff E.w hw D hD1 hD2
  have ex : ev E σ (.r x) = zenc E.w D := ev_r' rx (zenc_lt _ _)
  have eH : ev E σ (.r fH) = 2 ^ (E.w - 1) := ev_r' rH hw1
  have e2w : (2 : ℤ) ^ (E.w - 1) < 2 ^ E.w := by exact_mod_cast hw1
  by_cases h0 : 0 ≤ D
  · have hlt := hsg.2 h0
    have hv : zenc E.w D = |D|.toNat := by
      have := zenc_of_nonneg E.w D h0 (by omega); rw [abs_of_nonneg h0]; omega
    have s1 := den_asg_eq (E := E) (σ := σ) (x := t) (e := .r x) (by simp [sf]) ex (zenc_lt _ _)
    have hd := den_ite_lt (E := E) (a := .r x) (b := .r fH) (s := .asg t (.r x))
      (t := .asg t (.bin .sub (.k 0) (.r x))) (by simp [sf]) (by simp [sf]) ex eH hlt
    rw [s1, hv] at hd
    exact ⟨_, hd, by simp⟩
  · have hlt : ¬ zenc E.w D < 2 ^ (E.w - 1) := fun h => h0 (hsg.1 h)
    have e0 : ev E σ (.k 0) = zenc E.w 0 := ev_zk (by positivity)
    have e1 : ev E σ (.bin .sub (.k 0) (.r x)) = zenc E.w (0 - D) := ev_zsub e0 ex
    have hv : zenc E.w (0 - D) = |D|.toNat := by
      have := zenc_of_nonneg E.w (0 - D) (by omega) (by omega)
      rw [abs_of_neg (by omega)]; omega
    have s1 := den_asg_eq (E := E) (σ := σ) (x := t) (e := .bin .sub (.k 0) (.r x)) (by simp [sf]) e1
      (zenc_lt _ _)
    have hd := den_ite_ge (E := E) (a := .r x) (b := .r fH) (s := .asg t (.r x))
      (t := .asg t (.bin .sub (.k 0) (.r x))) (by simp [sf]) (by simp [sf]) ex eH hlt
    rw [s1, hv] at hd
    exact ⟨_, hd, by simp⟩

/-- `(dZ1, dZ2) := ⌊2^F z⌋` from `(dA1, dA2)`. -/
def zrC : Cm :=
  .seq (.asg dQ (.bin .mul (.r fP) (.bin .shl (.k 1) (.r dG))))
    (.seq (.asg dcW (.bin .shl (.k 1) (.bin .add (.r dn) (.r fF))))
      (.seq (.asg dX1 (.bin .mul (.r dA1) (.r dcW))) (.seq (.asg dX2 (.bin .mul (.r dA2) (.r dcW)))
        (.seq (sdivC dZ1 dX1 dQ fH) (sdivC dZ2 dX2 dQ fH)))))

theorem zrC_den (σ : St) (n F P G : ℕ) (A : ℤ × ℤ) (hw : 2 ≤ E.w) (r1 : σ.reg dA1 = zenc E.w A.1)
    (r2 : σ.reg dA2 = zenc E.w A.2) (rG : σ.reg dG = G) (rn : σ.reg dn = n) (rF : σ.reg fF = F)
    (rP : σ.reg fP = P) (rH : σ.reg fH = 2 ^ (E.w - 1)) (hP : 0 < P) (hPG : P * 2 ^ G < 2 ^ (E.w - 2))
    (hA1 : |A.1| * 2 ^ (n + F) < 2 ^ (E.w - 2)) (hA2 : |A.2| * 2 ^ (n + F) < 2 ^ (E.w - 2))
    (hnF : 2 ^ (n + F) < 2 ^ E.w) :
    ∃ τ c, den E zrC σ = (.ok τ, c) ∧ c ≤ 70 ∧
      τ.reg dZ1 = zenc E.w (A.1 * 2 ^ (n + F) / ((P * 2 ^ G : ℕ) : ℤ)) ∧
      τ.reg dZ2 = zenc E.w (A.2 * 2 ^ (n + F) / ((P * 2 ^ G : ℕ) : ℤ)) ∧
      (∀ v, v ∉ wr zrC → τ.reg v = σ.reg v) ∧ τ.arr = σ.arr ∧ τ.pos = σ.pos := by
  have hw2 : 2 ^ (E.w - 2) < 2 ^ E.w := Nat.pow_lt_pow_right (by norm_num) (by omega)
  have h1w : 1 < 2 ^ E.w := Nat.one_lt_two_pow (by omega)
  have hG : 2 ^ G ≤ P * 2 ^ G := Nat.le_mul_of_pos_left _ hP
  have hPl : P ≤ P * 2 ^ G := Nat.le_mul_of_pos_right _ (by positivity)
  have hGw : G < 2 ^ G := Nat.lt_two_pow_self
  have hnFl : n + F < 2 ^ (n + F) := Nat.lt_two_pow_self
  have e1 : ev E σ (.bin .mul (.r fP) (.bin .shl (.k 1) (.r dG))) = P * 2 ^ G := by
    refine ev_mul (ev_r' rP (by omega)) ?_ (by omega)
    rw [ev_shl (ev_k (v := 1) h1w) (ev_r' rG (by omega)) (by omega), one_mul]
  have s1 := den_asg_eq (E := E) (σ := σ) (x := dQ) (by simp [sf]) e1 (by omega)
  set σ1 := σ.set dQ (P * 2 ^ G)
  have e2 : ev E σ1 (.bin .shl (.k 1) (.bin .add (.r dn) (.r fF))) = 2 ^ (n + F) := by
    rw [ev_shl (ev_k (v := 1) h1w) (ev_add (ev_r' (v := n) (by simp [σ1, rn]) (by omega))
      (ev_r' (v := F) (by simp [σ1, rF]) (by omega)) (by omega)) (by omega), one_mul]
  have s2 := den_asg_eq (E := E) (σ := σ1) (x := dcW) (by simp [sf]) e2 hnF
  set σ2 := σ1.set dcW (2 ^ (n + F))
  have eW : ev E σ2 (.r dcW) = zenc E.w ((2 ^ (n + F) : ℕ) : ℤ) := ev_zr (by rw [zenc_natCast _ _ hnF]; simp [σ2])
  have e3 : ev E σ2 (.bin .mul (.r dA1) (.r dcW)) = zenc E.w (A.1 * ((2 ^ (n + F) : ℕ) : ℤ)) :=
    ev_zmul (ev_zr (by simp [σ2, σ1, r1])) eW
  have s3 := den_asg_eq (E := E) (σ := σ2) (x := dX1) (by simp [sf]) e3 (zenc_lt _ _)
  set σ3 := σ2.set dX1 (zenc E.w (A.1 * ((2 ^ (n + F) : ℕ) : ℤ)))
  have e4 : ev E σ3 (.bin .mul (.r dA2) (.r dcW)) = zenc E.w (A.2 * ((2 ^ (n + F) : ℕ) : ℤ)) :=
    ev_zmul (ev_zr (by simp [σ3, σ2, σ1, r2])) (ev_zr (by rw [zenc_natCast _ _ hnF]; simp [σ3, σ2]))
  have s4 := den_asg_eq (E := E) (σ := σ3) (x := dX2) (by simp [sf]) e4 (zenc_lt _ _)
  set σ4 := σ3.set dX2 (zenc E.w (A.2 * ((2 ^ (n + F) : ℕ) : ℤ)))
  have b1 : |A.1 * ((2 ^ (n + F) : ℕ) : ℤ)| < 2 ^ (E.w - 2) := by
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℤ) < ((2 ^ (n + F) : ℕ) : ℤ))]; exact_mod_cast hA1
  have b2 : |A.2 * ((2 ^ (n + F) : ℕ) : ℤ)| < 2 ^ (E.w - 2) := by
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℤ) < ((2 ^ (n + F) : ℕ) : ℤ))]; exact_mod_cast hA2
  rw [abs_lt] at b1 b2
  obtain ⟨c5, s5, hc5⟩ := sdivC_den E hw dZ1 dX1 dQ fH σ4 _ (P * 2 ^ G) (by simp [σ4, σ3]) (by simp [σ4, σ3, σ2, σ1])
    (by positivity) hPG (by simp [σ4, σ3, σ2, σ1, rH]) b1.1.le b1.2
  set σ5 := σ4.set dZ1 (zenc E.w (A.1 * ((2 ^ (n + F) : ℕ) : ℤ) / ((P * 2 ^ G : ℕ) : ℤ)))
  obtain ⟨c6, s6, hc6⟩ := sdivC_den E hw dZ2 dX2 dQ fH σ5 _ (P * 2 ^ G) (by simp [σ5, σ4])
    (by simp [σ5, σ4, σ3, σ2, σ1]) (by positivity) hPG (by simp [σ5, σ4, σ3, σ2, σ1, rH]) b2.1.le b2.2
  have hd : den E zrC σ = (.ok _, _) := den_seq s1 (den_seq s2 (den_seq s3 (den_seq s4 (den_seq s5 s6))))
  refine ⟨_, _, hd, ?_, by simp [σ5], by simp, ?_, ?_, ?_⟩
  · simp only [ecost_bin, ecost_r, ecost_k, cc_one]; omega
  · intro v hv; exact den_frame (E := E) zrC σ _ (by rw [hd]) v hv
  · exact den_arr (E := E) zrC σ _ (by simp [zrC, sdivC, noSto]) (by rw [hd])
  · exact den_pos (E := E) zrC σ _ (by simp [zrC, sdivC, noRnd]) (by rw [hd])

theorem bigT_iff (F : ℕ) (D : ℤ × ℤ) :
    bigT F D = true ↔ 2 ^ (2 * F) ≤ 4 * (|D.1|.toNat ^ 2 + |D.2|.toNat ^ 2) := by
  have h1 : ((|D.1|.toNat : ℕ) : ℤ) = |D.1| := Int.toNat_of_nonneg (abs_nonneg _)
  have h2 : ((|D.2|.toNat : ℕ) : ℤ) = |D.2| := Int.toNat_of_nonneg (abs_nonneg _)
  simp only [bigT, decide_eq_true_iff]
  rw [← sq_abs D.1, ← sq_abs D.2, ← h1, ← h2]
  exact_mod_cast Iff.rfl

def tstI : Cm :=
  .ite (.bin .mul (.k 4) (.bin .add (.bin .mul (.r dB1) (.r dB1)) (.bin .mul (.r dB2) (.r dB2))))
    (.bin .mul (.r fQ) (.r fQ)) (.asg dO (.k 0)) .skip

def tstC : Cm := .ite (.r dB1) (.r fQ) (.ite (.r dB2) (.r fQ) tstI .skip) .skip

/-- `dO := bigT F (Z - R)`. -/
def dcFinC : Cm :=
  .seq (.asg dD1 (.bin .sub (.r dZ1) (.r dR1))) (.seq (.asg dD2 (.bin .sub (.r dZ2) (.r dR2)))
    (.seq (absC dB1 dD1) (.seq (absC dB2 dD2) (.seq (.asg dO (.k 1)) tstC))))

theorem tstC_den (σ : St) (b1 b2 Q : ℕ) (r1 : σ.reg dB1 = b1) (r2 : σ.reg dB2 = b2) (rQ : σ.reg fQ = Q)
    (h1 : b1 < 2 ^ E.w) (h2 : b2 < 2 ^ E.w) (hQ : 16 * (Q * Q) ≤ 2 ^ E.w) (hQ1 : 1 ≤ Q) :
    ∃ τ c, den E tstC σ = (.ok τ, c) ∧ c ≤ 40 ∧
      (τ = σ ∧ (Q ≤ b1 ∨ Q ≤ b2 ∨ Q * Q ≤ 4 * (b1 * b1 + b2 * b2)) ∨
        τ = σ.set dO 0 ∧ ¬ (Q ≤ b1 ∨ Q ≤ b2 ∨ Q * Q ≤ 4 * (b1 * b1 + b2 * b2))) := by
  have hc4 := cc_le 4
  have hQw : Q < 2 ^ E.w := by nlinarith
  have eB1 : ev E σ (.r dB1) = b1 := ev_r' r1 h1
  have eB2 : ev E σ (.r dB2) = b2 := ev_r' r2 h2
  have eQ : ev E σ (.r fQ) = Q := ev_r' rQ hQw
  by_cases g1 : b1 < Q
  · have t1 := den_ite_lt (E := E) (σ := σ) (a := .r dB1) (b := .r fQ) (s := .ite (.r dB2) (.r fQ) tstI .skip)
      (t := .skip) (by simp [sf]) (by simp [sf]) eB1 eQ g1
    by_cases g2 : b2 < Q
    · have t2 := den_ite_lt (E := E) (σ := σ) (a := .r dB2) (b := .r fQ) (s := tstI)
        (t := .skip) (by simp [sf]) (by simp [sf]) eB2 eQ g2
      have q1 : b1 * b1 < Q * Q := Nat.mul_self_lt_mul_self g1
      have q2 : b2 * b2 < Q * Q := Nat.mul_self_lt_mul_self g2
      have hsq : 4 * (b1 * b1 + b2 * b2) < 2 ^ E.w := by omega
      have m1 : ev E σ (.bin .mul (.r dB1) (.r dB1)) = b1 * b1 := ev_mul eB1 eB1 (by omega)
      have m2 : ev E σ (.bin .mul (.r dB2) (.r dB2)) = b2 * b2 := ev_mul eB2 eB2 (by omega)
      have m3 : ev E σ (.bin .add (.bin .mul (.r dB1) (.r dB1)) (.bin .mul (.r dB2) (.r dB2))) =
        b1 * b1 + b2 * b2 := ev_add m1 m2 (by omega)
      have eL : ev E σ (.bin .mul (.k 4) (.bin .add (.bin .mul (.r dB1) (.r dB1)) (.bin .mul (.r dB2) (.r dB2))))
          = 4 * (b1 * b1 + b2 * b2) := ev_mul (ev_k (v := 4) (by omega)) m3 hsq
      have eR : ev E σ (.bin .mul (.r fQ) (.r fQ)) = Q * Q := ev_mul eQ eQ (by omega)
      by_cases g3 : 4 * (b1 * b1 + b2 * b2) < Q * Q
      · have t3 := den_ite_lt (E := E) (σ := σ)
          (a := .bin .mul (.k 4) (.bin .add (.bin .mul (.r dB1) (.r dB1)) (.bin .mul (.r dB2) (.r dB2))))
          (b := .bin .mul (.r fQ) (.r fQ)) (s := .asg dO (.k 0)) (t := .skip) (by simp [sf])
          (by simp [sf]) eL eR g3
        rw [den_asg_eq (E := E) (σ := σ) (x := dO) (e := .k 0) (by simp [sf]) (ev_k (by positivity))
          (by positivity)] at t3
        have t3' : den E tstI σ = _ := t3
        rw [t3'] at t2
        rw [t2] at t1
        refine ⟨_, _, t1, ?_, Or.inr ⟨rfl, by omega⟩⟩
        simp only [ecost_bin, ecost_r, ecost_k, cc_zero]; omega
      · have t3 := den_ite_ge (E := E) (σ := σ)
          (a := .bin .mul (.k 4) (.bin .add (.bin .mul (.r dB1) (.r dB1)) (.bin .mul (.r dB2) (.r dB2))))
          (b := .bin .mul (.r fQ) (.r fQ)) (s := .asg dO (.k 0)) (t := .skip) (by simp [sf])
          (by simp [sf]) eL eR g3
        have t3' : den E tstI σ = _ := t3
        rw [t3'] at t2
        rw [t2] at t1
        refine ⟨_, _, t1, ?_, Or.inl ⟨rfl, by omega⟩⟩
        simp only [ecost_bin, ecost_r, ecost_k, den]; omega
    · have t2 := den_ite_ge (E := E) (σ := σ) (a := .r dB2) (b := .r fQ) (s := tstI)
        (t := .skip) (by simp [sf]) (by simp [sf]) eB2 eQ g2
      rw [t2] at t1
      refine ⟨_, _, t1, ?_, Or.inl ⟨rfl, by omega⟩⟩
      simp only [ecost_r, den]; omega
  · have t1 := den_ite_ge (E := E) (σ := σ) (a := .r dB1) (b := .r fQ) (s := .ite (.r dB2) (.r fQ) tstI .skip)
      (t := .skip) (by simp [sf]) (by simp [sf]) eB1 eQ g1
    refine ⟨_, _, t1, ?_, Or.inl ⟨rfl, by omega⟩⟩
    simp only [ecost_r, den]; omega

theorem dcFinC_den (σ : St) (F : ℕ) (Z R : ℤ × ℤ) (hw : 2 * F + 4 ≤ E.w) (rZ1 : σ.reg dZ1 = zenc E.w Z.1)
    (rZ2 : σ.reg dZ2 = zenc E.w Z.2) (rR1 : σ.reg dR1 = zenc E.w R.1) (rR2 : σ.reg dR2 = zenc E.w R.2)
    (rH : σ.reg fH = 2 ^ (E.w - 1)) (rQ : σ.reg fQ = 2 ^ F) (hD1 : |Z.1 - R.1| < 2 ^ (E.w - 1))
    (hD2 : |Z.2 - R.2| < 2 ^ (E.w - 1)) :
    ∃ τ c, den E dcFinC σ = (.ok τ, c) ∧ c ≤ 80 ∧ τ.reg dO = (if bigT F (Z - R) then 1 else 0) ∧
      (∀ v, v ∉ wr dcFinC → τ.reg v = σ.reg v) ∧ τ.arr = σ.arr ∧ τ.pos = σ.pos := by
  have hc4 := cc_le 4
  have hFw : 2 ^ (2 * F + 4) ≤ 2 ^ E.w := Nat.pow_le_pow_right (by norm_num) hw
  have e2 : (2 : ℕ) ^ (2 * F + 4) = 2 ^ F * 2 ^ F * 16 := by rw [pow_add, pow_mul']; ring
  have hQ0 : 1 ≤ 2 ^ F := Nat.one_le_two_pow
  have h1w : 1 < 2 ^ E.w := Nat.one_lt_two_pow (by omega)
  have e1 := ev_zsub (E := E) (σ := σ) (a := .r dZ1) (b := .r dR1) (ev_zr rZ1) (ev_zr rR1)
  have s1 := den_asg_eq (E := E) (σ := σ) (x := dD1) (by simp [sf]) e1 (zenc_lt _ _)
  set σ1 := σ.set dD1 (zenc E.w (Z.1 - R.1))
  have e2' := ev_zsub (E := E) (σ := σ1) (a := .r dZ2) (b := .r dR2) (ev_zr (z := Z.2) (by simp [σ1, rZ2]))
    (ev_zr (z := R.2) (by simp [σ1, rR2]))
  have s2 := den_asg_eq (E := E) (σ := σ1) (x := dD2) (by simp [sf]) e2' (zenc_lt _ _)
  set σ2 := σ1.set dD2 (zenc E.w (Z.2 - R.2))
  obtain ⟨c3, s3, hc3⟩ := absC_den E σ2 dB1 dD1 (Z.1 - R.1) (by omega) (by simp [σ2, σ1])
    (by simp [σ2, σ1, rH]) hD1
  set σ3 := σ2.set dB1 |Z.1 - R.1|.toNat
  obtain ⟨c4, s4, hc4'⟩ := absC_den E σ3 dB2 dD2 (Z.2 - R.2) (by omega) (by simp [σ3, σ2])
    (by simp [σ3, σ2, σ1, rH]) hD2
  set σ4 := σ3.set dB2 |Z.2 - R.2|.toNat
  have s5 := den_asg_eq (E := E) (σ := σ4) (x := dO) (e := .k 1) (by simp [sf]) (ev_k (by omega)) (by omega)
  set σ5 := σ4.set dO 1
  set b1 := |Z.1 - R.1|.toNat with hb1d
  set b2 := |Z.2 - R.2|.toNat with hb2d
  have hBT := bigT_iff F (Z - R)
  simp only [Prod.fst_sub, Prod.snd_sub] at hBT
  have hw1 : 2 ^ (E.w - 1) < 2 ^ E.w := Nat.pow_lt_pow_right (by norm_num) (by omega)
  have hb1w : b1 < 2 ^ (E.w - 1) := by
    have : (b1 : ℤ) < 2 ^ (E.w - 1) := by rw [hb1d, Int.toNat_of_nonneg (abs_nonneg _)]; exact hD1
    exact_mod_cast this
  have hb2w : b2 < 2 ^ (E.w - 1) := by
    have : (b2 : ℤ) < 2 ^ (E.w - 1) := by rw [hb2d, Int.toNat_of_nonneg (abs_nonneg _)]; exact hD2
    exact_mod_cast this
  have eB1 : ev E σ5 (.r dB1) = b1 := ev_r' (by simp [σ5, σ4, σ3, hb1d]) (by omega)
  have eB2 : ev E σ5 (.r dB2) = b2 := ev_r' (by simp [σ5, σ4, hb2d]) (by omega)
  obtain ⟨τ, c6, s6, hc6, hτ⟩ := tstC_den E σ5 b1 b2 (2 ^ F) (by simp [σ5, σ4, σ3, hb1d])
    (by simp [σ5, σ4, hb2d]) (by simp [σ5, σ4, σ3, σ2, σ1, rQ]) (by omega) (by omega) (by omega) hQ0
  have hcond : (2 ^ F ≤ b1 ∨ 2 ^ F ≤ b2 ∨ 2 ^ F * 2 ^ F ≤ 4 * (b1 * b1 + b2 * b2)) ↔ bigT F (Z - R) = true := by
    rw [hBT, two_mul, pow_add, ← hb1d, ← hb2d, sq, sq]
    constructor
    · rintro (h | h | h)
      · have := Nat.mul_le_mul h h; omega
      · have := Nat.mul_le_mul h h; omega
      · exact h
    · intro h; exact Or.inr (Or.inr h)
  have hd : den E dcFinC σ = (.ok τ, _) := den_seq s1 (den_seq s2 (den_seq s3 (den_seq s4 (den_seq s5 s6))))
  refine ⟨_, _, hd, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [ecost_bin, ecost_r, ecost_k, cc_one]; omega
  · rcases hτ with ⟨rfl, h⟩ | ⟨rfl, h⟩
    · rw [ite_eq_left_iff.mpr (fun h' => absurd (hcond.1 h) h')]; simp [σ5]
    · rw [ite_eq_right_iff.mpr (fun h' => absurd (hcond.2 h') h)]; simp
  · intro v hv; exact den_frame (E := E) dcFinC σ _ (by rw [hd]) v hv
  · exact den_arr (E := E) dcFinC σ _ (by simp [dcFinC, absC, tstC, tstI, noSto]) (by rw [hd])
  · exact den_pos (E := E) dcFinC σ _ (by simp [dcFinC, absC, tstC, tstI, noRnd]) (by rw [hd])

end

/-! ## The whole rule -/

theorem floor_cast_div (a : ℤ) (d : ℕ) : ⌊(a : ℝ) / (d : ℝ)⌋ = a / (d : ℤ) := by
  rw [Int.floor_div_natCast, Int.floor_intCast]

theorem zR_scl (n P G F : ℕ) (hP : 0 < P) (A : ℤ × ℤ) :
    zR F (scl n P * toC G A) = (A.1 * 2 ^ (n + F) / ((P * 2 ^ G : ℕ) : ℤ),
      A.2 * 2 ^ (n + F) / ((P * 2 ^ G : ℕ) : ℤ)) := by
  have hs : scl n P = (((2 : ℝ) ^ n / P : ℝ) : ℂ) := by simp [scl]
  have hP' : (P : ℝ) ≠ 0 := by exact_mod_cast hP.ne'
  have h1 : (scl n P * toC G A).re * 2 ^ F = ((A.1 * 2 ^ (n + F) : ℤ) : ℝ) / ((P * 2 ^ G : ℕ) : ℝ) := by
    rw [hs, Complex.re_ofReal_mul]; simp only [toC]; push_cast; field_simp; ring
  have h2 : (scl n P * toC G A).im * 2 ^ F = ((A.2 * 2 ^ (n + F) : ℤ) : ℝ) / ((P * 2 ^ G : ℕ) : ℝ) := by
    rw [hs, Complex.im_ofReal_mul]; simp only [toC]; push_cast; field_simp; ring
  simp only [zR, h1, h2, floor_cast_div]

/-- The decision rule on the machine. -/
def dcDecC (aM aU aPhi aRe aIm : ℕ) : Cm :=
  .seq (.asg oN (.r dcN)) (.seq (sortDD aM aU) (.seq prmC (.seq (tabC aRe aIm) (.seq zrC
    (.seq (dcMaskL aU aPhi aRe aIm) dcFinC)))))

theorem dF_mono {m N : ℕ} (h : m ≤ N) : dcF m ≤ dcF N := by
  have : dK m ≤ dK N := by simp only [dK]; have := Nat.log_mono_right (b := 2) (show m + 2 ≤ N + 2 by omega); omega
  simp only [dcF]; omega

theorem rS_bd {P : ℕ} (n F L : ℕ) (hF : 8 ≤ F) (hL : 30 * L ≤ 2 ^ F) (φ : Fin n → ZMod P) :
    ∀ l : List ℕ, |(rS n F L φ l).1| ≤ l.length * 2 ^ (F + 1) ∧ |(rS n F L φ l).2| ≤ l.length * 2 ^ (F + 1)
  | [] => by simp [rS]
  | x :: l => by
    have ih := rS_bd n F L hF hL φ l
    have hb : |(eeA F L P (∑ i ∈ setOf n x, φ i).val).1| ≤ 2 ^ (F + 1) ∧
        |(eeA F L P (∑ i ∈ setOf n x, φ i).val).2| ≤ 2 ^ (F + 1) :=
      expA_bd F hF L ((∑ i ∈ setOf n x, φ i).val * 2 ^ L / P) hL
    simp only [rS, List.map_cons, List.sum_cons, Prod.fst_add, Prod.snd_add, List.length_cons] at ih ⊢
    push_cast
    constructor
    · refine (abs_add_le _ _).trans ?_; linarith [hb.1, ih.1]
    · refine (abs_add_le _ _).trans ?_; linarith [hb.2, ih.2]

section
variable (E : Env)

theorem dcDecC_den (σ : St) (aM aU aPhi aRe aIm n P G : ℕ) [NeZero P] (φ : Fin n → ZMod P) (A : ℤ × ℤ)
    (L : List ℕ) (h1 : aM ≠ aU) (h2 : aPhi ≠ aM) (h3 : aPhi ≠ aU) (h4 : aPhi ≠ aRe) (h5 : aPhi ≠ aIm)
    (h6 : aU ≠ aRe) (h7 : aU ≠ aIm) (h8 : aRe ≠ aIm)
    (hM : ArrL aM L σ) (rN : σ.reg dcN = L.length) (hLn : ∀ x ∈ L, x < 2 ^ n)
    (rn : σ.reg dn = n) (rG : σ.reg dG = G) (r1 : σ.reg dA1 = zenc E.w A.1) (r2 : σ.reg dA2 = zenc E.w A.2)
    (rP : σ.reg fP = P) (rH : σ.reg fH = 2 ^ (E.w - 1))
    (hφ : ∀ i (h : i < n), σ.arr aPhi i = (φ ⟨i, h⟩).val)
    (hA : 1 ≤ E.A) (hw : 2 * dcF L.length + 6 ≤ E.w)
    (hAw : E.A * (4 * L.length + n + dcF L.length + 4) ≤ 2 ^ (E.w - 1))
    (hPw : P * 2 ^ (G + dcF L.length) < 2 ^ (E.w - 2))
    (hZ : (|A.1| + |A.2| + L.length + 1) * 2 ^ (n + dcF L.length + 2) < 2 ^ (E.w - 2)) :
    ∃ τ c, den E (dcDecC aM aU aPhi aRe aIm) σ = (.ok τ, c) ∧
      c ≤ 350 * (L.length * (Nat.log 2 L.length + 1) + 1) + L.length * (26 * n + 103 * dcF L.length + 70) +
        dcF L.length * (33 * dcF L.length + 110) + 400 ∧
      τ.reg dO = (if decR P φ (scl n P * toC G A) (mset n L) then 1 else 0) ∧
      (∀ y, (y < 500 ∨ (615 < y ∧ y < 1500) ∨ 1599 < y) → τ.reg y = σ.reg y) ∧
      (∀ b, b ≠ aM → b ≠ aU → b ≠ aRe → b ≠ aIm → τ.arr b = σ.arr b) ∧ τ.pos = σ.pos := by
  set N := L.length with hNd
  set Fs := dcF N with hFsd
  have hP0 : 0 < P := Nat.pos_of_ne_zero (NeZero.ne P)
  have hw1 : 2 ^ (E.w - 1) < 2 ^ E.w := Nat.pow_lt_pow_right (by norm_num) (by omega)
  have hw2 : 2 ^ (E.w - 2) < 2 ^ (E.w - 1) := Nat.pow_lt_pow_right (by norm_num) (by omega)
  have hFs8 : 8 ≤ Fs := by simp [Fs, dcF]
  -- word bounds in ℕ
  have hX0 : (2 : ℤ) ^ (n + Fs + 2) ≤ (|A.1| + |A.2| + N + 1) * 2 ^ (n + Fs + 2) := by
    have : (1 : ℤ) ≤ |A.1| + |A.2| + N + 1 := by have := abs_nonneg A.1; have := abs_nonneg A.2; omega
    nlinarith [pow_pos (show (0 : ℤ) < 2 by norm_num) (n + Fs + 2)]
  have hX : 2 ^ (n + Fs + 2) < 2 ^ (E.w - 2) := by
    have : (2 : ℤ) ^ (n + Fs + 2) < 2 ^ (E.w - 2) := lt_of_le_of_lt hX0 hZ
    exact_mod_cast this
  have hNw : N < 2 ^ E.w := by
    have : N ≤ E.A * (4 * N + n + Fs + 4) := le_trans (by omega) (Nat.le_mul_of_pos_left _ hA)
    omega
  -- 1. the count
  have d1 := den_asg_eq (E := E) (σ := σ) (x := oN) (e := .r dcN) (by simp [sf]) (ev_r' rN hNw) hNw
  set σ1 := σ.set oN N
  -- 2. sort and drop repeats
  obtain ⟨τ2, c2, s2, hc2, ⟨L', hU2, hoL2, hpw, hmem⟩, hreg2, harr2, hpos2⟩ :=
    sortDD_den (E := E) aM aU L σ1 h1 hA (by omega) (le_trans (Nat.mul_le_mul_left _ (by omega)) hAw)
      (hM.set _ _) (by simp [σ1, hNd])
  set m := L'.length with hmd
  have hnd : L'.Nodup := hpw.imp (fun h => ne_of_lt h)
  have hL'n : ∀ x ∈ L', x < 2 ^ n := fun x hx => hLn x ((hmem x).1 hx)
  have hmN : m ≤ N := by
    have e1 := List.toFinset_card_of_nodup hnd
    have e2 : L'.toFinset ⊆ L.toFinset := fun x hx => by
      rw [List.mem_toFinset] at hx ⊢; exact (hmem x).1 hx
    have := Finset.card_le_card e2
    have := List.toFinset_card_le L
    omega
  set F' := dcF m with hF'd
  set L'' := dL m with hL''d
  have hFF : F' ≤ Fs := dF_mono hmN
  have hLF : L'' ≤ F' := by simp [L'', F', dL, dcF]; omega
  have hF8 : 8 ≤ F' := by simp [F', dcF]
  -- 3. the precision
  obtain ⟨τ3, c3, s3, hc3, rF3, rQ3, rL3, hf3, ha3, hp3⟩ := prmC_den E τ2 m hoL2 (by omega)
  -- 4. the table
  obtain ⟨τ4, c4, s4, hc4, hT4, harr4, hf4, hp4⟩ := tabC_den E τ3 aRe aIm F' L'' h8 (by omega)
    (le_trans (Nat.mul_le_mul_left _ (by omega)) hAw) (by omega) (by omega) rF3 rQ3 rL3
  -- register values up to the table
  have g1 : ∀ y, y ≠ oN → σ1.reg y = σ.reg y := fun y hy => by simp [σ1, hy]
  have hpre : ∀ y, (y < 500 ∨ 615 < y) → y ≠ dJ → y ≠ dcT → y ≠ dC → y ≠ dk → y ≠ dV →
      τ4.reg y = σ.reg y := by
    intro y hy a1 a2 a3 a4 a5
    rw [hf4 y (by intro h; simp [wr, tabC, tabB, halfB, sqrtC, sqrtB] at h; omega),
      hf3 y (by intro h; simp [wr, prmC, logB] at h; omega), hreg2 y (by omega), g1 y (by omega)]
  have rn4 : τ4.reg dn = n := by rw [hpre dn (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), rn]
  have rG4 : τ4.reg dG = G := by rw [hpre dG (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), rG]
  have r14 : τ4.reg dA1 = zenc E.w A.1 := by
    rw [hpre dA1 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), r1]
  have r24 : τ4.reg dA2 = zenc E.w A.2 := by
    rw [hpre dA2 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), r2]
  have rF4 : τ4.reg fF = F' := by rw [hf4 fF (by simp [wr, tabC, tabB, halfB, sqrtC, sqrtB]), rF3]
  have rQ4 : τ4.reg fQ = 2 ^ F' := by rw [hf4 fQ (by simp [wr, tabC, tabB, halfB, sqrtC, sqrtB]), rQ3]
  have rL4 : τ4.reg fL = L'' := by rw [hf4 fL (by simp [wr, tabC, tabB, halfB, sqrtC, sqrtB]), rL3]
  have rP4 : τ4.reg fP = P := by
    rw [hf4 fP (by simp [wr, tabC, tabB, halfB, sqrtC, sqrtB]), hf3 fP (by simp [wr, prmC, logB]),
      hreg2 fP (by omega), g1 fP (by omega), rP]
  have rH4 : τ4.reg fH = 2 ^ (E.w - 1) := by
    rw [hf4 fH (by simp [wr, tabC, tabB, halfB, sqrtC, sqrtB]), hf3 fH (by simp [wr, prmC, logB]),
      hreg2 fH (by omega), g1 fH (by omega), rH]
  have roL4 : τ4.reg oL = m := by
    rw [hf4 oL (by simp [wr, tabC, tabB, halfB, sqrtC, sqrtB]), hf3 oL (by simp [wr, prmC, logB]), hoL2]
  -- 5. the rounded z
  have hFn : (2 : ℤ) ^ (n + F') ≤ 2 ^ (n + Fs + 2) := pow_le_pow_right₀ (by norm_num) (by omega)
  have hF1 : (2 : ℤ) ^ (F' + 1) ≤ 2 ^ (n + Fs + 2) := pow_le_pow_right₀ (by norm_num) (by omega)
  have hXp : (0 : ℤ) < 2 ^ (n + Fs + 2) := by positivity
  have hab1 := abs_nonneg A.1
  have hab2 := abs_nonneg A.2
  have hZe : (|A.1| + |A.2| + N + 1) * (2 : ℤ) ^ (n + Fs + 2) = |A.1| * 2 ^ (n + Fs + 2) +
      |A.2| * 2 ^ (n + Fs + 2) + N * 2 ^ (n + Fs + 2) + 2 ^ (n + Fs + 2) := by ring
  have hq1 : 0 ≤ |A.1| * (2 : ℤ) ^ (n + Fs + 2) := mul_nonneg hab1 hXp.le
  have hq2 : 0 ≤ |A.2| * (2 : ℤ) ^ (n + Fs + 2) := mul_nonneg hab2 hXp.le
  have hq3 : 0 ≤ (N : ℤ) * (2 : ℤ) ^ (n + Fs + 2) := mul_nonneg (Nat.cast_nonneg _) hXp.le
  have hA1 : |A.1| * 2 ^ (n + F') < 2 ^ (E.w - 2) := by
    have := mul_le_mul_of_nonneg_left hFn hab1
    linarith
  have hA2 : |A.2| * 2 ^ (n + F') < 2 ^ (E.w - 2) := by
    have := mul_le_mul_of_nonneg_left hFn hab2
    linarith
  have hPG : P * 2 ^ G < 2 ^ (E.w - 2) :=
    lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) (by omega))) hPw
  have hnF : 2 ^ (n + F') < 2 ^ E.w := by
    have : 2 ^ (n + F') ≤ 2 ^ (n + Fs + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  obtain ⟨τ5, c5, s5, hc5, rZ1, rZ2, hf5, ha5, hp5⟩ := zrC_den E τ4 n F' P G A (by omega) r14 r24 rG4 rn4 rF4
    rP4 rH4 hP0 hPG hA1 hA2 hnF
  have nz : ∀ y ∈ [fF, fQ, fH, fL, fP, dn, oL], y ∉ wr zrC := by simp [wr, zrC, sdivC]
  -- 6. the sum over the masks
  have hφ5 : ∀ i (h : i < n), τ5.arr aPhi i = (φ ⟨i, h⟩).val := by
    intro i h
    rw [ha5, harr4 aPhi h4 h5, ha3, harr2 aPhi h2 h3]; simp [σ1, hφ i h]
  have hU5 : ArrL aU L' τ5 := by
    intro i hi; rw [ha5, harr4 aU h6 h7, ha3]; exact hU2 i hi
  have hx5 : FixH E τ5 F' L'' := ⟨hF8, dL_le m, hLF, by omega, by rw [hf5 _ (nz fF (by simp)), rF4],
    by rw [hf5 _ (nz fQ (by simp)), rQ4], by rw [hf5 _ (nz fH (by simp)), rH4], by rw [hf5 _ (nz fL (by simp)), rL4]⟩
  have hPL : P * 2 ^ L'' < 2 ^ E.w := by
    have : P * 2 ^ L'' ≤ P * 2 ^ (G + Fs) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) (by omega))
    omega
  have hP2 : 2 * P < 2 ^ E.w := by
    have : P * 2 ≤ P * 2 ^ (G + Fs) := Nat.mul_le_mul_left _ (by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ (G + Fs) := Nat.pow_le_pow_right (by norm_num) (by omega))
    omega
  have hnw : 2 ^ n < 2 ^ E.w := by
    have : 2 ^ n ≤ 2 ^ (n + Fs + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  obtain ⟨τ6, c6, s6, hc6, rR1, rR2, hf6, ha6, hp6⟩ := dcMaskL_den E τ5 aU aPhi aRe aIm n F' L'' P φ L' hx5
    (hT4.of_arr ha5) (le_trans (Nat.mul_le_mul_left _ (by omega)) hAw) (by rw [hf5 _ (nz fP (by simp)), rP4])
    hPL hP2 (by rw [hf5 _ (nz dn (by simp)), rn4]) hφ5 hA (le_trans (Nat.mul_le_mul_left _ (by omega)) hAw)
    hU5 (by rw [hf5 _ (nz oL (by simp)), roL4]) (le_trans (Nat.mul_le_mul_left _ (by omega)) hAw)
    (fun x hx => lt_trans (hL'n x hx) hnw)
  have nm : ∀ y ∈ [fQ, fH, dZ1, dZ2], y ∉ wr (dcMaskL aU aPhi aRe aIm) := by
    simp [wr, dcMaskL, maskB, dcSumC, dcSumB, eeC, expC, expB, cmulC, sdivC]
  -- 7. the test
  set Z : ℤ × ℤ := (A.1 * 2 ^ (n + F') / ((P * 2 ^ G : ℕ) : ℤ), A.2 * 2 ^ (n + F') / ((P * 2 ^ G : ℕ) : ℤ))
    with hZd
  set Rr := rS n F' L'' φ L' with hRd
  have hRb := rS_bd n F' L'' hF8 (dL_le m) φ L'
  rw [← hRd] at hRb
  have hmN' : (m : ℤ) ≤ N := by exact_mod_cast hmN
  have hRb1 : |Rr.1| ≤ N * 2 ^ (n + Fs + 2) := by
    refine hRb.1.trans ?_
    exact mul_le_mul hmN' hF1 (pow_nonneg (by norm_num) _) (Nat.cast_nonneg _)
  have hRb2 : |Rr.2| ≤ N * 2 ^ (n + Fs + 2) := by
    refine hRb.2.trans ?_
    exact mul_le_mul hmN' hF1 (pow_nonneg (by norm_num) _) (Nat.cast_nonneg _)
  have hZb1 : |Z.1| ≤ |A.1| * 2 ^ (n + Fs + 2) := by
    refine (Int.abs_ediv_le_abs _ _).trans ?_
    rw [abs_mul, abs_of_pos (pow_pos (by norm_num : (0 : ℤ) < 2) (n + F'))]
    exact mul_le_mul_of_nonneg_left hFn hab1
  have hZb2 : |Z.2| ≤ |A.2| * 2 ^ (n + Fs + 2) := by
    refine (Int.abs_ediv_le_abs _ _).trans ?_
    rw [abs_mul, abs_of_pos (pow_pos (by norm_num : (0 : ℤ) < 2) (n + F'))]
    exact mul_le_mul_of_nonneg_left hFn hab2
  have hw2' : (2 : ℤ) ^ (E.w - 2) < 2 ^ (E.w - 1) := by exact_mod_cast hw2
  have hD1 : |Z.1 - Rr.1| < 2 ^ (E.w - 1) := by
    have := abs_sub Z.1 Rr.1
    linarith
  have hD2 : |Z.2 - Rr.2| < 2 ^ (E.w - 1) := by
    have := abs_sub Z.2 Rr.2
    linarith
  obtain ⟨τ7, c7, s7, hc7, hO, hf7, ha7, hp7⟩ := dcFinC_den E τ6 F' Z Rr (by omega)
    (by rw [hf6 _ (nm dZ1 (by simp)), rZ1]) (by rw [hf6 _ (nm dZ2 (by simp)), rZ2]) rR1 rR2
    (by rw [hf6 _ (nm fH (by simp)), hf5 _ (nz fH (by simp)), rH4])
    (by rw [hf6 _ (nm fQ (by simp)), hf5 _ (nz fQ (by simp)), rQ4]) hD1 hD2
  have hd : den E (dcDecC aM aU aPhi aRe aIm) σ = (.ok τ7, _) :=
    den_seq d1 (den_seq s2 (den_seq s3 (den_seq s4 (den_seq s5 (den_seq s6 s7)))))
  -- the value
  have hmb : ∀ x ∈ L', x < 2 ^ n := hL'n
  have key : decR P φ (scl n P * toC G A) (mset n L) = bigT F' (Z - Rr) := by
    rw [decR, ← mset_congr n hmem, mset_card n L' hnd hmb, sR, mset_sum n L' hnd hmb, zR_scl n P G _ hP0 A]
    rfl
  refine ⟨τ7, _, hd, ?_, by rw [key, hO], ?_, ?_, ?_⟩
  · have e1 : L'' * (33 * F' + 110) ≤ Fs * (33 * Fs + 110) := Nat.mul_le_mul (by omega) (by omega)
    have e2 : m * (26 * n + 103 * L'' + 53) ≤ N * (26 * n + 103 * Fs + 53) := Nat.mul_le_mul hmN (by omega)
    have e3 : N * (26 * n + 103 * Fs + 70) = N * (26 * n + 103 * Fs + 53) + 17 * N := by ring
    rw [← hNd] at hc2
    rw [← hmd] at hc6
    simp only [ecost_r]
    omega
  · intro y hy
    rw [hf7 y (by intro h; simp [wr, dcFinC, absC, tstC, tstI] at h; omega),
      hf6 y (by intro h; simp [wr, dcMaskL, maskB, dcSumC, dcSumB, eeC, expC, expB, cmulC, sdivC] at h; omega),
      hf5 y (by intro h; simp [wr, zrC, sdivC] at h; omega)]
    exact hpre y (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  · intro b b1 b2 b3 b4
    rw [ha7, ha6, ha5, harr4 b b3 b4, ha3, harr2 b b1 b2]; rfl
  · rw [hp7, hp6, hp5, hp4, hp3, hpos2]; rfl

/-- One target's verdict: the yes-bit in `yR`, then the rule on the found sets. -/
def verC (yR aM aU aPhi aRe aIm : ℕ) : Cm :=
  .seq (dcDecC aM aU aPhi aRe aIm) (.ite (.k 0) (.r yR) (.asg dO (.k 1)) .skip)

theorem verC_den (σ : St) (yR aM aU aPhi aRe aIm n P G : ℕ) [NeZero P] (φ : Fin n → ZMod P) (A : ℤ × ℤ)
    (L : List ℕ) (rs : List (ℕ × TOut n)) (h1 : aM ≠ aU) (h2 : aPhi ≠ aM) (h3 : aPhi ≠ aU) (h4 : aPhi ≠ aRe)
    (h5 : aPhi ≠ aIm) (h6 : aU ≠ aRe) (h7 : aU ≠ aIm) (h8 : aRe ≠ aIm)
    (hyR : yR < 500 ∨ (615 < yR ∧ yR < 1500) ∨ 1599 < yR)
    (rY : σ.reg yR = if rs.any (fun r => r.2.isYes) then 1 else 0) (hfd : mset n L = foundU rs)
    (hM : ArrL aM L σ) (rN : σ.reg dcN = L.length) (hLn : ∀ x ∈ L, x < 2 ^ n)
    (rn : σ.reg dn = n) (rG : σ.reg dG = G) (r1 : σ.reg dA1 = zenc E.w A.1) (r2 : σ.reg dA2 = zenc E.w A.2)
    (rP : σ.reg fP = P) (rH : σ.reg fH = 2 ^ (E.w - 1))
    (hφ : ∀ i (h : i < n), σ.arr aPhi i = (φ ⟨i, h⟩).val)
    (hA : 1 ≤ E.A) (hw : 2 * dcF L.length + 6 ≤ E.w)
    (hAw : E.A * (4 * L.length + n + dcF L.length + 4) ≤ 2 ^ (E.w - 1))
    (hPw : P * 2 ^ (G + dcF L.length) < 2 ^ (E.w - 2))
    (hZ : (|A.1| + |A.2| + L.length + 1) * 2 ^ (n + dcF L.length + 2) < 2 ^ (E.w - 2)) :
    ∃ τ c, den E (verC yR aM aU aPhi aRe aIm) σ = (.ok τ, c) ∧
      c ≤ 350 * (L.length * (Nat.log 2 L.length + 1) + 1) + L.length * (26 * n + 103 * dcF L.length + 70) +
        dcF L.length * (33 * dcF L.length + 110) + 410 ∧
      τ.reg dO = (if tVerdict (decR P) rs φ (scl n P * toC G A) then 1 else 0) ∧
      (∀ y, (y < 500 ∨ (615 < y ∧ y < 1500) ∨ 1599 < y) → τ.reg y = σ.reg y) ∧
      (∀ b, b ≠ aM → b ≠ aU → b ≠ aRe → b ≠ aIm → τ.arr b = σ.arr b) ∧ τ.pos = σ.pos := by
  obtain ⟨τ, c, hd, hc, hO, hf, ha, hp⟩ := dcDecC_den E σ aM aU aPhi aRe aIm n P G φ A L h1 h2 h3 h4 h5 h6 h7 h8
    hM rN hLn rn rG r1 r2 rP rH hφ hA hw hAw hPw hZ
  have h2w : 2 ≤ 2 ^ E.w := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ E.w := Nat.pow_le_pow_right (by norm_num) (by omega)
  have rY' : τ.reg yR = if rs.any (fun r => r.2.isYes) then 1 else 0 := by rw [hf yR hyR, rY]
  have eY : ev E τ (.r yR) = if rs.any (fun r => r.2.isYes) then 1 else 0 :=
    ev_r' rY' (by split_ifs <;> omega)
  have e0 : ev E τ (.k 0) = 0 := ev_k (by omega)
  rw [hfd] at hO
  by_cases hy : rs.any (fun r => r.2.isYes) = true
  · rw [if_pos hy] at eY
    have t := den_ite_lt (E := E) (σ := τ) (a := .k 0) (b := .r yR) (s := .asg dO (.k 1)) (t := .skip)
      (by simp [sf]) (by simp [sf]) e0 eY (by norm_num)
    rw [den_asg_eq (E := E) (σ := τ) (x := dO) (e := .k 1) (by simp [sf]) (ev_k (by omega)) (by omega)] at t
    refine ⟨_, _, den_seq hd t, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [ecost_k, ecost_r, cc_zero, cc_one]; omega
    · simp [tVerdict, hy]
    · intro y hy'; have : y ≠ dO := by omega
      simp [this, hf y hy']
    · intro b b1 b2 b3 b4; simp [ha b b1 b2 b3 b4]
    · simp [hp]
  · rw [if_neg hy] at eY
    have t := den_ite_ge (E := E) (σ := τ) (a := .k 0) (b := .r yR) (s := .asg dO (.k 1)) (t := .skip)
      (by simp [sf]) (by simp [sf]) e0 eY (by norm_num)
    refine ⟨_, _, den_seq hd t, ?_, ?_, hf, ha, hp⟩
    · simp only [ecost_k, ecost_r, cc_zero, den]; omega
    · simp only [Bool.not_eq_true] at hy
      simp [tVerdict, hy, hO]

end

end SS.Fast.Impl.HL

import Submission.Fast.HL.AlMathTrial
import Submission.Fast.HL.Fold
import Submission.Fast.HL.Int

/-!
# The signed weights of a mask on the machine

`wtC aB aC`: with the mask `x` in `awX`, the flip mask in `awF`, the block mask in `awM` and `n` in `awN`, and
arrays `aB[j] = zenc (b j)`, `aC[j] = zenc (c j)`, computes `awB = zenc (Σ_{j ∈ x} ±b j)`,
`awC = zenc (Σ_{j ∈ x} ±c j)` (sign `-` on the flip mask) and `awK = #(x ∩ block)`.  Registers 1300–1307.
-/

open Finset

namespace SS.Fast

theorem bit_and_one (x i : ℕ) : (x >>> i) &&& 1 = if x.testBit i then 1 else 0 := by
  rw [Nat.and_one_is_mod, Nat.testBit, Nat.one_and_eq_mod_two]
  split_ifs with h <;> simp_all

/-- A function on `Fin n`, extended by `0`. -/
def extF {n : ℕ} (f : Fin n → ℤ) (j : ℕ) : ℤ := if h : j < n then f ⟨j, h⟩ else 0

/-- A sign flip given by a mask. -/
def sgnN (Fm : ℕ) (g : ℕ → ℤ) (j : ℕ) : ℤ := if Fm.testBit j then -g j else g j

/-- The signed weight of the bits of `x` below `i`. -/
def wR (g : ℕ → ℤ) (Fm x i : ℕ) : ℤ := ∑ j ∈ range i, if x.testBit j then sgnN Fm g j else 0

/-- The number of common bits of `x` and `Mm` below `i`. -/
def cR (Mm x i : ℕ) : ℕ := ((range i).filter fun j => x.testBit j = true ∧ Mm.testBit j = true).card

theorem wR_succ (g : ℕ → ℤ) (Fm x i : ℕ) :
    wR g Fm x (i + 1) = wR g Fm x i + if x.testBit i then sgnN Fm g i else 0 := by
  unfold wR; rw [sum_range_succ]

theorem cR_succ (Mm x i : ℕ) :
    cR Mm x (i + 1) = cR Mm x i + if x.testBit i = true ∧ Mm.testBit i = true then 1 else 0 := by
  unfold cR; rw [card_filter, card_filter, sum_range_succ]

theorem wR_eq {n : ℕ} (f : Fin n → ℤ) (F : Finset (Fin n)) (x : ℕ) :
    wR (extF f) (finsetToMask F) x n = wM F f x := by
  unfold wR wM
  rw [← Fin.sum_univ_eq_sum_range (fun j => if x.testBit j then sgnN (finsetToMask F) (extF f) j else 0) n,
    ← sum_filter]
  refine sum_congr (by ext i; simp [mem_maskToFinset]) fun i _ => ?_
  have e : (finsetToMask F).testBit i = true ↔ i ∈ F := by
    rw [← mem_maskToFinset, maskToFinset_finsetToMask]
  unfold sgnN sgn extF
  simp only [i.isLt, dif_pos]
  by_cases h : i ∈ F
  · rw [if_pos (e.mpr h), if_pos h]
  · rw [if_neg (by rwa [e]), if_neg h]

theorem cR_eq {n : ℕ} (M : Finset (Fin n)) (x : ℕ) : cR (finsetToMask M) x n = (maskToFinset n x ∩ M).card := by
  unfold cR
  have e : ∀ i : Fin n, (finsetToMask M).testBit i = true ↔ i ∈ M := by
    intro i; rw [← mem_maskToFinset, maskToFinset_finsetToMask]
  rw [← card_map Fin.valEmbedding]
  congr 1
  ext j
  simp only [mem_filter, mem_range, mem_map, mem_inter, mem_maskToFinset, Fin.valEmbedding_apply]
  constructor
  · rintro ⟨hj, h1, h2⟩
    exact ⟨⟨j, hj⟩, ⟨h1, (e ⟨j, hj⟩).mp h2⟩, rfl⟩
  · rintro ⟨i, ⟨h1, h2⟩, rfl⟩
    exact ⟨i.isLt, h1, (e i).mpr h2⟩

theorem cR_le (Mm x i : ℕ) : cR Mm x i ≤ i := by
  unfold cR; exact (card_filter_le _ _).trans (by simp)

end SS.Fast

namespace SS.Fast.Impl.HL

open SS.Fast

scoped notation "awX" => (1300 : ℕ)
scoped notation "awF" => (1301 : ℕ)
scoped notation "awI" => (1302 : ℕ)
scoped notation "awN" => (1303 : ℕ)
scoped notation "awB" => (1304 : ℕ)
scoped notation "awC" => (1305 : ℕ)
scoped notation "awM" => (1306 : ℕ)
scoped notation "awK" => (1307 : ℕ)

/-- Bit `b` of `a`, as `0` or `1`. -/
def bitE (a b : Ex) : Ex := .bin .and (.bin .shr a b) (.k 1)

def wtFlip (aB aC : ℕ) : Cm :=
  .ite (.k 0) (bitE (.r awF) (.r awI))
    (.seq (.asg awB (.bin .sub (.r awB) (.ld aB (.r awI)))) (.asg awC (.bin .sub (.r awC) (.ld aC (.r awI)))))
    (.seq (.asg awB (.bin .add (.r awB) (.ld aB (.r awI)))) (.asg awC (.bin .add (.r awC) (.ld aC (.r awI)))))

def wtCnt : Cm := .ite (.k 0) (bitE (.r awM) (.r awI)) (.asg awK (.bin .add (.r awK) (.k 1))) .skip

def wtBody (aB aC : ℕ) : Cm := .ite (.k 0) (bitE (.r awX) (.r awI)) (.seq (wtFlip aB aC) wtCnt) .skip

def wtC (aB aC : ℕ) : Cm :=
  .seq (.asg awB (.k 0)) (.seq (.asg awC (.k 0)) (.seq (.asg awK (.k 0)) (.rep awI awN (wtBody aB aC))))

section
variable {E : Env}

theorem ev_bitE (σ : St) (a b : ℕ) (ha : σ.reg a < 2 ^ E.w) (hb : σ.reg b < 2 ^ E.w) (hw : 1 ≤ E.w) :
    ev E σ (bitE (.r a) (.r b)) = if (σ.reg a).testBit (σ.reg b) then 1 else 0 := by
  have m1 : 1 % 2 ^ E.w = 1 := Nat.mod_eq_of_lt (Nat.one_lt_two_pow (by omega))
  simp only [bitE, ev, opv, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb, m1, bit_and_one]

theorem al_fst {s : Cm} {σ τ : St} (h : (den E s σ).1 = .ok τ) : den E s σ = (.ok τ, (den E s σ).2) := by
  rw [← h]

/-- The weight loop's state after `i` passes. -/
def WInv (gb gc : ℕ → ℤ) (Fm Mm x : ℕ) (σ : St) (i : ℕ) (τ : St) : Prop :=
  τ.reg awB = zenc E.w (wR gb Fm x i) ∧ τ.reg awC = zenc E.w (wR gc Fm x i) ∧ τ.reg awK = cR Mm x i ∧
    (∀ y, y ≠ awB → y ≠ awC → y ≠ awK → y ≠ awI → τ.reg y = σ.reg y) ∧ τ.arr = σ.arr ∧ τ.pos = σ.pos

theorem wt_step (aB aC : ℕ) (gb gc : ℕ → ℤ) (Fm Mm x N : ℕ) (σ : St) (hw : 1 ≤ E.w)
    (hX : σ.reg awX = x) (hx : x < 2 ^ E.w) (hF : σ.reg awF = Fm) (hFw : Fm < 2 ^ E.w)
    (hM : σ.reg awM = Mm) (hMw : Mm < 2 ^ E.w) (hNw : N < 2 ^ E.w) (hA : E.A * (N + 1) ≤ 2 ^ (E.w - 1))
    (hB : ∀ j < N, σ.arr aB j = zenc E.w (gb j)) (hC : ∀ j < N, σ.arr aC j = zenc E.w (gc j))
    (i : ℕ) (hi : i < N) (τ : St) (hI : WInv (E := E) gb gc Fm Mm x σ i τ) :
    ∃ τ' c1, den E (wtBody aB aC) (τ.set awI i) = (.ok τ', c1) ∧ c1 ≤ 60 ∧ WInv (E := E) gb gc Fm Mm x σ (i + 1) τ' := by
  obtain ⟨hB0, hC0, hK0, hreg, harr, hpos⟩ := hI
  have hiw : i < 2 ^ E.w := by omega
  have hiA : E.A * (i + 1) ≤ 2 ^ (E.w - 1) := le_trans (Nat.mul_le_mul_left _ (by omega)) hA
  set τ1 := τ.set awI i with hτ1
  have r1 : τ1.reg awX = x := by simp [τ1, hreg awX (by decide) (by decide) (by decide) (by decide), hX]
  have r2 : τ1.reg awF = Fm := by simp [τ1, hreg awF (by decide) (by decide) (by decide) (by decide), hF]
  have r3 : τ1.reg awM = Mm := by simp [τ1, hreg awM (by decide) (by decide) (by decide) (by decide), hM]
  have r4 : τ1.reg awI = i := by simp [τ1]
  have r5 : τ1.reg awB = zenc E.w (wR gb Fm x i) := by simp [τ1, hB0]
  have r6 : τ1.reg awC = zenc E.w (wR gc Fm x i) := by simp [τ1, hC0]
  have r7 : τ1.reg awK = cR Mm x i := by simp [τ1, hK0]
  have a1 : τ1.arr aB i = zenc E.w (gb i) := by simp [τ1, harr, hB i hi]
  have a2 : τ1.arr aC i = zenc E.w (gc i) := by simp [τ1, harr, hC i hi]
  have bx := ev_bitE (E := E) τ1 awX awI (by rw [r1]; exact hx) (by rw [r4]; exact hiw) hw
  have bF := ev_bitE (E := E) τ1 awF awI (by rw [r2]; exact hFw) (by rw [r4]; exact hiw) hw
  have bM := ev_bitE (E := E) τ1 awM awI (by rw [r3]; exact hMw) (by rw [r4]; exact hiw) hw
  rw [r1, r4] at bx; rw [r2, r4] at bF; rw [r3, r4] at bM
  have zB := zenc_lt E.w (wR gb Fm x i)
  have zC := zenc_lt E.w (wR gc Fm x i)
  have hKw : cR Mm x i + 1 < 2 ^ E.w := by have := cR_le Mm x i; omega
  have m1 : 1 % 2 ^ E.w = 1 := Nat.mod_eq_of_lt (Nat.one_lt_two_pow (by omega))
  have sfi : sf E τ1 (.ld aB (.r awI)) = true ∧ sf E τ1 (.ld aC (.r awI)) = true := by
    simp [sf, ev, r4, Nat.mod_eq_of_lt hiw, hiA]
  have evB : ∀ o, ev E τ1 (.bin o (.r awB) (.ld aB (.r awI))) = opv E.w o (zenc E.w (wR gb Fm x i)) (zenc E.w (gb i)) := by
    intro o; simp [ev, r4, r5, Nat.mod_eq_of_lt hiw, Nat.mod_eq_of_lt zB, a1]
  have evC : ∀ o, ev E τ1 (.bin o (.r awC) (.ld aC (.r awI))) = opv E.w o (zenc E.w (wR gc Fm x i)) (zenc E.w (gc i)) := by
    intro o; simp [ev, r4, r6, Nat.mod_eq_of_lt hiw, Nat.mod_eq_of_lt zC, a2]
  -- the flip part
  have hflip : ∃ c2, den E (wtFlip aB aC) τ1 =
      (.ok ((τ1.set awB (zenc E.w (wR gb Fm x i + sgnN Fm gb i))).set awC (zenc E.w (wR gc Fm x i + sgnN Fm gc i))),
        c2) ∧ c2 ≤ 30 := by
    by_cases hf : Fm.testBit i = true
    · have e1 : sgnN Fm gb i = -gb i := by simp [sgnN, hf]
      have e2 : sgnN Fm gc i = -gc i := by simp [sgnN, hf]
      have z1 := zenc_sub E.w (wR gb Fm x i) (gb i)
      have z2 := zenc_sub E.w (wR gc Fm x i) (gc i)
      have q1 : (den E (wtFlip aB aC) τ1).1 = .ok ((τ1.set awB (zenc E.w (wR gb Fm x i + sgnN Fm gb i))).set awC
          (zenc E.w (wR gc Fm x i + sgnN Fm gc i))) := by
        simp only [wtFlip, den, bF, hf]
        simp [bitE, sf, sfi.1, sfi.2, ev, evB, evC, z1, z2, e1, e2, sub_eq_add_neg, Nat.mod_eq_of_lt (zenc_lt _ _), r4,
          Nat.mod_eq_of_lt hiw, hiA, r5, r6, a1, a2]
      have q2 : (den E (wtFlip aB aC) τ1).2 ≤ 30 := by
        simp only [wtFlip, den, bF, hf]
        simp [bitE, sf, sfi.1, sfi.2, ev, evB, evC, z1, z2, e1, e2, sub_eq_add_neg, Nat.mod_eq_of_lt (zenc_lt _ _), r4,
          Nat.mod_eq_of_lt hiw, hiA, r5, r6, a1, a2]
      exact ⟨_, by rw [← q1], q2⟩
    · have e1 : sgnN Fm gb i = gb i := by simp [sgnN, hf]
      have e2 : sgnN Fm gc i = gc i := by simp [sgnN, hf]
      have z1 := zenc_add E.w (wR gb Fm x i) (gb i)
      have z2 := zenc_add E.w (wR gc Fm x i) (gc i)
      have q1 : (den E (wtFlip aB aC) τ1).1 = .ok ((τ1.set awB (zenc E.w (wR gb Fm x i + sgnN Fm gb i))).set awC
          (zenc E.w (wR gc Fm x i + sgnN Fm gc i))) := by
        simp only [wtFlip, den, bF, hf]
        simp [bitE, sf, sfi.1, sfi.2, ev, evB, evC, z1, z2, e1, e2, Nat.mod_eq_of_lt (zenc_lt _ _), r4,
          Nat.mod_eq_of_lt hiw, hiA, r5, r6, a1, a2]
      have q2 : (den E (wtFlip aB aC) τ1).2 ≤ 30 := by
        simp only [wtFlip, den, bF, hf]
        simp [bitE, sf, sfi.1, sfi.2, ev, evB, evC, z1, z2, e1, e2, Nat.mod_eq_of_lt (zenc_lt _ _), r4,
          Nat.mod_eq_of_lt hiw, hiA, r5, r6, a1, a2]
      exact ⟨_, by rw [← q1], q2⟩
  obtain ⟨c2, hd2, hc2⟩ := hflip
  by_cases hxb : x.testBit i = true
  · set τ2 := (τ1.set awB (zenc E.w (wR gb Fm x i + sgnN Fm gb i))).set awC (zenc E.w (wR gc Fm x i + sgnN Fm gc i))
    have s3 : τ2.reg awM = Mm := by simp [τ2, r3]
    have s4 : τ2.reg awI = i := by simp [τ2, r4]
    have s7 : τ2.reg awK = cR Mm x i := by simp [τ2, r7]
    have bM2 := ev_bitE (E := E) τ2 awM awI (by rw [s3]; exact hMw) (by rw [s4]; exact hiw) hw
    rw [s3, s4] at bM2
    have hK : ∃ c3, den E wtCnt τ2 =
        (.ok (τ2.set awK (cR Mm x (i + 1))), c3) ∧ c3 ≤ 20 := by
      by_cases hm : Mm.testBit i = true
      · have e : cR Mm x (i + 1) = cR Mm x i + 1 := by rw [cR_succ, if_pos ⟨hxb, hm⟩]
        have q1 : (den E wtCnt τ2).1 =
            .ok (τ2.set awK (cR Mm x (i + 1))) := by
          simp only [wtCnt, den, bM2, hm]
          simp [bitE, sf, ev, opv, s7, e, m1, Nat.mod_eq_of_lt hKw, Nat.mod_eq_of_lt (by omega : cR Mm x i < 2 ^ E.w)]
        have q2 : (den E wtCnt τ2).2 ≤ 20 := by
          simp only [wtCnt, den, bM2, hm]
          simp [bitE, sf, ev, opv, s7, e, m1, Nat.mod_eq_of_lt hKw, Nat.mod_eq_of_lt (by omega : cR Mm x i < 2 ^ E.w)]
        exact ⟨_, by rw [← q1], q2⟩
      · have e : cR Mm x (i + 1) = cR Mm x i := by rw [cR_succ, if_neg (by tauto)]; rfl
        have q1 : (den E wtCnt τ2).1 =
            .ok (τ2.set awK (cR Mm x (i + 1))) := by
          rw [e, ← s7]
          simp only [wtCnt, den, bM2, hm]
          simp [bitE, sf, ev]
          cases τ2; simp only [St.set]; congr 1; funext y; split_ifs with h <;> simp [h]
        have q2 : (den E wtCnt τ2).2 ≤ 20 := by
          simp only [wtCnt, den, bM2, hm]
          simp [bitE, sf, ev]
        exact ⟨_, by rw [← q1], q2⟩
    obtain ⟨c3, hd3, hc3⟩ := hK
    have sfx : sf E τ1 (bitE (.r awX) (.r awI)) = true := by simp [bitE, sf]
    have hbody : (den E (wtBody aB aC) τ1).1 = .ok (τ2.set awK (cR Mm x (i + 1))) := by
      simp only [wtBody, den, bx, hxb, sfx, sf, Bool.and_self, if_true, ev, Nat.zero_mod, Nat.lt_irrefl,
        Nat.zero_lt_one, hd2, hd3]
    have hcost : (den E (wtBody aB aC) τ1).2 ≤ 60 := by
      simp only [wtBody, den, bx, hxb, sfx, sf, Bool.and_self, if_true, ev, Nat.zero_mod, Nat.lt_irrefl,
        Nat.zero_lt_one, hd2, hd3]
      simp [bitE]; omega
    refine ⟨_, _, al_fst hbody, hcost, ?_⟩
    refine ⟨by simp [τ2, wR_succ, hxb], by simp [τ2, wR_succ, hxb], by simp, ?_, by simp [τ2, τ1, harr],
      by simp [τ2, τ1, hpos]⟩
    intro y h1 h2 h3 h4; simp [τ2, τ1, h1, h2, h3, h4]; exact hreg y h1 h2 h3 h4
  · have hbody : (den E (wtBody aB aC) τ1).1 = .ok τ1 := by
      simp only [wtBody, den, bx, hxb]; simp [bitE, sf]
    have hcost : (den E (wtBody aB aC) τ1).2 ≤ 60 := by
      simp only [wtBody, den, bx, hxb]; simp [bitE, sf]
    refine ⟨_, _, al_fst hbody, hcost, ?_⟩
    have e1 : cR Mm x (i + 1) = cR Mm x i := by rw [cR_succ, if_neg (by tauto)]; rfl
    refine ⟨by rw [r5, wR_succ, if_neg hxb, add_zero], by rw [r6, wR_succ, if_neg hxb, add_zero],
      by rw [r7, e1], ?_, by simp [τ1, harr], by simp [τ1, hpos]⟩
    intro y h1 h2 h3 h4; simp [τ1, h4]; exact hreg y h1 h2 h3 h4

theorem wtC_den (aB aC : ℕ) (gb gc : ℕ → ℤ) (Fm Mm x N : ℕ) (σ : St) (hw : 1 ≤ E.w)
    (hX : σ.reg awX = x) (hx : x < 2 ^ E.w) (hF : σ.reg awF = Fm) (hFw : Fm < 2 ^ E.w)
    (hM : σ.reg awM = Mm) (hMw : Mm < 2 ^ E.w) (hN : σ.reg awN = N) (hNw : N < 2 ^ E.w)
    (hA : E.A * (N + 1) ≤ 2 ^ (E.w - 1))
    (hB : ∀ j < N, σ.arr aB j = zenc E.w (gb j)) (hC : ∀ j < N, σ.arr aC j = zenc E.w (gc j)) :
    ∃ τ c, den E (wtC aB aC) σ = (.ok τ, c) ∧ c ≤ 63 * N + 10 ∧
      τ.reg awB = zenc E.w (wR gb Fm x N) ∧ τ.reg awC = zenc E.w (wR gc Fm x N) ∧ τ.reg awK = cR Mm x N ∧
      (∀ y, y ≠ awB → y ≠ awC → y ≠ awK → y ≠ awI → τ.reg y = σ.reg y) ∧ τ.arr = σ.arr ∧ τ.pos = σ.pos := by
  have h0 : 0 % 2 ^ E.w % 2 ^ E.w = 0 := by simp
  set σ0 := ((σ.set awB 0).set awC 0).set awK 0 with hσ0
  have hd1 : den E (.asg awB (.k 0)) σ = (.ok (σ.set awB 0), 2) := by simp [den, ev, sf]
  have hd2 : den E (.asg awC (.k 0)) (σ.set awB 0) = (.ok ((σ.set awB 0).set awC 0), 2) := by simp [den, ev, sf]
  have hd3 : den E (.asg awK (.k 0)) ((σ.set awB 0).set awC 0) = (.ok σ0, 2) := by simp [den, ev, sf, σ0]
  have hN0 : σ0.reg awN = N := by simp [σ0, hN]
  have zz : zenc E.w 0 = 0 := by simp [zenc]
  obtain ⟨τ, c', hr, hc, hI⟩ := rep_inv (E := E) (s := wtBody aB aC) (c := awI) (n := awN) (σ := σ0)
    (by rw [hN0]; exact hNw) 60 (WInv (E := E) gb gc Fm Mm x σ)
    ⟨by simp [σ0, wR, zz], by simp [σ0, wR, zz], by simp [σ0, cR], by intro y h1 h2 h3 _; simp [σ0, h1, h2, h3],
      by simp [σ0], by simp [σ0]⟩
    (fun i hi τ hI => wt_step aB aC gb gc Fm Mm x N σ hw hX hx hF hFw hM hMw hNw hA hB hC i (by rw [hN0] at hi; exact hi) τ hI)
  rw [hN0] at hr hc hI
  obtain ⟨h1, h2, h3, hreg, harr, hpos⟩ := hI
  refine ⟨τ.set awI N, 2 + (2 + (2 + c')), ?_, by omega, by simp [h1], by simp [h2], by simp [h3], ?_, by simp [harr],
    by simp [hpos]⟩
  · rw [wtC, den_seq_ok hd1, den_seq_ok hd2, den_seq_ok hd3, hr]
  · intro y y1 y2 y3 y4; simp [y4]; exact hreg y y1 y2 y3 y4

end

end SS.Fast.Impl.HL

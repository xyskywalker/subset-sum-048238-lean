import Submission.Fast.HL.Sqrt
import Submission.Fast.Det.Jc

/-!
# Fixed-point arithmetic on the machine

Registers 510–599. Inputs set by the caller: `fF = F`, `fQ = 2^F`, `fH = 2^(w-1)`, `fL = L`, `fP = P`.
* `tabC`: the table `tabE F m` (m ≤ L + 1) in two arrays (`tabC_den`), using the half-angle step `halfB` on
  natural numbers (`hvN`, `hv_eq`).
* `cmulC`: fixed-point product of signed words.
* `expC`: `expA F L y`; `eeC`: `eeA F L P x`.
* `jcC`: `jcA F L P ρ k l` with the list in two arrays.
-/

open SS.Fast.Det

namespace SS.Fast.Impl.HL

/-! ## Half angles on natural numbers -/

/-- `hv` on natural numbers. -/
def hvN (F : ℕ) : ℕ → ℕ × ℕ
  | 0 => (0, 2 ^ F)
  | j + 1 =>
    let c := Nat.sqrt ((2 ^ F + (hvN F j).1) * 2 ^ (F - 1))
    (c, (hvN F j).2 * 2 ^ (F - 1) / c)

theorem hvN_bd (F : ℕ) (hF : 1 ≤ F) : ∀ j, (hvN F j).1 ≤ 2 ^ F ∧ (hvN F j).2 ≤ 2 ^ F
  | 0 => by simp [hvN]
  | j + 1 => by
    obtain ⟨h1, h2⟩ := hvN_bd F hF j
    have e : 2 ^ F = 2 * 2 ^ (F - 1) := by rw [← pow_succ']; congr 1; omega
    set a := (hvN F j).1
    set b := (hvN F j).2
    set p := 2 ^ (F - 1)
    have hp : 0 < p := by positivity
    have hlo : p ≤ Nat.sqrt ((2 ^ F + a) * p) := by
      rw [Nat.le_sqrt]; exact Nat.mul_le_mul_right _ (by omega)
    have hhi : Nat.sqrt ((2 ^ F + a) * p) ≤ 2 ^ F := by
      calc Nat.sqrt ((2 ^ F + a) * p) ≤ Nat.sqrt (2 ^ F * 2 ^ F) := Nat.sqrt_le_sqrt (by
            calc (2 ^ F + a) * p ≤ (2 * 2 ^ F) * p := Nat.mul_le_mul_right _ (by omega)
              _ = 2 ^ F * 2 ^ F := by rw [e]; ring)
        _ = 2 ^ F := Nat.sqrt_eq _
    refine ⟨hhi, ?_⟩
    show b * p / Nat.sqrt ((2 ^ F + a) * p) ≤ 2 ^ F
    calc b * p / Nat.sqrt ((2 ^ F + a) * p) ≤ b * p / p := Nat.div_le_div_left hlo hp
      _ = b := Nat.mul_div_cancel _ hp
      _ ≤ 2 ^ F := h2

theorem hvN_pos (F : ℕ) (j : ℕ) : 0 < Nat.sqrt ((2 ^ F + (hvN F j).1) * 2 ^ (F - 1)) := by
  rw [Nat.sqrt_pos]; positivity

theorem hv_eq (F : ℕ) : ∀ j, hv F j = (((hvN F j).1 : ℤ), ((hvN F j).2 : ℤ))
  | 0 => by simp [hv, hvN]
  | j + 1 => by
    rw [hv, hv_eq F j, halfC]
    simp only [hvN]
    have : ((2 : ℤ) ^ F + ((hvN F j).1 : ℤ)) * 2 ^ (F - 1) = (((2 ^ F + (hvN F j).1) * 2 ^ (F - 1) : ℕ) : ℤ) := by
      push_cast; ring
    rw [this, Int.toNat_natCast]
    congr 1

/-! ## Registers -/

scoped notation "fF" => (510 : ℕ)
scoped notation "fQ" => (511 : ℕ)
scoped notation "fH" => (512 : ℕ)
scoped notation "fL" => (513 : ℕ)
scoped notation "fP" => (514 : ℕ)
scoped notation "zHc" => (520 : ℕ)
scoped notation "zHs" => (521 : ℕ)
scoped notation "zTI" => (522 : ℕ)

@[simp] theorem cc_two : cc 2 = 4 := by rw [cc, cc_one]; rfl

/-- One half-angle step on `(hc, zHs)`. -/
def halfB : Cm :=
  .seq (.asg qX (.bin .mul (.bin .add (.r fQ) (.r zHc)) (.bin .div (.r fQ) (.k 2))))
    (.seq (.asg qK (.bin .add (.r fF) (.k 1)))
      (.seq sqrtC
        (.seq (.asg zHs (.bin .div (.bin .mul (.r zHs) (.bin .div (.r fQ) (.k 2))) (.r qR)))
          (.asg zHc (.r qR)))))

/-- The step of `hvN`. -/
def hvS (F : ℕ) (z : ℕ × ℕ) : ℕ × ℕ :=
  (Nat.sqrt ((2 ^ F + z.1) * 2 ^ (F - 1)), z.2 * 2 ^ (F - 1) / Nat.sqrt ((2 ^ F + z.1) * 2 ^ (F - 1)))

theorem hvN_succ (F j : ℕ) : hvN F (j + 1) = hvS F (hvN F j) := rfl

section
variable (E : Env)

theorem halfB_den (σ : St) (F a b : ℕ) (hF : 1 ≤ F) (hw : 2 * F + 4 ≤ E.w) (rF : σ.reg fF = F)
    (rQ : σ.reg fQ = 2 ^ F) (ra : σ.reg zHc = a) (rb : σ.reg zHs = b) (ha : a ≤ 2 ^ F) (hb : b ≤ 2 ^ F) :
    ∃ τ c, den E halfB σ = (.ok τ, c) ∧ c ≤ 33 * F + 80 ∧ τ.reg zHc = (hvS F (a, b)).1 ∧
      τ.reg zHs = (hvS F (a, b)).2 ∧ (∀ y, y ∉ wr halfB → τ.reg y = σ.reg y) ∧ τ.arr = σ.arr ∧
      τ.pos = σ.pos := by
  have e : 2 ^ F = 2 * 2 ^ (F - 1) := by rw [← pow_succ']; congr 1; omega
  have hFw : 2 ^ (2 * F + 4) ≤ 2 ^ E.w := Nat.pow_le_pow_right (by norm_num) hw
  have e2 : (2 : ℕ) ^ (2 * F + 4) = 2 ^ F * 2 ^ F * 16 := by rw [pow_add, pow_mul']; ring
  have hQ : 2 ^ F < 2 ^ E.w := by nlinarith [Nat.one_le_two_pow (n := F)]
  have hQ2 : 2 ^ F + 2 ^ F < 2 ^ E.w := by nlinarith [Nat.one_le_two_pow (n := F)]
  have h2 : (2 : ℕ) < 2 ^ E.w := by nlinarith [Nat.one_le_two_pow (n := F)]
  have hF2 : F + 1 < 2 ^ E.w := by
    have := Nat.lt_two_pow_self (n := F); omega
  obtain ⟨p, hp⟩ : ∃ p, p = 2 ^ (F - 1) := ⟨_, rfl⟩
  rw [← hp] at e
  have hhalf : 2 ^ F / 2 = p := by rw [e]; simp
  have ehalf : ev E σ (.bin .div (.r fQ) (.k 2)) = p := by
    rw [ev_div (ev_r' rQ hQ) (ev_k h2), hhalf]
  have hx : (2 ^ F + a) * p ≤ 2 ^ F * 2 ^ F := by
    calc (2 ^ F + a) * p ≤ (2 * 2 ^ F) * p := Nat.mul_le_mul_right _ (by omega)
      _ = 2 ^ F * 2 ^ F := by rw [e]; ring
  have hxw : (2 ^ F + a) * p < 2 ^ E.w := by omega
  have e1 : ev E σ (.bin .mul (.bin .add (.r fQ) (.r zHc)) (.bin .div (.r fQ) (.k 2))) = (2 ^ F + a) * p :=
    ev_mul (ev_add (ev_r' rQ hQ) (ev_r' ra (by omega)) (by omega)) ehalf hxw
  have d1 := den_asg_eq (x := qX) (by simp [sf]) e1 hxw
  set σ1 := σ.set qX ((2 ^ F + a) * p)
  have d2 := den_asg_eq (σ := σ1) (x := qK) (by simp [sf])
    (ev_add (ev_r' (show σ1.reg fF = F by simp [σ1, rF]) (by omega)) (ev_k (by omega)) hF2) hF2
  set σ2 := σ1.set qK (F + 1)
  have hxK : (2 ^ F + a) * p < 2 ^ (2 * (F + 1)) := by
    have : (2 : ℕ) ^ (2 * (F + 1)) = 2 ^ F * 2 ^ F * 4 := by rw [pow_mul', pow_succ]; ring
    nlinarith [Nat.one_le_two_pow (n := F)]
  obtain ⟨σ3, c3, d3, hc3, h3R, f3, a3, p3⟩ := sqrtC_den E σ2 _ (F + 1) (by simp [σ2, σ1])
    (by simp [σ2]) hxK (by omega)
  obtain ⟨c', hc'⟩ : ∃ c', c' = Nat.sqrt ((2 ^ F + a) * p) := ⟨_, rfl⟩
  rw [← hc'] at h3R
  have fr3 : ∀ y, y ∉ wr sqrtC → σ3.reg y = σ2.reg y := f3
  have h3Q : σ3.reg fQ = 2 ^ F := by rw [fr3 fQ (by simp [sqrtC, sqrtB, wr])]; simp [σ2, σ1, rQ]
  have h3s : σ3.reg zHs = b := by rw [fr3 zHs (by simp [sqrtC, sqrtB, wr])]; simp [σ2, σ1, rb]
  have hbp : b * p < 2 ^ E.w := by
    have : b * p ≤ 2 ^ F * 2 ^ F := by
      calc b * p ≤ 2 ^ F * p := Nat.mul_le_mul_right _ hb
        _ ≤ 2 ^ F * 2 ^ F := Nat.mul_le_mul_left _ (by omega)
    omega
  have hcw : c' < 2 ^ E.w := by
    have : c' ≤ (2 ^ F + a) * p := hc' ▸ Nat.sqrt_le_self _
    omega
  have e4 : ev E σ3 (.bin .div (.bin .mul (.r zHs) (.bin .div (.r fQ) (.k 2))) (.r qR)) = b * p / c' := by
    refine ev_div (ev_mul (ev_r' h3s (by omega)) ?_ hbp) (ev_r' h3R hcw)
    rw [ev_div (ev_r' h3Q hQ) (ev_k h2), hhalf]
  have d4 := den_asg_eq (x := zHs) (by simp [sf]) e4 (lt_of_le_of_lt (Nat.div_le_self _ _) hbp)
  set σ4 := σ3.set zHs (b * p / c')
  have d5 := den_asg_eq (σ := σ4) (x := zHc) (by simp [sf]) (ev_r' (show σ4.reg qR = c' by simp [σ4, h3R]) hcw) hcw
  have hd : den E halfB σ = _ := den_seq d1 (den_seq d2 (den_seq d3 (den_seq d4 d5)))
  refine ⟨_, _, hd, ?_, by simp [hvS, hc', hp], by simp [hvS, σ4, hc', hp], ?_, ?_, ?_⟩
  · simp only [ecost_bin, ecost_r, ecost_k, cc_two, cc_one]; omega
  · intro y hy; exact den_frame (E := E) halfB σ _ (by rw [hd]) y hy
  · exact den_arr (E := E) halfB σ _ (by simp [halfB, sqrtC, sqrtB, noSto]) (by rw [hd])
  · exact den_pos (E := E) halfB σ _ (by simp [halfB, sqrtC, sqrtB, noRnd]) (by rw [hd])

end

/-! ## The table -/

theorem den_sto_eq {E : Env} {σ : St} {a : ℕ} {i v : Ex} {x y : ℕ} (hi : sf E σ i = true) (hv : sf E σ v = true)
    (hx : ev E σ i = x) (hy : ev E σ v = y) (hA : E.A * (x + 1) ≤ 2 ^ (E.w - 1)) :
    den E (.sto a i v) σ = (.ok (σ.setA a x y), ecost i + ecost v + 3) := by
  simp only [den, hi, hv, hx, hy, Bool.and_self, Bool.true_and, decide_eq_true hA, if_true]

def tabB (aRe aIm : ℕ) : Cm :=
  .seq (.sto aRe (.bin .add (.r zTI) (.k 2)) (.r zHc)) (.seq (.sto aIm (.bin .add (.r zTI) (.k 2)) (.r zHs)) halfB)

/-- Fill `aRe`, `aIm` with `tabE F m` for `m ≤ L + 1`. -/
def tabC (aRe aIm : ℕ) : Cm :=
  .seq (.sto aRe (.k 0) (.r fQ)) (.seq (.sto aIm (.k 0) (.k 0)) (.seq (.sto aRe (.k 1) (.bin .sub (.k 0) (.r fQ)))
    (.seq (.sto aIm (.k 1) (.k 0)) (.seq (.asg zHc (.k 0)) (.seq (.asg zHs (.r fQ)) (.rep zTI fL (tabB aRe aIm)))))))

/-- The table is in the arrays. -/
def TabP (E : Env) (aRe aIm F L : ℕ) (σ : St) : Prop :=
  ∀ m ≤ L + 1, σ.arr aRe m = zenc E.w (tabE F m).1 ∧ σ.arr aIm m = zenc E.w (tabE F m).2

theorem tabE_eq (F j : ℕ) : tabE F (j + 2) = (((hvN F j).1 : ℤ), ((hvN F j).2 : ℤ)) := by
  rw [tabE, hv_eq]

section
variable (E : Env)

theorem tabC_den (σ : St) (aRe aIm F L : ℕ) (hne : aRe ≠ aIm) (hA : 0 < E.A)
    (hAL : E.A * (L + 2) ≤ 2 ^ (E.w - 1)) (hF : 1 ≤ F) (hw : 2 * F + 4 ≤ E.w) (rF : σ.reg fF = F)
    (rQ : σ.reg fQ = 2 ^ F) (rL : σ.reg fL = L) :
    ∃ τ c, den E (tabC aRe aIm) σ = (.ok τ, c) ∧ c ≤ L * (33 * F + 110) + 60 ∧ TabP E aRe aIm F L τ ∧
      (∀ b, b ≠ aRe → b ≠ aIm → τ.arr b = σ.arr b) ∧ (∀ y, y ∉ wr (tabC aRe aIm) → τ.reg y = σ.reg y) ∧
      τ.pos = σ.pos := by
  have hFw : 2 ^ (2 * F + 4) ≤ 2 ^ E.w := Nat.pow_le_pow_right (by norm_num) hw
  have e2 : (2 : ℕ) ^ (2 * F + 4) = 2 ^ F * 2 ^ F * 16 := by rw [pow_add, pow_mul']; ring
  have hQ : 2 ^ F < 2 ^ E.w := by nlinarith [Nat.one_le_two_pow (n := F)]
  have hw1 : 2 ^ (E.w - 1) < 2 ^ E.w := Nat.pow_lt_pow_right (by norm_num) (by omega)
  have hLw : L + 2 < 2 ^ E.w := by nlinarith
  have hA0 : E.A * (0 + 1) ≤ 2 ^ (E.w - 1) := by nlinarith
  have hA1 : E.A * (1 + 1) ≤ 2 ^ (E.w - 1) := by nlinarith
  have k0 : ev E σ (.k 0) = 0 := ev_k (by positivity)
  have hnQ : zenc E.w (-(2 ^ F : ℤ)) = opv E.w .sub 0 (2 ^ F) := by
    rw [← zenc_natCast E.w (2 ^ F) hQ, zenc_neg]; push_cast; rfl
  -- the four first entries
  have d1 := den_sto_eq (E := E) (a := aRe) (by simp [sf]) (by simp [sf]) k0 (ev_r' rQ hQ) hA0
  set σ1 := σ.setA aRe 0 (2 ^ F)
  have d2 := den_sto_eq (E := E) (σ := σ1) (a := aIm) (by simp [sf]) (by simp [sf]) (ev_k (by positivity))
    (ev_k (by positivity)) hA0
  set σ2 := σ1.setA aIm 0 0
  have r2Q : σ2.reg fQ = 2 ^ F := by simp [σ2, σ1, rQ]
  have d3 := den_sto_eq (E := E) (σ := σ2) (a := aRe) (i := .k 1) (v := .bin .sub (.k 0) (.r fQ))
    (y := opv E.w .sub 0 (2 ^ F)) (by simp [sf])
    (by simp [sf]) (ev_k (by omega)) (by simp only [ev]; rw [Nat.zero_mod, r2Q, Nat.mod_eq_of_lt hQ]) hA1
  set σ3 := σ2.setA aRe 1 (opv E.w .sub 0 (2 ^ F))
  have d4 := den_sto_eq (E := E) (σ := σ3) (a := aIm) (by simp [sf]) (by simp [sf]) (ev_k (by omega))
    (ev_k (by positivity)) hA1
  set σ4 := σ3.setA aIm 1 0
  have d5 := den_asg_eq (E := E) (σ := σ4) (x := zHc) (by simp [sf]) (ev_k (by positivity)) (by positivity)
  set σ5 := σ4.set zHc 0
  have d6 := den_asg_eq (E := E) (σ := σ5) (x := zHs) (by simp [sf]) (ev_r' (show σ5.reg fQ = 2 ^ F by simp [σ5, σ4, σ3, σ2, σ1, rQ]) hQ) hQ
  set σ6 := σ5.set zHs (2 ^ F)
  have r6F : σ6.reg fF = F := by simp [σ6, σ5, σ4, σ3, σ2, σ1, rF]
  have r6Q : σ6.reg fQ = 2 ^ F := by simp [σ6, σ5, σ4, σ3, σ2, σ1, rQ]
  have r6L : σ6.reg fL = L := by simp [σ6, σ5, σ4, σ3, σ2, σ1, rL]
  let I : ℕ → St → Prop := fun k τ => τ.reg fF = F ∧ τ.reg fQ = 2 ^ F ∧ τ.reg zHc = (hvN F k).1 ∧
    τ.reg zHs = (hvN F k).2 ∧ (∀ m < k + 2, τ.arr aRe m = zenc E.w (tabE F m).1 ∧
      τ.arr aIm m = zenc E.w (tabE F m).2) ∧ (∀ b, b ≠ aRe → b ≠ aIm → τ.arr b = σ.arr b)
  obtain ⟨τ, c', hr, hc', hI⟩ := rep_inv (E := E) (s := tabB aRe aIm) (c := zTI) (n := fL) (σ := σ6)
    (by rw [r6L]; omega) (33 * F + 107) I
    (by
      refine ⟨r6F, r6Q, by simp [σ6, σ5, hvN], by simp [σ6, hvN], ?_, ?_⟩
      · intro m hm
        have hzQ : zenc E.w ((2 : ℤ) ^ F) = 2 ^ F := by exact_mod_cast zenc_natCast E.w (2 ^ F) hQ
        rcases (show m = 0 ∨ m = 1 by omega) with rfl | rfl
        · have hz0 : zenc E.w 0 = 0 := by simp [zenc]
          simp [σ6, σ5, σ4, σ3, σ2, σ1, tabE, St.setA_arr, hne, Ne.symm hne, hzQ, hz0]
        · refine ⟨?_, ?_⟩
          · simp only [σ6, σ5, σ4, σ3, St.set_arr, St.setA_arr, hne, false_and, if_false, true_and, if_true,
              tabE]
            rw [hnQ]
          · have hz0 : zenc E.w 0 = 0 := by simp [zenc]
            simp [σ6, σ5, σ4, St.setA_arr, tabE, hz0]
      · intro b h1 h2
        funext i
        simp [σ6, σ5, σ4, σ3, σ2, σ1, St.setA_arr, h1, h2])
    (by
      intro k hk τ ⟨tF, tQ, tc, ts, tarr, toth⟩
      rw [r6L] at hk
      set τ0 := τ.set zTI k
      obtain ⟨hb1, hb2⟩ := hvN_bd F hF k
      have hk2 : E.A * (k + 2 + 1) ≤ 2 ^ (E.w - 1) := le_trans (Nat.mul_le_mul_left _ (by omega)) hAL
      have ei : ev E τ0 (.bin .add (.r zTI) (.k 2)) = k + 2 :=
        ev_add (ev_r' (show τ0.reg zTI = k by simp [τ0]) (by omega)) (ev_k (by omega)) (by omega)
      have s1 := den_sto_eq (E := E) (σ := τ0) (a := aRe) (by simp [sf]) (by simp [sf]) ei
        (ev_r' (show τ0.reg zHc = (hvN F k).1 by simp [τ0, tc]) (by omega)) hk2
      set τ1 := τ0.setA aRe (k + 2) (hvN F k).1
      have s2 := den_sto_eq (E := E) (σ := τ1) (a := aIm) (by simp [sf]) (by simp [sf])
        (ev_add (ev_r' (show τ1.reg zTI = k by simp [τ1, τ0]) (by omega)) (ev_k (by omega)) (by omega))
        (ev_r' (show τ1.reg zHs = (hvN F k).2 by simp [τ1, τ0, ts]) (by omega)) hk2
      set τ2 := τ1.setA aIm (k + 2) (hvN F k).2
      obtain ⟨τ3, c3, s3, hc3, h3c, h3s, f3, a3, p3⟩ := halfB_den E τ2 F _ _ hF hw
        (by simp [τ2, τ1, τ0, tF]) (by simp [τ2, τ1, τ0, tQ]) (by simp [τ2, τ1, τ0, tc])
        (by simp [τ2, τ1, τ0, ts]) hb1 hb2
      refine ⟨τ3, _, den_seq s1 (den_seq s2 s3), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp only [ecost_bin, ecost_r, ecost_k, cc_two]; omega
      · rw [f3 fF (by simp [halfB, sqrtC, sqrtB, wr])]; simp [τ2, τ1, τ0, tF]
      · rw [f3 fQ (by simp [halfB, sqrtC, sqrtB, wr])]; simp [τ2, τ1, τ0, tQ]
      · rw [h3c, hvN_succ]
      · rw [h3s, hvN_succ]
      · intro m hm
        rw [a3]
        by_cases hmk : m = k + 2
        · subst hmk
          simp only [τ2, τ1, St.setA_arr, hne, Ne.symm hne, false_and, if_false, true_and, if_true, tabE_eq]
          exact ⟨(zenc_natCast E.w (hvN F k).1 (by omega)).symm, (zenc_natCast E.w (hvN F k).2 (by omega)).symm⟩
        · have := tarr m (by omega)
          simp only [τ2, τ1, St.setA_arr, hmk, and_false, if_false, St.set_arr]
          exact this
      · intro b h1 h2
        rw [a3]; funext i; simp [τ2, τ1, τ0, St.setA_arr, h1, h2, toth b h1 h2])
  have hd : den E (tabC aRe aIm) σ = (.ok (τ.set zTI (σ6.reg fL)), _) :=
    den_seq d1 (den_seq d2 (den_seq d3 (den_seq d4 (den_seq d5 (den_seq d6 hr)))))
  obtain ⟨_, _, _, _, harr, hoth⟩ := hI
  rw [r6L] at hc' harr
  refine ⟨_, _, hd, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [ecost_bin, ecost_r, ecost_k, cc_zero, cc_one]
    have : L * (33 * F + 107 + 3) = L * (33 * F + 110) := by ring
    omega
  · intro m hm; exact harr m (by omega)
  · intro b h1 h2; exact hoth b h1 h2
  · intro y hy; exact den_frame (E := E) (tabC aRe aIm) σ _ (by rw [hd]) y hy
  · exact den_pos (E := E) (tabC aRe aIm) σ _ (by simp [tabC, tabB, halfB, sqrtC, sqrtB, noRnd]) (by rw [hd])

end

/-! ## Fixed-point products -/

theorem abs_mul_le' {a b B : ℤ} (ha : |a| ≤ B) (hb : |b| ≤ B) : |a * b| ≤ B * B := by
  rw [abs_mul]; exact mul_le_mul ha hb (abs_nonneg _) (le_trans (abs_nonneg _) ha)

theorem two_prod_bd (a b c d B : ℤ) (ha : |a| ≤ B) (hb : |b| ≤ B) (hc : |c| ≤ B) (hd : |d| ≤ B) :
    |a * b - c * d| ≤ 2 * (B * B) ∧ |a * b + c * d| ≤ 2 * (B * B) := by
  have h1 := abs_mul_le' ha hb
  have h2 := abs_mul_le' hc hd
  exact ⟨le_trans (abs_sub _ _) (by linarith), le_trans (abs_add_le _ _) (by linarith)⟩

/-- `(u1, u2) := cmulF F (u1, u2) (v1, v2)`, with scratch `m1`, `m2`. -/
def cmulC (u1 u2 v1 v2 m1 m2 : ℕ) : Cm :=
  .seq (.asg m1 (.bin .sub (.bin .mul (.r u1) (.r v1)) (.bin .mul (.r u2) (.r v2))))
    (.seq (.asg m2 (.bin .add (.bin .mul (.r u1) (.r v2)) (.bin .mul (.r u2) (.r v1))))
      (.seq (sdivC u1 m1 fQ fH) (sdivC u2 m2 fQ fH)))

section
variable (E : Env)

theorem cmulC_den (σ : St) (u1 u2 v1 v2 m1 m2 F : ℕ) (a b : ℤ × ℤ)
    (hw : 2 * F + 6 ≤ E.w) (rQ : σ.reg fQ = 2 ^ F) (rH : σ.reg fH = 2 ^ (E.w - 1))
    (r1 : σ.reg u1 = zenc E.w a.1) (r2 : σ.reg u2 = zenc E.w a.2) (r3 : σ.reg v1 = zenc E.w b.1)
    (r4 : σ.reg v2 = zenc E.w b.2)
    (ha1 : |a.1| ≤ 2 ^ (F + 1)) (ha2 : |a.2| ≤ 2 ^ (F + 1)) (hb1 : |b.1| ≤ 2 ^ (F + 1)) (hb2 : |b.2| ≤ 2 ^ (F + 1))
    (d12 : u1 ≠ u2) (dm : m1 ≠ m2) (d1m2 : u1 ≠ m2) (d1Q : u1 ≠ fQ) (d1H : u1 ≠ fH) (dm2Q : m2 ≠ fQ)
    (dm2H : m2 ≠ fH) (dm1Q : m1 ≠ fQ) (dm1H : m1 ≠ fH) (dm1 : m1 ≠ u1 ∧ m1 ≠ u2 ∧ m1 ≠ v1 ∧ m1 ≠ v2)
    (dm2' : m2 ≠ u1 ∧ m2 ≠ u2 ∧ m2 ≠ v1 ∧ m2 ≠ v2) (d2Q : u2 ≠ fQ) (d2H : u2 ≠ fH) :
    ∃ c, den E (cmulC u1 u2 v1 v2 m1 m2) σ =
      (.ok ((((σ.set m1 (zenc E.w (a.1 * b.1 - a.2 * b.2))).set m2 (zenc E.w (a.1 * b.2 + a.2 * b.1))).set u1
        (zenc E.w (cmulF F a b).1)).set u2 (zenc E.w (cmulF F a b).2)), c) ∧ c ≤ 60 := by
  have hww : 2 ≤ E.w := by omega
  have eB : (2 : ℤ) ^ (F + 1) * 2 ^ (F + 1) = 2 ^ (2 * F + 2) := by rw [← pow_add]; ring_nf
  have hB : (2 : ℤ) * 2 ^ (2 * F + 2) < 2 ^ (E.w - 2) := by
    rw [← pow_succ']
    exact pow_lt_pow_right₀ (by norm_num) (by omega)
  obtain ⟨p1, p2⟩ := two_prod_bd a.1 b.1 a.2 b.2 _ ha1 hb1 ha2 hb2
  obtain ⟨_, p3⟩ := two_prod_bd a.1 b.2 a.2 b.1 _ ha1 hb2 ha2 hb1
  rw [eB] at p1 p3
  have hQ : 2 ^ F < 2 ^ (E.w - 2) := Nat.pow_lt_pow_right (by norm_num) (by omega)
  have e1 : ev E σ (.bin .sub (.bin .mul (.r u1) (.r v1)) (.bin .mul (.r u2) (.r v2))) =
      zenc E.w (a.1 * b.1 - a.2 * b.2) :=
    ev_zsub (ev_zmul (ev_zr r1) (ev_zr r3)) (ev_zmul (ev_zr r2) (ev_zr r4))
  have d1 := den_asg_eq (E := E) (x := m1) (by simp [sf]) e1 (zenc_lt _ _)
  set σ1 := σ.set m1 (zenc E.w (a.1 * b.1 - a.2 * b.2))
  have e2 : ev E σ1 (.bin .add (.bin .mul (.r u1) (.r v2)) (.bin .mul (.r u2) (.r v1))) =
      zenc E.w (a.1 * b.2 + a.2 * b.1) := by
    have q1 : σ1.reg u1 = zenc E.w a.1 := by simp [σ1, Ne.symm dm1.1, r1]
    have q2 : σ1.reg u2 = zenc E.w a.2 := by simp [σ1, Ne.symm dm1.2.1, r2]
    have q3 : σ1.reg v1 = zenc E.w b.1 := by simp [σ1, Ne.symm dm1.2.2.1, r3]
    have q4 : σ1.reg v2 = zenc E.w b.2 := by simp [σ1, Ne.symm dm1.2.2.2, r4]
    exact ev_zadd (ev_zmul (ev_zr q1) (ev_zr q4)) (ev_zmul (ev_zr q2) (ev_zr q3))
  have d2 := den_asg_eq (E := E) (x := m2) (by simp [sf]) e2 (zenc_lt _ _)
  set σ2 := σ1.set m2 (zenc E.w (a.1 * b.2 + a.2 * b.1))
  have s1 := Ne.symm dm; have s2 := Ne.symm dm1Q; have s3 := Ne.symm dm2Q; have s4 := Ne.symm dm1H
  have s5 := Ne.symm dm2H; have s6 := Ne.symm d1Q; have s7 := Ne.symm d1H; have s8 := Ne.symm d1m2
  obtain ⟨c3, d3, hc3⟩ := sdivC_den E hww u1 m1 fQ fH σ2 (a.1 * b.1 - a.2 * b.2) (2 ^ F)
    (by simp [σ2, σ1, dm]) (by simp [σ2, σ1, rQ, s2, s3]) (by positivity) hQ
    (by simp [σ2, σ1, rH, s4, s5]) (by rw [abs_le] at p1; linarith) (by rw [abs_le] at p1; linarith)
  set σ3 := σ2.set u1 (zenc E.w ((a.1 * b.1 - a.2 * b.2) / ((2 ^ F : ℕ) : ℤ)))
  obtain ⟨c4, d4, hc4⟩ := sdivC_den E hww u2 m2 fQ fH σ3 (a.1 * b.2 + a.2 * b.1) (2 ^ F)
    (by simp [σ3, σ2, σ1, s8]) (by simp [σ3, σ2, σ1, rQ, s2, s3, s6])
    (by positivity) hQ (by simp [σ3, σ2, σ1, rH, s4, s5, s7]) (by rw [abs_le] at p3; linarith)
    (by rw [abs_le] at p3; linarith)
  have hd := den_seq d1 (den_seq d2 (den_seq d3 d4))
  have ec : (cmulF F a b) = ((a.1 * b.1 - a.2 * b.2) / ((2 ^ F : ℕ) : ℤ), (a.1 * b.2 + a.2 * b.1) / ((2 ^ F : ℕ) : ℤ)) := by
    simp only [cmulF]; push_cast; rfl
  rw [ec]
  refine ⟨_, hd, ?_⟩
  simp only [ecost_bin, ecost_r]; omega

end

/-! ## Magnitudes -/

theorem comp_bd (F : ℕ) (z : ℤ × ℤ) (X : ℂ) (h : ‖toC F z - X‖ ≤ 1) (hX : ‖X‖ ≤ 1) :
    |z.1| ≤ 2 ^ (F + 1) ∧ |z.2| ≤ 2 ^ (F + 1) := by
  have hK : (0 : ℝ) < 2 ^ F := by positivity
  have h1 : |(z.1 : ℝ) / 2 ^ F - X.re| ≤ 1 := by
    have := Complex.abs_re_le_norm (toC F z - X)
    have e : (toC F z - X).re = (z.1 : ℝ) / 2 ^ F - X.re := by simp [toC]
    rw [e] at this; linarith
  have h2 : |(z.2 : ℝ) / 2 ^ F - X.im| ≤ 1 := by
    have := Complex.abs_im_le_norm (toC F z - X)
    have e : (toC F z - X).im = (z.2 : ℝ) / 2 ^ F - X.im := by simp [toC]
    rw [e] at this; linarith
  have h3 := le_trans (Complex.abs_re_le_norm X) hX
  have h4 := le_trans (Complex.abs_im_le_norm X) hX
  have k1 : |(z.1 : ℝ) / 2 ^ F| ≤ 2 := by
    calc |(z.1 : ℝ) / 2 ^ F| = |((z.1 : ℝ) / 2 ^ F - X.re) + X.re| := by ring_nf
      _ ≤ _ := abs_add_le _ _
      _ ≤ 2 := by linarith
  have k2 : |(z.2 : ℝ) / 2 ^ F| ≤ 2 := by
    calc |(z.2 : ℝ) / 2 ^ F| = |((z.2 : ℝ) / 2 ^ F - X.im) + X.im| := by ring_nf
      _ ≤ _ := abs_add_le _ _
      _ ≤ 2 := by linarith
  rw [abs_div, abs_of_pos hK, div_le_iff₀ hK] at k1 k2
  constructor
  · have : (|z.1| : ℝ) ≤ 2 ^ (F + 1) := by rw [pow_succ]; linarith
    exact_mod_cast this
  · have : (|z.2| : ℝ) ≤ 2 ^ (F + 1) := by rw [pow_succ]; linarith
    exact_mod_cast this

theorem tabE_bd (F : ℕ) (hF : 1 ≤ F) (m : ℕ) : |(tabE F m).1| ≤ 2 ^ F ∧ |(tabE F m).2| ≤ 2 ^ F := by
  match m with
  | 0 => simp [tabE]
  | 1 => simp [tabE]
  | j + 2 =>
    rw [tabE_eq]
    obtain ⟨h1, h2⟩ := hvN_bd F hF j
    simp only [Nat.abs_cast]
    exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩

/-- One pass of the bit loop of `expA`. -/
def fexp (F L y : ℕ) (z : ℤ × ℤ) (k : ℕ) : ℤ × ℤ :=
  if (y / 2 ^ (L - 1 - k)) % 2 = 1 then cmulF F z (tabE F (k + 1)) else z

theorem expA_prefix (F L y : ℕ) : ∀ k, k ≤ L →
    (List.range k).foldl (fexp F L y) (2 ^ F, 0) = expA F k (y / 2 ^ (L - k))
  | 0, _ => by simp [expA]
  | k + 1, hk => by
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, expA_prefix F L y k (by omega)]
    have e1 : L - (k + 1) = L - 1 - k := by omega
    have e2 : y / 2 ^ (L - 1 - k) / 2 = y / 2 ^ (L - k) := by
      rw [Nat.div_div_eq_div_mul, ← pow_succ]; congr 2; omega
    rw [e1, expA, e2]; rfl

theorem expA_fold (F L y : ℕ) : expA F L y = (List.range L).foldl (fexp F L y) (2 ^ F, 0) := by
  rw [expA_prefix F L y L le_rfl]; simp

theorem expA_bd (F : ℕ) (hF : 8 ≤ F) (L y : ℕ) (hL : 30 * L ≤ 2 ^ F) :
    |(expA F L y).1| ≤ 2 ^ (F + 1) ∧ |(expA F L y).2| ≤ 2 ^ (F + 1) := by
  have h := expA_err F hF L y hL
  have hK : (0 : ℝ) < 2 ^ F := by positivity
  refine comp_bd F _ _ (le_trans h ?_) (le_of_eq (norm_cis1 _))
  rw [div_le_one hK]; exact_mod_cast hL

/-! ## `expA` on the machine -/

/-- The common inputs. -/
structure FixH (E : Env) (σ : St) (F L : ℕ) : Prop where
  hF : 8 ≤ F
  hL : 30 * L ≤ 2 ^ F
  hLF : L ≤ F
  hw : 2 * F + 6 ≤ E.w
  rF : σ.reg fF = F
  rQ : σ.reg fQ = 2 ^ F
  rH : σ.reg fH = 2 ^ (E.w - 1)
  rL : σ.reg fL = L

theorem FixH.of {E : Env} {σ τ : St} {F L : ℕ} (h : FixH E σ F L) (h1 : τ.reg fF = σ.reg fF)
    (h2 : τ.reg fQ = σ.reg fQ) (h3 : τ.reg fH = σ.reg fH) (h4 : τ.reg fL = σ.reg fL) : FixH E τ F L :=
  ⟨h.hF, h.hL, h.hLF, h.hw, h1 ▸ h.rF, h2 ▸ h.rQ, h3 ▸ h.rH, h4 ▸ h.rL⟩

theorem FixH.wr {E : Env} {σ τ : St} {F L : ℕ} (h : FixH E σ F L) (l : List ℕ)
    (hf : ∀ y, y ∉ l → τ.reg y = σ.reg y) (h1 : fF ∉ l) (h2 : fQ ∉ l) (h3 : fH ∉ l) (h4 : fL ∉ l) :
    FixH E τ F L := h.of (hf _ h1) (hf _ h2) (hf _ h3) (hf _ h4)

scoped notation "ey" => (540 : ℕ)
scoped notation "ez1" => (541 : ℕ)
scoped notation "ez2" => (542 : ℕ)
scoped notation "ev1" => (543 : ℕ)
scoped notation "ev2" => (544 : ℕ)
scoped notation "em1" => (545 : ℕ)
scoped notation "em2" => (546 : ℕ)
scoped notation "eI" => (547 : ℕ)
scoped notation "eb" => (548 : ℕ)

def expB (aRe aIm : ℕ) : Cm :=
  .seq (.asg eb (.bin .rem (.bin .div (.r ey) (.bin .shl (.k 1) (.bin .sub (.bin .sub (.r fL) (.k 1)) (.r eI))))
      (.k 2)))
    (.ite (.k 0) (.r eb)
      (.seq (.asg ev1 (.ld aRe (.bin .add (.r eI) (.k 1))))
        (.seq (.asg ev2 (.ld aIm (.bin .add (.r eI) (.k 1)))) (cmulC ez1 ez2 ev1 ev2 em1 em2)))
      .skip)

/-- `(ez1, ez2) := expA F L ey`, using the table in `aRe`, `aIm`. -/
def expC (aRe aIm : ℕ) : Cm := .seq (.asg ez1 (.r fQ)) (.seq (.asg ez2 (.k 0)) (.rep eI fL (expB aRe aIm)))

section
variable (E : Env)

theorem expC_den (σ : St) (aRe aIm F L y : ℕ) (hx : FixH E σ F L) (hT : TabP E aRe aIm F L σ)
    (hAL : E.A * (L + 2) ≤ 2 ^ (E.w - 1)) (ry : σ.reg ey = y) (hy : y < 2 ^ E.w) :
    ∃ τ c, den E (expC aRe aIm) σ = (.ok τ, c) ∧ c ≤ 103 * L + 10 ∧ τ.reg ez1 = zenc E.w (expA F L y).1 ∧
      τ.reg ez2 = zenc E.w (expA F L y).2 ∧ (∀ v, v ∉ wr (expC aRe aIm) → τ.reg v = σ.reg v) ∧
      τ.arr = σ.arr ∧ τ.pos = σ.pos := by
  have hw := hx.hw
  have hLF := hx.hLF
  have hF8 := hx.hF
  have hQ : 2 ^ F < 2 ^ E.w := Nat.pow_lt_pow_right (by norm_num) (by omega)
  have hLw : 2 ^ L ≤ 2 ^ F := Nat.pow_le_pow_right (by norm_num) hx.hLF
  have hL1 : L < 2 ^ L := Nat.lt_two_pow_self
  have d1 := den_asg_eq (E := E) (x := ez1) (by simp [sf]) (ev_r' hx.rQ hQ) hQ
  set σ1 := σ.set ez1 (2 ^ F)
  have d2 := den_asg_eq (E := E) (σ := σ1) (x := ez2) (by simp [sf]) (ev_k (by positivity)) (by positivity)
  set σ2 := σ1.set ez2 0
  have hx2 : FixH E σ2 F L := hx.of (by simp [σ2, σ1]) (by simp [σ2, σ1]) (by simp [σ2, σ1]) (by simp [σ2, σ1])
  let I : ℕ → St → Prop := fun k τ => FixH E τ F L ∧ τ.reg ey = y ∧ τ.arr = σ.arr ∧
    τ.reg ez1 = zenc E.w ((List.range k).foldl (fexp F L y) (2 ^ F, 0)).1 ∧
    τ.reg ez2 = zenc E.w ((List.range k).foldl (fexp F L y) (2 ^ F, 0)).2
  obtain ⟨τ, c', hr, hc', hI⟩ := rep_inv (E := E) (s := expB aRe aIm) (c := eI) (n := fL) (σ := σ2)
    (by rw [hx2.rL]; omega) 100 I
    (by
      have hz1 : zenc E.w ((2 : ℤ) ^ F) = 2 ^ F := by exact_mod_cast zenc_natCast E.w (2 ^ F) hQ
      have hz0 : zenc E.w 0 = 0 := by simp [zenc]
      exact ⟨hx2, by simp [σ2, σ1, ry], by simp [σ2, σ1], by simp [σ2, σ1, hz1], by simp [σ2, hz0]⟩)
    (by
      intro k hk τ ⟨tx, ty, ta, t1, t2⟩
      rw [hx2.rL] at hk
      set z := (List.range k).foldl (fexp F L y) (2 ^ F, 0) with hz
      set τ0 := τ.set eI k
      have x0 : FixH E τ0 F L := tx.of (by simp [τ0]) (by simp [τ0]) (by simp [τ0]) (by simp [τ0])
      have hzb : |z.1| ≤ 2 ^ (F + 1) ∧ |z.2| ≤ 2 ^ (F + 1) := by
        rw [hz, expA_prefix F L y k hk.le]
        exact expA_bd F hx.hF k _ (le_trans (by omega) hx.hL)
      set i := L - 1 - k
      have hi : 2 ^ i < 2 ^ E.w := Nat.pow_lt_pow_right (by norm_num) (by omega)
      have eb0 : ev E τ0 (.bin .rem (.bin .div (.r ey) (.bin .shl (.k 1) (.bin .sub (.bin .sub (.r fL) (.k 1))
          (.r eI)))) (.k 2)) = y / 2 ^ i % 2 := by
        refine ev_rem (ev_div (ev_r' (show τ0.reg ey = y by simp [τ0, ty]) hy) ?_) (ev_k (by omega))
        rw [ev_shl (ev_k (by omega)) (ev_sub (ev_sub (ev_r' x0.rL (by omega)) (ev_k (by omega)) (by omega)
          (by omega)) (ev_r' (show τ0.reg eI = k by simp [τ0]) (by omega)) (by omega) (by omega))
          (by rw [one_mul]; exact hi), one_mul]
      have s1 := den_asg_eq (E := E) (x := eb) (by simp [sf]) eb0 (lt_of_lt_of_le (Nat.mod_lt _ (by norm_num))
        (by omega))
      set τ1 := τ0.set eb (y / 2 ^ i % 2)
      have x1 : FixH E τ1 F L := x0.of (by simp [τ1]) (by simp [τ1]) (by simp [τ1]) (by simp [τ1])
      have hfz : fexp F L y z k = if y / 2 ^ i % 2 = 1 then cmulF F z (tabE F (k + 1)) else z := rfl
      have hfold : (List.range (k + 1)).foldl (fexp F L y) (2 ^ F, 0) = fexp F L y z k := by
        rw [List.range_succ, List.foldl_append]; rfl
      by_cases hb : y / 2 ^ i % 2 = 1
      · -- multiply by the table entry
        have hk1 : E.A * (k + 1 + 1) ≤ 2 ^ (E.w - 1) := le_trans (Nat.mul_le_mul_left _ (by omega)) hAL
        have ei : ev E τ1 (.bin .add (.r eI) (.k 1)) = k + 1 :=
          ev_add (ev_r' (show τ1.reg eI = k by simp [τ1, τ0]) (by omega)) (ev_k (by omega)) (by omega)
        obtain ⟨tR1, tI1⟩ := hT (k + 1) (by omega)
        have l1 : ev E τ1 (.ld aRe (.bin .add (.r eI) (.k 1))) = zenc E.w (tabE F (k + 1)).1 := by
          rw [ev_ld ei]; simp [τ1, τ0, ta, tR1]
        have s2 := den_asg_eq (E := E) (x := ev1) (by simp [sf, ei, hk1]) l1 (zenc_lt _ _)
        set τ2 := τ1.set ev1 (zenc E.w (tabE F (k + 1)).1)
        have ei2 : ev E τ2 (.bin .add (.r eI) (.k 1)) = k + 1 :=
          ev_add (ev_r' (show τ2.reg eI = k by simp [τ2, τ1, τ0]) (by omega)) (ev_k (by omega)) (by omega)
        have l2 : ev E τ2 (.ld aIm (.bin .add (.r eI) (.k 1))) = zenc E.w (tabE F (k + 1)).2 := by
          rw [ev_ld ei2]; simp [τ2, τ1, τ0, ta, tI1]
        have s3 := den_asg_eq (E := E) (x := ev2) (by simp [sf, ei2, hk1]) l2 (zenc_lt _ _)
        set τ3 := τ2.set ev2 (zenc E.w (tabE F (k + 1)).2)
        have x3 : FixH E τ3 F L := x1.of (by simp [τ3, τ2]) (by simp [τ3, τ2]) (by simp [τ3, τ2])
          (by simp [τ3, τ2])
        obtain ⟨tb1, tb2⟩ := tabE_bd F (by have := hx.hF; omega) (k + 1)
        have q : (2 : ℤ) ^ F ≤ 2 ^ (F + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
        obtain ⟨c4, s4, hc4⟩ := cmulC_den E τ3 ez1 ez2 ev1 ev2 em1 em2 F z (tabE F (k + 1)) hw x3.rQ x3.rH
          (by simp [τ3, τ2, τ1, τ0, t1]) (by simp [τ3, τ2, τ1, τ0, t2]) (by simp [τ3, τ2])
          (by simp [τ3]) hzb.1 hzb.2 (le_trans tb1 q) (le_trans tb2 q)
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide)
        have s5 := den_ite_lt (E := E) (σ := τ1) (s := .seq (.asg ev1 (.ld aRe (.bin .add (.r eI) (.k 1))))
          (.seq (.asg ev2 (.ld aIm (.bin .add (.r eI) (.k 1)))) (cmulC ez1 ez2 ev1 ev2 em1 em2))) (t := .skip)
          (by simp [sf]) (by simp [sf]) (ev_k (by positivity))
          (ev_r' (show τ1.reg eb = 1 by simp [τ1, hb]) (by omega)) (by norm_num)
        rw [den_seq s2 (den_seq s3 s4)] at s5
        refine ⟨_, _, den_seq s1 s5, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · simp only [ecost_bin, ecost_r, ecost_k, ecost_ld, cc_zero, cc_one, cc_two]; omega
        · exact x3.of (by simp) (by simp) (by simp) (by simp)
        · simp [τ3, τ2, τ1, τ0, ty]
        · simp [τ3, τ2, τ1, τ0, ta]
        · rw [hfold, hfz, if_pos hb]; simp
        · rw [hfold, hfz, if_pos hb]; simp
      · have s5 := den_ite_ge (E := E) (σ := τ1) (s := .seq (.asg ev1 (.ld aRe (.bin .add (.r eI) (.k 1))))
          (.seq (.asg ev2 (.ld aIm (.bin .add (.r eI) (.k 1)))) (cmulC ez1 ez2 ev1 ev2 em1 em2))) (t := .skip)
          (by simp [sf]) (by simp [sf]) (ev_k (by positivity))
          (ev_r' (show τ1.reg eb = 0 by simp [τ1]; omega) (by omega)) (by norm_num)
        simp only [den] at s5
        refine ⟨_, _, den_seq s1 s5, ?_, x1, by simp [τ1, τ0, ty], by simp [τ1, τ0, ta], ?_, ?_⟩
        · simp only [ecost_bin, ecost_r, ecost_k, cc_zero, cc_one, cc_two]; omega
        · rw [hfold, hfz, if_neg hb]; simp [τ1, τ0, t1]
        · rw [hfold, hfz, if_neg hb]; simp [τ1, τ0, t2])
  have hd : den E (expC aRe aIm) σ = (.ok (τ.set eI (σ2.reg fL)), _) := den_seq d1 (den_seq d2 hr)
  obtain ⟨_, _, ha, h1, h2⟩ := hI
  rw [hx2.rL, ← expA_fold] at h1 h2
  rw [hx2.rL] at hc'
  refine ⟨_, _, hd, ?_, by simp [h1], by simp [h2], ?_, by simp [ha], ?_⟩
  · simp only [ecost_r, ecost_k, cc_zero]
    omega
  · intro v hv; exact den_frame (E := E) (expC aRe aIm) σ _ (by rw [hd]) v hv
  · exact den_pos (E := E) (expC aRe aIm) σ _ (by simp [expC, expB, cmulC, sdivC, noRnd]) (by rw [hd])

end

/-! ## `eeA` and `hlf` on the machine -/

scoped notation "eX" => (549 : ℕ)
scoped notation "j2" => (556 : ℕ)

theorem TabP.of_arr {E : Env} {aRe aIm F L : ℕ} {σ τ : St} (h : TabP E aRe aIm F L σ) (ha : τ.arr = σ.arr) :
    TabP E aRe aIm F L τ := by
  intro m hm; rw [ha]; exact h m hm

theorem ArrL.of_arr {a : ℕ} {l : List ℕ} {σ τ : St} (h : ArrL a l σ) (ha : τ.arr = σ.arr) : ArrL a l τ := by
  intro i hi; rw [ha]; exact h i hi

/-- `(ez1, ez2) := eeA F L P eX`. -/
def eeC (aRe aIm : ℕ) : Cm :=
  .seq (.asg ey (.bin .div (.bin .mul (.r eX) (.bin .shl (.k 1) (.r fL))) (.r fP))) (expC aRe aIm)

section
variable (E : Env)

theorem eeC_den (σ : St) (aRe aIm F L P x : ℕ) (hx : FixH E σ F L) (hT : TabP E aRe aIm F L σ)
    (hAL : E.A * (L + 2) ≤ 2 ^ (E.w - 1)) (rP : σ.reg fP = P) (hPw : P * 2 ^ L < 2 ^ E.w)
    (rx : σ.reg eX = x) (hxP : x < P) :
    ∃ τ c, den E (eeC aRe aIm) σ = (.ok τ, c) ∧ c ≤ 103 * L + 30 ∧ τ.reg ez1 = zenc E.w (eeA F L P x).1 ∧
      τ.reg ez2 = zenc E.w (eeA F L P x).2 ∧ (∀ v, v ∉ wr (eeC aRe aIm) → τ.reg v = σ.reg v) ∧
      τ.arr = σ.arr ∧ τ.pos = σ.pos := by
  have hw := hx.hw
  have hLF := hx.hLF
  have hL1 : L < 2 ^ L := Nat.lt_two_pow_self
  have h2L : 2 ^ L < 2 ^ E.w := Nat.pow_lt_pow_right (by norm_num) (by omega)
  have h1w : 1 < 2 ^ E.w := Nat.one_lt_two_pow (by omega)
  have hxl : x * 2 ^ L < 2 ^ E.w := lt_of_le_of_lt (Nat.mul_le_mul_right _ hxP.le) hPw
  have hP0 : 0 < P := by omega
  have hPl : P < 2 ^ E.w := lt_of_le_of_lt (Nat.le_mul_of_pos_right _ (by positivity)) hPw
  have hyl : x * 2 ^ L / P < 2 ^ E.w := lt_of_le_of_lt (Nat.div_le_self _ _) hxl
  have e0 : ev E σ (.bin .div (.bin .mul (.r eX) (.bin .shl (.k 1) (.r fL))) (.r fP)) = x * 2 ^ L / P := by
    refine ev_div (ev_mul (ev_r' rx (by omega)) ?_ ?_) (ev_r' rP hPl)
    · rw [ev_shl (ev_k (by omega)) (ev_r' hx.rL (by omega)) (by rw [one_mul]; omega), one_mul]
    · exact hxl
  have d1 := den_asg_eq (E := E) (x := ey) (by simp [sf]) e0 hyl
  set σ1 := σ.set ey (x * 2 ^ L / P)
  have x1 : FixH E σ1 F L := hx.of (by simp [σ1]) (by simp [σ1]) (by simp [σ1]) (by simp [σ1])
  obtain ⟨τ, c, d2, hc, h1, h2, -, ha, hp⟩ :=
    expC_den E σ1 aRe aIm F L (x * 2 ^ L / P) x1 hT hAL (by simp [σ1]) hyl
  have hd : den E (eeC aRe aIm) σ = (.ok τ, _) := den_seq d1 d2
  refine ⟨τ, _, hd, ?_, h1, h2, ?_, by rw [ha]; rfl, by rw [hp]; rfl⟩
  · simp only [ecost_bin, ecost_r, ecost_k, cc_one]; omega
  · intro v hv; exact den_frame (E := E) (eeC aRe aIm) σ _ (by rw [hd]) v hv

end

/-- `(ez1, ez2) := hlf F (ez1, ez2)`, with `j2 = 2`. -/
def hlfC : Cm :=
  .seq (.asg ez1 (.bin .add (.r fQ) (.r ez1))) (.seq (sdivC ez1 ez1 j2 fH) (sdivC ez2 ez2 j2 fH))

theorem hlf_bd (F : ℕ) (g : ℤ × ℤ) (h1 : |g.1| ≤ 2 ^ (F + 1)) (h2 : |g.2| ≤ 2 ^ (F + 1)) :
    |(hlf F g).1| ≤ 2 ^ (F + 1) ∧ |(hlf F g).2| ≤ 2 ^ (F + 1) := by
  obtain ⟨Q, hQ⟩ : ∃ Q : ℤ, Q = 2 ^ F := ⟨_, rfl⟩
  have e : (2 : ℤ) ^ (F + 1) = 2 * Q := by rw [hQ, pow_succ]; ring
  have hQ0 : 0 < Q := by rw [hQ]; positivity
  rw [e] at h1 h2 ⊢
  simp only [hlf, ← hQ]
  rw [abs_le] at h1 h2 ⊢
  rw [abs_le]
  constructor <;> constructor <;> omega

section
variable (E : Env)

theorem hlfC_den (σ : St) (F : ℕ) (g : ℤ × ℤ) (hw : 2 * F + 6 ≤ E.w) (rQ : σ.reg fQ = 2 ^ F)
    (rH : σ.reg fH = 2 ^ (E.w - 1)) (r2 : σ.reg j2 = 2) (r1 : σ.reg ez1 = zenc E.w g.1)
    (r1' : σ.reg ez2 = zenc E.w g.2) (hg1 : |g.1| ≤ 2 ^ (F + 1)) (hg2 : |g.2| ≤ 2 ^ (F + 1)) :
    ∃ τ c, den E hlfC σ = (.ok τ, c) ∧ c ≤ 50 ∧ τ.reg ez1 = zenc E.w (hlf F g).1 ∧
      τ.reg ez2 = zenc E.w (hlf F g).2 ∧ (∀ v, v ≠ ez1 → v ≠ ez2 → τ.reg v = σ.reg v) ∧
      τ.arr = σ.arr ∧ τ.pos = σ.pos := by
  have hww : 2 ≤ E.w := by omega
  have hQ : 2 ^ F < 2 ^ E.w := Nat.pow_lt_pow_right (by norm_num) (by omega)
  obtain ⟨Q, hQd⟩ : ∃ Q : ℤ, Q = 2 ^ F := ⟨_, rfl⟩
  have eF : (2 : ℤ) ^ (F + 1) = 2 * Q := by rw [hQd, pow_succ]; ring
  have hB : 4 * Q ≤ (2 : ℤ) ^ (E.w - 2) := by
    rw [hQd, show (4 : ℤ) = 2 ^ 2 by norm_num, ← pow_add]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have h4 : (2 : ℕ) < 2 ^ (E.w - 2) := by
    calc (2 : ℕ) < 2 ^ 2 := by norm_num
      _ ≤ 2 ^ (E.w - 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hQ0 : 0 < Q := by rw [hQd]; positivity
  rw [eF, abs_le] at hg1 hg2
  have eQ : ev E σ (.r fQ) = zenc E.w ((2 : ℤ) ^ F) := by
    rw [ev_r' rQ hQ]; exact_mod_cast (zenc_natCast E.w (2 ^ F) hQ).symm
  have d1 := den_asg_eq (E := E) (x := ez1) (by simp [sf]) (ev_zadd eQ (ev_zr r1)) (zenc_lt _ _)
  set σ1 := σ.set ez1 (zenc E.w (2 ^ F + g.1))
  obtain ⟨c2, d2, hc2⟩ := sdivC_den E hww ez1 ez1 j2 fH σ1 (Q + g.1) 2 (by simp [σ1, hQd]) (by simp [σ1, r2])
    (by norm_num) h4 (by simp [σ1, rH]) (by omega) (by omega)
  set σ2 := σ1.set ez1 (zenc E.w ((Q + g.1) / ((2 : ℕ) : ℤ)))
  obtain ⟨c3, d3, hc3⟩ := sdivC_den E hww ez2 ez2 j2 fH σ2 g.2 2 (by simp [σ2, σ1, r1'])
    (by simp [σ2, σ1, r2]) (by norm_num) h4 (by simp [σ2, σ1, rH]) (by omega) (by omega)
  have hd : den E hlfC σ = (.ok _, _) := den_seq d1 (den_seq d2 d3)
  refine ⟨_, _, hd, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [ecost_bin, ecost_r]; omega
  · simp [σ2, hlf, hQd]
  · simp [hlf]
  · intro v h1 h2; simp [σ2, σ1, h1, h2]
  · simp [σ2, σ1]
  · exact den_pos (E := E) hlfC σ _ (by simp [hlfC, sdivC, noRnd]) (by rw [hd])

end

/-! ## `jcA` on the machine -/

theorem jcA_take_succ (F L P ρ k : ℕ) (l : List (ℕ × ℕ)) (i : ℕ) (hi : i < l.length) :
    jcA F L P ρ k (l.take (i + 1)) =
      cmulF F (jcA F L P ρ k (l.take i)) (hlf F (eeA F L P (linM P l[i].1 k l[i].2))) := by
  unfold jcA
  rw [List.take_succ, List.getElem?_eq_getElem hi, Option.toList_some, List.foldl_append]
  rfl

theorem prod_norm_le_one : ∀ l : List ℂ, (∀ x ∈ l, ‖x‖ ≤ 1) → ‖l.prod‖ ≤ 1
  | [], _ => by simp
  | x :: l, h => by
    rw [List.prod_cons, norm_mul]
    exact mul_le_one₀ (h x (by simp)) (norm_nonneg _) (prod_norm_le_one l fun y hy => h y (by simp [hy]))

theorem jcA_take_bd (F L P ρ k : ℕ) (hP : 0 < P) (hF : 8 ≤ F) (hL : 30 * L ≤ 2 ^ F) (l : List (ℕ × ℕ))
    (hD : ((l.length : ℝ) + 1) * (30 * L / 2 ^ F + 7 / 2 ^ L + 4 / 2 ^ F) ≤ 1) (i : ℕ) :
    |(jcA F L P ρ k (l.take i)).1| ≤ 2 ^ (F + 1) ∧ |(jcA F L P ρ k (l.take i)).2| ≤ 2 ^ (F + 1) := by
  haveI : NeZero P := ⟨by omega⟩
  have h0 : (0 : ℝ) ≤ 30 * L / 2 ^ F + 7 / 2 ^ L + 4 / 2 ^ F := by positivity
  have hDi : (((l.take i).length : ℝ) + 1) * (30 * L / 2 ^ F + 7 / 2 ^ L + 4 / 2 ^ F) ≤ 1 := by
    refine le_trans (mul_le_mul_of_nonneg_right ?_ h0) hD
    have : (l.take i).length ≤ l.length := by simp
    have : ((l.take i).length : ℝ) ≤ l.length := by exact_mod_cast this
    linarith
  refine comp_bd F _ _ (le_trans (jcA_err F L P ρ k hF hL (l.take i) hDi) hDi) ?_
  rw [norm_mul, norm_cis1, one_mul]
  refine prod_norm_le_one _ ?_
  intro x hx
  obtain ⟨ab, -, rfl⟩ := List.mem_map.1 hx
  exact norm_one_add_cis1_half _

scoped notation "jN" => (550 : ℕ)
scoped notation "jK" => (551 : ℕ)
scoped notation "jR" => (552 : ℕ)
scoped notation "jp1" => (553 : ℕ)
scoped notation "jp2" => (554 : ℕ)
scoped notation "jI" => (555 : ℕ)
scoped notation "jm1" => (557 : ℕ)
scoped notation "jm2" => (558 : ℕ)

def jcB (aA aB aRe aIm : ℕ) : Cm :=
  .seq (.asg eX (.bin .rem (.bin .add (.ld aA (.r jI)) (.bin .mul (.r jK) (.ld aB (.r jI)))) (.r fP)))
    (.seq (eeC aRe aIm) (.seq hlfC (cmulC jp1 jp2 ez1 ez2 jm1 jm2)))

/-- `(jp1, jp2) := jcA F L P ρ k l`, with `l` in the arrays `aA` (first components), `aB` (second
components), its length in `jN`, `k` in `jK`, `ρ` in `jR`, `P` in `fP`. -/
def jcC (aA aB aRe aIm : ℕ) : Cm :=
  .seq (.asg j2 (.k 2))
    (.seq (.asg eX (.bin .rem (.bin .sub (.r fP) (.bin .rem (.bin .mul (.r jK) (.r jR)) (.r fP))) (.r fP)))
      (.seq (eeC aRe aIm) (.seq (.asg jp1 (.r ez1)) (.seq (.asg jp2 (.r ez2)) (.rep jI jN (jcB aA aB aRe aIm))))))

section
variable (E : Env)

theorem jcC_den (σ : St) (aA aB aRe aIm F L P ρ k : ℕ) (l : List (ℕ × ℕ)) (hx : FixH E σ F L)
    (hT : TabP E aRe aIm F L σ) (hA0 : 0 < E.A) (hAL : E.A * (L + 2) ≤ 2 ^ (E.w - 1))
    (hAN : E.A * l.length ≤ 2 ^ (E.w - 1)) (rP : σ.reg fP = P) (hP : 0 < P) (hPw : P * 2 ^ L < 2 ^ E.w)
    (hPP : (P + 1) * P < 2 ^ E.w) (rN : σ.reg jN = l.length) (rK : σ.reg jK = k) (rR : σ.reg jR = ρ)
    (hk : k < P) (hρ : ρ < P) (hA : ArrL aA (l.map Prod.fst) σ) (hB : ArrL aB (l.map Prod.snd) σ)
    (hl : ∀ ab ∈ l, ab.1 < P ∧ ab.2 < P)
    (hD : ((l.length : ℝ) + 1) * (30 * L / 2 ^ F + 7 / 2 ^ L + 4 / 2 ^ F) ≤ 1) :
    ∃ τ c, den E (jcC aA aB aRe aIm) σ = (.ok τ, c) ∧ c ≤ (l.length + 1) * (103 * L + 163) ∧
      τ.reg jp1 = zenc E.w (jcA F L P ρ k l).1 ∧ τ.reg jp2 = zenc E.w (jcA F L P ρ k l).2 ∧
      (∀ v, v ∉ wr (jcC aA aB aRe aIm) → τ.reg v = σ.reg v) ∧ τ.arr = σ.arr ∧ τ.pos = σ.pos := by
  have hw := hx.hw
  have hF8 := hx.hF
  have hLF := hx.hLF
  have hPl : P < 2 ^ E.w := lt_of_le_of_lt (by nlinarith) hPP
  have hPPe : (P + 1) * P = P * P + P := by ring
  have h2w : 2 < 2 ^ E.w := lt_of_lt_of_le (by norm_num : 2 < 2 ^ 2) (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hNw : l.length < 2 ^ E.w := by
    have : l.length ≤ E.A * l.length := Nat.le_mul_of_pos_left _ hA0
    have : 2 ^ (E.w - 1) < 2 ^ E.w := Nat.pow_lt_pow_right (by norm_num) (by omega)
    omega
  have hhw : ∀ (τ : St) v, v ∉ wr (eeC aRe aIm) → v ∈ [fF, fQ, fH, fL, fP, jK, j2, jp1, jp2] → True :=
    fun _ _ _ _ => trivial
  clear hhw
  -- prelude
  have d1 := den_asg_eq (E := E) (σ := σ) (x := j2) (by simp [sf]) (ev_k h2w) h2w
  set σ1 := σ.set j2 2
  have hkρ : k * ρ < 2 ^ E.w := by
    have : k * ρ ≤ P * P := Nat.mul_le_mul hk.le hρ.le
    omega
  have hm := Nat.mod_lt (k * ρ) hP
  have e2 : ev E σ1 (.bin .rem (.bin .sub (.r fP) (.bin .rem (.bin .mul (.r jK) (.r jR)) (.r fP))) (.r fP)) =
      negM P k ρ := by
    have a1 : ev E σ1 (.r fP) = P := ev_r' (by simp [σ1, rP]) hPl
    exact ev_rem (ev_sub a1 (ev_rem (ev_mul (ev_r' (by simp [σ1, rK]) (by omega))
      (ev_r' (by simp [σ1, rR]) (by omega)) hkρ) a1) hm.le hPl) a1
  have hnP : negM P k ρ < P := Nat.mod_lt _ hP
  have d2 := den_asg_eq (E := E) (σ := σ1) (x := eX) (by simp [sf]) e2 (by omega)
  set σ2 := σ1.set eX (negM P k ρ)
  have x2 : FixH E σ2 F L := hx.of (by simp [σ2, σ1]) (by simp [σ2, σ1]) (by simp [σ2, σ1]) (by simp [σ2, σ1])
  obtain ⟨σ3, c3, d3, hc3, h31, h32, hf3, ha3, -⟩ := eeC_den E σ2 aRe aIm F L P (negM P k ρ) x2
    (hT.of_arr (by simp [σ2, σ1])) hAL (by simp [σ2, σ1, rP]) hPw (by simp [σ2]) hnP
  have m3 : ∀ v ∈ [fF, fQ, fH, fL, fP, jK, j2, jN, jp1, jp2], v ∉ wr (eeC aRe aIm) := by
    simp [wr, eeC, expC, expB, cmulC, sdivC]
  have f3 : ∀ v ∈ [fF, fQ, fH, fL, fP, jK, j2, jN, jp1, jp2], σ3.reg v = σ2.reg v :=
    fun v hv => hf3 v (m3 v hv)
  have x3 : FixH E σ3 F L := x2.of (f3 _ (by simp)) (f3 _ (by simp)) (f3 _ (by simp)) (f3 _ (by simp))
  have d4 := den_asg_eq (E := E) (σ := σ3) (x := jp1) (by simp [sf]) (ev_zr h31) (zenc_lt _ _)
  set σ4 := σ3.set jp1 (zenc E.w (eeA F L P (negM P k ρ)).1)
  have d5 := den_asg_eq (E := E) (σ := σ4) (x := jp2) (by simp [sf]) (ev_zr (i := ez2) (z := (eeA F L P (negM P k ρ)).2) (by simp [σ4, h32])) (zenc_lt _ _)
  set σ5 := σ4.set jp2 (zenc E.w (eeA F L P (negM P k ρ)).2)
  have rN5 : σ5.reg jN = l.length := by simp [σ5, σ4, f3 jN (by simp), σ2, σ1, rN]
  have x5 : FixH E σ5 F L := x3.of (by simp [σ5, σ4]) (by simp [σ5, σ4]) (by simp [σ5, σ4]) (by simp [σ5, σ4])
  let I : ℕ → St → Prop := fun i τ => FixH E τ F L ∧ τ.reg fP = P ∧ τ.reg jK = k ∧ τ.reg j2 = 2 ∧
    τ.arr = σ.arr ∧ τ.reg jp1 = zenc E.w (jcA F L P ρ k (l.take i)).1 ∧
    τ.reg jp2 = zenc E.w (jcA F L P ρ k (l.take i)).2
  obtain ⟨τ, c', hr, hc', hI⟩ := rep_inv (E := E) (s := jcB aA aB aRe aIm) (c := jI) (n := jN) (σ := σ5)
    (by rw [rN5]; exact hNw) (103 * L + 160) I
    ⟨x5, by simp [σ5, σ4, f3 fP (by simp), σ2, σ1, rP], by simp [σ5, σ4, f3 jK (by simp), σ2, σ1, rK],
      by simp [σ5, σ4, f3 j2 (by simp), σ2, σ1], by simp [σ5, σ4, ha3, σ2, σ1],
      by simp [σ5, σ4, jcA], by simp [σ5, jcA]⟩
    (by
      intro i hi τ ⟨tx, tP, tK, t2, ta, t1, t1'⟩
      rw [rN5] at hi
      set τ0 := τ.set jI i
      have ei : ev E τ0 (.r jI) = i := ev_r' (by simp [τ0]) (by omega)
      have hi1 : E.A * (i + 1) ≤ 2 ^ (E.w - 1) := le_trans (Nat.mul_le_mul_left _ (by omega)) hAN
      have ga : τ0.arr aA i = l[i].1 := by
        have := hA i (by simpa using hi); simp only [List.getElem_map] at this
        simp [τ0, ta, this]
      have gb : τ0.arr aB i = l[i].2 := by
        have := hB i (by simpa using hi); simp only [List.getElem_map] at this
        simp [τ0, ta, this]
      obtain ⟨ha1, hb1⟩ := hl l[i] (List.getElem_mem hi)
      have hkb : k * l[i].2 ≤ P * P := Nat.mul_le_mul hk.le hb1.le
      have hs : l[i].1 + k * l[i].2 < 2 ^ E.w := by omega
      have e1 : ev E τ0 (.bin .rem (.bin .add (.ld aA (.r jI)) (.bin .mul (.r jK) (.ld aB (.r jI)))) (.r fP)) =
          linM P l[i].1 k l[i].2 := by
        refine ev_rem (ev_add (by rw [ev_ld ei, ga]) (ev_mul (ev_r' (by simp [τ0, tK]) (by omega))
          (by rw [ev_ld ei, gb]) (by omega)) hs) (ev_r' (by simp [τ0, tP]) hPl)
      have hlP : linM P l[i].1 k l[i].2 < P := Nat.mod_lt _ hP
      have s1 := den_asg_eq (E := E) (x := eX) (by simp [sf, ei, hi1]) e1 (by omega)
      set τ1 := τ0.set eX (linM P l[i].1 k l[i].2)
      have y1 : FixH E τ1 F L := tx.of (by simp [τ1, τ0]) (by simp [τ1, τ0]) (by simp [τ1, τ0]) (by simp [τ1, τ0])
      obtain ⟨τ2, c2, s2, hc2, h21, h22, hf2, ha2, -⟩ := eeC_den E τ1 aRe aIm F L P _ y1
        (hT.of_arr (by simp [τ1, τ0, ta])) hAL (by simp [τ1, τ0, tP]) hPw (by simp [τ1]) hlP
      have g2 : ∀ v ∈ [fF, fQ, fH, fL, fP, jK, j2, jN, jp1, jp2], τ2.reg v = τ1.reg v :=
        fun v hv => hf2 v (m3 v hv)
      have y2 : FixH E τ2 F L := y1.of (g2 _ (by simp)) (g2 _ (by simp)) (g2 _ (by simp)) (g2 _ (by simp))
      obtain ⟨gb1, gb2⟩ := expA_bd F hF8 L (linM P l[i].1 k l[i].2 * 2 ^ L / P) hx.hL
      obtain ⟨τ3, c3, s3, hc3, h31, h32, hf3, ha3, -⟩ := hlfC_den E τ2 F (eeA F L P (linM P l[i].1 k l[i].2)) hw
        y2.rQ y2.rH (by rw [g2 j2 (by simp)]; simp [τ1, τ0, t2]) h21 h22 gb1 gb2
      have g3 : ∀ v ∈ [fF, fQ, fH, fL, fP, jK, j2, jN, jp1, jp2], τ3.reg v = τ2.reg v := by
        intro v hv; apply hf3 <;> (simp at hv; omega)
      have y3 : FixH E τ3 F L := y2.of (g3 _ (by simp)) (g3 _ (by simp)) (g3 _ (by simp)) (g3 _ (by simp))
      obtain ⟨hb1', hb2'⟩ := hlf_bd F _ gb1 gb2
      obtain ⟨pb1, pb2⟩ := jcA_take_bd F L P ρ k hP hF8 hx.hL l hD i
      obtain ⟨c4, s4, hc4⟩ := cmulC_den E τ3 jp1 jp2 ez1 ez2 jm1 jm2 F (jcA F L P ρ k (l.take i))
        (hlf F (eeA F L P (linM P l[i].1 k l[i].2))) hw y3.rQ y3.rH
        (by rw [g3 jp1 (by simp), g2 jp1 (by simp)]; simp [τ1, τ0, t1])
        (by rw [g3 jp2 (by simp), g2 jp2 (by simp)]; simp [τ1, τ0, t1']) h31 h32 pb1 pb2 hb1' hb2'
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide)
      have hst := jcA_take_succ F L P ρ k l i hi
      refine ⟨_, _, den_seq s1 (den_seq s2 (den_seq s3 s4)), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp only [ecost_bin, ecost_r, ecost_ld]; omega
      · exact y3.of (by simp) (by simp) (by simp) (by simp)
      · simp [g3 fP (by simp), g2 fP (by simp), τ1, τ0, tP]
      · simp [g3 jK (by simp), g2 jK (by simp), τ1, τ0, tK]
      · simp [g3 j2 (by simp), g2 j2 (by simp), τ1, τ0, t2]
      · simp [ha3, ha2, τ1, τ0, ta]
      · simp [hst]
      · simp [hst])
  have hd : den E (jcC aA aB aRe aIm) σ = (.ok (τ.set jI (σ5.reg jN)), _) :=
    den_seq d1 (den_seq d2 (den_seq d3 (den_seq d4 (den_seq d5 hr))))
  obtain ⟨_, _, _, _, ha, h1, h2⟩ := hI
  rw [rN5, List.take_length] at h1 h2
  rw [rN5] at hc'
  refine ⟨_, _, hd, ?_, by simp [h1], by simp [h2], ?_, by simp [ha], ?_⟩
  · simp only [ecost_bin, ecost_r, ecost_k, cc_two]
    nlinarith
  · intro v hv; exact den_frame (E := E) (jcC aA aB aRe aIm) σ _ (by rw [hd]) v hv
  · exact den_pos (E := E) (jcC aA aB aRe aIm) σ _
      (by simp [jcC, jcB, eeC, hlfC, expC, expB, cmulC, sdivC, noRnd]) (by rw [hd])

end

end SS.Fast.Impl.HL

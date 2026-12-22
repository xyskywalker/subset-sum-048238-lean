import Submission.Fast.HL.HsMath
import Submission.Fast.HL.AlPick
import Submission.Fast.HL.Sort

/-!
# Pillar A Word-RAM Harmonic Sketch Sampler (`HL/HsSketch.lean`)

Implements and proves bit-for-bit + tape-position-exact equivalence for:
1. `hsDrawPhiC` ↔ `drawPhiQ n` (stores `(φ i).val` in `aHsPhi = 3`).
2. `hsLookupWJC` ↔ `lookupWJ F n u` (monotone prefix scan on `aHsWJP[1..n]`).
3. `hsDrawTermC` ↔ `drawHarmTerm (F_hs n) P wt φ s (KaR3 n)` (`pickC aHsPick` + `unifC` + 1-bit `rnd`).
4. `hsSketchC` ↔ `hsSketchProg P wt φ` (populates `aHsSkSg/W/Ph[off .. off + RsNat n s)`).
-/

open Finset SS.Prob SS.Prob.Prog SS.Fast SS.Fast.Det SS.Fast.Harmonic

namespace SS.Fast.Impl.HL

/-! ## 1. `hsDrawPhiC` (`drawPhiQ n`) & `hsLookupWJC` (`lookupWJ F n u`) -/

/-- Sample `φ : Fin n → ZMod (Qmod n)` into `aHsPhi = 3` (`n` random words `% hsQmod`). -/
def hsDrawPhiC : Cm :=
  .rep hkI hsN
    (.seq (.rnd hkX)
      (.sto aHsPhi (.r hkI) (.bin .rem (.r hkX) (.r hsQmod))))

theorem hsDrawPhiC_wfB : wfcB 2300 hsDrawPhiC = true := by decide +kernel

/-- Linear scan `hkJ := lookupWJ F n hkU` on prefix table `aHsWJP[1..n]`. -/
def hsLookupWJC : Cm :=
  .seq (.asg hkJ (.k 1))
    (.rep hkL hsN
      (.ite (.r hkU) (.ld aHsWJP (.bin .add (.r hkL) (.k 1)))
        .skip
        (.asg hkJ (.bin .add (.r hkJ) (.k 1)))))

theorem hsLookupWJC_wfB : wfcB 2300 hsLookupWJC = true := by decide +kernel

/-! ## 2. `hsDrawTermC` (`drawHarmTerm`) & `hsSketchC` (`hsSketchProg`) -/

/-- Body for element `i` when `hkOk = 1` and bit `i` of `hkMask` is `1`. -/
def hsDrawElemC : Cm :=
  .seq (.asg sP (.r hsWJP2))
  (.seq (.asg sM (.r hsWJT))
  (.seq (.asg sK (.r hsKa))
  (.seq unifC
    (.ite (.r sF) (.k 1)
      (.asg hkOk (.k 0))
      (.seq (.rnd hkB)
      (.seq (.asg hkB (.bin .rem (.r hkB) (.k 2)))
      (.seq (.asg hkU (.r sV))
      (.seq hsLookupWJC
      (.seq (.asg hkSg (.bin .rem (.bin .add (.r hkSg) (.bin .rem (.bin .add (.r hkJ) (.k 1)) (.k 2))) (.k 2)))
      (.seq (.asg hkDW (.bin .rem (.bin .mul (.r hkJ) (.ld 2 (.r hkI))) (.r hsP)))
      (.seq (.ite (.r hkB) (.k 1)
              (.asg hkW (.bin .rem (.bin .add (.r hkW) (.r hkDW)) (.r hsP)))
              (.asg hkW (.bin .rem (.bin .add (.r hkW) (.bin .rem (.bin .sub (.r hsP) (.r hkDW)) (.r hsP))) (.r hsP))))
      (.seq (.asg hkDPh (.bin .rem (.bin .mul (.r hkJ) (.ld aHsPhi (.r hkI))) (.r hsQmod)))
            (.ite (.r hkB) (.k 1)
              (.asg hkPh (.bin .rem (.bin .add (.r hkPh) (.r hkDPh)) (.r hsQmod)))
              (.asg hkPh (.bin .rem (.bin .add (.r hkPh) (.bin .rem (.bin .sub (.r hsQmod) (.r hkDPh)) (.r hsQmod))) (.r hsQmod))))))))))))))))

/-- Sample one unscaled harmonic sketch triple `(hkSg, hkW, hkPh)` of degree `hkS`. -/
def hsDrawTermC : Cm :=
  .seq (.asg apN (.r hsN))
  (.seq (.asg apK (.r hsKa))
  (.seq (.asg apm (.r hkS))
  (.seq (pickC aHsPick)
    (.ite (.r apOK) (.k 1)
      (.seq (.asg hkSg (.k 2)) (.seq (.asg hkW (.k 0)) (.asg hkPh (.k 0))))
      (.seq (.asg hkOk (.k 1))
      (.seq (.asg hkSg (.k 0))
      (.seq (.asg hkW (.k 0))
      (.seq (.asg hkPh (.k 0))
      (.seq (.asg hkMask (.r apM))
      (.seq (.rep hkI hsN
              (.ite (.k 0) (.r hkOk)
                (.seq (.asg hkBit (.bin .rem (.bin .shr (.r hkMask) (.r hkI)) (.k 2)))
                  (.ite (.k 0) (.r hkBit) hsDrawElemC .skip))
                .skip))
            (.ite (.r hkOk) (.k 1)
              (.seq (.asg hkSg (.k 2)) (.seq (.asg hkW (.k 0)) (.asg hkPh (.k 0))))
              .skip)))))))))))

/-- Draw all unscaled harmonic sketches for `s = 0 .. hsSMax` into `aHsSkSg/W/Ph`. -/
def hsSketchC : Cm :=
  .seq (.asg hkSM1 (.bin .add (.r hsSMax) (.k 1)))
    (.rep hkS hkSM1
      (.seq (.asg hkR (.ld aHsRs (.r hkS)))
      (.seq (.asg hkOff (.ld aHsSkOff (.r hkS)))
        (.rep hkT hkR
          (.seq hsDrawTermC
          (.seq (.sto aHsSkSg (.bin .add (.r hkOff) (.r hkT)) (.r hkSg))
          (.seq (.sto aHsSkW (.bin .add (.r hkOff) (.r hkT)) (.r hkW))
                (.sto aHsSkPh (.bin .add (.r hkOff) (.r hkT)) (.r hkPh)))))))))

theorem hsDrawElemC_wfB : wfcB 2300 hsDrawElemC = true := by decide +kernel
theorem hsDrawTermC_wfB : wfcB 2300 hsDrawTermC = true := by decide +kernel
theorem hsSketchC_wfB : wfcB 2300 hsSketchC = true := by decide +kernel

/-! ## 3. Exact `runP` & Execution Lemmas -/

section
variable (E : Env) (ρw : ℕ → BitVec E.w) (hρ : ∀ r, (ρw r).toNat = E.ρ r)

/-- Exact `runP` unfolding of `drawPhiList`. -/
private lemma runP_drawPhiList (L : ℕ) : ∀ (k p : ℕ),
    (runP (drawPhiList (w := E.w) L k) ρw p).2 = p + k ∧
    (runP (drawPhiList (w := E.w) L k) ρw p).1.length = k ∧
    ∀ i < k, (runP (drawPhiList (w := E.w) L k) ρw p).1.getD i 0 = (ρw (p + i)).toNat % 2 ^ L
  | 0, p => by simp [drawPhiList, runP]
  | k + 1, p => by
    obtain ⟨hp, hlen, hget⟩ := runP_drawPhiList L k (p + 1)
    have hstep : runP (drawPhiList (w := E.w) L (k + 1)) ρw p =
        ((ρw p).toNat % 2 ^ L :: (runP (drawPhiList (w := E.w) L k) ρw (p + 1)).1,
         (runP (drawPhiList (w := E.w) L k) ρw (p + 1)).2) := by
      simp [drawPhiList, lowBits, word, runP_bind, runP]
    rw [hstep]
    refine ⟨by omega, by simp [hlen], ?_⟩
    intro i hi
    cases i with
    | zero => simp
    | succ j =>
      simp only [List.getD_cons_succ, hget j (by omega)]
      rw [show p + 1 + j = p + (j + 1) by omega]

include hρ in
theorem hsDrawPhiC_den (σ : St) (n : ℕ) (hAn : E.A * (n + 1) ≤ 2 ^ (E.w - 1))
    (hNw : n < 2 ^ E.w) (hQ_lt : Qmod n < 2 ^ E.w) (hρw : ∀ p, E.ρ p < 2 ^ E.w)
    (rN : σ.reg hsN = n) (rQm : σ.reg hsQmod = Qmod n) :
    ∃ τ c, den E hsDrawPhiC σ = (.ok τ, c) ∧ c ≤ 20 * n + 5 ∧
      τ.pos = (runP (drawPhiQ (w := E.w) n) ρw σ.pos).2 ∧
      (∀ i : Fin n, τ.arr aHsPhi i.val = ((runP (drawPhiQ (w := E.w) n) ρw σ.pos).1 i).val) ∧
      (∀ y, y ∉ wr hsDrawPhiC → τ.reg y = σ.reg y) ∧
      (∀ a, a ≠ aHsPhi → τ.arr a = σ.arr a) := by
  let L := 4 * (Nat.log2 n + 1)
  have hQeq : Qmod n = 2 ^ L := rfl
  let I : ℕ → St → Prop := fun k τ =>
    τ.pos = σ.pos + k ∧ τ.reg hsQmod = Qmod n ∧
    (∀ j < k, τ.arr aHsPhi j = E.ρ (σ.pos + j) % Qmod n) ∧
    (∀ a, a ≠ aHsPhi → τ.arr a = σ.arr a)
  obtain ⟨τ, c, hd, hc, hI⟩ := rep_inv (E := E)
    (s := .seq (.rnd hkX) (.sto aHsPhi (.r hkI) (.bin .rem (.r hkX) (.r hsQmod))))
    (c := hkI) (n := hsN) (σ := σ) (by rw [rN]; exact hNw) 17 I
    ⟨by omega, rQm, fun _ h => absurd h (Nat.not_lt_zero _), fun _ _ => rfl⟩ (by
      intro k hk τ ⟨hPos, rQmτ, hPhi, hOth⟩
      rw [rN] at hk
      set τ0 := τ.set hkI k
      have hpos0 : τ0.pos = σ.pos + k := hPos
      have hρk : E.ρ τ0.pos < 2 ^ E.w := hρw _
      have s1 : den E (.rnd hkX) τ0 = (.ok ((τ0.set hkX (E.ρ τ0.pos)).adv), 1) := by
        simp [den]
      set τ1 := (τ0.set hkX (E.ρ τ0.pos)).adv
      have hAk : E.A * (k + 1) ≤ 2 ^ (E.w - 1) := le_trans (Nat.mul_le_mul_left _ (by omega)) hAn
      have eRem : ev E τ1 (.bin .rem (.r hkX) (.r hsQmod)) = E.ρ (σ.pos + k) % Qmod n := by
        rw [← hpos0]
        exact ev_rem (ev_r' (by simp [τ1]) hρk) (ev_r' (by simp [τ1, τ0, rQmτ]) hQ_lt)
      have s2 := den_sto_eq (E := E) (σ := τ1) (a := aHsPhi) (i := .r hkI)
        (v := .bin .rem (.r hkX) (.r hsQmod)) (by simp [sf]) (by simp [sf])
        (ev_r' (show τ1.reg hkI = k by simp [τ1, τ0]) (by omega)) eRem hAk
      refine ⟨_, _, den_seq s1 s2, by simp [ecost_bin, ecost_r],
        by simp [τ1, St.adv_pos, hpos0]; omega, by simp [τ1, τ0, rQmτ], ?_, ?_⟩
      · intro j hj
        by_cases hjk : j = k
        · subst hjk; simp [St.setA_arr]
        · simp only [St.setA_arr, hjk, and_false, ite_false]; exact hPhi j (by omega)
      · intro a ha; funext idx; simp [τ1, τ0, St.setA_arr, ha, congrFun (hOth a ha) idx])
  rw [rN] at hc hI
  have hrun := runP_drawPhiList E ρw L n σ.pos
  have hrunQ : (runP (drawPhiQ (w := E.w) n) ρw σ.pos).2 = σ.pos + n ∧
      ∀ i : Fin n, ((runP (drawPhiQ (w := E.w) n) ρw σ.pos).1 i).val = E.ρ (σ.pos + i.val) % Qmod n := by
    simp only [drawPhiQ, runP_bind, runP_ret]
    refine ⟨hrun.1, fun i => ?_⟩
    rw [hrun.2.2 i.val i.isLt, hρ, ← hQeq]
    exact ZMod.val_natCast_of_lt (Nat.mod_lt _ (NeZero.pos _))
  have hd' : den E hsDrawPhiC σ = (.ok (τ.set hkI n), c) := by simpa [hsDrawPhiC, rN] using hd
  refine ⟨τ.set hkI n, c, hd', by omega,
    by simpa [hrunQ.1] using hI.1, fun i => by rw [hrunQ.2 i]; exact hI.2.2.1 i.val i.isLt,
    fun y hy => den_frame hsDrawPhiC σ _ (by rw [hd']) y hy,
    fun a ha => hI.2.2.2 a ha⟩

theorem hsLookupWJC_den (σ : St) (F n u : ℕ) (hw : 1 ≤ E.w)
    (hAn : E.A * (n + 2) ≤ 2 ^ (E.w - 1)) (hNw : n + 1 < 2 ^ E.w) (hUw : u < 2 ^ E.w)
    (rN : σ.reg hsN = n) (rU : σ.reg hkU = u)
    (hWJP : ∀ j ≤ n, σ.arr aHsWJP j = wJPref F j) (hWJP_w : wJPref F n < 2 ^ E.w) :
    ∃ τ c, den E hsLookupWJC σ = (.ok τ, c) ∧ c ≤ 30 * n + 10 ∧
      τ.reg hkJ = lookupWJ F n u ∧
      (∀ y, y ∉ wr hsLookupWJC → τ.reg y = σ.reg y) ∧ τ.arr = σ.arr ∧ τ.pos = σ.pos := by
  have h1w : 1 < 2 ^ E.w := Nat.one_lt_two_pow (by omega)
  have d0 := den_asg_eq (E := E) (σ := σ) (x := hkJ) (e := .k 1) (by simp [sf]) (ev_k h1w) h1w
  set σ0 := σ.set hkJ 1
  let cnt : ℕ → ℕ := fun k => ((List.range k).filter (fun j0 => decide (wJPref F (j0 + 1) ≤ u))).length + 1
  have hcnt_le : ∀ k ≤ n, cnt k ≤ n + 1 := fun k hk => by
    dsimp only [cnt]
    have h1 := List.length_filter_le (fun j0 => decide (wJPref F (j0 + 1) ≤ u)) (List.range k)
    rw [List.length_range] at h1; omega
  let body := Cm.ite (.r hkU) (.ld aHsWJP (.bin .add (.r hkL) (.k 1)))
    .skip (.asg hkJ (.bin .add (.r hkJ) (.k 1)))
  let I : ℕ → St → Prop := fun k τ =>
    τ.reg hkJ = cnt k ∧ τ.reg hkU = u ∧ τ.arr = σ.arr ∧ τ.pos = σ.pos
  have rN0 : σ0.reg hsN = n := by simp [σ0, rN]
  obtain ⟨τ1, c1, d1, hc1, hI1⟩ := rep_inv (E := E) (s := body) (c := hkL) (n := hsN) (σ := σ0)
    (by rw [rN0]; omega) 25 I ⟨by simp [σ0, cnt], by simp [σ0, rU], rfl, rfl⟩ (by
      intro k hk τ ⟨hJ, hU, hArr, hPos⟩
      rw [rN0] at hk
      set τ0 := τ.set hkL k
      have hk1w : k + 1 < 2 ^ E.w := by omega
      have ek1 : ev E τ0 (.bin .add (.r hkL) (.k 1)) = k + 1 :=
        ev_add (ev_r' (by simp [τ0]) (by omega)) (ev_k h1w) hk1w
      have hAk : E.A * (k + 1 + 1) ≤ 2 ^ (E.w - 1) := le_trans (Nat.mul_le_mul_left _ (by omega)) hAn
      have hsf_ld : sf E τ0 (.ld aHsWJP (.bin .add (.r hkL) (.k 1))) = true := by
        simp [sf, ek1, hAk]
      have eld : ev E τ0 (.ld aHsWJP (.bin .add (.r hkL) (.k 1))) = wJPref F (k + 1) := by
        rw [ev_ld ek1, show τ0.arr = σ.arr from hArr, hWJP (k + 1) hk]
      have eU : ev E τ0 (.r hkU) = u := ev_r' (by simp [τ0, hU]) hUw
      have hstep : cnt (k + 1) = if u < wJPref F (k + 1) then cnt k else cnt k + 1 := by
        dsimp only [cnt]; rw [List.range_succ, List.filter_append, List.length_append]
        by_cases hlt : u < wJPref F (k + 1)
        · have hf : ¬ wJPref F (k + 1) ≤ u := by omega
          simp [hlt, hf]
        · have hf : wJPref F (k + 1) ≤ u := by omega
          simp [hlt, hf]
      by_cases hlt : u < wJPref F (k + 1)
      · have hd : den E body τ0 = (.ok τ0,
            ecost (.r hkU) + ecost (.ld aHsWJP (.bin .add (.r hkL) (.k 1))) + 1 + 0) := by
          rw [den_ite_lt (by simp [sf]) hsf_ld eU eld hlt]; simp [den]
        refine ⟨τ0, _, hd, by simp [ecost_bin, ecost_ld, ecost_r, ecost_k, cc_one],
          by rw [hstep, if_pos hlt]; simp [τ0, hJ], by simp [τ0, hU], hArr, hPos⟩
      · have hJk_lt : cnt k + 1 < 2 ^ E.w := by
          have : cnt k ≤ k + 1 := by
            dsimp only [cnt]
            have := List.length_filter_le (fun j0 => decide (wJPref F (j0 + 1) ≤ u)) (List.range k)
            rw [List.length_range] at this; omega
          omega
        have s1 := den_asg_eq (E := E) (σ := τ0) (x := hkJ) (e := .bin .add (.r hkJ) (.k 1)) (by simp [sf])
          (ev_add (ev_r' (by simp [τ0, hJ]) (by omega)) (ev_k h1w) hJk_lt) hJk_lt
        have hd : den E body τ0 = (.ok (τ0.set hkJ (cnt k + 1)),
            ecost (.r hkU) + ecost (.ld aHsWJP (.bin .add (.r hkL) (.k 1))) + 2 +
              (ecost (.bin .add (.r hkJ) (.k 1)) + 1)) := by
          rw [den_ite_ge (by simp [sf]) hsf_ld eU eld hlt, s1]
        refine ⟨_, _, hd, by simp [ecost_bin, ecost_ld, ecost_r, ecost_k, cc_one],
          by rw [hstep, if_neg hlt]; simp, by simp [τ0, hU], hArr, hPos⟩)
  rw [rN0] at hc1 hI1
  set τ2 := τ1.set hkL n
  have hd : den E hsLookupWJC σ = (.ok τ2, _) := den_seq d0 (by simpa [rN0] using d1)
  refine ⟨τ2, _, hd, by simp [ecost_k, cc_one]; omega,
    by simpa [τ2, cnt, lookupWJ] using hI1.1,
    fun y hy => den_frame hsLookupWJC σ _ (by rw [hd]) y hy,
    by simpa [τ2] using hI1.2.2.1, by simpa [τ2] using hI1.2.2.2⟩

/-- Right-to-left vs left-to-right accumulation equivalence for `drawHarmForElems`. -/
private lemma drawHarmForElems_append {n : ℕ} (F P : ℕ) (wt : Fin n → ℕ) (φ : Fin n → ZMod (Qmod n)) (Ka : ℕ)
    (hP : 0 < P) :
    ∀ (l1 l2 : List ℕ) (p : ℕ),
      runP (drawHarmForElems (w := E.w) F P wt φ Ka (l1 ++ l2)) ρw p =
      match runP (drawHarmForElems (w := E.w) F P wt φ Ka l1) ρw p with
      | (none, q1) => (none, q1)
      | (some (sg1, W1, Φ1), q1) =>
        match runP (drawHarmForElems (w := E.w) F P wt φ Ka l2) ρw q1 with
        | (none, q2) => (none, q2)
        | (some (sg2, W2, Φ2), q2) =>
          (some (xor sg1 sg2, (W1 + W2) % P, (Φ1 + Φ2) % Qmod n), q2) := by
  have hQ : 0 < Qmod n := NeZero.pos _
  intro l1; induction l1 with
  | nil =>
    intro l2 p
    simp only [List.nil_append, drawHarmForElems, runP_ret]
    rcases h2 : runP (drawHarmForElems (w := E.w) F P wt φ Ka l2) ρw p with ⟨o2, q2⟩
    rcases o2 with _ | ⟨sg2, W2, Φ2⟩
    · rfl
    · -- Need `W2 < P` and `Φ2 < Qmod n` from `drawHarmForElems`!
      have hlt : ∀ (l : List ℕ) (r : ℕ) (sg : Bool) (W Φ : ℕ) (q : ℕ),
          runP (drawHarmForElems (w := E.w) F P wt φ Ka l) ρw r = (some (sg, W, Φ), q) →
          W < P ∧ Φ < Qmod n := by
        intro l; induction l with
        | nil => intro r sg W Φ q h; simp [drawHarmForElems, runP] at h; rcases h with ⟨⟨_, rfl, rfl⟩, _⟩; exact ⟨hP, hQ⟩
        | cons a rest _ =>
          intro r sg W Φ q h
          simp only [drawHarmForElems, runP_bind] at h
          rcases h1 : runP (drawHarmElem (w := E.w) F n Ka) ρw r with ⟨_ | ⟨_, _, _⟩, q'⟩
          · rw [h1] at h; simp [runP] at h
          · rw [h1] at h; simp only [runP_bind] at h
            rcases h2 : runP (drawHarmForElems (w := E.w) F P wt φ Ka rest) ρw q' with ⟨_ | ⟨_, _, _⟩, q''⟩
            · rw [h2] at h; simp [runP] at h
            · rw [h2] at h; simp only [runP_ret, Prod.mk.injEq, Option.some.injEq] at h
              rcases h with ⟨⟨_, rfl, rfl⟩, _⟩
              exact ⟨Nat.mod_lt _ hP, Nat.mod_lt _ hQ⟩
      obtain ⟨hW2, hΦ2⟩ := hlt l2 p sg2 W2 Φ2 q2 h2
      simp [Nat.mod_eq_of_lt hW2, Nat.mod_eq_of_lt hΦ2]
  | cons a rest ih =>
    intro l2 p
    simp only [List.cons_append, drawHarmForElems, runP_bind]
    rcases h1 : runP (drawHarmElem (w := E.w) F n Ka) ρw p with ⟨_ | ⟨sgn, j, b⟩, q0⟩
    · simp [runP]
    · simp only [runP_bind, ih l2 q0]
      rcases h2 : runP (drawHarmForElems (w := E.w) F P wt φ Ka rest) ρw q0 with ⟨_ | ⟨sg1, W1, Φ1⟩, q1⟩
      · simp [runP]
      · simp only [runP_ret]
        rcases h3 : runP (drawHarmForElems (w := E.w) F P wt φ Ka l2) ρw q1 with ⟨_ | ⟨sg2, W2, Φ2⟩, q2⟩
        · simp [runP]
        · simp only [runP_ret, Prod.mk.injEq, Option.some.injEq]
          refine ⟨⟨?_, ?_, ?_⟩, trivial⟩
          · cases sg1 <;> cases sg2 <;> cases sgn <;> rfl
          · simp only [Nat.add_mod_mod, Nat.mod_add_mod]; congr 1; omega
          · simp only [Nat.add_mod_mod, Nat.mod_add_mod]; congr 1; omega

include hρ in
/-- Single-element step `hsDrawElemC` matches `drawHarmElem` and updates `(hkOk, hkSg, hkW, hkPh)`. -/
theorem hsDrawElemC_den (σ : St) {n : ℕ} (F P Ka : ℕ) (wt : Fin n → ℕ) (φ : Fin n → ZMod (Qmod n))
    (i : Fin n) (sg_in : Bool) (W_in Φ_in : ℕ)
    (hw : 2 ≤ E.w) (hP : 0 < P) (hAn : E.A * (n + 2) ≤ 2 ^ (E.w - 1))
    (hNw : n + 1 < 2 ^ E.w) (hKaw : Ka < 2 ^ E.w) (hWJT_w : wJ_tot F n < 2 ^ E.w)
    (hWJP2_lt : bitsFor (wJ_tot F n) < E.w) (hPw : 2 * P < 2 ^ E.w) (hQw : 2 * Qmod n < 2 ^ E.w)
    (hNPw : (n + 1) * P < 2 ^ E.w) (hNQw : (n + 1) * Qmod n < 2 ^ E.w)
    (hW_lt : W_in < P) (hΦ_lt : Φ_in < Qmod n) (hρw : ∀ p, E.ρ p < 2 ^ E.w)
    (rN : σ.reg hsN = n) (rP : σ.reg hsP = P) (rQm : σ.reg hsQmod = Qmod n)
    (rWJT : σ.reg hsWJT = wJ_tot F n) (rWJP2 : σ.reg hsWJP2 = 2 ^ bitsFor (wJ_tot F n))
    (rKa : σ.reg hsKa = Ka) (rIk : σ.reg hkI = i.val)
    (rOk : σ.reg hkOk = 1) (rSg : σ.reg hkSg = if sg_in then 1 else 0)
    (rW : σ.reg hkW = W_in) (rPh : σ.reg hkPh = Φ_in)
    (hWJP : ∀ j ≤ n, σ.arr aHsWJP j = wJPref F j)
    (hWt : ∀ k : Fin n, σ.arr 2 k.val = wt k % P)
    (hPhi : ∀ k : Fin n, σ.arr aHsPhi k.val = (φ k).val) :
    ∃ τ c, den E hsDrawElemC σ = (.ok τ, c) ∧ c ≤ 25 * Ka + 35 * n + 150 ∧
      τ.pos = (runP (drawHarmElem (w := E.w) F n Ka) ρw σ.pos).2 ∧
      (match (runP (drawHarmElem (w := E.w) F n Ka) ρw σ.pos).1 with
       | none => τ.reg hkOk = 0
       | some (sgn, j, b) =>
         let deltaW := if b = 0 then (j * wt i) % P else (P - (j * wt i) % P) % P
         let deltaΦ := if b = 0 then (j * (φ i).val) % Qmod n else (Qmod n - (j * (φ i).val) % Qmod n) % Qmod n
         τ.reg hkOk = 1 ∧ τ.reg hkSg = (if xor sg_in sgn then 1 else 0) ∧
         τ.reg hkW = (W_in + deltaW) % P ∧ τ.reg hkPh = (Φ_in + deltaΦ) % Qmod n) ∧
      (∀ y, y ∉ wr hsDrawElemC → τ.reg y = σ.reg y) ∧ τ.arr = σ.arr := by
  have h1w : 1 < 2 ^ E.w := Nat.one_lt_two_pow (by omega)
  have h2w : 2 < 2 ^ E.w := lt_of_lt_of_le (by norm_num : 2 < 2 ^ 2) (Nat.pow_le_pow_right (by norm_num) hw)
  have hWJP2_w : 2 ^ bitsFor (wJ_tot F n) < 2 ^ E.w := Nat.pow_lt_pow_right (by norm_num) hWJP2_lt
  have hQpos : 0 < Qmod n := NeZero.pos _
  -- Setup and run `unifC`
  have d0 := den_asg_eq (E := E) (σ := σ) (x := sP) (e := .r hsWJP2) (by simp [sf]) (ev_r' rWJP2 hWJP2_w) hWJP2_w
  set σ0 := σ.set sP (2 ^ bitsFor (wJ_tot F n))
  have d1 := den_asg_eq (E := E) (σ := σ0) (x := sM) (e := .r hsWJT) (by simp [sf]) (ev_r' (by simp [σ0, rWJT]) hWJT_w) hWJT_w
  set σ1 := σ0.set sM (wJ_tot F n)
  have d2 := den_asg_eq (E := E) (σ := σ1) (x := sK) (e := .r hsKa) (by simp [sf]) (ev_r' (by simp [σ1, σ0, rKa]) hKaw) hKaw
  set σ2 := σ1.set sK Ka
  obtain ⟨σ3, c3, d3, hc3, hPos3, hF3, hV3⟩ :=
    unifC_den E ρw hρ σ2 (wJ_tot F n) (bitsFor (wJ_tot F n)) Ka (by simp [σ2, σ1, σ0]) hWJP2_lt
      (by simp [σ2, σ1]) hWJT_w (by simp [σ2]) hKaw hρw
  have hFr3 := den_frame unifC σ2 σ3 (by rw [d3])
  have hArr3 : σ3.arr = σ.arr := by rw [den_arr unifC σ2 σ3 (by simp [unifC, unifB, noSto]) (by rw [d3])]; rfl
  have hKeepU : ∀ v ∈ [hsN, hsP, hsQmod, hkI, hkOk, hkSg, hkW, hkPh], v ∉ wr unifC := by
    simp [wr, unifC, unifB]
  have f3 : ∀ v ∈ [hsN, hsP, hsQmod, hkI, hkOk, hkSg, hkW, hkPh], σ3.reg v = σ.reg v := fun v hv => by
    rw [hFr3 v (hKeepU v hv)]; simp [σ2, σ1, σ0]; rcases (by simpa using hv : v = hsN ∨ v = hsP ∨ v = hsQmod ∨ v = hkI ∨ v = hkOk ∨ v = hkSg ∨ v = hkW ∨ v = hkPh) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  rcases hu : runP (unifCapped (w := E.w) (wJ_tot F n) (bitsFor (wJ_tot F n)) Ka) ρw σ.pos with ⟨ou, q1⟩
  have hpos2 : σ2.pos = σ.pos := rfl
  rw [hpos2, hu] at hPos3 hF3 hV3
  rcases ou with _ | u
  · -- `none` branch: `sF = 0 < 1` → set `hkOk := 0`
    simp only [Option.isSome_none, Bool.false_eq_true, ite_false] at hF3
    have d4 := den_asg_eq (E := E) (σ := σ3) (x := hkOk) (e := .k 0) (by simp [sf]) (ev_k (by omega)) (by omega)
    have hd : den E hsDrawElemC σ = (.ok (σ3.set hkOk 0),
        ecost (.r hsWJP2) + 1 + (ecost (.r hsWJT) + 1 + (ecost (.r hsKa) + 1 + (c3 +
          (ecost (.r sF) + ecost (.k 1) + 1 + (ecost (.k 0) + 1)))))) := by
      unfold hsDrawElemC
      rw [den_seq_ok d0, den_seq_ok d1, den_seq_ok d2, den_seq_ok d3,
        den_ite_lt (by simp [sf]) (by simp [sf]) (ev_r' hF3 (by omega)) (ev_k h1w) (by omega), d4]
    refine ⟨σ3.set hkOk 0, _, hd, by simp [ecost_r, ecost_k, cc_zero, cc_one]; omega, ?_, ?_,
      fun y hy => den_frame hsDrawElemC σ _ (by rw [hd]) y hy, hArr3⟩
    · simp [drawHarmElem, runP_bind, hu, hPos3]
    · simp [drawHarmElem, runP_bind, hu]
  · -- `some u` branch: `sF = 1 ≥ 1`
    simp only [Option.isSome_some, ite_true] at hF3
    have hu_lt : u < wJ_tot F n := runP_unifCapped_lt E ρw (wJ_tot F n) (bitsFor (wJ_tot F n)) Ka σ.pos u (by rw [hu])
    have hV_eq : σ3.reg sV = u := hV3 u rfl
    have hρq1 : E.ρ q1 < 2 ^ E.w := hρw q1
    set b := E.ρ q1 % 2
    have hb_lt : b < 2 := Nat.mod_lt _ (by norm_num)
    have s4 : den E (.rnd hkB) σ3 = (.ok ((σ3.set hkB (E.ρ q1)).adv), 1) := by
      simp only [den, hPos3]
    set σ4 := (σ3.set hkB (E.ρ q1)).adv
    have s5 := den_asg_eq (E := E) (σ := σ4) (x := hkB) (e := .bin .rem (.r hkB) (.k 2)) (by simp [sf])
      (ev_rem (ev_r' (by simp [σ4]) hρq1) (ev_k h2w)) (by omega)
    set σ5 := σ4.set hkB b
    have s6 := den_asg_eq (E := E) (σ := σ5) (x := hkU) (e := .r sV) (by simp [sf])
      (ev_r' (show σ5.reg sV = u by simp [σ5, σ4, hV_eq]) (by omega)) (by omega)
    set σ6 := σ5.set hkU u
    obtain ⟨σ7, c7, s7, hc7, hJ7, hFr7, hArr7, hPos7⟩ :=
      hsLookupWJC_den E σ6 F n u (by omega) hAn hNw (by omega)
        (by simp [σ6, σ5, σ4, f3 hsN (by simp), rN]) (by simp [σ6])
        (fun j hj => by rw [show σ6.arr = σ.arr from hArr3]; exact hWJP j hj)
        (by rwa [wJPref_eq_wJ_tot])
    have hKeepL : ∀ v ∈ [hsN, hsP, hsQmod, hkI, hkOk, hkSg, hkW, hkPh, hkB], v ∉ wr hsLookupWJC := by
      simp [wr, hsLookupWJC]
    have f7 : ∀ v ∈ [hsN, hsP, hsQmod, hkI, hkOk, hkSg, hkW, hkPh], σ7.reg v = σ.reg v := fun v hv => by
      have hv' : v ∈ [hsN, hsP, hsQmod, hkI, hkOk, hkSg, hkW, hkPh, hkB] := by
        rcases (by simpa using hv : v = hsN ∨ v = hsP ∨ v = hsQmod ∨ v = hkI ∨ v = hkOk ∨ v = hkSg ∨ v = hkW ∨ v = hkPh) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
      rw [hFr7 v (hKeepL v hv')]
      simp only [σ6, σ5, σ4, St.adv_reg, St.set_reg]
      rcases (by simpa using hv : v = hsN ∨ v = hsP ∨ v = hsQmod ∨ v = hkI ∨ v = hkOk ∨ v = hkSg ∨ v = hkW ∨ v = hkPh) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        exact f3 _ (by simp)
    have rB7 : σ7.reg hkB = b := by rw [hFr7 hkB (hKeepL hkB (by simp))]; simp [σ6, σ5]
    set j := lookupWJ F n u
    have hj_le : j ≤ n := by
      unfold j lookupWJ
      have hn1 : 1 ≤ n := by
        rcases Nat.eq_zero_or_pos n with rfl | hp
        · simp [wJ_tot] at hu_lt
        · exact hp
      have hlt_len : ((List.range n).filter (fun j0 => decide (wJPref F (j0 + 1) ≤ u))).length < (List.range n).length := by
        rw [List.length_filter_lt_length_iff_exists]
        refine ⟨n - 1, List.mem_range.mpr (by omega), ?_⟩
        rw [show n - 1 + 1 = n by omega, wJPref_eq_wJ_tot]
        simp [not_le.mpr hu_lt]
      rw [List.length_range] at hlt_len; omega
    have hj_lt : j < 2 ^ E.w := by omega
    have hj1_lt : j + 1 < 2 ^ E.w := by omega
    -- Update `hkSg`
    set sgn : Bool := decide ((j + 1) % 2 = 1)
    have hsg_eq : ((if sg_in then 1 else 0) + (j + 1) % 2) % 2 = if xor sg_in sgn then 1 else 0 := by
      dsimp only [sgn]
      have hmod2 : (j + 1) % 2 = 0 ∨ (j + 1) % 2 = 1 := by omega
      rcases hmod2 with h0 | h0 <;> cases sg_in <;> simp [h0]
    have eSg : ev E σ7 (.bin .rem (.bin .add (.r hkSg) (.bin .rem (.bin .add (.r hkJ) (.k 1)) (.k 2))) (.k 2)) =
        if xor sg_in sgn then 1 else 0 := by
      rw [← hsg_eq]
      exact ev_rem (ev_add (ev_r' (by rw [f7 hkSg (by simp), rSg]) (by split_ifs <;> omega))
        (ev_rem (ev_add (ev_r' hJ7 hj_lt) (ev_k h1w) hj1_lt) (ev_k h2w)) (by split_ifs <;> omega)) (ev_k h2w)
    have s8 := den_asg_eq (E := E) (σ := σ7) (x := hkSg) (by simp [sf]) eSg (by split_ifs <;> omega)
    set σ8 := σ7.set hkSg (if xor sg_in sgn then 1 else 0)
    -- Update `hkW`
    have hAi : E.A * (i.val + 1) ≤ 2 ^ (E.w - 1) := le_trans (Nat.mul_le_mul_left _ (by omega)) hAn
    have eI8 : ev E σ8 (.r hkI) = i.val := ev_r' (by simp [σ8, f7 hkI (by simp), rIk]) (by omega)
    have hwt8 : σ8.arr 2 i.val = wt i % P := by rw [show σ8.arr = σ.arr from by simp [σ8, hArr7, σ6, σ5, σ4, hArr3]]; exact hWt i
    have hjwt_lt : j * (wt i % P) < 2 ^ E.w := lt_of_le_of_lt (Nat.mul_le_mul (by omega : j ≤ n + 1) (Nat.mod_lt _ hP).le) hNPw
    have hjwt_eq : (j * (wt i % P)) % P = (j * wt i) % P := by rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
    set dw := (j * wt i) % P
    have hdw_lt : dw < P := Nat.mod_lt _ hP
    have eDW : ev E σ8 (.bin .rem (.bin .mul (.r hkJ) (.ld 2 (.r hkI))) (.r hsP)) = dw := by
      rw [← hjwt_eq]
      exact ev_rem (ev_mul (ev_r' (by simp [σ8, hJ7]) hj_lt) (by rw [ev_ld eI8, hwt8]) hjwt_lt)
        (ev_r' (by simp [σ8, f7 hsP (by simp), rP]) (by omega))
    have s9 := den_asg_eq (E := E) (σ := σ8) (x := hkDW) (by simp [sf, eI8, hAi]) eDW (by omega)
    set σ9 := σ8.set hkDW dw
    set dW_eff := if b = 0 then dw else (P - dw) % P
    have hdWe_lt : dW_eff < P := by dsimp only [dW_eff]; split_ifs; exact hdw_lt; exact Nat.mod_lt _ hP
    have s10_ex : ∃ c10, den E (.ite (.r hkB) (.k 1)
        (.asg hkW (.bin .rem (.bin .add (.r hkW) (.r hkDW)) (.r hsP)))
        (.asg hkW (.bin .rem (.bin .add (.r hkW) (.bin .rem (.bin .sub (.r hsP) (.r hkDW)) (.r hsP))) (.r hsP)))) σ9 =
        (.ok (σ9.set hkW ((W_in + dW_eff) % P)), c10) ∧ c10 ≤ 30 := by
      have rB9 : σ9.reg hkB = b := by simp [σ9, σ8, rB7]
      have rW9 : σ9.reg hkW = W_in := by simp [σ9, σ8, f7 hkW (by simp), rW]
      have rP9 : σ9.reg hsP = P := by simp [σ9, σ8, f7 hsP (by simp), rP]
      by_cases hb0 : b = 0
      · have hsub := den_asg_eq (E := E) (σ := σ9) (x := hkW)
          (e := .bin .rem (.bin .add (.r hkW) (.r hkDW)) (.r hsP)) (by simp [sf])
          (ev_rem (ev_add (ev_r' rW9 (by omega)) (ev_r' (show σ9.reg hkDW = dw by simp [σ9]) (by omega)) (by omega)) (ev_r' rP9 (by omega)))
          (lt_trans (Nat.mod_lt _ hP) (by omega))
        have hdW : dW_eff = dw := by dsimp only [dW_eff]; exact if_pos hb0
        have hite : den E (.ite (.r hkB) (.k 1)
            (.asg hkW (.bin .rem (.bin .add (.r hkW) (.r hkDW)) (.r hsP)))
            (.asg hkW (.bin .rem (.bin .add (.r hkW) (.bin .rem (.bin .sub (.r hsP) (.r hkDW)) (.r hsP))) (.r hsP)))) σ9 =
            (.ok (σ9.set hkW ((W_in + dW_eff) % P)),
              ecost (.r hkB) + ecost (.k 1) + 1 + (ecost (.bin .rem (.bin .add (.r hkW) (.r hkDW)) (.r hsP)) + 1)) := by
          rw [den_ite_lt (by simp [sf]) (by simp [sf]) (ev_r' rB9 (by omega)) (ev_k h1w) (by omega), hdW, hsub]
        exact ⟨_, hite, by simp [ecost_bin, ecost_r, ecost_k, cc_one]⟩
      · have hsub := den_asg_eq (E := E) (σ := σ9) (x := hkW)
          (e := .bin .rem (.bin .add (.r hkW) (.bin .rem (.bin .sub (.r hsP) (.r hkDW)) (.r hsP))) (.r hsP)) (by simp [sf])
          (ev_rem (ev_add (ev_r' rW9 (by omega))
            (ev_rem (ev_sub (ev_r' rP9 (by omega)) (ev_r' (show σ9.reg hkDW = dw by simp [σ9]) (by omega)) hdw_lt.le (by omega)) (ev_r' rP9 (by omega)))
            (by have := Nat.mod_lt (P - dw) hP; omega)) (ev_r' rP9 (by omega)))
          (lt_trans (Nat.mod_lt _ hP) (by omega))
        have hdW : dW_eff = (P - dw) % P := by dsimp only [dW_eff]; exact if_neg hb0
        have hite : den E (.ite (.r hkB) (.k 1)
            (.asg hkW (.bin .rem (.bin .add (.r hkW) (.r hkDW)) (.r hsP)))
            (.asg hkW (.bin .rem (.bin .add (.r hkW) (.bin .rem (.bin .sub (.r hsP) (.r hkDW)) (.r hsP))) (.r hsP)))) σ9 =
            (.ok (σ9.set hkW ((W_in + dW_eff) % P)),
              ecost (.r hkB) + ecost (.k 1) + 2 +
                (ecost (.bin .rem (.bin .add (.r hkW) (.bin .rem (.bin .sub (.r hsP) (.r hkDW)) (.r hsP))) (.r hsP)) + 1)) := by
          rw [den_ite_ge (by simp [sf]) (by simp [sf]) (ev_r' rB9 (by omega)) (ev_k h1w) (by omega), hdW, hsub]
        exact ⟨_, hite, by simp [ecost_bin, ecost_r, ecost_k, cc_one]⟩
    obtain ⟨c10, s10, hc10⟩ := s10_ex
    set σ10 := σ9.set hkW ((W_in + dW_eff) % P)
    -- Update `hkPh`
    have eI10 : ev E σ10 (.r hkI) = i.val := ev_r' (by simp [σ10, σ9, σ8, f7 hkI (by simp), rIk]) (by omega)
    have hphi10 : σ10.arr aHsPhi i.val = (φ i).val := by
      rw [show σ10.arr = σ.arr from by simp [σ10, σ9, σ8, hArr7, σ6, σ5, σ4, hArr3]]; exact hPhi i
    have hjphi_lt : j * (φ i).val < 2 ^ E.w := lt_of_le_of_lt (Nat.mul_le_mul (by omega : j ≤ n + 1) (ZMod.val_lt _).le) hNQw
    set dph := (j * (φ i).val) % Qmod n
    have hdph_lt : dph < Qmod n := Nat.mod_lt _ hQpos
    have eDPh : ev E σ10 (.bin .rem (.bin .mul (.r hkJ) (.ld aHsPhi (.r hkI))) (.r hsQmod)) = dph :=
      ev_rem (ev_mul (ev_r' (by simp [σ10, σ9, σ8, hJ7]) hj_lt) (by rw [ev_ld eI10, hphi10]) hjphi_lt)
        (ev_r' (by simp [σ10, σ9, σ8, f7 hsQmod (by simp), rQm]) (by omega))
    have s11 := den_asg_eq (E := E) (σ := σ10) (x := hkDPh) (by simp [sf, eI10, hAi]) eDPh (by omega)
    set σ11 := σ10.set hkDPh dph
    set dPh_eff := if b = 0 then dph else (Qmod n - dph) % Qmod n
    have s12_ex : ∃ c12, den E (.ite (.r hkB) (.k 1)
        (.asg hkPh (.bin .rem (.bin .add (.r hkPh) (.r hkDPh)) (.r hsQmod)))
        (.asg hkPh (.bin .rem (.bin .add (.r hkPh) (.bin .rem (.bin .sub (.r hsQmod) (.r hkDPh)) (.r hsQmod))) (.r hsQmod)))) σ11 =
        (.ok (σ11.set hkPh ((Φ_in + dPh_eff) % Qmod n)), c12) ∧ c12 ≤ 30 := by
      have rB11 : σ11.reg hkB = b := by simp [σ11, σ10, σ9, σ8, rB7]
      have rPh11 : σ11.reg hkPh = Φ_in := by simp [σ11, σ10, σ9, σ8, f7 hkPh (by simp), rPh]
      have rQm11 : σ11.reg hsQmod = Qmod n := by simp [σ11, σ10, σ9, σ8, f7 hsQmod (by simp), rQm]
      by_cases hb0 : b = 0
      · have hsub := den_asg_eq (E := E) (σ := σ11) (x := hkPh)
          (e := .bin .rem (.bin .add (.r hkPh) (.r hkDPh)) (.r hsQmod)) (by simp [sf])
          (ev_rem (ev_add (ev_r' rPh11 (by omega)) (ev_r' (show σ11.reg hkDPh = dph by simp [σ11]) (by omega)) (by omega)) (ev_r' rQm11 (by omega)))
          (lt_trans (Nat.mod_lt _ hQpos) (by omega))
        have hdPh : dPh_eff = dph := by dsimp only [dPh_eff]; exact if_pos hb0
        have hite : den E (.ite (.r hkB) (.k 1)
            (.asg hkPh (.bin .rem (.bin .add (.r hkPh) (.r hkDPh)) (.r hsQmod)))
            (.asg hkPh (.bin .rem (.bin .add (.r hkPh) (.bin .rem (.bin .sub (.r hsQmod) (.r hkDPh)) (.r hsQmod))) (.r hsQmod)))) σ11 =
            (.ok (σ11.set hkPh ((Φ_in + dPh_eff) % Qmod n)),
              ecost (.r hkB) + ecost (.k 1) + 1 + (ecost (.bin .rem (.bin .add (.r hkPh) (.r hkDPh)) (.r hsQmod)) + 1)) := by
          rw [den_ite_lt (by simp [sf]) (by simp [sf]) (ev_r' rB11 (by omega)) (ev_k h1w) (by omega), hdPh, hsub]
        exact ⟨_, hite, by simp [ecost_bin, ecost_r, ecost_k, cc_one]⟩
      · have hsub := den_asg_eq (E := E) (σ := σ11) (x := hkPh)
          (e := .bin .rem (.bin .add (.r hkPh) (.bin .rem (.bin .sub (.r hsQmod) (.r hkDPh)) (.r hsQmod))) (.r hsQmod)) (by simp [sf])
          (ev_rem (ev_add (ev_r' rPh11 (by omega))
            (ev_rem (ev_sub (ev_r' rQm11 (by omega)) (ev_r' (show σ11.reg hkDPh = dph by simp [σ11]) (by omega)) hdph_lt.le (by omega)) (ev_r' rQm11 (by omega)))
            (by have := Nat.mod_lt (Qmod n - dph) hQpos; omega)) (ev_r' rQm11 (by omega)))
          (lt_trans (Nat.mod_lt _ hQpos) (by omega))
        have hdPh : dPh_eff = (Qmod n - dph) % Qmod n := by dsimp only [dPh_eff]; exact if_neg hb0
        have hite : den E (.ite (.r hkB) (.k 1)
            (.asg hkPh (.bin .rem (.bin .add (.r hkPh) (.r hkDPh)) (.r hsQmod)))
            (.asg hkPh (.bin .rem (.bin .add (.r hkPh) (.bin .rem (.bin .sub (.r hsQmod) (.r hkDPh)) (.r hsQmod))) (.r hsQmod)))) σ11 =
            (.ok (σ11.set hkPh ((Φ_in + dPh_eff) % Qmod n)),
              ecost (.r hkB) + ecost (.k 1) + 2 +
                (ecost (.bin .rem (.bin .add (.r hkPh) (.bin .rem (.bin .sub (.r hsQmod) (.r hkDPh)) (.r hsQmod))) (.r hsQmod)) + 1)) := by
          rw [den_ite_ge (by simp [sf]) (by simp [sf]) (ev_r' rB11 (by omega)) (ev_k h1w) (by omega), hdPh, hsub]
        exact ⟨_, hite, by simp [ecost_bin, ecost_r, ecost_k, cc_one]⟩
    obtain ⟨c12, s12, hc12⟩ := s12_ex
    set σ12 := σ11.set hkPh ((Φ_in + dPh_eff) % Qmod n)
    have hbody := den_seq s4 (den_seq s5 (den_seq s6 (den_seq s7 (den_seq s8 (den_seq s9 (den_seq s10 (den_seq s11 s12)))))))
    have hd : den E hsDrawElemC σ = (.ok σ12,
        ecost (.r hsWJP2) + 1 + (ecost (.r hsWJT) + 1 + (ecost (.r hsKa) + 1 + (c3 +
          (ecost (.r sF) + ecost (.k 1) + 2 +
            (1 + (ecost (.bin .rem (.r hkB) (.k 2)) + 1 + (ecost (.r sV) + 1 + (c7 +
              (ecost (.bin .rem (.bin .add (.r hkSg) (.bin .rem (.bin .add (.r hkJ) (.k 1)) (.k 2))) (.k 2)) + 1 +
                (ecost (.bin .rem (.bin .mul (.r hkJ) (.ld 2 (.r hkI))) (.r hsP)) + 1 +
                  (c10 + (ecost (.bin .rem (.bin .mul (.r hkJ) (.ld aHsPhi (.r hkI))) (.r hsQmod)) + 1 + c12))))))))))))) := by
      unfold hsDrawElemC
      rw [den_seq_ok d0, den_seq_ok d1, den_seq_ok d2, den_seq_ok d3,
        den_ite_ge (by simp [sf]) (by simp [sf]) (ev_r' hF3 (by omega)) (ev_k h1w) (by omega), hbody]
    have hrun_elem : runP (drawHarmElem (w := E.w) F n Ka) ρw σ.pos = (some (sgn, j, b), q1 + 1) := by
      simp only [drawHarmElem, runP_bind, hu, lowBits, word, runP, pow_one, hρ]
      rfl
    refine ⟨σ12, _, hd, by simp [ecost_bin, ecost_ld, ecost_r, ecost_k, cc_one, cc_two]; omega,
      by rw [hrun_elem]; simp [σ12, σ11, σ10, σ9, σ8, hPos7, σ6, σ5, σ4, St.adv_pos, hPos3],
      by rw [hrun_elem]; simp [σ12, σ11, σ10, σ9, σ8, f7 hkOk (by simp), rOk, dW_eff, dw, dPh_eff, dph],
      fun y hy => den_frame hsDrawElemC σ _ (by rw [hd]) y hy,
      by simp [σ12, σ11, σ10, σ9, σ8, hArr7, σ6, σ5, σ4, hArr3]⟩

include hρ in
/-- Complete single-term sampler `hsDrawTermC` matches `drawHarmTerm (F_hs n) P wt φ s Ka`. -/
theorem hsDrawTermC_den (σ : St) {n : ℕ} (P s Ka : ℕ) (wt : Fin n → ℕ) (φ : Fin n → ZMod (Qmod n))
    (hw : 2 ≤ E.w) (hnw : n < E.w) (hsn : s ≤ n) (hP : 0 < P)
    (hAn : E.A * (n + 2) ≤ 2 ^ (E.w - 1)) (hKaw : Ka < 2 ^ E.w)
    (hWJT_w : wJ_tot (F_hs n) n < 2 ^ E.w) (hWJP2_lt : bitsFor (wJ_tot (F_hs n) n) < E.w)
    (hPw : 2 * P < 2 ^ E.w) (hQw : 2 * Qmod n < 2 ^ E.w)
    (hNPw : (n + 1) * P < 2 ^ E.w) (hNQw : (n + 1) * Qmod n < 2 ^ E.w)
    (hρw : ∀ p, E.ρ p < 2 ^ E.w)
    (rN : σ.reg hsN = n) (rP : σ.reg hsP = P) (rQm : σ.reg hsQmod = Qmod n)
    (rWJT : σ.reg hsWJT = wJ_tot (F_hs n) n) (rWJP2 : σ.reg hsWJP2 = 2 ^ bitsFor (wJ_tot (F_hs n) n))
    (rKa : σ.reg hsKa = Ka) (rS : σ.reg hkS = s)
    (hWJP : ∀ j ≤ n, σ.arr aHsWJP j = wJPref (F_hs n) j)
    (hWt : ∀ k : Fin n, σ.arr 2 k.val = wt k % P)
    (hPhi : ∀ k : Fin n, σ.arr aHsPhi k.val = (φ k).val) :
    ∃ τ c, den E hsDrawTermC σ = (.ok τ, c) ∧
      c ≤ s * (50 * n + 23 * Ka + 203) + n * (25 * Ka + 35 * n + 200) + 120 ∧
      τ.pos = (runP (drawHarmTerm (w := E.w) (F_hs n) P wt φ s Ka) ρw σ.pos).2 ∧
      τ.reg hkSg = (runP (drawHarmTerm (w := E.w) (F_hs n) P wt φ s Ka) ρw σ.pos).1.1 ∧
      τ.reg hkW = (runP (drawHarmTerm (w := E.w) (F_hs n) P wt φ s Ka) ρw σ.pos).1.2.1 ∧
      τ.reg hkPh = (runP (drawHarmTerm (w := E.w) (F_hs n) P wt φ s Ka) ρw σ.pos).1.2.2 ∧
      (∀ y, y ∉ wr hsDrawTermC → τ.reg y = σ.reg y) ∧
      (∀ a, a ≠ aHsPick → τ.arr a = σ.arr a) := by
  have h1w : 1 < 2 ^ E.w := Nat.one_lt_two_pow (by omega)
  have h2w : 2 < 2 ^ E.w := lt_of_lt_of_le (by norm_num : 2 < 2 ^ 2) (Nat.pow_le_pow_right (by norm_num) hw)
  have hNw' : n + 1 < 2 ^ E.w := lt_of_le_of_lt hnw Nat.lt_two_pow_self
  have hQpos : 0 < Qmod n := NeZero.pos _
  -- Setup and run `pickC aHsPick`
  have d0 := den_asg_eq (E := E) (σ := σ) (x := apN) (e := .r hsN) (by simp [sf]) (ev_r' rN (by omega)) (by omega)
  set σ0 := σ.set apN n
  have d1 := den_asg_eq (E := E) (σ := σ0) (x := apK) (e := .r hsKa) (by simp [sf]) (ev_r' (by simp [σ0, rKa]) hKaw) hKaw
  set σ1 := σ0.set apK Ka
  have d2 := den_asg_eq (E := E) (σ := σ1) (x := apm) (e := .r hkS) (by simp [sf])
    (ev_r' (show σ1.reg hkS = s by simp [σ1, σ0, rS]) (by omega)) (by omega)
  set σ2 := σ1.set apm s
  obtain ⟨σ3, c3, d3, hc3, hPos3, hOK3, hM3, hFr3, hArr3⟩ :=
    pickC_den (E := E) ρw hρ aHsPick n s Ka σ2 (by omega) hnw hsn hKaw
      (le_trans (Nat.mul_le_mul_left _ (by omega)) hAn) hρw (by simp [σ2, σ1, σ0]) (by simp [σ2, σ1]) (by simp [σ2])
  have hKeepP : ∀ v ∈ [hsN, hsP, hsQmod, hsWJT, hsWJP2, hsKa], v ∉ wr (pickC aHsPick) := by
    simp [wr, pickC, initA, pkBody, pkTry, pkHit, shC, shB, p2C, unifC, unifB]
  have f3 : ∀ v ∈ [hsN, hsP, hsQmod, hsWJT, hsWJP2, hsKa], σ3.reg v = σ.reg v := fun v hv => by
    rw [hFr3 v (hKeepP v hv)]
    rcases (by simpa using hv : v = hsN ∨ v = hsP ∨ v = hsQmod ∨ v = hsWJT ∨ v = hsWJP2 ∨ v = hsKa) with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [σ2, σ1, σ0]
  rcases hp : runP (pickSub (w := E.w) (range n) s Ka) ρw σ.pos with ⟨oS, q1⟩
  have hpos2 : σ2.pos = σ.pos := rfl
  rw [hpos2, hp] at hPos3 hOK3 hM3
  rcases oS with _ | S
  · -- `pickSub` returned `none`
    simp only [Option.isSome_none, Bool.false_eq_true, ite_false] at hOK3
    have s4 := den_asg_eq (E := E) (σ := σ3) (x := hkSg) (e := .k 2) (by simp [sf]) (ev_k h2w) h2w
    have s5 := den_asg_eq (E := E) (σ := σ3.set hkSg 2) (x := hkW) (e := .k 0) (by simp [sf]) (ev_k (by omega)) (by omega)
    have s6 := den_asg_eq (E := E) (σ := (σ3.set hkSg 2).set hkW 0) (x := hkPh) (e := .k 0) (by simp [sf]) (ev_k (by omega)) (by omega)
    have hd : den E hsDrawTermC σ = (.ok (((σ3.set hkSg 2).set hkW 0).set hkPh 0),
        ecost (.r hsN) + 1 + (ecost (.r hsKa) + 1 + (ecost (.r hkS) + 1 + (c3 +
          (ecost (.r apOK) + ecost (.k 1) + 1 +
            (ecost (.k 2) + 1 + (ecost (.k 0) + 1 + (ecost (.k 0) + 1)))))))) := by
      unfold hsDrawTermC
      rw [den_seq_ok d0, den_seq_ok d1, den_seq_ok d2, den_seq_ok d3,
        den_ite_lt (by simp [sf]) (by simp [sf]) (ev_r' hOK3 (by omega)) (ev_k h1w) (by omega),
        den_seq_ok s4, den_seq_ok s5, s6]
    refine ⟨_, _, hd, by
        have hsm : s * (50 * n + 23 * Ka + 203) ≤ n * (50 * n + 23 * Ka + 203) := Nat.mul_le_mul_right _ hsn
        simp only [ecost_r, ecost_k, cc_zero, cc_one, cc_two]; nlinarith only [hc3, hsm],
      by simp [drawHarmTerm, runP_bind, hp, hPos3],
      by simp [drawHarmTerm, runP_bind, hp],
      by simp [drawHarmTerm, runP_bind, hp],
      by simp [drawHarmTerm, runP_bind, hp],
      fun y hy => den_frame hsDrawTermC σ _ (by rw [hd]) y hy,
      fun a ha => by rw [show (((σ3.set hkSg 2).set hkW 0).set hkPh 0).arr a = σ3.arr a from rfl, hArr3 a ha]; rfl⟩
  · -- `pickSub` returned `some S` with `S ⊆ range n`
    simp only [Option.isSome_some, ite_true] at hOK3
    have hMask : σ3.reg apM = ∑ x ∈ S, 2 ^ x := hM3 S rfl
    have hSub : S ⊆ range n := by
      -- Direct subset proof by induction on `s` on `pickSub`:
      have hsub_gen : ∀ (G : Finset ℕ) (m r : ℕ) (T : Finset ℕ),
          (runP (pickSub (w := E.w) G m Ka) ρw r).1 = some T → T ⊆ G := by
        intro G m; induction m generalizing G with
        | zero => intro r T h; simp [pickSub, runP] at h; subst h; exact empty_subset G
        | succ m ih =>
          intro r T h
          rw [runP_pickSub_succ'] at h
          rcases hu : runP (unifCapped (w := E.w) G.card (bitsFor G.card) Ka) ρw r with ⟨_ | d, q'⟩
          · rw [hu] at h; simp at h
          · rw [hu] at h; simp only [Option.map_eq_some_iff] at h
            rcases h with ⟨T', hT', rfl⟩
            have hd_lt : d < G.card := runP_unifCapped_lt E ρw G.card (bitsFor G.card) Ka r d (by rw [hu])
            have hmem : nth G d ∈ G := nth_mem G d hd_lt
            exact insert_subset hmem ((ih (G.erase (nth G d)) q' T' hT').trans (erase_subset _ _))
      exact hsub_gen (range n) s σ.pos S (by rw [hp])
    have hMask_lt : ∑ x ∈ S, 2 ^ x < 2 ^ E.w := by
      have h1 : ∑ x ∈ S, 2 ^ x ≤ ∑ x ∈ range n, 2 ^ x := sum_le_sum_of_subset hSub
      have h2 : ∀ m, ∑ x ∈ range m, 2 ^ x < 2 ^ m := fun m => by
        induction m with
        | zero => simp
        | succ k ih => rw [sum_range_succ, pow_succ']; omega
      exact lt_of_le_of_lt h1 (lt_trans (h2 n) (Nat.pow_lt_pow_right (by norm_num) hnw))
    have s4 := den_asg_eq (E := E) (σ := σ3) (x := hkOk) (e := .k 1) (by simp [sf]) (ev_k h1w) h1w
    set σ4 := σ3.set hkOk 1
    have s5 := den_asg_eq (E := E) (σ := σ4) (x := hkSg) (e := .k 0) (by simp [sf]) (ev_k (by omega)) (by omega)
    set σ5 := σ4.set hkSg 0
    have s6 := den_asg_eq (E := E) (σ := σ5) (x := hkW) (e := .k 0) (by simp [sf]) (ev_k (by omega)) (by omega)
    set σ6 := σ5.set hkW 0
    have s7 := den_asg_eq (E := E) (σ := σ6) (x := hkPh) (e := .k 0) (by simp [sf]) (ev_k (by omega)) (by omega)
    set σ7 := σ6.set hkPh 0
    have s8 := den_asg_eq (E := E) (σ := σ7) (x := hkMask) (e := .r apM) (by simp [sf])
      (ev_r' (by simp [σ7, σ6, σ5, σ4, hMask]) hMask_lt) hMask_lt
    set σ8 := σ7.set hkMask (∑ x ∈ S, 2 ^ x)
    -- Loop over `i = 0 .. n - 1`: prefix `L_k := (List.range k).filter (fun i => decide (i ∈ S))`
    let pref : ℕ → List ℕ := fun k => (List.range k).filter (fun i => decide (i ∈ S))
    have hpref_all : pref n = elems S := (elems_eq_of S (pref n)
      (List.pairwise_lt_range.filter _) (fun x => by
        simp only [pref, List.mem_filter, List.mem_range, decide_eq_true_eq]
        exact ⟨fun h => h.2, fun hx => ⟨mem_range.mp (hSub hx), hx⟩⟩)).symm
    let bLoop : Cm :=
      .ite (.k 0) (.r hkOk)
        (.seq (.asg hkBit (.bin .rem (.bin .shr (.r hkMask) (.r hkI)) (.k 2)))
          (.ite (.k 0) (.r hkBit) hsDrawElemC .skip)) .skip
    let IL : ℕ → St → Prop := fun k τ =>
      τ.pos = (runP (drawHarmForElems (w := E.w) (F_hs n) P wt φ Ka (pref k)) ρw q1).2 ∧
      (match (runP (drawHarmForElems (w := E.w) (F_hs n) P wt φ Ka (pref k)) ρw q1).1 with
       | none => τ.reg hkOk = 0
       | some (sg, W, Φ) => τ.reg hkOk = 1 ∧ τ.reg hkSg = (if sg then 1 else 0) ∧
           τ.reg hkW = W ∧ τ.reg hkPh = Φ ∧ W < P ∧ Φ < Qmod n) ∧
      τ.reg hsN = n ∧ τ.reg hsP = P ∧ τ.reg hsQmod = Qmod n ∧
      τ.reg hsWJT = wJ_tot (F_hs n) n ∧ τ.reg hsWJP2 = 2 ^ bitsFor (wJ_tot (F_hs n) n) ∧
      τ.reg hsKa = Ka ∧ τ.reg hkMask = ∑ x ∈ S, 2 ^ x ∧
      (∀ a, a ≠ aHsPick → τ.arr a = σ.arr a)
    have rN8 : σ8.reg hsN = n := by simp [σ8, σ7, σ6, σ5, σ4, f3 hsN (by simp), rN]
    have hIL0 : IL 0 σ8 := ⟨by simp [σ8, σ7, σ6, σ5, σ4, hPos3, pref, drawHarmForElems, runP],
      by simp [σ8, σ7, σ6, σ5, σ4, pref, drawHarmForElems, runP, hP, hQpos],
      rN8, by simp [σ8, σ7, σ6, σ5, σ4, f3 hsP (by simp), rP],
      by simp [σ8, σ7, σ6, σ5, σ4, f3 hsQmod (by simp), rQm],
      by simp [σ8, σ7, σ6, σ5, σ4, f3 hsWJT (by simp), rWJT],
      by simp [σ8, σ7, σ6, σ5, σ4, f3 hsWJP2 (by simp), rWJP2],
      by simp [σ8, σ7, σ6, σ5, σ4, f3 hsKa (by simp), rKa],
      by simp [σ8], fun a ha => by rw [show σ8.arr a = σ3.arr a from rfl, hArr3 a ha]; rfl⟩
    obtain ⟨τ9, c9, d9, hc9, hIL9⟩ := rep_inv (E := E) (s := bLoop) (c := hkI) (n := hsN) (σ := σ8)
      (by rw [rN8]; omega) (25 * Ka + 35 * n + 185) IL hIL0 (by
        intro k hk τ ⟨hPosτ, hResτ, rNτ, rPτ, rQmτ, rWJTτ, rWJP2τ, rKaτ, rMaskτ, hArrτ⟩
        rw [rN8] at hk
        set τ0 := τ.set hkI k
        have hpref_step : pref (k + 1) = pref k ++ (if k ∈ S then [k] else []) := by
          dsimp only [pref]; rw [List.range_succ, List.filter_append]
          congr 1; simp only [List.filter_cons, List.filter_nil, decide_eq_true_eq]
        rcases hprev : runP (drawHarmForElems (w := E.w) (F_hs n) P wt φ Ka (pref k)) ρw q1 with ⟨oprev, qprev⟩
        rw [hprev] at hPosτ hResτ
        dsimp only at hPosτ hResτ
        rcases oprev with _ | ⟨sg1, W1, Φ1⟩
        · -- Already rejected (`hkOk = 0`) → skip!
          have hOk0 : τ0.reg hkOk = 0 := by simp [τ0, hResτ]
          have hd_skip : den E bLoop τ0 = (.ok τ0, ecost (.k 0) + ecost (.r hkOk) + 2 + 0) := by
            rw [den_ite_ge (by simp [sf]) (by simp [sf]) (ev_k (by omega)) (ev_r' hOk0 (by omega)) (by omega)]; simp [den]
          have hrun_next : runP (drawHarmForElems (w := E.w) (F_hs n) P wt φ Ka (pref (k + 1))) ρw q1 = (none, qprev) := by
            rw [hpref_step, drawHarmForElems_append E ρw (F_hs n) P wt φ Ka hP, hprev]
          refine ⟨τ0, _, hd_skip, by simp only [ecost_r, ecost_k, cc_zero]; omega,
            by rw [hrun_next]; exact hPosτ, by rw [hrun_next]; exact hOk0,
            by simp [τ0, rNτ], by simp [τ0, rPτ], by simp [τ0, rQmτ], by simp [τ0, rWJTτ],
            by simp [τ0, rWJP2τ], by simp [τ0, rKaτ], by simp [τ0, rMaskτ], hArrτ⟩
        · -- Still active (`hkOk = 1`): test bit `k` of `hkMask`!
          rcases hResτ with ⟨hOk1, hSg1, hW1, hPh1, hW1P, hPh1Q⟩
          have hbit_eq : ((∑ x ∈ S, 2 ^ x) >>> k) % 2 = if k ∈ S then 1 else 0 := by
            have htb := testBit_sum_two_pow S k
            rw [Nat.testBit_eq_decide_div_mod_eq, ← Nat.shiftRight_eq_div_pow] at htb
            split_ifs with hmemS
            · simp only [hmemS, decide_true, decide_eq_true_eq] at htb; exact htb
            · simp only [hmemS, decide_false, decide_eq_false_iff_not] at htb
              have hmod2 : ((∑ x ∈ S, 2 ^ x) >>> k) % 2 < 2 := Nat.mod_lt _ (by norm_num)
              omega
          have eBit : ev E τ0 (.bin .rem (.bin .shr (.r hkMask) (.r hkI)) (.k 2)) = if k ∈ S then 1 else 0 := by
            rw [← hbit_eq]
            refine ev_rem ?_ (ev_k h2w)
            rw [show ev E τ0 (.bin .shr (.r hkMask) (.r hkI)) = opv E.w .shr (ev E τ0 (.r hkMask)) (ev E τ0 (.r hkI)) from rfl,
              ev_r' (show τ0.reg hkMask = ∑ x ∈ S, 2 ^ x by simp [τ0, rMaskτ]) hMask_lt,
              ev_r' (show τ0.reg hkI = k by simp [τ0]) (by omega)]
            rfl
          have p1 := den_asg_eq (E := E) (σ := τ0) (x := hkBit) (by simp [sf]) eBit (by split_ifs <;> omega)
          set τ1 := τ0.set hkBit (if k ∈ S then 1 else 0)
          by_cases hmemS : k ∈ S
          · -- `k ∈ S`: call `hsDrawElemC`!
            obtain ⟨τ2, c2, p2, hc2, hPos2, hRes2, hFr2, hArr2⟩ :=
              hsDrawElemC_den E ρw hρ τ1 (F_hs n) P Ka wt φ ⟨k, hk⟩ sg1 W1 Φ1
                hw hP hAn hNw' hKaw hWJT_w hWJP2_lt hPw hQw hNPw hNQw hW1P hPh1Q hρw
                (by simp [τ1, τ0, rNτ]) (by simp [τ1, τ0, rPτ]) (by simp [τ1, τ0, rQmτ])
                (by simp [τ1, τ0, rWJTτ]) (by simp [τ1, τ0, rWJP2τ]) (by simp [τ1, τ0, rKaτ])
                (by simp [τ1, τ0]) (by simp [τ1, τ0, hOk1]) (by simp [τ1, τ0, hSg1])
                (by simp [τ1, τ0, hW1]) (by simp [τ1, τ0, hPh1])
                (fun j hj => by rw [show τ1.arr aHsWJP j = σ.arr aHsWJP j from congrFun (hArrτ aHsWJP (by decide)) j]; exact hWJP j hj)
                (fun i => by rw [show τ1.arr 2 i.val = σ.arr 2 i.val from congrFun (hArrτ 2 (by decide)) i.val]; exact hWt i)
                (fun i => by rw [show τ1.arr aHsPhi i.val = σ.arr aHsPhi i.val from congrFun (hArrτ aHsPhi (by decide)) i.val]; exact hPhi i)
            have hKeepE : ∀ v ∈ [hsN, hsP, hsQmod, hsWJT, hsWJP2, hsKa, hkMask], v ∉ wr hsDrawElemC := by
              simp [wr, hsDrawElemC, unifC, unifB, hsLookupWJC]
            have hrun_one : runP (drawHarmForElems (w := E.w) (F_hs n) P wt φ Ka [k]) ρw qprev =
                match (runP (drawHarmElem (w := E.w) (F_hs n) n Ka) ρw qprev) with
                | (none, q2) => (none, q2)
                | (some (sgn, j, b), q2) =>
                  let deltaW := if b = 0 then (j * wt ⟨k, hk⟩) % P else (P - (j * wt ⟨k, hk⟩) % P) % P
                  let deltaΦ := if b = 0 then (j * (φ ⟨k, hk⟩).val) % Qmod n else (Qmod n - (j * (φ ⟨k, hk⟩).val) % Qmod n) % Qmod n
                  (some (sgn, deltaW, deltaΦ), q2) := by
              simp only [drawHarmForElems, runP_bind]
              rcases runP (drawHarmElem (w := E.w) (F_hs n) n Ka) ρw qprev with ⟨_ | ⟨sgn, j, b⟩, q2⟩
              · rfl
              · simp only [runP_ret, hk, ↓reduceDIte, Bool.false_xor, zero_add]
                have h1 : (j * (wt ⟨k, hk⟩ % P)) % P = (j * wt ⟨k, hk⟩) % P := by rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
                rw [h1]
                refine congrArg (fun p => (some p, q2)) (Prod.ext (by simp) (Prod.ext ?_ ?_))
                · simp only [zero_add]; split_ifs <;> exact Nat.mod_eq_of_lt (Nat.mod_lt _ hP)
                · simp only [zero_add]; split_ifs <;> exact Nat.mod_eq_of_lt (Nat.mod_lt _ hQpos)
            have hrun_next : runP (drawHarmForElems (w := E.w) (F_hs n) P wt φ Ka (pref (k + 1))) ρw q1 =
                match (runP (drawHarmElem (w := E.w) (F_hs n) n Ka) ρw qprev) with
                | (none, q2) => (none, q2)
                | (some (sgn, j, b), q2) =>
                  let deltaW := if b = 0 then (j * wt ⟨k, hk⟩) % P else (P - (j * wt ⟨k, hk⟩) % P) % P
                  let deltaΦ := if b = 0 then (j * (φ ⟨k, hk⟩).val) % Qmod n else (Qmod n - (j * (φ ⟨k, hk⟩).val) % Qmod n) % Qmod n
                  (some (xor sg1 sgn, (W1 + deltaW) % P, (Φ1 + deltaΦ) % Qmod n), q2) := by
              rw [hpref_step, if_pos hmemS, drawHarmForElems_append E ρw (F_hs n) P wt φ Ka hP, hprev]
              dsimp only; rw [hrun_one]
              rcases runP (drawHarmElem (w := E.w) (F_hs n) n Ka) ρw qprev with ⟨_ | ⟨sgn, j, b⟩, q2⟩ <;> rfl
            have hpos1 : τ1.pos = qprev := hPosτ
            rw [hpos1] at hPos2 hRes2
            have hd_step : den E bLoop τ0 = (.ok τ2,
                ecost (.k 0) + ecost (.r hkOk) + 1 +
                  (ecost (.bin .rem (.bin .shr (.r hkMask) (.r hkI)) (.k 2)) + 1 +
                    (ecost (.k 0) + ecost (.r hkBit) + 1 + c2))) := by
              rw [den_ite_lt (by simp [sf]) (by simp [sf]) (ev_k (by omega)) (ev_r' (show τ0.reg hkOk = 1 by simp [τ0, hOk1]) h1w) (by omega),
                den_seq_ok p1,
                den_ite_lt (by simp [sf]) (by simp [sf]) (ev_k (by omega)) (ev_r' (show τ1.reg hkBit = 1 by simp [τ1, hmemS]) h1w) (by omega), p2]
            refine ⟨τ2, _, hd_step, by simp [ecost_bin, ecost_r, ecost_k, cc_zero, cc_two]; omega,
              ?_, ?_,
              by rw [hFr2 hsN (hKeepE hsN (by simp))]; simp [τ1, τ0, rNτ],
              by rw [hFr2 hsP (hKeepE hsP (by simp))]; simp [τ1, τ0, rPτ],
              by rw [hFr2 hsQmod (hKeepE hsQmod (by simp))]; simp [τ1, τ0, rQmτ],
              by rw [hFr2 hsWJT (hKeepE hsWJT (by simp))]; simp [τ1, τ0, rWJTτ],
              by rw [hFr2 hsWJP2 (hKeepE hsWJP2 (by simp))]; simp [τ1, τ0, rWJP2τ],
              by rw [hFr2 hsKa (hKeepE hsKa (by simp))]; simp [τ1, τ0, rKaτ],
              by rw [hFr2 hkMask (hKeepE hkMask (by simp))]; simp [τ1, τ0, rMaskτ],
              fun a ha => by rw [hArr2]; exact hArrτ a ha⟩
            · rw [hrun_next]; rcases hde : runP (drawHarmElem (w := E.w) (F_hs n) n Ka) ρw qprev with ⟨_ | ⟨_, _, _⟩, _⟩ <;> (rw [hde] at hPos2; exact hPos2)
            · rw [hrun_next]; rcases hde : runP (drawHarmElem (w := E.w) (F_hs n) n Ka) ρw qprev with ⟨_ | ⟨sgn, j, b⟩, q2⟩
              · rw [hde] at hRes2; exact hRes2
              · rw [hde] at hRes2; exact ⟨hRes2.1, hRes2.2.1, hRes2.2.2.1, hRes2.2.2.2, Nat.mod_lt _ hP, Nat.mod_lt _ hQpos⟩
          · -- `k ∉ S`: skip!
            have hrun_next : runP (drawHarmForElems (w := E.w) (F_hs n) P wt φ Ka (pref (k + 1))) ρw q1 =
                (some (sg1, W1, Φ1), qprev) := by
              rw [hpref_step, if_neg hmemS, List.append_nil, hprev]
            have hd_step : den E bLoop τ0 = (.ok τ1,
                ecost (.k 0) + ecost (.r hkOk) + 1 +
                  (ecost (.bin .rem (.bin .shr (.r hkMask) (.r hkI)) (.k 2)) + 1 +
                    (ecost (.k 0) + ecost (.r hkBit) + 2 + 0))) := by
              rw [den_ite_lt (by simp [sf]) (by simp [sf]) (ev_k (by omega)) (ev_r' (show τ0.reg hkOk = 1 by simp [τ0, hOk1]) h1w) (by omega),
                den_seq_ok p1,
                den_ite_ge (by simp [sf]) (by simp [sf]) (ev_k (by omega)) (ev_r' (show τ1.reg hkBit = 0 by simp [τ1, hmemS]) (by omega)) (by omega)]; simp [den]
            refine ⟨τ1, _, hd_step, by simp only [ecost_bin, ecost_r, ecost_k, cc_zero, cc_two]; omega,
              by rw [hrun_next]; exact hPosτ,
              by rw [hrun_next]; exact ⟨by simp [τ1, τ0, hOk1], by simp [τ1, τ0, hSg1], by simp [τ1, τ0, hW1], by simp [τ1, τ0, hPh1], hW1P, hPh1Q⟩,
              by simp [τ1, τ0, rNτ], by simp [τ1, τ0, rPτ], by simp [τ1, τ0, rQmτ], by simp [τ1, τ0, rWJTτ],
              by simp [τ1, τ0, rWJP2τ], by simp [τ1, τ0, rKaτ], by simp [τ1, τ0, rMaskτ], hArrτ⟩)
    rw [rN8] at hc9 hIL9; dsimp only [IL] at hIL9; rw [hpref_all] at hIL9
    set τ10 := τ9.set hkI n
    rcases he : runP (drawHarmForElems (w := E.w) (F_hs n) P wt φ Ka (elems S)) ρw q1 with ⟨oe, q2⟩
    rw [he] at hIL9
    dsimp only at hIL9
    have hrun_term : runP (drawHarmTerm (w := E.w) (F_hs n) P wt φ s Ka) ρw σ.pos = (encodeHarmOpt oe, q2) := by
      simp [drawHarmTerm, runP_bind, hp, he]
    rcases oe with _ | ⟨sg, W, Φ⟩
    · have hOk10 : τ10.reg hkOk = 0 := by simp [τ10, hIL9.2.1]
      have f1 := den_asg_eq (E := E) (σ := τ10) (x := hkSg) (e := .k 2) (by simp [sf]) (ev_k h2w) h2w
      have f2 := den_asg_eq (E := E) (σ := τ10.set hkSg 2) (x := hkW) (e := .k 0) (by simp [sf]) (ev_k (by omega)) (by omega)
      have f3f := den_asg_eq (E := E) (σ := (τ10.set hkSg 2).set hkW 0) (x := hkPh) (e := .k 0) (by simp [sf]) (ev_k (by omega)) (by omega)
      have hfin : den E (.ite (.r hkOk) (.k 1) (.seq (.asg hkSg (.k 2)) (.seq (.asg hkW (.k 0)) (.asg hkPh (.k 0)))) .skip) τ10 =
          (.ok (((τ10.set hkSg 2).set hkW 0).set hkPh 0),
            ecost (.r hkOk) + ecost (.k 1) + 1 + (ecost (.k 2) + 1 + (ecost (.k 0) + 1 + (ecost (.k 0) + 1)))) := by
        rw [den_ite_lt (by simp [sf]) (by simp [sf]) (ev_r' hOk10 (by omega)) (ev_k h1w) (by omega), den_seq f1 (den_seq f2 f3f)]
      have hbody := den_seq s4 (den_seq s5 (den_seq s6 (den_seq s7 (den_seq s8 (den_seq (by simpa [rN8] using d9) hfin)))))
      have hd : den E hsDrawTermC σ = (.ok (((τ10.set hkSg 2).set hkW 0).set hkPh 0),
          ecost (.r hsN) + 1 + (ecost (.r hsKa) + 1 + (ecost (.r hkS) + 1 + (c3 +
            (ecost (.r apOK) + ecost (.k 1) + 2 +
              (ecost (.k 1) + 1 + (ecost (.k 0) + 1 + (ecost (.k 0) + 1 + (ecost (.k 0) + 1 +
                (ecost (.r apM) + 1 + (c9 + (ecost (.r hkOk) + ecost (.k 1) + 1 +
                  (ecost (.k 2) + 1 + (ecost (.k 0) + 1 + (ecost (.k 0) + 1))))))))))))))) := by
        unfold hsDrawTermC
        rw [den_seq_ok d0, den_seq_ok d1, den_seq_ok d2, den_seq_ok d3,
          den_ite_ge (by simp [sf]) (by simp [sf]) (ev_r' hOK3 h1w) (ev_k h1w) (by omega), hbody]
      refine ⟨_, _, hd, by simp [ecost_r, ecost_k, cc_zero, cc_one, cc_two]; nlinarith only [hc3, hc9, hsn],
        by rw [hrun_term]; exact hIL9.1,
        by rw [hrun_term]; simp [encodeHarmOpt], by rw [hrun_term]; simp [encodeHarmOpt], by rw [hrun_term]; simp [encodeHarmOpt],
        fun y hy => den_frame hsDrawTermC σ _ (by rw [hd]) y hy,
        fun a ha => by simpa [τ10] using hIL9.2.2.2.2.2.2.2.2.2 a ha⟩
    · have hOk10 : τ10.reg hkOk = 1 := by simp [τ10, hIL9.2.1.1]
      have hfin : den E (.ite (.r hkOk) (.k 1) (.seq (.asg hkSg (.k 2)) (.seq (.asg hkW (.k 0)) (.asg hkPh (.k 0)))) .skip) τ10 =
          (.ok τ10, ecost (.r hkOk) + ecost (.k 1) + 2 + 0) := by
        rw [den_ite_ge (by simp [sf]) (by simp [sf]) (ev_r' hOk10 h1w) (ev_k h1w) (by omega)]; simp [den]
      have hbody := den_seq s4 (den_seq s5 (den_seq s6 (den_seq s7 (den_seq s8 (den_seq (by simpa [rN8] using d9) hfin)))))
      have hd : den E hsDrawTermC σ = (.ok τ10,
          ecost (.r hsN) + 1 + (ecost (.r hsKa) + 1 + (ecost (.r hkS) + 1 + (c3 +
            (ecost (.r apOK) + ecost (.k 1) + 2 +
              (ecost (.k 1) + 1 + (ecost (.k 0) + 1 + (ecost (.k 0) + 1 + (ecost (.k 0) + 1 +
                (ecost (.r apM) + 1 + (c9 + (ecost (.r hkOk) + ecost (.k 1) + 2 + 0)))))))))))) := by
        unfold hsDrawTermC
        rw [den_seq_ok d0, den_seq_ok d1, den_seq_ok d2, den_seq_ok d3,
          den_ite_ge (by simp [sf]) (by simp [sf]) (ev_r' hOK3 h1w) (ev_k h1w) (by omega), hbody]
      refine ⟨τ10, _, hd, by simp [ecost_r, ecost_k, cc_zero, cc_one]; nlinarith only [hc3, hc9, hsn],
        by rw [hrun_term]; exact hIL9.1,
        by rw [hrun_term]; simp [encodeHarmOpt, τ10, hIL9.2.1.2.1],
        by rw [hrun_term]; simp [encodeHarmOpt, τ10, hIL9.2.1.2.2.1],
        by rw [hrun_term]; simp [encodeHarmOpt, τ10, hIL9.2.1.2.2.2.1],
        fun y hy => den_frame hsDrawTermC σ _ (by rw [hd]) y hy,
        fun a ha => by simpa [τ10] using hIL9.2.2.2.2.2.2.2.2.2 a ha⟩

/-- Unfold `runP` of `iidDraws` by one step. -/
private lemma runP_iidDraws_succ {α : Type} (p : Prog (BitVec E.w) α) (R r : ℕ) :
    runP (iidDraws (R + 1) p) ρw r =
      let x := runP p ρw r
      let xs := runP (iidDraws R p) ρw x.2
      (x.1 :: xs.1, xs.2) := by
  simp [iidDraws, runP_bind]

/-- Append law for `runP` of `iidDraws`. -/
private lemma runP_iidDraws_add {α : Type} (p : Prog (BitVec E.w) α) : ∀ (a b r : ℕ),
    runP (iidDraws (a + b) p) ρw r =
      let x := runP (iidDraws a p) ρw r
      let y := runP (iidDraws b p) ρw x.2
      (x.1 ++ y.1, y.2)
  | 0, b, r => by simp [iidDraws, runP]
  | a + 1, b, r => by
    rw [show a + 1 + b = (a + b) + 1 by omega, runP_iidDraws_succ, runP_iidDraws_succ]
    dsimp only; rw [runP_iidDraws_add p a b]; simp

/-- Append law for `runP` of `seqL`. -/
private lemma runP_seqL_append {ι β : Type} (f : ι → Prog (BitVec E.w) β) : ∀ (l1 l2 : List ι) (r : ℕ),
    runP (seqL (l1 ++ l2) f) ρw r =
      let x := runP (seqL l1 f) ρw r
      let y := runP (seqL l2 f) ρw x.2
      (x.1 ++ y.1, y.2)
  | [], l2, r => by simp [seqL, runP]
  | a :: t, l2, r => by
    simp only [List.cons_append, seqL, runP_bind, runP_ret]
    rw [runP_seqL_append f t l2]

include hρ in
/-- Complete harmonic sketch generator `hsSketchC` matches `hsSketchProg P wt φ` bit-for-bit
and stores each degree `s ≤ sMaxR3 n` contiguously at `[off_s .. off_s + RsNat n s)`. -/
theorem hsSketchC_den (σ : St) {n : ℕ} (P : ℕ) (wt : Fin n → ℕ) (φ : Fin n → ZMod (Qmod n))
    (hw : 2 ≤ E.w) (hnw : n < E.w) (hP : 0 < P)
    (hAn : E.A * (n + 2) ≤ 2 ^ (E.w - 1))
    (hASk : E.A * ((∑ s ∈ range (sMaxR3 n + 1), RsNat n s) + 2) ≤ 2 ^ (E.w - 1))
    (hSkTot_w : ∑ s ∈ range (sMaxR3 n + 1), RsNat n s < 2 ^ E.w)
    (hKaw : KaR3 n < 2 ^ E.w)
    (hWJT_w : wJ_tot (F_hs n) n < 2 ^ E.w) (hWJP2_lt : bitsFor (wJ_tot (F_hs n) n) < E.w)
    (hPw : 2 * P < 2 ^ E.w) (hQw : 2 * Qmod n < 2 ^ E.w)
    (hNPw : (n + 1) * P < 2 ^ E.w) (hNQw : (n + 1) * Qmod n < 2 ^ E.w)
    (hρw : ∀ p, E.ρ p < 2 ^ E.w)
    (rN : σ.reg hsN = n) (rP : σ.reg hsP = P) (rQm : σ.reg hsQmod = Qmod n)
    (rWJT : σ.reg hsWJT = wJ_tot (F_hs n) n) (rWJP2 : σ.reg hsWJP2 = 2 ^ bitsFor (wJ_tot (F_hs n) n))
    (rKa : σ.reg hsKa = KaR3 n) (rSM : σ.reg hsSMax = sMaxR3 n)
    (hWJP : ∀ j ≤ n, σ.arr aHsWJP j = wJPref (F_hs n) j)
    (hRs : ∀ s ≤ sMaxR3 n, σ.arr aHsRs s = RsNat n s ∧ σ.arr aHsSkOff s = ∑ r ∈ range s, RsNat n r)
    (hWt : ∀ k : Fin n, σ.arr 2 k.val = wt k % P)
    (hPhi : ∀ k : Fin n, σ.arr aHsPhi k.val = (φ k).val) :
    ∃ τ c, den E hsSketchC σ = (.ok τ, c) ∧
      c ≤ (∑ s ∈ range (sMaxR3 n + 1), RsNat n s) * (n * (50 * KaR3 n + 90 * n + 420) + 200) +
        30 * (sMaxR3 n + 1) + 20 ∧
      τ.pos = (runP (hsSketchProg (w := E.w) P wt φ) ρw σ.pos).2 ∧
      (let skAll := (runP (hsSketchProg (w := E.w) P wt φ) ρw σ.pos).1
       skAll.length = sMaxR3 n + 1 ∧
       ∀ s (hs : s ≤ sMaxR3 n),
         (skAll.getD s (0, [])).1 = s ∧
         (skAll.getD s (0, [])).2.length = RsNat n s ∧
         ∀ t < RsNat n s,
           let off := ∑ r ∈ range s, RsNat n r
           let e := (skAll.getD s (0, [])).2.getD t (2, 0, 0)
           τ.arr aHsSkSg (off + t) = e.1 ∧ τ.arr aHsSkW (off + t) = e.2.1 ∧ τ.arr aHsSkPh (off + t) = e.2.2) ∧
      (∀ y, y ∉ wr hsSketchC → τ.reg y = σ.reg y) ∧
      (∀ a, a ≠ aHsPick → a ≠ aHsSkSg → a ≠ aHsSkW → a ≠ aHsSkPh → τ.arr a = σ.arr a) := by
  have h1w : 1 < 2 ^ E.w := Nat.one_lt_two_pow (by omega)
  have hSM_le : sMaxR3 n ≤ n := by unfold sMaxR3; omega
  have hNw' : n + 1 < 2 ^ E.w := lt_of_le_of_lt hnw Nat.lt_two_pow_self
  have hSM1_w : sMaxR3 n + 1 < 2 ^ E.w := by omega
  have d0 := den_asg_eq (E := E) (σ := σ) (x := hkSM1) (e := .bin .add (.r hsSMax) (.k 1)) (by simp [sf])
    (ev_add (ev_r' rSM (by omega)) (ev_k h1w) hSM1_w) hSM1_w
  set σ0 := σ.set hkSM1 (sMaxR3 n + 1)
  let perTerm : ℕ := n * (50 * KaR3 n + 90 * n + 420) + 180
  let fDeg : ℕ → Prog (BitVec E.w) (List (ℕ × ℕ × ℕ)) := fun s =>
    iidDraws (RsNat n s) (drawHarmTerm (w := E.w) (F_hs n) P wt φ s (KaR3 n))
  let IS : ℕ → St → Prop := fun k τ =>
    τ.pos = (runP (seqL (List.range k) fDeg) ρw σ.pos).2 ∧
    (let sk := (runP (seqL (List.range k) fDeg) ρw σ.pos).1
     sk.length = k ∧
     ∀ s < k,
       (sk.getD s (0, [])).1 = s ∧
       (sk.getD s (0, [])).2.length = RsNat n s ∧
       ∀ t < RsNat n s,
         let off := ∑ r ∈ range s, RsNat n r
         let e := (sk.getD s (0, [])).2.getD t (2, 0, 0)
         τ.arr aHsSkSg (off + t) = e.1 ∧ τ.arr aHsSkW (off + t) = e.2.1 ∧ τ.arr aHsSkPh (off + t) = e.2.2) ∧
    τ.reg hsN = n ∧ τ.reg hsP = P ∧ τ.reg hsQmod = Qmod n ∧
    τ.reg hsWJT = wJ_tot (F_hs n) n ∧ τ.reg hsWJP2 = 2 ^ bitsFor (wJ_tot (F_hs n) n) ∧
    τ.reg hsKa = KaR3 n ∧
    (∀ a, a ≠ aHsPick → a ≠ aHsSkSg → a ≠ aHsSkW → a ≠ aHsSkPh → τ.arr a = σ.arr a)
  let bS : Cm :=
    .seq (.asg hkR (.ld aHsRs (.r hkS)))
    (.seq (.asg hkOff (.ld aHsSkOff (.r hkS)))
      (.rep hkT hkR
        (.seq hsDrawTermC
        (.seq (.sto aHsSkSg (.bin .add (.r hkOff) (.r hkT)) (.r hkSg))
        (.seq (.sto aHsSkW (.bin .add (.r hkOff) (.r hkT)) (.r hkW))
              (.sto aHsSkPh (.bin .add (.r hkOff) (.r hkT)) (.r hkPh)))))))
  -- Use `rep_invV` (per-degree cost `RsNat n s * perTerm + 25`)!
  have hIS0 : IS 0 σ0 := ⟨by simp [σ0, seqL, runP],
    ⟨by simp [seqL, runP], fun _ h => absurd h (Nat.not_lt_zero _)⟩,
    by simp [σ0, rN], by simp [σ0, rP], by simp [σ0, rQm], by simp [σ0, rWJT], by simp [σ0, rWJP2],
    by simp [σ0, rKa], fun _ _ _ _ _ => rfl⟩
  obtain ⟨τ1, c1, d1, hc1, hIS1⟩ := rep_invV (E := E) (s := bS) (c := hkS) (n := hkSM1) (σ := σ0)
    (by simp [σ0, hSM1_w]) (fun s => RsNat n s * (perTerm + 3) + 25) IS hIS0 (by
      intro s hs τ ⟨hPosτ, ⟨hLenτ, hPrevτ⟩, rNτ, rPτ, rQmτ, rWJTτ, rWJP2τ, rKaτ, hArrτ⟩
      simp only [σ0, St.set_reg, ite_true] at hs
      have hs_le : s ≤ sMaxR3 n := by omega
      have hsn : s ≤ n := le_trans hs_le hSM_le
      set off := ∑ r ∈ range s, RsNat n r
      set Rs := RsNat n s
      have hoff_sum : off + Rs ≤ ∑ r ∈ range (sMaxR3 n + 1), RsNat n r := by
        have h1 : off + Rs = ∑ r ∈ range (s + 1), RsNat n r := (sum_range_succ _ s).symm
        rw [h1]; exact sum_le_sum_of_subset (range_mono (by omega))
      have hRs_w : Rs < 2 ^ E.w := by omega
      have hOff_w : off < 2 ^ E.w := by omega
      set τ0 := τ.set hkS s
      have hAs : E.A * (s + 1) ≤ 2 ^ (E.w - 1) := le_trans (Nat.mul_le_mul_left _ (by omega)) hAn
      have eS0 : ev E τ0 (.r hkS) = s := ev_r' (by simp [τ0]) (by omega)
      have hRs_ld : τ0.arr aHsRs s = Rs := by rw [show τ0.arr = τ.arr from rfl, hArrτ aHsRs (by decide) (by decide) (by decide) (by decide)]; exact (hRs s hs_le).1
      have hOff_ld : τ0.arr aHsSkOff s = off := by rw [show τ0.arr = τ.arr from rfl, hArrτ aHsSkOff (by decide) (by decide) (by decide) (by decide)]; exact (hRs s hs_le).2
      have p1 := den_asg_eq (E := E) (σ := τ0) (x := hkR) (e := .ld aHsRs (.r hkS))
        (by simp [sf, eS0, hAs]) (by rw [ev_ld eS0, hRs_ld]) hRs_w
      set τ1s := τ0.set hkR Rs
      have eS1 : ev E τ1s (.r hkS) = s := ev_r' (by simp [τ1s, τ0]) (by omega)
      have p2 := den_asg_eq (E := E) (σ := τ1s) (x := hkOff) (e := .ld aHsSkOff (.r hkS))
        (by simp [sf, eS1, hAs]) (by rw [ev_ld eS1, show τ1s.arr = τ0.arr from rfl, hOff_ld]) hOff_w
      set τ2s := τ1s.set hkOff off
      -- Inner loop over `t = 0 .. Rs - 1`
      set q0 := (runP (seqL (List.range s) fDeg) ρw σ.pos).2
      let termP := drawHarmTerm (w := E.w) (F_hs n) P wt φ s (KaR3 n)
      let bT : Cm :=
        .seq hsDrawTermC
        (.seq (.sto aHsSkSg (.bin .add (.r hkOff) (.r hkT)) (.r hkSg))
        (.seq (.sto aHsSkW (.bin .add (.r hkOff) (.r hkT)) (.r hkW))
              (.sto aHsSkPh (.bin .add (.r hkOff) (.r hkT)) (.r hkPh))))
      let IT : ℕ → St → Prop := fun m υ =>
        υ.pos = (runP (iidDraws m termP) ρw q0).2 ∧
        (runP (iidDraws m termP) ρw q0).1.length = m ∧
        (∀ t < m,
          let e := (runP (iidDraws m termP) ρw q0).1.getD t (2, 0, 0)
          υ.arr aHsSkSg (off + t) = e.1 ∧ υ.arr aHsSkW (off + t) = e.2.1 ∧ υ.arr aHsSkPh (off + t) = e.2.2) ∧
        (∀ idx < off, υ.arr aHsSkSg idx = τ.arr aHsSkSg idx ∧ υ.arr aHsSkW idx = τ.arr aHsSkW idx ∧ υ.arr aHsSkPh idx = τ.arr aHsSkPh idx) ∧
        υ.reg hsN = n ∧ υ.reg hsP = P ∧ υ.reg hsQmod = Qmod n ∧
        υ.reg hsWJT = wJ_tot (F_hs n) n ∧ υ.reg hsWJP2 = 2 ^ bitsFor (wJ_tot (F_hs n) n) ∧
        υ.reg hsKa = KaR3 n ∧ υ.reg hkS = s ∧ υ.reg hkOff = off ∧
        (∀ a, a ≠ aHsPick → a ≠ aHsSkSg → a ≠ aHsSkW → a ≠ aHsSkPh → υ.arr a = σ.arr a)
      have rR2 : τ2s.reg hkR = Rs := by simp [τ2s, τ1s]
      have hIT0 : IT 0 τ2s := ⟨by simp [τ2s, τ1s, τ0, hPosτ, iidDraws, runP], by simp [iidDraws, runP],
        fun _ h => absurd h (Nat.not_lt_zero _), fun _ _ => ⟨rfl, rfl, rfl⟩,
        by simp [τ2s, τ1s, τ0, rNτ], by simp [τ2s, τ1s, τ0, rPτ], by simp [τ2s, τ1s, τ0, rQmτ],
        by simp [τ2s, τ1s, τ0, rWJTτ], by simp [τ2s, τ1s, τ0, rWJP2τ], by simp [τ2s, τ1s, τ0, rKaτ],
        by simp [τ2s, τ1s, τ0], by simp [τ2s], hArrτ⟩
      obtain ⟨τ3s, c3s, p3, hc3s, hIT3⟩ := rep_inv (E := E) (s := bT) (c := hkT) (n := hkR) (σ := τ2s)
        (by rw [rR2]; exact hRs_w) perTerm IT hIT0 (by
          intro t ht υ ⟨hPosυ, hLenυ, hCurυ, hOldυ, rNυ, rPυ, rQmυ, rWJTυ, rWJP2υ, rKaυ, rSυ, rOffυ, hArrυ⟩
          rw [rR2] at ht
          set υ0 := υ.set hkT t
          obtain ⟨υ1, c1t, q1s, hc1t, hPos1, hSg1, hW1, hPh1, hFr1, hArr1⟩ :=
            hsDrawTermC_den E ρw hρ υ0 P s (KaR3 n) wt φ hw hnw hsn hP hAn hKaw hWJT_w hWJP2_lt hPw hQw hNPw hNQw hρw
              (by simp [υ0, rNυ]) (by simp [υ0, rPυ]) (by simp [υ0, rQmυ]) (by simp [υ0, rWJTυ]) (by simp [υ0, rWJP2υ])
              (by simp [υ0, rKaυ]) (by simp [υ0, rSυ])
              (fun j hj => by rw [show υ0.arr aHsWJP j = σ.arr aHsWJP j from congrFun (hArrυ aHsWJP (by decide) (by decide) (by decide) (by decide)) j]; exact hWJP j hj)
              (fun i => by rw [show υ0.arr 2 i.val = σ.arr 2 i.val from congrFun (hArrυ 2 (by decide) (by decide) (by decide) (by decide)) i.val]; exact hWt i)
              (fun i => by rw [show υ0.arr aHsPhi i.val = σ.arr aHsPhi i.val from congrFun (hArrυ aHsPhi (by decide) (by decide) (by decide) (by decide)) i.val]; exact hPhi i)
          have hKeepT : ∀ v ∈ [hsN, hsP, hsQmod, hsWJT, hsWJP2, hsKa, hkS, hkOff, hkT], v ∉ wr hsDrawTermC := by
            simp [wr, hsDrawTermC, pickC, initA, pkBody, pkTry, pkHit, shC, shB, p2C, unifC, unifB, hsDrawElemC, hsLookupWJC]
          have hOff1 : υ1.reg hkOff = off := by rw [hFr1 hkOff (hKeepT hkOff (by simp))]; simp [υ0, rOffυ]
          have hT1 : υ1.reg hkT = t := by rw [hFr1 hkT (hKeepT hkT (by simp))]; simp [υ0]
          have hIdx_lt : off + t < 2 ^ E.w := by omega
          have hAidx : E.A * (off + t + 1) ≤ 2 ^ (E.w - 1) := le_trans (Nat.mul_le_mul_left _ (by omega)) hASk
          have eIdx : ev E υ1 (.bin .add (.r hkOff) (.r hkT)) = off + t :=
            ev_add (ev_r' hOff1 hOff_w) (ev_r' hT1 (by omega)) hIdx_lt
          set eNew := (runP termP ρw υ0.pos).1
          have heNew_lt : eNew.1 < 2 ^ E.w ∧ eNew.2.1 < 2 ^ E.w ∧ eNew.2.2 < 2 ^ E.w := by
            dsimp only [eNew, termP, drawHarmTerm]
            simp only [runP_bind]
            rcases runP (pickSub (w := E.w) (range n) s (KaR3 n)) ρw υ0.pos with ⟨_ | S', q'⟩
            · simp [runP]; omega
            · simp only [runP_bind, runP_ret]
              rcases hfe : (runP (drawHarmForElems (w := E.w) (F_hs n) P wt φ (KaR3 n) (elems S')) ρw q').1 with _ | ⟨sg', W', Φ'⟩
              · simp [encodeHarmOpt]; omega
              · -- `W' < P`, `Φ' < Qmod n`
                have hlt : ∀ (l : List ℕ) (r : ℕ) (sg : Bool) (W Φ : ℕ) (q : ℕ),
                    runP (drawHarmForElems (w := E.w) (F_hs n) P wt φ (KaR3 n) l) ρw r = (some (sg, W, Φ), q) →
                    W < P ∧ Φ < Qmod n := by
                  intro l; induction l with
                  | nil => intro r sg W Φ q h; simp [drawHarmForElems, runP] at h; rcases h with ⟨⟨_, rfl, rfl⟩, _⟩; exact ⟨hP, NeZero.pos _⟩
                  | cons a rest _ =>
                    intro r sg W Φ q h
                    simp only [drawHarmForElems, runP_bind] at h
                    rcases h1 : runP (drawHarmElem (w := E.w) (F_hs n) n (KaR3 n)) ρw r with ⟨_ | ⟨_, _, _⟩, q''⟩
                    · rw [h1] at h; simp [runP] at h
                    · rw [h1] at h; simp only [runP_bind] at h
                      rcases h2 : runP (drawHarmForElems (w := E.w) (F_hs n) P wt φ (KaR3 n) rest) ρw q'' with ⟨_ | ⟨_, _, _⟩, q'''⟩
                      · rw [h2] at h; simp [runP] at h
                      · rw [h2] at h; simp only [runP_ret, Prod.mk.injEq, Option.some.injEq] at h
                        rcases h with ⟨⟨_, rfl, rfl⟩, _⟩
                        exact ⟨Nat.mod_lt _ hP, Nat.mod_lt _ (NeZero.pos _)⟩
                obtain ⟨hW', hΦ'⟩ := hlt (elems S') q' sg' W' Φ' _ (Prod.ext hfe rfl)
                simp only [encodeHarmOpt]; refine ⟨by split_ifs <;> omega, by omega, by omega⟩
          have q2s := den_sto_eq (E := E) (σ := υ1) (a := aHsSkSg) (i := .bin .add (.r hkOff) (.r hkT)) (v := .r hkSg)
            (by simp [sf]) (by simp [sf]) eIdx (ev_r' hSg1 heNew_lt.1) hAidx
          set υ2 := υ1.setA aHsSkSg (off + t) eNew.1
          have eIdx2 : ev E υ2 (.bin .add (.r hkOff) (.r hkT)) = off + t :=
            ev_add (ev_r' (by simp [υ2, hOff1]) hOff_w) (ev_r' (by simp [υ2, hT1]) (by omega)) hIdx_lt
          have q3s := den_sto_eq (E := E) (σ := υ2) (a := aHsSkW) (i := .bin .add (.r hkOff) (.r hkT)) (v := .r hkW)
            (by simp [sf]) (by simp [sf]) eIdx2 (ev_r' (by simp [υ2, hW1]) heNew_lt.2.1) hAidx
          set υ3 := υ2.setA aHsSkW (off + t) eNew.2.1
          have eIdx3 : ev E υ3 (.bin .add (.r hkOff) (.r hkT)) = off + t :=
            ev_add (ev_r' (by simp [υ3, υ2, hOff1]) hOff_w) (ev_r' (by simp [υ3, υ2, hT1]) (by omega)) hIdx_lt
          have q4s := den_sto_eq (E := E) (σ := υ3) (a := aHsSkPh) (i := .bin .add (.r hkOff) (.r hkT)) (v := .r hkPh)
            (by simp [sf]) (by simp [sf]) eIdx3 (ev_r' (by simp [υ3, υ2, hPh1]) heNew_lt.2.2) hAidx
          set υ4 := υ3.setA aHsSkPh (off + t) eNew.2.2
          have hrun_add := runP_iidDraws_add E ρw termP t 1 q0
          have hrun_1 : runP (iidDraws 1 termP) ρw υ0.pos = ([eNew], (runP termP ρw υ0.pos).2) := by
            simp [iidDraws, runP_bind, runP_ret, eNew]
          have hpos_eq : υ0.pos = (runP (iidDraws t termP) ρw q0).2 := hPosυ
          dsimp only at hrun_add
          rw [← hpos_eq, hrun_1] at hrun_add
          refine ⟨υ4, _, den_seq q1s (den_seq q2s (den_seq q3s q4s)), ?_,
            by rw [hrun_add]; exact hPos1, by rw [hrun_add]; simp [hLenυ], ?_, ?_,
            by rw [show υ4.reg hsN = υ1.reg hsN from rfl, hFr1 hsN (hKeepT hsN (by simp))]; simp [υ0, rNυ],
            by rw [show υ4.reg hsP = υ1.reg hsP from rfl, hFr1 hsP (hKeepT hsP (by simp))]; simp [υ0, rPυ],
            by rw [show υ4.reg hsQmod = υ1.reg hsQmod from rfl, hFr1 hsQmod (hKeepT hsQmod (by simp))]; simp [υ0, rQmυ],
            by rw [show υ4.reg hsWJT = υ1.reg hsWJT from rfl, hFr1 hsWJT (hKeepT hsWJT (by simp))]; simp [υ0, rWJTυ],
            by rw [show υ4.reg hsWJP2 = υ1.reg hsWJP2 from rfl, hFr1 hsWJP2 (hKeepT hsWJP2 (by simp))]; simp [υ0, rWJP2υ],
            by rw [show υ4.reg hsKa = υ1.reg hsKa from rfl, hFr1 hsKa (hKeepT hsKa (by simp))]; simp [υ0, rKaυ],
            by rw [show υ4.reg hkS = υ1.reg hkS from rfl, hFr1 hkS (hKeepT hkS (by simp))]; simp [υ0, rSυ],
            by rw [show υ4.reg hkOff = υ1.reg hkOff from rfl]; exact hOff1,
            fun a h1 h2 h3 h4 => by funext p; simp [υ4, υ3, υ2, υ0, St.setA_arr, h2, h3, h4, congrFun (hArr1 a h1) p, congrFun (hArrυ a h1 h2 h3 h4) p]⟩
          · dsimp only [perTerm]; simp only [ecost_bin, ecost_r]
            nlinarith only [hc1t, hsn]
          · intro j hj
            rw [hrun_add]; dsimp only
            by_cases hjt : j = t
            · subst j
              have hget : ((runP (iidDraws t termP) ρw q0).1 ++ [eNew]).getD t (2, 0, 0) = eNew := by
                simp [List.getD_eq_getElem?_getD, hLenυ]
              rw [hget]
              simp [υ4, υ3, υ2, St.setA_arr, show aHsSkSg ≠ aHsSkW from by decide,
                show aHsSkSg ≠ aHsSkPh from by decide, show aHsSkW ≠ aHsSkPh from by decide]
            · have hjt' : j < t := by omega
              have hget : ((runP (iidDraws t termP) ρw q0).1 ++ [eNew]).getD j (2, 0, 0) =
                  (runP (iidDraws t termP) ρw q0).1.getD j (2, 0, 0) := by
                simp [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega : j < (runP (iidDraws t termP) ρw q0).1.length)]
              rw [hget]
              have hne_idx : off + j ≠ off + t := by omega
              have hp := hCurυ j hjt'
              simp only [υ4, υ3, υ2, St.setA_arr, hne_idx, and_false, ite_false,
                show aHsSkSg ≠ aHsSkW from by decide, show aHsSkSg ≠ aHsSkPh from by decide,
                show aHsSkW ≠ aHsSkPh from by decide, false_and,
                hArr1 aHsSkSg (by decide), hArr1 aHsSkW (by decide), hArr1 aHsSkPh (by decide)]
              exact hp
          · intro idx hidx
            have hne_idx : idx ≠ off + t := by omega
            have hp := hOldυ idx hidx
            simp only [υ4, υ3, υ2, St.setA_arr, hne_idx, and_false, ite_false,
              show aHsSkSg ≠ aHsSkW from by decide, show aHsSkSg ≠ aHsSkPh from by decide,
              show aHsSkW ≠ aHsSkPh from by decide, false_and,
              hArr1 aHsSkSg (by decide), hArr1 aHsSkW (by decide), hArr1 aHsSkPh (by decide)]
            exact hp)
      rw [rR2] at hc3s hIT3
      set τ4s := τ3s.set hkT Rs
      have hseq_step : runP (seqL (List.range (s + 1)) fDeg) ρw σ.pos =
          let prev := runP (seqL (List.range s) fDeg) ρw σ.pos
          let cur := runP (fDeg s) ρw prev.2
          (prev.1 ++ [(s, cur.1)], cur.2) := by
        rw [List.range_succ, runP_seqL_append]
        simp [seqL, runP_bind, runP_ret]
      refine ⟨τ4s, _, den_seq p1 (den_seq p2 (by simpa [rR2] using p3)), ?_,
        by rw [hseq_step]; exact hIT3.1, ⟨by rw [hseq_step]; simp [hLenτ], ?_⟩,
        by simp [τ4s, hIT3.2.2.2.2.1], by simp [τ4s, hIT3.2.2.2.2.2.1],
        by simp [τ4s, hIT3.2.2.2.2.2.2.1], by simp [τ4s, hIT3.2.2.2.2.2.2.2.1],
        by simp [τ4s, hIT3.2.2.2.2.2.2.2.2.1], by simp [τ4s, hIT3.2.2.2.2.2.2.2.2.2.1],
        hIT3.2.2.2.2.2.2.2.2.2.2.2.2⟩
      · simp only [ecost_ld, ecost_r]; omega
      · intro s' hs'
        rw [hseq_step]; dsimp only
        by_cases hss : s' = s
        · subst s'
          have hget : ((runP (seqL (List.range s) fDeg) ρw σ.pos).1 ++ [(s, (runP (fDeg s) ρw q0).1)]).getD s (0, []) =
              (s, (runP (fDeg s) ρw q0).1) := by
            simp [List.getD_eq_getElem?_getD, hLenτ]
          rw [hget]
          exact ⟨rfl, hIT3.2.1, fun t ht => hIT3.2.2.1 t ht⟩
        · have hs'lt : s' < s := by omega
          have hget : ((runP (seqL (List.range s) fDeg) ρw σ.pos).1 ++ [(s, (runP (fDeg s) ρw q0).1)]).getD s' (0, []) =
              (runP (seqL (List.range s) fDeg) ρw σ.pos).1.getD s' (0, []) := by
            simp [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega : s' < (runP (seqL (List.range s) fDeg) ρw σ.pos).1.length)]
          rw [hget]
          obtain ⟨h1, h2, h3⟩ := hPrevτ s' hs'lt
          refine ⟨h1, h2, fun t ht => ?_⟩
          have hidx_lt_off : (∑ r ∈ range s', RsNat n r) + t < off := by
            have hsub : (∑ r ∈ range s', RsNat n r) + RsNat n s' ≤ off := by
              rw [← sum_range_succ]; exact sum_le_sum_of_subset (range_mono (by omega))
            omega
          obtain ⟨ha1, ha2, ha3⟩ := hIT3.2.2.2.1 ((∑ r ∈ range s', RsNat n r) + t) hidx_lt_off
          rw [show τ4s.arr aHsSkSg _ = τ3s.arr aHsSkSg _ from rfl, ha1,
              show τ4s.arr aHsSkW _ = τ3s.arr aHsSkW _ from rfl, ha2,
              show τ4s.arr aHsSkPh _ = τ3s.arr aHsSkPh _ from rfl, ha3]
          exact h3 t ht)
  simp only [σ0, St.set_reg, ite_true] at hc1 hIS1
  set τ2 := τ1.set hkS (sMaxR3 n + 1)
  have hd : den E hsSketchC σ = (.ok τ2, _) := den_seq d0 (by simpa [σ0] using d1)
  have hsum_cost : ∑ i ∈ range (sMaxR3 n + 1), (RsNat n i * (perTerm + 3) + 25 + 3) =
      (∑ s ∈ range (sMaxR3 n + 1), RsNat n s) * (perTerm + 3) + 28 * (sMaxR3 n + 1) := by
    rw [sum_add_distrib, sum_add_distrib, ← sum_mul, sum_const, sum_const, card_range, smul_eq_mul, smul_eq_mul]
    ring
  refine ⟨τ2, _, hd, ?_, by simpa [τ2, hsSketchProg, fDeg] using hIS1.1,
    ⟨by simpa [τ2, hsSketchProg, fDeg] using hIS1.2.1.1, fun s hs => by simpa [τ2, hsSketchProg, fDeg] using hIS1.2.1.2 s (by omega)⟩,
    fun y hy => den_frame hsSketchC σ _ (by rw [hd]) y hy,
    fun a h1 h2 h3 h4 => hIS1.2.2.2.2.2.2.2.2 a h1 h2 h3 h4⟩
  · rw [hsum_cost] at hc1
    dsimp only [perTerm] at hc1
    simp only [ecost_bin, ecost_r, ecost_k, cc_one]
    have : (∑ s ∈ range (sMaxR3 n + 1), RsNat n s) * (n * (50 * KaR3 n + 90 * n + 420) + 180 + 3) ≤
        (∑ s ∈ range (sMaxR3 n + 1), RsNat n s) * (n * (50 * KaR3 n + 90 * n + 420) + 200) :=
      Nat.mul_le_mul_left _ (by omega)
    omega

end

end SS.Fast.Impl.HL

import Submission.Fast.Harmonic.HsNufft
import Submission.Fast.Liu5.StageErr
import Submission.Fast.Prob.Subset
import Submission.Fast.Alias.PrimeDraw

/-!
# Harmonic Sketch Estimator Program & Master Error Bound (`Harmonic/HsEst.lean`)

Provides the exact probabilistic program `hsEstProg` mirrored bit-for-bit by the Word-RAM Pillar A
top-level engine (`HL/HsSketch.lean`, `HL/HsTop.lean`), together with its master single-target
accuracy theorem `hsEstProg_err`:

1. `drawPhiQ`: exact uniform draw of `φ : Fin n → ZMod (Qmod n)` using `n` calls to `lowBits`.
2. `wJPref` / `lookupWJ`: monotone prefix-sum lookup for quantized harmonic weights `wJ F j`.
3. `drawHarmElem` / `drawHarmForElems` / `drawHarmTerm`: exact unscaled harmonic sketch sampler
   using `pickSub (range n) s (KaR3 n)` + `unifCapped (wJ_tot F n)` + 1-bit sign coin, emitting
   `(2, 0, 0)` (zero value) on rejection so `E[sketchElemC] = pOk * (HqVal / AsFun)` is exact.
4. `hsEstEval`: deterministic post-processing matching Word-RAM (`j = 0` direct scan,
   `j = 1 .. D` `nufftBucketsF` + `shiftDivF` + `phaseRecF` + deduplication + `classIdx` filter
   + `jcQ` accumulation + right-shift to scale `n + 20`).
5. `hsEstProg_err`: eventually in `n`, for every prime `P ∈ primeSet (L0R3 n) (k0R3 n)` and
   every `(wt, t)`, `Pr(‖z - VcQ P (Qmod n) wt t φ‖ ≥ 1 / 4) ≤ U_hs n := 2^{-1e-8 n}`.
-/

open Real Complex Finset Filter SS.Prob SS.Prob.Prog SS.Fast SS.Fast.Det SS.Fast.Liu5
open scoped Topology

namespace SS.Fast.Harmonic

/-! ## 1. Probabilistic Samplers, Lookup Table, and `hsEstProg` -/

/-- Prime-draw rejection budget for bucket prime `m ∈ primeSet (LmR3 n) (kmR3 n)`:
`128 * n` tries gives failure probability `≤ exp(-4) ≤ 1 / 16`. -/
def KprimeR3 (n : ℕ) : ℕ := 128 * n

/-- Draw `k` independent `L`-bit words as a list. -/
def drawPhiList {w : ℕ} (L : ℕ) : ℕ → Prog (BitVec w) (List ℕ)
  | 0 => ret []
  | k + 1 => Prog.bind (lowBits L) fun x => Prog.bind (drawPhiList L k) fun xs => ret (x :: xs)

/-- Exact uniform draw of `φ : Fin n → ZMod (Qmod n)` via `n` calls to `lowBits`. -/
def drawPhiQ {w : ℕ} (n : ℕ) : Prog (BitVec w) (Fin n → ZMod (Qmod n)) :=
  Prog.bind (drawPhiList (4 * (Nat.log2 n + 1)) n) fun xs =>
    ret (fun i => ((xs.getD i.val 0 : ℕ) : ZMod (Qmod n)))

/-- Prefix sums `wJPref F j = ∑_{i=1}^j wJ F i`. -/
def wJPref (F : ℕ) : ℕ → ℕ
  | 0 => 0
  | j + 1 => wJPref F j + wJ F (j + 1)

theorem wJPref_mono (F : ℕ) : Monotone (wJPref F) :=
  monotone_nat_of_le_succ fun j => Nat.le_add_right _ _

theorem wJPref_eq_sum (F : ℕ) : ∀ m, wJPref F m = ∑ i ∈ Icc 1 m, wJ F i
  | 0 => by simp [wJPref]
  | m + 1 => by
    rw [wJPref, wJPref_eq_sum F m]
    have h1 : Icc 1 (m + 1) = insert (m + 1) (Icc 1 m) := by
      ext x; simp only [mem_Icc, mem_insert]; omega
    rw [h1, sum_insert (by simp), add_comm]

theorem wJPref_eq_wJ_tot (F n : ℕ) : wJPref F n = wJ_tot F n := wJPref_eq_sum F n

/-- Linear prefix-table lookup returning `j ∈ {1, ..., n}` for `u < wJ_tot F n`. -/
def lookupWJ (F n u : ℕ) : ℕ :=
  ((List.range n).filter (fun j0 => decide (wJPref F (j0 + 1) ≤ u))).length + 1

theorem lookupWJ_eq_iff {F n u j : ℕ} (hu : u < wJ_tot F n) (hj1 : 1 ≤ j) (hjn : j ≤ n) :
    lookupWJ F n u = j ↔ wJPref F (j - 1) ≤ u ∧ u < wJPref F j := by
  have hmono := wJPref_mono F
  have hfilt : ∀ k ≤ n, wJPref F k ≤ u → (k < n → u < wJPref F (k + 1)) →
      (List.range n).filter (fun j0 => decide (wJPref F (j0 + 1) ≤ u)) = List.range k := by
    intro k hkn hlo hhi
    have hsplit : List.range n = List.range k ++ (List.range (n - k)).map (k + ·) := by
      rw [← List.range_add, Nat.add_sub_cancel' hkn]
    rw [hsplit, List.filter_append]
    have h1 : (List.range k).filter (fun j0 => decide (wJPref F (j0 + 1) ≤ u)) = List.range k := by
      rw [List.filter_eq_self]
      intro j0 hj0; simp only [List.mem_range] at hj0; simp only [decide_eq_true_eq]
      exact (hmono (by omega : j0 + 1 ≤ k)).trans hlo
    have h2 : ((List.range (n - k)).map (k + ·)).filter (fun j0 => decide (wJPref F (j0 + 1) ≤ u)) = [] := by
      rw [List.filter_eq_nil_iff]
      intro x hx; simp only [List.mem_map, List.mem_range] at hx
      rcases hx with ⟨t, ht, rfl⟩
      simp only [decide_eq_true_eq, not_le]
      exact lt_of_lt_of_le (hhi (by omega)) (hmono (by omega))
    rw [h1, h2, List.append_nil]
  constructor
  · intro heq
    have hlen : ((List.range n).filter (fun j0 => decide (wJPref F (j0 + 1) ≤ u))).length = j - 1 := by
      unfold lookupWJ at heq; omega
    have hex : ∃ k < n, wJPref F k ≤ u ∧ u < wJPref F (k + 1) := by
      by_contra hno; push Not at hno
      have hall : ∀ k ≤ n, wJPref F k ≤ u := by
        intro k; induction k with
        | zero => intro _; simp [wJPref]
        | succ m ih => intro hm; exact hno m (by omega) (ih (by omega))
      have := hall n le_rfl
      rw [wJPref_eq_wJ_tot] at this; omega
    obtain ⟨k, hkn, hklo, hkhi⟩ := hex
    have hf := hfilt k hkn.le hklo (fun _ => hkhi)
    rw [hf, List.length_range] at hlen
    have hkj : k = j - 1 := hlen
    have hk1 : k + 1 = j := by omega
    rw [← hkj, ← hk1]; exact ⟨hklo, hkhi⟩
  · rintro ⟨hlo, hhi⟩
    have hf := hfilt (j - 1) (by omega) hlo (fun _ => by rwa [Nat.sub_add_cancel hj1])
    unfold lookupWJ; rw [hf, List.length_range]; omega

theorem card_lookupWJ {F n j : ℕ} (hj1 : 1 ≤ j) (hjn : j ≤ n) :
    ((range (wJ_tot F n)).filter (fun u => lookupWJ F n u = j)).card = wJ F j := by
  have hmono := wJPref_mono F
  have hset : (range (wJ_tot F n)).filter (fun u => lookupWJ F n u = j) = Ico (wJPref F (j - 1)) (wJPref F j) := by
    ext u; simp only [mem_filter, mem_range, mem_Ico]
    constructor
    · rintro ⟨hu, heq⟩; exact (lookupWJ_eq_iff hu hj1 hjn).mp heq
    · rintro ⟨hlo, hhi⟩
      have hu : u < wJ_tot F n := lt_of_lt_of_le hhi (by rw [← wJPref_eq_wJ_tot]; exact hmono hjn)
      exact ⟨hu, (lookupWJ_eq_iff hu hj1 hjn).mpr ⟨hlo, hhi⟩⟩
  rw [hset, Nat.card_Ico]
  have hstep : wJPref F j = wJPref F (j - 1) + wJ F j := by
    conv_lhs => rw [show j = (j - 1) + 1 by omega]
    simp only [wJPref, Nat.sub_add_cancel hj1]
  omega

/-- Draw one harmonic index `j ∈ {1, ..., n}` with weight `wJ F j`, sign bit `(j + 1) % 2 = 1`,
and coin `b ∈ {0, 1}`. -/
def drawHarmElem {w : ℕ} (F n Ka : ℕ) : Prog (BitVec w) (Option (Bool × ℕ × ℕ)) :=
  Prog.bind (unifCapped (wJ_tot F n) (bitsFor (wJ_tot F n)) Ka) fun ou =>
    match ou with
    | none => ret none
    | some u =>
      Prog.bind (lowBits 1) fun b =>
        let j := lookupWJ F n u
        ret (some (decide ((j + 1) % 2 = 1), j, b))

/-- Accumulate `drawHarmElem` across the ascending elements `is : List ℕ` of a chosen `s`-subset. -/
def drawHarmForElems {w n : ℕ} (F P : ℕ) (wt : Fin n → ℕ) (φ : Fin n → ZMod (Qmod n)) (Ka : ℕ) :
    List ℕ → Prog (BitVec w) (Option (Bool × ℕ × ℕ))
  | [] => ret (some (false, 0, 0))
  | i :: rest =>
    Prog.bind (drawHarmElem F n Ka) fun oe =>
      match oe with
      | none => ret none
      | some (sgn, j, b) =>
        Prog.bind (drawHarmForElems F P wt φ Ka rest) fun orst =>
          match orst with
          | none => ret none
          | some (sg, W, Φ) =>
            let wi := if h : i < n then wt ⟨i, h⟩ % P else 0
            let φi := if h : i < n then (φ ⟨i, h⟩).val else 0
            let Q := Qmod n
            let dW := if b = 0 then (j * wi) % P else (P - (j * wi) % P) % P
            let dΦ := if b = 0 then (j * φi) % Q else (Q - (j * φi) % Q) % Q
            ret (some (xor sg sgn, (W + dW) % P, (Φ + dΦ) % Q))

/-- Encode `Option (Bool × ℕ × ℕ)` as `(sg ∈ {0, 1, 2}, W, Φ)` (`none ↦ (2, 0, 0)`). -/
def encodeHarmOpt (o : Option (Bool × ℕ × ℕ)) : ℕ × ℕ × ℕ :=
  match o with
  | none => (2, 0, 0)
  | some (sg, W, Φ) => (if sg then 1 else 0, W, Φ)

/-- Draw one unscaled harmonic sketch triple `(sg, W, Φ)` of degree `s`. -/
def drawHarmTerm {w n : ℕ} (F P : ℕ) (wt : Fin n → ℕ) (φ : Fin n → ZMod (Qmod n)) (s Ka : ℕ) :
    Prog (BitVec w) (ℕ × ℕ × ℕ) :=
  Prog.bind (pickSub (range n) s Ka) fun oS =>
    match oS with
    | none => ret (2, 0, 0)
    | some S =>
      Prog.bind (drawHarmForElems F P wt φ Ka (elems S)) fun oe =>
        ret (encodeHarmOpt oe)

/-- Draw all unscaled harmonic sketches for `s = 0 .. sMaxR3 n`. -/
def hsSketchProg {w n : ℕ} (P : ℕ) (wt : Fin n → ℕ) (φ : Fin n → ZMod (Qmod n)) :
    Prog (BitVec w) (List (ℕ × List (ℕ × ℕ × ℕ))) :=
  seqL (List.range (sMaxR3 n + 1)) fun s =>
    iidDraws (RsNat n s) (drawHarmTerm (F_hs n) P wt φ s (KaR3 n))

/-- Draw one bucket-recovery trial `(m, c0)` (`m ∈ primeSet (LmR3 n) (kmR3 n)`, `c0 ∈ [0, P)`). -/
def drawBucketTrial {w : ℕ} (n P : ℕ) : Prog (BitVec w) (Option (ℕ × ℕ)) :=
  Prog.bind (primeDraw (LmR3 n) (kmR3 n) (KprimeR3 n)) fun om =>
    match om with
    | none => ret none
    | some m =>
      Prog.bind (unifCapped P (bitsFor P) (KaR3 n)) fun oc0 =>
        match oc0 with
        | none => ret none
        | some c0 => ret (some (m, c0))

/-- Recover candidate progression indices `l < K_j` for one class `j` from `skAll` and `trials`. -/
def hsRecoverClass (n P j a b : ℕ) (skAll : List (ℕ × List (ℕ × ℕ × ℕ)))
    (trials : List (Option (ℕ × ℕ))) : Finset ℕ :=
  let F := F_hs n
  let κ := fftExpR3 n
  let Q := Qmod n
  let Kj := KClass n P j
  let R := RPhR3 P
  let M := tayDegR3 n
  (trials.flatMap fun ot =>
    match ot with
    | none => []
    | some (m, c0) =>
      if hm : m ≤ 2 ^ κ then
        skAll.flatMap fun p =>
          let sk := p.2
          let U : ℕ → Fin m → ℤ × ℤ := fun r h =>
            shiftDivF F (nufftBucketsF F κ P Q Kj m M a b c0 (crPh r) hm sk h)
          ((List.finRange m).map fun h => phaseRecF P R (fun r => U r h)).filter (· < Kj)
      else []).toFinset

/-- Deterministic fixed-point accumulation across classes `j = 0 .. DClass n P`,
returning `A_out` at fractional scale `n + 20` (so `(2^n) * toC (n + 20) A_out ≈ VcQ`). -/
def hsEstEval {n : ℕ} (P t : ℕ) (wt : Fin n → ℕ) (φ : Fin n → ZMod (Qmod n))
    (a b : ℕ) (skAll : List (ℕ × List (ℕ × ℕ × ℕ))) (trials : List (Option (ℕ × ℕ))) : ℤ × ℤ :=
  let F := F_hs n
  let Q := Qmod n
  let D := DClass n P
  let Zp := ZpowF F n
  let clsOf (l : ℕ) : ℕ := classIdx D Zp (fNormF n F F P wt ((a * l + b) % P) φ, 0)
  let jcOf (l : ℕ) : ℤ × ℤ := jcQ F F P Q t ((a * l + b) % P) (fun i => (φ i).val) wt
  let classSum (j : ℕ) : ℤ × ℤ :=
    let Kj := KClass n P j
    let cands : Finset ℕ := if j = 0 then range Kj else hsRecoverClass n P j a b skAll trials
    let filt := cands.filter (fun l => l < Kj ∧ clsOf l = j)
    let rawSum := ∑ l ∈ filt, jcOf l
    (rawSum.1 / (Kj : ℤ), rawSum.2 / (Kj : ℤ))
  let A_raw : ℤ × ℤ := ∑ j ∈ range (D + 1), classSum j
  shiftDivF (F - (n + 20)) A_raw

/-- Complete Pillar A harmonic-sketch estimator program matching Word-RAM `hsChkC` bit-for-bit. -/
noncomputable def hsEstProg {w n : ℕ} (P t : ℕ) (wt : Fin n → ℕ) :
    Prog (BitVec w) (Option ((Fin n → ZMod (Qmod n)) × ℂ)) :=
  Prog.bind (drawPhiQ n) fun φ =>
    Prog.bind (hsSketchProg P wt φ) fun skAll =>
      Prog.bind (unifCapped (P - 1) (bitsFor (P - 1)) (KaR3 n)) fun oa0 =>
        match oa0 with
        | none => ret none
        | some a0 =>
          Prog.bind (unifCapped P (bitsFor P) (KaR3 n)) fun ob =>
            match ob with
            | none => ret none
            | some b =>
              Prog.bind (iidDraws (TRecR3 n) (drawBucketTrial n P)) fun trials =>
                let A_out := hsEstEval P t wt φ (a0 + 1) b skAll trials
                ret (some (φ, ((2 : ℝ) ^ n : ℂ) * toC (n + 20) A_out))

/-- Exponentially small single-target error bound for `hsEstProg`. -/
noncomputable def U_hs (n : ℕ) : ℝ := (2 : ℝ) ^ (-(1 / 100000000 : ℝ) * (n : ℝ))

/-! ## 2. Exact Expectations (`drawPhiQ`, `pickSub`, `drawHarmTerm`, Fubini) & Sketch Laws -/

/-- Fubini commutation of two independent `Prog (BitVec w)` programs. -/
theorem E_bind_comm {w : ℕ} {α β : Type} (p : Prog (BitVec w) α) (q : Prog (BitVec w) β)
    (f : α → β → ℝ) :
    E p (fun a => E q (fun b => f a b)) = E q (fun b => E p (fun a => f a b)) := by
  induction p with
  | ret a => rfl
  | draw k ih =>
    simp only [E]
    have hih : ∀ x : BitVec w, E (k x) (fun a => E q (fun b => f a b)) =
        E q (fun b => E (k x) (fun a => f a b)) := fun x => ih x
    simp_rw [hih, ← E_sum]
    rw [div_eq_inv_mul, ← E_smul]
    congr 1; funext b; rw [div_eq_inv_mul]

/-- Universal support predicate on `Prog W α`. -/
def allQ {W α : Type} : Prog W α → (α → Prop) → Prop
  | .ret a, P => P a
  | .draw k, P => ∀ x, allQ (k x) P

theorem allQ_bind {W α β : Type} (p : Prog W α) (g : α → Prog W β) (P : β → Prop) :
    allQ (Prog.bind p g) P ↔ allQ p (fun a => allQ (g a) P) := by
  induction p with
  | ret a => rfl
  | draw k ih => simp only [Prog.bind, allQ, ih]

theorem allQ_mono {W α : Type} (p : Prog W α) {P Q : α → Prop}
    (hp : allQ p P) (h : ∀ a, P a → Q a) : allQ p Q := by
  induction p with
  | ret a => exact h a hp
  | draw k ih => intro x; exact ih x (hp x)

theorem E_mono_allQ {W α : Type} [Fintype W] [Nonempty W] (p : Prog W α) {P : α → Prop}
    {f g : α → ℝ} (hp : allQ p P) (h : ∀ a, P a → f a ≤ g a) : E p f ≤ E p g := by
  induction p with
  | ret a => exact h a hp
  | draw k ih =>
    simp only [E]
    exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun x _ => ih x (hp x)) (Nat.cast_nonneg _)

/-- Self-contained product monotonicity for nonnegative real functions. -/
private lemma prod_le_prod_nn {ι : Type*} (s : Finset ι) {f g : ι → ℝ}
    (h0 : ∀ i ∈ s, 0 ≤ f i) (h1 : ∀ i ∈ s, f i ≤ g i) : ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hf0 : 0 ≤ f a := h0 a (Finset.mem_insert_self a t)
    have hft0 : 0 ≤ ∏ i ∈ t, f i := Finset.prod_nonneg fun i hi => h0 i (Finset.mem_insert_of_mem hi)
    exact mul_le_mul (h1 a (Finset.mem_insert_self a t))
      (ih (fun i hi => h0 i (Finset.mem_insert_of_mem hi)) (fun i hi => h1 i (Finset.mem_insert_of_mem hi)))
      hft0 (hf0.trans (h1 a (Finset.mem_insert_self a t)))

/-- All-fail probability across `R` independent `iidDraws`. -/
theorem E_iidDraws_all_fail {w : ℕ} {α : Type} (R : ℕ) (p : Prog (BitVec w) α)
    (bad : α → Prop) [DecidablePred bad] {q : ℝ} (hq : 0 ≤ q)
    (h1 : E p (fun a => if bad a then (1 : ℝ) else 0) ≤ q) :
    E (iidDraws R p) (fun xs => if ∀ a ∈ xs, bad a then (1 : ℝ) else 0) ≤ q ^ R := by
  induction R with
  | zero => simp [iidDraws, E_ret]
  | succ R ih =>
    simp only [iidDraws, E_bind, E_ret]
    have hstep : ∀ a : α,
        E (iidDraws R p) (fun xs => if ∀ x ∈ a :: xs, bad x then (1 : ℝ) else 0) =
          (if bad a then (1 : ℝ) else 0) * E (iidDraws R p) (fun xs => if ∀ x ∈ xs, bad x then (1 : ℝ) else 0) := by
      intro a; by_cases ha : bad a
      · rw [if_pos ha, one_mul]; congr 1; funext xs; simp [ha]
      · rw [if_neg ha, zero_mul]
        have hz : (fun xs : List α => if ∀ x ∈ a :: xs, bad x then (1 : ℝ) else 0) = fun _ => 0 := by
          funext xs; rw [if_neg]; intro h; exact ha (h a List.mem_cons_self)
        rw [hz, E_const]
    simp_rw [hstep]
    have hcomm : (fun a => (if bad a then (1 : ℝ) else 0) *
        E (iidDraws R p) (fun xs => if ∀ x ∈ xs, bad x then (1 : ℝ) else 0)) =
        (fun a => E (iidDraws R p) (fun xs => if ∀ x ∈ xs, bad x then (1 : ℝ) else 0) *
          (if bad a then (1 : ℝ) else 0)) := by funext a; ring
    rw [hcomm, E_smul, pow_succ]
    exact mul_le_mul ih h1 (E_nonneg _ fun _ => by split_ifs <;> norm_num) (pow_nonneg hq R)

/-- Exact expectation of `drawPhiQ n`: uniform average over all `φ : Fin n → ZMod (Qmod n)`. -/
theorem E_drawPhiQ {w : ℕ} (n : ℕ) (hw : 4 * (Nat.log2 n + 1) ≤ w)
    (g : (Fin n → ZMod (Qmod n)) → ℝ) :
    E (drawPhiQ (w := w) n) g =
      (1 / (Qmod n : ℝ) ^ n) * ∑ φ : Fin n → ZMod (Qmod n), g φ := by
  set L := 4 * (Nat.log2 n + 1)
  have hQ : Qmod n = 2 ^ L := rfl
  have hgen : ∀ (k : ℕ) (f : (Fin k → ZMod (Qmod n)) → ℝ),
      E (drawPhiList (w := w) L k) (fun xs => f (fun i => ((xs.getD i.val 0 : ℕ) : ZMod (Qmod n)))) =
        (1 / (Qmod n : ℝ) ^ k) * ∑ φ : Fin k → ZMod (Qmod n), f φ := by
    intro k; induction k with
    | zero =>
      intro f
      simp only [drawPhiList, E_ret, pow_zero, div_one, one_mul]
      rw [Fintype.sum_unique]; congr 1; funext i; exact Fin.elim0 i
    | succ k ih =>
      intro f
      simp only [drawPhiList, E_bind, E_ret]
      rw [E_lowBits L hw]
      have hstep : ∀ x : ℕ,
          E (drawPhiList (w := w) L k)
            (fun xs => f (fun i => (((x :: xs).getD i.val 0 : ℕ) : ZMod (Qmod n)))) =
          (1 / (Qmod n : ℝ) ^ k) * ∑ ψ : Fin k → ZMod (Qmod n), f (Fin.cons ((x : ℕ) : ZMod (Qmod n)) ψ) := by
        intro x
        have heq : (fun xs : List ℕ => f (fun i => (((x :: xs).getD i.val 0 : ℕ) : ZMod (Qmod n)))) =
            (fun xs : List ℕ => f (Fin.cons ((x : ℕ) : ZMod (Qmod n)) (fun i : Fin k => ((xs.getD i.val 0 : ℕ) : ZMod (Qmod n))))) := by
          funext xs; congr 1; funext i; refine Fin.cases ?_ ?_ i <;> simp
        rw [heq]; exact ih (fun ψ => f (Fin.cons ((x : ℕ) : ZMod (Qmod n)) ψ))
      simp_rw [hstep, ← mul_sum]; rw [← hQ]
      have hQR : (Qmod n : ℝ) = (2 : ℝ) ^ L := by exact_mod_cast hQ
      have hsum_x : ∑ x ∈ range (Qmod n), ∑ ψ : Fin k → ZMod (Qmod n), f (Fin.cons ((x : ℕ) : ZMod (Qmod n)) ψ) =
          ∑ φ : Fin (k + 1) → ZMod (Qmod n), f φ := by
        let e1 : ZMod (Qmod n) ≃ Fin (Qmod n) :=
          { toFun := fun a => ⟨a.val, ZMod.val_lt a⟩
            invFun := fun i => (i.val : ZMod (Qmod n))
            left_inv := fun a => ZMod.natCast_zmod_val a
            right_inv := fun i => Fin.ext (ZMod.val_natCast_of_lt i.isLt) }
        have h1 : ∑ x ∈ range (Qmod n), ∑ ψ : Fin k → ZMod (Qmod n), f (Fin.cons ((x : ℕ) : ZMod (Qmod n)) ψ) =
            ∑ a : ZMod (Qmod n), ∑ ψ : Fin k → ZMod (Qmod n), f (Fin.cons a ψ) := by
          rw [← Fin.sum_univ_eq_sum_range]
          exact (Fintype.sum_equiv e1 _ _ (fun a => by simp [e1])).symm
        rw [h1, ← Fintype.sum_prod_type']
        let e2 : (ZMod (Qmod n) × (Fin k → ZMod (Qmod n))) ≃ (Fin (k + 1) → ZMod (Qmod n)) :=
          { toFun := fun p => Fin.cons p.1 p.2
            invFun := fun φ => (φ 0, fun i => φ i.succ)
            left_inv := fun ⟨a, ψ⟩ => by ext <;> simp
            right_inv := fun φ => by funext i; refine Fin.cases ?_ ?_ i <;> simp }
        exact Fintype.sum_equiv e2 _ _ (fun _ => rfl)
      rw [hsum_x, pow_succ, ← hQR]
      have hQ0 : (Qmod n : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne (Qmod n)
      field_simp [hQ0]
  unfold drawPhiQ; rw [E_bind]; simp only [E_ret]
  exact hgen n g

/-- Constant success probability of `pickSub` on a set of size `N` drawing `s` elements with cap `Ka`. -/
noncomputable def pPick (N s Ka : ℕ) : ℝ :=
  ∏ r ∈ range s, (1 - ((2 ^ bitsFor (N - r) - ((N - r : ℕ) : ℝ)) / 2 ^ bitsFor (N - r)) ^ Ka)

/-- Exact expectation of `pickSub G s Ka` when `g none = 0`. -/
theorem E_pickSub_eq_zero_none {w : ℕ} (Ka N : ℕ) (hK : ∀ c, c ≤ N → bitsFor c ≤ w) :
    ∀ (s : ℕ) (G : Finset ℕ) (g : Option (Finset ℕ) → ℝ),
      g none = 0 → s ≤ G.card → G.card ≤ N →
      E (pickSub (w := w) G s Ka) g =
        pPick G.card s Ka * avg (G.powersetCard s) (fun S => g (some S)) := by
  intro s; induction s with
  | zero => intro G g _ _ _; simp [pickSub, pPick, avg, E_ret]
  | succ s ih =>
    intro G g hg0 hs hGN
    have hG : 0 < G.card := by omega
    set L := bitsFor G.card
    have hL : G.card ≤ 2 ^ L := bitsFor_le _
    unfold pickSub; rw [E_bind]
    set inner : Option ℕ → ℝ := fun o => E (match o with
      | none => ret none
      | some d => Prog.bind (pickSub (G.erase (nth G d)) s Ka) fun r => ret (r.map (insert (nth G d)))) g
    have hnone : inner none = 0 := by simp [inner, E_ret, hg0]
    change E (unifCapped G.card L Ka) inner = _
    rw [E_unifCapped G.card L hG hL (hK _ hGN) inner Ka, hnone, mul_zero, add_zero]
    have hmem : ∀ d ∈ range G.card, nth G d ∈ G := fun d hd => by
      have := sum_nth G (fun x => if x ∈ G then (0 : ℝ) else 1)
      by_contra hc
      have h1 : (1 : ℝ) ≤ ∑ d' ∈ range G.card, (if nth G d' ∈ G then (0 : ℝ) else 1) :=
        (le_of_eq (by simp [hc])).trans (single_le_sum (f := fun d' => if nth G d' ∈ G then (0 : ℝ) else 1)
          (fun _ _ => by split_ifs <;> norm_num) hd)
      rw [this, sum_congr rfl fun x hx => if_pos hx, sum_const_zero] at h1; linarith
    have hd : ∀ d ∈ range G.card, inner (some d) =
        pPick (G.card - 1) s Ka * avg ((G.erase (nth G d)).powersetCard s) (fun T => g (some (insert (nth G d) T))) := by
      intro d hd
      simp only [inner, E_bind, E_ret]
      have hc := card_erase_of_mem (hmem d hd)
      have hrec := ih (G.erase (nth G d)) (fun r => g (r.map (insert (nth G d))))
        (by simp [hg0]) (by omega) (by omega)
      simpa [hc] using hrec
    rw [sum_congr rfl hd, ← mul_sum, mul_div_assoc]
    have havg : (∑ d ∈ range G.card, avg ((G.erase (nth G d)).powersetCard s)
        (fun T => g (some (insert (nth G d) T)))) / (G.card : ℝ) =
        avg (G.powersetCard (s + 1)) (fun S => g (some S)) := by
      rw [sum_nth G (fun x => avg ((G.erase x).powersetCard s) (fun T => g (some (insert x T))))]
      unfold avg
      have hc : ∀ x ∈ G, ((G.erase x).powersetCard s).card = (G.card - 1).choose s := fun x hx => by
        rw [card_powersetCard, card_erase_of_mem hx]
      have e2 : ∑ x ∈ G, (∑ T ∈ (G.erase x).powersetCard s, g (some (insert x T))) /
            (((G.erase x).powersetCard s).card : ℝ) =
          (∑ x ∈ G, ∑ T ∈ (G.erase x).powersetCard s, g (some (insert x T))) / ((G.card - 1).choose s : ℕ) := by
        rw [sum_div]; exact sum_congr rfl fun x hx => by rw [hc x hx]
      rw [e2, sum_insert_count G s (fun S => g (some S)), card_powersetCard]
      have hid := Nat.add_one_mul_choose_eq (G.card - 1) s
      rw [show G.card - 1 + 1 = G.card by omega] at hid
      have hidR : (G.card : ℝ) * ((G.card - 1).choose s : ℕ) = ((G.card.choose (s + 1) : ℕ) : ℝ) * (s + 1) := by
        exact_mod_cast hid
      have hcpos : (0 : ℝ) < ((G.card - 1).choose s : ℕ) := by exact_mod_cast Nat.choose_pos (by omega)
      have hGpos : (0 : ℝ) < G.card := by exact_mod_cast hG
      have hCpos : (0 : ℝ) < ((G.card.choose (s + 1) : ℕ) : ℝ) := by exact_mod_cast Nat.choose_pos (by omega)
      field_simp
      calc ((s : ℝ) + 1) * (∑ S ∈ G.powersetCard (s + 1), g (some S)) * ((G.card.choose (s + 1) : ℕ) : ℝ)
          = (∑ S ∈ G.powersetCard (s + 1), g (some S)) * (((G.card.choose (s + 1) : ℕ) : ℝ) * ((s : ℝ) + 1)) := by ring
        _ = (∑ S ∈ G.powersetCard (s + 1), g (some S)) * ((G.card : ℝ) * ((G.card - 1).choose s : ℕ)) := by rw [← hidR]
        _ = _ := by ring
    rw [havg, ← mul_assoc]; congr 1
    unfold pPick; rw [prod_range_succ', mul_comm]
    congr 1
    refine prod_congr rfl fun r _ => ?_
    have : G.card - (r + 1) = G.card - 1 - r := by omega
    rw [this]

/-- Constant success probability of `drawHarmElem`. -/
noncomputable def pElem (F n Ka : ℕ) : ℝ :=
  1 - ((2 ^ bitsFor (wJ_tot F n) - wJ_tot F n : ℝ) / 2 ^ bitsFor (wJ_tot F n)) ^ Ka

/-- Total constant success probability of `drawHarmTerm`: `pOk = pPick n s Ka * (pElem F n Ka)^s`. -/
noncomputable def pOk (F n s Ka : ℕ) : ℝ := pPick n s Ka * (pElem F n Ka) ^ s

theorem pOk_bounds {F n s Ka : ℕ} (hs : s ≤ n) (hW : 0 < wJ_tot F n) :
    (1 - (1 / 2 : ℝ) ^ Ka) ^ (2 * s) ≤ pOk F n s Ka ∧ pOk F n s Ka ≤ 1 := by
  have h12 : (0 : ℝ) ≤ 1 - (1 / 2 : ℝ) ^ Ka := by
    have : (1 / 2 : ℝ) ^ Ka ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    linarith
  have hfac : ∀ c : ℕ, 1 ≤ c →
      1 - (1 / 2 : ℝ) ^ Ka ≤ 1 - ((2 ^ bitsFor c - c : ℝ) / 2 ^ bitsFor c) ^ Ka ∧
      1 - ((2 ^ bitsFor c - c : ℝ) / 2 ^ bitsFor c) ^ Ka ≤ 1 := by
    intro c hc
    have hle : (c : ℝ) ≤ 2 ^ bitsFor c := by exact_mod_cast bitsFor_le c
    have hge : (2 : ℝ) ^ bitsFor c ≤ 2 * (c : ℝ) := by exact_mod_cast bitsFor_ge c hc
    have hnn : 0 ≤ (2 ^ bitsFor c - (c : ℝ)) / 2 ^ bitsFor c := div_nonneg (by linarith) (by positivity)
    have hlehalf : (2 ^ bitsFor c - (c : ℝ)) / 2 ^ bitsFor c ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    have hpow := pow_le_pow_left₀ hnn hlehalf Ka
    have hpow0 : 0 ≤ ((2 ^ bitsFor c - (c : ℝ)) / 2 ^ bitsFor c) ^ Ka := pow_nonneg hnn Ka
    exact ⟨by linarith, by linarith⟩
  have hpp_lo : (1 - (1 / 2 : ℝ) ^ Ka) ^ s ≤ pPick n s Ka := by
    unfold pPick
    calc (1 - (1 / 2 : ℝ) ^ Ka) ^ s = ∏ _r ∈ range s, (1 - (1 / 2 : ℝ) ^ Ka) := by rw [prod_const, card_range]
      _ ≤ _ := prod_le_prod_nn (range s) (fun _ _ => h12) fun r hr => (hfac (n - r) (by have := mem_range.mp hr; omega)).1
  have hpp_hi : pPick n s Ka ≤ 1 := by
    unfold pPick
    calc _ ≤ ∏ _r ∈ range s, (1 : ℝ) := prod_le_prod_nn (range s)
          (fun r hr => le_trans h12 (hfac (n - r) (by have := mem_range.mp hr; omega)).1)
          (fun r hr => (hfac (n - r) (by have := mem_range.mp hr; omega)).2)
      _ = 1 := by simp
  have hpe := hfac (wJ_tot F n) hW
  unfold pOk
  constructor
  · rw [two_mul, pow_add]
    exact mul_le_mul hpp_lo (pow_le_pow_left₀ h12 hpe.1 s) (pow_nonneg h12 s) (le_trans (pow_nonneg h12 s) hpp_lo)
  · have hpe_s : (pElem F n Ka) ^ s ≤ 1 := pow_le_one₀ (le_trans h12 hpe.1) hpe.2
    exact (mul_le_mul hpp_hi hpe_s (pow_nonneg (le_trans h12 hpe.1) s) zero_le_one).trans (by norm_num)

theorem norm_sketchElemC_le_one (P Q k : ℕ) (e : ℕ × ℕ × ℕ) : ‖sketchElemC P Q k e‖ ≤ 1 := by
  unfold sketchElemC
  split_ifs
  · rw [norm_cis1]
  · rw [norm_neg, norm_cis1]
  · rw [norm_zero]; exact zero_le_one

theorem sketchElemC_mod_k {P Q k : ℕ} [NeZero P] (e : ℕ × ℕ × ℕ) :
    sketchElemC P Q (k % P) e = sketchElemC P Q k e := by
  have hP0 : (0 : ℝ) < P := by exact_mod_cast NeZero.pos P
  have hcis : cis1 ((e.2.2 : ℝ) / (Q : ℝ) + ((k % P : ℕ) : ℝ) * (e.2.1 : ℝ) / (P : ℝ)) =
      cis1 ((e.2.2 : ℝ) / (Q : ℝ) + (k : ℝ) * (e.2.1 : ℝ) / (P : ℝ)) := by
    have hdm : (k : ℝ) = (P : ℝ) * ((k / P : ℕ) : ℝ) + ((k % P : ℕ) : ℝ) := by exact_mod_cast (Nat.div_add_mod k P).symm
    have heq : (e.2.2 : ℝ) / (Q : ℝ) + (k : ℝ) * (e.2.1 : ℝ) / (P : ℝ) =
        ((e.2.2 : ℝ) / (Q : ℝ) + ((k % P : ℕ) : ℝ) * (e.2.1 : ℝ) / (P : ℝ)) +
          ((((k / P) * e.2.1 : ℕ) : ℤ) : ℝ) := by
      rw [hdm, Int.cast_natCast, Nat.cast_mul]; field_simp [hP0.ne']; ring
    rw [heq, cis1_add_int]
  unfold sketchElemC; split_ifs <;> simp [hcis]

/-- Exact complex expectation of `drawHarmForElems` on any list `is` of indices `< n`. -/
private lemma E_drawHarmForElems_eq {w n F P : ℕ} [NeZero P]
    (hn : 1 ≤ n) (hW : 0 < wJ_tot F n) (hLw : bitsFor (wJ_tot F n) ≤ w) (hw1 : 1 ≤ w)
    (wt : Fin n → ℕ) (φ : Fin n → ZMod (Qmod n)) (Ka k : ℕ) :
    ∀ (is : List ℕ), (∀ i ∈ is, i < n) →
      (∀ z : ℂ,
        E (drawHarmForElems (w := w) F P wt φ Ka is)
          (fun oe => (z * sketchElemC P (Qmod n) k (encodeHarmOpt oe)).re) =
        (z * (((pElem F n Ka) ^ is.length *
          (is.map fun i => if h : i < n then
            cFunQ n F (((φ ⟨i, h⟩).val : ℝ) / (Qmod n : ℝ) + ((k : ℝ) * (wt ⟨i, h⟩ : ℝ)) / (P : ℝ)) / LcFun n
          else 0).prod : ℝ) : ℂ)).re) := by
  have hP0 : (0 : ℝ) < P := by exact_mod_cast NeZero.pos P
  have hQ0 : (0 : ℝ) < Qmod n := by exact_mod_cast NeZero.pos (Qmod n)
  have hW_posR : (0 : ℝ) < wJ_tot F n := by exact_mod_cast hW
  have hLc_pos : 0 < LcFun n := by
    unfold LcFun rHs
    have h1 := single_le_sum (f := fun j => |rSeq (αR3 / 4) (j + 1)|) (fun _ _ => abs_nonneg _)
      (mem_range.mpr hn)
    have hr1 := (rSeq_alpha4_pos_abs 1 le_rfl).1
    have hsum : 0 < ∑ j ∈ range n, |rSeq (αR3 / 4) (j + 1)| := lt_of_lt_of_le hr1 h1
    have he1 : 0 < 1 + epsR n := by linarith [epsR_pos n]
    exact mul_pos (div_pos (by norm_num) he1) hsum
  have hcis_mod_nat : ∀ (M : ℕ) [NeZero M] (u : ℕ), cis1 (((u % M : ℕ) : ℝ) / (M : ℝ)) = cis1 ((u : ℝ) / (M : ℝ)) := by
    intro M _ u
    have hM0 : (0 : ℝ) < M := by exact_mod_cast NeZero.pos M
    have hdm : (u : ℝ) = (M : ℝ) * ((u / M : ℕ) : ℝ) + ((u % M : ℕ) : ℝ) := by exact_mod_cast (Nat.div_add_mod u M).symm
    have heq : (u : ℝ) / (M : ℝ) = ((u % M : ℕ) : ℝ) / (M : ℝ) + (((u / M : ℕ) : ℤ) : ℝ) := by
      rw [hdm, Int.cast_natCast]; field_simp [hM0.ne']; ring
    rw [heq, cis1_add_int]
  have hcis_neg_mod : ∀ (M : ℕ) [NeZero M] (u : ℕ),
      cis1 ((((M - u % M) % M : ℕ) : ℝ) / (M : ℝ)) = cis1 (-((u : ℝ) / (M : ℝ))) := by
    intro M _ u
    have hMpos : 0 < M := NeZero.pos M
    have hM0 : (0 : ℝ) < M := by exact_mod_cast hMpos
    have hdm : (u : ℝ) = (M : ℝ) * ((u / M : ℕ) : ℝ) + ((u % M : ℕ) : ℝ) := by exact_mod_cast (Nat.div_add_mod u M).symm
    by_cases h0 : u % M = 0
    · rw [h0, Nat.sub_zero, Nat.mod_self, Nat.cast_zero, zero_div]
      have hdiv : (u : ℝ) = (M : ℝ) * ((u / M : ℕ) : ℝ) := by
        have hm0 : ((u % M : ℕ) : ℝ) = 0 := by simp [h0]
        linarith only [hdm, hm0]
      have heq : -((u : ℝ) / (M : ℝ)) = ((-((u / M : ℕ) : ℤ) : ℤ) : ℝ) := by
        rw [hdiv, Int.cast_neg, Int.cast_natCast]; field_simp [hM0.ne']
      rw [heq, cis1_int]; simpa using cis1_int 0
    · have hlt : u % M < M := Nat.mod_lt u hMpos
      rw [Nat.mod_eq_of_lt (by omega : M - u % M < M), Nat.cast_sub hlt.le]
      have heq : ((M : ℝ) - ((u % M : ℕ) : ℝ)) / (M : ℝ) =
          -((u : ℝ) / (M : ℝ)) + (((u / M + 1 : ℕ) : ℤ) : ℝ) := by
        rw [hdm, Int.cast_natCast, Nat.cast_add, Nat.cast_one]; field_simp [hM0.ne']; ring
      rw [heq, cis1_add_int]
  have hcis_mul_mod : ∀ (M : ℕ) [NeZero M] (c u : ℕ),
      cis1 (((c * (u % M) : ℕ) : ℝ) / (M : ℝ)) = cis1 (((c * u : ℕ) : ℝ) / (M : ℝ)) := by
    intro M _ c u
    have hM0 : (0 : ℝ) < M := by exact_mod_cast NeZero.pos M
    have hdm : (u : ℝ) = (M : ℝ) * ((u / M : ℕ) : ℝ) + ((u % M : ℕ) : ℝ) := by exact_mod_cast (Nat.div_add_mod u M).symm
    have heq : ((c * u : ℕ) : ℝ) / (M : ℝ) = ((c * (u % M) : ℕ) : ℝ) / (M : ℝ) + (((c * (u / M) : ℕ) : ℤ) : ℝ) := by
      rw [Nat.cast_mul, Nat.cast_mul, hdm, Int.cast_natCast, Nat.cast_mul]; field_simp [hM0.ne']; ring
    rw [heq, cis1_add_int]
  intro is; induction is with
  | nil =>
    intro _ z
    simp only [drawHarmForElems, E_ret, encodeHarmOpt, Bool.false_eq_true, ↓reduceIte, sketchElemC,
      Nat.cast_zero, zero_div, mul_zero, add_zero, show cis1 0 = 1 from by simpa using cis1_int 0,
      mul_one, List.length_nil, pow_zero, List.map_nil, List.prod_nil, Complex.ofReal_one]
  | cons i rest ih =>
    intro hlt z
    have hi : i < n := hlt i List.mem_cons_self
    have hrest : ∀ i' ∈ rest, i' < n := fun i' hi' => hlt i' (List.mem_cons_of_mem _ hi')
    simp only [drawHarmForElems, E_bind]
    unfold drawHarmElem; rw [E_bind]
    set innerU : Option ℕ → ℝ := fun ou =>
      E (match ou with
        | none => ret none
        | some u => Prog.bind (lowBits 1) fun b => ret (some (decide ((lookupWJ F n u + 1) % 2 = 1), lookupWJ F n u, b)))
        (fun oe => E (match oe with
          | none => ret none
          | some (sgn, j, b) => Prog.bind (drawHarmForElems (w := w) F P wt φ Ka rest) fun orst =>
              match orst with
              | none => ret none
              | some (sg, W, Φ) =>
                let wi := if h : i < n then wt ⟨i, h⟩ % P else 0
                let φi := if h : i < n then (φ ⟨i, h⟩).val else 0
                let Q := Qmod n
                let dW := if b = 0 then (j * wi) % P else (P - (j * wi) % P) % P
                let dΦ := if b = 0 then (j * φi) % Q else (Q - (j * φi) % Q) % Q
                ret (some (xor sg sgn, (W + dW) % P, (Φ + dΦ) % Q)))
          (fun oe' => (z * sketchElemC P (Qmod n) k (encodeHarmOpt oe')).re))
    have hnone : innerU none = 0 := by simp [innerU, E_ret, encodeHarmOpt, sketchElemC]
    set x_i : ℝ := ((φ ⟨i, hi⟩).val : ℝ) / (Qmod n : ℝ) + ((k : ℝ) * (wt ⟨i, hi⟩ : ℝ)) / (P : ℝ)
    set restVal : ℝ := (pElem F n Ka) ^ rest.length *
      (rest.map fun i' => if h : i' < n then
        cFunQ n F (((φ ⟨i', h⟩).val : ℝ) / (Qmod n : ℝ) + ((k : ℝ) * (wt ⟨i', h⟩ : ℝ)) / (P : ℝ)) / LcFun n
      else 0).prod
    have hsum_u : ∀ u ∈ range (wJ_tot F n),
        innerU (some u) =
          (z * ((((-1 : ℝ) ^ (lookupWJ F n u + 1) * Real.cos (2 * π * (lookupWJ F n u : ℝ) * x_i)) * restVal : ℝ) : ℂ)).re := by
      intro u _
      set j := lookupWJ F n u
      dsimp only [innerU]
      rw [E_bind, E_lowBits 1 hw1]
      have hrange2 : range (2 ^ 1) = {0, 1} := by decide
      rw [hrange2, sum_pair (by norm_num : (0 : ℕ) ≠ 1)]
      have hstep_b : ∀ (b : ℕ), b = 0 ∨ b = 1 →
          E (W := BitVec w) (ret (some (decide ((j + 1) % 2 = 1), j, b)))
            (fun oe => E (W := BitVec w) (match oe with
              | none => ret none
              | some (sgn, j', b') => Prog.bind (drawHarmForElems (w := w) F P wt φ Ka rest) fun orst =>
                  match orst with
                  | none => ret none
                  | some (sg, W, Φ) =>
                    let wi := if h : i < n then wt ⟨i, h⟩ % P else 0
                    let φi := if h : i < n then (φ ⟨i, h⟩).val else 0
                    let Q := Qmod n
                    let dW := if b' = 0 then (j' * wi) % P else (P - (j' * wi) % P) % P
                    let dΦ := if b' = 0 then (j' * φi) % Q else (Q - (j' * φi) % Q) % Q
                    ret (some (xor sg sgn, (W + dW) % P, (Φ + dΦ) % Q)))
              (fun oe' => (z * sketchElemC P (Qmod n) k (encodeHarmOpt oe')).re)) =
          (z * (((-1 : ℝ) ^ (j + 1) : ℂ) * cis1 (if b = 0 then (j : ℝ) * x_i else -((j : ℝ) * x_i))) * (restVal : ℂ)).re := by
        intro b hb
        simp only [E_ret, E_bind]
        set fac : ℂ := ((-1 : ℝ) ^ (j + 1) : ℂ) * cis1 (if b = 0 then (j : ℝ) * x_i else -((j : ℝ) * x_i))
        have hcongr : (fun orst : Option (Bool × ℕ × ℕ) =>
            E (W := BitVec w) (match orst with
              | none => ret none
              | some (sg, W, Φ) =>
                let wi := if h : i < n then wt ⟨i, h⟩ % P else 0
                let φi := if h : i < n then (φ ⟨i, h⟩).val else 0
                let Q := Qmod n
                let dW := if b = 0 then (j * wi) % P else (P - (j * wi) % P) % P
                let dΦ := if b = 0 then (j * φi) % Q else (Q - (j * φi) % Q) % Q
                ret (some (xor sg (decide ((j + 1) % 2 = 1)), (W + dW) % P, (Φ + dΦ) % Q)))
              (fun oe' => (z * sketchElemC P (Qmod n) k (encodeHarmOpt oe')).re)) =
            (fun orst => ((z * fac) * sketchElemC P (Qmod n) k (encodeHarmOpt orst)).re) := by
          funext orst; cases orst with
          | none => simp [E_ret, encodeHarmOpt, sketchElemC]
          | some t =>
            rcases t with ⟨sg, W, Φ⟩
            simp only [E_ret, encodeHarmOpt, hi, ↓reduceDIte]
            congr 1; rw [mul_assoc]; congr 1
            have hsg_enc : ∀ (s : Bool) (W' Φ' : ℕ),
                sketchElemC P (Qmod n) k (if s then 1 else 0, W', Φ') =
                (if s then (-1 : ℂ) else 1) * cis1 ((Φ' : ℝ) / (Qmod n : ℝ) + ((k * W' : ℕ) : ℝ) / (P : ℝ)) := fun s W' Φ' => by
              cases s <;> simp [sketchElemC]
            rw [hsg_enc, hsg_enc]
            have hparity : ((-1 : ℝ) ^ (j + 1) : ℂ) = if decide ((j + 1) % 2 = 1) then -1 else 1 := by
              rcases Nat.mod_two_eq_zero_or_one (j + 1) with hp | hp
              · simp only [hp, zero_ne_one, decide_false, Bool.false_eq_true, ↓reduceIte]
                obtain ⟨m, hm⟩ := Nat.dvd_iff_mod_eq_zero.mpr hp
                rw [hm, pow_mul]; norm_num
              · simp only [hp, decide_true, ↓reduceIte]
                have hm : j + 1 = 2 * ((j + 1) / 2) + 1 := by omega
                rw [hm, pow_add, pow_mul]; norm_num
            have hxor : (if xor sg (decide ((j + 1) % 2 = 1)) then (-1 : ℂ) else 1) =
                ((-1 : ℝ) ^ (j + 1) : ℂ) * (if sg then (-1 : ℂ) else 1) := by
              rw [hparity]; cases sg <;> cases decide ((j + 1) % 2 = 1) <;> norm_num
            rw [hxor]; dsimp only [fac]
            set c1 := cis1 (if b = 0 then (j : ℝ) * x_i else -((j : ℝ) * x_i))
            set c2 := cis1 ((Φ : ℝ) / (Qmod n : ℝ) + ((k * W : ℕ) : ℝ) / (P : ℝ))
            rw [show ((-1 : ℝ) ^ (j + 1) : ℂ) * c1 * ((if sg then (-1 : ℂ) else 1) * c2) =
              (((-1 : ℝ) ^ (j + 1) : ℂ) * (if sg then (-1 : ℂ) else 1)) * (c1 * c2) by ring]
            congr 1; dsimp only [c1, c2]; rw [← cis1_add]
            rw [cis1_add, hcis_mod_nat (Qmod n), hcis_mul_mod P k, Nat.cast_add, add_div, cis1_add,
              Nat.mul_add, Nat.cast_add, add_div, cis1_add]
            dsimp only [x_i]
            rcases hb with rfl | rfl
            · simp only [↓reduceIte]
              rw [hcis_mod_nat (Qmod n), hcis_mul_mod P k, ← Nat.mul_assoc, hcis_mul_mod P (k * j), Nat.mul_assoc]
              rw [show (j : ℝ) * (((φ ⟨i, hi⟩).val : ℝ) / (Qmod n : ℝ) + (k : ℝ) * (wt ⟨i, hi⟩ : ℝ) / (P : ℝ)) +
                  ((Φ : ℝ) / (Qmod n : ℝ) + ((k * W : ℕ) : ℝ) / (P : ℝ)) =
                  (((Φ : ℝ) / (Qmod n : ℝ) + ((j * (φ ⟨i, hi⟩).val : ℕ) : ℝ) / (Qmod n : ℝ)) +
                  (((k * W : ℕ) : ℝ) / (P : ℝ) + ((k * (j * wt ⟨i, hi⟩) : ℕ) : ℝ) / (P : ℝ))) by push_cast; ring]
              rw [cis1_add, cis1_add, cis1_add]
            · simp only [one_ne_zero, ↓reduceIte]
              rw [hcis_neg_mod (Qmod n)]
              have hWneg : cis1 (((k * ((P - (j * (wt ⟨i, hi⟩ % P)) % P) % P) : ℕ) : ℝ) / (P : ℝ)) =
                  cis1 (-(((k * (j * wt ⟨i, hi⟩) : ℕ) : ℝ) / (P : ℝ))) := by
                have h1 : cis1 (((k * ((P - (j * (wt ⟨i, hi⟩ % P)) % P) % P) : ℕ) : ℝ) / (P : ℝ)) =
                    (cis1 ((((P - (j * (wt ⟨i, hi⟩ % P)) % P) % P : ℕ) : ℝ) / (P : ℝ))) ^ k := by
                  unfold cis1; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
                have h2 : cis1 (-(((k * (j * wt ⟨i, hi⟩) : ℕ) : ℝ) / (P : ℝ))) =
                    (cis1 (-(((j * wt ⟨i, hi⟩ : ℕ) : ℝ) / (P : ℝ)))) ^ k := by
                  unfold cis1; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
                rw [h1, h2, hcis_neg_mod P]; congr 1
                have hdm : ((wt ⟨i, hi⟩ : ℕ) : ℝ) = (P : ℝ) * ((wt ⟨i, hi⟩ / P : ℕ) : ℝ) + ((wt ⟨i, hi⟩ % P : ℕ) : ℝ) := by
                  exact_mod_cast (Nat.div_add_mod (wt ⟨i, hi⟩) P).symm
                have heq : -(((j * (wt ⟨i, hi⟩ % P) : ℕ) : ℝ) / (P : ℝ)) =
                    -(((j * wt ⟨i, hi⟩ : ℕ) : ℝ) / (P : ℝ)) + (((j * (wt ⟨i, hi⟩ / P) : ℕ) : ℤ) : ℝ) := by
                  rw [Nat.cast_mul, Nat.cast_mul, hdm, Int.cast_natCast, Nat.cast_mul]; field_simp [hP0.ne']; ring
                rw [heq, cis1_add_int]
              rw [hWneg]
              rw [show -((j : ℝ) * (((φ ⟨i, hi⟩).val : ℝ) / (Qmod n : ℝ) + (k : ℝ) * (wt ⟨i, hi⟩ : ℝ) / (P : ℝ))) +
                  ((Φ : ℝ) / (Qmod n : ℝ) + ((k * W : ℕ) : ℝ) / (P : ℝ)) =
                  (((Φ : ℝ) / (Qmod n : ℝ) + -(((j * (φ ⟨i, hi⟩).val : ℕ) : ℝ) / (Qmod n : ℝ))) +
                  (((k * W : ℕ) : ℝ) / (P : ℝ) + -(((k * (j * wt ⟨i, hi⟩) : ℕ) : ℝ) / (P : ℝ)))) by push_cast; ring]
              rw [cis1_add, cis1_add, cis1_add]
        rw [hcongr]
        exact ih hrest (z * fac)
      rw [hstep_b 0 (Or.inl rfl), hstep_b 1 (Or.inr rfl)]
      simp only [↓reduceIte, one_ne_zero, pow_one, Nat.cast_ofNat]
      rw [← Complex.add_re, ← Complex.div_ofReal_re]
      congr 1
      have hcos : (cis1 ((j : ℝ) * x_i) + cis1 (-((j : ℝ) * x_i))) / 2 =
          ((Real.cos (2 * π * (j : ℝ) * x_i) : ℝ) : ℂ) := by
        rw [cis1_eq, cis1_eq, show 2 * π * -((j : ℝ) * x_i) = -(2 * π * ((j : ℝ) * x_i)) by ring,
          Real.cos_neg, Real.sin_neg, mul_assoc]
        push_cast; ring
      calc (z * (((-1 : ℝ) ^ (j + 1) : ℂ) * cis1 ((j : ℝ) * x_i)) * (restVal : ℂ) +
              z * (((-1 : ℝ) ^ (j + 1) : ℂ) * cis1 (-((j : ℝ) * x_i))) * (restVal : ℂ)) / 2
          = z * (((-1 : ℝ) ^ (j + 1) : ℂ) * ((cis1 ((j : ℝ) * x_i) + cis1 (-((j : ℝ) * x_i))) / 2) * (restVal : ℂ)) := by ring
        _ = z * (((-1 : ℝ) ^ (j + 1) : ℂ) * ((Real.cos (2 * π * (j : ℝ) * x_i) : ℝ) : ℂ) * (restVal : ℂ)) := by rw [hcos]
        _ = _ := by push_cast; ring
    rw [E_unifCapped (wJ_tot F n) (bitsFor (wJ_tot F n)) hW (bitsFor_le _) hLw innerU Ka, hnone, mul_zero, add_zero]
    rw [sum_congr rfl hsum_u, ← Complex.re_sum, ← Complex.div_ofReal_re, ← Complex.re_ofReal_mul]
    congr 1
    have hsum_j : ∑ u ∈ range (wJ_tot F n),
        (((-1 : ℝ) ^ (lookupWJ F n u + 1) * Real.cos (2 * π * (lookupWJ F n u : ℝ) * x_i)) : ℝ) =
        ∑ j ∈ Icc 1 n, ((wJ F j : ℝ) * (-1 : ℝ) ^ (j + 1)) * Real.cos (2 * π * (j : ℝ) * x_i) := by
      have hmaps : ∀ u ∈ range (wJ_tot F n), lookupWJ F n u ∈ Icc 1 n := fun u hu => by
        rw [mem_Icc]; unfold lookupWJ
        have hlt_len : ((List.range n).filter (fun j0 => decide (wJPref F (j0 + 1) ≤ u))).length < n := by
          have hmem_n : n - 1 ∈ List.range n := List.mem_range.mpr (by omega)
          have hnot : ¬ (wJPref F ((n - 1) + 1) ≤ u) := by
            rw [Nat.sub_add_cancel hn, wJPref_eq_wJ_tot]; exact not_le_of_gt (mem_range.mp hu)
          have hlt_l := (List.length_filter_lt_length_iff_exists (p := fun j0 => decide (wJPref F (j0 + 1) ≤ u))).mpr
            ⟨n - 1, hmem_n, by simp [hnot]⟩
          rwa [List.length_range] at hlt_l
        omega
      rw [← Finset.sum_fiberwise_of_maps_to hmaps]
      refine sum_congr rfl fun j hj => ?_
      rw [sum_congr rfl fun u hu => by rw [(mem_filter.mp hu).2],
        sum_const, card_lookupWJ (mem_Icc.mp hj).1 (mem_Icc.mp hj).2, nsmul_eq_mul]; ring
    have hsum_c : ∑ u ∈ range (wJ_tot F n),
        z * ((((-1 : ℝ) ^ (lookupWJ F n u + 1) * Real.cos (2 * π * (lookupWJ F n u : ℝ) * x_i)) * restVal : ℝ) : ℂ) =
        z * (((∑ j ∈ Icc 1 n, ((wJ F j : ℝ) * (-1 : ℝ) ^ (j + 1)) * Real.cos (2 * π * (j : ℝ) * x_i)) * restVal : ℝ) : ℂ) := by
      rw [← mul_sum, ← hsum_j, sum_mul, Complex.ofReal_sum]
    rw [hsum_c]
    have hcQ_div : cFunQ n F x_i / LcFun n =
        (∑ j ∈ Icc 1 n, ((wJ F j : ℝ) * (-1 : ℝ) ^ (j + 1)) * Real.cos (2 * π * (j : ℝ) * x_i)) / (wJ_tot F n : ℝ) := by
      unfold cFunQ; field_simp [hLc_pos.ne', hW_posR.ne']
      refine sum_congr rfl fun j _ => by congr 2; ring
    set S_cos : ℝ := ∑ j ∈ Icc 1 n, (wJ F j : ℝ) * (-1 : ℝ) ^ (j + 1) * Real.cos (2 * π * (j : ℝ) * x_i)
    set P_rest : ℝ := (rest.map fun i' => if h : i' < n then
      cFunQ n F (((φ ⟨i', h⟩).val : ℝ) / (Qmod n : ℝ) + ((k : ℝ) * (wt ⟨i', h⟩ : ℝ)) / (P : ℝ)) / LcFun n else 0).prod
    have hrest_eq : restVal = (pElem F n Ka) ^ rest.length * P_rest := rfl
    have hpe_eq : 1 - ((2 ^ bitsFor (wJ_tot F n) - (wJ_tot F n : ℝ)) / 2 ^ bitsFor (wJ_tot F n)) ^ Ka = pElem F n Ka := rfl
    rw [hpe_eq]
    simp only [List.length_cons, List.map_cons, List.prod_cons, hi, ↓reduceDIte, pow_succ]
    change ((pElem F n Ka : ℝ) : ℂ) * (z * (((S_cos * restVal : ℝ) : ℂ)) / ((wJ_tot F n : ℝ) : ℂ)) =
      z * ((((pElem F n Ka) ^ rest.length * pElem F n Ka * ((cFunQ n F x_i / LcFun n) * P_rest)) : ℝ) : ℂ)
    rw [hcQ_div, hrest_eq]
    push_cast; ring

/-- Exact complex expectation of `drawHarmTerm`: purely real and equal to `pOk * (HqVal / AsFun)`. -/
theorem E_drawHarmTerm_eq {w n F P : ℕ} [NeZero P]
    (hn : 1 ≤ n) (hW : 0 < wJ_tot F n)
    (hKw : ∀ c, c ≤ n → bitsFor c ≤ w) (hLw : bitsFor (wJ_tot F n) ≤ w) (hw1 : 1 ≤ w)
    (wt : Fin n → ℕ) (φ : Fin n → ZMod (Qmod n)) {s : ℕ} (hs : s ≤ n) (Ka k : ℕ) :
    (⟨E (drawHarmTerm (w := w) F P wt φ s Ka) (fun e => (sketchElemC P (Qmod n) k e).re),
      E (drawHarmTerm (w := w) F P wt φ s Ka) (fun e => (sketchElemC P (Qmod n) k e).im)⟩ : ℂ) =
      ((pOk F n s Ka * (HqVal n F P (fun i => (wt i : ℤ)) k φ s / AsFun n s) : ℝ) : ℂ) := by
  have hgen : ∀ z : ℂ,
      E (drawHarmTerm (w := w) F P wt φ s Ka) (fun e => (z * sketchElemC P (Qmod n) k e).re) =
        (z * ((pOk F n s Ka * (HqVal n F P (fun i => (wt i : ℤ)) k φ s / AsFun n s) : ℝ) : ℂ)).re := by
    intro z
    unfold drawHarmTerm; rw [E_bind]
    have hE := E_pickSub_eq_zero_none (w := w) Ka n hKw s (range n)
      (fun oS => E (W := BitVec w) (match oS with
        | none => ret (2, 0, 0)
        | some S => Prog.bind (drawHarmForElems (w := w) F P wt φ Ka (elems S)) fun oe => ret (encodeHarmOpt oe))
        (fun e => (z * sketchElemC P (Qmod n) k e).re))
      (by simp [E_ret, sketchElemC]) (by simpa using hs) (by simp)
    rw [hE]; simp only [card_range]
    unfold avg; rw [card_powersetCard, card_range]
    have hterm : ∀ S ∈ (range n).powersetCard s,
        E (Prog.bind (drawHarmForElems (w := w) F P wt φ Ka (elems S)) fun oe => ret (encodeHarmOpt oe))
          (fun e => (z * sketchElemC P (Qmod n) k e).re) =
        (z * (((pElem F n Ka) ^ s * (∏ i ∈ S, if h : i < n then
            cFunQ n F (((φ ⟨i, h⟩).val : ℝ) / (Qmod n : ℝ) + ((k : ℝ) * (wt ⟨i, h⟩ : ℝ)) / (P : ℝ)) / LcFun n
          else 0) : ℝ) : ℂ)).re := by
      intro S hS
      obtain ⟨hSsub, hScard⟩ := mem_powersetCard.mp hS
      rw [E_bind]; simp only [E_ret]
      have hlt : ∀ i ∈ elems S, i < n := fun i hi => mem_range.mp (hSsub ((mem_elems S i).mp hi))
      rw [E_drawHarmForElems_eq hn hW hLw hw1 wt φ Ka k (elems S) hlt z, length_elems, hScard]
      congr 3; congr 1
      rw [← List.prod_toFinset _ (elems_nodup S), elems_toFinset]
    rw [sum_congr rfl hterm, ← Complex.re_sum, ← Complex.div_ofReal_re, ← Complex.re_ofReal_mul]
    congr 1
    -- Biject `(range n).powersetCard s` with `(univ : Finset (Fin n)).powersetCard s`
    have hbij : ∑ S ∈ (range n).powersetCard s,
        (∏ i ∈ S, if h : i < n then
          cFunQ n F (((φ ⟨i, h⟩).val : ℝ) / (Qmod n : ℝ) + ((k : ℝ) * (wt ⟨i, h⟩ : ℝ)) / (P : ℝ)) / LcFun n else 0) =
        HqVal n F P (fun i => (wt i : ℤ)) k φ s / (LcFun n) ^ s := by
      have hbij1 : ∑ S ∈ (range n).powersetCard s,
            (∏ i ∈ S, if h : i < n then
              cFunQ n F (((φ ⟨i, h⟩).val : ℝ) / (Qmod n : ℝ) + ((k : ℝ) * (wt ⟨i, h⟩ : ℝ)) / (P : ℝ)) / LcFun n else 0) =
          ∑ I ∈ (univ : Finset (Fin n)).powersetCard s,
            ∏ i ∈ I, (cFunQ n F (((φ i).val : ℝ) / (Qmod n : ℝ) + ((k : ℝ) * (wt i : ℝ)) / (P : ℝ)) / LcFun n) := by
        refine sum_nbij' (fun S => univ.filter fun i : Fin n => i.val ∈ S) (fun I => I.image Fin.val) ?_ ?_ ?_ ?_ ?_
        · intro S hS
          obtain ⟨hSsub, hScard⟩ := mem_powersetCard.mp hS
          rw [mem_powersetCard]; refine ⟨subset_univ _, ?_⟩
          have himg : (univ.filter fun i : Fin n => i.val ∈ S).image Fin.val = S := by
            ext x; simp only [mem_image, mem_filter, mem_univ, true_and]
            exact ⟨fun ⟨i, hi, heq⟩ => heq ▸ hi, fun hx => ⟨⟨x, mem_range.mp (hSsub hx)⟩, hx, rfl⟩⟩
          rw [← card_image_of_injective _ Fin.val_injective, himg, hScard]
        · intro I hI
          obtain ⟨_, hIcard⟩ := mem_powersetCard.mp hI
          rw [mem_powersetCard]; refine ⟨fun x hx => by obtain ⟨i, _, rfl⟩ := mem_image.mp hx; exact mem_range.mpr i.isLt, ?_⟩
          rw [card_image_of_injective _ Fin.val_injective, hIcard]
        · intro S hS; ext x; simp only [mem_image, mem_filter, mem_univ, true_and]
          exact ⟨fun ⟨i, hi, heq⟩ => heq ▸ hi, fun hx => ⟨⟨x, mem_range.mp ((mem_powersetCard.mp hS).1 hx)⟩, hx, rfl⟩⟩
        · intro I _; ext i; simp [Fin.val_injective.eq_iff]
        · intro S hS
          have himg : (univ.filter fun i : Fin n => i.val ∈ S).image Fin.val = S := by
            ext x; simp only [mem_image, mem_filter, mem_univ, true_and]
            exact ⟨fun ⟨i, hi, heq⟩ => heq ▸ hi, fun hx => ⟨⟨x, mem_range.mp ((mem_powersetCard.mp hS).1 hx)⟩, hx, rfl⟩⟩
          conv_lhs => rw [← himg]
          rw [prod_image (fun a _ b _ hab => Fin.val_injective hab)]
          refine prod_congr rfl fun i _ => ?_; simp
      rw [hbij1]; unfold HqVal; rw [sum_div]
      refine sum_congr rfl fun I hI => ?_
      rw [Finset.prod_div_distrib, prod_const, (mem_powersetCard.mp hI).2]; rfl
    have hsum_eq : ∑ S ∈ (range n).powersetCard s,
        z * (((pElem F n Ka) ^ s * (∏ i ∈ S, if h : i < n then
          cFunQ n F (((φ ⟨i, h⟩).val : ℝ) / (Qmod n : ℝ) + ((k : ℝ) * (wt ⟨i, h⟩ : ℝ)) / (P : ℝ)) / LcFun n else 0) : ℝ) : ℂ) =
        z * (((pElem F n Ka) ^ s * (HqVal n F P (fun i => (wt i : ℤ)) k φ s / (LcFun n) ^ s) : ℝ) : ℂ) := by
      rw [← mul_sum, ← Complex.ofReal_sum, ← mul_sum, hbij]
    rw [hsum_eq]; unfold pOk AsFun; push_cast; ring
  apply Complex.ext
  · simpa using hgen 1
  · have hi := hgen (-Complex.I)
    simp only [neg_mul, Complex.neg_re, Complex.I_mul_re, neg_neg, Complex.ofReal_im, Complex.ofReal_re,
      mul_zero, zero_sub] at hi
    simpa using hi

/-- Scaled harmonic sketch at residue `k < P`. -/
noncomputable def scaledSketchK (n P s : ℕ) (sk : List (ℕ × ℕ × ℕ)) (k : ℕ) : ℂ :=
  ((AsFun n s / (RsNat n s : ℝ) : ℝ) : ℂ) * (sk.map fun e => sketchElemC P (Qmod n) k e).sum

/-- Scaled harmonic sketch along progression `k_l = a * l + b`. -/
noncomputable def scaledSketch (n P a b s : ℕ) (sk : List (ℕ × ℕ × ℕ)) (l : ℕ) : ℂ :=
  ((AsFun n s / (RsNat n s : ℝ) : ℝ) : ℂ) * unscaledSketch P (Qmod n) a b sk l

theorem scaledSketch_eq_K {n P a b s : ℕ} [NeZero P] (sk : List (ℕ × ℕ × ℕ)) (l : ℕ) :
    scaledSketch n P a b s sk l = scaledSketchK n P s sk ((a * l + b) % P) := by
  unfold scaledSketch scaledSketchK unscaledSketch
  congr 2; refine List.map_congr_left fun e _ => (sketchElemC_mod_k e).symm

/-- Clean `E_seqL_getD` without needing `allQ` (parametric default `dflt : ℕ × α`). -/
theorem E_seqL_getD {w : ℕ} {α : Type} (p : ℕ → Prog (BitVec w) α) (dflt : ℕ × α) :
    ∀ (xs : List ℕ) (s : ℕ) (hs : s < xs.length) (g : ℕ × α → ℝ),
      E (seqL (w := w) xs p) (fun L => g (L.getD s dflt)) = E (p (xs[s]'hs)) (fun a => g (xs[s]'hs, a)) := by
  intro xs; induction xs with
  | nil => intro s hs; simp at hs
  | cons x rest ih =>
    intro s hs g
    change E (Prog.bind (p x) fun a => Prog.bind (seqL (w := w) rest p) fun ds => ret ((x, a) :: ds)) _ = _
    rw [E_bind]
    cases s with
    | zero =>
      have h1 : ∀ a, E (Prog.bind (seqL (w := w) rest p) fun ds => ret ((x, a) :: ds))
          (fun L => g (L.getD 0 dflt)) = g (x, a) := fun a => by
        rw [E_bind]; simp only [E_ret, List.getD_cons_zero]; exact E_const _ _
      simp_rw [h1]; rfl
    | succ s' =>
      have hs' : s' < rest.length := by simpa using hs
      have h1 : ∀ a, E (Prog.bind (seqL (w := w) rest p) fun ds => ret ((x, a) :: ds))
          (fun L => g (L.getD (s' + 1) dflt)) = E (p (rest[s']'hs')) (fun b => g (rest[s']'hs', b)) := fun a => by
        rw [E_bind]; simp only [E_ret, List.getD_cons_succ]; exact ih s' hs' g
      simp_rw [h1]; exact E_const _ _

/-- Every outcome of `iidDraws R p` has length `R` (`allQ`). -/
theorem allQ_iidDraws_len {w : ℕ} {α : Type} (R : ℕ) (p : Prog (BitVec w) α) :
    allQ (iidDraws R p) (fun xs => xs.length = R) := by
  induction R with
  | zero => simp [iidDraws, allQ]
  | succ R ih =>
    simp only [iidDraws, allQ_bind]
    exact allQ_mono p (by
      have htr : ∀ (q : Prog (BitVec w) α), allQ q (fun _ => True) := fun q => by
        induction q with | ret _ => trivial | draw _ i => exact fun x => i x
      exact htr p) fun a _ => allQ_mono _ ih fun xs hxs => by simp [allQ, hxs]

/-- Every outcome of `seqL (List.range M) (fun s => iidDraws (f s) (p s))` has exact lengths and keys (`allQ`). -/
theorem allQ_seqL_iid {w : ℕ} {α : Type} (f : ℕ → ℕ) (p : ℕ → Prog (BitVec w) α) :
    ∀ (xs : List ℕ),
      allQ (seqL (w := w) xs fun s => iidDraws (f s) (p s))
        (fun L => L.length = xs.length ∧ ∀ i (hi : i < xs.length),
          (L.getD i (0, [])).1 = xs[i]'hi ∧ (L.getD i (0, [])).2.length = f (xs[i]'hi)) := by
  intro xs; induction xs with
  | nil => simp [seqL, allQ]
  | cons x rest ih =>
    change allQ (Prog.bind (iidDraws (f x) (p x)) fun a =>
      Prog.bind (seqL (w := w) rest fun s => iidDraws (f s) (p s)) fun ds => ret ((x, a) :: ds)) _
    rw [allQ_bind]
    refine allQ_mono _ (allQ_iidDraws_len (f x) (p x)) fun a ha_len => ?_
    rw [allQ_bind]
    refine allQ_mono _ ih fun ds ⟨hds_len, hds_i⟩ => ?_
    simp only [allQ, List.length_cons, hds_len]
    refine ⟨trivial, fun i hi => ?_⟩
    cases i with
    | zero => simp [ha_len]
    | succ i' => simpa using hds_i i' (by simpa using hi)

/-- Per-`(s, k)` Hoeffding concentration & second moment of `scaledSketchK` on `iidDraws (RsNat n s)`. -/
theorem hsSketch_per_sk_eventually :
    ∀ᶠ n : ℕ in atTop,
      ∀ (w P : ℕ) [NeZero P],
        (∀ c, c ≤ n → bitsFor c ≤ w) → bitsFor (wJ_tot (F_hs n) n) ≤ w → 1 ≤ w →
        ∀ (wt : Fin n → ℕ) (φ : Fin n → ZMod (Qmod n)) (s : ℕ), s ≤ sMaxR3 n → ∀ k : ℕ,
          E (iidDraws (w := w) (RsNat n s) (drawHarmTerm (F_hs n) P wt φ s (KaR3 n)))
            (fun sk => if (n : ℝ) ^ (-6 : ℤ) * Real.sqrt (VsFun n s) <
                ‖scaledSketchK n P s sk k - (HsVal n P (fun i => (wt i : ℤ)) k φ s : ℂ)‖ then (1 : ℝ) else 0) ≤
            4 * Real.exp (-((n : ℝ) ^ 18) / 128) ∧
          E (iidDraws (w := w) (RsNat n s) (drawHarmTerm (F_hs n) P wt φ s (KaR3 n)))
            (fun sk => ‖scaledSketchK n P s sk k‖ ^ 2) ≤
            2 * (HsVal n P (fun i => (wt i : ℤ)) k φ s) ^ 2 + (1 / 2 : ℝ) * VsFun n s := by
  -- Pre-prove asymptotic dominance: bias `≤ (1/2) n^(-6) √V_s` and `(2 * bias^2 + n^(-30) V_s) ≤ (1/2) V_s`
  have hdom : ∀ᶠ n : ℕ in atTop,
      1000 ≤ n ∧
      64 * n ^ 2 ≤ 2 ^ F_hs n ∧
      vLoR3 < vFun n ∧
      (2 : ℝ) * (n : ℝ) * (1 / 2 : ℝ) ^ (KaR3 n) * (2 : ℝ) ^ n +
        (2 : ℝ) ^ n * (n : ℝ) * (64 * (n : ℝ) ^ 2 / 2 ^ F_hs n) ≤
        (1 / 2 : ℝ) * (n : ℝ) ^ (-6 : ℤ) * vLoR3 ^ (sMaxR3 n) := by
    have ht : Tendsto (fun n : ℕ => ((n : ℝ) ^ 10 * (2 : ℝ) ^ (1 / 2 : ℝ) ^ n) / (2 : ℝ) ^ (n / 2)) atTop (𝓝 0) := by
      have hr : (1 : ℝ) < (2 : ℝ) ^ (1 / 2 : ℝ) := Real.one_lt_rpow (by norm_num) (by norm_num)
      have hpow := tendsto_pow_const_div_const_pow_of_one_lt 10 hr
      refine squeeze_zero' (Eventually.of_forall fun _ => by positivity) ?_ (by simpa using hpow.const_mul 4)
      filter_upwards [eventually_ge_atTop 1] with n _
      have hnum : (2 : ℝ) ^ (1 / 2 : ℝ) ^ n ≤ 2 := by
        calc (2 : ℝ) ^ (1 / 2 : ℝ) ^ n ≤ (2 : ℝ) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) (pow_le_one₀ (by norm_num) (by norm_num))
          _ = 2 := Real.rpow_one 2
      have hexp : (n : ℝ) / 2 - 1 ≤ ((n / 2 : ℕ) : ℝ) := by
        have h1 : 2 * ((n / 2 : ℕ) : ℝ) + ((n % 2 : ℕ) : ℝ) = (n : ℝ) := by exact_mod_cast Nat.div_add_mod n 2
        have h2 : ((n % 2 : ℕ) : ℝ) < 2 := by exact_mod_cast Nat.mod_lt n (by norm_num : 0 < 2)
        linarith only [h1, h2]
      have hden : ((2 : ℝ) ^ (1 / 2 : ℝ)) ^ n / 2 ≤ (2 : ℝ) ^ (n / 2) := by
        calc ((2 : ℝ) ^ (1 / 2 : ℝ)) ^ n / 2
            = (2 : ℝ) ^ ((n : ℝ) / 2 - 1) := by
              rw [← Real.rpow_natCast ((2 : ℝ) ^ (1 / 2 : ℝ)), ← Real.rpow_mul (by norm_num),
                Real.rpow_sub (by norm_num), Real.rpow_one]; congr 2; ring
          _ ≤ (2 : ℝ) ^ (n / 2) := by rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
      calc ((n : ℝ) ^ 10 * (2 : ℝ) ^ (1 / 2 : ℝ) ^ n) / (2 : ℝ) ^ (n / 2)
          ≤ ((n : ℝ) ^ 10 * 2) / (((2 : ℝ) ^ (1 / 2 : ℝ)) ^ n / 2) :=
            div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hnum (by positivity)) (by positivity) hden
        _ = 4 * ((n : ℝ) ^ 10 / ((2 : ℝ) ^ (2⁻¹ : ℝ)) ^ n) := by norm_num; ring
    filter_upwards [eventually_ge_atTop 1000, vFun_bounds_eventually, (tendsto_order.mp ht).2 (1 / 1000) (by norm_num)]
      with n hn ⟨hvLo, _⟩ hlt
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
    have hpow10 : (n : ℝ) ^ 10 ≤ (2 : ℝ) ^ (n / 2) / 1000 := by
      have hge1 : (1 : ℝ) ≤ (2 : ℝ) ^ (1 / 2 : ℝ) ^ n := Real.one_le_rpow (by norm_num) (by positivity)
      have h1 := (div_lt_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ (n / 2))).mp hlt
      nlinarith only [h1, hge1, show (0 : ℝ) ≤ (n : ℝ) ^ 10 by positivity, show (0 : ℝ) < (2 : ℝ) ^ (n / 2) by positivity]
    have h64 : 64 * n ^ 2 ≤ 2 ^ F_hs n := by
      have h1 : (64 : ℝ) * (n : ℝ) ^ 2 ≤ (2 : ℝ) ^ (n / 2) := by
        have h210 : (n : ℝ) ^ 2 ≤ (n : ℝ) ^ 10 := pow_le_pow_right₀ hn1 (by norm_num)
        linarith only [hpow10, h210, show (0 : ℝ) < (2 : ℝ) ^ (n / 2) by positivity]
      have h2 : (2 : ℝ) ^ (n / 2) ≤ (2 : ℝ) ^ F_hs n := pow_le_pow_right₀ (by norm_num) (by unfold F_hs; omega)
      exact_mod_cast h1.trans h2
    refine ⟨hn, h64, hvLo, ?_⟩
    -- `vLoR3 = 137/10000 ≥ 1/128 = 2^(-7)`, so `vLoR3^(sMaxR3 n) ≥ 2^(-7 * 366 n / 10000) ≥ 2^(-3 n / 10)`
    have hv_lb : (1 / (2 : ℝ) ^ 7) ≤ vLoR3 := by unfold vLoR3; norm_num
    have hv_pow : (1 : ℝ) / (2 : ℝ) ^ (3 * n / 10) ≤ vLoR3 ^ (sMaxR3 n) := by
      calc (1 : ℝ) / (2 : ℝ) ^ (3 * n / 10)
          ≤ (1 : ℝ) / (2 : ℝ) ^ (7 * sMaxR3 n) :=
            div_le_div_of_nonneg_left zero_le_one (by positivity) (pow_le_pow_right₀ (by norm_num) (by unfold sMaxR3; omega))
        _ = (1 / (2 : ℝ) ^ 7) ^ (sMaxR3 n) := by rw [one_div_pow, ← pow_mul]
        _ ≤ vLoR3 ^ (sMaxR3 n) := pow_le_pow_left₀ (by positivity) hv_lb _
    have hinv6 : (n : ℝ) ^ (-6 : ℤ) = 1 / (n : ℝ) ^ 6 := by simp [zpow_neg, one_div]
    rw [hinv6]
    have ht1 : 2 * (n : ℝ) * (1 / 2 : ℝ) ^ (KaR3 n) * (2 : ℝ) ^ n ≤ 64 * (n : ℝ) ^ 3 * (2 : ℝ) ^ n / (2 : ℝ) ^ F_hs n := by
      rw [one_div_pow, show 2 * (n : ℝ) * (1 / (2 : ℝ) ^ (KaR3 n)) * (2 : ℝ) ^ n =
        (2 * (n : ℝ) * (2 : ℝ) ^ n) / (2 : ℝ) ^ (KaR3 n) by ring]
      have hK_ge : F_hs n ≤ KaR3 n := by
        unfold F_hs KaR3
        have hn2 : 10 * n ≤ n ^ 2 := by nlinarith [hn]
        omega
      have h1 : 2 * (n : ℝ) * (2 : ℝ) ^ n ≤ 64 * (n : ℝ) ^ 3 * (2 : ℝ) ^ n := by
        have : (n : ℝ) ≤ (n : ℝ) ^ 3 := le_self_pow₀ hn1 (by norm_num)
        nlinarith only [this, show (0 : ℝ) < (2 : ℝ) ^ n by positivity, hn1]
      exact div_le_div₀ (by positivity) h1 (by positivity) (pow_le_pow_right₀ (by norm_num) hK_ge)
    have ht2 : (2 : ℝ) ^ n * (n : ℝ) * (64 * (n : ℝ) ^ 2 / (2 : ℝ) ^ F_hs n) =
        64 * (n : ℝ) ^ 3 * (2 : ℝ) ^ n / (2 : ℝ) ^ F_hs n := by ring
    have hsum : 2 * (n : ℝ) * (1 / 2 : ℝ) ^ (KaR3 n) * (2 : ℝ) ^ n +
        (2 : ℝ) ^ n * (n : ℝ) * (64 * (n : ℝ) ^ 2 / (2 : ℝ) ^ F_hs n) ≤
        128 * (n : ℝ) ^ 3 * (2 : ℝ) ^ n / (2 : ℝ) ^ F_hs n := by
      calc _ ≤ 64 * (n : ℝ) ^ 3 * (2 : ℝ) ^ n / (2 : ℝ) ^ F_hs n +
            64 * (n : ℝ) ^ 3 * (2 : ℝ) ^ n / (2 : ℝ) ^ F_hs n := by linarith only [ht1, ht2]
        _ = 128 * (n : ℝ) ^ 3 * (2 : ℝ) ^ n / (2 : ℝ) ^ F_hs n := by ring
    refine hsum.trans ?_
    have hrhs_ge : 1 / (2 * (n : ℝ) ^ 6 * (2 : ℝ) ^ (3 * n / 10)) ≤ (1 / 2 : ℝ) * (1 / (n : ℝ) ^ 6) * vLoR3 ^ (sMaxR3 n) := by
      have h1 := mul_le_mul_of_nonneg_left hv_pow (by positivity : (0 : ℝ) ≤ (1 / 2 : ℝ) * (1 / (n : ℝ) ^ 6))
      linarith only [h1, show (1 / 2 : ℝ) * (1 / (n : ℝ) ^ 6) * (1 / (2 : ℝ) ^ (3 * n / 10)) =
        1 / (2 * (n : ℝ) ^ 6 * (2 : ℝ) ^ (3 * n / 10)) by ring]
    refine le_trans ?_ hrhs_ge
    rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    have h9 : 256 * (n : ℝ) ^ 9 ≤ (2 : ℝ) ^ (n / 2) := by
      have h910 : (n : ℝ) ^ 9 ≤ (n : ℝ) ^ 10 := pow_le_pow_right₀ hn1 (by norm_num)
      linarith only [hpow10, h910, show (0 : ℝ) < (2 : ℝ) ^ (n / 2) by positivity]
    calc 128 * (n : ℝ) ^ 3 * (2 : ℝ) ^ n * (2 * (n : ℝ) ^ 6 * (2 : ℝ) ^ (3 * n / 10))
        = (256 * (n : ℝ) ^ 9) * ((2 : ℝ) ^ n * (2 : ℝ) ^ (3 * n / 10)) := by ring
      _ ≤ (2 : ℝ) ^ (n / 2) * ((2 : ℝ) ^ n * (2 : ℝ) ^ (3 * n / 10)) :=
          mul_le_mul_of_nonneg_right h9 (by positivity)
      _ = (2 : ℝ) ^ (n / 2 + n + 3 * n / 10) := by rw [← pow_add, ← pow_add, add_assoc]
      _ ≤ (2 : ℝ) ^ F_hs n := pow_le_pow_right₀ (by norm_num) (by unfold F_hs; omega)
  filter_upwards [hdom] with n ⟨hn, h64, hvLo, hbias_dom⟩
  intro w P _ hKw hLw hw1 wt φ s hs k
  have hs_n : s ≤ n := hs.trans (by unfold sMaxR3; omega)
  have hW : 0 < wJ_tot (F_hs n) n := (wJ_tv_le (by omega) h64).1
  have hRs_pos : 1 ≤ RsNat n s := RsNat_pos (by omega) hs_n
  have hRs_posR : (0 : ℝ) < RsNat n s := by exact_mod_cast hRs_pos
  have hLc_pos : 0 < LcFun n := by
    unfold LcFun rHs
    have h1 := single_le_sum (f := fun j => |rSeq (αR3 / 4) (j + 1)|) (fun _ _ => abs_nonneg _)
      (mem_range.mpr (by omega : 0 < n))
    have hr1 := (rSeq_alpha4_pos_abs 1 le_rfl).1
    have hsum : 0 < ∑ j ∈ range n, |rSeq (αR3 / 4) (j + 1)| := lt_of_lt_of_le hr1 h1
    have he1 : 0 < 1 + epsR n := by linarith [epsR_pos n]
    exact mul_pos (div_pos (by norm_num) he1) hsum
  have hAs_pos : 0 < AsFun n s := by
    unfold AsFun; exact mul_pos (by exact_mod_cast Nat.choose_pos hs_n) (pow_pos hLc_pos s)
  have hVs_ge : vLoR3 ^ sMaxR3 n ≤ VsFun n s := by
    unfold VsFun
    have hch1 : (1 : ℝ) ≤ n.choose s := by exact_mod_cast Nat.choose_pos hs_n
    have hv1 : vLoR3 ≤ 1 := by unfold vLoR3; norm_num
    have hvp : vLoR3 ^ sMaxR3 n ≤ vLoR3 ^ s := pow_le_pow_of_le_one (by unfold vLoR3; positivity) hv1 hs
    have hvf : vLoR3 ^ s ≤ (vFun n) ^ s := pow_le_pow_left₀ (by unfold vLoR3; positivity) hvLo.le s
    nlinarith only [hch1, hvp, hvf, show (0 : ℝ) ≤ vLoR3 ^ sMaxR3 n by unfold vLoR3; positivity]
  have hVs_pos : 0 < VsFun n s := lt_of_lt_of_le (by unfold vLoR3; positivity) hVs_ge
  have hVs_le_sqrt : vLoR3 ^ sMaxR3 n ≤ Real.sqrt (VsFun n s) := by
    have h1 : vLoR3 ^ sMaxR3 n ≤ 1 := pow_le_one₀ (by unfold vLoR3; positivity) (by unfold vLoR3; norm_num)
    have hsq : (vLoR3 ^ sMaxR3 n) ^ 2 ≤ VsFun n s := by
      have : (vLoR3 ^ sMaxR3 n) ^ 2 ≤ vLoR3 ^ sMaxR3 n := by
        rw [sq]; exact mul_le_of_le_one_right (by unfold vLoR3; positivity) h1
      exact this.trans hVs_ge
    exact (Real.le_sqrt (by unfold vLoR3; positivity) hVs_pos.le).mpr hsq
  -- Bias bound `|pOk * HqVal - HsVal| ≤ (1 / 2) * n^(-6) * √(VsFun n s)`
  have hpOk := pOk_bounds (F := F_hs n) (Ka := KaR3 n) hs_n hW
  have h1mpOk : 1 - pOk (F_hs n) n s (KaR3 n) ≤ 2 * (n : ℝ) * (1 / 2 : ℝ) ^ (KaR3 n) := by
    have hbern : ∀ (x : ℝ), 0 ≤ x → x ≤ 1 → ∀ k : ℕ, 1 - (1 - x) ^ k ≤ (k : ℝ) * x := by
      intro x hx0 hx1 k; induction k with
      | zero => simp
      | succ m ih =>
        have h1m : 0 ≤ (1 - x) ^ m := pow_nonneg (by linarith) m
        have : (1 - x) ^ (m + 1) = (1 - x) ^ m - x * (1 - x) ^ m := by rw [pow_succ]; ring
        have hle1 : (1 - x) ^ m ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
        push_cast; nlinarith only [this, ih, h1m, hle1, hx0]
    have hb := hbern ((1 / 2 : ℝ) ^ (KaR3 n)) (by positivity) (pow_le_one₀ (by norm_num) (by norm_num)) (2 * s)
    have h2s : ((2 * s : ℕ) : ℝ) ≤ 2 * (n : ℝ) := by exact_mod_cast (show 2 * s ≤ 2 * n by omega)
    have h1 := mul_le_mul_of_nonneg_right h2s (by positivity : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (KaR3 n))
    linarith only [hpOk.1, hb, h1]
  have hHq_bd : |HqVal n (F_hs n) P (fun i => (wt i : ℤ)) k φ s| ≤ (2 : ℝ) ^ n := by
    unfold HqVal
    calc _ ≤ ∑ I ∈ (univ : Finset (Fin n)).powersetCard s,
          |∏ i ∈ I, cFunQ n (F_hs n) _| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ _I ∈ (univ : Finset (Fin n)).powersetCard s, (1 : ℝ) := by
          refine sum_le_sum fun I _ => ?_
          rw [Finset.abs_prod]
          calc ∏ i ∈ I, |cFunQ n (F_hs n) _| ≤ ∏ _i ∈ I, (1 : ℝ) :=
                prod_le_prod_nn I (fun _ _ => abs_nonneg _) (fun _ _ => abs_cFunQ_le_one hW _)
            _ = 1 := by simp
      _ = (n.choose s : ℝ) := by rw [sum_const, card_powersetCard, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
      _ ≤ (2 : ℝ) ^ n := by exact_mod_cast Nat.choose_le_two_pow n s
  have hbias : |pOk (F_hs n) n s (KaR3 n) * HqVal n (F_hs n) P (fun i => (wt i : ℤ)) k φ s -
      HsVal n P (fun i => (wt i : ℤ)) k φ s| ≤ (1 / 2 : ℝ) * (n : ℝ) ^ (-6 : ℤ) * Real.sqrt (VsFun n s) := by
    have hsp : pOk (F_hs n) n s (KaR3 n) * HqVal n (F_hs n) P (fun i => (wt i : ℤ)) k φ s -
        HsVal n P (fun i => (wt i : ℤ)) k φ s =
        -(1 - pOk (F_hs n) n s (KaR3 n)) * HqVal n (F_hs n) P (fun i => (wt i : ℤ)) k φ s +
        (HqVal n (F_hs n) P (fun i => (wt i : ℤ)) k φ s - HsVal n P (fun i => (wt i : ℤ)) k φ s) := by ring
    rw [hsp]
    have h1 : |-(1 - pOk (F_hs n) n s (KaR3 n)) * HqVal n (F_hs n) P (fun i => (wt i : ℤ)) k φ s| ≤
        2 * (n : ℝ) * (1 / 2 : ℝ) ^ (KaR3 n) * (2 : ℝ) ^ n := by
      rw [abs_mul, abs_neg, abs_of_nonneg (by linarith only [hpOk.2])]
      exact mul_le_mul h1mpOk hHq_bd (abs_nonneg _) (by positivity)
    have h2 : |HqVal n (F_hs n) P (fun i => (wt i : ℤ)) k φ s - HsVal n P (fun i => (wt i : ℤ)) k φ s| ≤
        (2 : ℝ) ^ n * (n : ℝ) * (64 * (n : ℝ) ^ 2 / 2 ^ F_hs n) := by
      refine (abs_HqVal_sub_HsVal_le (by omega) h64 _ _ _ _).trans ?_
      have hch : (n.choose s : ℝ) ≤ (2 : ℝ) ^ n := by exact_mod_cast Nat.choose_le_two_pow n s
      have hsR : (s : ℝ) ≤ n := by exact_mod_cast hs_n
      exact mul_le_mul_of_nonneg_right (mul_le_mul hch hsR (Nat.cast_nonneg s) (by positivity)) (by positivity)
    have h3 : (1 / 2 : ℝ) * (n : ℝ) ^ (-6 : ℤ) * vLoR3 ^ sMaxR3 n ≤
        (1 / 2 : ℝ) * (n : ℝ) ^ (-6 : ℤ) * Real.sqrt (VsFun n s) :=
      mul_le_mul_of_nonneg_left hVs_le_sqrt (by positivity)
    have htr := abs_add_le
      (-(1 - pOk (F_hs n) n s (KaR3 n)) * HqVal n (F_hs n) P (fun i => (wt i : ℤ)) k φ s)
      (HqVal n (F_hs n) P (fun i => (wt i : ℤ)) k φ s - HsVal n P (fun i => (wt i : ℤ)) k φ s)
    linarith only [htr, h1, h2, hbias_dom, h3]
  have hμ := E_drawHarmTerm_eq (w := w) (P := P) (by omega) hW hKw hLw hw1 wt φ hs_n (KaR3 n) k
  constructor
  · -- Part 1: Complex Hoeffding
    set ε : ℝ := (1 / 2 : ℝ) * (n : ℝ) ^ (-6 : ℤ) * Real.sqrt (VsFun n s) / AsFun n s
    have hε_pos : 0 < ε := by positivity
    have hhoef := hoeffding_iid_complex (w := w) hRs_pos (drawHarmTerm (F_hs n) P wt φ s (KaR3 n))
      (fun e => sketchElemC P (Qmod n) k e) zero_lt_one hε_pos (fun e => norm_sketchElemC_le_one P (Qmod n) k e)
    rw [hμ] at hhoef
    have hpt : ∀ sk : List (ℕ × ℕ × ℕ),
        (if (n : ℝ) ^ (-6 : ℤ) * Real.sqrt (VsFun n s) <
            ‖scaledSketchK n P s sk k - (HsVal n P (fun i => (wt i : ℤ)) k φ s : ℂ)‖ then (1 : ℝ) else 0) ≤
        (if ε < ‖(sk.map fun e => sketchElemC P (Qmod n) k e).sum / (RsNat n s : ℂ) -
            ((pOk (F_hs n) n s (KaR3 n) * (HqVal n (F_hs n) P (fun i => (wt i : ℤ)) k φ s / AsFun n s) : ℝ) : ℂ)‖ then 1 else 0) := by
      intro sk; split_ifs with h1 h2
      · exact le_rfl
      · exfalso; push Not at h2
        have hsc : scaledSketchK n P s sk k -
            ((pOk (F_hs n) n s (KaR3 n) * HqVal n (F_hs n) P (fun i => (wt i : ℤ)) k φ s : ℝ) : ℂ) =
            (AsFun n s : ℂ) * ((sk.map fun e => sketchElemC P (Qmod n) k e).sum / (RsNat n s : ℂ) -
              ((pOk (F_hs n) n s (KaR3 n) * (HqVal n (F_hs n) P (fun i => (wt i : ℤ)) k φ s / AsFun n s) : ℝ) : ℂ)) := by
          unfold scaledSketchK; push_cast; field_simp [hAs_pos.ne', hRs_posR.ne']
        have hdev : ‖scaledSketchK n P s sk k -
            ((pOk (F_hs n) n s (KaR3 n) * HqVal n (F_hs n) P (fun i => (wt i : ℤ)) k φ s : ℝ) : ℂ)‖ ≤
            (1 / 2 : ℝ) * (n : ℝ) ^ (-6 : ℤ) * Real.sqrt (VsFun n s) := by
          rw [hsc, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hAs_pos]
          have hm := mul_le_mul_of_nonneg_left h2 hAs_pos.le
          dsimp only [ε] at hm; rwa [mul_div_cancel₀ _ hAs_pos.ne'] at hm
        have htr := norm_add_le
          (scaledSketchK n P s sk k - ((pOk (F_hs n) n s (KaR3 n) * HqVal n (F_hs n) P (fun i => (wt i : ℤ)) k φ s : ℝ) : ℂ))
          (((pOk (F_hs n) n s (KaR3 n) * HqVal n (F_hs n) P (fun i => (wt i : ℤ)) k φ s : ℝ) : ℂ) -
            (HsVal n P (fun i => (wt i : ℤ)) k φ s : ℂ))
        rw [sub_add_sub_cancel, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at htr
        linarith only [h1, htr, hdev, hbias]
      · norm_num
      · exact le_rfl
    refine (E_mono _ hpt).trans (hhoef.trans ?_)
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
    have hAsR := AsFun_sq_div_RsNat_le (by omega) hs_n hvLo
    have hexp_ge : (n : ℝ) ^ 18 / 128 ≤ (RsNat n s : ℝ) * ε ^ 2 / (32 * 1 ^ 2) := by
      dsimp only [ε]
      rw [one_pow, mul_one, div_pow, mul_pow, mul_pow, Real.sq_sqrt hVs_pos.le]
      have hAs_sq_pos : 0 < (AsFun n s) ^ 2 := sq_pos_of_pos hAs_pos
      have hrew : (RsNat n s : ℝ) * ((1 / 2 : ℝ) ^ 2 * ((n : ℝ) ^ (-6 : ℤ)) ^ 2 * VsFun n s / (AsFun n s) ^ 2) / 32 =
          ((1 / 128 : ℝ) * ((n : ℝ) ^ (-6 : ℤ)) ^ 2 * VsFun n s) / ((AsFun n s) ^ 2 / (RsNat n s : ℝ)) := by
        field_simp [hAs_sq_pos.ne', hRs_posR.ne']; ring
      rw [hrew]
      have hdiv_ge := div_le_div_of_nonneg_left (by positivity : 0 ≤ (1 / 128 : ℝ) * ((n : ℝ) ^ (-6 : ℤ)) ^ 2 * VsFun n s)
        (by positivity : 0 < (AsFun n s) ^ 2 / (RsNat n s : ℝ)) hAsR
      refine le_trans ?_ hdiv_ge
      have hne_n : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
      have hpow_id : ((1 / 128 : ℝ) * ((n : ℝ) ^ (-6 : ℤ)) ^ 2 * VsFun n s) / ((n : ℝ) ^ (-30 : ℤ) * VsFun n s) =
          (n : ℝ) ^ 18 / 128 := by
        rw [← zpow_natCast ((n : ℝ) ^ (-6 : ℤ)) 2, ← zpow_mul, show (-6 : ℤ) * (2 : ℕ) = (-12 : ℤ) by norm_num,
          mul_div_mul_right _ _ hVs_pos.ne', mul_div_assoc, ← zpow_sub₀ hne_n,
          show (-12 : ℤ) - (-30 : ℤ) = (18 : ℤ) by norm_num]
        norm_cast; ring
      rw [hpow_id]
    linarith only [hexp_ge]
  · -- Part 2: Second moment
    have hsq := iid_sq_mean_le (w := w) hRs_pos (drawHarmTerm (F_hs n) P wt φ s (KaR3 n))
      (fun e => sketchElemC P (Qmod n) k e) (fun e => norm_sketchElemC_le_one P (Qmod n) k e)
    rw [hμ] at hsq
    have hscale : (fun sk : List (ℕ × ℕ × ℕ) => ‖scaledSketchK n P s sk k‖ ^ 2) =
        (fun sk => (AsFun n s) ^ 2 * ‖(sk.map fun e => sketchElemC P (Qmod n) k e).sum / (RsNat n s : ℂ)‖ ^ 2) := by
      funext sk; unfold scaledSketchK
      have hrew : ((AsFun n s / (RsNat n s : ℝ) : ℝ) : ℂ) * (sk.map fun e => sketchElemC P (Qmod n) k e).sum =
          (AsFun n s : ℂ) * ((sk.map fun e => sketchElemC P (Qmod n) k e).sum / (RsNat n s : ℂ)) := by
        push_cast; ring
      rw [hrew, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hAs_pos, mul_pow]
    rw [hscale, E_smul]
    have hm := mul_le_mul_of_nonneg_left hsq (sq_nonneg (AsFun n s))
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_add, one_pow, mul_one_div] at hm
    have hterm1 : (AsFun n s) ^ 2 * (pOk (F_hs n) n s (KaR3 n) *
        (HqVal n (F_hs n) P (fun i => (wt i : ℤ)) k φ s / AsFun n s)) ^ 2 =
        (pOk (F_hs n) n s (KaR3 n) * HqVal n (F_hs n) P (fun i => (wt i : ℤ)) k φ s) ^ 2 := by
      field_simp [hAs_pos.ne']
    rw [hterm1] at hm
    have hAsR := AsFun_sq_div_RsNat_le (by omega) hs_n hvLo
    have h2sq : (pOk (F_hs n) n s (KaR3 n) * HqVal n (F_hs n) P (fun i => (wt i : ℤ)) k φ s) ^ 2 ≤
        2 * (HsVal n P (fun i => (wt i : ℤ)) k φ s) ^ 2 +
        2 * ((1 / 2 : ℝ) * (n : ℝ) ^ (-6 : ℤ) * Real.sqrt (VsFun n s)) ^ 2 := by
      set A := pOk (F_hs n) n s (KaR3 n) * HqVal n (F_hs n) P (fun i => (wt i : ℤ)) k φ s
      set B := HsVal n P (fun i => (wt i : ℤ)) k φ s
      have h1 : A ^ 2 ≤ 2 * B ^ 2 + 2 * (A - B) ^ 2 := by nlinarith [sq_nonneg (A - 2 * B)]
      have h2 : (A - B) ^ 2 ≤ ((1 / 2 : ℝ) * (n : ℝ) ^ (-6 : ℤ) * Real.sqrt (VsFun n s)) ^ 2 := by
        rw [← sq_abs (A - B)]; exact pow_le_pow_left₀ (abs_nonneg _) hbias 2
      linarith only [h1, h2]
    have hrem_le : 2 * ((1 / 2 : ℝ) * (n : ℝ) ^ (-6 : ℤ) * Real.sqrt (VsFun n s)) ^ 2 +
        (n : ℝ) ^ (-30 : ℤ) * VsFun n s ≤ (1 / 2 : ℝ) * VsFun n s := by
      rw [mul_pow, mul_pow, Real.sq_sqrt hVs_pos.le]
      have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
      have hn12 : ((n : ℝ) ^ (-6 : ℤ)) ^ 2 ≤ 1 / 4 := by
        rw [zpow_neg, show (6 : ℤ) = ((6 : ℕ) : ℤ) from rfl, zpow_natCast, inv_pow, ← pow_mul]
        have h1 : (4 : ℝ) ≤ (n : ℝ) ^ 12 := by
          have : (4 : ℝ) ≤ n := by exact_mod_cast (show 4 ≤ n by omega)
          exact this.trans (le_self_pow₀ hn1 (by norm_num))
        exact (inv_le_comm₀ (by positivity) (by norm_num)).mpr (by simpa using h1)
      have hn30 : (n : ℝ) ^ (-30 : ℤ) ≤ 1 / 4 := by
        rw [zpow_neg]
        have h1 : (4 : ℝ) ≤ (n : ℝ) ^ 30 := by
          have : (4 : ℝ) ≤ n := by exact_mod_cast (show 4 ≤ n by omega)
          exact this.trans (le_self_pow₀ hn1 (by norm_num))
        exact (inv_le_comm₀ (by positivity) (by norm_num)).mpr (by simpa using h1)
      nlinarith only [hn12, hn30, hVs_pos]
    linarith only [hm, hAsR, h2sq, hrem_le]

/-! ## 3. Single-Trial Bucket Recovery & Deterministic Class-Accumulation Accuracy -/

/-- `primeDraw` failure bound for `(LmR3 n, kmR3 n, KprimeR3 n)`: eventually `≤ 1 / 16`. -/
private lemma primeDraw_fail_eventually :
    ∀ᶠ n : ℕ in atTop,
      2 ≤ LmR3 n ∧ 2 * (LmR3 n + kmR3 n) ≤ 2 ^ kmR3 n ∧
      ((2 ^ (LmR3 n + kmR3 n) - (primeSet (LmR3 n) (kmR3 n)).card : ℝ) / 2 ^ (LmR3 n + kmR3 n)) ^ (KprimeR3 n) ≤
        1 / 16 := by
  filter_upwards [eventually_ge_atTop 1000] with n hn
  have hLm2 : 2 ≤ LmR3 n := by unfold LmR3; omega
  have hlog_lt : n < 2 ^ (Nat.log2 n + 1) := Nat.lt_log2_self
  have hlog_le : Nat.log2 n ≤ n / 20 := by
    by_contra hgt; push Not at hgt
    have hpow : 2 ^ (n / 20) ≤ n :=
      (Nat.pow_le_pow_right (by norm_num) (by omega)).trans (Nat.log2_self_le (by omega))
    have hlin : ∀ m' : ℕ, 10 ≤ m' → 25 * m' < 2 ^ m' := by
      intro m' hm'; induction m', hm' using Nat.le_induction with
      | base => norm_num | succ k hk ih => rw [pow_succ]; omega
    have hbig := hlin (n / 20) (by omega); omega
  have h2km_ge : 8 * n ≤ 2 ^ kmR3 n := by
    unfold kmR3; rw [show Nat.log2 n + 4 = (Nat.log2 n + 1) + 3 by omega, pow_add]; omega
  have h2km_le : 2 ^ kmR3 n ≤ 16 * n := by
    have hle : 2 ^ Nat.log2 n ≤ n := Nat.log2_self_le (by omega)
    unfold kmR3; rw [pow_add]; omega
  have hk_cond : 2 * (LmR3 n + kmR3 n) ≤ 2 ^ kmR3 n := by
    have hLm_le : LmR3 n ≤ n := by unfold LmR3; omega
    have hkm_le : kmR3 n ≤ n := by unfold kmR3; omega
    omega
  refine ⟨hLm2, hk_cond, ?_⟩
  have hcard := card_primeSet (LmR3 n) (kmR3 n) (by omega) hk_cond
  have h2Lm_ge : 4 ≤ 2 ^ LmR3 n := by
    have : 2 ^ 2 ≤ 2 ^ LmR3 n := Nat.pow_le_pow_right (by norm_num) hLm2; omega
  have hcard_half : (2 : ℝ) ^ (LmR3 n) / 2 ≤ ((primeSet (LmR3 n) (kmR3 n)).card : ℝ) := by
    have h1 : (2 : ℝ) ^ LmR3 n ≤ ((primeSet (LmR3 n) (kmR3 n)).card : ℝ) + 2 := by exact_mod_cast hcard
    have h4 : (4 : ℝ) ≤ (2 : ℝ) ^ LmR3 n := by exact_mod_cast h2Lm_ge
    linarith only [h1, h4]
  have hcard_le : ((primeSet (LmR3 n) (kmR3 n)).card : ℝ) ≤ (2 : ℝ) ^ (LmR3 n + kmR3 n) := by
    have hsub : primeSet (LmR3 n) (kmR3 n) ⊆ Finset.Ioc (2 ^ LmR3 n) (2 ^ (LmR3 n + kmR3 n)) := fun p hp =>
      mem_Ioc.mpr ⟨(mem_primeSet hp).2.1, (mem_primeSet hp).2.2⟩
    exact_mod_cast (card_le_card hsub).trans (by rw [Nat.card_Ioc]; exact Nat.sub_le _ _)
  have hrat : ((2 : ℝ) ^ (LmR3 n + kmR3 n) - (primeSet (LmR3 n) (kmR3 n)).card) / (2 : ℝ) ^ (LmR3 n + kmR3 n) ≤
      1 - 1 / (32 * (n : ℝ)) := by
    have hnR : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have h2kmR : (2 : ℝ) ^ kmR3 n ≤ 16 * (n : ℝ) := by exact_mod_cast h2km_le
    rw [sub_div, div_self (by positivity)]
    have hlb : 1 / (32 * (n : ℝ)) ≤ ((primeSet (LmR3 n) (kmR3 n)).card : ℝ) / (2 : ℝ) ^ (LmR3 n + kmR3 n) := by
      rw [pow_add, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
      calc (2 : ℝ) ^ LmR3 n * (2 : ℝ) ^ kmR3 n ≤ (2 : ℝ) ^ LmR3 n * (16 * (n : ℝ)) :=
            mul_le_mul_of_nonneg_left h2kmR (by positivity)
        _ = 32 * (n : ℝ) * ((2 : ℝ) ^ LmR3 n / 2) := by ring
        _ ≤ 32 * (n : ℝ) * ((primeSet (LmR3 n) (kmR3 n)).card : ℝ) :=
            mul_le_mul_of_nonneg_left hcard_half (by positivity)
        _ = ((primeSet (LmR3 n) (kmR3 n)).card : ℝ) * (32 * (n : ℝ)) := by ring
    linarith only [hlb]
  have hnn : 0 ≤ ((2 : ℝ) ^ (LmR3 n + kmR3 n) - (primeSet (LmR3 n) (kmR3 n)).card) / (2 : ℝ) ^ (LmR3 n + kmR3 n) :=
    div_nonneg (by linarith only [hcard_le]) (by positivity)
  have h1m_le : 1 - 1 / (32 * (n : ℝ)) ≤ Real.exp (-(1 / (32 * (n : ℝ)))) := by
    linarith [Real.add_one_le_exp (-(1 / (32 * (n : ℝ))))]
  calc _ ≤ (Real.exp (-(1 / (32 * (n : ℝ))))) ^ (KprimeR3 n) := pow_le_pow_left₀ hnn (hrat.trans h1m_le) _
    _ = Real.exp (-4) := by
        rw [← Real.exp_nat_mul]; congr 1
        unfold KprimeR3; push_cast
        have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
        field_simp [hnR]; ring
    _ ≤ 1 / 16 := by
        have he1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
        have he4 : (16 : ℝ) ≤ Real.exp 4 := by
          have := pow_le_pow_left₀ (by norm_num) he1 4
          rw [← Real.exp_nat_mul] at this; norm_num at this; exact this
        rw [Real.exp_neg, inv_eq_one_div]
        exact one_div_le_one_div_of_le (by norm_num) he4

/-- Deterministic fixed-point error of `hsEstEval` when every heavy index in classes `1..D`
is recovered in `hsRecoverClass`. -/
theorem hsEstEval_err_eventually :
    ∀ᶠ n : ℕ in atTop,
      ∀ (P t : ℕ) [NeZero P], P.Prime →
        2 ^ L0R3 n < P → P ≤ 2 ^ (L0R3 n + k0R3 n) →
        ∀ (wt : Fin n → ℕ) (φ : Fin n → ZMod (Qmod n)) (a b : ℕ)
          (skAll : List (ℕ × List (ℕ × ℕ × ℕ))) (trials : List (Option (ℕ × ℕ))),
          let F := F_hs n
          let D := DClass n P
          let Zp := ZpowF F n
          let cls (k : ZMod P) : ℕ := classIdx D Zp (fNormF n F F P wt k.val φ, 0)
          (∀ j ∈ Icc 1 D, ∀ l < KClass n P j,
            cls (((a * l + b : ℕ) : ZMod P)) = j → l ∈ hsRecoverClass n P j a b skAll trials) →
          ‖((2 : ℝ) ^ n : ℂ) * toC (n + 20) (hsEstEval P t wt φ a b skAll trials) -
            ∑ j ∈ range (D + 1), progAvg P (KClass n P j)
              (fun k => if cls k = j then Jval n P (fun i => (wt i : ℤ)) (t : ℤ) k.val φ else 0)
              (a : ZMod P) (b : ZMod P)‖ < 1 / 8 := by
  -- Pre-prove `((n + 1)^2 * (30 F + 13)) * 2^n / 2^F < 1 / 16` eventually
  have hdom : ∀ᶠ n : ℕ in atTop,
      1000 ≤ n ∧ n + 20 ≤ F_hs n ∧
      4 * (Nat.log2 n + 1) ≤ F_hs n ∧
      30 * F_hs n ≤ 2 ^ F_hs n ∧
      ((n : ℝ) + 1) * (30 * (F_hs n : ℝ) / 2 ^ F_hs n + 7 / 2 ^ F_hs n + 4 / 2 ^ F_hs n) ≤ 1 ∧
      ((n : ℝ) + 1) * (2 : ℝ) ^ n * (((n : ℝ) + 1) * (30 * (F_hs n : ℝ) + 11) + 2) / (2 : ℝ) ^ F_hs n < 1 / 16 := by
    have ht : Tendsto (fun n : ℕ => ((n : ℝ) + 1) ^ 3 / (2 : ℝ) ^ n) atTop (𝓝 0) := by
      have hpow := tendsto_pow_const_div_const_pow_of_one_lt 3 (by norm_num : (1 : ℝ) < 2)
      refine squeeze_zero' (Eventually.of_forall fun _ => by positivity) ?_ (by simpa using hpow.const_mul 8)
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
      have h1 : ((n : ℝ) + 1) ^ 3 ≤ 8 * (n : ℝ) ^ 3 := by
        have := pow_le_pow_left₀ (by positivity) (show (n : ℝ) + 1 ≤ 2 * (n : ℝ) by linarith only [hn1]) 3
        linarith only [this, show (2 * (n : ℝ)) ^ 3 = 8 * (n : ℝ) ^ 3 by ring]
      calc ((n : ℝ) + 1) ^ 3 / (2 : ℝ) ^ n ≤ 8 * (n : ℝ) ^ 3 / (2 : ℝ) ^ n :=
            div_le_div_of_nonneg_right h1 (by positivity)
        _ = 8 * ((n : ℝ) ^ 3 / (2 : ℝ) ^ n) := by ring
    filter_upwards [eventually_ge_atTop 1000, (tendsto_order.mp ht).2 (1 / 20000) (by norm_num)] with n hn hlt
    have hlog_le : Nat.log2 n ≤ n / 20 := by
      by_contra hgt; push Not at hgt
      have hpow : 2 ^ (n / 20) ≤ n :=
        (Nat.pow_le_pow_right (by norm_num) (by omega)).trans (Nat.log2_self_le (by omega))
      have hlin : ∀ m' : ℕ, 10 ≤ m' → 25 * m' < 2 ^ m' := by
        intro m' hm'; induction m', hm' using Nat.le_induction with
        | base => norm_num | succ k hk ih => rw [pow_succ]; omega
      have hbig := hlin (n / 20) (by omega); omega
    have hn3 : 20000 * ((n : ℝ) + 1) ^ 3 < (2 : ℝ) ^ n := by
      have h1 := (div_lt_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ n)).mp hlt; linarith only [h1]
    have h1n : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hF3 : (F_hs n : ℝ) ≤ 3 * ((n : ℝ) + 1) := by
      have : F_hs n ≤ 3 * (n + 1) := by unfold F_hs; omega
      exact_mod_cast this
    have h2n_le_F : (2 : ℝ) ^ n * (2 : ℝ) ^ n ≤ (2 : ℝ) ^ F_hs n := by
      rw [← pow_add]; exact pow_le_pow_right₀ (by norm_num) (by unfold F_hs; omega)
    have hmain : ((n : ℝ) + 1) * (2 : ℝ) ^ n * (((n : ℝ) + 1) * (30 * (F_hs n : ℝ) + 11) + 2) / (2 : ℝ) ^ F_hs n < 1 / 16 := by
      rw [div_lt_div_iff₀ (by positivity) (by norm_num), one_mul]
      have hfac : ((n : ℝ) + 1) * (((n : ℝ) + 1) * (30 * (F_hs n : ℝ) + 11) + 2) * 16 ≤ 20000 * ((n : ℝ) + 1) ^ 3 := by
        have hlin : 30 * (F_hs n : ℝ) + 11 ≤ 101 * ((n : ℝ) + 1) := by linarith only [hF3, h1n]
        have h1 : ((n : ℝ) + 1) * (30 * (F_hs n : ℝ) + 11) + 2 ≤ 103 * ((n : ℝ) + 1) ^ 2 := by
          nlinarith only [hlin, h1n]
        nlinarith only [h1, h1n, show (0 : ℝ) ≤ ((n : ℝ) + 1) ^ 2 by positivity]
      calc ((n : ℝ) + 1) * (2 : ℝ) ^ n * (((n : ℝ) + 1) * (30 * (F_hs n : ℝ) + 11) + 2) * 16
          = (((n : ℝ) + 1) * (((n : ℝ) + 1) * (30 * (F_hs n : ℝ) + 11) + 2) * 16) * (2 : ℝ) ^ n := by ring
        _ ≤ (20000 * ((n : ℝ) + 1) ^ 3) * (2 : ℝ) ^ n := mul_le_mul_of_nonneg_right hfac (by positivity)
        _ < (2 : ℝ) ^ n * (2 : ℝ) ^ n := mul_lt_mul_of_pos_right hn3 (by positivity)
        _ ≤ (2 : ℝ) ^ F_hs n := h2n_le_F
    have h12 : (n : ℝ) + 1 ≤ ((n : ℝ) + 1) ^ 2 := by nlinarith only [h1n]
    have h23 : ((n : ℝ) + 1) ^ 2 ≤ ((n : ℝ) + 1) ^ 3 := by nlinarith only [h1n, h12]
    refine ⟨hn, by unfold F_hs; omega, by unfold F_hs; omega, ?_, ?_, hmain⟩
    · have h1 : 30 * (F_hs n : ℝ) ≤ (2 : ℝ) ^ F_hs n := by
        have : 30 * (F_hs n : ℝ) ≤ 20000 * ((n : ℝ) + 1) ^ 3 := by linarith only [hF3, h12, h23, h1n]
        have h2 : (2 : ℝ) ^ n ≤ (2 : ℝ) ^ F_hs n := pow_le_pow_right₀ (by norm_num) (by unfold F_hs; omega)
        linarith only [this, hn3, h2]
      exact_mod_cast h1
    · have hrew : ((n : ℝ) + 1) * (30 * (F_hs n : ℝ) / 2 ^ F_hs n + 7 / 2 ^ F_hs n + 4 / 2 ^ F_hs n) =
          (((n : ℝ) + 1) * (30 * (F_hs n : ℝ) + 11)) / (2 : ℝ) ^ F_hs n := by ring
      rw [hrew, div_le_one (by positivity)]
      have h1 : ((n : ℝ) + 1) * (30 * (F_hs n : ℝ) + 11) ≤ 20000 * ((n : ℝ) + 1) ^ 3 := by
        have hlin : 30 * (F_hs n : ℝ) + 11 ≤ 101 * ((n : ℝ) + 1) := by linarith only [hF3, h1n]
        nlinarith only [hlin, h1n, h23]
      have h2 : (2 : ℝ) ^ n ≤ (2 : ℝ) ^ F_hs n := pow_le_pow_right₀ (by norm_num) (by unfold F_hs; omega)
      linarith only [h1, hn3, h2]
  filter_upwards [hdom, DClass_le_beta_eventually] with n ⟨hn, hFn20, hQexp, h30F, hD1, hmain_lt⟩ hDbeta
  intro P t _ hP hPlo hPhi wt φ a b skAll trials F D Zp cls hrec
  have hP_pos : 0 < P := hP.pos
  have hQL : Qmod n ∣ 2 ^ F := Nat.pow_dvd_pow 2 hQexp
  have hF8 : 8 ≤ F := by dsimp only [F]; unfold F_hs; omega
  have hD_le_n : D ≤ n := by
    have hP2 : P ≤ 2 ^ (L0R3 n + 2 * (Nat.log2 n + 4)) :=
      hPhi.trans (Nat.pow_le_pow_right (by norm_num) (by unfold k0R3; omega))
    have h1 := hDbeta P hP2
    have hβ1 : βR3 ≤ 1 := by unfold βR3; norm_num
    have h2 : (D : ℝ) ≤ n := h1.trans (by nlinarith only [hβ1, Nat.cast_nonneg (α := ℝ) n])
    exact_mod_cast h2
  -- Step A: `shiftDivF (F - (n + 20))` error after multiplying by `2^n` is `< 1 / 16`!
  set A_raw : ℤ × ℤ := ∑ j ∈ range (D + 1),
    let Kj := KClass n P j
    let cands : Finset ℕ := if j = 0 then range Kj else hsRecoverClass n P j a b skAll trials
    let filt := cands.filter (fun l => l < Kj ∧ classIdx D Zp (fNormF n F F P wt ((a * l + b) % P) φ, 0) = j)
    let rawSum := ∑ l ∈ filt, jcQ F F P (Qmod n) t ((a * l + b) % P) (fun i => (φ i).val) wt
    (rawSum.1 / (Kj : ℤ), rawSum.2 / (Kj : ℤ))
  have hshift_err : ‖((2 : ℝ) ^ n : ℂ) * toC (n + 20) (shiftDivF (F - (n + 20)) A_raw) -
      ((2 : ℝ) ^ n : ℂ) * toC F A_raw‖ < 1 / 16 := by
    have hpow : (2 : ℝ) ^ F = (2 : ℝ) ^ (n + 20) * (2 : ℝ) ^ (F - (n + 20)) := by
      rw [← pow_add, Nat.add_sub_cancel' hFn20]
    have htoC : toC (n + 20) (shiftDivF (F - (n + 20)) A_raw) - toC F A_raw =
        (((2 : ℝ) ^ (n + 20))⁻¹ : ℝ) * (toC 0 (shiftDivF (F - (n + 20)) A_raw) - toC (F - (n + 20)) A_raw) := by
      apply Complex.ext
      · simp only [toC, shiftDivF, pow_zero, div_one, Complex.sub_re, Complex.mul_re,
          Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
        rw [hpow]; field_simp [(show (2 : ℝ) ^ (n + 20) ≠ 0 by positivity), (show (2 : ℝ) ^ (F - (n + 20)) ≠ 0 by positivity)]
      · simp only [toC, shiftDivF, pow_zero, div_one, Complex.sub_im, Complex.mul_im,
          Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
        rw [hpow]; field_simp [(show (2 : ℝ) ^ (n + 20) ≠ 0 by positivity), (show (2 : ℝ) ^ (F - (n + 20)) ≠ 0 by positivity)]
    rw [← mul_sub, htoC, norm_mul, norm_mul, norm_pow, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 2),
      abs_of_pos (by positivity : (0 : ℝ) < ((2 : ℝ) ^ (n + 20))⁻¹)]
    have hsh := norm_shiftDivF_sub_toC (F - (n + 20)) A_raw
    calc (2 : ℝ) ^ n * (((2 : ℝ) ^ (n + 20))⁻¹ * ‖toC 0 (shiftDivF (F - (n + 20)) A_raw) - toC (F - (n + 20)) A_raw‖)
        ≤ (2 : ℝ) ^ n * (((2 : ℝ) ^ (n + 20))⁻¹ * 2) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsh (by positivity)) (by positivity)
      _ = 2 / (2 : ℝ) ^ 20 := by rw [pow_add]; field_simp [(show (2 : ℝ) ^ n ≠ 0 by positivity)]
      _ < 1 / 16 := by norm_num
  -- Step B: Per-class fixed-point error (`jcQ_err` + integer division by `K_j`)
  have hclass_err : ∀ j ∈ range (D + 1),
      let Kj := KClass n P j
      let cands : Finset ℕ := if j = 0 then range Kj else hsRecoverClass n P j a b skAll trials
      let filt := cands.filter (fun l => l < Kj ∧ classIdx D Zp (fNormF n F F P wt ((a * l + b) % P) φ, 0) = j)
      let rawSum := ∑ l ∈ filt, jcQ F F P (Qmod n) t ((a * l + b) % P) (fun i => (φ i).val) wt
      ‖((2 : ℝ) ^ n : ℂ) * toC F (rawSum.1 / (Kj : ℤ), rawSum.2 / (Kj : ℤ)) -
        progAvg P Kj (fun k => if cls k = j then Jval n P (fun i => (wt i : ℤ)) (t : ℤ) k.val φ else 0)
          (a : ZMod P) (b : ZMod P)‖ ≤
        (2 : ℝ) ^ n * (((n : ℝ) + 1) * (30 * (F : ℝ) + 11) + 2) / (2 : ℝ) ^ F := by
    intro j hj Kj cands filt rawSum
    have hjD : j ≤ D := by have := mem_range.mp hj; omega
    have hKj_pos : 0 < Kj := by
      dsimp only [Kj]; unfold KClass; exact lt_min hP_pos (mul_pos (WBase_pos n) (by positivity))
    have hKj_posR : (0 : ℝ) < Kj := by exact_mod_cast hKj_pos
    have hKj_posZ : (0 : ℤ) < Kj := by exact_mod_cast hKj_pos
    have h2F : (0 : ℝ) < 2 ^ F := by positivity
    -- Show `filt = (range Kj).filter (fun l => cls ((a * l + b : ℕ) : ZMod P) = j)`!
    have hval_eq : ∀ l : ℕ, (((a : ZMod P) * (l : ZMod P) + (b : ZMod P) : ZMod P)).val = (a * l + b) % P := fun l => by
      have : ((a : ZMod P) * (l : ZMod P) + (b : ZMod P)) = ((a * l + b : ℕ) : ZMod P) := by push_cast; rfl
      rw [this, ZMod.val_natCast]
    have hfilt_eq : filt = (range Kj).filter (fun l : ℕ => cls (((a : ZMod P) * (l : ZMod P) + (b : ZMod P))) = j) := by
      ext l; simp only [filt, cands, mem_filter, mem_range, cls, hval_eq]
      by_cases hj0 : j = 0
      · simp only [hj0, ↓reduceIte, mem_range]; tauto
      · simp only [hj0, ↓reduceIte]
        refine ⟨fun ⟨_, hl, hcl⟩ => ⟨hl, hcl⟩, fun ⟨hl, hcl⟩ => ⟨?_, hl, hcl⟩⟩
        have hmem := hrec j (mem_Icc.mpr ⟨by omega, hjD⟩) l hl (by
          dsimp only [cls]; rw [ZMod.val_natCast]; exact hcl)
        exact hmem
    -- Integer division by `Kj` error: `≤ 2 / 2^F`
    have hdiv_err : ‖toC F (rawSum.1 / (Kj : ℤ), rawSum.2 / (Kj : ℤ)) -
        ((Kj : ℂ))⁻¹ * toC F rawSum‖ ≤ 2 / 2 ^ F := by
      refine (toC_sub_norm F _ _).trans (div_le_div_of_nonneg_right ?_ h2F.le)
      have hre : 2 ^ F * (((Kj : ℂ))⁻¹ * toC F rawSum).re = (rawSum.1 : ℝ) / (Kj : ℝ) := by
        rw [← Complex.ofReal_natCast Kj, ← Complex.ofReal_inv]
        simp only [toC, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
        field_simp [h2F.ne', hKj_posR.ne']
      have him : 2 ^ F * (((Kj : ℂ))⁻¹ * toC F rawSum).im = (rawSum.2 : ℝ) / (Kj : ℝ) := by
        rw [← Complex.ofReal_natCast Kj, ← Complex.ofReal_inv]
        simp only [toC, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
        field_simp [h2F.ne', hKj_posR.ne']
      rw [hre, him]
      have h1 := floor_div_err rawSum.1 Kj hKj_posZ
      have h2 := floor_div_err rawSum.2 Kj hKj_posZ
      push_cast at h1 h2 ⊢; linarith only [h1, h2]
    -- `jcQ_err` summed over `filt`: `‖toC F rawSum - 2^(-n) * ∑ l ∈ filt, Jval‖ ≤ filt.card * D_jc`
    have htoC_sum : toC F rawSum = ∑ l ∈ filt, toC F (jcQ F F P (Qmod n) t ((a * l + b) % P) (fun i => (φ i).val) wt) := by
      have hgen : ∀ (s : Finset ℕ) (f : ℕ → ℤ × ℤ), toC F (∑ l ∈ s, f l) = ∑ l ∈ s, toC F (f l) := by
        intro s f; classical induction s using Finset.induction_on with
        | empty => apply Complex.ext <;> simp [toC]
        | insert x s' hx ih =>
          rw [sum_insert hx, sum_insert hx, ← ih]
          apply Complex.ext <;> simp [toC, add_div]
      exact hgen filt _
    have hprog_eq : ((2 : ℝ) ^ n : ℂ)⁻¹ * progAvg P Kj
        (fun k => if cls k = j then Jval n P (fun i => (wt i : ℤ)) (t : ℤ) k.val φ else 0)
        (a : ZMod P) (b : ZMod P) =
        ((Kj : ℂ))⁻¹ * ∑ l ∈ filt, ((2 : ℝ) ^ n : ℂ)⁻¹ * Jval n P (fun i => (wt i : ℤ)) (t : ℤ) ((a * l + b) % P) φ := by
      unfold progAvg; rw [← sum_filter, ← hfilt_eq, mul_left_comm, mul_sum]
      congr 1; refine sum_congr rfl fun l _ => by rw [hval_eq]
    have hsum_jc : ‖((Kj : ℂ))⁻¹ * toC F rawSum -
        ((2 : ℝ) ^ n : ℂ)⁻¹ * progAvg P Kj
          (fun k => if cls k = j then Jval n P (fun i => (wt i : ℤ)) (t : ℤ) k.val φ else 0)
          (a : ZMod P) (b : ZMod P)‖ ≤
        ((n : ℝ) + 1) * (30 * (F : ℝ) + 11) / (2 : ℝ) ^ F := by
      rw [hprog_eq, htoC_sum, ← mul_sub, ← sum_sub_distrib, norm_mul, norm_inv, Complex.norm_natCast]
      have hsum_le : ‖∑ l ∈ filt, (toC F (jcQ F F P (Qmod n) t ((a * l + b) % P) (fun i => (φ i).val) wt) -
          ((2 : ℝ) ^ n : ℂ)⁻¹ * Jval n P (fun i => (wt i : ℤ)) (t : ℤ) ((a * l + b) % P) φ)‖ ≤
          (filt.card : ℝ) * (((n : ℝ) + 1) * (30 * (F : ℝ) + 11) / (2 : ℝ) ^ F) := by
        refine (norm_sum_le _ _).trans ?_
        calc _ ≤ ∑ _l ∈ filt, (((n : ℝ) + 1) * (30 * (F : ℝ) + 11) / (2 : ℝ) ^ F) :=
              sum_le_sum fun l _ => by
                have hjc := jcQ_err F F P t ((a * l + b) % P) hF8 h30F hQL φ wt hD1
                have heq : ((n : ℝ) + 1) * (30 * (F : ℝ) / 2 ^ F + 7 / 2 ^ F + 4 / 2 ^ F) =
                    ((n : ℝ) + 1) * (30 * (F : ℝ) + 11) / (2 : ℝ) ^ F := by ring
                linarith only [hjc, heq]
          _ = _ := by rw [sum_const, nsmul_eq_mul]
      have hcard_le : (filt.card : ℝ) ≤ Kj := by
        have : filt.card ≤ Kj := by rw [hfilt_eq]; exact (card_filter_le _ _).trans (by rw [card_range])
        exact_mod_cast this
      calc (Kj : ℝ)⁻¹ * ‖_‖ ≤ (Kj : ℝ)⁻¹ * ((filt.card : ℝ) * (((n : ℝ) + 1) * (30 * (F : ℝ) + 11) / (2 : ℝ) ^ F)) :=
            mul_le_mul_of_nonneg_left hsum_le (by positivity)
        _ ≤ (Kj : ℝ)⁻¹ * ((Kj : ℝ) * (((n : ℝ) + 1) * (30 * (F : ℝ) + 11) / (2 : ℝ) ^ F)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcard_le (by positivity)) (by positivity)
        _ = _ := inv_mul_cancel_left₀ hKj_posR.ne' _
    have htot_unscaled : ‖toC F (rawSum.1 / (Kj : ℤ), rawSum.2 / (Kj : ℤ)) -
        ((2 : ℝ) ^ n : ℂ)⁻¹ * progAvg P Kj
          (fun k => if cls k = j then Jval n P (fun i => (wt i : ℤ)) (t : ℤ) k.val φ else 0)
          (a : ZMod P) (b : ZMod P)‖ ≤
        (((n : ℝ) + 1) * (30 * (F : ℝ) + 11) + 2) / (2 : ℝ) ^ F := by
      have htri := norm_add_le
        (toC F (rawSum.1 / (Kj : ℤ), rawSum.2 / (Kj : ℤ)) - ((Kj : ℂ))⁻¹ * toC F rawSum)
        (((Kj : ℂ))⁻¹ * toC F rawSum - ((2 : ℝ) ^ n : ℂ)⁻¹ * progAvg P Kj
          (fun k => if cls k = j then Jval n P (fun i => (wt i : ℤ)) (t : ℤ) k.val φ else 0)
          (a : ZMod P) (b : ZMod P))
      rw [sub_add_sub_cancel] at htri
      rw [add_div]; linarith only [htri, hdiv_err, hsum_jc]
    have hmul2n : ((2 : ℝ) ^ n : ℂ) * toC F (rawSum.1 / (Kj : ℤ), rawSum.2 / (Kj : ℤ)) -
        progAvg P Kj (fun k => if cls k = j then Jval n P (fun i => (wt i : ℤ)) (t : ℤ) k.val φ else 0)
          (a : ZMod P) (b : ZMod P) =
        ((2 : ℝ) ^ n : ℂ) * (toC F (rawSum.1 / (Kj : ℤ), rawSum.2 / (Kj : ℤ)) -
          ((2 : ℝ) ^ n : ℂ)⁻¹ * progAvg P Kj
            (fun k => if cls k = j then Jval n P (fun i => (wt i : ℤ)) (t : ℤ) k.val φ else 0)
            (a : ZMod P) (b : ZMod P)) := by
      rw [mul_sub, ← mul_assoc, mul_inv_cancel₀ (by exact_mod_cast (show (2 : ℝ) ^ n ≠ 0 by positivity)), one_mul]
    rw [hmul2n, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    calc (2 : ℝ) ^ n * ‖_‖ ≤ (2 : ℝ) ^ n * ((((n : ℝ) + 1) * (30 * (F : ℝ) + 11) + 2) / (2 : ℝ) ^ F) :=
          mul_le_mul_of_nonneg_left htot_unscaled (by positivity)
      _ = _ := by ring
  -- Combine Step A and Step B!
  have hA_toC : toC F A_raw = ∑ j ∈ range (D + 1),
      let Kj := KClass n P j
      let cands : Finset ℕ := if j = 0 then range Kj else hsRecoverClass n P j a b skAll trials
      let filt := cands.filter (fun l => l < Kj ∧ classIdx D Zp (fNormF n F F P wt ((a * l + b) % P) φ, 0) = j)
      let rawSum := ∑ l ∈ filt, jcQ F F P (Qmod n) t ((a * l + b) % P) (fun i => (φ i).val) wt
      toC F (rawSum.1 / (Kj : ℤ), rawSum.2 / (Kj : ℤ)) := by
    have hgen : ∀ (s : Finset ℕ) (f : ℕ → ℤ × ℤ), toC F (∑ l ∈ s, f l) = ∑ l ∈ s, toC F (f l) := by
      intro s f; classical induction s using Finset.induction_on with
      | empty => apply Complex.ext <;> simp [toC]
      | insert x s' hx ih => rw [sum_insert hx, sum_insert hx, ← ih]; apply Complex.ext <;> simp [toC, add_div]
    exact hgen (range (D + 1)) _
  have hraw_err : ‖((2 : ℝ) ^ n : ℂ) * toC F A_raw -
      ∑ j ∈ range (D + 1), progAvg P (KClass n P j)
        (fun k => if cls k = j then Jval n P (fun i => (wt i : ℤ)) (t : ℤ) k.val φ else 0)
        (a : ZMod P) (b : ZMod P)‖ < 1 / 16 := by
    rw [hA_toC, mul_sum, ← sum_sub_distrib]
    refine (norm_sum_le _ _).trans_lt ?_
    calc ∑ j ∈ range (D + 1), ‖_‖
        ≤ ∑ _j ∈ range (D + 1), ((2 : ℝ) ^ n * (((n : ℝ) + 1) * (30 * (F : ℝ) + 11) + 2) / (2 : ℝ) ^ F) :=
          sum_le_sum hclass_err
      _ = ((D + 1 : ℕ) : ℝ) * ((2 : ℝ) ^ n * (((n : ℝ) + 1) * (30 * (F : ℝ) + 11) + 2) / (2 : ℝ) ^ F) := by
          rw [sum_const, card_range, nsmul_eq_mul]
      _ ≤ ((n : ℝ) + 1) * ((2 : ℝ) ^ n * (((n : ℝ) + 1) * (30 * (F : ℝ) + 11) + 2) / (2 : ℝ) ^ F) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          exact_mod_cast (show D + 1 ≤ n + 1 by omega)
      _ = ((n : ℝ) + 1) * (2 : ℝ) ^ n * (((n : ℝ) + 1) * (30 * (F : ℝ) + 11) + 2) / (2 : ℝ) ^ F := by ring
      _ < 1 / 16 := hmain_lt
  have htri := norm_add_le
    (((2 : ℝ) ^ n : ℂ) * toC (n + 20) (shiftDivF (F - (n + 20)) A_raw) - ((2 : ℝ) ^ n : ℂ) * toC F A_raw)
    (((2 : ℝ) ^ n : ℂ) * toC F A_raw -
      ∑ j ∈ range (D + 1), progAvg P (KClass n P j)
        (fun k => if cls k = j then Jval n P (fun i => (wt i : ℤ)) (t : ℤ) k.val φ else 0)
        (a : ZMod P) (b : ZMod P))
  rw [sub_add_sub_cancel] at htri
  change ‖((2 : ℝ) ^ n : ℂ) * toC (n + 20) (shiftDivF (F - (n + 20)) A_raw) - _‖ < 1 / 8
  linarith only [htri, hshift_err, hraw_err]

/-! ## 4. Bucket-Recovery Miss Probability under Good Sketch & Good Energy -/

open Classical in
/-- Given a good sketch (Hoeffding) and good energy (Markov) for `(φ, a, b, skAll)`,
`iidDraws (TRecR3 n) (drawBucketTrial n P)` misses any heavy index `(j, l0)` with probability `≤ P * 2^(-3n)`. -/
theorem hsRecover_miss_eventually :
    ∀ᶠ n : ℕ in atTop,
      ∀ (w P : ℕ) [NeZero P], P.Prime →
        2 ^ L0R3 n < P → P ≤ 2 ^ (L0R3 n + k0R3 n) →
        LmR3 n + kmR3 n ≤ w → bitsFor P ≤ w →
        ∀ (wt : Fin n → ℕ) (φ : Fin n → ZMod (Qmod n)) (a b : ℕ)
          (skAll : List (ℕ × List (ℕ × ℕ × ℕ))),
          (∀ s ≤ sMaxR3 n, (skAll.getD s (0, [])).1 = s ∧ (skAll.getD s (0, [])).2.length = RsNat n s) →
          skAll.length = sMaxR3 n + 1 →
          (∀ s ≤ sMaxR3 n, ∀ k < P,
            ‖scaledSketchK n P s (skAll.getD s (0, [])).2 k -
              (HsVal n P (fun i => (wt i : ℤ)) k φ s : ℂ)‖ ≤ (n : ℝ) ^ (-6 : ℤ) * Real.sqrt (VsFun n s)) →
          (∀ j ∈ Icc 1 (DClass n P), ∀ s ≤ sMaxR3 n,
            ∑ l ∈ range (KClass n P j),
              ‖scaledSketch n P a b s (skAll.getD s (0, [])).2 l‖ ^ 2 ≤
              3 * (2 : ℝ) ^ ((1 / 10000000 : ℝ) * (n : ℝ)) * (KClass n P j : ℝ) * VsFun n s) →
          let cls (k : ZMod P) : ℕ := classIdx (DClass n P) (ZpowF (F_hs n) n) (fNormF n (F_hs n) (F_hs n) P wt k.val φ, 0)
          E (iidDraws (w := w) (TRecR3 n) (drawBucketTrial n P))
            (fun trials =>
              if ∀ j ∈ Icc 1 (DClass n P), ∀ l < KClass n P j,
                  cls (((a * l + b : ℕ) : ZMod P)) = j → l ∈ hsRecoverClass n P j a b skAll trials
              then (0 : ℝ) else 1) ≤
            (P : ℝ) * (1 / 2 : ℝ) ^ (TRecR3 n) := by
  -- Asymptotic inequalities needed for `bucket_good_prob_ge` calibration and `B_raw ≥ 1200`
  have hcal_ev : ∀ᶠ n : ℕ in atTop,
      1000 ≤ n ∧
      vLoR3 < vFun n ∧
      (1 / 2 : ℝ) ^ (KaR3 n) ≤ 1 / 16 ∧
      (∀ s ≤ sMaxR3 n, RsNat n s ≤ 2 ^ (48 * n / 100)) ∧
      (12 : ℝ) * (2 : ℝ) ^ (-(1 / 10000000 : ℝ) * (n : ℝ)) ≤
        (19 / 1600 : ℝ) ^ 2 / (4 * ((n + 1 : ℕ) : ℝ) ^ 2 * ((n + 5 : ℕ) : ℝ)) ∧
      (1200 : ℝ) ≤ ((n : ℝ) ^ 30) / (4 * ((n + 1 : ℕ) : ℝ)) := by
    have ht : Tendsto (fun n : ℕ => ((n + 5 : ℕ) : ℝ) ^ 3 / (2 : ℝ) ^ ((1 / 10000000 : ℝ) * (n : ℝ))) atTop (𝓝 0) := by
      have hr : (1 : ℝ) < (2 : ℝ) ^ (1 / 10000000 : ℝ) := Real.one_lt_rpow (by norm_num) (by norm_num)
      have hpow := tendsto_pow_const_div_const_pow_of_one_lt 3 hr
      refine squeeze_zero' (Eventually.of_forall fun _ => by positivity) ?_ (by simpa using hpow.const_mul 216)
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
      have hnum : ((n + 5 : ℕ) : ℝ) ^ 3 ≤ 216 * (n : ℝ) ^ 3 := by
        have : ((n + 5 : ℕ) : ℝ) ≤ 6 * (n : ℝ) := by push_cast; linarith only [hn1]
        have := pow_le_pow_left₀ (by positivity) this 3
        linarith only [this, show (6 * (n : ℝ)) ^ 3 = 216 * (n : ℝ) ^ 3 by ring]
      have hden : ((2 : ℝ) ^ (1 / 10000000 : ℝ)) ^ n = (2 : ℝ) ^ ((1 / 10000000 : ℝ) * (n : ℝ)) := by
        rw [← Real.rpow_natCast ((2 : ℝ) ^ _), ← Real.rpow_mul (by norm_num)]
      rw [← hden]; calc _ ≤ 216 * (n : ℝ) ^ 3 / _ := div_le_div_of_nonneg_right hnum (by positivity)
        _ = 216 * ((n : ℝ) ^ 3 / _) := by ring
    filter_upwards [eventually_ge_atTop 1000, vFun_bounds_eventually, sketch_sparse_eventually,
      (tendsto_order.mp ht).2 ((19 / 1600 : ℝ) ^ 2 / 48) (by positivity)] with n hn ⟨hvLo, _⟩ hsp hlt
    have hRs_bd : ∀ s ≤ sMaxR3 n, RsNat n s ≤ 2 ^ (48 * n / 100) := by
      intro s hs
      have hmem : s ∈ range (Nat.floor (dpR3 * (n : ℝ)) + 1) := by
        rw [mem_range, ← sMaxR3_eq_floor]; omega
      have h1 : (RsNat n s : ℝ) ≤ ((∑ s' ∈ range (Nat.floor (dpR3 * (n : ℝ)) + 1), RsNat n s' : ℕ) : ℝ) := by
        exact_mod_cast single_le_sum (f := fun s' => RsNat n s') (fun _ _ => Nat.zero_le _) hmem
      have h2 : (2 : ℝ) ^ ((TR3 - 1 / 100) * (n : ℝ)) ≤ (2 : ℝ) ^ (48 * n / 100) := by
        rw [← Real.rpow_natCast]
        refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
        unfold TR3
        have hdm : 100 * ((48 * n / 100 : ℕ) : ℝ) + ((48 * n % 100 : ℕ) : ℝ) = 48 * (n : ℝ) := by
          exact_mod_cast Nat.div_add_mod (48 * n) 100
        have hml : ((48 * n % 100 : ℕ) : ℝ) < 100 := by exact_mod_cast Nat.mod_lt (48 * n) (by norm_num : 0 < 100)
        have hnR : (1000 : ℝ) ≤ n := by exact_mod_cast hn
        linarith only [hdm, hml, hnR]
      exact_mod_cast h1.trans (hsp.trans h2)
    have hK16 : (1 / 2 : ℝ) ^ (KaR3 n) ≤ 1 / 16 := by
      calc (1 / 2 : ℝ) ^ (KaR3 n) ≤ (1 / 2 : ℝ) ^ 4 :=
            pow_le_pow_of_le_one (by norm_num) (by norm_num) (by unfold KaR3; nlinarith)
        _ = 1 / 16 := by norm_num
    have hcal_ineq : (12 : ℝ) * (2 : ℝ) ^ (-(1 / 10000000 : ℝ) * (n : ℝ)) ≤
        (19 / 1600 : ℝ) ^ 2 / (4 * ((n + 1 : ℕ) : ℝ) ^ 2 * ((n + 5 : ℕ) : ℝ)) := by
      have h1 : ((n + 1 : ℕ) : ℝ) ^ 2 * ((n + 5 : ℕ) : ℝ) ≤ ((n + 5 : ℕ) : ℝ) ^ 3 := by
        have hle : ((n + 1 : ℕ) : ℝ) ≤ ((n + 5 : ℕ) : ℝ) := by exact_mod_cast (show n + 1 ≤ n + 5 by omega)
        have hsq := pow_le_pow_left₀ (by positivity) hle 2
        nlinarith only [hsq, show (0 : ℝ) ≤ ((n + 5 : ℕ) : ℝ) by positivity]
      have h2 := (div_lt_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ ((1 / 10000000 : ℝ) * (n : ℝ)))).mp hlt
      rw [show -(1 / 10000000 : ℝ) * (n : ℝ) = -((1 / 10000000 : ℝ) * (n : ℝ)) by ring,
        Real.rpow_neg (by norm_num), ← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith only [h1, h2, show (0 : ℝ) < (2 : ℝ) ^ ((1 / 10000000 : ℝ) * (n : ℝ)) by positivity]
    have h1200 : (1200 : ℝ) ≤ ((n : ℝ) ^ 30) / (4 * ((n + 1 : ℕ) : ℝ)) := by
      rw [le_div_iff₀ (by positivity)]
      have hn1000 : (1000 : ℝ) ≤ n := by exact_mod_cast hn
      have h3 : (n : ℝ) ^ 3 ≤ (n : ℝ) ^ 30 := pow_le_pow_right₀ (by linarith only [hn1000]) (by norm_num)
      have h2 : (n : ℝ) ^ 2 ≤ (n : ℝ) ^ 3 := pow_le_pow_right₀ (by linarith only [hn1000]) (by norm_num)
      have hsq : 1000 * (n : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith only [hn1000]
      have hcb : 1000000 * (n : ℝ) ≤ (n : ℝ) ^ 3 := by nlinarith only [hn1000, hsq]
      push_cast; linarith only [hn1000, hcb, h3]
    exact ⟨hn, hvLo, hK16, hRs_bd, hcal_ineq, h1200⟩
  filter_upwards [hcal_ev, primeDraw_fail_eventually, DClass_le_beta_eventually,
    lem31_sketch_threshold, classIdx_fNormF_spec, nufftBucketsF_err_eventually] with
    n ⟨hn, hvLo, hK16, hRs_bd, hcal_ineq, h1200⟩ ⟨hLm2, hkm_cond, hqm_le⟩ hDbeta hlem31 hcls_spec hnufft
  intro w P _ hP hPlo hPhi hwLm hwP wt φ a b skAll hsk_props hsk_len hhoef henergy cls
  have hP2 : 2 ≤ P := hP.two_le
  have hne_m := primeSet_nonempty (LmR3 n) (kmR3 n) hLm2 hkm_cond
  have hlog_le : Nat.log2 n ≤ n / 20 := by
    by_contra hgt; push Not at hgt
    have hpow : 2 ^ (n / 20) ≤ n :=
      (Nat.pow_le_pow_right (by norm_num) (by omega)).trans (Nat.log2_self_le (by omega))
    have hlin : ∀ m' : ℕ, 10 ≤ m' → 25 * m' < 2 ^ m' := by
      intro m' hm'; induction m', hm' using Nat.le_induction with
      | base => norm_num | succ k hk ih => rw [pow_succ]; omega
    have hbig := hlin (n / 20) (by omega); omega
  have hPLm : P ≤ 2 ^ (2 * LmR3 n) :=
    hPhi.trans (Nat.pow_le_pow_right (by norm_num) (by unfold L0R3 k0R3 LmR3; omega))
  have hRPh_le : RPhR3 P + 1 ≤ n + 5 := by
    have hP_lt : P < 2 ^ (L0R3 n + k0R3 n + 1) := lt_of_le_of_lt hPhi (Nat.pow_lt_pow_right (by norm_num) (by omega))
    have hlg : Nat.log2 P < L0R3 n + k0R3 n + 1 := (Nat.log2_lt (by omega)).mpr hP_lt
    unfold RPhR3; unfold L0R3 k0R3 at hlg; omega
  -- Pointwise union bound over `l ∈ range P` with `1 ≤ cls(a*l+b) ≤ D` and `l < K_{cls}`!
  set Heavy : Finset ℕ := (range P).filter (fun l =>
    let j := cls (((a * l + b : ℕ) : ZMod P))
    1 ≤ j ∧ j ≤ DClass n P ∧ l < KClass n P j)
  have hpt_union : ∀ trials : List (Option (ℕ × ℕ)),
      (if ∀ j ∈ Icc 1 (DClass n P), ∀ l < KClass n P j,
          cls (((a * l + b : ℕ) : ZMod P)) = j → l ∈ hsRecoverClass n P j a b skAll trials
        then (0 : ℝ) else 1) ≤
      ∑ l ∈ Heavy, if l ∈ hsRecoverClass n P (cls (((a * l + b : ℕ) : ZMod P))) a b skAll trials then (0 : ℝ) else 1 := by
    intro trials
    by_cases hall : ∀ j ∈ Icc 1 (DClass n P), ∀ l < KClass n P j,
        cls (((a * l + b : ℕ) : ZMod P)) = j → l ∈ hsRecoverClass n P j a b skAll trials
    · rw [if_pos hall]; exact sum_nonneg fun _ _ => by split_ifs <;> norm_num
    · rw [if_neg hall]; push Not at hall
      obtain ⟨j, hj, l, hlK, hcl, hnot⟩ := hall
      have hlP : l < P := lt_of_lt_of_le hlK (min_le_left _ _)
      have hl_mem : l ∈ Heavy := by
        simp only [Heavy, mem_filter, mem_range, hcl]; exact ⟨hlP, (mem_Icc.mp hj).1, (mem_Icc.mp hj).2, hlK⟩
      have h1 : (1 : ℝ) = if l ∈ hsRecoverClass n P (cls (((a * l + b : ℕ) : ZMod P))) a b skAll trials then 0 else 1 := by
        rw [hcl, if_neg hnot]
      conv_lhs => rw [h1]
      exact single_le_sum (f := fun l' => if l' ∈ hsRecoverClass n P (cls (((a * l' + b : ℕ) : ZMod P))) a b skAll trials then (0 : ℝ) else 1)
        (fun _ _ => by split_ifs <;> norm_num) hl_mem
  -- For each `l0 ∈ Heavy`, show per-trial miss probability `≤ 1 / 2`, hence across `TRecR3 n` trials `≤ (1/2)^(TRecR3 n)`!
  have hper_l0 : ∀ l0 ∈ Heavy,
      E (iidDraws (w := w) (TRecR3 n) (drawBucketTrial n P))
        (fun trials => if l0 ∈ hsRecoverClass n P (cls (((a * l0 + b : ℕ) : ZMod P))) a b skAll trials then (0 : ℝ) else 1) ≤
        (1 / 2 : ℝ) ^ (TRecR3 n) := by
    intro l0 hl0
    set j := cls (((a * l0 + b : ℕ) : ZMod P))
    have hl0' := (mem_filter.mp hl0).2
    have hj1 : 1 ≤ j := hl0'.1
    have hjD : j ≤ DClass n P := hl0'.2.1
    have hl0K : l0 < KClass n P j := hl0'.2.2
    have hl0P : l0 < P := lt_of_lt_of_le hl0K (min_le_left _ _)
    have hKjP : KClass n P j ≤ P := min_le_left _ _
    set k0 := (a * l0 + b) % P
    have hk0P : k0 < P := Nat.mod_lt _ hP.pos
    -- Apply `classIdx_fNormF_spec` + `lem31_sketch_threshold` to get winning `s ≤ sMaxR3 n`!
    have hlam_ge : (2 : ℝ) ^ ((j : ℝ) - 1 / 4) ≤ (2 : ℝ) ^ (lamVal n P (fun i => (wt i : ℤ)) k0 φ) := by
      have hspec := (hcls_spec P (DClass n P) hP.pos wt k0 φ).2
      have hj_eq : classIdx (DClass n P) (ZpowF (11 * n / 5) n) (fNormF n (11 * n / 5) (11 * n / 5) P wt k0 φ, 0) = j := by
        dsimp only [j, cls, k0]; unfold F_hs; rw [ZMod.val_natCast]
      rw [hj_eq] at hspec; exact hspec (by omega)
    have hjβ : (j : ℝ) ≤ βR3 * (n : ℝ) := by
      have hP2 : P ≤ 2 ^ (L0R3 n + 2 * (Nat.log2 n + 4)) :=
        hPhi.trans (Nat.pow_le_pow_right (by norm_num) (by unfold k0R3; omega))
      exact (Nat.cast_le.mpr hjD).trans (hDbeta P hP2)
    obtain ⟨s, hs_fl, _, hthr⟩ := hlem31 P (fun i => (wt i : ℤ)) k0 φ j hjβ hlam_ge
    have hs : s ≤ sMaxR3 n := by rwa [sMaxR3_eq_floor]
    have hs_n : s ≤ n := hs.trans (by unfold sMaxR3; omega)
    set sk := (skAll.getD s (0, [])).2
    have hsk_mem : (s, sk) ∈ skAll := by
      have hs_lt : s < skAll.length := by omega
      have hget : skAll.getD s (0, []) = skAll[s]'hs_lt := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hs_lt, Option.getD_some]
      have h1 := (hsk_props s hs).1
      have hpair : (s, sk) = skAll[s]'hs_lt := by
        dsimp only [sk]; rw [← hget]; exact Prod.ext h1.symm rfl
      rw [hpair]; exact List.getElem_mem hs_lt
    have hsk_len_s : sk.length = RsNat n s := (hsk_props s hs).2
    have hsk_len_bd : sk.length ≤ 2 ^ (48 * n / 100) := hsk_len_s ▸ hRs_bd s hs
    -- Lower bound `‖scaledSketch ... l0‖ ≥ B_sj`
    set Bsj : ℝ := Real.sqrt ((2 : ℝ) ^ j * VsFun n s) / (4 * ((n + 1 : ℕ) : ℝ))
    have hVs_pos : 0 < VsFun n s := by
      unfold VsFun; exact mul_pos (by exact_mod_cast Nat.choose_pos hs_n)
        (pow_pos (lt_trans (by unfold vLoR3; norm_num) hvLo) s)
    have hBsj_pos : 0 < Bsj := by positivity
    have hsig : Bsj ≤ ‖scaledSketch n P a b s sk l0‖ := by
      rw [scaledSketch_eq_K]
      exact hthr (scaledSketchK n P s sk k0) (hhoef s hs k0 hk0P)
    -- Define the single-trial bad predicate `badT` (misses `l0` in this trial!)
    let badT : Option (ℕ × ℕ) → Prop := fun ot =>
      match ot with
      | none => True
      | some (m, c0) =>
        ¬ (m ∈ primeSet (LmR3 n) (kmR3 n) ∧ c0 < P ∧
          ∀ r ∈ range (RPhR3 P + 1),
            ‖bucketErr P (KClass n P j) m (scaledSketch n P a b s sk) (c0 : ZMod P) (crPh r) l0‖ ≤
              ((19 / 20 : ℝ) * Bsj) / 20)
    -- Whenever ANY trial `ot ∈ trials` satisfies `¬ badT ot`, `l0 ∈ hsRecoverClass`!
    have hrec_of_good : ∀ trials : List (Option (ℕ × ℕ)),
        (∃ ot ∈ trials, ¬ badT ot) → l0 ∈ hsRecoverClass n P j a b skAll trials := by
      rintro trials ⟨ot, hot, hgood⟩
      cases ot with
      | none => exact absurd trivial hgood
      | some mc =>
        rcases mc with ⟨m, c0⟩
        simp only [badT, not_not] at hgood
        obtain ⟨hm_mem, hc0_lt, herr_r⟩ := hgood
        have hm_props := mem_primeSet hm_mem
        have hm_le : m ≤ 2 ^ fftExpR3 n :=
          hm_props.2.2.trans (Nat.pow_le_pow_right (by norm_num) (by unfold fftExpR3; omega))
        have hLc_pos : 0 < LcFun n := by
          unfold LcFun rHs
          have h1 := single_le_sum (f := fun j => |rSeq (αR3 / 4) (j + 1)|) (fun _ _ => abs_nonneg _)
            (mem_range.mpr (by omega : 0 < n))
          have hr1 := (rSeq_alpha4_pos_abs 1 le_rfl).1
          have hsum : 0 < ∑ j ∈ range n, |rSeq (αR3 / 4) (j + 1)| := lt_of_lt_of_le hr1 h1
          have he1 : 0 < 1 + epsR n := by linarith [epsR_pos n]
          exact mul_pos (div_pos (by norm_num) he1) hsum
        have hAs_pos : 0 < AsFun n s := by
          unfold AsFun; exact mul_pos (by exact_mod_cast Nat.choose_pos hs_n) (pow_pos hLc_pos s)
        have hRs_pos : (0 : ℝ) < RsNat n s := by exact_mod_cast RsNat_pos (by omega) hs_n
        set scaleS : ℝ := (RsNat n s : ℝ) / AsFun n s
        have hscale_pos : 0 < scaleS := div_pos hRs_pos hAs_pos
        -- Show `scaleS * Bsj ≥ 1200` (so `3 ≤ (1 / 400) * scaleS * Bsj`!)
        have hBraw_ge : 1200 ≤ scaleS * Bsj := by
          have hscale_ge : (n : ℝ) ^ 30 / vLoR3 ^ s ≤ scaleS := by
            have hAs_le : AsFun n s ≤ (n.choose s : ℝ) := by
              unfold AsFun; exact mul_le_of_le_one_right (Nat.cast_nonneg _) (pow_le_one₀ (LcFun_nonneg n) (LcFun_le_one n))
            have hR_ge : (n.choose s : ℝ) * (n : ℝ) ^ 30 / vLoR3 ^ s ≤ (RsNat n s : ℝ) := by
              have hden : 0 < (137 : ℕ) ^ s := by positivity
              have h1 : n.choose s * n ^ 30 * 10000 ^ s ≤ RsNat n s * 137 ^ s := by
                unfold RsNat
                have hdm := Nat.div_add_mod (n.choose s * n ^ 30 * 10000 ^ s + 137 ^ s - 1) (137 ^ s)
                have hml := Nat.mod_lt (n.choose s * n ^ 30 * 10000 ^ s + 137 ^ s - 1) hden
                have hcomm : 137 ^ s * ((n.choose s * n ^ 30 * 10000 ^ s + 137 ^ s - 1) / 137 ^ s) =
                    ((n.choose s * n ^ 30 * 10000 ^ s + 137 ^ s - 1) / 137 ^ s) * 137 ^ s := Nat.mul_comm _ _
                omega
              have h1R : (n.choose s : ℝ) * (n : ℝ) ^ 30 * (10000 : ℝ) ^ s ≤ (RsNat n s : ℝ) * (137 : ℝ) ^ s := by
                exact_mod_cast h1
              rw [div_le_iff₀ (by unfold vLoR3; positivity)]
              unfold vLoR3; rw [div_pow, mul_div_assoc', le_div_iff₀ (by positivity)]; linarith only [h1R]
            dsimp only [scaleS]
            calc (n : ℝ) ^ 30 / vLoR3 ^ s = ((n.choose s : ℝ) * (n : ℝ) ^ 30 / vLoR3 ^ s) / (n.choose s : ℝ) := by
                  have hch : (n.choose s : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hs_n).ne'
                  field_simp [hch]
              _ ≤ (RsNat n s : ℝ) / AsFun n s := div_le_div₀ (by positivity) hR_ge hAs_pos hAs_le
          have hsqrt_ge : vLoR3 ^ s ≤ Real.sqrt ((2 : ℝ) ^ j * VsFun n s) := by
            have h1 : (vLoR3 ^ s) ^ 2 ≤ (2 : ℝ) ^ j * VsFun n s := by
              have hv1 : vLoR3 ^ s ≤ 1 := pow_le_one₀ (by unfold vLoR3; positivity) (by unfold vLoR3; norm_num)
              have h2j1 : (1 : ℝ) ≤ (2 : ℝ) ^ j := one_le_pow₀ (by norm_num)
              have hVs_ge : vLoR3 ^ s ≤ VsFun n s := by
                unfold VsFun
                have hch1 : (1 : ℝ) ≤ n.choose s := by exact_mod_cast Nat.choose_pos hs_n
                have hvf : vLoR3 ^ s ≤ (vFun n) ^ s := pow_le_pow_left₀ (by unfold vLoR3; positivity) hvLo.le s
                nlinarith only [hch1, hvf, show (0 : ℝ) ≤ vLoR3 ^ s by unfold vLoR3; positivity]
              have hsq : (vLoR3 ^ s) ^ 2 ≤ vLoR3 ^ s := by rw [sq]; exact mul_le_of_le_one_right (by unfold vLoR3; positivity) hv1
              nlinarith only [hsq, hVs_ge, h2j1]
            exact (Real.le_sqrt (by unfold vLoR3; positivity) (by positivity)).mpr h1
          have hBsj_ge : vLoR3 ^ s / (4 * ((n + 1 : ℕ) : ℝ)) ≤ Bsj :=
            div_le_div_of_nonneg_right hsqrt_ge (by positivity)
          calc (1200 : ℝ) ≤ ((n : ℝ) ^ 30) / (4 * ((n + 1 : ℕ) : ℝ)) := h1200
            _ = ((n : ℝ) ^ 30 / vLoR3 ^ s) * (vLoR3 ^ s / (4 * ((n + 1 : ℕ) : ℝ))) := by
                have hvne : vLoR3 ^ s ≠ 0 := by unfold vLoR3; positivity
                field_simp [hvne]
            _ ≤ scaleS * Bsj := mul_le_mul hscale_ge hBsj_ge (by unfold vLoR3; positivity) hscale_pos.le
        -- Apply `phaseRecF_sound` at bucket `h0 = ⟨l0 % m, _⟩`!
        let h0 : Fin m := ⟨l0 % m, Nat.mod_lt l0 hm_props.1.pos⟩
        let U : ℕ → ℤ × ℤ := fun r =>
          shiftDivF (F_hs n) (nufftBucketsF (F_hs n) (fftExpR3 n) P (Qmod n) (KClass n P j) m (tayDegR3 n) a b c0 (crPh r) hm_le sk h0)
        have hphase_eq : phaseRecF P (RPhR3 P) U = l0 := by
          have hHraw_ge : scaleS * Bsj ≤ ‖unscaledSketch P (Qmod n) a b sk l0‖ := by
            have heq : scaledSketch n P a b s sk l0 = ((scaleS⁻¹ : ℝ) : ℂ) * unscaledSketch P (Qmod n) a b sk l0 := by
              unfold scaledSketch; dsimp only [scaleS]; rw [inv_div]
            rw [heq, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hscale_pos)] at hsig
            exact (le_inv_mul_iff₀ hscale_pos).mp hsig
          have hHraw_pos : 0 < ‖unscaledSketch P (Qmod n) a b sk l0‖ := lt_of_lt_of_le (by positivity) hHraw_ge
          refine phaseRecF_sound (c0 := (c0 : ZMod P)) hP2 hl0P (RPhR3_ge_one P) (P_le_two_pow_RPhR3_succ P) hHraw_pos fun r hr => ?_
          have hc0_val : (c0 : ZMod P).val = c0 := ZMod.val_natCast_of_lt hc0_lt
          have hnf := (hnufft P (KClass n P j) m a b (crPh r) hPlo hPhi hKjP hm_mem sk hsk_len_bd (c0 : ZMod P) h0).2
          rw [hc0_val] at hnf
          have hbs := bucketSum_eq_signal_add_err (P := P) (K := KClass n P j) (m := m)
            (unscaledSketch P (Qmod n) a b sk) (c0 : ZMod P) (crPh r) hl0K
          have hbe_sc : ‖bucketErr P (KClass n P j) m (unscaledSketch P (Qmod n) a b sk) (c0 : ZMod P) (crPh r) l0‖ ≤
              (19 / 400 : ℝ) * (scaleS * Bsj) := by
            have h1 := herr_r r (mem_range.mpr (by omega))
            have hbe_eq : bucketErr P (KClass n P j) m (scaledSketch n P a b s sk) (c0 : ZMod P) (crPh r) l0 =
                ((scaleS⁻¹ : ℝ) : ℂ) * bucketErr P (KClass n P j) m (unscaledSketch P (Qmod n) a b sk) (c0 : ZMod P) (crPh r) l0 := by
              unfold bucketErr; rw [mul_sum]; refine sum_congr rfl fun l' _ => ?_
              unfold scaledSketch; dsimp only [scaleS]; rw [inv_div]; ring
            rw [hbe_eq, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hscale_pos)] at h1
            have h2 := mul_le_mul_of_nonneg_left h1 hscale_pos.le
            rw [← mul_assoc, mul_inv_cancel₀ hscale_pos.ne', one_mul] at h2
            linarith only [h2, show scaleS * (19 / 20 * Bsj / 20) = 19 / 400 * (scaleS * Bsj) by ring]
          have hsp : toC 0 (U r) - unscaledSketch P (Qmod n) a b sk l0 * cis1 (((((c0 : ZMod P).val + crPh r) * l0 : ℕ) : ℝ) / (P : ℝ)) =
              (toC 0 (U r) - bucketSum P (KClass n P j) m (unscaledSketch P (Qmod n) a b sk) (c0 : ZMod P) (crPh r) h0.val) +
              bucketErr P (KClass n P j) m (unscaledSketch P (Qmod n) a b sk) (c0 : ZMod P) (crPh r) l0 := by
            dsimp only [h0]; rw [hbs]; ring
          rw [hsp]
          have htri := norm_add_le
            (toC 0 (U r) - bucketSum P (KClass n P j) m (unscaledSketch P (Qmod n) a b sk) (c0 : ZMod P) (crPh r) h0.val)
            (bucketErr P (KClass n P j) m (unscaledSketch P (Qmod n) a b sk) (c0 : ZMod P) (crPh r) l0)
          linarith only [htri, hnf, hbe_sc, hBraw_ge, hHraw_ge]
        -- Therefore `l0 ∈ hsRecoverClass`!
        unfold hsRecoverClass
        rw [List.mem_toFinset, List.mem_flatMap]
        refine ⟨some (m, c0), hot, ?_⟩
        simp only [hm_le, ↓reduceDIte, List.mem_flatMap]
        refine ⟨(s, sk), hsk_mem, ?_⟩
        simp only [List.mem_filter, List.mem_map, List.mem_finRange, decide_eq_true_eq]
        exact ⟨⟨h0, trivial, hphase_eq⟩, hl0K⟩
    -- Bound single-trial `E (drawBucketTrial n P) (if badT · then 1 else 0) ≤ 1 / 2`!
    have hbad1 : E (drawBucketTrial (w := w) n P) (fun ot => if badT ot then (1 : ℝ) else 0) ≤ 1 / 2 := by
      unfold drawBucketTrial; rw [E_bind]
      have hpr := E_primeDraw_le (w := w) (LmR3 n) (kmR3 n) (KprimeR3 n) hwLm hLm2 hkm_cond
        (fun om => E (W := BitVec w) (match om with
          | none => ret none
          | some m => Prog.bind (unifCapped (w := w) P (bitsFor P) (KaR3 n)) fun oc0 =>
              match oc0 with | none => ret none | some c0 => ret (some (m, c0)))
          (fun ot => if badT ot then (1 : ℝ) else 0))
        (fun _ => E_nonneg _ fun _ => by split_ifs <;> norm_num)
      refine hpr.trans ?_
      have hnone_m : E (ret none : Prog (BitVec w) (Option (ℕ × ℕ))) (fun ot => if badT ot then (1 : ℝ) else 0) = 1 := by
        simp [E_ret, badT]
      rw [hnone_m, mul_one]
      have hper_m : ∀ m ∈ primeSet (LmR3 n) (kmR3 n),
          E (Prog.bind (unifCapped (w := w) P (bitsFor P) (KaR3 n)) fun oc0 =>
              match oc0 with | none => ret none | some c0 => ret (some (m, c0)))
            (fun ot => if badT ot then (1 : ℝ) else 0) ≤
          ((P : ℝ))⁻¹ * ∑ c0 : ZMod P,
            (if ∃ r ∈ range (RPhR3 P + 1), ((19 / 20 : ℝ) * Bsj) / 20 <
                ‖bucketErr P (KClass n P j) m (scaledSketch n P a b s sk) c0 (crPh r) l0‖ then (1 : ℝ) else 0) +
          1 / 16 := by
        intro m hm_mem
        rw [E_bind]
        have hu := E_unifCapped_le (w := w) P (bitsFor P) hP.pos (bitsFor_le P) hwP
          (fun oc0 => E (W := BitVec w) (match oc0 with | none => ret none | some c0 => ret (some (m, c0)))
            (fun ot => if badT ot then (1 : ℝ) else 0))
          (fun _ => E_nonneg _ fun _ => by split_ifs <;> norm_num) (KaR3 n)
        refine hu.trans ?_
        have hnone_c : E (ret none : Prog (BitVec w) (Option (ℕ × ℕ))) (fun ot => if badT ot then (1 : ℝ) else 0) = 1 := by
          simp [E_ret, badT]
        rw [hnone_c, mul_one]
        have hqc : ((2 ^ bitsFor P - P : ℝ) / 2 ^ bitsFor P) ^ (KaR3 n) ≤ 1 / 16 := by
          have hle : (P : ℝ) ≤ 2 ^ bitsFor P := by exact_mod_cast bitsFor_le P
          have hge : (2 : ℝ) ^ bitsFor P ≤ 2 * (P : ℝ) := by exact_mod_cast bitsFor_ge P hP.pos
          have hnn : 0 ≤ (2 ^ bitsFor P - (P : ℝ)) / 2 ^ bitsFor P := div_nonneg (by linarith) (by positivity)
          have hhalf : (2 ^ bitsFor P - (P : ℝ)) / 2 ^ bitsFor P ≤ 1 / 2 := by
            rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
          exact (pow_le_pow_left₀ hnn hhalf _).trans hK16
        refine add_le_add ?_ hqc
        -- Rewrite `(∑ c0 ∈ range P, ...) / P` as `P⁻¹ * ∑ c0 : ZMod P, ...`
        rw [div_eq_inv_mul]; refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        let eP : ZMod P ≃ Fin P :=
          { toFun := fun x => ⟨x.val, ZMod.val_lt x⟩
            invFun := fun i => (i.val : ZMod P)
            left_inv := fun x => ZMod.natCast_zmod_val x
            right_inv := fun i => Fin.ext (ZMod.val_natCast_of_lt i.isLt) }
        rw [← Fin.sum_univ_eq_sum_range, ← Fintype.sum_equiv eP.symm _ _ (fun _ => rfl)]
        refine sum_le_sum fun c0 _ => ?_
        have hlt_c0 : c0.val < P := c0.isLt
        have hsym_c0 : eP.symm c0 = (c0.val : ZMod P) := rfl
        rw [hsym_c0]
        simp only [E_ret, badT, hm_mem, hlt_c0, true_and]
        by_cases hall : ∀ r ∈ range (RPhR3 P + 1),
            ‖bucketErr P (KClass n P j) m (scaledSketch n P a b s sk) (c0.val : ZMod P) (crPh r) l0‖ ≤ (19 / 20 * Bsj) / 20
        · rw [if_neg (not_not.mpr hall)]; split_ifs <;> norm_num
        · rw [if_pos hall]; push Not at hall; rw [if_pos hall]
      have havg_m : avg (primeSet (LmR3 n) (kmR3 n)) (fun m =>
            E (Prog.bind (unifCapped (w := w) P (bitsFor P) (KaR3 n)) fun oc0 =>
                match oc0 with | none => ret none | some c0 => ret (some (m, c0)))
              (fun ot => if badT ot then (1 : ℝ) else 0)) ≤ 1 / 4 + 1 / 16 := by
        refine (avg_le_avg' _ _ _ hper_m).trans ?_
        rw [avg_add', avg_const' _ hne_m]
        refine add_le_add ?_ le_rfl
        -- Apply `bucket_good_prob_ge` with `B' = (19 / 20) * Bsj` and `Etot = 3 * 2^(1e-7 n) * K_j * VsFun n s`!
        set Etot : ℝ := 3 * (2 : ℝ) ^ ((1 / 10000000 : ℝ) * (n : ℝ)) * (KClass n P j : ℝ) * VsFun n s
        have hcal_j : ((primeSet (LmR3 n) (kmR3 n)).card : ℝ)⁻¹ * Etot ≤
            (((19 / 20 : ℝ) * Bsj) / 20) ^ 2 / (4 * ((RPhR3 P + 1 : ℕ) : ℝ)) := by
          have hcard := card_primeSet (LmR3 n) (kmR3 n) (by omega) hkm_cond
          have hcard_half : (2 : ℝ) ^ (LmR3 n) / 2 ≤ ((primeSet (LmR3 n) (kmR3 n)).card : ℝ) := by
            have h1 : (2 : ℝ) ^ LmR3 n ≤ ((primeSet (LmR3 n) (kmR3 n)).card : ℝ) + 2 := by exact_mod_cast hcard
            have h4 : (4 : ℝ) ≤ (2 : ℝ) ^ LmR3 n := by
              have : 2 ^ 2 ≤ 2 ^ LmR3 n := Nat.pow_le_pow_right (by norm_num) hLm2; exact_mod_cast this
            linarith only [h1, h4]
          have hW_rat : (WBase n : ℝ) / ((2 : ℝ) ^ LmR3 n / 2) ≤ 4 * (2 : ℝ) ^ (-(2 / 10000000 : ℝ) * (n : ℝ)) := by
            unfold WBase LmR3
            rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast, ← Real.rpow_natCast,
              div_div_eq_mul_div, mul_comm _ (2 : ℝ), mul_div_assoc, ← Real.rpow_sub (by norm_num)]
            have h4 : (2 : ℝ) * (2 : ℝ) ^ (((4823794 * n / 10000000 : ℕ) : ℝ) - ((4823796 * n / 10000000 : ℕ) : ℝ)) ≤
                4 * (2 : ℝ) ^ (-(2 / 10000000 : ℝ) * (n : ℝ)) := by
              have hdm1 : 10000000 * ((4823794 * n / 10000000 : ℕ) : ℝ) + ((4823794 * n % 10000000 : ℕ) : ℝ) =
                  4823794 * (n : ℝ) := by exact_mod_cast Nat.div_add_mod (4823794 * n) 10000000
              have hdm2 : 10000000 * ((4823796 * n / 10000000 : ℕ) : ℝ) + ((4823796 * n % 10000000 : ℕ) : ℝ) =
                  4823796 * (n : ℝ) := by exact_mod_cast Nat.div_add_mod (4823796 * n) 10000000
              have hm1 : 0 ≤ ((4823794 * n % 10000000 : ℕ) : ℝ) := Nat.cast_nonneg _
              have hm2 : ((4823796 * n % 10000000 : ℕ) : ℝ) < 10000000 := by
                exact_mod_cast Nat.mod_lt (4823796 * n) (by norm_num : 0 < 10000000)
              have hexp : ((4823794 * n / 10000000 : ℕ) : ℝ) - ((4823796 * n / 10000000 : ℕ) : ℝ) ≤
                  -(2 / 10000000 : ℝ) * (n : ℝ) + 1 := by linarith only [hdm1, hdm2, hm1, hm2]
              have hpow := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hexp
              rw [Real.rpow_add (by norm_num), Real.rpow_one] at hpow
              linarith only [hpow]
            exact h4
          have hKj_le : (KClass n P j : ℝ) ≤ (WBase n : ℝ) * (2 : ℝ) ^ j := by
            unfold KClass; exact_mod_cast min_le_right P (WBase n * 2 ^ j)
          have hLHS : ((primeSet (LmR3 n) (kmR3 n)).card : ℝ)⁻¹ * Etot ≤
              12 * (2 : ℝ) ^ (-(1 / 10000000 : ℝ) * (n : ℝ)) * ((2 : ℝ) ^ j * VsFun n s) := by
            dsimp only [Etot]
            rw [← div_eq_inv_mul]
            calc (3 * (2 : ℝ) ^ ((1 / 10000000 : ℝ) * (n : ℝ)) * (KClass n P j : ℝ) * VsFun n s) /
                  ((primeSet (LmR3 n) (kmR3 n)).card : ℝ)
                ≤ (3 * (2 : ℝ) ^ ((1 / 10000000 : ℝ) * (n : ℝ)) * ((WBase n : ℝ) * (2 : ℝ) ^ j) * VsFun n s) /
                    ((2 : ℝ) ^ LmR3 n / 2) :=
                  div_le_div₀ (by positivity)
                    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hKj_le (by positivity)) hVs_pos.le)
                    (by positivity) hcard_half
              _ = 3 * (2 : ℝ) ^ ((1 / 10000000 : ℝ) * (n : ℝ)) * ((WBase n : ℝ) / ((2 : ℝ) ^ LmR3 n / 2)) *
                    ((2 : ℝ) ^ j * VsFun n s) := by ring
              _ ≤ 3 * (2 : ℝ) ^ ((1 / 10000000 : ℝ) * (n : ℝ)) * (4 * (2 : ℝ) ^ (-(2 / 10000000 : ℝ) * (n : ℝ))) *
                    ((2 : ℝ) ^ j * VsFun n s) :=
                  mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hW_rat (by positivity)) (by positivity)
              _ = 12 * ((2 : ℝ) ^ ((1 / 10000000 : ℝ) * (n : ℝ)) * (2 : ℝ) ^ (-(2 / 10000000 : ℝ) * (n : ℝ))) *
                    ((2 : ℝ) ^ j * VsFun n s) := by ring
              _ = 12 * (2 : ℝ) ^ (-(1 / 10000000 : ℝ) * (n : ℝ)) * ((2 : ℝ) ^ j * VsFun n s) := by
                  rw [← Real.rpow_add (by norm_num)]; congr 3; ring
          have hRHS : (19 / 1600 : ℝ) ^ 2 / (4 * ((n + 1 : ℕ) : ℝ) ^ 2 * ((n + 5 : ℕ) : ℝ)) * ((2 : ℝ) ^ j * VsFun n s) ≤
              (((19 / 20 : ℝ) * Bsj) / 20) ^ 2 / (4 * ((RPhR3 P + 1 : ℕ) : ℝ)) := by
            have hBsj_sq : (((19 / 20 : ℝ) * Bsj) / 20) ^ 2 =
                (19 / 1600 : ℝ) ^ 2 / ((n + 1 : ℕ) : ℝ) ^ 2 * ((2 : ℝ) ^ j * VsFun n s) := by
              dsimp only [Bsj]; rw [show 19 / 20 * (Real.sqrt ((2 : ℝ) ^ j * VsFun n s) / (4 * ((n + 1 : ℕ) : ℝ))) / 20 =
                (19 / 1600 : ℝ) * Real.sqrt ((2 : ℝ) ^ j * VsFun n s) / ((n + 1 : ℕ) : ℝ) by ring,
                div_pow, mul_pow, Real.sq_sqrt (by positivity)]; ring
            rw [hBsj_sq, show (19 / 1600 : ℝ) ^ 2 / ((n + 1 : ℕ) : ℝ) ^ 2 * ((2 : ℝ) ^ j * VsFun n s) /
                (4 * ((RPhR3 P + 1 : ℕ) : ℝ)) =
                (19 / 1600 : ℝ) ^ 2 / (4 * ((n + 1 : ℕ) : ℝ) ^ 2 * ((RPhR3 P + 1 : ℕ) : ℝ)) * ((2 : ℝ) ^ j * VsFun n s) by ring]
            refine mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left (by positivity) (by positivity) ?_) (by positivity)
            have hRle : ((RPhR3 P + 1 : ℕ) : ℝ) ≤ ((n + 5 : ℕ) : ℝ) := by exact_mod_cast hRPh_le
            exact mul_le_mul_of_nonneg_left hRle (by positivity)
          exact hLHS.trans ((mul_le_mul_of_nonneg_right hcal_ineq (by positivity)).trans hRHS)
        exact bucket_good_prob_ge hKjP hPLm hne_m (scaledSketch n P a b s sk) crPh hl0K
          (by positivity : 0 < (19 / 20 : ℝ) * Bsj) (henergy j (mem_Icc.mpr ⟨hj1, hjD⟩) s hs) hcal_j
      linarith only [havg_m, hqm_le]
    -- Apply `E_iidDraws_all_fail` with `q = 1 / 2`!
    have hmono : E (iidDraws (w := w) (TRecR3 n) (drawBucketTrial n P))
        (fun trials => if l0 ∈ hsRecoverClass n P j a b skAll trials then (0 : ℝ) else 1) ≤
        E (iidDraws (w := w) (TRecR3 n) (drawBucketTrial n P))
          (fun trials => if ∀ ot ∈ trials, badT ot then (1 : ℝ) else 0) := by
      refine E_mono _ fun trials => ?_
      by_cases hall : ∀ ot ∈ trials, badT ot
      · rw [if_pos hall]; split_ifs <;> norm_num
      · rw [if_neg hall]; push Not at hall; rw [if_pos (hrec_of_good trials hall)]
    exact hmono.trans (E_iidDraws_all_fail (TRecR3 n) (drawBucketTrial n P) badT (by norm_num) hbad1)
  calc _ ≤ E (iidDraws (w := w) (TRecR3 n) (drawBucketTrial n P))
          (fun trials => ∑ l ∈ Heavy, if l ∈ hsRecoverClass n P (cls (((a * l + b : ℕ) : ZMod P))) a b skAll trials then (0 : ℝ) else 1) :=
        E_mono _ hpt_union
    _ = ∑ l ∈ Heavy, E (iidDraws (w := w) (TRecR3 n) (drawBucketTrial n P))
          (fun trials => if l ∈ hsRecoverClass n P (cls (((a * l + b : ℕ) : ZMod P))) a b skAll trials then (0 : ℝ) else 1) :=
        E_sum Heavy _ _
    _ ≤ ∑ _l ∈ Heavy, (1 / 2 : ℝ) ^ (TRecR3 n) := sum_le_sum hper_l0
    _ = (Heavy.card : ℝ) * (1 / 2 : ℝ) ^ (TRecR3 n) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ (P : ℝ) * (1 / 2 : ℝ) ^ (TRecR3 n) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        have : Heavy.card ≤ P := (card_filter_le _ _).trans (by rw [card_range])
        exact_mod_cast this

/-! ## 5. Master Single-Target Error Theorem `hsEstProg_err` & `hsEst_small` -/

open Classical in
/-- **Master Pillar A Error Theorem (`hsEstProg_err`)**:
Eventually in `n`, for every prime `P ∈ primeSet (L0R3 n) (k0R3 n)`, every word size `w ≥ 4 * n`,
and every `(wt, t)`, `hsEstProg` outputs `some (φ, z)` within `1 / 4` of `VcQ P (Qmod n) wt t φ`
with failure probability at most `U_hs n = 2^{-1e-8 n}`! -/
theorem hsEstProg_err :
    ∀ᶠ n : ℕ in atTop,
      ∀ (w P t : ℕ) [NeZero P], P.Prime →
        2 ^ L0R3 n < P → P ≤ 2 ^ (L0R3 n + k0R3 n) →
        4 * n ≤ w →
        ∀ (wt : Fin n → ℕ),
          E (hsEstProg (w := w) P t wt)
            (fun o => o.elim (1 : ℝ) (fun r =>
              if ‖r.2 - VcQ P (Qmod n) (fun i => (wt i : ℤ)) (t : ℤ) r.1‖ < 1 / 4 then 0 else 1)) ≤
            U_hs n := by
  -- Pre-bundle final 5-term exponential domination `≤ U_hs n = 2^(-1e-8 n)`
  have h5dom : ∀ᶠ n : ℕ in atTop,
      1000 ≤ n ∧
      64 * n ^ 2 ≤ 2 ^ F_hs n ∧
      2 * ((1 / 2 : ℝ) ^ (KaR3 n)) +
      64 * ((n : ℝ) + 1) ^ 3 * (2 : ℝ) ^ (-(2 / 1000000 : ℝ) * (n : ℝ)) +
      ((n : ℝ) + 1) * (2 : ℝ) ^ n * (4 * Real.exp (-((n : ℝ) ^ 18) / 128)) +
      ((n : ℝ) + 1) ^ 2 * (2 : ℝ) ^ (-(1 / 10000000 : ℝ) * (n : ℝ)) +
      (2 : ℝ) ^ n * (1 / 2 : ℝ) ^ (TRecR3 n) ≤ U_hs n := by
    have ht : Tendsto (fun n : ℕ => ((n : ℝ) + 1) ^ 3 / (2 : ℝ) ^ ((5 / 100000000 : ℝ) * (n : ℝ))) atTop (𝓝 0) := by
      have hr : (1 : ℝ) < (2 : ℝ) ^ (5 / 100000000 : ℝ) := Real.one_lt_rpow (by norm_num) (by norm_num)
      have hpow := tendsto_pow_const_div_const_pow_of_one_lt 3 hr
      refine squeeze_zero' (Eventually.of_forall fun _ => by positivity) ?_ (by simpa using hpow.const_mul 8)
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
      have hnum : ((n : ℝ) + 1) ^ 3 ≤ 8 * (n : ℝ) ^ 3 := by
        have := pow_le_pow_left₀ (by positivity) (show (n : ℝ) + 1 ≤ 2 * (n : ℝ) by linarith only [hn1]) 3
        linarith only [this, show (2 * (n : ℝ)) ^ 3 = 8 * (n : ℝ) ^ 3 by ring]
      have hden : ((2 : ℝ) ^ (5 / 100000000 : ℝ)) ^ n = (2 : ℝ) ^ ((5 / 100000000 : ℝ) * (n : ℝ)) := by
        rw [← Real.rpow_natCast ((2 : ℝ) ^ _), ← Real.rpow_mul (by norm_num)]
      rw [← hden]; calc _ ≤ 8 * (n : ℝ) ^ 3 / _ := div_le_div_of_nonneg_right hnum (by positivity)
        _ = 8 * ((n : ℝ) ^ 3 / _) := by ring
    filter_upwards [eventually_ge_atTop 1000, (tendsto_order.mp ht).2 (1 / 1000) (by norm_num)] with n hn hlt
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
    have h1n : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith only [hn1]
    have hpoly : 1000 * ((n : ℝ) + 1) ^ 3 ≤ (2 : ℝ) ^ ((5 / 100000000 : ℝ) * (n : ℝ)) := by
      have h1 := (div_lt_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ ((5 / 100000000 : ℝ) * (n : ℝ)))).mp hlt
      linarith only [h1]
    have h64 : 64 * n ^ 2 ≤ 2 ^ F_hs n := by
      have h1 : (64 : ℝ) * (n : ℝ) ^ 2 ≤ 1000 * ((n : ℝ) + 1) ^ 3 := by nlinarith only [hn1]
      have h2 : (2 : ℝ) ^ ((5 / 100000000 : ℝ) * (n : ℝ)) ≤ (2 : ℝ) ^ F_hs n := by
        rw [← Real.rpow_natCast]
        refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
        have hF : (n : ℝ) ≤ F_hs n := by exact_mod_cast (show n ≤ F_hs n by unfold F_hs; omega)
        linarith only [hF, hn1]
      exact_mod_cast h1.trans (hpoly.trans h2)
    refine ⟨hn, h64, ?_⟩
    -- Direct clean bound for each of the 5 error terms (each `≤ (1 / 5) * U_hs n`):
    have ht1 : 2 * (1 / 2 : ℝ) ^ (KaR3 n) ≤ (1 / 5 : ℝ) * U_hs n := by
      rw [one_div_pow, mul_one_div, ← Real.rpow_natCast (2 : ℝ)]
      unfold U_hs
      rw [show (1 / 5 : ℝ) * (2 : ℝ) ^ (-(1 / 100000000 : ℝ) * (n : ℝ)) =
        (2 : ℝ) ^ (-(1 / 100000000 : ℝ) * (n : ℝ)) / 5 by ring,
        div_le_div_iff₀ (by positivity) (by norm_num)]
      calc 2 * 5 ≤ (2 : ℝ) ^ (4 : ℝ) := by norm_num
        _ = (2 : ℝ) ^ (-(1 / 100000000 : ℝ) * (n : ℝ)) * (2 : ℝ) ^ ((1 / 100000000 : ℝ) * (n : ℝ) + 4) := by
            rw [← Real.rpow_add (by norm_num)]; congr 1; ring
        _ ≤ (2 : ℝ) ^ (-(1 / 100000000 : ℝ) * (n : ℝ)) * (2 : ℝ) ^ (KaR3 n : ℝ) := by
            refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_) (by positivity)
            have hK : (n : ℝ) + 4 ≤ (KaR3 n : ℝ) := by exact_mod_cast (show n + 4 ≤ KaR3 n by unfold KaR3; nlinarith)
            linarith only [hK, hn1]
    have ht2 : 64 * ((n : ℝ) + 1) ^ 3 * (2 : ℝ) ^ (-(2 / 1000000 : ℝ) * (n : ℝ)) ≤ (1 / 5 : ℝ) * U_hs n := by
      have h64_le : 5 * (64 * ((n : ℝ) + 1) ^ 3) ≤ (2 : ℝ) ^ ((5 / 100000000 : ℝ) * (n : ℝ)) := by
        linarith only [hpoly, show (0 : ℝ) ≤ ((n : ℝ) + 1) ^ 3 by positivity]
      have h1 : 5 * (64 * ((n : ℝ) + 1) ^ 3 * (2 : ℝ) ^ (-(2 / 1000000 : ℝ) * (n : ℝ))) ≤ U_hs n := by
        calc _ = (5 * (64 * ((n : ℝ) + 1) ^ 3)) * (2 : ℝ) ^ (-(2 / 1000000 : ℝ) * (n : ℝ)) := by ring
          _ ≤ (2 : ℝ) ^ ((5 / 100000000 : ℝ) * (n : ℝ)) * (2 : ℝ) ^ (-(2 / 1000000 : ℝ) * (n : ℝ)) :=
              mul_le_mul_of_nonneg_right h64_le (by positivity)
          _ = (2 : ℝ) ^ (((5 / 100000000 : ℝ) * (n : ℝ)) + (-(2 / 1000000 : ℝ) * (n : ℝ))) := (Real.rpow_add (by norm_num) _ _).symm
          _ ≤ U_hs n := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only [hn1])
      linarith only [h1]
    have ht3 : ((n : ℝ) + 1) * (2 : ℝ) ^ n * (4 * Real.exp (-((n : ℝ) ^ 18) / 128)) ≤ (1 / 5 : ℝ) * U_hs n := by
      have hexp_le : Real.exp (-((n : ℝ) ^ 18) / 128) ≤ (2 : ℝ) ^ (-(2 * (n : ℝ))) := by
        rw [Real.rpow_def_of_pos (by norm_num)]
        refine Real.exp_le_exp.mpr ?_
        have hlog2 : Real.log 2 ≤ 1 := by
          have := Real.log_lt_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num) (by norm_num); linarith only [this]
        have hn18 : 256 * (n : ℝ) ≤ (n : ℝ) ^ 18 := by
          have hn1000 : (1000 : ℝ) ≤ n := by exact_mod_cast hn
          have h2 : (n : ℝ) ^ 2 ≤ (n : ℝ) ^ 18 := pow_le_pow_right₀ hn1 (by norm_num)
          nlinarith only [hn1000, h2]
        nlinarith only [hlog2, hn18, hn1]
      have h20 : 5 * (4 * ((n : ℝ) + 1)) ≤ (2 : ℝ) ^ ((5 / 100000000 : ℝ) * (n : ℝ)) := by
        have h13 : (n : ℝ) + 1 ≤ ((n : ℝ) + 1) ^ 3 := le_self_pow₀ h1n (by norm_num)
        linarith only [hpoly, h13]
      have h1 : 5 * (((n : ℝ) + 1) * (2 : ℝ) ^ n * (4 * Real.exp (-((n : ℝ) ^ 18) / 128))) ≤ U_hs n := by
        calc _ ≤ (5 * (4 * ((n : ℝ) + 1))) * ((2 : ℝ) ^ (n : ℝ) * (2 : ℝ) ^ (-(2 * (n : ℝ)))) := by
              rw [Real.rpow_natCast]
              have := mul_le_mul_of_nonneg_left hexp_le (by positivity : (0 : ℝ) ≤ 5 * (4 * ((n : ℝ) + 1) * (2 : ℝ) ^ n))
              linarith only [this, show 5 * (((n : ℝ) + 1) * (2 : ℝ) ^ n * (4 * Real.exp (-((n : ℝ) ^ 18) / 128))) =
                5 * (4 * ((n : ℝ) + 1) * (2 : ℝ) ^ n) * Real.exp (-((n : ℝ) ^ 18) / 128) by ring,
                show 5 * (4 * ((n : ℝ) + 1) * (2 : ℝ) ^ n) * (2 : ℝ) ^ (-(2 * (n : ℝ))) =
                (5 * (4 * ((n : ℝ) + 1))) * ((2 : ℝ) ^ n * (2 : ℝ) ^ (-(2 * (n : ℝ)))) by ring]
          _ ≤ (2 : ℝ) ^ ((5 / 100000000 : ℝ) * (n : ℝ)) * (2 : ℝ) ^ (-(n : ℝ)) := by
              rw [← Real.rpow_add (by norm_num), show (n : ℝ) + -(2 * (n : ℝ)) = -(n : ℝ) by ring]
              exact mul_le_mul_of_nonneg_right h20 (by positivity)
          _ = (2 : ℝ) ^ ((5 / 100000000 : ℝ) * (n : ℝ) + -(n : ℝ)) := (Real.rpow_add (by norm_num) _ _).symm
          _ ≤ U_hs n := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only [hn1])
      linarith only [h1]
    have ht4 : ((n : ℝ) + 1) ^ 2 * (2 : ℝ) ^ (-(1 / 10000000 : ℝ) * (n : ℝ)) ≤ (1 / 5 : ℝ) * U_hs n := by
      have h52 : 5 * ((n : ℝ) + 1) ^ 2 ≤ (2 : ℝ) ^ ((5 / 100000000 : ℝ) * (n : ℝ)) := by
        have h23 : ((n : ℝ) + 1) ^ 2 ≤ ((n : ℝ) + 1) ^ 3 := pow_le_pow_right₀ h1n (by norm_num)
        linarith only [hpoly, h23, show (0 : ℝ) ≤ ((n : ℝ) + 1) ^ 2 by positivity]
      have h1 : 5 * (((n : ℝ) + 1) ^ 2 * (2 : ℝ) ^ (-(1 / 10000000 : ℝ) * (n : ℝ))) ≤ U_hs n := by
        calc _ = (5 * ((n : ℝ) + 1) ^ 2) * (2 : ℝ) ^ (-(1 / 10000000 : ℝ) * (n : ℝ)) := by ring
          _ ≤ (2 : ℝ) ^ ((5 / 100000000 : ℝ) * (n : ℝ)) * (2 : ℝ) ^ (-(1 / 10000000 : ℝ) * (n : ℝ)) :=
              mul_le_mul_of_nonneg_right h52 (by positivity)
          _ = (2 : ℝ) ^ ((5 / 100000000 : ℝ) * (n : ℝ) + -(1 / 10000000 : ℝ) * (n : ℝ)) := (Real.rpow_add (by norm_num) _ _).symm
          _ ≤ U_hs n := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only [hn1])
      linarith only [h1]
    have ht5 : (2 : ℝ) ^ n * (1 / 2 : ℝ) ^ (TRecR3 n) ≤ (1 / 5 : ℝ) * U_hs n := by
      rw [one_div_pow, mul_one_div, ← Real.rpow_natCast (2 : ℝ), ← Real.rpow_natCast (2 : ℝ),
        ← Real.rpow_sub (by norm_num)]
      have h5 : (5 : ℝ) ≤ (2 : ℝ) ^ (n : ℝ) := by
        have h5n : (5 : ℝ) ≤ (2 : ℝ) ^ (3 : ℝ) := by norm_num
        exact h5n.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by exact_mod_cast (show 3 ≤ n by omega)))
      have h1 : 5 * (2 : ℝ) ^ ((n : ℝ) - (TRecR3 n : ℝ)) ≤ U_hs n := by
        calc _ ≤ (2 : ℝ) ^ (n : ℝ) * (2 : ℝ) ^ ((n : ℝ) - (TRecR3 n : ℝ)) :=
              mul_le_mul_of_nonneg_right h5 (by positivity)
          _ = (2 : ℝ) ^ ((n : ℝ) + ((n : ℝ) - (TRecR3 n : ℝ))) := (Real.rpow_add (by norm_num) _ _).symm
          _ ≤ U_hs n := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by
              unfold TRecR3; push_cast; linarith only [hn1])
      linarith only [h1]
    linarith only [ht1, ht2, ht3, ht4, ht5]
  filter_upwards [h5dom, vFun_bounds_eventually, class_var_eventually, classIdx_fNormF_spec, DClass_le_beta_eventually,
    hsSketch_per_sk_eventually, hsEstEval_err_eventually, hsRecover_miss_eventually] with
    n ⟨hn, h64, hsum_U⟩ ⟨hvLo, _⟩ hvar_ev hcls_spec hDbeta hsk_ev heval_ev hrec_ev
  intro w P t _ hP hPlo hPhi hw4n wt
  have hP2 : 2 ≤ P := hP.two_le
  have hP_pos : 0 < P := hP.pos
  have hW : 0 < wJ_tot (F_hs n) n := (wJ_tv_le (by omega) h64).1
  have hlog_le : Nat.log2 n ≤ n / 20 := by
    by_contra hgt; push Not at hgt
    have hpow : 2 ^ (n / 20) ≤ n :=
      (Nat.pow_le_pow_right (by norm_num) (by omega)).trans (Nat.log2_self_le (by omega))
    have hlin : ∀ m' : ℕ, 10 ≤ m' → 25 * m' < 2 ^ m' := by
      intro m' hm'; induction m', hm' using Nat.le_induction with
      | base => norm_num | succ k hk ih => rw [pow_succ]; omega
    have hbig := hlin (n / 20) (by omega); omega
  -- Word-size checks (`4 * n ≤ w`)
  have hwPhi : 4 * (Nat.log2 n + 1) ≤ w := by omega
  have hwLm : LmR3 n + kmR3 n ≤ w := by unfold LmR3 kmR3; omega
  have hwP : bitsFor P ≤ w := by
    have h1 : P - 1 < 2 ^ (L0R3 n + k0R3 n) := by omega
    have hlg : Nat.log2 (P - 1) < L0R3 n + k0R3 n := by
      by_cases h0 : P - 1 = 0
      · rw [h0]; simp; unfold L0R3; omega
      · exact (Nat.log2_lt h0).mpr h1
    unfold bitsFor; unfold L0R3 k0R3 at hlg; omega
  have hwPm1 : bitsFor (P - 1) ≤ w := by
    have h1 : P - 1 - 1 < 2 ^ (L0R3 n + k0R3 n) := by omega
    have hlg : Nat.log2 (P - 1 - 1) < L0R3 n + k0R3 n := by
      by_cases h0 : P - 1 - 1 = 0
      · rw [h0]; simp; unfold L0R3; omega
      · exact (Nat.log2_lt h0).mpr h1
    unfold bitsFor; unfold L0R3 k0R3 at hlg; omega
  have hwPick : ∀ c, c ≤ n → bitsFor c ≤ w := fun c hc => by
    have h1 : bitsFor c ≤ c + 1 := by
      unfold bitsFor
      by_cases hc1 : c - 1 = 0
      · rw [hc1]; simp
      · have hlt : (c - 1).log2 < c := (Nat.log2_lt hc1).mpr (lt_of_lt_of_le (by omega : c - 1 < c)
          (Nat.lt_two_pow_self.le))
        omega
    omega
  have hwWJ : bitsFor (wJ_tot (F_hs n) n) ≤ w := by
    have hwtot_le : wJ_tot (F_hs n) n ≤ 2 ^ F_hs n := by
      have h1 : (wJ_tot (F_hs n) n : ℝ) ≤ (2 : ℝ) ^ F_hs n * ∑ i ∈ Icc 1 n, |rSeq (αR3 / 4) i| := by
        unfold wJ_tot; rw [Nat.cast_sum, mul_sum]
        exact sum_le_sum fun j hj => by linarith only [(wJ_err (F_hs n) j (mem_Icc.mp hj).1).1]
      have hsum_le : ∑ i ∈ Icc 1 n, |rSeq (αR3 / 4) i| ≤ 1 := by
        have h2 := LcFun_le_one n
        unfold LcFun rHs at h2
        have he : 1 + epsR n ≤ 2 := by linarith [epsR_le_half n]
        have hIcc : ∑ i ∈ Icc 1 n, |rSeq (αR3 / 4) i| = ∑ j ∈ range n, |rSeq (αR3 / 4) (j + 1)| := by
          clear * -; induction n with
          | zero => simp
          | succ m ih =>
            rw [sum_range_succ, ← ih]
            have h1 : Icc 1 (m + 1) = insert (m + 1) (Icc 1 m) := by ext x; simp only [mem_Icc, mem_insert]; omega
            rw [h1, sum_insert (by simp), add_comm]
        rw [hIcc]
        have hnn : 0 ≤ ∑ j ∈ range n, |rSeq (αR3 / 4) (j + 1)| := sum_nonneg fun _ _ => abs_nonneg _
        have hepos : 0 < 1 + epsR n := by linarith [epsR_pos n]
        have hmul := (div_le_iff₀ hepos).mp (show 2 * (∑ j ∈ range n, |rSeq (αR3 / 4) (j + 1)|) / (1 + epsR n) ≤ 1 by
          linarith only [h2, show 2 / (1 + epsR n) * ∑ j ∈ range n, |rSeq (αR3 / 4) (j + 1)| =
            2 * (∑ j ∈ range n, |rSeq (αR3 / 4) (j + 1)|) / (1 + epsR n) by ring])
        linarith only [hmul, he, hnn]
      have hle2F : (wJ_tot (F_hs n) n : ℝ) ≤ (2 : ℝ) ^ F_hs n := h1.trans (mul_le_of_le_one_right (by positivity) hsum_le)
      exact_mod_cast hle2F
    have hlt : wJ_tot (F_hs n) n - 1 < 2 ^ F_hs n := by omega
    have hlg : (wJ_tot (F_hs n) n - 1).log2 < F_hs n := by
      by_cases h0 : wJ_tot (F_hs n) n - 1 = 0
      · rw [h0]; simp; unfold F_hs; omega
      · exact (Nat.log2_lt h0).mpr hlt
    unfold bitsFor F_hs at hlg ⊢; omega
  have hP_le_2n : (P : ℝ) ≤ (2 : ℝ) ^ n := by
    have : P ≤ 2 ^ n := hPhi.trans (Nat.pow_le_pow_right (by norm_num) (by unfold L0R3 k0R3; omega))
    exact_mod_cast this
  have hD_le_n : DClass n P ≤ n := by
    have hP2 : P ≤ 2 ^ (L0R3 n + 2 * (Nat.log2 n + 4)) :=
      hPhi.trans (Nat.pow_le_pow_right (by norm_num) (by unfold k0R3; omega))
    have h1 := hDbeta P hP2
    have hβ1 : βR3 ≤ 1 := by unfold βR3; norm_num
    have h2 : (DClass n P : ℝ) ≤ (n : ℝ) := h1.trans (by nlinarith only [hβ1, Nat.cast_nonneg (α := ℝ) n])
    exact_mod_cast h2
  -- Define the 3 clean bad events on `(φ, skAll, a0, b)`!
  set D := DClass n P
  let cls : (Fin n → ZMod (Qmod n)) → ZMod P → ℕ := fun φ k =>
    classIdx D (ZpowF (F_hs n) n) (fNormF n (F_hs n) (F_hs n) P wt k.val φ, 0)
  let badVar (φ : Fin n → ZMod (Qmod n)) (a0 b : ℕ) : Prop :=
    1 / 8 ≤ ‖(∑ j ∈ range (D + 1), progAvg P (KClass n P j)
      (fun k => if cls φ k = j then Jval n P (fun i => (wt i : ℤ)) (t : ℤ) k.val φ else 0)
      ((a0 + 1 : ℕ) : ZMod P) (b : ZMod P)) - VcQ P (Qmod n) (fun i => (wt i : ℤ)) (t : ℤ) φ‖
  let badHoef (φ : Fin n → ZMod (Qmod n)) (skAll : List (ℕ × List (ℕ × ℕ × ℕ))) : Prop :=
    ∃ s ∈ range (sMaxR3 n + 1), ∃ k ∈ range P,
      (n : ℝ) ^ (-6 : ℤ) * Real.sqrt (VsFun n s) <
        ‖scaledSketchK n P s (skAll.getD s (0, [])).2 k - (HsVal n P (fun i => (wt i : ℤ)) k φ s : ℂ)‖
  let badEn (φ : Fin n → ZMod (Qmod n)) (skAll : List (ℕ × List (ℕ × ℕ × ℕ))) (a0 b : ℕ) : Prop :=
    ∃ j ∈ Icc 1 D, ∃ s ∈ range (sMaxR3 n + 1),
      3 * (2 : ℝ) ^ ((1 / 10000000 : ℝ) * (n : ℝ)) * (KClass n P j : ℝ) * VsFun n s <
        ∑ l ∈ range (KClass n P j), ‖scaledSketch n P (a0 + 1) b s (skAll.getD s (0, [])).2 l‖ ^ 2
  -- Helper: rejection failure probability `≤ (1 / 2)^(KaR3 n)` for `unifCapped c (bitsFor c) (KaR3 n)`
  have hrej_le : ∀ c : ℕ, 1 ≤ c → ((2 ^ bitsFor c - c : ℝ) / 2 ^ bitsFor c) ^ (KaR3 n) ≤ (1 / 2 : ℝ) ^ (KaR3 n) := by
    intro c hc
    have hle : (c : ℝ) ≤ 2 ^ bitsFor c := by exact_mod_cast bitsFor_le c
    have hge : (2 : ℝ) ^ bitsFor c ≤ 2 * (c : ℝ) := by exact_mod_cast bitsFor_ge c hc
    have hnn : 0 ≤ (2 ^ bitsFor c - (c : ℝ)) / 2 ^ bitsFor c := div_nonneg (by linarith) (by positivity)
    have hhalf : (2 ^ bitsFor c - (c : ℝ)) / 2 ^ bitsFor c ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    exact pow_le_pow_left₀ hnn hhalf _
  -- Step 1: Bound the inner `trials` expectation for any `(φ, skAll, a0, b)` using `hsEstEval_err_eventually` + `hsRecover_miss_eventually`!
  have hinner_trials : ∀ (φ : Fin n → ZMod (Qmod n)) (skAll : List (ℕ × List (ℕ × ℕ × ℕ))),
      skAll.length = sMaxR3 n + 1 →
      (∀ s ≤ sMaxR3 n, (skAll.getD s (0, [])).1 = s ∧ (skAll.getD s (0, [])).2.length = RsNat n s) →
      ∀ (a0 b : ℕ),
        E (iidDraws (w := w) (TRecR3 n) (drawBucketTrial n P))
          (fun trials =>
            if ‖((2 : ℝ) ^ n : ℂ) * toC (n + 20) (hsEstEval P t wt φ (a0 + 1) b skAll trials) -
              VcQ P (Qmod n) (fun i => (wt i : ℤ)) (t : ℤ) φ‖ < 1 / 4 then (0 : ℝ) else 1) ≤
        (if badVar φ a0 b then (1 : ℝ) else 0) +
        (if badHoef φ skAll then (1 : ℝ) else 0) +
        (if badEn φ skAll a0 b then (1 : ℝ) else 0) +
        (2 : ℝ) ^ n * (1 / 2 : ℝ) ^ (TRecR3 n) := by
    intro φ skAll hsk_len hsk_props a0 b
    have hbh0 : (0 : ℝ) ≤ if badHoef φ skAll then 1 else 0 := by split_ifs <;> norm_num
    have hbe0 : (0 : ℝ) ≤ if badEn φ skAll a0 b then 1 else 0 := by split_ifs <;> norm_num
    have hle1 : E (iidDraws (w := w) (TRecR3 n) (drawBucketTrial n P))
        (fun trials => if ‖((2 : ℝ) ^ n : ℂ) * toC (n + 20) (hsEstEval P t wt φ (a0 + 1) b skAll trials) -
            VcQ P (Qmod n) (fun i => (wt i : ℤ)) (t : ℤ) φ‖ < 1 / 4 then (0 : ℝ) else 1) ≤ 1 :=
      (E_mono _ fun _ => by split_ifs <;> norm_num).trans (le_of_eq (E_const _ 1))
    by_cases hbv : badVar φ a0 b
    · rw [if_pos hbv]
      linarith only [hle1, hbh0, hbe0, show (0 : ℝ) ≤ (2 : ℝ) ^ n * (1 / 2 : ℝ) ^ (TRecR3 n) by positivity]
    by_cases hbh : badHoef φ skAll
    · rw [if_neg hbv, if_pos hbh]
      linarith only [hle1, hbe0, show (0 : ℝ) ≤ (2 : ℝ) ^ n * (1 / 2 : ℝ) ^ (TRecR3 n) by positivity]
    by_cases hbe : badEn φ skAll a0 b
    · rw [if_neg hbv, if_neg hbh, if_pos hbe]
      linarith only [hle1, show (0 : ℝ) ≤ (2 : ℝ) ^ n * (1 / 2 : ℝ) ^ (TRecR3 n) by positivity]
    rw [if_neg hbv, if_neg hbh, if_neg hbe, zero_add, zero_add, zero_add]
    have hgood_hoef : ∀ s ≤ sMaxR3 n, ∀ k < P,
        ‖scaledSketchK n P s (skAll.getD s (0, [])).2 k - (HsVal n P (fun i => (wt i : ℤ)) k φ s : ℂ)‖ ≤
          (n : ℝ) ^ (-6 : ℤ) * Real.sqrt (VsFun n s) := by
      intro s hs k hk; by_contra hgt; push Not at hgt
      exact hbh ⟨s, mem_range.mpr (by omega), k, mem_range.mpr hk, hgt⟩
    have hgood_en : ∀ j ∈ Icc 1 D, ∀ s ≤ sMaxR3 n,
        ∑ l ∈ range (KClass n P j), ‖scaledSketch n P (a0 + 1) b s (skAll.getD s (0, [])).2 l‖ ^ 2 ≤
          3 * (2 : ℝ) ^ ((1 / 10000000 : ℝ) * (n : ℝ)) * (KClass n P j : ℝ) * VsFun n s := by
      intro j hj s hs; by_contra hgt; push Not at hgt
      exact hbe ⟨j, hj, s, mem_range.mpr (by omega), hgt⟩
    have hgood_var : ‖(∑ j ∈ range (D + 1), progAvg P (KClass n P j)
        (fun k => if cls φ k = j then Jval n P (fun i => (wt i : ℤ)) (t : ℤ) k.val φ else 0)
        ((a0 + 1 : ℕ) : ZMod P) (b : ZMod P)) - VcQ P (Qmod n) (fun i => (wt i : ℤ)) (t : ℤ) φ‖ < 1 / 8 :=
      lt_of_not_ge hbv
    have hrec_bound := hrec_ev w P hP hPlo hPhi hwLm hwP wt φ (a0 + 1) b skAll hsk_props hsk_len hgood_hoef hgood_en
    have hmono_tr : E (iidDraws (w := w) (TRecR3 n) (drawBucketTrial n P))
        (fun trials => if ‖((2 : ℝ) ^ n : ℂ) * toC (n + 20) (hsEstEval P t wt φ (a0 + 1) b skAll trials) -
            VcQ P (Qmod n) (fun i => (wt i : ℤ)) (t : ℤ) φ‖ < 1 / 4 then (0 : ℝ) else 1) ≤
        E (iidDraws (w := w) (TRecR3 n) (drawBucketTrial n P))
          (fun trials => if ∀ j ∈ Icc 1 D, ∀ l < KClass n P j,
              cls φ (((((a0 + 1) * l + b : ℕ) : ZMod P))) = j → l ∈ hsRecoverClass n P j (a0 + 1) b skAll trials
            then (0 : ℝ) else 1) := by
      refine E_mono _ fun trials => ?_
      by_cases hall : ∀ j ∈ Icc 1 D, ∀ l < KClass n P j,
          cls φ (((((a0 + 1) * l + b : ℕ) : ZMod P))) = j → l ∈ hsRecoverClass n P j (a0 + 1) b skAll trials
      · rw [if_pos hall]
        have hev := heval_ev P t hP hPlo hPhi wt φ (a0 + 1) b skAll trials hall
        have htri := norm_add_le
          (((2 : ℝ) ^ n : ℂ) * toC (n + 20) (hsEstEval P t wt φ (a0 + 1) b skAll trials) -
            ∑ j ∈ range (D + 1), progAvg P (KClass n P j)
              (fun k => if cls φ k = j then Jval n P (fun i => (wt i : ℤ)) (t : ℤ) k.val φ else 0)
              ((a0 + 1 : ℕ) : ZMod P) (b : ZMod P))
          ((∑ j ∈ range (D + 1), progAvg P (KClass n P j)
              (fun k => if cls φ k = j then Jval n P (fun i => (wt i : ℤ)) (t : ℤ) k.val φ else 0)
              ((a0 + 1 : ℕ) : ZMod P) (b : ZMod P)) - VcQ P (Qmod n) (fun i => (wt i : ℤ)) (t : ℤ) φ)
        rw [sub_add_sub_cancel] at htri
        rw [if_pos (by linarith only [htri, hev, hgood_var])]
      · rw [if_neg hall]; split_ifs <;> norm_num
    have hrec_eq : E (iidDraws (w := w) (TRecR3 n) (drawBucketTrial n P))
        (fun trials => if ∀ j ∈ Icc 1 D, ∀ l < KClass n P j,
            cls φ (((((a0 + 1) * l + b : ℕ) : ZMod P))) = j → l ∈ hsRecoverClass n P j (a0 + 1) b skAll trials
          then (0 : ℝ) else 1) ≤ (P : ℝ) * (1 / 2 : ℝ) ^ (TRecR3 n) := by
      convert hrec_bound using 2
      funext trials; split_ifs <;> rfl
    exact hmono_tr.trans (hrec_eq.trans (mul_le_mul_of_nonneg_right hP_le_2n (by positivity)))
  -- Step 2: Unfold `hsEstProg` and separate the 5 expectations cleanly!
  unfold hsEstProg
  rw [E_bind]
  -- Bound `E (hsSketchProg ...)` using `allQ_seqL_iid` + `hinner_trials` + `E_unifCapped_le`!
  have hstep_φ : ∀ φ : Fin n → ZMod (Qmod n),
      E (Prog.bind (hsSketchProg (w := w) P wt φ) fun skAll =>
        Prog.bind (unifCapped (P - 1) (bitsFor (P - 1)) (KaR3 n)) fun oa0 =>
          match oa0 with
          | none => ret none
          | some a0 =>
            Prog.bind (unifCapped P (bitsFor P) (KaR3 n)) fun ob =>
              match ob with
              | none => ret none
              | some b =>
                Prog.bind (iidDraws (TRecR3 n) (drawBucketTrial n P)) fun trials =>
                  ret (some (φ, ((2 : ℝ) ^ n : ℂ) * toC (n + 20) (hsEstEval P t wt φ (a0 + 1) b skAll trials))))
        (fun o => o.elim (1 : ℝ) (fun r =>
          if ‖r.2 - VcQ P (Qmod n) (fun i => (wt i : ℤ)) (t : ℤ) r.1‖ < 1 / 4 then 0 else 1)) ≤
      2 * (1 / 2 : ℝ) ^ (KaR3 n) +
      (2 : ℝ) ^ n * (1 / 2 : ℝ) ^ (TRecR3 n) +
      (((P - 1) * P : ℕ) : ℝ)⁻¹ * ∑ a0 ∈ range (P - 1), ∑ b ∈ range P, (if badVar φ a0 b then (1 : ℝ) else 0) +
      E (hsSketchProg (w := w) P wt φ) (fun skAll => if badHoef φ skAll then (1 : ℝ) else 0) +
      (((P - 1) * P : ℕ) : ℝ)⁻¹ * ∑ a0 ∈ range (P - 1), ∑ b ∈ range P,
        E (hsSketchProg (w := w) P wt φ) (fun skAll => if badEn φ skAll a0 b then (1 : ℝ) else 0) := by
    intro φ
    rw [E_bind]
    have hall_sk := allQ_seqL_iid (w := w) (fun s => RsNat n s) (fun s => drawHarmTerm (F_hs n) P wt φ s (KaR3 n))
      (List.range (sMaxR3 n + 1))
    refine (E_mono_allQ _ (g := fun skAll =>
        2 * (1 / 2 : ℝ) ^ (KaR3 n) + (2 : ℝ) ^ n * (1 / 2 : ℝ) ^ (TRecR3 n) +
        (((P - 1) * P : ℕ) : ℝ)⁻¹ * ∑ a0 ∈ range (P - 1), ∑ b ∈ range P, (if badVar φ a0 b then (1 : ℝ) else 0) +
        (if badHoef φ skAll then (1 : ℝ) else 0) +
        (((P - 1) * P : ℕ) : ℝ)⁻¹ * ∑ a0 ∈ range (P - 1), ∑ b ∈ range P, (if badEn φ skAll a0 b then (1 : ℝ) else 0))
      hall_sk fun skAll hsk => ?_).trans ?_
    · obtain ⟨hsk_len, hsk_i⟩ := hsk
      rw [List.length_range] at hsk_len
      have hsk_props : ∀ s ≤ sMaxR3 n, (skAll.getD s (0, [])).1 = s ∧ (skAll.getD s (0, [])).2.length = RsNat n s := by
        intro s hs
        have h := hsk_i s (by rw [List.length_range]; omega)
        simpa [List.getElem_range] using h
      rw [E_bind]
      have ha0 := E_unifCapped_le (w := w) (P - 1) (bitsFor (P - 1)) (by omega) (bitsFor_le _) hwPm1
        (fun oa0 => E (W := BitVec w) (match oa0 with
          | none => ret none
          | some a0 => Prog.bind (unifCapped (w := w) P (bitsFor P) (KaR3 n)) fun ob =>
              match ob with
              | none => ret none
              | some b => Prog.bind (iidDraws (w := w) (TRecR3 n) (drawBucketTrial (w := w) n P)) fun trials =>
                  ret (some (φ, ((2 : ℝ) ^ n : ℂ) * toC (n + 20) (hsEstEval P t wt φ (a0 + 1) b skAll trials))))
          (fun o => o.elim (1 : ℝ) (fun r => if ‖r.2 - VcQ P (Qmod n) (fun i => (wt i : ℤ)) (t : ℤ) r.1‖ < 1 / 4 then 0 else 1)))
        (fun _ => E_nonneg _ fun o => by cases o with | none => norm_num | some _ => simp only [Option.elim_some]; split_ifs <;> norm_num) (KaR3 n)
      refine ha0.trans ?_
      have hnone_a0 : E (ret none : Prog (BitVec w) (Option ((Fin n → ZMod (Qmod n)) × ℂ)))
          (fun o => o.elim (1 : ℝ) (fun r => if ‖r.2 - VcQ P (Qmod n) (fun i => (wt i : ℤ)) (t : ℤ) r.1‖ < 1 / 4 then 0 else 1)) = 1 := by
        simp [E_ret]
      rw [hnone_a0, mul_one]
      have hper_a0 : ∀ a0 ∈ range (P - 1),
          E (Prog.bind (unifCapped (w := w) P (bitsFor P) (KaR3 n)) fun ob =>
              match ob with
              | none => ret none
              | some b => Prog.bind (iidDraws (TRecR3 n) (drawBucketTrial n P)) fun trials =>
                  ret (some (φ, ((2 : ℝ) ^ n : ℂ) * toC (n + 20) (hsEstEval P t wt φ (a0 + 1) b skAll trials))))
            (fun o => o.elim (1 : ℝ) (fun r => if ‖r.2 - VcQ P (Qmod n) (fun i => (wt i : ℤ)) (t : ℤ) r.1‖ < 1 / 4 then 0 else 1)) ≤
          (∑ b ∈ range P, ((if badVar φ a0 b then (1 : ℝ) else 0) + (if badHoef φ skAll then (1 : ℝ) else 0) +
            (if badEn φ skAll a0 b then (1 : ℝ) else 0) + (2 : ℝ) ^ n * (1 / 2 : ℝ) ^ (TRecR3 n))) / (P : ℝ) +
          (1 / 2 : ℝ) ^ (KaR3 n) := by
        intro a0 _
        rw [E_bind]
        have hb := E_unifCapped_le (w := w) P (bitsFor P) hP_pos (bitsFor_le _) hwP
          (fun ob => E (W := BitVec w) (match ob with
            | none => ret none
            | some b => Prog.bind (iidDraws (w := w) (TRecR3 n) (drawBucketTrial (w := w) n P)) fun trials =>
                ret (some (φ, ((2 : ℝ) ^ n : ℂ) * toC (n + 20) (hsEstEval P t wt φ (a0 + 1) b skAll trials))))
            (fun o => o.elim (1 : ℝ) (fun r => if ‖r.2 - VcQ P (Qmod n) (fun i => (wt i : ℤ)) (t : ℤ) r.1‖ < 1 / 4 then 0 else 1)))
          (fun _ => E_nonneg _ fun o => by cases o with | none => norm_num | some _ => simp only [Option.elim_some]; split_ifs <;> norm_num) (KaR3 n)
        refine hb.trans ?_
        rw [hnone_a0, mul_one]
        refine add_le_add (div_le_div_of_nonneg_right (sum_le_sum fun b _ => ?_) (Nat.cast_nonneg _)) (hrej_le P hP_pos)
        rw [E_bind]; simp only [E_ret, Option.elim_some]
        exact hinner_trials φ skAll hsk_len hsk_props a0 b
      have hdiv_sum : (∑ a0 ∈ range (P - 1),
          ((∑ b ∈ range P, ((if badVar φ a0 b then (1 : ℝ) else 0) + (if badHoef φ skAll then (1 : ℝ) else 0) +
            (if badEn φ skAll a0 b then (1 : ℝ) else 0) + (2 : ℝ) ^ n * (1 / 2 : ℝ) ^ (TRecR3 n))) / (P : ℝ) +
            (1 / 2 : ℝ) ^ (KaR3 n))) / ((P - 1 : ℕ) : ℝ) + (1 / 2 : ℝ) ^ (KaR3 n) =
          2 * (1 / 2 : ℝ) ^ (KaR3 n) + (2 : ℝ) ^ n * (1 / 2 : ℝ) ^ (TRecR3 n) +
          (((P - 1) * P : ℕ) : ℝ)⁻¹ * ∑ a0 ∈ range (P - 1), ∑ b ∈ range P, (if badVar φ a0 b then (1 : ℝ) else 0) +
          (if badHoef φ skAll then (1 : ℝ) else 0) +
          (((P - 1) * P : ℕ) : ℝ)⁻¹ * ∑ a0 ∈ range (P - 1), ∑ b ∈ range P, (if badEn φ skAll a0 b then (1 : ℝ) else 0) := by
        have hPm1 : ((P - 1 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (show P - 1 ≠ 0 by omega)
        have hP0 : (P : ℝ) ≠ 0 := by exact_mod_cast hP.ne_zero
        simp only [sum_add_distrib, sum_const, card_range, nsmul_eq_mul, ← sum_div, Nat.cast_mul, mul_inv]
        field_simp [hPm1, hP0]; ring
      exact (add_le_add (div_le_div_of_nonneg_right (sum_le_sum hper_a0) (Nat.cast_nonneg _)) (hrej_le (P - 1) (by omega))).trans
        (le_of_eq hdiv_sum)
    · -- Pull `E (hsSketchProg ...)` through constants & finite sums!
      rw [E_add, E_add, E_add, E_add, E_const, E_const, E_const, E_smul, E_sum]
      refine le_of_eq (congrArg _ (congrArg ((((P - 1) * P : ℕ) : ℝ)⁻¹ * ·) (sum_congr rfl fun a0 _ => E_sum (range P) _ _)))
  refine (E_mono _ hstep_φ).trans ?_
  rw [E_add, E_add, E_add, E_add, E_const, E_const]
  -- Now bound each of the 3 remaining expectations (Var, Hoeffding, Energy)!
  -- (A) Progression variance Markov: `≤ 64 * (n + 1)^3 * 2^(-2e-6 n)`
  have hVar_le : E (drawPhiQ (w := w) n)
      (fun φ => (((P - 1) * P : ℕ) : ℝ)⁻¹ * ∑ a0 ∈ range (P - 1), ∑ b ∈ range P, (if badVar φ a0 b then (1 : ℝ) else 0)) ≤
      64 * ((n : ℝ) + 1) ^ 3 * (2 : ℝ) ^ (-(2 / 1000000 : ℝ) * (n : ℝ)) := by
    rw [E_drawPhiQ n hwPhi]
    haveI : Fact P.Prime := ⟨hP⟩
    -- Rewrite `∑ a0 ∈ range (P - 1), ∑ b ∈ range P` into `∑ a ∈ univ.erase 0, ∑ b : ZMod P`!
    have hab_bij : ∀ φ : Fin n → ZMod (Qmod n),
        ∑ a0 ∈ range (P - 1), ∑ b ∈ range P, (if badVar φ a0 b then (1 : ℝ) else 0) =
        ∑ a ∈ (univ : Finset (ZMod P)).erase 0, ∑ b : ZMod P,
          (if 1 / 8 ≤ ‖(∑ j ∈ range (D + 1), progAvg P (KClass n P j)
            (fun k => if cls φ k = j then Jval n P (fun i => (wt i : ℤ)) (t : ℤ) k.val φ else 0) a b) -
            VcQ P (Qmod n) (fun i => (wt i : ℤ)) (t : ℤ) φ‖ then (1 : ℝ) else 0) := by
      intro φ
      let eB : ZMod P ≃ Fin P :=
        { toFun := fun x => ⟨x.val, ZMod.val_lt x⟩
          invFun := fun i => (i.val : ZMod P)
          left_inv := fun x => ZMod.natCast_zmod_val x
          right_inv := fun i => Fin.ext (ZMod.val_natCast_of_lt i.isLt) }
      have hB : ∀ a : ZMod P, ∑ b ∈ range P, (if 1 / 8 ≤ ‖(∑ j ∈ range (D + 1), progAvg P (KClass n P j)
            (fun k => if cls φ k = j then Jval n P (fun i => (wt i : ℤ)) (t : ℤ) k.val φ else 0) a (b : ZMod P)) -
            VcQ P (Qmod n) (fun i => (wt i : ℤ)) (t : ℤ) φ‖ then (1 : ℝ) else 0) =
          ∑ b : ZMod P, (if 1 / 8 ≤ ‖(∑ j ∈ range (D + 1), progAvg P (KClass n P j)
            (fun k => if cls φ k = j then Jval n P (fun i => (wt i : ℤ)) (t : ℤ) k.val φ else 0) a b) -
            VcQ P (Qmod n) (fun i => (wt i : ℤ)) (t : ℤ) φ‖ then (1 : ℝ) else 0) := fun a => by
        rw [← Fin.sum_univ_eq_sum_range]
        exact (Fintype.sum_equiv eB _ _ (fun x => by simp [eB])).symm
      dsimp only [badVar]; simp_rw [hB]
      refine sum_nbij' (fun a0 => ((a0 + 1 : ℕ) : ZMod P)) (fun a => a.val - 1) ?_ ?_ ?_ ?_ ?_
      · intro a0 ha0; simp only [mem_range] at ha0; simp only [mem_erase, mem_univ, and_true]
        intro h0; have hv := congrArg ZMod.val h0
        rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_zero] at hv; omega
      · intro a ha; simp only [mem_erase, mem_univ, and_true] at ha; simp only [mem_range]
        have hv0 : 0 < a.val := Nat.pos_of_ne_zero fun h0 => ha (by rw [← ZMod.natCast_zmod_val a, h0]; simp)
        have hlt := ZMod.val_lt a; omega
      · intro a0 ha0; simp only [mem_range] at ha0; rw [ZMod.val_natCast_of_lt (by omega)]; omega
      · intro a ha; simp only [mem_erase, mem_univ, and_true] at ha
        have hv0 : 1 ≤ a.val := Nat.pos_of_ne_zero fun h0 => ha (by rw [← ZMod.natCast_zmod_val a, h0]; simp)
        rw [Nat.sub_add_cancel hv0, ZMod.natCast_zmod_val]
      · intro _ _; rfl
    -- Pointwise Markov for `badVar`: `1_{‖∑_{j < D} (progAvg - popMean)‖ ≥ 1/8} ≤ ∑_{j < D} (8 * D)^2 ‖progAvg - popMean‖^2`!
    have hVcQ_eq : ∀ φ : Fin n → ZMod (Qmod n),
        VcQ P (Qmod n) (fun i => (wt i : ℤ)) (t : ℤ) φ =
        ∑ j ∈ range (D + 1), popMean P (fun k => if cls φ k = j then Jval n P (fun i => (wt i : ℤ)) (t : ℤ) k.val φ else 0) := by
      intro φ
      rw [← SPhi_eq_VcQ, SPhi_eq_avg_J hP_pos]
      unfold popMean; rw [← mul_sum, sum_comm]
      have hsum_j : ∀ k : ZMod P, (∑ j ∈ range (D + 1), if cls φ k = j then Jval n P (fun i => (wt i : ℤ)) (t : ℤ) k.val φ else 0) =
          Jval n P (fun i => (wt i : ℤ)) (t : ℤ) k.val φ := fun k => by
        rw [Finset.sum_ite_eq (range (D + 1)) (cls φ k)]
        have hcls_mem : cls φ k ∈ range (D + 1) := mem_range.mpr (Nat.lt_succ_of_le (min_le_left _ _))
        rw [if_pos hcls_mem]
      simp_rw [hsum_j, one_div]
      congr 1
      let eP : ZMod P ≃ Fin P :=
        { toFun := fun x => ⟨x.val, ZMod.val_lt x⟩
          invFun := fun i => (i.val : ZMod P)
          left_inv := fun x => ZMod.natCast_zmod_val x
          right_inv := fun i => Fin.ext (ZMod.val_natCast_of_lt i.isLt) }
      rw [← Fin.sum_univ_eq_sum_range]
      exact (Fintype.sum_equiv eP _ _ (fun _ => rfl)).symm
    have hpt_var : ∀ φ (a : ZMod P), a ≠ 0 → ∀ b : ZMod P,
        (if 1 / 8 ≤ ‖(∑ j ∈ range (D + 1), progAvg P (KClass n P j)
          (fun k => if cls φ k = j then Jval n P (fun i => (wt i : ℤ)) (t : ℤ) k.val φ else 0) a b) -
          VcQ P (Qmod n) (fun i => (wt i : ℤ)) (t : ℤ) φ‖ then (1 : ℝ) else 0) ≤
        ∑ j ∈ range D, (8 * ((n : ℝ) + 1)) ^ 2 *
          ‖progAvg P (KClass n P j) (fun k => if cls φ k = j then Jval n P (fun i => (wt i : ℤ)) (t : ℤ) k.val φ else 0) a b -
           popMean P (fun k => if cls φ k = j then Jval n P (fun i => (wt i : ℤ)) (t : ℤ) k.val φ else 0)‖ ^ 2 := by
      intro φ a ha b
      rw [hVcQ_eq φ, ← sum_sub_distrib, sum_range_succ, KClass_eq_P_at_DClass n P,
        progAvg_eq_popMean_of_eq hP _ ha b, sub_self, add_zero]
      split_ifs with hge
      · have hsum_ge : 1 / 8 ≤ ∑ j ∈ range D,
            ‖progAvg P (KClass n P j) (fun k => if cls φ k = j then Jval n P (fun i => (wt i : ℤ)) (t : ℤ) k.val φ else 0) a b -
             popMean P (fun k => if cls φ k = j then Jval n P (fun i => (wt i : ℤ)) (t : ℤ) k.val φ else 0)‖ :=
          hge.trans (norm_sum_le _ _)
        by_cases hD0 : D = 0
        · rw [hD0, range_zero, sum_empty] at hsum_ge; linarith
        · have hex : ∃ j ∈ range D, 1 / (8 * ((n : ℝ) + 1)) ≤
              ‖progAvg P (KClass n P j) (fun k => if cls φ k = j then Jval n P (fun i => (wt i : ℤ)) (t : ℤ) k.val φ else 0) a b -
               popMean P (fun k => if cls φ k = j then Jval n P (fun i => (wt i : ℤ)) (t : ℤ) k.val φ else 0)‖ := by
            by_contra hall; push Not at hall
            have hlt_s : ∑ j ∈ range D,
                ‖progAvg P (KClass n P j) (fun k => if cls φ k = j then Jval n P (fun i => (wt i : ℤ)) (t : ℤ) k.val φ else 0) a b -
                 popMean P (fun k => if cls φ k = j then Jval n P (fun i => (wt i : ℤ)) (t : ℤ) k.val φ else 0)‖ <
                (D : ℝ) * (1 / (8 * ((n : ℝ) + 1))) := by
              calc _ < ∑ _j ∈ range D, (1 / (8 * ((n : ℝ) + 1))) :=
                    sum_lt_sum_of_nonempty (nonempty_range_iff.mpr hD0) hall
                _ = (D : ℝ) * (1 / (8 * ((n : ℝ) + 1))) := by rw [sum_const, card_range, nsmul_eq_mul]
            have hD_lt : (D : ℝ) < (n : ℝ) + 1 := by exact_mod_cast (show D < n + 1 by omega)
            have hle8 : (D : ℝ) * (1 / (8 * ((n : ℝ) + 1))) ≤ 1 / 8 := by
              rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith only [hD_lt]
            linarith only [hsum_ge, hlt_s, hle8]
          obtain ⟨j, hj, hjge⟩ := hex
          have hsq1 : (1 : ℝ) ≤ (8 * ((n : ℝ) + 1)) ^ 2 *
              ‖progAvg P (KClass n P j) (fun k => if cls φ k = j then Jval n P (fun i => (wt i : ℤ)) (t : ℤ) k.val φ else 0) a b -
               popMean P (fun k => if cls φ k = j then Jval n P (fun i => (wt i : ℤ)) (t : ℤ) k.val φ else 0)‖ ^ 2 := by
            have h1 := pow_le_pow_left₀ (by positivity) hjge 2
            rw [one_div_pow] at h1
            have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ (8 * ((n : ℝ) + 1)) ^ 2)
            rwa [mul_one_div_cancel (by positivity)] at h2
          exact hsq1.trans (single_le_sum (f := fun j => (8 * ((n : ℝ) + 1)) ^ 2 *
            ‖progAvg P (KClass n P j) (fun k => if cls φ k = j then Jval n P (fun i => (wt i : ℤ)) (t : ℤ) k.val φ else 0) a b -
             popMean P (fun k => if cls φ k = j then Jval n P (fun i => (wt i : ℤ)) (t : ℤ) k.val φ else 0)‖ ^ 2)
            (fun _ _ => by positivity) hj)
      · exact sum_nonneg fun _ _ => by positivity
    -- Combine `hpt_var`, `progAvg_var_le`, and `class_var_eventually`!
    have hcls_lt : ∀ φ k, cls φ k < D → (2 : ℝ) ^ (lamVal n P (fun i => (wt i : ℤ)) k.val φ) < (2 : ℝ) ^ (cls φ k + 2) :=
      fun φ k hlt => (hcls_spec P D hP_pos wt k.val φ).1 hlt
    have hP2 : P ≤ 2 ^ (L0R3 n + 2 * (Nat.log2 n + 4)) :=
      hPhi.trans (Nat.pow_le_pow_right (by norm_num) (by unfold k0R3; omega))
    have hper_φ : ∀ φ : Fin n → ZMod (Qmod n),
        (((P - 1) * P : ℕ) : ℝ)⁻¹ * ∑ a0 ∈ range (P - 1), ∑ b ∈ range P, (if badVar φ a0 b then (1 : ℝ) else 0) ≤
        ∑ j ∈ range D, (8 * ((n : ℝ) + 1)) ^ 2 * ((((KClass n P j * P : ℕ) : ℝ))⁻¹ *
          ∑ k : ZMod P, (if cls φ k = j then ‖Jval n P (fun i => (wt i : ℤ)) (t : ℤ) k.val φ‖ ^ 2 else 0)) := by
      intro φ; rw [hab_bij φ]
      calc (((P - 1) * P : ℕ) : ℝ)⁻¹ * ∑ a ∈ (univ : Finset (ZMod P)).erase 0, ∑ b : ZMod P, _
          ≤ (((P - 1) * P : ℕ) : ℝ)⁻¹ * ∑ a ∈ (univ : Finset (ZMod P)).erase 0, ∑ b : ZMod P,
              ∑ j ∈ range D, (8 * ((n : ℝ) + 1)) ^ 2 *
                ‖progAvg P (KClass n P j) (fun k => if cls φ k = j then Jval n P (fun i => (wt i : ℤ)) (t : ℤ) k.val φ else 0) a b -
                 popMean P (fun k => if cls φ k = j then Jval n P (fun i => (wt i : ℤ)) (t : ℤ) k.val φ else 0)‖ ^ 2 :=
            mul_le_mul_of_nonneg_left (sum_le_sum fun a ha => sum_le_sum fun b _ => hpt_var φ a (mem_erase.mp ha).1 b) (by positivity)
        _ = ∑ j ∈ range D, (8 * ((n : ℝ) + 1)) ^ 2 * ((((P - 1) * P : ℕ) : ℝ)⁻¹ *
              ∑ a ∈ (univ : Finset (ZMod P)).erase 0, ∑ b : ZMod P,
                ‖progAvg P (KClass n P j) (fun k => if cls φ k = j then Jval n P (fun i => (wt i : ℤ)) (t : ℤ) k.val φ else 0) a b -
                 popMean P (fun k => if cls φ k = j then Jval n P (fun i => (wt i : ℤ)) (t : ℤ) k.val φ else 0)‖ ^ 2) := by
            simp_rw [sum_comm (s := (univ : Finset (ZMod P))) (t := range D)]
            rw [sum_comm, mul_sum]; refine sum_congr rfl fun j _ => ?_
            simp_rw [← mul_sum]; ring
        _ ≤ _ := by
            refine sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ?_ (by positivity)
            have hK1 : 1 ≤ KClass n P j := le_min hP_pos (Nat.mul_pos (WBase_pos n) (by positivity))
            have hKP : KClass n P j ≤ P := min_le_left _ _
            have hv := progAvg_var_le hP hK1 hKP (fun k => if cls φ k = j then Jval n P (fun i => (wt i : ℤ)) (t : ℤ) k.val φ else 0)
            refine hv.trans (le_of_eq (congrArg _ (sum_congr rfl fun k _ => ?_)))
            split_ifs <;> simp
    calc (1 / (Qmod n : ℝ) ^ n) * ∑ φ : Fin n → ZMod (Qmod n),
            ((((P - 1) * P : ℕ) : ℝ)⁻¹ * ∑ a0 ∈ range (P - 1), ∑ b ∈ range P, (if badVar φ a0 b then (1 : ℝ) else 0))
        ≤ (1 / (Qmod n : ℝ) ^ n) * ∑ φ : Fin n → ZMod (Qmod n),
            ∑ j ∈ range D, (8 * ((n : ℝ) + 1)) ^ 2 * ((((KClass n P j * P : ℕ) : ℝ))⁻¹ *
              ∑ k : ZMod P, (if cls φ k = j then ‖Jval n P (fun i => (wt i : ℤ)) (t : ℤ) k.val φ‖ ^ 2 else 0)) :=
          mul_le_mul_of_nonneg_left (sum_le_sum fun φ _ => hper_φ φ) (by positivity)
      _ = ∑ j ∈ range D, (8 * ((n : ℝ) + 1)) ^ 2 * ((1 / (Qmod n : ℝ) ^ n) * ∑ φ : Fin n → ZMod (Qmod n),
            (((KClass n P j * P : ℕ) : ℝ))⁻¹ *
              ∑ k : ZMod P, (if cls φ k = j then ‖Jval n P (fun i => (wt i : ℤ)) (t : ℤ) k.val φ‖ ^ 2 else 0)) := by
          rw [sum_comm, mul_sum]; refine sum_congr rfl fun j _ => ?_; rw [← mul_sum]; ring
      _ ≤ ∑ _j ∈ range D, (8 * ((n : ℝ) + 1)) ^ 2 * (2 : ℝ) ^ (-(2 / 1000000 : ℝ) * (n : ℝ)) :=
          sum_le_sum fun j hj => mul_le_mul_of_nonneg_left
            (hvar_ev P hP hPlo hP2 (fun i => (wt i : ℤ)) (t : ℤ) cls hcls_lt j (mem_range.mp hj)) (by positivity)
      _ = (D : ℝ) * ((8 * ((n : ℝ) + 1)) ^ 2 * (2 : ℝ) ^ (-(2 / 1000000 : ℝ) * (n : ℝ))) := by
          rw [sum_const, card_range, nsmul_eq_mul]
      _ ≤ ((n : ℝ) + 1) * ((8 * ((n : ℝ) + 1)) ^ 2 * (2 : ℝ) ^ (-(2 / 1000000 : ℝ) * (n : ℝ))) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast (show D ≤ n + 1 by omega)) (by positivity)
      _ = 64 * ((n : ℝ) + 1) ^ 3 * (2 : ℝ) ^ (-(2 / 1000000 : ℝ) * (n : ℝ)) := by ring
  -- (B) Hoeffding sketch error: `≤ (n + 1) * 2^n * 4 * exp(-n^18 / 128)`
  have hHoef_le : E (drawPhiQ (w := w) n)
      (fun φ => E (hsSketchProg (w := w) P wt φ) (fun skAll => if badHoef φ skAll then (1 : ℝ) else 0)) ≤
      ((n : ℝ) + 1) * (2 : ℝ) ^ n * (4 * Real.exp (-((n : ℝ) ^ 18) / 128)) := by
    refine (E_mono _ fun φ => ?_).trans (le_of_eq (E_const _ _))
    have hpt : ∀ skAll : List (ℕ × List (ℕ × ℕ × ℕ)),
        (if badHoef φ skAll then (1 : ℝ) else 0) ≤
        ∑ s ∈ range (sMaxR3 n + 1), ∑ k ∈ range P,
          if (n : ℝ) ^ (-6 : ℤ) * Real.sqrt (VsFun n s) <
            ‖scaledSketchK n P s (skAll.getD s (0, [])).2 k - (HsVal n P (fun i => (wt i : ℤ)) k φ s : ℂ)‖ then 1 else 0 := by
      intro skAll; by_cases hb : badHoef φ skAll
      · rw [if_pos hb]; obtain ⟨s, hs, k, hk, hgt⟩ := hb
        have h1 : (1 : ℝ) ≤ ∑ k' ∈ range P,
            if (n : ℝ) ^ (-6 : ℤ) * Real.sqrt (VsFun n s) <
              ‖scaledSketchK n P s (skAll.getD s (0, [])).2 k' - (HsVal n P (fun i => (wt i : ℤ)) k' φ s : ℂ)‖ then 1 else 0 := by
          calc (1 : ℝ) = if (n : ℝ) ^ (-6 : ℤ) * Real.sqrt (VsFun n s) <
                ‖scaledSketchK n P s (skAll.getD s (0, [])).2 k - (HsVal n P (fun i => (wt i : ℤ)) k φ s : ℂ)‖ then 1 else 0 := (if_pos hgt).symm
            _ ≤ _ := single_le_sum (f := fun k' => if (n : ℝ) ^ (-6 : ℤ) * Real.sqrt (VsFun n s) <
                ‖scaledSketchK n P s (skAll.getD s (0, [])).2 k' - (HsVal n P (fun i => (wt i : ℤ)) k' φ s : ℂ)‖ then (1 : ℝ) else 0)
              (fun _ _ => by split_ifs <;> norm_num) hk
        exact h1.trans (single_le_sum (f := fun s' => ∑ k' ∈ range P,
            if (n : ℝ) ^ (-6 : ℤ) * Real.sqrt (VsFun n s') <
              ‖scaledSketchK n P s' (skAll.getD s' (0, [])).2 k' - (HsVal n P (fun i => (wt i : ℤ)) k' φ s' : ℂ)‖ then (1 : ℝ) else 0)
          (fun _ _ => sum_nonneg fun _ _ => by split_ifs <;> norm_num) hs)
      · rw [if_neg hb]; exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => by split_ifs <;> norm_num
    refine (E_mono _ hpt).trans ?_
    rw [E_sum]; simp_rw [E_sum]
    have hterm : ∀ s ∈ range (sMaxR3 n + 1), ∀ k ∈ range P,
        E (hsSketchProg (w := w) P wt φ)
          (fun skAll => if (n : ℝ) ^ (-6 : ℤ) * Real.sqrt (VsFun n s) <
            ‖scaledSketchK n P s (skAll.getD s (0, [])).2 k - (HsVal n P (fun i => (wt i : ℤ)) k φ s : ℂ)‖ then (1 : ℝ) else 0) ≤
        4 * Real.exp (-((n : ℝ) ^ 18) / 128) := by
      intro s hs k _
      have hs_lt : s < (List.range (sMaxR3 n + 1)).length := by rw [List.length_range]; exact mem_range.mp hs
      have hproj := E_seqL_getD (w := w)
        (fun s' => iidDraws (RsNat n s') (drawHarmTerm (F_hs n) P wt φ s' (KaR3 n))) (0, [])
        (List.range (sMaxR3 n + 1)) s hs_lt
        (fun p => if (n : ℝ) ^ (-6 : ℤ) * Real.sqrt (VsFun n s) <
          ‖scaledSketchK n P s p.2 k - (HsVal n P (fun i => (wt i : ℤ)) k φ s : ℂ)‖ then (1 : ℝ) else 0)
      unfold hsSketchProg; rw [hproj]; simp only [List.getElem_range]
      exact (hsk_ev w P hwPick hwWJ (by omega) wt φ s (by have := mem_range.mp hs; omega) k).1
    calc ∑ s ∈ range (sMaxR3 n + 1), ∑ k ∈ range P, _
        ≤ ∑ _s ∈ range (sMaxR3 n + 1), ∑ _k ∈ range P, (4 * Real.exp (-((n : ℝ) ^ 18) / 128)) :=
          sum_le_sum fun s hs => sum_le_sum fun k hk => hterm s hs k hk
      _ = ((sMaxR3 n + 1 : ℕ) : ℝ) * ((P : ℝ) * (4 * Real.exp (-((n : ℝ) ^ 18) / 128))) := by
          simp only [sum_const, card_range, nsmul_eq_mul]
      _ ≤ ((n : ℝ) + 1) * ((2 : ℝ) ^ n * (4 * Real.exp (-((n : ℝ) ^ 18) / 128))) := by
          have hs_le : ((sMaxR3 n + 1 : ℕ) : ℝ) ≤ (n : ℝ) + 1 := by
            exact_mod_cast (show sMaxR3 n + 1 ≤ n + 1 by unfold sMaxR3; omega)
          exact mul_le_mul hs_le (mul_le_mul_of_nonneg_right hP_le_2n (by positivity)) (by positivity) (by positivity)
      _ = _ := by ring
  -- (C) Energy Markov: `≤ (n + 1)^2 * 2^(-1e-7 n)` (pointwise for EVERY `(a0, b)`!)
  have hEn_le : E (drawPhiQ (w := w) n)
      (fun φ => (((P - 1) * P : ℕ) : ℝ)⁻¹ * ∑ a0 ∈ range (P - 1), ∑ b ∈ range P,
        E (hsSketchProg (w := w) P wt φ) (fun skAll => if badEn φ skAll a0 b then (1 : ℝ) else 0)) ≤
      ((n : ℝ) + 1) ^ 2 * (2 : ℝ) ^ (-(1 / 10000000 : ℝ) * (n : ℝ)) := by
    rw [E_smul, E_sum]; simp_rw [E_sum]
    have hper_ab : ∀ a0 ∈ range (P - 1), ∀ b ∈ range P,
        E (drawPhiQ (w := w) n) (fun φ => E (hsSketchProg (w := w) P wt φ)
          (fun skAll => if badEn φ skAll a0 b then (1 : ℝ) else 0)) ≤
        ((n : ℝ) + 1) ^ 2 * (2 : ℝ) ^ (-(1 / 10000000 : ℝ) * (n : ℝ)) := by
      intro a0 _ b _
      have hv0 : 0 < vFun n := lt_trans (by unfold vLoR3; norm_num) hvLo
      have hVs_nn : ∀ s' : ℕ, 0 ≤ VsFun n s' := fun s' => mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hv0.le _)
      have hpt : ∀ φ skAll,
          (if badEn φ skAll a0 b then (1 : ℝ) else 0) ≤
          ∑ j ∈ Icc 1 D, ∑ s ∈ range (sMaxR3 n + 1),
            (3 * (2 : ℝ) ^ ((1 / 10000000 : ℝ) * (n : ℝ)) * (KClass n P j : ℝ) * VsFun n s)⁻¹ *
            ∑ l ∈ range (KClass n P j), ‖scaledSketch n P (a0 + 1) b s (skAll.getD s (0, [])).2 l‖ ^ 2 := by
        intro φ skAll; by_cases hb : badEn φ skAll a0 b
        · rw [if_pos hb]; obtain ⟨j, hj, s, hs, hgt⟩ := hb
          have hKj_pos : 0 < KClass n P j := lt_min hP_pos (Nat.mul_pos (WBase_pos n) (by positivity))
          have hVs_pos : 0 < VsFun n s := by
            unfold VsFun
            have hs_n : s ≤ n := by have := mem_range.mp hs; unfold sMaxR3 at *; omega
            exact mul_pos (by exact_mod_cast Nat.choose_pos hs_n) (pow_pos hv0 s)
          have hden_pos : 0 < 3 * (2 : ℝ) ^ ((1 / 10000000 : ℝ) * (n : ℝ)) * (KClass n P j : ℝ) * VsFun n s := by positivity
          have h1 : (1 : ℝ) ≤ (3 * (2 : ℝ) ^ ((1 / 10000000 : ℝ) * (n : ℝ)) * (KClass n P j : ℝ) * VsFun n s)⁻¹ *
              ∑ l ∈ range (KClass n P j), ‖scaledSketch n P (a0 + 1) b s (skAll.getD s (0, [])).2 l‖ ^ 2 := by
            rw [← div_eq_inv_mul, one_le_div hden_pos]; exact hgt.le
          have hterm_nn : ∀ j' s', 0 ≤ (3 * (2 : ℝ) ^ ((1 / 10000000 : ℝ) * (n : ℝ)) * (KClass n P j' : ℝ) * VsFun n s')⁻¹ *
              ∑ l ∈ range (KClass n P j'), ‖scaledSketch n P (a0 + 1) b s' (skAll.getD s' (0, [])).2 l‖ ^ 2 := fun j' s' =>
            mul_nonneg (inv_nonneg.mpr (mul_nonneg (by positivity) (hVs_nn s'))) (sum_nonneg fun _ _ => sq_nonneg _)
          have h2 : (1 : ℝ) ≤ ∑ s' ∈ range (sMaxR3 n + 1),
              (3 * (2 : ℝ) ^ ((1 / 10000000 : ℝ) * (n : ℝ)) * (KClass n P j : ℝ) * VsFun n s')⁻¹ *
              ∑ l ∈ range (KClass n P j), ‖scaledSketch n P (a0 + 1) b s' (skAll.getD s' (0, [])).2 l‖ ^ 2 :=
            h1.trans (single_le_sum (f := fun s' => (3 * (2 : ℝ) ^ ((1 / 10000000 : ℝ) * (n : ℝ)) * (KClass n P j : ℝ) * VsFun n s')⁻¹ *
              ∑ l ∈ range (KClass n P j), ‖scaledSketch n P (a0 + 1) b s' (skAll.getD s' (0, [])).2 l‖ ^ 2) (fun s' _ => hterm_nn j s') hs)
          exact h2.trans (single_le_sum (f := fun j' => ∑ s' ∈ range (sMaxR3 n + 1),
              (3 * (2 : ℝ) ^ ((1 / 10000000 : ℝ) * (n : ℝ)) * (KClass n P j' : ℝ) * VsFun n s')⁻¹ *
              ∑ l ∈ range (KClass n P j'), ‖scaledSketch n P (a0 + 1) b s' (skAll.getD s' (0, [])).2 l‖ ^ 2)
            (fun j' _ => sum_nonneg fun s' _ => hterm_nn j' s') hj)
        · rw [if_neg hb]; exact sum_nonneg fun j' _ => sum_nonneg fun s' _ =>
            mul_nonneg (inv_nonneg.mpr (mul_nonneg (by positivity) (hVs_nn s'))) (sum_nonneg fun _ _ => sq_nonneg _)
      have h1 := E_mono (drawPhiQ (w := w) n) fun φ => E_mono (hsSketchProg (w := w) P wt φ) (hpt φ)
      refine h1.trans ?_
      simp_rw [E_sum, E_smul, E_sum]
      have hterm_js : ∀ j ∈ Icc 1 D, ∀ s ∈ range (sMaxR3 n + 1),
          (3 * (2 : ℝ) ^ ((1 / 10000000 : ℝ) * (n : ℝ)) * (KClass n P j : ℝ) * VsFun n s)⁻¹ *
          ∑ l ∈ range (KClass n P j), E (drawPhiQ (w := w) n) (fun φ =>
            E (hsSketchProg (w := w) P wt φ) (fun skAll => ‖scaledSketch n P (a0 + 1) b s (skAll.getD s (0, [])).2 l‖ ^ 2)) ≤
          (2 : ℝ) ^ (-(1 / 10000000 : ℝ) * (n : ℝ)) := by
        intro j _ s hs
        have hKj_pos : 0 < KClass n P j := lt_min hP_pos (Nat.mul_pos (WBase_pos n) (by positivity))
        have hs_le : s ≤ sMaxR3 n := by have := mem_range.mp hs; omega
        have hs_n : s ≤ n := hs_le.trans (by unfold sMaxR3; omega)
        have hVs_pos : 0 < VsFun n s := by
          unfold VsFun; exact mul_pos (by exact_mod_cast Nat.choose_pos hs_n) (pow_pos hv0 s)
        have hper_l : ∀ l ∈ range (KClass n P j),
            E (drawPhiQ (w := w) n) (fun φ =>
              E (hsSketchProg (w := w) P wt φ) (fun skAll => ‖scaledSketch n P (a0 + 1) b s (skAll.getD s (0, [])).2 l‖ ^ 2)) ≤
            3 * VsFun n s := by
          intro l _
          set kl := ((a0 + 1) * l + b) % P
          have hinner_sq : ∀ φ : Fin n → ZMod (Qmod n),
              E (hsSketchProg (w := w) P wt φ) (fun skAll => ‖scaledSketch n P (a0 + 1) b s (skAll.getD s (0, [])).2 l‖ ^ 2) ≤
              2 * (HsVal n P (fun i => (wt i : ℤ)) kl φ s) ^ 2 + (1 / 2 : ℝ) * VsFun n s := by
            intro φ
            have hsk_eq : (fun skAll : List (ℕ × List (ℕ × ℕ × ℕ)) => ‖scaledSketch n P (a0 + 1) b s (skAll.getD s (0, [])).2 l‖ ^ 2) =
                (fun skAll => ‖scaledSketchK n P s (skAll.getD s (0, [])).2 kl‖ ^ 2) := by
              funext skAll; rw [scaledSketch_eq_K]
            rw [hsk_eq]
            have hs_lt : s < (List.range (sMaxR3 n + 1)).length := by rw [List.length_range]; exact mem_range.mp hs
            have hproj := E_seqL_getD (w := w)
              (fun s' => iidDraws (RsNat n s') (drawHarmTerm (F_hs n) P wt φ s' (KaR3 n))) (0, [])
              (List.range (sMaxR3 n + 1)) s hs_lt (fun p => ‖scaledSketchK n P s p.2 kl‖ ^ 2)
            unfold hsSketchProg; rw [hproj]; simp only [List.getElem_range]
            exact (hsk_ev w P hwPick hwWJ (by omega) wt φ s hs_le kl).2
          refine (E_mono _ hinner_sq).trans ?_
          rw [E_add, E_smul, E_const, E_drawPhiQ n hwPhi, avg_Hs_sq (by omega) (fun i => (wt i : ℤ)) kl s]
          linarith only [hVs_pos]
        calc _ ≤ (3 * (2 : ℝ) ^ ((1 / 10000000 : ℝ) * (n : ℝ)) * (KClass n P j : ℝ) * VsFun n s)⁻¹ *
              ∑ _l ∈ range (KClass n P j), (3 * VsFun n s) :=
              mul_le_mul_of_nonneg_left (sum_le_sum hper_l) (by positivity)
          _ = (2 : ℝ) ^ (-(1 / 10000000 : ℝ) * (n : ℝ)) := by
              rw [sum_const, card_range, nsmul_eq_mul,
                show -(1 / 10000000 : ℝ) * (n : ℝ) = -((1 / 10000000 : ℝ) * (n : ℝ)) by ring,
                Real.rpow_neg (by norm_num)]
              have hKjR : (KClass n P j : ℝ) ≠ 0 := by exact_mod_cast hKj_pos.ne'
              field_simp [hKjR, hVs_pos.ne', (show (2 : ℝ) ^ ((1 / 10000000 : ℝ) * (n : ℝ)) ≠ 0 by positivity)]
      calc ∑ j ∈ Icc 1 D, ∑ s ∈ range (sMaxR3 n + 1), _
          ≤ ∑ _j ∈ Icc 1 D, ∑ _s ∈ range (sMaxR3 n + 1), (2 : ℝ) ^ (-(1 / 10000000 : ℝ) * (n : ℝ)) :=
            sum_le_sum fun j hj => sum_le_sum fun s hs => hterm_js j hj s hs
        _ = (D : ℝ) * (((sMaxR3 n + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (-(1 / 10000000 : ℝ) * (n : ℝ))) := by
            simp only [sum_const, Nat.card_Icc, Nat.add_sub_cancel, card_range, nsmul_eq_mul]
        _ ≤ ((n : ℝ) + 1) * (((n : ℝ) + 1) * (2 : ℝ) ^ (-(1 / 10000000 : ℝ) * (n : ℝ))) := by
            have hD1 : (D : ℝ) ≤ (n : ℝ) + 1 := by exact_mod_cast (show D ≤ n + 1 by omega)
            have hs1 : ((sMaxR3 n + 1 : ℕ) : ℝ) ≤ (n : ℝ) + 1 := by
              exact_mod_cast (show sMaxR3 n + 1 ≤ n + 1 by unfold sMaxR3; omega)
            exact mul_le_mul hD1 (mul_le_mul_of_nonneg_right hs1 (by positivity)) (by positivity) (by positivity)
        _ = ((n : ℝ) + 1) ^ 2 * (2 : ℝ) ^ (-(1 / 10000000 : ℝ) * (n : ℝ)) := by ring
    calc (((P - 1) * P : ℕ) : ℝ)⁻¹ * ∑ a0 ∈ range (P - 1), ∑ b ∈ range P, _
        ≤ (((P - 1) * P : ℕ) : ℝ)⁻¹ * ∑ _a0 ∈ range (P - 1), ∑ _b ∈ range P,
            (((n : ℝ) + 1) ^ 2 * (2 : ℝ) ^ (-(1 / 10000000 : ℝ) * (n : ℝ))) :=
          mul_le_mul_of_nonneg_left (sum_le_sum fun a0 ha0 => sum_le_sum fun b hb => hper_ab a0 ha0 b hb) (by positivity)
      _ = ((n : ℝ) + 1) ^ 2 * (2 : ℝ) ^ (-(1 / 10000000 : ℝ) * (n : ℝ)) := by
          simp only [sum_const, card_range, nsmul_eq_mul, Nat.cast_mul]
          have hPm1 : ((P - 1 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (show P - 1 ≠ 0 by omega)
          have hP0 : (P : ℝ) ≠ 0 := by exact_mod_cast hP.ne_zero
          field_simp [hPm1, hP0]
  linarith only [hVar_le, hHoef_le, hEn_le, hsum_U]

/-- `((30 n^2 + 1) * U_hs n) → 0` (feeds directly into `Assembly/R3Err.lean`!). -/
theorem hsEst_tendsto_zero :
    Tendsto (fun n : ℕ => ((30 * n ^ 2 + 1 : ℕ) : ℝ) * U_hs n) atTop (𝓝 0) := by
  have hr : (1 : ℝ) < (2 : ℝ) ^ (1 / 100000000 : ℝ) := Real.one_lt_rpow (by norm_num) (by norm_num)
  have hpow := tendsto_pow_const_div_const_pow_of_one_lt 2 hr
  refine squeeze_zero' (Eventually.of_forall fun _ => by unfold U_hs; positivity) ?_ (by simpa using hpow.const_mul 31)
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h31 : ((30 * n ^ 2 + 1 : ℕ) : ℝ) ≤ 31 * (n : ℝ) ^ 2 := by
    push_cast; nlinarith only [hn1]
  have hden : U_hs n = 1 / ((2 : ℝ) ^ ((100000000 : ℝ)⁻¹)) ^ n := by
    unfold U_hs
    rw [show -(1 / 100000000 : ℝ) * (n : ℝ) = -(((100000000 : ℝ)⁻¹) * (n : ℝ)) by ring,
      Real.rpow_neg (by norm_num), one_div]
    congr 1
    rw [← Real.rpow_natCast ((2 : ℝ) ^ ((100000000 : ℝ)⁻¹)), ← Real.rpow_mul (by norm_num)]
  rw [hden, mul_one_div]
  calc ((30 * n ^ 2 + 1 : ℕ) : ℝ) / ((2 : ℝ) ^ ((100000000 : ℝ)⁻¹)) ^ n
      ≤ (31 * (n : ℝ) ^ 2) / ((2 : ℝ) ^ ((100000000 : ℝ)⁻¹)) ^ n :=
        div_le_div_of_nonneg_right h31 (by positivity)
    _ = 31 * ((n : ℝ) ^ 2 / ((2 : ℝ) ^ (100000000 : ℝ)⁻¹) ^ n) := by ring

end SS.Fast.Harmonic

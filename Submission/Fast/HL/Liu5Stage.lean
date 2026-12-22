import Submission.Fast.HL.Liu5Join
import Submission.Fast.Liu5.StageErr

/-!
# Full Liu §5 Word-RAM Stage & Exact Probabilistic Equivalence (`HL/Liu5Stage.lean`)

Assembles Modules 1–5 (`Liu5Draw`, `Liu5Dict`, `Liu5Signed`, `Liu5Side`, `Liu5SideBij`, `Liu5Join`)
into the complete carry-free Word-RAM Liu §5 stage command `l5StageC`:
1. Pure deterministic sorted-key mirror `l5SortNat`, `l5TrialStep`, `l5EvalWordsR3`, and `l5EvalR3`.
2. `l5EvalR3_spec`: proves `L5EvalSpec` (unconditional soundness into `aliasClasses` + uncapped
   completeness whenever `l5TotalCost ≤ cap`) for `Liu5/StageErr.l5Stage_err_R3`.
3. `l5StageC`: loops over layers `k = 0..m`, checks active condition `NM ≤ (m + 1) * C(m, k)`,
   computes exact `cfgR3` layer parameters (`l5LayerParamsC`), runs `R_k` trials (`l5TrialC`),
   each drawing `(M₁, a₀, s₀)` via `l5DrawC`, then (if `0 < l5DrOK` and `l5Tot ≤ l5Cap`) running
   `l5SplitMC`, Left `l5SideC`, Right `l5SideC`, and `l5JoinC` with online global cap `l5Cap`.
4. `l5StageC_den`: exact random-tape equivalence with `seqL (l5ScheduleR3 n NM) (l5DrawTrial ...)`,
   exact `ArrL aL5Fnd (l5EvalWordsR3 ds).1 τ` matching `l5EvalR3 ds`, and deterministic worst-case
   step bound `c ≤ (350 * logCap + 400) * (cap + 1) + 200 * (n + 1)` across ALL random tapes!
-/

open Finset SS.Prob SS.Prob.Prog SS.Fast SS.Fast.Liu5

namespace SS.Fast.Impl.HL

/-! ## 1. Pure Deterministic Sorting & `budgetAccum` / `seqL` Helpers -/

/-- Pure insertion sort on `List ℕ` giving the canonical representative of any sorted permutation. -/
def l5InsNat (x : ℕ) : List ℕ → List ℕ
  | [] => [x]
  | y :: ys => if x ≤ y then x :: y :: ys else y :: l5InsNat x ys

def l5SortNat : List ℕ → List ℕ
  | [] => []
  | x :: xs => l5InsNat x (l5SortNat xs)

theorem l5InsNat_perm (x : ℕ) (xs : List ℕ) : (l5InsNat x xs).Perm (x :: xs) := by
  induction xs with
  | nil => exact List.Perm.refl _
  | cons y ys ih =>
    unfold l5InsNat
    split_ifs
    · exact List.Perm.refl _
    · exact (List.Perm.cons y ih).trans (List.Perm.swap x y ys)

theorem l5SortNat_perm (xs : List ℕ) : (l5SortNat xs).Perm xs := by
  induction xs with
  | nil => exact List.Perm.refl _
  | cons x xs ih => exact (l5InsNat_perm x _).trans (List.Perm.cons x ih)

theorem l5InsNat_sorted (x : ℕ) {xs : List ℕ} (h : xs.Pairwise (· ≤ ·)) :
    (l5InsNat x xs).Pairwise (· ≤ ·) := by
  induction xs with
  | nil => exact List.pairwise_singleton _ _
  | cons y ys ih =>
    obtain ⟨hy, hys⟩ := List.pairwise_cons.mp h
    unfold l5InsNat
    split_ifs with hxy
    · exact List.pairwise_cons.mpr ⟨fun z hz => by
        rcases List.mem_cons.mp hz with rfl | hz'
        · exact hxy
        · exact hxy.trans (hy z hz'), h⟩
    · refine List.pairwise_cons.mpr ⟨fun z hz => ?_, ih hys⟩
      have hz' := (l5InsNat_perm x ys).subset hz
      rcases List.mem_cons.mp hz' with rfl | hz''
      · omega
      · exact hy z hz''

theorem l5SortNat_sorted (xs : List ℕ) : (l5SortNat xs).Pairwise (· ≤ ·) := by
  induction xs with
  | nil => exact List.Pairwise.nil
  | cons x xs ih => exact l5InsNat_sorted x ih

theorem nat_perm_eq_of_pairwise {l1 l2 : List ℕ} (hp : l1.Perm l2)
    (h1 : l1.Pairwise (· ≤ ·)) (h2 : l2.Pairwise (· ≤ ·)) : l1 = l2 := by
  induction l1 generalizing l2 with
  | nil => exact (List.perm_nil.mp hp.symm).symm
  | cons a t1 ih =>
    cases l2 with
    | nil => exact absurd hp.symm (by simp)
    | cons b t2 =>
      obtain ⟨ha1, ht1⟩ := List.pairwise_cons.mp h1
      obtain ⟨hb2, ht2⟩ := List.pairwise_cons.mp h2
      have hab : a ≤ b := by
        rcases List.mem_cons.mp (hp.symm.subset List.mem_cons_self) with rfl | hb'
        · exact le_rfl
        · exact ha1 b hb'
      have hba : b ≤ a := by
        rcases List.mem_cons.mp (hp.subset List.mem_cons_self) with rfl | ha'
        · exact le_rfl
        · exact hb2 a ha'
      have heq : a = b := le_antisymm hab hba
      subst heq
      exact congrArg (a :: ·) (ih ((List.perm_cons a).mp hp) ht1 ht2)

theorem l5SortNat_eq_of_perm {K L : List ℕ} (hp : K.Perm L) (hs : K.Pairwise (· ≤ ·)) :
    K = l5SortNat L :=
  nat_perm_eq_of_pairwise (hp.trans (l5SortNat_perm L).symm) hs (l5SortNat_sorted L)

theorem l5ExtKeysRaw_nodup (isRight : Bool) (W P a eStart eLen : ℕ) (c : ℕ → ℕ) (LSum : List ℕ) :
    (l5ExtKeysRaw isRight W P a eStart eLen c LSum).Nodup := by
  unfold l5ExtKeysRaw
  refine List.Nodup.map_on ?_ List.nodup_range
  intro i hi j hj heq
  have hi' := List.mem_range.mp hi
  have hj' := List.mem_range.mp hj
  set extCap := LSum.length * 2 ^ eLen + 1
  have hmi : (((a * (l5ExtValFn isRight W eStart eLen c LSum i % P)) % P) * extCap + i) % extCap = i := by
    rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega : i < extCap)]
  have hmj : (((a * (l5ExtValFn isRight W eStart eLen c LSum j % P)) % P) * extCap + j) % extCap = j := by
    rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega : j < extCap)]
  have := congrArg (· % extCap) heq
  rwa [hmi, hmj] at this

theorem budgetAccum_len_add_tot_le (cap : ℕ) (acc0 : List (ℕ × ℕ)) (tot0 : ℕ)
    (chunks : List (List (ℕ × ℕ))) (ht0 : tot0 ≤ cap + 1) :
    tot0 + ((budgetAccum cap (acc0, tot0) chunks).1.length - acc0.length) ≤
      (budgetAccum cap (acc0, tot0) chunks).2 ∧
    tot0 ≤ (budgetAccum cap (acc0, tot0) chunks).2 := by
  induction chunks generalizing acc0 tot0 with
  | nil => simp [budgetAccum]
  | cons ch rest ih =>
    rw [budgetAccum_cons]
    split_ifs with hov
    · obtain ⟨h1, h2⟩ := ih acc0 (cap + 1) le_rfl
      exact ⟨by omega, by omega⟩
    · obtain ⟨h1, h2⟩ := ih (acc0 ++ ch) (tot0 + ch.length) (by omega)
      have hlen : (acc0 ++ ch).length = acc0.length + ch.length := List.length_append
      have hmono := budgetAccum_mono_len cap (acc0 ++ ch) (tot0 + ch.length) rest
      rw [hlen] at h1 hmono
      exact ⟨by omega, by omega⟩

theorem runP_seqL_cons {w : ℕ} {ι α : Type} (i : ι) (L : List ι) (p : ι → Prog (BitVec w) α)
    (ρw : ℕ → BitVec w) (pos : ℕ) :
    let r1 := runP (p i) ρw pos
    let r2 := runP (seqL L p) ρw r1.2
    runP (seqL (i :: L) p) ρw pos = ((i, r1.1) :: r2.1, r2.2) := by
  simp only [seqL, runP_bind, runP_ret]

theorem runP_seqL_append {w : ℕ} {ι α : Type} (L1 L2 : List ι) (p : ι → Prog (BitVec w) α)
    (ρw : ℕ → BitVec w) (pos : ℕ) :
    let r1 := runP (seqL L1 p) ρw pos
    let r2 := runP (seqL L2 p) ρw r1.2
    runP (seqL (L1 ++ L2) p) ρw pos = (r1.1 ++ r2.1, r2.2) := by
  induction L1 generalizing pos with
  | nil => simp [seqL]
  | cons i L1 ih =>
    dsimp only
    rw [List.cons_append, runP_seqL_cons, runP_seqL_cons]
    dsimp only
    have hih := ih (runP (p i) ρw pos).2
    dsimp only at hih
    rw [hih]; rfl

theorem filter_flatMap_eq_ite {α β : Type} (L : List α) (P : α → Bool) (f : α → List β) :
    (L.filter P).flatMap f = L.flatMap fun x => if P x then f x else [] := by
  induction L with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.filter_cons, List.flatMap_cons]
    cases P x <;> simp [ih]

theorem l5ScheduleR3_eq_flatMap (n NM : ℕ) :
    let m := mBlock cfgR3 n
    l5ScheduleR3 n NM = (List.range (m + 1)).flatMap fun k =>
      if NM ≤ (m + 1) * m.choose k then List.replicate (trialsLayer n m k NM) k else [] := by
  intro m
  unfold l5ScheduleR3 l5ActiveLayersR3
  rw [filter_flatMap_eq_ite]
  congr 1; funext k; simp only [decide_eq_true_eq]; rfl

theorem splitCoords_props {m : ℕ} {S : Finset ℕ} (hS : S ⊆ range m) :
    let mask := ∑ x ∈ S, 2 ^ x
    let cs1 := splitCoords m mask true
    let cs2 := splitCoords m mask false
    cs1.Nodup ∧ cs2.Nodup ∧
    (∀ d ∈ cs1, d < m) ∧ (∀ d ∈ cs2, d < m) ∧
    (∀ d, d ∈ cs1 → d ∉ cs2) ∧
    cs1.toFinset = S ∧ cs2.toFinset = range m \ S ∧
    cs1.length = S.card ∧ cs2.length = m - S.card := by
  intro mask cs1 cs2
  have h1 : cs1.toFinset = S := by
    ext d
    simp only [List.mem_toFinset, cs1, mem_splitCoords, mask, l5_testBit_sum_two_pow, decide_eq_true_eq]
    exact ⟨fun h => h.2, fun hd => ⟨mem_range.mp (hS hd), hd⟩⟩
  have h2 : cs2.toFinset = range m \ S := by
    ext d
    simp only [List.mem_toFinset, cs2, mem_splitCoords, mem_sdiff, mem_range, mask, l5_testBit_sum_two_pow,
      decide_eq_false_iff_not]
  refine ⟨splitCoords_nodup _ _ _, splitCoords_nodup _ _ _,
    fun d hd => (mem_splitCoords.mp hd).1, fun d hd => (mem_splitCoords.mp hd).1,
    fun d h1' h2' => by
      have a := (mem_splitCoords.mp h1').2; have b := (mem_splitCoords.mp h2').2; rw [a] at b; exact Bool.noConfusion b,
    h1, h2,
    by rw [← List.toFinset_card_of_nodup (splitCoords_nodup _ _ _), h1],
    by rw [← List.toFinset_card_of_nodup (splitCoords_nodup _ _ _), h2, card_sdiff_of_subset hS, card_range]⟩

theorem shiftSub_sdiff_eq {n m blkM : ℕ} (hblk : (blkM + 1) * m ≤ n) {S : Finset ℕ} (hS : S ⊆ range m) :
    blockFin n m blkM \ shiftSub n m blkM S = shiftSub n m blkM (range m \ S) := by
  have hrm : (blkM + 1) * m = blkM * m + m := by ring
  ext i
  simp only [mem_sdiff, blockFin, mem_filter, mem_univ, true_and, shiftSub, mem_image, mem_attach,
    Subtype.exists, mem_range, hrm]
  constructor
  · rintro ⟨⟨hlo, hhi⟩, hnot⟩
    refine ⟨i.val - blkM * m, ⟨⟨by omega, fun hiS => hnot ⟨i.val - blkM * m, ⟨hiS, by omega, by omega⟩,
      Fin.ext (by dsimp only; omega)⟩⟩, by omega, by omega⟩, Fin.ext (by dsimp only; omega)⟩
  · rintro ⟨j, ⟨⟨hjlt, hjS⟩, hjm, _⟩, rfl⟩
    refine ⟨⟨by dsimp only; omega, by dsimp only; omega⟩, ?_⟩
    rintro ⟨j', ⟨hj'S, _, _⟩, heq⟩
    have hjj : j' = j := by have := congrArg Fin.val heq; dsimp only at this; omega
    exact hjS (hjj ▸ hj'S)

/-! ## 2. Pure Deterministic Mirror Evaluator `l5EvalWordsR3` & `l5EvalR3` -/

/-- One deterministic online-capped trial step matching `l5TrialC`. -/
def l5TrialStep (n m blkM W Tgt P cap : ℕ) (c : ℕ → ℕ) (LA LB : List ℕ)
    (st : List ℕ × ℕ) (p : ℕ × Option (Finset ℕ × ℕ × ℕ)) : List ℕ × ℕ :=
  match p.2 with
  | none => st
  | some (S, a0, s0) =>
    if cap < st.2 then st
    else
      let k := p.1
      let f := n - 3 * m
      let e₁ := e1Layer cfgR3 n m k
      let e₂ := f - e₁
      let j₁ := j1Layer cfgR3 m k
      let j₂ := j2Layer cfgR3 m k
      let L := intervalLen P (l5LayerK m k)
      let a := a0 + 1
      let s_sh := (P - (s0 + (a * ((2 * W) % P)) % P) % P) % P
      let mask := ∑ x ∈ S, 2 ^ x
      let cs1 := splitCoords m mask true
      let cs2 := splitCoords m mask false
      let KL := l5SortNat (l5ExtKeysRaw false W P a (3 * m) e₁ c LA)
      let chunksL := (List.range (2 ^ cs1.length)).flatMap fun xPos =>
        (sigOut (2 ^ m) j₂ cs2).map fun sigW =>
          sideProbeRecs false W Tgt P a s_sh L (3 * m) e₁ (blkM * m) m c LA cs1 KL xPos sigW
      let resL := budgetAccum cap ([], st.2) chunksL
      if cap < resL.2 then (st.1, resL.2)
      else
        let KR := l5SortNat (l5ExtKeysRaw true W P a (3 * m + e₁) e₂ c LB)
        let chunksR := (List.range (2 ^ cs2.length)).flatMap fun xPos =>
          (sigOut (2 ^ m) j₁ cs1).map fun sigW =>
            sideProbeRecs true W Tgt P a s_sh L (3 * m + e₁) e₂ (blkM * m) m c LB cs2 KR xPos sigW
        let resR := budgetAccum cap ([], resL.2) chunksR
        if cap < resR.2 then (st.1, resR.2)
        else
          let keySpan := 5 * W + Tgt + 2
          let rCap := resR.1.length + 1
          let J := l5SortNat (jKeysRaw P keySpan resR.1)
          let sliceOf : ℕ → List ℕ := fun i =>
            let kL := (resL.1.getD i (0, 0)).1
            let remL := kL % P
            let lo1 := (J.filter (· < (remL * keySpan) * rCap)).length
            let hi1 := (J.filter (· < (remL * keySpan + kL) * rCap)).length
            let lo2 := (J.filter (· < (remL * keySpan + kL + 1) * rCap)).length
            let hi2 := (J.filter (· < ((remL + 1) * keySpan) * rCap)).length
            (J.drop lo1).take (hi1 - lo1) ++ (J.drop lo2).take (hi2 - lo2)
          let chunksJ := (List.range resL.1.length).map fun i =>
            (joinRangeWords m e₁ e₂ f rCap (resL.1.getD i (0, 0)).2 resR.1 (sliceOf i), (sliceOf i).length)
          joinAccum cap (st.1, resR.2) chunksJ

/-- Full stage word-list evaluator across trial list `ds`. -/
def l5EvalWordsR3 (n m blkM W Tgt P cap : ℕ) (c : ℕ → ℕ) (LA LB : List ℕ)
    (ds : List (ℕ × Option (Finset ℕ × ℕ × ℕ))) : List ℕ × ℕ :=
  ds.foldl (l5TrialStep n m blkM W Tgt P cap c LA LB) ([], 0)

/-- Predicate asserting `ds` obeys the structural invariants of `l5ScheduleR3` + `l5DrawTrial`. -/
def l5DsValid (n P : ℕ) (ds : List (ℕ × Option (Finset ℕ × ℕ × ℕ))) : Prop :=
  let m := mBlock cfgR3 n
  ∀ p ∈ ds, activeLayerR3 n p.1 ∧
    ∀ S a0 s0, p.2 = some (S, a0, s0) →
      S ⊆ range m ∧ S.card = m1Layer cfgR3 m p.1 ∧ a0 < P - 1 ∧ s0 < P

/-- Master evaluator plugged into `Liu5/StageErr.l5Stage_err_R3`:
agrees with `l5EvalWordsR3` on every valid drawn sequence `ds` (probability 1 under `l5StageProg`),
and defaults cleanly on zero-probability malformed inputs so `L5EvalSpec` holds universally. -/
noncomputable def l5EvalR3 (n blkM W Tgt P cap : ℕ) [NeZero P] (c : ℕ → ℕ) (LA LB : List ℕ)
    (ds : List (ℕ × Option (Finset ℕ × ℕ × ℕ))) : Finset (AliasCl n) :=
  let m := mBlock cfgR3 n
  let w : Fin n → ℤ := fun i => (c i.val : ℤ)
  let bp := bpOf n m w
  letI := Classical.propDecidable (l5DsValid n P ds)
  if l5DsValid n P ds then
    (l5EvalWordsR3 n m blkM W Tgt P cap c LA LB ds).1.toFinset.image (decodeClWord n m blkM LA LB)
  else
    ds.foldl (fun acc p => match p.2 with
      | none => acc
      | some (S, a0, s0) =>
        acc ∪ l5TrialFound w P (Tgt : ℤ) bp m p.1 (shiftSub n m blkM S) ((a0 + 1 : ℕ) : ZMod P) (s0 : ZMod P)) ∅

/-! ## 3. Soundness, Completeness & `L5EvalSpec` for `l5EvalR3` -/

private theorem l5_rawLe_of_disj {n eStart eLen W : ℕ} {c : ℕ → ℕ} {L : List ℕ}
    {V : Finset (Fin n)} (heN : eStart + eLen ≤ n) (hSumW : ∑ j ∈ range n, c j ≤ W)
    (hDisj : ∀ i ∈ V, ¬ (eStart ≤ i.val ∧ i.val < eStart + eLen))
    (hMem : ∀ x : ℕ, x ∈ L ↔ (x : ℤ) ∈ sumSet (fun i : Fin n => (c i.val : ℤ)) V) :
    ∀ idx < L.length, ∀ bM < 2 ^ eLen, L.getD idx 0 + blkMaskSum c eStart eLen bM ≤ W := by
  intro idx hidx bM _
  rw [List.getD_eq_getElem _ _ hidx]
  obtain ⟨S, hSV, hSsum⟩ := mem_sumSet.mp ((hMem (L[idx]'hidx)).mp (List.getElem_mem hidx))
  have hS_nat : L[idx]'hidx = ∑ i ∈ S, c i.val := by
    have : ((L[idx]'hidx : ℕ) : ℤ) = ((∑ i ∈ S, c i.val : ℕ) : ℤ) := by rw [← hSsum, Nat.cast_sum]
    exact_mod_cast this
  have hB_nat : blkMaskSum c eStart eLen bM = ∑ i ∈ maskFin n eStart eLen bM, c i.val := by
    have hZ := maskFin_sum_c (n := n) (base := eStart) (len := eLen) (mask := bM) heN c
    have : ((∑ i ∈ maskFin n eStart eLen bM, c i.val : ℕ) : ℤ) = (blkMaskSum c eStart eLen bM : ℤ) := by
      rw [Nat.cast_sum]; exact hZ
    exact_mod_cast this.symm
  have hd : Disjoint S (maskFin n eStart eLen bM) := by
    rw [disjoint_left]; intro i hiS hiB
    rw [mem_maskFin] at hiB
    exact hDisj i (hSV hiS) ⟨hiB.1, hiB.2.1⟩
  rw [hS_nat, hB_nat, ← sum_union hd]
  have hinj : ∀ a ∈ S ∪ maskFin n eStart eLen bM, ∀ b ∈ S ∪ maskFin n eStart eLen bM,
      a.val = b.val → a = b := fun _ _ _ _ h => Fin.ext h
  calc ∑ i ∈ S ∪ maskFin n eStart eLen bM, c i.val
      = ∑ j ∈ (S ∪ maskFin n eStart eLen bM).image Fin.val, c j := (sum_image hinj).symm
    _ ≤ ∑ j ∈ range n, c j := sum_le_sum_of_subset fun j hj => by
        obtain ⟨i, _, rfl⟩ := mem_image.mp hj; exact mem_range.mpr i.isLt
    _ ≤ W := hSumW

private theorem l5TrialStep_join_aux {n m blkM k W Tgt P cap a0 s0 : ℕ} [NeZero P]
    (c : ℕ → ℕ) (LA LB cs1 cs2 KL KR : List ℕ) (recsL recsR : List (ℕ × ℕ)) (fnd0 : List ℕ) (totR : ℕ)
    (S : Finset ℕ)
    (hm3 : 3 * m ≤ n) (hblk : (blkM + 1) * m ≤ n)
    (hM_eq : (bpOf n m (fun i : Fin n => (c i.val : ℤ))).M = blockFin n m blkM)
    (hP0 : 0 < P) (ha0 : a0 < P - 1) (hs0 : s0 < P)
    (hLA_nd : LA.Nodup) (hLB_nd : LB.Nodup) (hLA_le : LA.length ≤ 2 ^ m) (hLB_le : LB.length ≤ 2 ^ m)
    (hLA_eq : ∀ u : ℤ, u ∈ sumSet (fun i : Fin n => (c i.val : ℤ)) (bpOf n m (fun i : Fin n => (c i.val : ℤ))).A ↔ ∃ v ∈ LA, (v : ℤ) = u)
    (hLB_eq : ∀ v : ℤ, v ∈ sumSet (fun i : Fin n => (c i.val : ℤ)) (bpOf n m (fun i : Fin n => (c i.val : ℤ))).B ↔ ∃ u ∈ LB, (u : ℤ) = v)
    (hnd1 : cs1.Nodup) (hlt1 : ∀ d ∈ cs1, d < m) (hnd2 : cs2.Nodup) (hlt2 : ∀ d ∈ cs2, d < m)
    (hdisj12 : ∀ d, d ∈ cs1 → d ∉ cs2) (hcs1_eq : cs1.toFinset = S)
    (hM1_sub : shiftSub n m blkM cs1.toFinset ⊆ (bpOf n m (fun i : Fin n => (c i.val : ℤ))).M)
    (hM2_eq : (bpOf n m (fun i : Fin n => (c i.val : ℤ))).M \ shiftSub n m blkM cs1.toFinset = shiftSub n m blkM cs2.toFinset)
    (hSumW : ∑ i ∈ range n, c i ≤ W)
    (hRawA : ∀ idx < LA.length, ∀ bM < 2 ^ e1Layer cfgR3 n m k,
      LA.getD idx 0 + blkMaskSum c (3 * m) (e1Layer cfgR3 n m k) bM ≤ W)
    (hRawB : ∀ idx < LB.length, ∀ bM < 2 ^ (n - 3 * m - e1Layer cfgR3 n m k),
      LB.getD idx 0 + blkMaskSum c (3 * m + e1Layer cfgR3 n m k) (n - 3 * m - e1Layer cfgR3 n m k) bM ≤ W)
    (hKLperm : KL.Perm (l5ExtKeysRaw false W P (a0 + 1) (3 * m) (e1Layer cfgR3 n m k) c LA))
    (hKLsort : KL.Pairwise (· ≤ ·)) (hKLnd : KL.Nodup)
    (hKRperm : KR.Perm (l5ExtKeysRaw true W P (a0 + 1) (3 * m + e1Layer cfgR3 n m k) (n - 3 * m - e1Layer cfgR3 n m k) c LB))
    (hKRsort : KR.Pairwise (· ≤ ·)) (hKRnd : KR.Nodup)
    (hSubL : ∀ r ∈ recsL, r ∈ sideAllRecs false W Tgt P (a0 + 1)
      ((P - (s0 + ((a0 + 1) * ((2 * W) % P)) % P) % P) % P) (intervalLen P (l5LayerK m k))
      (3 * m) (e1Layer cfgR3 n m k) (blkM * m) m (j2Layer cfgR3 m k) c LA cs1 cs2 KL)
    (hSubR : ∀ r ∈ recsR, r ∈ sideAllRecs true W Tgt P (a0 + 1)
      ((P - (s0 + ((a0 + 1) * ((2 * W) % P)) % P) % P) % P) (intervalLen P (l5LayerK m k))
      (3 * m + e1Layer cfgR3 n m k) (n - 3 * m - e1Layer cfgR3 n m k) (blkM * m) m (j1Layer cfgR3 m k) c LB cs2 cs1 KR)
    (htotR_le : totR ≤ cap) (hfnd_t : fnd0.length ≤ totR) (hfnd_c : fnd0.length ≤ cap) :
    let w : Fin n → ℤ := fun i => (c i.val : ℤ)
    let bp := bpOf n m w
    let e₁ := e1Layer cfgR3 n m k
    let e₂ := n - 3 * m - e₁
    let keySpan := 5 * W + Tgt + 2
    let rCap := recsR.length + 1
    let J := l5SortNat (jKeysRaw P keySpan recsR)
    let sliceOf : ℕ → List ℕ := fun i =>
      let kL := (recsL.getD i (0, 0)).1
      let remL := kL % P
      let lo1 := (J.filter (· < (remL * keySpan) * rCap)).length
      let hi1 := (J.filter (· < (remL * keySpan + kL) * rCap)).length
      let lo2 := (J.filter (· < (remL * keySpan + kL + 1) * rCap)).length
      let hi2 := (J.filter (· < ((remL + 1) * keySpan) * rCap)).length
      (J.drop lo1).take (hi1 - lo1) ++ (J.drop lo2).take (hi2 - lo2)
    let chunksJ := (List.range recsL.length).map fun i =>
      (joinRangeWords m e₁ e₂ (n - 3 * m) rCap (recsL.getD i (0, 0)).2 recsR (sliceOf i), (sliceOf i).length)
    let st' := joinAccum cap (fnd0, totR) chunksJ
    st'.2 ≤ cap + 1 ∧ st'.1.length ≤ st'.2 ∧ st'.1.length ≤ cap ∧ totR ≤ st'.2 ∧
    (∀ cw ∈ fnd0, cw ∈ st'.1) ∧
    (∀ cw ∈ st'.1, cw ∈ fnd0 ∨ (ClWordValid n m LA LB cw ∧ decodeClWord n m blkM LA LB cw ∈ aliasClasses w P (Tgt : ℤ) bp)) ∧
    (recsL = sideAllRecs false W Tgt P (a0 + 1) ((P - (s0 + ((a0 + 1) * ((2 * W) % P)) % P) % P) % P)
        (intervalLen P (l5LayerK m k)) (3 * m) e₁ (blkM * m) m (j2Layer cfgR3 m k) c LA cs1 cs2 KL →
      recsR = sideAllRecs true W Tgt P (a0 + 1) ((P - (s0 + ((a0 + 1) * ((2 * W) % P)) % P) % P) % P)
        (intervalLen P (l5LayerK m k)) (3 * m + e₁) e₂ (blkM * m) m (j1Layer cfgR3 m k) c LB cs2 cs1 KR →
      totR + (l5CollPairs w P (Tgt : ℤ) bp m k (shiftSub n m blkM S) ((a0 + 1 : ℕ) : ZMod P) (s0 : ZMod P)).card ≤ cap →
      st'.2 = totR + (l5CollPairs w P (Tgt : ℤ) bp m k (shiftSub n m blkM S) ((a0 + 1 : ℕ) : ZMod P) (s0 : ZMod P)).card ∧
      ∀ cl ∈ l5TrialFound w P (Tgt : ℤ) bp m k (shiftSub n m blkM S) ((a0 + 1 : ℕ) : ZMod P) (s0 : ZMod P),
        ∃ cw ∈ st'.1, decodeClWord n m blkM LA LB cw = cl) := by
  intro w bp e₁ e₂ keySpan rCap J sliceOf chunksJ st'
  have hJSpec := l5Join_spec (n := n) (m := m) (blkM := blkM) (k := k) (W := W) (Tgt := Tgt)
    (P := P) (a := a0 + 1) (s := s0) (c := c) (LA := LA) (LB := LB) (cs1 := cs1) (cs2 := cs2)
    (KL := KL) (KR := KR) (recsL := recsL) (recsR := recsR) (J := J) (bp := bp)
    hm3 hblk hM_eq (bpOf_E_eq n m w) hP0 (by omega) hs0
    hLA_nd hLB_nd hLA_le hLB_le hLA_eq hLB_eq hnd1 hlt1 hnd2 hlt2 hdisj12
    hM1_sub hM2_eq hSumW hRawA hRawB hKLperm hKLsort hKLnd hKRperm hKRsort hKRnd
    hSubL hSubR (l5SortNat_perm (jKeysRaw P keySpan recsR)) (l5SortNat_sorted (jKeysRaw P keySpan recsR))
  have hChLen : ∀ q ∈ chunksJ, q.1.length ≤ q.2 := by
    intro q hq; simp only [chunksJ, List.mem_map, List.mem_range] at hq
    obtain ⟨i, _, rfl⟩ := hq; exact joinRangeWords_length_le _ _ _ _ _ _ _ _
  have hPropJ := joinAccum_props cap fnd0 totR (by omega) hfnd_t hfnd_c chunksJ hChLen
  have hMonoJ : totR ≤ st'.2 := (joinAccum_mono_tot cap fnd0 totR (by omega) chunksJ).1
  have hSubFnd : ∀ cw ∈ fnd0, cw ∈ st'.1 := by
    have hgen : ∀ (cs : List (List ℕ × ℕ)) (acc : List ℕ) (tot : ℕ) (x : ℕ),
        x ∈ acc → x ∈ (joinAccum cap (acc, tot) cs).1 := by
      intro cs; induction cs with
      | nil => intro _ _ _ h; exact h
      | cons q rest ih =>
        intro acc tot x hx; simp only [joinAccum]
        split_ifs
        · exact ih acc (cap + 1) x hx
        · exact ih (acc ++ q.1) (tot + q.2) x (List.mem_append_left _ hx)
    exact fun cw hcw => hgen chunksJ fnd0 totR cw hcw
  refine ⟨hPropJ.2.2.1, hPropJ.2.1, hPropJ.1, hMonoJ, hSubFnd, ?_, ?_⟩
  · intro cw hcw
    rcases hPropJ.2.2.2.1 cw hcw with h | h
    · exact Or.inl h
    · right
      obtain ⟨q, hq, hcw'⟩ := h
      obtain ⟨hv, hmemF⟩ := hJSpec.1 q hq cw hcw'
      exact ⟨hv, l5TrialFound_subset_aliasClasses w P (Tgt : ℤ) bp m k
        (shiftSub n m blkM cs1.toFinset) hM1_sub (bpOf_E_eq n m w) ((a0 + 1 : ℕ) : ZMod P) (s0 : ZMod P) hmemF⟩
  · intro hEqL hEqR hleJ_card
    obtain ⟨hPairsCard, hCompJ⟩ := hJSpec.2 hEqL hEqR
    have hPairs_eq : (chunksJ.map Prod.snd).sum =
        (l5CollPairs w P (Tgt : ℤ) bp m k (shiftSub n m blkM S) ((a0 + 1 : ℕ) : ZMod P) (s0 : ZMod P)).card := by
      rw [← hcs1_eq]; exact hPairsCard
    have hleJ : totR + (chunksJ.map Prod.snd).sum ≤ cap := by rw [hPairs_eq]; exact hleJ_card
    have hResJ := hPropJ.2.2.2.2.1 hleJ
    refine ⟨by rw [show st'.2 = totR + (chunksJ.map Prod.snd).sum from congrArg Prod.snd hResJ, hPairs_eq], fun cl hcl => ?_⟩
    rw [← hcs1_eq] at hcl
    obtain ⟨cw, hcw, hdec⟩ := hCompJ cl hcl
    exact ⟨cw, by rw [show st'.1 = fnd0 ++ (chunksJ.map Prod.fst).flatten from congrArg Prod.fst hResJ]; exact List.mem_append_right _ hcw, hdec⟩

private theorem l5TrialStep_props {n W Tgt P cap : ℕ} [NeZero P]
    (hn : 100000 ≤ n) (hP : 2 ^ Liu5.L0R3 n ≤ P)
    (c : ℕ → ℕ) (LA LB : List ℕ)
    (hSumW : ∑ j ∈ range n, c j ≤ W)
    (hLA_nd : LA.Nodup) (hLB_nd : LB.Nodup)
    (hLA_le : LA.length ≤ 2 ^ mBlock cfgR3 n) (hLB_le : LB.length ≤ 2 ^ mBlock cfgR3 n)
    (hLA_mem : ∀ x : ℕ, x ∈ LA ↔ (x : ℤ) ∈ sumSet (fun i : Fin n => (c i.val : ℤ)) (bpOf n (mBlock cfgR3 n) (fun i => (c i.val : ℤ))).A)
    (hLB_mem : ∀ x : ℕ, x ∈ LB ↔ (x : ℤ) ∈ sumSet (fun i : Fin n => (c i.val : ℤ)) (bpOf n (mBlock cfgR3 n) (fun i => (c i.val : ℤ))).B)
    {st : List ℕ × ℕ} {p : ℕ × Option (Finset ℕ × ℕ × ℕ)}
    (hst_t : st.2 ≤ cap + 1) (hst_ft : st.1.length ≤ st.2) (hst_fc : st.1.length ≤ cap)
    (hact : activeLayerR3 n p.1)
    (hpv : ∀ S a0 s0, p.2 = some (S, a0, s0) →
      S ⊆ range (mBlock cfgR3 n) ∧ S.card = m1Layer cfgR3 (mBlock cfgR3 n) p.1 ∧ a0 < P - 1 ∧ s0 < P) :
    let m := mBlock cfgR3 n
    let w : Fin n → ℤ := fun i => (c i.val : ℤ)
    let bp := bpOf n m w
    let blkM := bpMIdx n m w
    let st' := l5TrialStep n m blkM W Tgt P cap c LA LB st p
    st'.2 ≤ cap + 1 ∧ st'.1.length ≤ st'.2 ∧ st'.1.length ≤ cap ∧ st.2 ≤ st'.2 ∧
    (∀ cw ∈ st.1, cw ∈ st'.1) ∧
    (∀ cw ∈ st'.1, cw ∈ st.1 ∨ (ClWordValid n m LA LB cw ∧ decodeClWord n m blkM LA LB cw ∈ aliasClasses w P (Tgt : ℤ) bp)) ∧
    (st.2 + l5TrialCost w P (Tgt : ℤ) bp m blkM p.1 p.2 ≤ cap →
      st'.2 = st.2 + l5TrialCost w P (Tgt : ℤ) bp m blkM p.1 p.2 ∧
      ∀ S a0 s0, p.2 = some (S, a0, s0) →
        ∀ cl ∈ l5TrialFound w P (Tgt : ℤ) bp m p.1 (shiftSub n m blkM S) ((a0 + 1 : ℕ) : ZMod P) (s0 : ZMod P),
          ∃ cw ∈ st'.1, decodeClWord n m blkM LA LB cw = cl) := by
  intro m w bp blkM st'
  have hm_eq : m = 31909 * n / 100000 := rfl
  have hm3 : 3 * m ≤ n := by omega
  have hbp := bpOf_props hm3 w
  have hblk_lt : blkM < 3 := by unfold blkM bpMIdx; dsimp only; split_ifs <;> omega
  have hblk : (blkM + 1) * m ≤ n := by nlinarith
  have hP0 : 0 < P := lt_of_lt_of_le (Nat.two_pow_pos _) hP
  rcases hp2 : p.2 with _ | ⟨S, a0, s0⟩
  · simp only [st', l5TrialStep, hp2, l5TrialCost, add_zero]
    exact ⟨hst_t, hst_ft, hst_fc, le_rfl, fun _ h => h, fun _ h => Or.inl h,
      fun _ => ⟨trivial, fun _ _ _ h => by simp at h⟩⟩
  · obtain ⟨hSsub, hScard, ha0_lt, hs0_lt⟩ := hpv S a0 s0 hp2
    have hKbd := activeLayerR3_K_bounds n p.1 hn hact
    have hLP : intervalLen P (l5LayerK m p.1) ≤ P :=
      (intervalLen_bounds hKbd.1 (hKbd.2.1.trans hP)).2.1
    have hLA_eq : ∀ u : ℤ, u ∈ sumSet w bp.A ↔ ∃ v ∈ LA, (v : ℤ) = u := by
      intro u; constructor
      · intro hu; obtain ⟨I, hI, rfl⟩ := mem_sumSet.mp hu
        refine ⟨∑ i ∈ I, c i.val, (hLA_mem _).mpr ?_, by rw [Nat.cast_sum]⟩
        rw [mem_sumSet]; exact ⟨I, hI, by rw [Nat.cast_sum]⟩
      · rintro ⟨v, hv, rfl⟩; exact (hLA_mem v).mp hv
    have hLB_eq : ∀ v : ℤ, v ∈ sumSet w bp.B ↔ ∃ u ∈ LB, (u : ℤ) = v := by
      intro v; constructor
      · intro hv; obtain ⟨J, hJ, rfl⟩ := mem_sumSet.mp hv
        refine ⟨∑ i ∈ J, c i.val, (hLB_mem _).mpr ?_, by rw [Nat.cast_sum]⟩
        rw [mem_sumSet]; exact ⟨J, hJ, by rw [Nat.cast_sum]⟩
      · rintro ⟨u, hu, rfl⟩; exact (hLB_mem u).mp hu
    have hDisjA : ∀ i ∈ bp.A, ¬ (3 * m ≤ i.val ∧ i.val < 3 * m + e1Layer cfgR3 n m p.1) := by
      intro i hi ⟨hlo, _⟩
      have hiE : i ∈ bp.E := by rw [bpOf_E_eq]; simp only [blockE, mem_filter, mem_univ, true_and]; exact hlo
      exact disjoint_left.mp bp.disj_AE hi hiE
    have hDisjB : ∀ i ∈ bp.B, ¬ (3 * m + e1Layer cfgR3 n m p.1 ≤ i.val ∧
        i.val < 3 * m + e1Layer cfgR3 n m p.1 + (n - 3 * m - e1Layer cfgR3 n m p.1)) := by
      intro i hi ⟨hlo, _⟩
      have hiE : i ∈ bp.E := by rw [bpOf_E_eq]; simp only [blockE, mem_filter, mem_univ, true_and]; omega
      exact disjoint_left.mp bp.disj_BE hi hiE
    have he1_le : e1Layer cfgR3 n m p.1 ≤ n - 3 * m := by
      unfold e1Layer; dsimp only; split_ifs
      · exact Nat.zero_le _
      · exact le_trans (Nat.sub_le _ _) (Nat.div_le_self _ _)
      · exact Nat.min_le_left _ _
    have hRawA := l5_rawLe_of_disj (heN := by omega) hSumW hDisjA hLA_mem
    have hRawB := l5_rawLe_of_disj (heN := by omega) hSumW hDisjB hLB_mem
    set mask := ∑ x ∈ S, 2 ^ x
    set cs1 := splitCoords m mask true
    set cs2 := splitCoords m mask false
    obtain ⟨hnd1, hnd2, hlt1, hlt2, hdisj12, hcs1_eq, hcs2_eq, _, _⟩ := splitCoords_props hSsub
    have hM1_sub : shiftSub n m blkM cs1.toFinset ⊆ bp.M := by
      rw [bpOf_M_eq]; exact shiftSub_subset_blockFin n m blkM _
    have hM2_eq : bp.M \ shiftSub n m blkM cs1.toFinset = shiftSub n m blkM cs2.toFinset := by
      rw [bpOf_M_eq, hcs1_eq, hcs2_eq]; exact shiftSub_sdiff_eq hblk hSsub
    set a := a0 + 1
    set s_sh := (P - (s0 + (a * ((2 * W) % P)) % P) % P) % P
    set e₁ := e1Layer cfgR3 n m p.1
    set e₂ := n - 3 * m - e₁
    set j₁ := j1Layer cfgR3 m p.1
    set j₂ := j2Layer cfgR3 m p.1
    set L := intervalLen P (l5LayerK m p.1)
    set KL := l5SortNat (l5ExtKeysRaw false W P a (3 * m) e₁ c LA)
    set KR := l5SortNat (l5ExtKeysRaw true W P a (3 * m + e₁) e₂ c LB)
    have hKLperm : KL.Perm (l5ExtKeysRaw false W P a (3 * m) e₁ c LA) := l5SortNat_perm _
    have hKLsort : KL.Pairwise (· ≤ ·) := l5SortNat_sorted _
    have hKLnd : KL.Nodup := (hKLperm.nodup_iff).mpr (l5ExtKeysRaw_nodup _ _ _ _ _ _ _ _)
    have hKRperm : KR.Perm (l5ExtKeysRaw true W P a (3 * m + e₁) e₂ c LB) := l5SortNat_perm _
    have hKRsort : KR.Pairwise (· ≤ ·) := l5SortNat_sorted _
    have hKRnd : KR.Nodup := (hKRperm.nodup_iff).mpr (l5ExtKeysRaw_nodup _ _ _ _ _ _ _ _)
    have hst'_unfold : st' =
        if cap < st.2 then st
        else
          let chunksL := (List.range (2 ^ cs1.length)).flatMap fun xPos =>
            (sigOut (2 ^ m) j₂ cs2).map fun sigW =>
              sideProbeRecs false W Tgt P a s_sh L (3 * m) e₁ (blkM * m) m c LA cs1 KL xPos sigW
          let resL := budgetAccum cap ([], st.2) chunksL
          if cap < resL.2 then (st.1, resL.2)
          else
            let chunksR := (List.range (2 ^ cs2.length)).flatMap fun xPos =>
              (sigOut (2 ^ m) j₁ cs1).map fun sigW =>
                sideProbeRecs true W Tgt P a s_sh L (3 * m + e₁) e₂ (blkM * m) m c LB cs2 KR xPos sigW
            let resR := budgetAccum cap ([], resL.2) chunksR
            if cap < resR.2 then (st.1, resR.2)
            else
              let keySpan := 5 * W + Tgt + 2
              let rCap := resR.1.length + 1
              let J := l5SortNat (jKeysRaw P keySpan resR.1)
              let sliceOf : ℕ → List ℕ := fun i =>
                let kL := (resL.1.getD i (0, 0)).1
                let remL := kL % P
                let lo1 := (J.filter (· < (remL * keySpan) * rCap)).length
                let hi1 := (J.filter (· < (remL * keySpan + kL) * rCap)).length
                let lo2 := (J.filter (· < (remL * keySpan + kL + 1) * rCap)).length
                let hi2 := (J.filter (· < ((remL + 1) * keySpan) * rCap)).length
                (J.drop lo1).take (hi1 - lo1) ++ (J.drop lo2).take (hi2 - lo2)
              let chunksJ := (List.range resL.1.length).map fun i =>
                (joinRangeWords m e₁ e₂ (n - 3 * m) rCap (resL.1.getD i (0, 0)).2 resR.1 (sliceOf i), (sliceOf i).length)
              joinAccum cap (st.1, resR.2) chunksJ := by
      simp only [st', l5TrialStep, hp2]; rfl
    rw [hst'_unfold]
    by_cases hov0 : cap < st.2
    · simp only [hov0, ↓reduceIte]
      exact ⟨hst_t, hst_ft, hst_fc, le_rfl, fun _ h => h, fun _ h => Or.inl h, fun h => absurd h (by omega)⟩
    · simp only [hov0, ↓reduceIte]
      set chunksL := (List.range (2 ^ cs1.length)).flatMap fun xPos =>
        (sigOut (2 ^ m) j₂ cs2).map fun sigW =>
          sideProbeRecs false W Tgt P a s_sh L (3 * m) e₁ (blkM * m) m c LA cs1 KL xPos sigW
      set resL := budgetAccum cap ([], st.2) chunksL
      have hFlatL : chunksL.flatten = sideAllRecs false W Tgt P a s_sh L (3 * m) e₁ (blkM * m) m j₂ c LA cs1 cs2 KL := by
        have hfm : ∀ (ls : List ℕ) (g : ℕ → List (ℕ × ℕ)), (ls.map g).flatten = ls.flatMap g := by
          intro ls g; induction ls with | nil => rfl | cons x xs ih => simp only [List.map_cons, List.flatten_cons, List.flatMap_cons, ih]
        have hfl : ∀ xs : List ℕ, (xs.flatMap fun xPos => (sigOut (2 ^ m) j₂ cs2).map fun sigW =>
            sideProbeRecs false W Tgt P a s_sh L (3 * m) e₁ (blkM * m) m c LA cs1 KL xPos sigW).flatten =
            xs.flatMap fun xPos => (sigOut (2 ^ m) j₂ cs2).flatMap fun sigW =>
              sideProbeRecs false W Tgt P a s_sh L (3 * m) e₁ (blkM * m) m c LA cs1 KL xPos sigW := by
          intro xs; induction xs with | nil => rfl | cons x xs ih => simp only [List.flatMap_cons, List.flatten_append, ih, hfm]
        exact hfl _
      have hPropL := budgetAccum_props cap [] st.2 chunksL hst_t
      have hMonoL := (budgetAccum_len_add_tot_le cap [] st.2 chunksL hst_t).2
      rw [hFlatL] at hPropL
      have hSpecL := sideAllRecs_left_spec (n := n) (m := m) (blkM := blkM) (k := p.1) (W := W) (Tgt := Tgt)
        (P := P) (a := a) (s := s0) c bp (shiftSub n m blkM cs1.toFinset) LA cs1 cs2 KL
        hm3 hblk (bpOf_M_eq n m w) (by omega) hP0 (by omega) hs0_lt hLA_nd hLA_eq
        hnd1 hlt1 rfl hnd2 hlt2 hM2_eq hSumW hKLperm hKLsort hKLnd
      have hLenL_eq : (sideAllRecs false W Tgt P a s_sh L (3 * m) e₁ (blkM * m) m j₂ c LA cs1 cs2 KL).length =
          (l5RetLeft w P bp m p.1 (shiftSub n m blkM S) ((a0 + 1 : ℕ) : ZMod P) (s0 : ZMod P)).card := by
        rw [← hcs1_eq]; exact hSpecL.2.2.2.2
      by_cases hov1 : cap < resL.2
      · simp only [hov1, ↓reduceIte]
        refine ⟨hPropL.2.1, by omega, hst_fc, hMonoL, fun _ h => h, fun _ h => Or.inl h, fun hcost => ?_⟩
        exfalso
        have hleL : st.2 + (sideAllRecs false W Tgt P a s_sh L (3 * m) e₁ (blkM * m) m j₂ c LA cs1 cs2 KL).length ≤ cap := by
          rw [hLenL_eq]; simp only [l5TrialCost, hp2] at hcost; omega
        have htotL : resL.2 = st.2 + (sideAllRecs false W Tgt P a s_sh L (3 * m) e₁ (blkM * m) m j₂ c LA cs1 cs2 KL).length :=
          (hPropL.2.2.2.1 hleL).2
        omega
      · simp only [hov1, ↓reduceIte]
        set chunksR := (List.range (2 ^ cs2.length)).flatMap fun xPos =>
          (sigOut (2 ^ m) j₁ cs1).map fun sigW =>
            sideProbeRecs true W Tgt P a s_sh L (3 * m + e₁) e₂ (blkM * m) m c LB cs2 KR xPos sigW
        set resR := budgetAccum cap ([], resL.2) chunksR
        have hFlatR : chunksR.flatten = sideAllRecs true W Tgt P a s_sh L (3 * m + e₁) e₂ (blkM * m) m j₁ c LB cs2 cs1 KR := by
          have hfm : ∀ (ls : List ℕ) (g : ℕ → List (ℕ × ℕ)), (ls.map g).flatten = ls.flatMap g := by
            intro ls g; induction ls with | nil => rfl | cons x xs ih => simp only [List.map_cons, List.flatten_cons, List.flatMap_cons, ih]
          have hfl : ∀ xs : List ℕ, (xs.flatMap fun xPos => (sigOut (2 ^ m) j₁ cs1).map fun sigW =>
              sideProbeRecs true W Tgt P a s_sh L (3 * m + e₁) e₂ (blkM * m) m c LB cs2 KR xPos sigW).flatten =
              xs.flatMap fun xPos => (sigOut (2 ^ m) j₁ cs1).flatMap fun sigW =>
                sideProbeRecs true W Tgt P a s_sh L (3 * m + e₁) e₂ (blkM * m) m c LB cs2 KR xPos sigW := by
            intro xs; induction xs with | nil => rfl | cons x xs ih => simp only [List.flatMap_cons, List.flatten_append, ih, hfm]
          exact hfl _
        have hPropR := budgetAccum_props cap [] resL.2 chunksR hPropL.2.1
        have hMonoR := (budgetAccum_len_add_tot_le cap [] resL.2 chunksR hPropL.2.1).2
        rw [hFlatR] at hPropR
        have hSpecR := sideAllRecs_right_spec (n := n) (m := m) (blkM := blkM) (k := p.1) (W := W) (Tgt := Tgt)
          (P := P) (a := a) (s := s0) c bp (shiftSub n m blkM cs1.toFinset) LB cs2 cs1 KR
          hm3 hblk (bpOf_M_eq n m w) (by omega) hP0 (by omega) hs0_lt hLB_nd hLB_eq
          hnd2 hlt2 hM2_eq hnd1 hlt1 rfl (fun d h2 h1 => hdisj12 d h1 h2) hSumW hRawB hKRperm hKRsort hKRnd
        have hLenR_eq : (sideAllRecs true W Tgt P a s_sh L (3 * m + e₁) e₂ (blkM * m) m j₁ c LB cs2 cs1 KR).length =
            (l5RetRight w P (Tgt : ℤ) bp m p.1 (shiftSub n m blkM S) ((a0 + 1 : ℕ) : ZMod P) (s0 : ZMod P)).card := by
          rw [← hcs1_eq]; exact hSpecR.2.2.2.2
        by_cases hov2 : cap < resR.2
        · simp only [hov2, ↓reduceIte]
          refine ⟨hPropR.2.1, by omega, hst_fc, hMonoL.trans hMonoR, fun _ h => h, fun _ h => Or.inl h, fun hcost => ?_⟩
          exfalso
          have hleL : st.2 + (sideAllRecs false W Tgt P a s_sh L (3 * m) e₁ (blkM * m) m j₂ c LA cs1 cs2 KL).length ≤ cap := by
            rw [hLenL_eq]; simp only [l5TrialCost, hp2] at hcost; omega
          have hL2 : resL.2 = st.2 + (sideAllRecs false W Tgt P a s_sh L (3 * m) e₁ (blkM * m) m j₂ c LA cs1 cs2 KL).length :=
            (hPropL.2.2.2.1 hleL).2
          have hleR : resL.2 + (sideAllRecs true W Tgt P a s_sh L (3 * m + e₁) e₂ (blkM * m) m j₁ c LB cs2 cs1 KR).length ≤ cap := by
            rw [hL2, hLenL_eq, hLenR_eq]; simp only [l5TrialCost, hp2] at hcost; omega
          have hR2 : resR.2 = resL.2 + (sideAllRecs true W Tgt P a s_sh L (3 * m + e₁) e₂ (blkM * m) m j₁ c LB cs2 cs1 KR).length :=
            (hPropR.2.2.2.1 hleR).2
          omega
        · simp only [hov2, ↓reduceIte]
          have hSubL : ∀ r ∈ resL.1, r ∈ sideAllRecs false W Tgt P a s_sh L (3 * m) e₁ (blkM * m) m j₂ c LA cs1 cs2 KL :=
            fun r hr => by rcases hPropL.2.2.1 r hr with h | h; exact absurd h (List.not_mem_nil); exact h
          have hSubR : ∀ r ∈ resR.1, r ∈ sideAllRecs true W Tgt P a s_sh L (3 * m + e₁) e₂ (blkM * m) m j₁ c LB cs2 cs1 KR :=
            fun r hr => by rcases hPropR.2.2.1 r hr with h | h; exact absurd h (List.not_mem_nil); exact h
          have hst_resR : st.2 ≤ resR.2 := hMonoL.trans hMonoR
          obtain ⟨hJ1, hJ2, hJ3, hJ4, hJ5, hJ6, hJ7⟩ :=
            l5TrialStep_join_aux (n := n) (m := m) (blkM := blkM) (k := p.1) (W := W) (Tgt := Tgt)
              (P := P) (cap := cap) (a0 := a0) (s0 := s0) c LA LB cs1 cs2 KL KR resL.1 resR.1 st.1 resR.2 S
              hm3 hblk (bpOf_M_eq n m w) hP0 ha0_lt hs0_lt hLA_nd hLB_nd hLA_le hLB_le hLA_eq hLB_eq hnd1 hlt1 hnd2 hlt2 hdisj12
              hcs1_eq hM1_sub hM2_eq hSumW hRawA hRawB hKLperm hKLsort hKLnd hKRperm hKRsort hKRnd
              hSubL hSubR (by omega) (by omega) hst_fc
          refine ⟨hJ1, hJ2, hJ3, hst_resR.trans hJ4, hJ5, hJ6, fun hcost => ?_⟩
          simp only [l5TrialCost, hp2] at hcost
          change st.2 + ((l5RetLeft w P bp m p.1 (shiftSub n m blkM S) ((a0 + 1 : ℕ) : ZMod P) (s0 : ZMod P)).card +
            (l5RetRight w P (Tgt : ℤ) bp m p.1 (shiftSub n m blkM S) ((a0 + 1 : ℕ) : ZMod P) (s0 : ZMod P)).card +
            (l5CollPairs w P (Tgt : ℤ) bp m p.1 (shiftSub n m blkM S) ((a0 + 1 : ℕ) : ZMod P) (s0 : ZMod P)).card) ≤ cap at hcost
          have hleL : st.2 + (sideAllRecs false W Tgt P a s_sh L (3 * m) e₁ (blkM * m) m j₂ c LA cs1 cs2 KL).length ≤ cap := by
            rw [hLenL_eq]; omega
          obtain ⟨hEqL, hTotL⟩ := hPropL.2.2.2.1 hleL
          have hleR : resL.2 + (sideAllRecs true W Tgt P a s_sh L (3 * m + e₁) e₂ (blkM * m) m j₁ c LB cs2 cs1 KR).length ≤ cap := by
            rw [hTotL, hLenL_eq, hLenR_eq]; omega
          obtain ⟨hEqR, hTotR⟩ := hPropR.2.2.2.1 hleR
          have hColl_eq : (l5CollPairs (fun i => (c i.val : ℤ)) P (Tgt : ℤ) (bpOf n m fun i => (c i.val : ℤ)) m p.1
              (shiftSub n m blkM S) ((a0 + 1 : ℕ) : ZMod P) (s0 : ZMod P)).card =
              (l5CollPairs w P (Tgt : ℤ) bp m p.1 (shiftSub n m blkM S) ((a0 + 1 : ℕ) : ZMod P) (s0 : ZMod P)).card := rfl
          obtain ⟨hTotJ, hCompJ⟩ := hJ7 (by simpa only [List.nil_append] using hEqL)
            (by simpa only [List.nil_append] using hEqR)
            (by rw [hColl_eq, hTotR, hTotL, hLenL_eq, hLenR_eq]; omega)
          refine ⟨by rw [hTotJ, hColl_eq, hTotR, hTotL, hLenL_eq, hLenR_eq]; simp only [l5TrialCost, hp2]; omega, ?_⟩
          intro S' a0' s0' hsome cl hcl
          rw [Option.some.injEq, Prod.mk.injEq, Prod.mk.injEq] at hsome
          obtain ⟨rfl, rfl, rfl⟩ := hsome
          exact hCompJ cl hcl

/-- `l5EvalR3` satisfies `L5EvalSpec` unconditionally for `Liu5/StageErr.l5Stage_err_R3`. -/
theorem l5EvalR3_spec {n W Tgt P cap : ℕ} [NeZero P]
    (hn : 100000 ≤ n) (hP : 2 ^ Liu5.L0R3 n ≤ P)
    (c : ℕ → ℕ) (LA LB : List ℕ)
    (hSumW : ∑ j ∈ range n, c j ≤ W)
    (hLA_nd : LA.Nodup) (hLB_nd : LB.Nodup)
    (hLA_le : LA.length ≤ 2 ^ mBlock cfgR3 n) (hLB_le : LB.length ≤ 2 ^ mBlock cfgR3 n)
    (hLA_mem : ∀ x : ℕ, x ∈ LA ↔ (x : ℤ) ∈ sumSet (fun i : Fin n => (c i.val : ℤ)) (bpOf n (mBlock cfgR3 n) (fun i => (c i.val : ℤ))).A)
    (hLB_mem : ∀ x : ℕ, x ∈ LB ↔ (x : ℤ) ∈ sumSet (fun i : Fin n => (c i.val : ℤ)) (bpOf n (mBlock cfgR3 n) (fun i => (c i.val : ℤ))).B) :
    let m := mBlock cfgR3 n
    let w : Fin n → ℤ := fun i => (c i.val : ℤ)
    let bp := bpOf n m w
    let blkM := bpMIdx n m w
    L5EvalSpec w P (Tgt : ℤ) bp m blkM cap (l5EvalR3 n blkM W Tgt P cap c LA LB) := by
  intro m w bp blkM
  have hm_eq : m = 31909 * n / 100000 := rfl
  have hm3 : 3 * m ≤ n := by omega
  have hfold_valid : ∀ (ds : List (ℕ × Option (Finset ℕ × ℕ × ℕ))) (st0 : List ℕ × ℕ),
      l5DsValid n P ds →
      st0.2 ≤ cap + 1 → st0.1.length ≤ st0.2 → st0.1.length ≤ cap →
      (∀ cw ∈ st0.1, ClWordValid n m LA LB cw ∧ decodeClWord n m blkM LA LB cw ∈ aliasClasses w P (Tgt : ℤ) bp) →
      let st' := ds.foldl (l5TrialStep n m blkM W Tgt P cap c LA LB) st0
      st'.2 ≤ cap + 1 ∧ st'.1.length ≤ st'.2 ∧ st'.1.length ≤ cap ∧
      (∀ cw ∈ st0.1, cw ∈ st'.1) ∧
      (∀ cw ∈ st'.1, ClWordValid n m LA LB cw ∧ decodeClWord n m blkM LA LB cw ∈ aliasClasses w P (Tgt : ℤ) bp) ∧
      (st0.2 + l5TotalCost w P (Tgt : ℤ) bp m blkM ds ≤ cap →
        st'.2 = st0.2 + l5TotalCost w P (Tgt : ℤ) bp m blkM ds ∧
        ∀ p ∈ ds, ∀ S a0 s0, p.2 = some (S, a0, s0) →
          ∀ cl ∈ l5TrialFound w P (Tgt : ℤ) bp m p.1 (shiftSub n m blkM S) ((a0 + 1 : ℕ) : ZMod P) (s0 : ZMod P),
            ∃ cw ∈ st'.1, decodeClWord n m blkM LA LB cw = cl) := by
    intro ds
    induction ds with
    | nil =>
      intro st0 _ ht hft hfc hgood
      exact ⟨ht, hft, hfc, fun _ h => h, hgood,
        fun _ => ⟨by simp [l5TotalCost], fun _ hp => absurd hp List.not_mem_nil⟩⟩
    | cons p rest ih =>
      intro st0 hval ht hft hfc hgood
      have hpv := hval p List.mem_cons_self
      have hrv : l5DsValid n P rest := fun q hq => hval q (List.mem_cons_of_mem _ hq)
      obtain ⟨ht1, hft1, hfc1, _, hsub1, hgood1, hcomp1⟩ :=
        l5TrialStep_props hn hP c LA LB hSumW hLA_nd hLB_nd hLA_le hLB_le hLA_mem hLB_mem
          ht hft hfc hpv.1 hpv.2
      have hgood1' : ∀ cw ∈ (l5TrialStep n m blkM W Tgt P cap c LA LB st0 p).1,
          ClWordValid n m LA LB cw ∧ decodeClWord n m blkM LA LB cw ∈ aliasClasses w P (Tgt : ℤ) bp := by
        intro cw hcw; rcases hgood1 cw hcw with h | h; exact hgood cw h; exact h
      obtain ⟨ht2, hft2, hfc2, hsub2, hgood2, hcomp2⟩ :=
        ih (l5TrialStep n m blkM W Tgt P cap c LA LB st0 p) hrv ht1 hft1 hfc1 hgood1'
      refine ⟨ht2, hft2, hfc2, fun cw hcw => hsub2 cw (hsub1 cw hcw), hgood2, fun hcost => ?_⟩
      have hcost_cons : l5TotalCost w P (Tgt : ℤ) bp m blkM (p :: rest) =
          l5TrialCost w P (Tgt : ℤ) bp m blkM p.1 p.2 + l5TotalCost w P (Tgt : ℤ) bp m blkM rest := rfl
      rw [hcost_cons] at hcost ⊢
      obtain ⟨ht1_eq, hcl1⟩ := hcomp1 (by change st0.2 + l5TrialCost w P (Tgt : ℤ) bp m blkM p.1 p.2 ≤ cap; omega)
      change (l5TrialStep n m blkM W Tgt P cap c LA LB st0 p).2 =
          st0.2 + l5TrialCost w P (Tgt : ℤ) bp m blkM p.1 p.2 at ht1_eq
      obtain ⟨ht2_eq, hcl2⟩ := hcomp2 (by omega)
      refine ⟨by simp only [List.foldl_cons]; rw [ht2_eq, ht1_eq]; omega, fun q hq S a0 s0 hsome cl hcl => ?_⟩
      rcases List.mem_cons.mp hq with rfl | hqr
      · obtain ⟨cw, hcw, hdec⟩ := hcl1 S a0 s0 hsome cl hcl
        exact ⟨cw, hsub2 cw hcw, hdec⟩
      · exact hcl2 q hqr S a0 s0 hsome cl hcl
  have hfold_fallback : ∀ (ds : List (ℕ × Option (Finset ℕ × ℕ × ℕ))) (acc0 : Finset (AliasCl n)),
      acc0 ⊆ aliasClasses w P (Tgt : ℤ) bp →
      let res := ds.foldl (fun acc p => match p.2 with
        | none => acc
        | some (S, a0, s0) =>
          acc ∪ l5TrialFound w P (Tgt : ℤ) bp m p.1 (shiftSub n m blkM S) ((a0 + 1 : ℕ) : ZMod P) (s0 : ZMod P)) acc0
      res ⊆ aliasClasses w P (Tgt : ℤ) bp ∧ acc0 ⊆ res ∧
      (∀ p ∈ ds, ∀ S a0 s0, p.2 = some (S, a0, s0) →
        l5TrialFound w P (Tgt : ℤ) bp m p.1 (shiftSub n m blkM S) ((a0 + 1 : ℕ) : ZMod P) (s0 : ZMod P) ⊆ res) := by
    intro ds
    induction ds with
    | nil => intro acc0 hsub; exact ⟨hsub, Subset.rfl, fun _ hp => absurd hp List.not_mem_nil⟩
    | cons p rest ih =>
      intro acc0 hsub
      dsimp only [List.foldl_cons]
      rcases hp2 : p.2 with _ | ⟨S, a0, s0⟩
      · obtain ⟨h1, h2, h3⟩ := ih acc0 hsub
        exact ⟨h1, h2, fun q hq => by
          rcases List.mem_cons.mp hq with rfl | hqr
          · intro _ _ _ hs; rw [hp2] at hs; simp at hs
          · exact h3 q hqr⟩
      · have hM1 : shiftSub n m blkM S ⊆ bp.M := by rw [bpOf_M_eq]; exact shiftSub_subset_blockFin n m blkM S
        have hsub1 : acc0 ∪ l5TrialFound w P (Tgt : ℤ) bp m p.1 (shiftSub n m blkM S) ((a0 + 1 : ℕ) : ZMod P) (s0 : ZMod P) ⊆
            aliasClasses w P (Tgt : ℤ) bp :=
          union_subset hsub (l5TrialFound_subset_aliasClasses w P (Tgt : ℤ) bp m p.1 _ hM1 (bpOf_E_eq n m w) _ _)
        obtain ⟨h1, h2, h3⟩ := ih _ hsub1
        refine ⟨h1, subset_union_left.trans h2, fun q hq S' a0' s0' hs => ?_⟩
        rcases List.mem_cons.mp hq with rfl | hqr
        · rw [hp2, Option.some.injEq, Prod.mk.injEq, Prod.mk.injEq] at hs
          obtain ⟨rfl, rfl, rfl⟩ := hs
          exact subset_union_right.trans h2
        · exact h3 q hqr S' a0' s0' hs
  constructor
  · intro ds
    unfold l5EvalR3; dsimp only
    split_ifs with hv
    · intro cl hcl
      obtain ⟨cw, hcw, rfl⟩ := mem_image.mp hcl
      have hprops := hfold_valid ds ([], 0) hv (Nat.zero_le _) le_rfl (Nat.zero_le _) (fun _ h => absurd h List.not_mem_nil)
      exact (hprops.2.2.2.2.1 cw (List.mem_toFinset.mp hcw)).2
    · exact (hfold_fallback ds ∅ (empty_subset _)).1
  · intro ds hcost p hp S a0 s0 hsome cl hcl
    unfold l5EvalR3; dsimp only
    split_ifs with hv
    · have hprops := hfold_valid ds ([], 0) hv (Nat.zero_le _) le_rfl (Nat.zero_le _) (fun _ h => absurd h List.not_mem_nil)
      obtain ⟨cw, hcw, hdec⟩ := (hprops.2.2.2.2.2 (by simpa using hcost)).2 p hp S a0 s0 hsome cl hcl
      exact mem_image.mpr ⟨cw, List.mem_toFinset.mpr hcw, hdec⟩
    · exact (hfold_fallback ds ∅ (empty_subset _)).2.2 p hp S a0 s0 hsome hcl

private theorem l5_runP_drawTrial_eq {w : ℕ} (P m m₁ Ka : ℕ) (ρw : ℕ → BitVec w) (pos : ℕ) :
    runP (l5DrawTrial (w := w) P m m₁ Ka) ρw pos =
      match runP (pickSub (w := w) (range m) m₁ Ka) ρw pos with
      | (none, q1) => (none, q1)
      | (some S, q1) =>
        match runP (unifCapped (w := w) (P - 1) (bitsFor (P - 1)) Ka) ρw q1 with
        | (none, q2) => (none, q2)
        | (some a0, q2) =>
          match runP (unifCapped (w := w) P (bitsFor P) Ka) ρw q2 with
          | (none, q3) => (none, q3)
          | (some s0, q3) => (some (S, a0, s0), q3) := by
  unfold l5DrawTrial
  rw [runP_bind]
  rcases h1 : runP (pickSub (w := w) (range m) m₁ Ka) ρw pos with ⟨_ | S, q1⟩
  · simp [runP_ret]
  · dsimp only
    rw [runP_bind]
    rcases h2 : runP (unifCapped (w := w) (P - 1) (bitsFor (P - 1)) Ka) ρw q1 with ⟨_ | a0, q2⟩
    · simp [runP_ret]
    · dsimp only
      rw [runP_bind]
      rcases h3 : runP (unifCapped (w := w) P (bitsFor P) Ka) ρw q2 with ⟨_ | s0, q3⟩ <;> simp [runP_ret]

private theorem l5_runP_pickSub_card {w : ℕ} (ρ : ℕ → BitVec w) :
    ∀ (m₁ : ℕ) (G : Finset ℕ) (K p : ℕ) (S : Finset ℕ),
      (runP (pickSub (w := w) G m₁ K) ρ p).1 = some S → S.card = m₁
  | 0, G, _, _, S, h => by simp [pickSub, runP_ret] at h; subst h; simp
  | m₁ + 1, G, K, p, S, h => by
    unfold pickSub at h
    rw [runP_bind] at h
    rcases hd : runP (unifCapped (w := w) G.card (bitsFor G.card) K) ρ p with ⟨_ | d, q⟩
    · simp [hd, runP_ret] at h
    · simp only [hd] at h
      rw [runP_bind] at h
      rcases hs : runP (pickSub (w := w) (G.erase (nth G d)) m₁ K) ρ q with ⟨_ | T, q2⟩
      · simp [hs, runP_ret] at h
      · simp only [hs, runP_ret, Option.map_some, Option.some.injEq] at h
        subst h
        have hTsub := l5_runP_pickSub_subset ρ m₁ (G.erase (nth G d)) K q T (by rw [hs])
        have hTcard := l5_runP_pickSub_card ρ m₁ (G.erase (nth G d)) K q T (by rw [hs])
        have hnot : nth G d ∉ T := fun hm => (mem_erase.mp (hTsub hm)).1 rfl
        rw [card_insert_of_notMem hnot, hTcard]

private theorem l5_drawTrial_some_props {w : ℕ} {P m m₁ Ka : ℕ} (ρw : ℕ → BitVec w) (q : ℕ)
    {S : Finset ℕ} {a0 s0 : ℕ}
    (hsome : (runP (l5DrawTrial (w := w) P m m₁ Ka) ρw q).1 = some (S, a0, s0)) :
    S ⊆ range m ∧ S.card = m₁ ∧ a0 < P - 1 ∧ s0 < P := by
  rw [l5_runP_drawTrial_eq] at hsome
  rcases hpk : runP (pickSub (w := w) (range m) m₁ Ka) ρw q with ⟨_ | S', q1⟩
  · simp [hpk] at hsome
  · simp only [hpk] at hsome
    rcases ha0 : runP (unifCapped (w := w) (P - 1) (bitsFor (P - 1)) Ka) ρw q1 with ⟨_ | a0', q2⟩
    · simp [ha0] at hsome
    · simp only [ha0] at hsome
      rcases hs0 : runP (unifCapped (w := w) P (bitsFor P) Ka) ρw q2 with ⟨_ | s0', q3⟩
      · simp [hs0] at hsome
      · simp only [hs0, Option.some.injEq, Prod.mk.injEq] at hsome
        obtain ⟨rfl, rfl, rfl⟩ := hsome
        exact ⟨l5_runP_pickSub_subset ρw _ _ Ka q S' (by rw [hpk]),
          l5_runP_pickSub_card ρw _ _ Ka q S' (by rw [hpk]),
          l5_runP_unifCapped_lt ρw (P - 1) _ Ka q1 a0' (by rw [ha0]),
          l5_runP_unifCapped_lt ρw P _ Ka q2 s0' (by rw [hs0])⟩

private theorem l5_seqL_valid_aux {w : ℕ} {P m Ka : ℕ} {act : ℕ → Prop} {fm : ℕ → ℕ}
    (ρw : ℕ → BitVec w) (L : List ℕ) (q : ℕ) (hall : ∀ k ∈ L, act k) :
    ∀ p ∈ (runP (seqL L fun k => l5DrawTrial P m (fm k) Ka) ρw q).1,
      act p.1 ∧ ∀ S a0 s0, p.2 = some (S, a0, s0) →
        S ⊆ range m ∧ S.card = fm p.1 ∧ a0 < P - 1 ∧ s0 < P := by
  induction L generalizing q with
  | nil => intro p hp; simp [seqL] at hp
  | cons k rest ih =>
    intro p hp
    rw [runP_seqL_cons] at hp
    rcases List.mem_cons.mp hp with hp_eq | hmem
    · have hp1 : p.1 = k := congrArg Prod.fst hp_eq
      have hp2 : p.2 = (runP (l5DrawTrial P m (fm k) Ka) ρw q).1 := congrArg Prod.snd hp_eq
      rw [hp1, hp2]
      exact ⟨hall k List.mem_cons_self, fun S a0 s0 hsome => l5_drawTrial_some_props ρw q hsome⟩
    · exact ih _ (fun j hj => hall j (List.mem_cons_of_mem _ hj)) p hmem

/-- Every sequence drawn from `seqL (l5ScheduleR3 n NM) (l5DrawTrial ...)` is automatically `l5DsValid`. -/
theorem runP_seqL_l5ScheduleR3_valid {w n P NM Ka : ℕ} (_hP : 2 ≤ P)
    (hNM : 2 ^ (mBlock cfgR3 n - 18 * n / 1000) < NM)
    (ρw : ℕ → BitVec w) (pos : ℕ) :
    l5DsValid n P (runP (seqL (l5ScheduleR3 n NM) fun k =>
      l5DrawTrial P (mBlock cfgR3 n) (m1Layer cfgR3 (mBlock cfgR3 n) k) Ka) ρw pos).1 :=
  l5_seqL_valid_aux (m := mBlock cfgR3 n) (act := activeLayerR3 n)
    (fm := m1Layer cfgR3 (mBlock cfgR3 n)) ρw (l5ScheduleR3 n NM) pos fun k hk => by
    simp only [l5ScheduleR3, l5ActiveLayersR3, List.mem_flatMap, List.mem_filter, List.mem_range,
      decide_eq_true_eq, List.mem_replicate] at hk
    obtain ⟨k', ⟨hk'lt, hk'NM⟩, _, rfl⟩ := hk
    exact ⟨Nat.lt_succ_iff.mp hk'lt, (lt_of_lt_of_le hNM hk'NM).le⟩

/-! ## 4. Word-RAM Stage Commands (`l5LayerParamsC`, `l5TrialBodyC`, `l5TrialC`, `l5LayerC`, `l5StageC`) -/

/-- Compute per-layer `cfgR3` parameters (`l5m1, l5m2, l5j1, l5j2, l5e1, l5e2, l5LayK, l5Len, l5Rk`)
for active layer `l5K`. -/
def l5LayerParamsC : Cm :=
  .seq (.asg l5T0 (.bin .sub (.bin .mul (.k 982337) (.r l5m)) (.bin .mul (.k 1000000) (.r l5K))))
  (.seq (.asg l5m1 (.bin .div (.bin .add (.bin .mul (.k 2) (.r l5T0)) (.k 964674)) (.k 1929348)))
  (.seq (.asg l5m2 (.bin .sub (.r l5m) (.r l5m1)))
  (.seq (.asg l5j1 (.bin .div (.bin .mul (.bin .add (.r l5m1) (.k 1)) (.k 17663)) (.k 1000000)))
  (.seq (.asg l5j2 (.bin .sub (.bin .add (.r l5j1) (.r l5m2)) (.r l5K)))
  (.seq (.asg l5T0 (.bin .mul (.k 2) (.r l5m1)))
  (.seq (.asg l5T1 (.bin .div (.r l5f) (.k 2)))
  (.seq (.ite (.r l5T0) (.r l5m)
          (.seq (.asg l5T2 (.bin .div (.bin .mul (.k 85423) (.bin .sub (.r l5m) (.r l5T0))) (.k 200000)))
          (.seq (.asg l5T3 (.bin .add (.r l5T1) (.r l5T2)))
                (.ite (.r l5T3) (.r l5f) (.asg l5e1 (.r l5T3)) (.asg l5e1 (.r l5f)))))
          (.seq (.asg l5T2 (.bin .div (.bin .mul (.k 85423) (.bin .sub (.r l5T0) (.r l5m))) (.k 200000)))
                (.ite (.r l5T2) (.r l5T1) (.asg l5e1 (.bin .sub (.r l5T1) (.r l5T2))) (.asg l5e1 (.k 0)))))
  (.seq (.asg l5e2 (.bin .sub (.r l5f) (.r l5e1)))
  (.seq (.asg l5T0 (.bin .add (.r l5m) (.k 1)))
  (.seq (.asg l5T1 (.ld aL5Bin (.bin .add (.bin .mul (.r l5m1) (.r l5T0)) (.r l5j1))))
  (.seq (.asg l5T2 (.ld aL5Bin (.bin .add (.bin .mul (.r l5m2) (.r l5T0)) (.r l5j2))))
  (.seq (.asg l5LayK (.bin .mul (.r l5T1) (.r l5T2)))
  (.seq (.asg l5Len (.bin .div (.bin .sub (.bin .add (.r l5P) (.r l5LayK)) (.k 1)) (.r l5LayK)))
  (.seq (.asg l5T3 (.ld aL5Bin (.bin .add (.bin .mul (.r l5m) (.r l5T0)) (.r l5K))))
  (.seq (.asg l5T4 (.bin .add (.r l5N) (.k 1)))
        (.asg l5Rk (.bin .div (.bin .sub (.bin .add (.bin .mul (.bin .mul (.bin .mul (.k 64) (.r l5T4)) (.r l5T4)) (.r l5T3)) (.r l5NM)) (.k 1)) (.r l5NM))))))))))))))))))

/-- Trial setup: compute `l5A, l5S, l5Ssh` and split `l5M1` into `aL5M1 / aL5M2`. -/
def l5TrialSetupC : Cm :=
  .seq (.asg l5A (.bin .add (.r l5A0) (.k 1)))
  (.seq (.asg l5S (.r l5S0))
  (.seq (.asg l5T0 (.bin .rem (.bin .add (.r l5S) (.bin .rem (.bin .mul (.r l5A) (.bin .rem (.bin .mul (.k 2) (.r l5Wtot)) (.r l5P))) (.r l5P))) (.r l5P)))
  (.seq (.asg l5Ssh (.bin .rem (.bin .sub (.r l5P) (.r l5T0)) (.r l5P)))
        l5SplitMC)))

/-- Left side invocation for one trial. -/
def l5TrialLeftC : Cm :=
  .seq (.asg l5T0 (.r l5NA))
  (.seq (.asg l5T1 (.bin .mul (.k 3) (.r l5m)))
  (.seq (.asg l5T2 (.r l5e1))
  (.seq (.asg l5T3 (.r l5m1))
  (.seq (.asg l5T4 (.r l5m2))
  (.seq (.asg l5T5 (.r l5j2))
        (l5SideC false aL5SumA aL5M1 aL5M2 aL5RLKey aL5RLDat l5LenL))))))

/-- Right side parameter load prefix. -/
def l5TrialRightPreCmd : Cm :=
  .seq (.asg l5T0 (.r l5NB))
  (.seq (.asg l5T1 (.bin .add (.bin .mul (.k 3) (.r l5m)) (.r l5e1)))
  (.seq (.asg l5T2 (.r l5e2))
  (.seq (.asg l5T3 (.r l5m2))
  (.seq (.asg l5T4 (.r l5m1))
        (.asg l5T5 (.r l5j1))))))

/-- Right side invocation for one trial. -/
def l5TrialRightC : Cm :=
  .seq l5TrialRightPreCmd
       (l5SideC true aL5SumB aL5M2 aL5M1 aL5RRKey aL5RRDat l5LenR)

/-- Trial body executed when draw succeeded (`0 < l5DrOK`) and budget has not yet overflowed (`l5Tot ≤ l5Cap`). -/
def l5TrialBodyC : Cm :=
  .seq l5TrialSetupC
  (.seq l5TrialLeftC
        (.ite (.r l5Cap) (.r l5Tot) .skip
          (.seq l5TrialRightC
                (.ite (.r l5Cap) (.r l5Tot) .skip l5JoinC))))

/-- One trial: ALWAYS draws via `l5DrawC` (tape sync), then runs `l5TrialBodyC` iff `0 < l5DrOK ∧ l5Tot ≤ l5Cap`. -/
def l5TrialC : Cm :=
  .seq l5DrawC
       (.ite (.k 0) (.r l5DrOK)
         (.ite (.r l5Cap) (.r l5Tot) .skip l5TrialBodyC)
         .skip)

/-- One layer `l5K ∈ [0, m]`: skips if `(m + 1) * C(m, k) < NM`, else runs `l5LayerParamsC` and `l5Rk` trials. -/
def l5LayerC : Cm :=
  .seq (.asg l5T0 (.bin .mul (.bin .add (.r l5m) (.k 1))
                    (.ld aL5Bin (.bin .add (.bin .mul (.r l5m) (.bin .add (.r l5m) (.k 1))) (.r l5K)))))
       (.ite (.r l5T0) (.r l5NM) .skip
         (.seq l5LayerParamsC (.rep l5Tr l5Rk l5TrialC)))

/-- Dedicated outer layer-loop bound register (unused by `l5LayerC`). -/
scoped notation "l5KMax" => (1458 : ℕ)

/-- Complete Liu §5 oriented-join stage command for one target `l5Tgt`. -/
def l5StageC : Cm :=
  .seq (.asg l5Tot (.k 0))
  (.seq (.asg l5Fnd (.k 0))
  (.seq (.asg l5KMax (.bin .add (.r l5m) (.k 1)))
        (.rep l5K l5KMax l5LayerC)))

theorem l5StageC_wfB : wfcB 2300 l5StageC = true := by decide +kernel

/-! ## 5. Word-RAM Execution Proofs (`l5LayerParamsC_den` .. `l5StageC_den`) -/

section StageExec
variable {E : Env}

private theorem cc_le_two_mul : ∀ k v, v < 2 ^ k → cc v ≤ 2 * k + 1
  | 0, 0, _ => by rw [cc]
  | 0, v + 1, hv => by simp at hv
  | k + 1, 0, _ => by rw [cc]; simp
  | k + 1, v + 1, hv => by
    have hdiv : (v + 1) / 2 < 2 ^ k := by rw [pow_succ] at hv; omega
    have ih := cc_le_two_mul k ((v + 1) / 2) hdiv
    rw [cc]; split_ifs <;> omega

private theorem cc_consts_le :
    cc 1 ≤ 3 ∧ cc 2 ≤ 5 ∧ cc 64 ≤ 15 ∧ cc 17663 ≤ 31 ∧ cc 85423 ≤ 37 ∧
    cc 964674 ≤ 41 ∧ cc 982337 ≤ 41 ∧ cc 1000000 ≤ 41 ∧ cc 1929348 ≤ 43 ∧ cc 200000 ≤ 37 :=
  ⟨(cc_le_two_mul 1 1 (by norm_num)).trans (by norm_num),
   (cc_le_two_mul 2 2 (by norm_num)).trans (by norm_num),
   (cc_le_two_mul 7 64 (by norm_num)).trans (by norm_num),
   (cc_le_two_mul 15 17663 (by norm_num)).trans (by norm_num),
   (cc_le_two_mul 18 85423 (by norm_num)).trans (by norm_num),
   (cc_le_two_mul 20 964674 (by norm_num)).trans (by norm_num),
   (cc_le_two_mul 20 982337 (by norm_num)).trans (by norm_num),
   (cc_le_two_mul 20 1000000 (by norm_num)).trans (by norm_num),
   (cc_le_two_mul 21 1929348 (by norm_num)).trans (by norm_num),
   (cc_le_two_mul 18 200000 (by norm_num)).trans (by norm_num)⟩

private theorem poly5_le_two_pow_div10 (t : ℕ) (ht : 100000 ≤ t) : 100000 * (t + 1) ^ 5 ≤ 2 ^ (t / 10) := by
  have hpow : ∀ s : ℕ, 100 ≤ s → 100000 * (1000 * s + 1001) ^ 5 ≤ 2 ^ (100 * s) := by
    intro s hs
    induction s, hs using Nat.le_induction with
    | base =>
      have hbase : 100000 * (1000 * 100 + 1001) ^ 5 ≤ 2 ^ 105 := by norm_num
      have hexp : 2 ^ 105 ≤ 2 ^ (100 * 100) := Nat.pow_le_pow_right (by decide : 0 < 2) (by decide : 105 ≤ 100 * 100)
      exact hbase.trans hexp
    | succ s hs ih =>
      have h1 : 2 ^ (100 * (s + 1)) = 2 ^ (100 * s) * 2 ^ 100 := by
        rw [show 100 * (s + 1) = 100 * s + 100 by omega, pow_add]
      have h2 : 1000 * (s + 1) + 1001 ≤ 2 * (1000 * s + 1001) := by omega
      have h3 : (1000 * (s + 1) + 1001) ^ 5 ≤ 32 * (1000 * s + 1001) ^ 5 := by
        calc (1000 * (s + 1) + 1001) ^ 5 ≤ (2 * (1000 * s + 1001)) ^ 5 := Nat.pow_le_pow_left h2 5
          _ = 32 * (1000 * s + 1001) ^ 5 := by ring
      have h4 : 32 ≤ 2 ^ 100 := le_trans (by decide : 32 ≤ 2 ^ 5) (Nat.pow_le_pow_right (by decide : 0 < 2) (by decide : 5 ≤ 100))
      calc 100000 * (1000 * (s + 1) + 1001) ^ 5
          ≤ 32 * (100000 * (1000 * s + 1001) ^ 5) := by
            have := Nat.mul_le_mul_left 100000 h3
            linarith [show 100000 * (32 * (1000 * s + 1001) ^ 5) = 32 * (100000 * (1000 * s + 1001) ^ 5) by ring]
        _ ≤ 2 ^ 100 * 2 ^ (100 * s) := Nat.mul_le_mul h4 ih
        _ = 2 ^ (100 * (s + 1)) := by rw [h1, mul_comm]
  have hst := hpow (t / 1000) (by omega)
  have htle : t + 1 ≤ 1000 * (t / 1000) + 1001 := by omega
  have hmul : 100000 * (t + 1) ^ 5 ≤ 100000 * (1000 * (t / 1000) + 1001) ^ 5 :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_left htle 5)
  exact hmul.trans (hst.trans (Nat.pow_le_pow_right (by decide) (by omega)))

private theorem quad_le_two_pow_div10 (t : ℕ) (ht : 100000 ≤ t) : 65 * (t + 1) * (t + 1) ≤ 2 ^ (t / 10) := by
  have h1 := poly5_le_two_pow_div10 t ht
  have h2 : (t + 1) * (t + 1) ≤ (t + 1) ^ 5 := by
    have : (t + 1) ^ 2 ≤ (t + 1) ^ 5 := Nat.pow_le_pow_right (by omega) (by omega)
    rw [sq] at this; exact this
  have h3 : 65 * ((t + 1) * (t + 1)) ≤ 100000 * (t + 1) ^ 5 := Nat.mul_le_mul (by omega) h2
  rw [mul_assoc]; exact h3.trans h1

private def l5LayerE1Cmd : Cm :=
  .ite (.r l5T0) (.r l5m)
    (.seq (.asg l5T2 (.bin .div (.bin .mul (.k 85423) (.bin .sub (.r l5m) (.r l5T0))) (.k 200000)))
    (.seq (.asg l5T3 (.bin .add (.r l5T1) (.r l5T2)))
          (.ite (.r l5T3) (.r l5f) (.asg l5e1 (.r l5T3)) (.asg l5e1 (.r l5f)))))
    (.seq (.asg l5T2 (.bin .div (.bin .mul (.k 85423) (.bin .sub (.r l5T0) (.r l5m))) (.k 200000)))
          (.ite (.r l5T2) (.r l5T1) (.asg l5e1 (.bin .sub (.r l5T1) (.r l5T2))) (.asg l5e1 (.k 0))))

private theorem l5LayerE1C_den (n m m₁ f k : ℕ) (σ7 : St)
    (hm_eq : m = 31909 * n / 100000) (hf_eq : f = n - 3 * m) (hm1_eq : m₁ = m1Layer cfgR3 m k)
    (hm1 : m₁ ≤ m) (h2_100 : 2 ^ 100 < 2 ^ E.w) (h100k_n : 4000000 * n < 2 ^ E.w)
    (h7_m : σ7.reg l5m = m) (h7_f : σ7.reg l5f = f) (h7_T0 : σ7.reg l5T0 = 2 * m₁) (h7_T1 : σ7.reg l5T1 = f / 2) :
    ∃ σ8 c8, den E l5LayerE1Cmd σ7 = (.ok σ8, c8) ∧ c8 ≤ 120 ∧
      σ8.reg l5e1 = e1Layer cfgR3 n m k ∧ (∀ y, y ≠ l5T2 → y ≠ l5T3 → y ≠ l5e1 → σ8.reg y = σ7.reg y) ∧
      σ8.arr = σ7.arr ∧ σ8.pos = σ7.pos := by
  have eT0 : ev E σ7 (.r l5T0) = 2 * m₁ := by simp [ev, h7_T0, Nat.mod_eq_of_lt (by omega : 2 * m₁ < 2 ^ E.w)]
  have em7 : ev E σ7 (.r l5m) = m := by simp [ev, h7_m, Nat.mod_eq_of_lt (by omega : m < 2 ^ E.w)]
  by_cases hlt : 2 * m₁ < m
  · set sh := 85423 * (m - 2 * m₁) / 200000
    set τa := σ7.set l5T2 sh
    have da : den E (.asg l5T2 (.bin .div (.bin .mul (.k 85423) (.bin .sub (.r l5m) (.r l5T0))) (.k 200000))) σ7 = (.ok τa, _) :=
      al_asg rfl (by
        simp only [ev, h7_m, h7_T0, Nat.mod_eq_of_lt (by omega : 85423 < 2 ^ E.w),
          Nat.mod_eq_of_lt (by omega : m < 2 ^ E.w), Nat.mod_eq_of_lt (by omega : 2 * m₁ < 2 ^ E.w),
          Nat.mod_eq_of_lt (by omega : 200000 < 2 ^ E.w)]
        rw [opv_sub (by omega) (by omega), opv_mul (by omega), opv_div, Nat.mod_eq_of_lt (by omega)])
    set τb := τa.set l5T3 (f / 2 + sh)
    have db : den E (.asg l5T3 (.bin .add (.r l5T1) (.r l5T2))) τa = (.ok τb, 4) := by
      simpa [ecost] using al_asg (E := E) (σ := τa) (x := l5T3) (e := .bin .add (.r l5T1) (.r l5T2)) (v := f / 2 + sh) rfl (by
        simp only [ev, τa, St.set_reg, show l5T1 ≠ l5T2 by decide, ↓reduceIte, h7_T1,
          Nat.mod_eq_of_lt (by omega : f / 2 < 2 ^ E.w), Nat.mod_eq_of_lt (by omega : sh < 2 ^ E.w)]
        rw [opv_add (by omega), Nat.mod_eq_of_lt (by omega)])
    have eT3 : ev E τb (.r l5T3) = f / 2 + sh := by simp [ev, τb, Nat.mod_eq_of_lt (by omega : f / 2 + sh < 2 ^ E.w)]
    have ef_b : ev E τb (.r l5f) = f := by simp [ev, τb, τa, h7_f, Nat.mod_eq_of_lt (by omega : f < 2 ^ E.w)]
    have he1_val : e1Layer cfgR3 n m k = min f (f / 2 + sh) := by
      unfold e1Layer; rw [← hf_eq, ← hm1_eq]; dsimp only [cfgR3]
      simp only [show ¬ (2 * m₁ ≥ m) by omega, ↓reduceIte]; rfl
    by_cases hmin : f / 2 + sh < f
    · set τc := τb.set l5e1 (f / 2 + sh)
      have dc : den E (.asg l5e1 (.r l5T3)) τb = (.ok τc, 2) :=
        al_asg rfl (by simp [ev, τb, Nat.mod_eq_of_lt (by omega : f / 2 + sh < 2 ^ E.w)])
      have dbr := l5_den_ite_t (s2 := .asg l5e1 (.r l5f)) (rfl : sf E τb (.r l5T3) = true) (rfl : sf E τb (.r l5f) = true) (by rw [eT3, ef_b]; exact hmin) dc
      have dall := l5_den_ite_t (s2 := .seq (.asg l5T2 (.bin .div (.bin .mul (.k 85423) (.bin .sub (.r l5T0) (.r l5m))) (.k 200000))) (.ite (.r l5T2) (.r l5T1) (.asg l5e1 (.bin .sub (.r l5T1) (.r l5T2))) (.asg l5e1 (.k 0)))) (rfl : sf E σ7 (.r l5T0) = true) (rfl : sf E σ7 (.r l5m) = true) (by rw [eT0, em7]; exact hlt) (den_seq da (den_seq db dbr))
      refine ⟨τc, _, dall, ?_, by rw [he1_val, min_eq_right (by omega)]; simp [τc],
        fun y h1 h2 h3 => by simp [τc, τb, τa, h1, h2, h3], rfl, rfl⟩
      have := cc_consts_le; simp only [ecost]; omega
    · set τc := τb.set l5e1 f
      have dc : den E (.asg l5e1 (.r l5f)) τb = (.ok τc, 2) :=
        al_asg rfl (by simp [ev, τb, τa, h7_f, Nat.mod_eq_of_lt (by omega : f < 2 ^ E.w)])
      have dbr := l5_den_ite_f (s1 := .asg l5e1 (.r l5T3)) (rfl : sf E τb (.r l5T3) = true) (rfl : sf E τb (.r l5f) = true) (by rw [eT3, ef_b]; exact hmin) dc
      have dall := l5_den_ite_t (s2 := .seq (.asg l5T2 (.bin .div (.bin .mul (.k 85423) (.bin .sub (.r l5T0) (.r l5m))) (.k 200000))) (.ite (.r l5T2) (.r l5T1) (.asg l5e1 (.bin .sub (.r l5T1) (.r l5T2))) (.asg l5e1 (.k 0)))) (rfl : sf E σ7 (.r l5T0) = true) (rfl : sf E σ7 (.r l5m) = true) (by rw [eT0, em7]; exact hlt) (den_seq da (den_seq db dbr))
      refine ⟨τc, _, dall, ?_, by rw [he1_val, min_eq_left (by omega)]; simp [τc],
        fun y h1 h2 h3 => by simp [τc, τb, τa, h1, h2, h3], rfl, rfl⟩
      have := cc_consts_le; simp only [ecost]; omega
  · set sh := 85423 * (2 * m₁ - m) / 200000
    set τa := σ7.set l5T2 sh
    have da : den E (.asg l5T2 (.bin .div (.bin .mul (.k 85423) (.bin .sub (.r l5T0) (.r l5m))) (.k 200000))) σ7 = (.ok τa, _) :=
      al_asg rfl (by
        simp only [ev, h7_m, h7_T0, Nat.mod_eq_of_lt (by omega : 85423 < 2 ^ E.w),
          Nat.mod_eq_of_lt (by omega : m < 2 ^ E.w), Nat.mod_eq_of_lt (by omega : 2 * m₁ < 2 ^ E.w),
          Nat.mod_eq_of_lt (by omega : 200000 < 2 ^ E.w)]
        rw [opv_sub (by omega) (by omega), opv_mul (by omega), opv_div, Nat.mod_eq_of_lt (by omega)])
    have eT2 : ev E τa (.r l5T2) = sh := by simp [ev, τa, Nat.mod_eq_of_lt (by omega : sh < 2 ^ E.w)]
    have eT1 : ev E τa (.r l5T1) = f / 2 := by simp [ev, τa, h7_T1, Nat.mod_eq_of_lt (by omega : f / 2 < 2 ^ E.w)]
    have he1_val : e1Layer cfgR3 n m k = if sh ≥ f / 2 then 0 else f / 2 - sh := by
      unfold e1Layer; rw [← hf_eq, ← hm1_eq]; dsimp only [cfgR3]
      simp only [show 2 * m₁ ≥ m by omega, ↓reduceIte]; rfl
    by_cases hsh : sh < f / 2
    · set τc := τa.set l5e1 (f / 2 - sh)
      have dc : den E (.asg l5e1 (.bin .sub (.r l5T1) (.r l5T2))) τa = (.ok τc, 4) := by
        simpa [ecost] using al_asg (E := E) (σ := τa) (x := l5e1) (e := .bin .sub (.r l5T1) (.r l5T2)) (v := f / 2 - sh) rfl (by
          simp only [ev, τa, St.set_reg, show l5T1 ≠ l5T2 by decide, ↓reduceIte, h7_T1,
            Nat.mod_eq_of_lt (by omega : f / 2 < 2 ^ E.w), Nat.mod_eq_of_lt (by omega : sh < 2 ^ E.w)]
          rw [opv_sub (by omega) (by omega), Nat.mod_eq_of_lt (by omega)])
      have dbr := l5_den_ite_t (s2 := .asg l5e1 (.k 0)) (rfl : sf E τa (.r l5T2) = true) (rfl : sf E τa (.r l5T1) = true) (by rw [eT2, eT1]; exact hsh) dc
      have dall := l5_den_ite_f (s1 := .seq (.asg l5T2 (.bin .div (.bin .mul (.k 85423) (.bin .sub (.r l5m) (.r l5T0))) (.k 200000))) (.seq (.asg l5T3 (.bin .add (.r l5T1) (.r l5T2))) (.ite (.r l5T3) (.r l5f) (.asg l5e1 (.r l5T3)) (.asg l5e1 (.r l5f))))) (rfl : sf E σ7 (.r l5T0) = true) (rfl : sf E σ7 (.r l5m) = true) (by rw [eT0, em7]; exact hlt) (den_seq da dbr)
      refine ⟨τc, _, dall, ?_, by rw [he1_val]; simp only [show ¬ (sh ≥ f / 2) by omega, ↓reduceIte]; simp [τc],
        fun y h1 _ h3 => by simp [τc, τa, h1, h3], rfl, rfl⟩
      have := cc_consts_le; simp only [ecost]; omega
    · set τc := τa.set l5e1 0
      have dc : den E (.asg l5e1 (.k 0)) τa = (.ok τc, 2) := by simp [den, ev, sf, ecost, cc, τc]
      have dbr := l5_den_ite_f (s1 := .asg l5e1 (.bin .sub (.r l5T1) (.r l5T2))) (rfl : sf E τa (.r l5T2) = true) (rfl : sf E τa (.r l5T1) = true) (by rw [eT2, eT1]; exact hsh) dc
      have dall := l5_den_ite_f (s1 := .seq (.asg l5T2 (.bin .div (.bin .mul (.k 85423) (.bin .sub (.r l5m) (.r l5T0))) (.k 200000))) (.seq (.asg l5T3 (.bin .add (.r l5T1) (.r l5T2))) (.ite (.r l5T3) (.r l5f) (.asg l5e1 (.r l5T3)) (.asg l5e1 (.r l5f))))) (rfl : sf E σ7 (.r l5T0) = true) (rfl : sf E σ7 (.r l5m) = true) (by rw [eT0, em7]; exact hlt) (den_seq da dbr)
      refine ⟨τc, _, dall, ?_, by rw [he1_val]; simp only [show sh ≥ f / 2 by omega, ↓reduceIte]; simp [τc],
        fun y h1 _ h3 => by simp [τc, τa, h1, h3], rfl, rfl⟩
      have := cc_consts_le; simp only [ecost]; omega

private def l5LayerParamsBCmd : Cm :=
  .seq (.asg l5T0 (.bin .add (.r l5m) (.k 1)))
  (.seq (.asg l5T1 (.ld aL5Bin (.bin .add (.bin .mul (.r l5m1) (.r l5T0)) (.r l5j1))))
  (.seq (.asg l5T2 (.ld aL5Bin (.bin .add (.bin .mul (.r l5m2) (.r l5T0)) (.r l5j2))))
  (.seq (.asg l5LayK (.bin .mul (.r l5T1) (.r l5T2)))
  (.seq (.asg l5Len (.bin .div (.bin .sub (.bin .add (.r l5P) (.r l5LayK)) (.k 1)) (.r l5LayK)))
  (.seq (.asg l5T3 (.ld aL5Bin (.bin .add (.bin .mul (.r l5m) (.r l5T0)) (.r l5K))))
  (.seq (.asg l5T4 (.bin .add (.r l5N) (.k 1)))
        (.asg l5Rk (.bin .div (.bin .sub (.bin .add (.bin .mul (.bin .mul (.bin .mul (.k 64) (.r l5T4)) (.r l5T4)) (.r l5T3)) (.r l5NM)) (.k 1)) (.r l5NM)))))))))

private theorem l5LayerParamsB_den (n m P NM k m₁ m₂ j₁ j₂ : ℕ) (σ9 : St)
    (hn : 100000 ≤ n) (hm_eq : m = 31909 * n / 100000)
    (hkm : k ≤ m) (hm1 : m₁ ≤ m) (hm2 : m₂ ≤ m) (hj1 : j₁ ≤ m₁) (hj2 : j₂ ≤ m₂)
    (hK_eq : l5LayerK m k = m₁.choose j₁ * m₂.choose j₂)
    (hK_pos : 0 < l5LayerK m k) (hK_le_P : l5LayerK m k ≤ P)
    (hPw : 2 * P < 2 ^ E.w) (hNM_pos : 0 < NM) (hNM_le : NM ≤ 2 ^ m)
    (h2n : 2 ^ (n + m + 4) < 2 ^ E.w) (hAbin : E.A * ((m + 1) * (m + 1) + 1) ≤ 2 ^ (E.w - 1))
    (rN9 : σ9.reg l5N = n) (rm9 : σ9.reg l5m = m) (rP9 : σ9.reg l5P = P) (rNM9 : σ9.reg l5NM = NM)
    (rK9 : σ9.reg l5K = k) (rm1_9 : σ9.reg l5m1 = m₁) (rm2_9 : σ9.reg l5m2 = m₂)
    (rj1_9 : σ9.reg l5j1 = j₁) (rj2_9 : σ9.reg l5j2 = j₂)
    (hBin9 : ∀ i ≤ m, ∀ j ≤ m, σ9.arr aL5Bin (i * (m + 1) + j) = i.choose j) :
    ∃ τ c, den E l5LayerParamsBCmd σ9 = (.ok τ, c) ∧ c ≤ 100 ∧
      τ.reg l5LayK = l5LayerK m k ∧ τ.reg l5Len = intervalLen P (l5LayerK m k) ∧
      τ.reg l5Rk = trialsLayer n m k NM ∧
      (∀ y, y ∉ wr l5LayerParamsBCmd → τ.reg y = σ9.reg y) ∧ τ.arr = σ9.arr ∧ τ.pos = σ9.pos := by
  have h2_100 : 2 ^ 100 < 2 ^ E.w := lt_trans (Nat.pow_lt_pow_right (by decide) (by omega : 100 < n + m + 4)) h2n
  have h2m_w : 2 ^ m < 2 ^ E.w := lt_trans (Nat.pow_lt_pow_right (by decide) (by omega : m < n + m + 4)) h2n
  have h64_w : 64 * (n + 1) * (n + 1) * 2 ^ m + 2 ^ m < 2 ^ E.w := by
    have h1 : 65 * (n + 1) * (n + 1) ≤ 2 ^ n :=
      (quad_le_two_pow_div10 n hn).trans (Nat.pow_le_pow_right (by decide) (by omega))
    have h2 : 65 * (n + 1) * (n + 1) * 2 ^ m ≤ 2 ^ (n + m) :=
      (Nat.mul_le_mul_right _ h1).trans (by rw [pow_add])
    have h4 : 2 ^ (n + m) < 2 ^ (n + m + 4) := Nat.pow_lt_pow_right (by decide) (by omega)
    have h5 : 64 * (n + 1) * (n + 1) * 2 ^ m + 2 ^ m ≤ 65 * (n + 1) * (n + 1) * 2 ^ m := by
      have hring : 65 * (n + 1) * (n + 1) * 2 ^ m = 64 * (n + 1) * (n + 1) * 2 ^ m + (n + 1) * (n + 1) * 2 ^ m := by ring
      have hle : 1 * 2 ^ m ≤ (n + 1) * (n + 1) * 2 ^ m := Nat.mul_le_mul_right _ (Nat.mul_pos (Nat.succ_pos n) (Nat.succ_pos n))
      omega
    omega
  have hn2_w : (n + 1) * (n + 1) < 2 ^ E.w := by
    have : (n + 1) * (n + 1) ≤ 64 * (n + 1) * (n + 1) * 2 ^ m := by
      have h1 : 1 * ((n + 1) * (n + 1)) ≤ 64 * ((n + 1) * (n + 1)) := Nat.mul_le_mul_right _ (by omega)
      have h2 := Nat.le_mul_of_pos_right (64 * (n + 1) * (n + 1)) (Nat.two_pow_pos m)
      linarith [show 64 * (n + 1) * (n + 1) = 64 * ((n + 1) * (n + 1)) by ring]
    omega
  have hn_w : n + 1 < 2 ^ E.w := lt_trans (lt_trans (by omega : n + 1 < n + m + 4) Nat.lt_two_pow_self) h2n
  have hSfIdx : ∀ i ≤ m, ∀ j ≤ m, E.A * (i * (m + 1) + j + 1) ≤ 2 ^ (E.w - 1) := fun i hi j hj => by
    have h1 : i * (m + 1) + j + 1 ≤ (m + 1) * (m + 1) + 1 := by
      have : i * (m + 1) ≤ m * (m + 1) := Nat.mul_le_mul_right _ hi
      have : m * (m + 1) + (m + 1) = (m + 1) * (m + 1) := by ring
      omega
    exact le_trans (Nat.mul_le_mul_left _ h1) hAbin
  have hIdx_lt : ∀ i ≤ m, ∀ j ≤ m, i * (m + 1) + j < 2 ^ E.w := fun i hi j hj => by
    have h1 : i * (m + 1) + j ≤ (m + 1) * (m + 1) := by
      have : i * (m + 1) ≤ m * (m + 1) := Nat.mul_le_mul_right _ hi
      have : m * (m + 1) + (m + 1) = (m + 1) * (m + 1) := by ring
      omega
    have h2 : (m + 1) * (m + 1) ≤ (n + 1) * (n + 1) := Nat.mul_le_mul (by omega) (by omega)
    omega
  have hCh_lt : ∀ i ≤ m, ∀ j ≤ m, i.choose j < 2 ^ E.w := fun i hi j _ =>
    lt_of_le_of_lt ((Nat.choose_le_two_pow i j).trans (Nat.pow_le_pow_right (by decide) hi)) h2m_w
  set σ10 := σ9.set l5T0 (m + 1)
  have d10 : den E (.asg l5T0 (.bin .add (.r l5m) (.k 1))) σ9 = (.ok σ10, 6) := by
    simpa [ecost, cc] using al_asg (E := E) (σ := σ9) (x := l5T0) (e := .bin .add (.r l5m) (.k 1)) (v := m + 1) rfl (by
      simp only [ev, rm9, Nat.mod_eq_of_lt (by omega : m < 2 ^ E.w), Nat.mod_eq_of_lt (by omega : 1 < 2 ^ E.w)]
      rw [opv_add (by omega), Nat.mod_eq_of_lt (by omega)])
  set σ11 := σ10.set l5T1 (m₁.choose j₁)
  have d11 : den E (.asg l5T1 (.ld aL5Bin (.bin .add (.bin .mul (.r l5m1) (.r l5T0)) (.r l5j1)))) σ10 =
      (.ok σ11, ecost (.ld aL5Bin (.bin .add (.bin .mul (.r l5m1) (.r l5T0)) (.r l5j1))) + 1) := by
    have hsf : sf E σ10 (.ld aL5Bin (.bin .add (.bin .mul (.r l5m1) (.r l5T0)) (.r l5j1))) = true := by
      simp only [sf, ev, σ10, St.set_reg, show l5m1 ≠ l5T0 by decide, show l5j1 ≠ l5T0 by decide, ↓reduceIte,
        rm1_9, rj1_9, Nat.mod_eq_of_lt (by omega : m₁ < 2 ^ E.w),
        Nat.mod_eq_of_lt (by omega : m + 1 < 2 ^ E.w), Nat.mod_eq_of_lt (by omega : j₁ < 2 ^ E.w)]
      rw [opv_mul (by have := hIdx_lt m₁ hm1 j₁ (by omega); omega), opv_add (hIdx_lt m₁ hm1 j₁ (by omega))]
      exact decide_eq_true (hSfIdx m₁ hm1 j₁ (by omega))
    exact al_asg hsf (by
      simp only [ev, σ10, St.set_reg, show l5m1 ≠ l5T0 by decide, show l5j1 ≠ l5T0 by decide, ↓reduceIte,
        rm1_9, rj1_9, Nat.mod_eq_of_lt (by omega : m₁ < 2 ^ E.w),
        Nat.mod_eq_of_lt (by omega : m + 1 < 2 ^ E.w), Nat.mod_eq_of_lt (by omega : j₁ < 2 ^ E.w)]
      rw [opv_mul (by have := hIdx_lt m₁ hm1 j₁ (by omega); omega), opv_add (hIdx_lt m₁ hm1 j₁ (by omega)),
          show σ10.arr aL5Bin = σ9.arr aL5Bin from rfl, hBin9 m₁ hm1 j₁ (by omega),
          Nat.mod_eq_of_lt (hCh_lt m₁ hm1 j₁ (by omega))])
  set σ12 := σ11.set l5T2 (m₂.choose j₂)
  have d12 : den E (.asg l5T2 (.ld aL5Bin (.bin .add (.bin .mul (.r l5m2) (.r l5T0)) (.r l5j2)))) σ11 =
      (.ok σ12, ecost (.ld aL5Bin (.bin .add (.bin .mul (.r l5m2) (.r l5T0)) (.r l5j2))) + 1) := by
    have hsf : sf E σ11 (.ld aL5Bin (.bin .add (.bin .mul (.r l5m2) (.r l5T0)) (.r l5j2))) = true := by
      simp only [sf, ev, σ11, σ10, St.set_reg, show l5m2 ≠ l5T1 by decide, show l5m2 ≠ l5T0 by decide,
        show l5T0 ≠ l5T1 by decide, show l5j2 ≠ l5T1 by decide, show l5j2 ≠ l5T0 by decide, ↓reduceIte,
        rm2_9, rj2_9, Nat.mod_eq_of_lt (by omega : m₂ < 2 ^ E.w),
        Nat.mod_eq_of_lt (by omega : m + 1 < 2 ^ E.w), Nat.mod_eq_of_lt (by omega : j₂ < 2 ^ E.w)]
      rw [opv_mul (by have := hIdx_lt m₂ hm2 j₂ (by omega); omega), opv_add (hIdx_lt m₂ hm2 j₂ (by omega))]
      exact decide_eq_true (hSfIdx m₂ hm2 j₂ (by omega))
    exact al_asg hsf (by
      simp only [ev, σ11, σ10, St.set_reg, show l5m2 ≠ l5T1 by decide, show l5m2 ≠ l5T0 by decide,
        show l5T0 ≠ l5T1 by decide, show l5j2 ≠ l5T1 by decide, show l5j2 ≠ l5T0 by decide, ↓reduceIte,
        rm2_9, rj2_9, Nat.mod_eq_of_lt (by omega : m₂ < 2 ^ E.w),
        Nat.mod_eq_of_lt (by omega : m + 1 < 2 ^ E.w), Nat.mod_eq_of_lt (by omega : j₂ < 2 ^ E.w)]
      rw [opv_mul (by have := hIdx_lt m₂ hm2 j₂ (by omega); omega), opv_add (hIdx_lt m₂ hm2 j₂ (by omega)),
          show σ11.arr aL5Bin = σ9.arr aL5Bin from rfl, hBin9 m₂ hm2 j₂ (by omega),
          Nat.mod_eq_of_lt (hCh_lt m₂ hm2 j₂ (by omega))])
  set K := l5LayerK m k
  have hK_w : K < 2 ^ E.w := by omega
  set σ13 := σ12.set l5LayK K
  have d13 : den E (.asg l5LayK (.bin .mul (.r l5T1) (.r l5T2))) σ12 = (.ok σ13, 4) := by
    simpa [ecost] using al_asg (E := E) (σ := σ12) (x := l5LayK) (e := .bin .mul (.r l5T1) (.r l5T2)) (v := K) rfl (by
      simp only [ev, σ12, σ11, St.set_reg, show l5T1 ≠ l5T2 by decide, ↓reduceIte,
        Nat.mod_eq_of_lt (hCh_lt m₁ hm1 j₁ (by omega)), Nat.mod_eq_of_lt (hCh_lt m₂ hm2 j₂ (by omega))]
      rw [opv_mul (by rw [← hK_eq]; exact hK_w), ← hK_eq, Nat.mod_eq_of_lt hK_w])
  set σ14 := σ13.set l5Len (intervalLen P K)
  have hLen_le_P : intervalLen P K ≤ P := (intervalLen_bounds hK_pos hK_le_P).2.1
  have d14 : den E (.asg l5Len (.bin .div (.bin .sub (.bin .add (.r l5P) (.r l5LayK)) (.k 1)) (.r l5LayK))) σ13 = (.ok σ14, 10) := by
    simpa [ecost, cc] using al_asg (E := E) (σ := σ13) (x := l5Len)
      (e := .bin .div (.bin .sub (.bin .add (.r l5P) (.r l5LayK)) (.k 1)) (.r l5LayK)) (v := intervalLen P K) rfl (by
      have rP13 : σ13.reg l5P = P := by
        simp only [σ13, σ12, σ11, σ10, St.set_reg, show l5P ≠ l5LayK by decide, show l5P ≠ l5T2 by decide,
          show l5P ≠ l5T1 by decide, show l5P ≠ l5T0 by decide, ↓reduceIte]; exact rP9
      simp only [ev, rP13, σ13, St.set_reg, ↓reduceIte,
        Nat.mod_eq_of_lt (by omega : P < 2 ^ E.w), Nat.mod_eq_of_lt hK_w, Nat.mod_eq_of_lt (by omega : 1 < 2 ^ E.w)]
      rw [opv_add (by omega), opv_sub (by omega : 1 ≤ P + K) (by omega), opv_div]
      change intervalLen P K % 2 ^ E.w = intervalLen P K
      exact Nat.mod_eq_of_lt (by omega))
  set σ15 := σ14.set l5T3 (m.choose k)
  have d15 : den E (.asg l5T3 (.ld aL5Bin (.bin .add (.bin .mul (.r l5m) (.r l5T0)) (.r l5K)))) σ14 =
      (.ok σ15, ecost (.ld aL5Bin (.bin .add (.bin .mul (.r l5m) (.r l5T0)) (.r l5K))) + 1) := by
    have hm14 : σ14.reg l5m = m := by
      simp only [σ14, σ13, σ12, σ11, σ10, St.set_reg, show l5m ≠ l5Len by decide, show l5m ≠ l5LayK by decide,
        show l5m ≠ l5T2 by decide, show l5m ≠ l5T1 by decide, show l5m ≠ l5T0 by decide, ↓reduceIte]; exact rm9
    have hT0_14 : σ14.reg l5T0 = m + 1 := by simp [σ14, σ13, σ12, σ11, σ10]
    have hK_14 : σ14.reg l5K = k := by
      simp only [σ14, σ13, σ12, σ11, σ10, St.set_reg, show l5K ≠ l5Len by decide, show l5K ≠ l5LayK by decide,
        show l5K ≠ l5T2 by decide, show l5K ≠ l5T1 by decide, show l5K ≠ l5T0 by decide, ↓reduceIte]; exact rK9
    have hsf : sf E σ14 (.ld aL5Bin (.bin .add (.bin .mul (.r l5m) (.r l5T0)) (.r l5K))) = true := by
      simp only [sf, ev, hm14, hT0_14, hK_14, Nat.mod_eq_of_lt (by omega : m < 2 ^ E.w),
        Nat.mod_eq_of_lt (by omega : m + 1 < 2 ^ E.w), Nat.mod_eq_of_lt (by omega : k < 2 ^ E.w)]
      rw [opv_mul (by have := hIdx_lt m le_rfl k hkm; omega), opv_add (hIdx_lt m le_rfl k hkm)]
      exact decide_eq_true (hSfIdx m le_rfl k hkm)
    exact al_asg hsf (by
      simp only [ev, hm14, hT0_14, hK_14, Nat.mod_eq_of_lt (by omega : m < 2 ^ E.w),
        Nat.mod_eq_of_lt (by omega : m + 1 < 2 ^ E.w), Nat.mod_eq_of_lt (by omega : k < 2 ^ E.w)]
      rw [opv_mul (by have := hIdx_lt m le_rfl k hkm; omega), opv_add (hIdx_lt m le_rfl k hkm),
          show σ14.arr aL5Bin = σ9.arr aL5Bin from rfl, hBin9 m le_rfl k hkm,
          Nat.mod_eq_of_lt (hCh_lt m le_rfl k hkm)])
  set σ16 := σ15.set l5T4 (n + 1)
  have d16 : den E (.asg l5T4 (.bin .add (.r l5N) (.k 1))) σ15 = (.ok σ16, 6) := by
    simpa [ecost, cc] using al_asg (E := E) (σ := σ15) (x := l5T4) (e := .bin .add (.r l5N) (.k 1)) (v := n + 1) rfl (by
      have rN15 : σ15.reg l5N = n := by
        simp only [σ15, σ14, σ13, σ12, σ11, σ10, St.set_reg, show l5N ≠ l5T3 by decide, show l5N ≠ l5Len by decide,
          show l5N ≠ l5LayK by decide, show l5N ≠ l5T2 by decide, show l5N ≠ l5T1 by decide,
          show l5N ≠ l5T0 by decide, ↓reduceIte]; exact rN9
      simp only [ev, rN15, Nat.mod_eq_of_lt (by omega : n < 2 ^ E.w), Nat.mod_eq_of_lt (by omega : 1 < 2 ^ E.w)]
      rw [opv_add (by omega), Nat.mod_eq_of_lt (by omega)])
  set σ17 := σ16.set l5Rk (trialsLayer n m k NM)
  have hRk_w : trialsLayer n m k NM < 2 ^ E.w := by
    have hck := Nat.choose_le_two_pow m k
    have h1 : 64 * (n + 1) ^ 2 * m.choose k + NM - 1 ≤ 64 * (n + 1) * (n + 1) * 2 ^ m + 2 ^ m := by
      have : 64 * (n + 1) ^ 2 * m.choose k ≤ 64 * (n + 1) * (n + 1) * 2 ^ m := by
        have h64 : 64 * (n + 1) ^ 2 = 64 * (n + 1) * (n + 1) := by ring
        rw [h64]; exact Nat.mul_le_mul_left _ hck
      omega
    exact lt_of_le_of_lt (Nat.div_le_self _ _) (lt_of_le_of_lt h1 h64_w)
  have d17 : den E (.asg l5Rk (.bin .div (.bin .sub (.bin .add (.bin .mul (.bin .mul (.bin .mul (.k 64) (.r l5T4)) (.r l5T4)) (.r l5T3)) (.r l5NM)) (.k 1)) (.r l5NM))) σ16 = (.ok σ17, _) :=
    al_asg rfl (by
      have rNM16 : σ16.reg l5NM = NM := by
        simp only [σ16, σ15, σ14, σ13, σ12, σ11, σ10, St.set_reg, show l5NM ≠ l5T4 by decide, show l5NM ≠ l5T3 by decide,
          show l5NM ≠ l5Len by decide, show l5NM ≠ l5LayK by decide, show l5NM ≠ l5T2 by decide, show l5NM ≠ l5T1 by decide,
          show l5NM ≠ l5T0 by decide, ↓reduceIte]; exact rNM9
      have rT3_16 : σ16.reg l5T3 = m.choose k := by simp [σ16, σ15]
      have rT4_16 : σ16.reg l5T4 = n + 1 := by simp [σ16]
      have hck := Nat.choose_le_two_pow m k
      have hmul2 : 64 * (n + 1) * (n + 1) < 2 ^ E.w :=
        lt_of_le_of_lt (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos m)) (by omega)
      have hmul1 : 64 * (n + 1) < 2 ^ E.w :=
        lt_of_le_of_lt (Nat.le_mul_of_pos_right _ (Nat.succ_pos n)) hmul2
      have hmul3 : 64 * (n + 1) * (n + 1) * m.choose k ≤ 64 * (n + 1) * (n + 1) * 2 ^ m :=
        Nat.mul_le_mul_left (64 * (n + 1) * (n + 1)) hck
      simp only [ev, rNM16, rT3_16, rT4_16, Nat.mod_eq_of_lt (by omega : 64 < 2 ^ E.w),
        Nat.mod_eq_of_lt (by omega : n + 1 < 2 ^ E.w), Nat.mod_eq_of_lt (hCh_lt m le_rfl k hkm),
        Nat.mod_eq_of_lt (by omega : NM < 2 ^ E.w), Nat.mod_eq_of_lt (by omega : 1 < 2 ^ E.w)]
      rw [opv_mul hmul1, opv_mul hmul2, opv_mul (by omega), opv_add (by omega),
          opv_sub (by omega : 1 ≤ 64 * (n + 1) * (n + 1) * m.choose k + NM) (by omega), opv_div]
      have hsq : 64 * (n + 1) * (n + 1) * m.choose k = 64 * (n + 1) ^ 2 * m.choose k := by ring
      rw [hsq]; exact Nat.mod_eq_of_lt hRk_w)
  have hall : den E l5LayerParamsBCmd σ9 = (.ok σ17, _) :=
    den_seq d10 (den_seq d11 (den_seq d12 (den_seq d13 (den_seq d14 (den_seq d15 (den_seq d16 d17))))))
  refine ⟨σ17, _, hall, ?_, by simp [σ17, σ16, σ15, σ14, σ13], by simp [σ17, σ16, σ15, σ14], by simp [σ17],
    fun y hy => den_frame (E := E) l5LayerParamsBCmd σ9 σ17 (by rw [hall]) y hy,
    by simp [σ17, σ16, σ15, σ14, σ13, σ12, σ11, σ10], by simp [σ17, σ16, σ15, σ14, σ13, σ12, σ11, σ10]⟩
  have := cc_consts_le; simp only [ecost]; omega

private theorem l5LayerParamsC_den (n P NM k : ℕ) (σ : St)
    (hn : 100000 ≤ n) (hA : 1 ≤ E.A) (hw : 1 ≤ E.w)
    (hact : activeLayerR3 n k)
    (hP_lo : 2 ^ Liu5.L0R3 n ≤ P) (hPw : 2 * P < 2 ^ E.w)
    (hNM_pos : 0 < NM) (hNM_le : NM ≤ 2 ^ mBlock cfgR3 n)
    (h2n : 2 ^ (n + mBlock cfgR3 n + 4) < 2 ^ E.w)
    (hAbin : E.A * ((mBlock cfgR3 n + 1) * (mBlock cfgR3 n + 1) + 1) ≤ 2 ^ (E.w - 1))
    (rN : σ.reg l5N = n) (rm : σ.reg l5m = mBlock cfgR3 n) (rf : σ.reg l5f = n - 3 * mBlock cfgR3 n)
    (rP : σ.reg l5P = P) (rNM : σ.reg l5NM = NM) (rLayK : σ.reg l5K = k)
    (hBin : ∀ i ≤ mBlock cfgR3 n, ∀ j ≤ mBlock cfgR3 n,
      σ.arr aL5Bin (i * (mBlock cfgR3 n + 1) + j) = i.choose j) :
    let m := mBlock cfgR3 n
    let m₁ := m1Layer cfgR3 m k
    let m₂ := m - m₁
    let j₁ := j1Layer cfgR3 m k
    let j₂ := j2Layer cfgR3 m k
    let e₁ := e1Layer cfgR3 n m k
    let e₂ := (n - 3 * m) - e₁
    ∃ τ c, den E l5LayerParamsC σ = (.ok τ, c) ∧
      c ≤ 550 ∧
      τ.reg l5m1 = m₁ ∧ τ.reg l5m2 = m₂ ∧ τ.reg l5j1 = j₁ ∧ τ.reg l5j2 = j₂ ∧
      τ.reg l5e1 = e₁ ∧ τ.reg l5e2 = e₂ ∧ τ.reg l5LayK = l5LayerK m k ∧
      τ.reg l5Len = intervalLen P (l5LayerK m k) ∧ τ.reg l5Rk = trialsLayer n m k NM ∧
      (∀ y, y ∉ wr l5LayerParamsC → τ.reg y = σ.reg y) ∧ τ.arr = σ.arr ∧ τ.pos = σ.pos := by
  intro m m₁ m₂ j₁ j₂ e₁ e₂
  change NM ≤ 2 ^ m at hNM_le
  change 2 ^ (n + m + 4) < 2 ^ E.w at h2n
  change E.A * ((m + 1) * (m + 1) + 1) ≤ 2 ^ (E.w - 1) at hAbin
  change σ.reg l5m = m at rm
  change σ.reg l5f = n - 3 * m at rf
  change ∀ i ≤ m, ∀ j ≤ m, σ.arr aL5Bin (i * (m + 1) + j) = i.choose j at hBin
  have hm_eq : m = 31909 * n / 100000 := rfl
  have hf_eq : n - 3 * m = n - 3 * m := rfl
  have hp := activeLayerR3_params n k hn hact
  change m₁ ≤ m ∧ 34 * m / 100 ≤ m₁ ∧ m₁ ≤ 66 * m / 100 ∧
      j₁ ≤ m₁ ∧ j₁ ≤ k ∧ j₂ ≤ m₂ ∧ k = j₁ + (m₂ - j₂) ∧ _ at hp
  obtain ⟨hm1, hm1lo, hm1hi, hj1, _, hj2, hk_rel, _⟩ := hp
  have hdev := activeLayerR3_dev n k hn hact
  have hKbd := activeLayerR3_K_bounds n k hn hact
  have hkm : k ≤ m := hact.1
  have h2_100 : 2 ^ 100 < 2 ^ E.w := lt_trans (Nat.pow_lt_pow_right (by norm_num) (by omega : 100 < n + m + 4)) h2n
  have h2m_w : 2 ^ m < 2 ^ E.w := lt_trans (Nat.pow_lt_pow_right (by norm_num) (by omega : m < n + m + 4)) h2n
  have h2n_pow : ∀ d ≤ 40, d * n * n < 2 ^ E.w := by
    intro d hd
    have hq := quad_le_two_pow_div10 n hn
    have h1 : d * n * n ≤ 65 * (n + 1) * (n + 1) := by
      have : n * n ≤ (n + 1) * (n + 1) := Nat.mul_le_mul (Nat.le_succ n) (Nat.le_succ n)
      calc d * n * n = d * (n * n) := by ring
        _ ≤ 65 * ((n + 1) * (n + 1)) := Nat.mul_le_mul (by omega) this
        _ = 65 * (n + 1) * (n + 1) := by ring
    have h2 : 2 ^ (n / 10) < 2 ^ E.w := lt_trans (Nat.pow_lt_pow_right (by norm_num) (by omega : n / 10 < n + m + 4)) h2n
    omega
  have h100k_n : 4000000 * n < 2 ^ E.w := by
    have h1 := h2n_pow 40 le_rfl
    have h2 : 4000000 * n ≤ 40 * n * n := by
      have : 4000000 ≤ 40 * n := by omega
      exact Nat.mul_le_mul_right n this |>.trans (by ring_nf; exact le_rfl)
    omega
  have h64_w : 64 * (n + 1) * (n + 1) * 2 ^ m + 2 ^ m < 2 ^ E.w := by
    have h1 : 65 * (n + 1) * (n + 1) ≤ 2 ^ n :=
      (quad_le_two_pow_div10 n hn).trans (Nat.pow_le_pow_right (by omega) (by omega))
    have h2 : 65 * (n + 1) * (n + 1) * 2 ^ m ≤ 2 ^ n * 2 ^ m := Nat.mul_le_mul_right _ h1
    have h3 : 2 ^ n * 2 ^ m = 2 ^ (n + m) := (pow_add 2 n m).symm
    have h4 : 2 ^ (n + m) < 2 ^ (n + m + 4) := Nat.pow_lt_pow_right (by norm_num) (by omega)
    have h5 : 64 * (n + 1) * (n + 1) * 2 ^ m + 2 ^ m ≤ 65 * (n + 1) * (n + 1) * 2 ^ m := by
      have hring : 65 * (n + 1) * (n + 1) * 2 ^ m = 64 * (n + 1) * (n + 1) * 2 ^ m + (n + 1) * (n + 1) * 2 ^ m := by ring
      have hge1 : 1 ≤ (n + 1) * (n + 1) := Nat.mul_pos (Nat.succ_pos n) (Nat.succ_pos n)
      have hle : 1 * 2 ^ m ≤ (n + 1) * (n + 1) * 2 ^ m := Nat.mul_le_mul_right _ hge1
      omega
    omega
  have h10000k_le : 1000000 * k ≤ 982337 * m := by
    have hdev' : 100 * Int.natAbs (2 * (k : ℤ) - (m : ℤ)) ≤ 29 * m := hdev
    clear * - hdev'; omega
  set num := 982337 * m - 1000000 * k
  have hm_le_n : m ≤ n := by clear * - hm_eq; omega
  have h1929_w : 1929348 < 2 ^ E.w := by clear * - h100k_n hn; omega
  have h982m_w : 982337 * m < 2 ^ E.w := by clear * - h100k_n hm_le_n; omega
  have h1000k_w : 1000000 * k < 2 ^ E.w := by clear * - h100k_n hkm hm_le_n; omega
  have hm_w : m < 2 ^ E.w := by clear * - h982m_w; omega
  have hk_w : k < 2 ^ E.w := by clear * - hkm hm_w; omega
  have hm1_w : m₁ < 2 ^ E.w := by clear * - hm1 hm_w; omega
  have hm2_w : m₂ < 2 ^ E.w := by have : m₂ = m - m₁ := rfl; clear * - this hm_w; omega
  have hj1_w : j₁ < 2 ^ E.w := by clear * - hj1 hm1_w; omega
  have hj2_w : j₂ < 2 ^ E.w := by clear * - hj2 hm2_w; omega
  have h2num_w : 2 * num + 964674 < 2 ^ E.w := by
    have hnum_le : num ≤ 982337 * m := Nat.sub_le _ _
    clear * - hnum_le h100k_n hm_le_n hn; omega
  have hj1mul_w : (m₁ + 1) * 17663 < 2 ^ E.w := by clear * - h100k_n hm1 hm_le_n hn; omega
  set σ1 := σ.set l5T0 num
  have d1 : den E (.asg l5T0 (.bin .sub (.bin .mul (.k 982337) (.r l5m)) (.bin .mul (.k 1000000) (.r l5K)))) σ = (.ok σ1, _) :=
    al_asg rfl (by
      simp only [ev, rm, rLayK, Nat.mod_eq_of_lt (by clear * - h1929_w; omega : 982337 < 2 ^ E.w),
        Nat.mod_eq_of_lt hm_w, Nat.mod_eq_of_lt (by clear * - h1929_w; omega : 1000000 < 2 ^ E.w),
        Nat.mod_eq_of_lt hk_w]
      rw [opv_mul h982m_w, opv_mul h1000k_w, opv_sub h10000k_le h982m_w,
        Nat.mod_eq_of_lt (by clear * - h2num_w; omega)])
  set σ2 := σ1.set l5m1 m₁
  have d2 : den E (.asg l5m1 (.bin .div (.bin .add (.bin .mul (.k 2) (.r l5T0)) (.k 964674)) (.k 1929348))) σ1 = (.ok σ2, _) :=
    al_asg rfl (by
      have hm1_val_eq : m₁ = (2 * num + 964674) / 1929348 := rfl
      simp only [ev, σ1, St.set_reg, ↓reduceIte, Nat.mod_eq_of_lt (by clear * - h1929_w; omega : 2 < 2 ^ E.w),
        Nat.mod_eq_of_lt (by clear * - h2num_w; omega : num < 2 ^ E.w),
        Nat.mod_eq_of_lt (by clear * - h1929_w; omega : 964674 < 2 ^ E.w),
        Nat.mod_eq_of_lt h1929_w]
      rw [opv_mul (by clear * - h2num_w; omega), opv_add h2num_w, opv_div, ← hm1_val_eq]
      exact Nat.mod_eq_of_lt hm1_w)
  set σ3 := σ2.set l5m2 m₂
  have d3 : den E (.asg l5m2 (.bin .sub (.r l5m) (.r l5m1))) σ2 = (.ok σ3, 4) := by
    simpa [ecost] using al_asg (E := E) (σ := σ2) (x := l5m2) (e := .bin .sub (.r l5m) (.r l5m1)) (v := m₂) rfl (by
      simp only [ev, σ2, σ1, St.set_reg, show l5m ≠ l5m1 by decide, show l5m ≠ l5T0 by decide, ↓reduceIte, rm,
        Nat.mod_eq_of_lt hm_w, Nat.mod_eq_of_lt hm1_w]
      rw [opv_sub hm1 hm_w, Nat.mod_eq_of_lt hm2_w])
  set σ4 := σ3.set l5j1 j₁
  have d4 : den E (.asg l5j1 (.bin .div (.bin .mul (.bin .add (.r l5m1) (.k 1)) (.k 17663)) (.k 1000000))) σ3 = (.ok σ4, _) :=
    al_asg rfl (by
      simp only [ev, σ3, σ2, St.set_reg, show l5m1 ≠ l5m2 by decide, ↓reduceIte,
        Nat.mod_eq_of_lt hm1_w, Nat.mod_eq_of_lt (by clear * - h1929_w; omega : 1 < 2 ^ E.w),
        Nat.mod_eq_of_lt (by clear * - h1929_w; omega : 17663 < 2 ^ E.w),
        Nat.mod_eq_of_lt (by clear * - h1929_w; omega : 1000000 < 2 ^ E.w)]
      rw [opv_add (by clear * - hj1mul_w; omega), opv_mul hj1mul_w, opv_div]
      exact Nat.mod_eq_of_lt hj1_w)
  set σ5 := σ4.set l5j2 j₂
  have d5 : den E (.asg l5j2 (.bin .sub (.bin .add (.r l5j1) (.r l5m2)) (.r l5K))) σ4 = (.ok σ5, 6) := by
    simpa [ecost] using al_asg (E := E) (σ := σ4) (x := l5j2)
      (e := .bin .sub (.bin .add (.r l5j1) (.r l5m2)) (.r l5K)) (v := j₂) rfl (by
      simp only [ev, σ4, σ3, σ2, σ1, St.set_reg, show l5m2 ≠ l5j1 by decide, show l5K ≠ l5j1 by decide,
        show l5K ≠ l5m2 by decide, show l5K ≠ l5m1 by decide, show l5K ≠ l5T0 by decide, ↓reduceIte, rLayK,
        Nat.mod_eq_of_lt hj1_w, Nat.mod_eq_of_lt hm2_w, Nat.mod_eq_of_lt hk_w]
      have hj1m2_w : j₁ + m₂ < 2 ^ E.w := by clear * - hj1 hm1 hm_le_n h100k_n; have : m₂ ≤ m := Nat.sub_le _ _; omega
      rw [opv_add hj1m2_w, opv_sub (by clear * - hk_rel hj2; omega : k ≤ j₁ + m₂) hj1m2_w]
      exact Nat.mod_eq_of_lt hj2_w)
  set σ6 := σ5.set l5T0 (2 * m₁)
  have d6 : den E (.asg l5T0 (.bin .mul (.k 2) (.r l5m1))) σ5 = (.ok σ6, _) :=
    al_asg rfl (by
      simp only [ev, σ5, σ4, σ3, σ2, St.set_reg, show l5m1 ≠ l5j2 by decide, show l5m1 ≠ l5j1 by decide,
        show l5m1 ≠ l5m2 by decide, ↓reduceIte, Nat.mod_eq_of_lt (by clear * - h1929_w; omega : 2 < 2 ^ E.w),
        Nat.mod_eq_of_lt hm1_w]
      have h2m1_w : 2 * m₁ < 2 ^ E.w := by clear * - hm1 hm_le_n h100k_n; omega
      rw [opv_mul h2m1_w, Nat.mod_eq_of_lt h2m1_w])
  set f := n - 3 * m
  have hf_w : f < 2 ^ E.w := by have : f ≤ n := Nat.sub_le _ _; clear * - this h100k_n; omega
  set σ7 := σ6.set l5T1 (f / 2)
  have d7 : den E (.asg l5T1 (.bin .div (.r l5f) (.k 2))) σ6 = (.ok σ7, _) :=
    al_asg rfl (by
      simp only [ev, σ6, σ5, σ4, σ3, σ2, σ1, St.set_reg, show l5f ≠ l5T0 by decide, show l5f ≠ l5j2 by decide,
        show l5f ≠ l5j1 by decide, show l5f ≠ l5m2 by decide, show l5f ≠ l5m1 by decide, ↓reduceIte, rf,
        Nat.mod_eq_of_lt hf_w, Nat.mod_eq_of_lt (by clear * - h1929_w; omega : 2 < 2 ^ E.w)]
      rw [opv_div, Nat.mod_eq_of_lt (by clear * - hf_w; omega)])
  -- Branch for `l5e1`
  have h7_m : σ7.reg l5m = m := by simp [σ7, σ6, σ5, σ4, σ3, σ2, σ1, rm]
  have h7_f : σ7.reg l5f = f := by simp [σ7, σ6, σ5, σ4, σ3, σ2, σ1, rf]
  have h7_T0 : σ7.reg l5T0 = 2 * m₁ := by simp [σ7, σ6]
  have h7_T1 : σ7.reg l5T1 = f / 2 := by simp [σ7]
  obtain ⟨σ8, c8, d8, hc8, re1_8, hfr8, ha8, hp8⟩ :=
    l5LayerE1C_den (E := E) n m m₁ f k σ7 hm_eq rfl rfl hm1 h2_100 h100k_n h7_m h7_f h7_T0 h7_T1
  have he1_le : e₁ ≤ f := by
    change e1Layer cfgR3 n m k ≤ f; unfold e1Layer; dsimp only; split_ifs
    · exact Nat.zero_le _
    · exact le_trans (Nat.sub_le _ _) (Nat.div_le_self _ _)
    · exact Nat.min_le_left _ _
  have h8_o : ∀ r, r ∈ [l5N, l5m, l5f, l5P, l5NM, l5K, l5m1, l5m2, l5j1, l5j2] → σ8.reg r = σ5.reg r := by
    intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      (rw [hfr8 _ (by decide) (by decide) (by decide)]; simp [σ7, σ6])
  have h5_orig : ∀ r, r ∈ [l5N, l5m, l5f, l5P, l5NM, l5K] → σ5.reg r = σ.reg r := by
    intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl <;> simp [σ5, σ4, σ3, σ2, σ1]
  have h5_pars : σ5.reg l5m1 = m₁ ∧ σ5.reg l5m2 = m₂ ∧ σ5.reg l5j1 = j₁ ∧ σ5.reg l5j2 = j₂ :=
    ⟨by simp [σ5, σ4, σ3, σ2], by simp [σ5, σ4, σ3], by simp [σ5, σ4], by simp [σ5]⟩
  change σ8.reg l5e1 = e₁ at re1_8
  set σ9 := σ8.set l5e2 e₂
  have d9 : den E (.asg l5e2 (.bin .sub (.r l5f) (.r l5e1))) σ8 = (.ok σ9, 4) := by
    have he1_w : e₁ < 2 ^ E.w := lt_of_le_of_lt he1_le hf_w
    have he2_w : e₂ < 2 ^ E.w := lt_of_le_of_lt (Nat.sub_le _ _) hf_w
    simpa [ecost] using al_asg (E := E) (σ := σ8) (x := l5e2) (e := .bin .sub (.r l5f) (.r l5e1)) (v := e₂) rfl (by
      simp only [ev, h8_o l5f (by simp), h5_orig l5f (by simp), rf, re1_8,
        Nat.mod_eq_of_lt hf_w, Nat.mod_eq_of_lt he1_w]
      rw [opv_sub he1_le hf_w, Nat.mod_eq_of_lt he2_w])
  have hBin9 : ∀ i ≤ m, ∀ j ≤ m, σ9.arr aL5Bin (i * (m + 1) + j) = i.choose j := fun i hi j hj => by
    rw [show σ9.arr aL5Bin = σ8.arr aL5Bin from rfl, ha8]; exact hBin i hi j hj
  obtain ⟨σ17, cPB, dPB, hcPB, rLayK17, rLen17, rRk17, hfrPB, haPB, hpPB⟩ :=
    l5LayerParamsB_den (E := E) n m P NM k m₁ m₂ j₁ j₂ σ9 hn hm_eq hkm hm1 (Nat.sub_le _ _) hj1 hj2 rfl
      hKbd.1 (hKbd.2.1.trans hP_lo) hPw hNM_pos hNM_le h2n hAbin
      (by simp [σ9, h8_o l5N (by simp), h5_orig l5N (by simp), rN])
      (by simp [σ9, h8_o l5m (by simp), h5_orig l5m (by simp), rm])
      (by simp [σ9, h8_o l5P (by simp), h5_orig l5P (by simp), rP])
      (by simp [σ9, h8_o l5NM (by simp), h5_orig l5NM (by simp), rNM])
      (by simp [σ9, h8_o l5K (by simp), h5_orig l5K (by simp), rLayK])
      (by simp [σ9, h8_o l5m1 (by simp), h5_pars.1])
      (by simp [σ9, h8_o l5m2 (by simp), h5_pars.2.1])
      (by simp [σ9, h8_o l5j1 (by simp), h5_pars.2.2.1])
      (by simp [σ9, h8_o l5j2 (by simp), h5_pars.2.2.2]) hBin9
  have hall : den E l5LayerParamsC σ = (.ok σ17, _) :=
    den_seq d1 (den_seq d2 (den_seq d3 (den_seq d4 (den_seq d5 (den_seq d6 (den_seq d7 (den_seq d8 (den_seq d9 dPB))))))))
  have hB_pres : ∀ r, r ∈ [l5m1, l5m2, l5j1, l5j2, l5e1, l5e2] → r ∉ wr l5LayerParamsBCmd := by
    intro r hr
    have h0 : ([l5m1, l5m2, l5j1, l5j2, l5e1, l5e2]).all (fun x => decide (x ∉ wr l5LayerParamsBCmd)) = true := by decide +kernel
    exact of_decide_eq_true (List.all_eq_true.mp h0 r hr)
  refine ⟨σ17, _, hall, ?_,
    by rw [hfrPB l5m1 (hB_pres l5m1 (by simp))]; simp [σ9, h8_o l5m1 (by simp), h5_pars.1],
    by rw [hfrPB l5m2 (hB_pres l5m2 (by simp))]; simp [σ9, h8_o l5m2 (by simp), h5_pars.2.1],
    by rw [hfrPB l5j1 (hB_pres l5j1 (by simp))]; simp [σ9, h8_o l5j1 (by simp), h5_pars.2.2.1],
    by rw [hfrPB l5j2 (hB_pres l5j2 (by simp))]; simp [σ9, h8_o l5j2 (by simp), h5_pars.2.2.2],
    by rw [hfrPB l5e1 (hB_pres l5e1 (by simp))]; simp [σ9, re1_8],
    by rw [hfrPB l5e2 (hB_pres l5e2 (by simp))]; simp [σ9],
    rLayK17, rLen17, rRk17,
    fun y hy => den_frame (E := E) l5LayerParamsC σ σ17 (by rw [hall]) y hy,
    by rw [haPB]; exact ha8, by rw [hpPB]; exact hp8⟩
  have hcc := cc_consts_le
  clear * - hcc hc8 hcPB
  simp only [ecost]; omega

private theorem l5TrialSetupC_den (m W P a0 s0 mask : ℕ) (σ : St)
    (hw : 1 ≤ E.w) (hmw : m < E.w) (hP : 0 < P) (ha0 : a0 < P - 1) (hs0 : s0 < P)
    (h2W : 2 * W < 2 ^ E.w) (hPP : P * P < 2 ^ E.w) (hmask : mask < 2 ^ m)
    (hAm : E.A * (m + 1) ≤ 2 ^ (E.w - 1))
    (rm : σ.reg l5m = m) (rW : σ.reg l5Wtot = W) (rP : σ.reg l5P = P)
    (rM1 : σ.reg l5M1 = mask) (rA0 : σ.reg l5A0 = a0) (rS0 : σ.reg l5S0 = s0) :
    let a := a0 + 1
    let s_sh := (P - (s0 + (a * ((2 * W) % P)) % P) % P) % P
    ∃ τ c, den E l5TrialSetupC σ = (.ok τ, c) ∧
      c ≤ 35 * m + 70 ∧
      τ.reg l5A = a ∧ τ.reg l5S = s0 ∧ τ.reg l5Ssh = s_sh ∧
      ArrL aL5M1 (splitCoords m mask true) τ ∧ ArrL aL5M2 (splitCoords m mask false) τ ∧
      (∀ y, y ∉ wr l5TrialSetupC → τ.reg y = σ.reg y) ∧
      (∀ arr, arr ≠ aL5M1 → arr ≠ aL5M2 → τ.arr arr = σ.arr arr) ∧ τ.pos = σ.pos := by
  intro a s_sh
  have h1w : 1 < 2 ^ E.w := lt_of_lt_of_le (by norm_num) (Nat.pow_le_pow_right (by norm_num) hw)
  have hP2 : 2 ≤ P := by omega
  have h2w : 2 < 2 ^ E.w := lt_of_le_of_lt (by nlinarith : 2 ≤ P * P) hPP
  have hPw : P < 2 ^ E.w := lt_of_le_of_lt (by nlinarith : P ≤ P * P) hPP
  have h2Pw : 2 * P < 2 ^ E.w := by nlinarith
  have ha_lt : a < P := by omega
  set σ1 := σ.set l5A a
  have d1 : den E (.asg l5A (.bin .add (.r l5A0) (.k 1))) σ = (.ok σ1, 6) := by
    simpa [ecost, cc] using al_asg (E := E) (σ := σ) (x := l5A) (e := .bin .add (.r l5A0) (.k 1)) (v := a) rfl (by
      simp only [ev, rA0, Nat.mod_eq_of_lt (by omega : a0 < 2 ^ E.w), Nat.mod_eq_of_lt h1w]
      rw [opv_add (by omega), Nat.mod_eq_of_lt (by omega)])
  set σ2 := σ1.set l5S s0
  have d2 : den E (.asg l5S (.r l5S0)) σ1 = (.ok σ2, 2) :=
    al_asg rfl (by simp [ev, σ1, rS0, Nat.mod_eq_of_lt (by omega : s0 < 2 ^ E.w)])
  set rem := (s0 + (a * ((2 * W) % P)) % P) % P
  set σ3 := σ2.set l5T0 rem
  have d3 : den E (.asg l5T0 (.bin .rem (.bin .add (.r l5S) (.bin .rem (.bin .mul (.r l5A) (.bin .rem (.bin .mul (.k 2) (.r l5Wtot)) (.r l5P))) (.r l5P))) (.r l5P))) σ2 = (.ok σ3, 17) := by
    simpa [ecost, cc] using al_asg (E := E) (σ := σ2) (x := l5T0)
      (e := .bin .rem (.bin .add (.r l5S) (.bin .rem (.bin .mul (.r l5A) (.bin .rem (.bin .mul (.k 2) (.r l5Wtot)) (.r l5P))) (.r l5P))) (.r l5P))
      (v := rem) rfl (by
      have hmulP : a * ((2 * W) % P) < 2 ^ E.w := lt_of_lt_of_le (Nat.mul_lt_mul'' ha_lt (Nat.mod_lt _ hP)) hPP.le
      have haddP : s0 + (a * ((2 * W) % P)) % P < 2 ^ E.w := by have := Nat.mod_lt (a * ((2 * W) % P)) hP; omega
      simp only [ev, σ2, σ1, St.set_reg, show l5A ≠ l5S by decide, show l5Wtot ≠ l5S by decide,
        show l5Wtot ≠ l5A by decide, show l5P ≠ l5S by decide, show l5P ≠ l5A by decide, ↓reduceIte, rW, rP,
        Nat.mod_eq_of_lt (by omega : s0 < 2 ^ E.w), Nat.mod_eq_of_lt (by omega : a < 2 ^ E.w),
        Nat.mod_eq_of_lt h2w, Nat.mod_eq_of_lt (by omega : W < 2 ^ E.w), Nat.mod_eq_of_lt hPw]
      rw [opv_mul h2W]
      simp only [opv]
      rw [Nat.mod_eq_of_lt hmulP, Nat.mod_eq_of_lt haddP,
          Nat.mod_eq_of_lt (lt_trans (Nat.mod_lt _ hP) hPw)])
  set σ4 := σ3.set l5Ssh s_sh
  have d4 : den E (.asg l5Ssh (.bin .rem (.bin .sub (.r l5P) (.r l5T0)) (.r l5P))) σ3 = (.ok σ4, 6) := by
    simpa [ecost] using al_asg (E := E) (σ := σ3) (x := l5Ssh)
      (e := .bin .rem (.bin .sub (.r l5P) (.r l5T0)) (.r l5P)) (v := s_sh) rfl (by
      have hrem_lt : rem < P := Nat.mod_lt _ hP
      simp only [ev, σ3, σ2, σ1, St.set_reg, show l5P ≠ l5T0 by decide, show l5P ≠ l5S by decide,
        show l5P ≠ l5A by decide, ↓reduceIte, rP, Nat.mod_eq_of_lt hPw, Nat.mod_eq_of_lt (lt_trans hrem_lt hPw)]
      rw [opv_sub hrem_lt.le (by omega), opv_rem, Nat.mod_eq_of_lt (lt_trans (Nat.mod_lt _ hP) hPw)])
  obtain ⟨τ, c5, d5, hc5, hM1_arr, _, hM2_arr, _, hfr5, ha5, hp5⟩ :=
    l5SplitMC_den (E := E) m mask σ4 hw hmw hmask hAm
      (by simp [σ4, σ3, σ2, σ1, rm]) (by simp [σ4, σ3, σ2, σ1, rM1])
  have hall : den E l5TrialSetupC σ = (.ok τ, _) := den_seq d1 (den_seq d2 (den_seq d3 (den_seq d4 d5)))
  refine ⟨τ, _, hall, by omega,
    by rw [hfr5 l5A (by decide +kernel)]; simp [σ4, σ3, σ2, σ1],
    by rw [hfr5 l5S (by decide +kernel)]; simp [σ4, σ3, σ2],
    by rw [hfr5 l5Ssh (by decide +kernel)]; simp [σ4],
    hM1_arr, hM2_arr,
    fun y hy => den_frame (E := E) l5TrialSetupC σ τ (by rw [hall]) y hy, ha5, hp5⟩

private theorem choose_sum_two_pow_le (N j : ℕ) (h2j : 2 * j ≤ N) (hD : 2 ^ j * N.choose j ≤ 2 ^ N) :
    ∑ r ∈ range (j + 1), N.choose r * 2 ^ r ≤ (j + 1) * 2 ^ N := by
  have hmono : ∀ r ≤ j, N.choose r ≤ N.choose j := by
    intro r hr
    induction j, hr using Nat.le_induction with
    | base => exact le_rfl
    | succ d hrd ih =>
      have hstep : N.choose d ≤ N.choose (d + 1) := by
        have hch := Nat.choose_succ_right_eq N d
        have hle : d + 1 ≤ N - d := by omega
        nlinarith
      have hDprev : 2 ^ d * N.choose d ≤ 2 ^ N := by
        have h1 : 2 ^ d * N.choose d ≤ 2 ^ (d + 1) * N.choose (d + 1) :=
          Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ d)) hstep
        exact h1.trans hD
      exact (ih (by omega) hDprev).trans hstep
  calc ∑ r ∈ range (j + 1), N.choose r * 2 ^ r
      ≤ ∑ _r ∈ range (j + 1), 2 ^ N := by
        refine sum_le_sum fun r hr => ?_
        have hrj : r ≤ j := by have := mem_range.mp hr; omega
        calc N.choose r * 2 ^ r ≤ N.choose j * 2 ^ j :=
              Nat.mul_le_mul (hmono r hrj) (Nat.pow_le_pow_right (by norm_num) hrj)
          _ = 2 ^ j * N.choose j := mul_comm _ _
          _ ≤ 2 ^ N := hD
    _ = (j + 1) * 2 ^ N := by rw [sum_const, card_range, smul_eq_mul]

private theorem l5Side_nonemit_bound (n m m₁ m₂ j₁ j₂ e₁ e₂ LLen logExt : ℕ)
    (hn : 100000 ≤ n) (hm_eq : m = 31909 * n / 100000) (hm12 : m₁ + m₂ = m)
    (he_le : e₁ ≤ n - 3 * m) (he2_le : e₂ ≤ n - 3 * m)
    (hLLen : LLen ≤ 2 ^ m) (hlog : logExt ≤ n)
    (h2j : 2 * j₂ ≤ m₂) (hD2 : 2 ^ j₂ * m₂.choose j₂ ≤ 2 ^ m₂) :
    let extN := LLen * 2 ^ e₁
    let maxSig := ∑ r ∈ range (j₂ + 1), m₂.choose r * 2 ^ r
    extN * (26 * e₁ + 56) + 300 * (extN * (Nat.log 2 extN + 1) + 1) +
      (m₂ + 1) * (100 * maxSig + 40) +
      2 ^ m₁ * (42 * m₁ + 30 + (m₂.choose j₂ * 2 ^ j₂) * (45 * m + 150 * logExt + 165)) + 160 ≤
    700 * (n + 1) ^ 2 * 2 ^ (n - 2 * m) := by
  intro extN maxSig
  have hext_le : extN ≤ 2 ^ (n - 2 * m) := by
    calc extN = LLen * 2 ^ e₁ := rfl
      _ ≤ 2 ^ m * 2 ^ (n - 3 * m) := Nat.mul_le_mul hLLen (Nat.pow_le_pow_right (by norm_num) he_le)
      _ = 2 ^ (n - 2 * m) := by rw [← pow_add]; congr 1; omega
  have hlog_ext : Nat.log 2 extN + 1 ≤ n := by
    have hlt : extN < 2 ^ (n - 1) := lt_of_le_of_lt hext_le (Nat.pow_lt_pow_right (by norm_num) (by omega))
    rcases Nat.eq_zero_or_pos extN with h0 | hpos
    · rw [h0]; simp; omega
    · have := (Nat.log_lt_iff_lt_pow (by norm_num) (Nat.ne_of_gt hpos)).mpr hlt; omega
  have h2m_le : 2 ^ m ≤ 2 ^ (n - 2 * m) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hmaxSig : maxSig ≤ (m₂ + 1) * 2 ^ m₂ := by
    calc maxSig ≤ (j₂ + 1) * 2 ^ m₂ := choose_sum_two_pow_le m₂ j₂ h2j hD2
      _ ≤ (m₂ + 1) * 2 ^ m₂ := Nat.mul_le_mul_right _ (by omega)
  have h2m2_le : 2 ^ m₂ ≤ 2 ^ (n - 2 * m) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h2m1_le : 2 ^ m₁ ≤ 2 ^ (n - 2 * m) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hprod_m : 2 ^ m₁ * (m₂.choose j₂ * 2 ^ j₂) ≤ 2 ^ (n - 2 * m) := by
    calc 2 ^ m₁ * (m₂.choose j₂ * 2 ^ j₂) = 2 ^ m₁ * (2 ^ j₂ * m₂.choose j₂) := by ring
      _ ≤ 2 ^ m₁ * 2 ^ m₂ := Nat.mul_le_mul_left _ hD2
      _ = 2 ^ m := by rw [← pow_add, hm12]
      _ ≤ 2 ^ (n - 2 * m) := h2m_le
  have hT1 : extN * (26 * e₁ + 56) ≤ 27 * (n + 1) * 2 ^ (n - 2 * m) := by
    calc extN * (26 * e₁ + 56) ≤ 2 ^ (n - 2 * m) * (27 * (n + 1)) := Nat.mul_le_mul hext_le (by omega)
      _ = 27 * (n + 1) * 2 ^ (n - 2 * m) := mul_comm _ _
  have hT2 : 300 * (extN * (Nat.log 2 extN + 1) + 1) ≤ 301 * (n + 1) * 2 ^ (n - 2 * m) := by
    have h1 : extN * (Nat.log 2 extN + 1) ≤ 2 ^ (n - 2 * m) * n := Nat.mul_le_mul hext_le (by omega)
    have h2 : (1 : ℕ) ≤ 2 ^ (n - 2 * m) := Nat.one_le_two_pow
    nlinarith
  have hT3 : (m₂ + 1) * (100 * maxSig + 40) ≤ 101 * (n + 1) ^ 2 * 2 ^ (n - 2 * m) := by
    have h1 : maxSig ≤ (n + 1) * 2 ^ (n - 2 * m) := hmaxSig.trans (Nat.mul_le_mul (by omega) h2m2_le)
    have h2 : (1 : ℕ) ≤ 2 ^ (n - 2 * m) := Nat.one_le_two_pow
    have h3 : m₂ + 1 ≤ n + 1 := by omega
    nlinarith
  have hT4 : 2 ^ m₁ * (42 * m₁ + 30 + (m₂.choose j₂ * 2 ^ j₂) * (45 * m + 150 * logExt + 165)) ≤
      240 * (n + 1) * 2 ^ (n - 2 * m) := by
    have h1 : 2 ^ m₁ * (42 * m₁ + 30) ≤ 43 * (n + 1) * 2 ^ (n - 2 * m) := by
      calc 2 ^ m₁ * (42 * m₁ + 30) ≤ 2 ^ (n - 2 * m) * (43 * (n + 1)) := Nat.mul_le_mul h2m1_le (by omega)
        _ = 43 * (n + 1) * 2 ^ (n - 2 * m) := mul_comm _ _
    have h2 : 2 ^ m₁ * ((m₂.choose j₂ * 2 ^ j₂) * (45 * m + 150 * logExt + 165)) =
        (2 ^ m₁ * (m₂.choose j₂ * 2 ^ j₂)) * (45 * m + 150 * logExt + 165) := by ring
    have h3 : (2 ^ m₁ * (m₂.choose j₂ * 2 ^ j₂)) * (45 * m + 150 * logExt + 165) ≤
        196 * (n + 1) * 2 ^ (n - 2 * m) := by
      calc (2 ^ m₁ * (m₂.choose j₂ * 2 ^ j₂)) * (45 * m + 150 * logExt + 165)
          ≤ 2 ^ (n - 2 * m) * (196 * (n + 1)) := Nat.mul_le_mul hprod_m (by omega)
        _ = 196 * (n + 1) * 2 ^ (n - 2 * m) := mul_comm _ _
    rw [mul_add, h2]
    have hsum : 43 * (n + 1) * 2 ^ (n - 2 * m) + 196 * (n + 1) * 2 ^ (n - 2 * m) = 239 * (n + 1) * 2 ^ (n - 2 * m) := by ring
    have h240 : 239 * (n + 1) * 2 ^ (n - 2 * m) ≤ 240 * (n + 1) * 2 ^ (n - 2 * m) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
    omega
  have h1_le : (1 : ℕ) ≤ 2 ^ (n - 2 * m) := Nat.one_le_two_pow
  have hsum_all : 27 * (n + 1) * 2 ^ (n - 2 * m) + 301 * (n + 1) * 2 ^ (n - 2 * m) +
      240 * (n + 1) * 2 ^ (n - 2 * m) = 568 * (n + 1) * 2 ^ (n - 2 * m) := by ring
  have hlin : 568 * (n + 1) * 2 ^ (n - 2 * m) + 160 ≤ 599 * (n + 1) ^ 2 * 2 ^ (n - 2 * m) := by
    have hsq : n + 1 ≤ (n + 1) ^ 2 := by nlinarith
    have hmul : 568 * (n + 1) * 2 ^ (n - 2 * m) ≤ 568 * (n + 1) ^ 2 * 2 ^ (n - 2 * m) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 568 hsq)
    have h160 : 160 ≤ (n + 1) ^ 2 * 2 ^ (n - 2 * m) := by nlinarith
    have h569 : 568 * (n + 1) ^ 2 * 2 ^ (n - 2 * m) + (n + 1) ^ 2 * 2 ^ (n - 2 * m) = 569 * (n + 1) ^ 2 * 2 ^ (n - 2 * m) := by ring
    have h599 : 569 * (n + 1) ^ 2 * 2 ^ (n - 2 * m) ≤ 599 * (n + 1) ^ 2 * 2 ^ (n - 2 * m) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
    omega
  have h700 : 101 * (n + 1) ^ 2 * 2 ^ (n - 2 * m) + 599 * (n + 1) ^ 2 * 2 ^ (n - 2 * m) =
      700 * (n + 1) ^ 2 * 2 ^ (n - 2 * m) := by ring
  omega

private theorem sigOut_length_le (m j : ℕ) (cs : List ℕ) (hnd : cs.Nodup) (hlt : ∀ c ∈ cs, c < m) :
    (sigOut (2 ^ m) j cs).length ≤ cs.length.choose j * 2 ^ j := by
  obtain ⟨hndL, hmemL⟩ := sigOut_spec m j cs hnd hlt
  rw [← List.toFinset_card_of_nodup hndL]
  let f : (S : Finset ℕ) × Finset ℕ → ℕ := fun p => (∑ x ∈ p.1, 2 ^ x) * 2 ^ m + ∑ x ∈ p.2, 2 ^ x
  have hsub : (sigOut (2 ^ m) j cs).toFinset ⊆
      ((cs.toFinset.powersetCard j).sigma (fun S => S.powerset)).image f := by
    intro w hw
    obtain ⟨S, P, hS, hSc, hP, rfl⟩ := (hmemL w).mp (List.mem_toFinset.mp hw)
    exact mem_image.mpr ⟨⟨S, P⟩, mem_sigma.mpr ⟨mem_powersetCard.mpr ⟨hS, hSc⟩, mem_powerset.mpr hP⟩, rfl⟩
  calc (sigOut (2 ^ m) j cs).toFinset.card
      ≤ (((cs.toFinset.powersetCard j).sigma (fun S => S.powerset)).image f).card := card_le_card hsub
    _ ≤ ((cs.toFinset.powersetCard j).sigma (fun S => S.powerset)).card := card_image_le
    _ = ∑ S ∈ cs.toFinset.powersetCard j, 2 ^ S.card := by
        rw [card_sigma]; exact sum_congr rfl fun S _ => card_powerset S
    _ = ∑ _S ∈ cs.toFinset.powersetCard j, 2 ^ j :=
        sum_congr rfl fun S hS => by rw [(mem_powersetCard.mp hS).2]
    _ = cs.length.choose j * 2 ^ j := by
        rw [sum_const, card_powersetCard, List.toFinset_card_of_nodup hnd, smul_eq_mul]

private theorem l5_two_j2_le_m2 (n m m₁ m₂ j₂ : ℕ) (hn : 100000 ≤ n) (hm : m = 31909 * n / 100000)
    (hm1 : m₁ ≤ 66 * m / 100) (hm2 : m₂ = m - m₁)
    (hnear : Int.natAbs ((j₂ : ℤ) - (((m₂ + 1) * 17663 / 1000000 : ℕ) : ℤ)) ≤ 2) : 2 * j₂ ≤ m₂ := by omega

private theorem l5SigCap_bound (n m N j cap E_A E_w : ℕ) (hn : 100000 ≤ n) (hm_eq : m = 31909 * n / 100000)
    (hcap_ge : 2 ^ (4823794 * n / 10000000) ≤ cap) (hE_cap : E_A * (4 * cap + 4) ≤ 2 ^ (E_w - 1))
    (hNm : N ≤ m) (h2j : 2 * j ≤ N) (hDj : 2 ^ j * N.choose j ≤ 2 ^ N) :
    E_A * ((∑ r ∈ range (j + 1), N.choose r * 2 ^ r) + 2) ≤ 2 ^ (E_w - 1) := by
  have h1 := choose_sum_two_pow_le N j h2j hDj
  have h2m_cap : 2 ^ (n - 2 * m) ≤ cap :=
    (Nat.pow_le_pow_right (by decide) (by omega : n - 2 * m ≤ 4823794 * n / 10000000)).trans hcap_ge
  have hj_pow : j + 1 ≤ 2 ^ (n - 3 * m) := by
    have haux : ∀ t : ℕ, 100 ≤ t → 30 * t + 100 ≤ 2 ^ t := by
      intro t ht
      induction t, ht using Nat.le_induction with
      | base =>
        have h1 : 30 * 100 + 100 ≤ 2 ^ 12 := by decide
        exact h1.trans (Nat.pow_le_pow_right (by decide) (by decide))
      | succ t ht ih => rw [pow_succ]; omega
    have := haux (n - 3 * m) (by omega)
    omega
  have h2 : (j + 1) * 2 ^ N ≤ 2 ^ (n - 2 * m) :=
    calc (j + 1) * 2 ^ N ≤ 2 ^ (n - 3 * m) * 2 ^ m := Nat.mul_le_mul hj_pow (Nat.pow_le_pow_right (by decide) hNm)
      _ = 2 ^ (n - 2 * m) := by rw [← pow_add]; congr 1; omega
  exact le_trans (Nat.mul_le_mul_left _ (by omega : (∑ r ∈ range (j + 1), N.choose r * 2 ^ r) + 2 ≤ 4 * cap + 4)) hE_cap

private theorem l5TrialLeftC_den (n m blkM W Tgt P cap logExt tot0 m₁ m₂ j₁ j₂ e₁ e₂ a s_sh L : ℕ)
    (c : ℕ → ℕ) (LA cs1 cs2 : List ℕ) (σ1 : St)
    (hn : 100000 ≤ n) (hm_eq : m = 31909 * n / 100000) (hA : 1 ≤ E.A) (hw : 1 ≤ E.w)
    (hbm : blkM * m + m ≤ n) (hP0 : 0 < P) (ha : a < P) (hs_sh : s_sh < P) (hLP : L ≤ P)
    (hPP : P * P < 2 ^ E.w) (hP_ks_cap : P * (5 * W + Tgt + 2) * (cap + 1) < 2 ^ E.w)
    (h2n : 2 ^ (n + m + 4) < 2 ^ E.w) (hE_cap : E.A * (4 * cap + 4) ≤ 2 ^ (E.w - 1))
    (hcap_ge : 2 ^ (4823794 * n / 10000000) ≤ cap) (hLogExt_eq : logExt = m + (n - 3 * m) + 1)
    (hm1_m2 : m₁ + m₂ = m) (he1_e2 : e₁ + e₂ = n - 3 * m) (h2j2 : 2 * j₂ ≤ m₂)
    (hDj2 : 2 ^ j₂ * m₂.choose j₂ ≤ 2 ^ m₂) (hLA_pos : 0 < LA.length) (hLA_le : LA.length ≤ 2 ^ m)
    (hcs1_m1 : cs1.length = m₁) (hcs2_m2 : cs2.length = m₂)
    (hnd1 : cs1.Nodup) (hlt1 : ∀ d ∈ cs1, d < m) (hnd2 : cs2.Nodup) (hlt2 : ∀ d ∈ cs2, d < m)
    (hdisj12 : ∀ d, d ∈ cs1 → d ∈ cs2 → False) (hSumW : ∑ j ∈ range n, c j ≤ W)
    (hRawA : ∀ u < LA.length, ∀ bMask < 2 ^ e₁, LA.getD u 0 + blkMaskSum c (3 * m) e₁ bMask ≤ W)
    (hTot0 : tot0 ≤ cap)
    (rm : σ1.reg l5m = m) (rRM : σ1.reg l5RM = blkM) (rW : σ1.reg l5Wtot = W)
    (rPowM : σ1.reg l5PowM = 2 ^ m) (rTgt : σ1.reg l5Tgt = Tgt) (rP : σ1.reg l5P = P)
    (rA1 : σ1.reg l5A = a) (rSsh1 : σ1.reg l5Ssh = s_sh) (rLen : σ1.reg l5Len = L)
    (rLogExt : σ1.reg l5LogExt = logExt) (rCap : σ1.reg l5Cap = cap) (rTot : σ1.reg l5Tot = tot0)
    (rNA : σ1.reg l5NA = LA.length) (re1 : σ1.reg l5e1 = e₁) (rm1 : σ1.reg l5m1 = m₁)
    (rm2 : σ1.reg l5m2 = m₂) (rj2 : σ1.reg l5j2 = j₂)
    (hArrA : ArrL aL5SumA LA σ1) (hArrM1 : ArrL aL5M1 cs1 σ1) (hArrM2 : ArrL aL5M2 cs2 σ1)
    (hArrW : ∀ j < n, σ1.arr aL5W j = c j) :
    let KL := l5SortNat (l5ExtKeysRaw false W P a (3 * m) e₁ c LA)
    let chunksL := (List.range (2 ^ cs1.length)).flatMap fun xPos =>
      (sigOut (2 ^ m) j₂ cs2).map fun sigW =>
        sideProbeRecs false W Tgt P a s_sh L (3 * m) e₁ (blkM * m) m c LA cs1 KL xPos sigW
    let resL := budgetAccum cap ([], tot0) chunksL
    ∃ σ2 c2, den E l5TrialLeftC σ1 = (.ok σ2, c2) ∧
      c2 ≤ 700 * (n + 1) ^ 2 * 2 ^ (n - 2 * m) + 62 * resL.1.length + 30 ∧
      ArrL aL5RLKey (resL.1.map Prod.fst) σ2 ∧ ArrL aL5RLDat (resL.1.map Prod.snd) σ2 ∧
      σ2.reg l5LenL = resL.1.length ∧ σ2.reg l5Tot = resL.2 ∧
      resL.1.length ≤ cap - tot0 ∧ resL.2 ≤ cap + 1 ∧
      (∀ rec ∈ resL.1, rec ∈ sideAllRecs false W Tgt P a s_sh L (3 * m) e₁ (blkM * m) m j₂ c LA cs1 cs2 KL) ∧
      (∀ y, y ∉ wr l5TrialLeftC → σ2.reg y = σ1.reg y) ∧
      (∀ arr, arr ∈ [aL5W, aL5Bin, aL5SumA, aL5SumB, aL5M1, aL5M2, aL5Fnd] → σ2.arr arr = σ1.arr arr) ∧
      σ2.pos = σ1.pos := by
  intro KL chunksL resL
  have h2m_cap : 2 ^ (n - 2 * m) ≤ cap :=
    (Nat.pow_le_pow_right (by decide) (by omega : n - 2 * m ≤ 4823794 * n / 10000000)).trans hcap_ge
  have hcap_w : 4 * cap + 4 < 2 ^ E.w := by
    have h1 : 4 * cap + 4 ≤ 2 ^ (E.w - 1) := le_trans (Nat.le_mul_of_pos_left _ hA) hE_cap
    have h2 : 2 ^ (E.w - 1) < 2 ^ E.w := Nat.pow_lt_pow_right (by decide) (by omega)
    omega
  have hmw : m < E.w := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
    (lt_trans (Nat.pow_lt_pow_right (by decide) (by omega : m < n + m + 4)) h2n)
  have hExt_le : LA.length * 2 ^ e₁ ≤ 2 ^ (n - 2 * m) :=
    (Nat.mul_le_mul hLA_le (Nat.pow_le_pow_right (by decide) (by omega : e₁ ≤ n - 3 * m))).trans
      (by rw [← pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega))
  have hKeyW : Tgt + 5 * W < 2 ^ E.w := by
    have h1 : 1 * (5 * W + Tgt + 2) * 1 ≤ P * (5 * W + Tgt + 2) * (cap + 1) :=
      Nat.mul_le_mul (Nat.mul_le_mul hP0 le_rfl) (by omega)
    omega
  have h2Pext : 2 * P * (LA.length * 2 ^ e₁ + 1) < 2 ^ E.w := by
    have h1 : 2 * P ≤ P * (5 * W + Tgt + 2) := by rw [mul_comm 2 P]; exact Nat.mul_le_mul_left P (by omega)
    have h2 := Nat.mul_le_mul h1 (by omega : LA.length * 2 ^ e₁ + 1 ≤ cap + 1)
    omega
  have hDatW : (LA.length * 2 ^ e₁ + 1) * 2 ^ m * 2 ^ m * 2 ^ m < 2 ^ E.w := by
    have h1 : LA.length * 2 ^ e₁ + 1 ≤ 2 ^ (n - 2 * m + 1) := by
      have : 1 ≤ 2 ^ (n - 2 * m) := Nat.one_le_two_pow; rw [pow_succ]; omega
    have h2 : (LA.length * 2 ^ e₁ + 1) * (2 ^ m * 2 ^ m * 2 ^ m) ≤ 2 ^ (n + m + 1) := by
      calc (LA.length * 2 ^ e₁ + 1) * (2 ^ m * 2 ^ m * 2 ^ m)
          ≤ 2 ^ (n - 2 * m + 1) * (2 ^ m * 2 ^ m * 2 ^ m) := Nat.mul_le_mul_right _ h1
        _ = 2 ^ (n + m + 1) := by rw [← pow_add, ← pow_add, ← pow_add]; congr 1; omega
    have h3 : (LA.length * 2 ^ e₁ + 1) * 2 ^ m * 2 ^ m * 2 ^ m = (LA.length * 2 ^ e₁ + 1) * (2 ^ m * 2 ^ m * 2 ^ m) := by ring
    exact lt_of_le_of_lt (h3 ▸ h2) (lt_trans (Nat.pow_lt_pow_right (by decide) (by omega : n + m + 1 < n + m + 4)) h2n)
  have hZw : (j₂ + 2) * (2 ^ m * 2 ^ m) < 2 ^ E.w := by
    have hn_pow : n + 2 ≤ 2 ^ (n - m) := by
      have hq := quad_le_two_pow_div10 n hn
      have : n + 2 ≤ 65 * (n + 1) * (n + 1) := by
        have : 1 ≤ 65 * (n + 1) := by omega
        have : 2 * (n + 1) ≤ 65 * (n + 1) * (n + 1) := Nat.mul_le_mul_right _ (by omega)
        omega
      exact this.trans (hq.trans (Nat.pow_le_pow_right (by decide) (by omega)))
    have h2 : (j₂ + 2) * (2 ^ m * 2 ^ m) ≤ 2 ^ (n + m) :=
      calc (j₂ + 2) * (2 ^ m * 2 ^ m) ≤ 2 ^ (n - m) * (2 ^ m * 2 ^ m) := Nat.mul_le_mul_right _ (by omega)
        _ = 2 ^ (n + m) := by rw [← pow_add, ← pow_add]; congr 1; omega
    exact lt_of_le_of_lt h2 (lt_trans (Nat.pow_lt_pow_right (by decide) (by omega : n + m < n + m + 4)) h2n)
  have hLogExt : LA.length * 2 ^ e₁ < 2 ^ logExt := by
    rw [hLogExt_eq]
    calc LA.length * 2 ^ e₁ ≤ 2 ^ m * 2 ^ (n - 3 * m) := Nat.mul_le_mul hLA_le (Nat.pow_le_pow_right (by decide) (by omega))
      _ = 2 ^ (m + (n - 3 * m)) := (pow_add 2 _ _).symm
      _ < 2 ^ (m + (n - 3 * m) + 1) := Nat.pow_lt_pow_right (by decide) (by omega)
  have hn_cap : n + 1 ≤ 4 * cap + 4 := by
    have hq := quad_le_two_pow_div10 n hn
    have : n + 1 ≤ 65 * (n + 1) * (n + 1) := by
      have := Nat.mul_le_mul_right (n + 1) (by omega : 1 ≤ 65 * (n + 1)); omega
    have hle := this.trans (hq.trans (Nat.pow_le_pow_right (by decide) (by omega : n / 10 ≤ n - 2 * m)))
    omega
  have h2m_w : 2 ^ m < 2 ^ E.w := lt_trans (Nat.pow_lt_pow_right (by decide) (by omega : m < n + m + 4)) h2n
  have hn_w : n + 1 < 2 ^ E.w := lt_trans (lt_trans (by omega : n + 1 < n + m + 4) Nat.lt_two_pow_self) h2n
  have hblk_le : blkM ≤ n := by
    have h1 : blkM * 1 ≤ blkM * m := Nat.mul_le_mul_left blkM (by omega)
    omega
  set τ1 := σ1.set l5T0 LA.length
  have e1 : den E (.asg l5T0 (.r l5NA)) σ1 = (.ok τ1, 2) :=
    al_asg rfl (by simp [ev, rNA, Nat.mod_eq_of_lt (by omega : LA.length < 2 ^ E.w)])
  set τ2 := τ1.set l5T1 (3 * m)
  have e2 : den E (.asg l5T1 (.bin .mul (.k 3) (.r l5m))) τ1 = (.ok τ2, 8) := by
    simpa [ecost, cc] using al_asg (E := E) (σ := τ1) (x := l5T1) (e := .bin .mul (.k 3) (.r l5m)) (v := 3 * m) rfl (by
      simp only [ev, τ1, St.set_reg, show l5m ≠ l5T0 by decide, ↓reduceIte, rm,
        Nat.mod_eq_of_lt (by omega : 3 < 2 ^ E.w), Nat.mod_eq_of_lt (by omega : m < 2 ^ E.w)]
      rw [opv_mul (by omega), Nat.mod_eq_of_lt (by omega)])
  set τ3 := τ2.set l5T2 e₁
  have e3 : den E (.asg l5T2 (.r l5e1)) τ2 = (.ok τ3, 2) :=
    al_asg rfl (by simp [ev, τ2, τ1, re1, Nat.mod_eq_of_lt (by omega : e₁ < 2 ^ E.w)])
  set τ4 := τ3.set l5T3 m₁
  have e4 : den E (.asg l5T3 (.r l5m1)) τ3 = (.ok τ4, 2) :=
    al_asg rfl (by simp [ev, τ3, τ2, τ1, rm1, Nat.mod_eq_of_lt (by omega : m₁ < 2 ^ E.w)])
  set τ5 := τ4.set l5T4 m₂
  have e5 : den E (.asg l5T4 (.r l5m2)) τ4 = (.ok τ5, 2) :=
    al_asg rfl (by simp [ev, τ4, τ3, τ2, τ1, rm2, Nat.mod_eq_of_lt (by omega : m₂ < 2 ^ E.w)])
  set τ6 := τ5.set l5T5 j₂
  have e6 : den E (.asg l5T5 (.r l5j2)) τ5 = (.ok τ6, 2) :=
    al_asg rfl (by simp [ev, τ5, τ4, τ3, τ2, τ1, rj2, Nat.mod_eq_of_lt (by omega : j₂ < 2 ^ E.w)])
  obtain ⟨σ2, cS, KL', dS, hKL'p, hKL's, _, hcS, hOK, hOD, hLenL, hTotL, hRL_le, hTot_le, hSubL, _, _, _, haS, hpS⟩ :=
    l5SideC_den (E := E) false aL5SumA aL5M1 aL5M2 aL5RLKey aL5RLDat l5LenL
      n m blkM (3 * m) e₁ j₂ W Tgt P a s_sh L cap logExt tot0 c LA cs1 cs2 τ6
      (Or.inl rfl) (Or.inl ⟨rfl, rfl⟩) (Or.inl ⟨rfl, rfl⟩) (Or.inl rfl)
      hA hw hmw (by omega) hbm (by omega) hP0 ha hs_sh hLP hLA_pos
      hPP h2Pext hZw hLogExt (by omega)
      (le_trans (Nat.mul_le_mul_left _ (by omega : 4 * (LA.length * 2 ^ e₁) + 4 ≤ 4 * cap + 4)) hE_cap)
      (by rw [hcs2_m2]; exact l5SigCap_bound n m m₂ j₂ cap E.A E.w hn hm_eq hcap_ge hE_cap (by omega) h2j2 hDj2)
      (le_trans (Nat.mul_le_mul_left _ (by omega)) hE_cap)
      (le_trans (Nat.mul_le_mul_left _ hn_cap) hE_cap)
      (by omega) hKeyW hDatW hnd1 hlt1 hnd2 hlt2 hdisj12 hSumW hRawA (by omega)
      (by simp [τ6, τ5, τ4, τ3, τ2, τ1, rm]) (by simp [τ6, τ5, τ4, τ3, τ2, τ1, rRM])
      (by simp [τ6, τ5, τ4, τ3, τ2, τ1, rW]) (by simp [τ6, τ5, τ4, τ3, τ2, τ1, rPowM])
      (by simp [τ6, τ5, τ4, τ3, τ2, τ1, rTgt]) (by simp [τ6, τ5, τ4, τ3, τ2, τ1, rP])
      (by simp [τ6, τ5, τ4, τ3, τ2, τ1, rA1]) (by simp [τ6, τ5, τ4, τ3, τ2, τ1, rSsh1])
      (by simp [τ6, τ5, τ4, τ3, τ2, τ1, rLen]) (by simp [τ6, τ5, τ4, τ3, τ2, τ1, rLogExt])
      (by simp [τ6, τ5, τ4, τ3, τ2, τ1, rCap]) (by simp [τ6, τ5, τ4, τ3, τ2, τ1, rTot])
      (by simp [τ6, τ5, τ4, τ3, τ2, τ1]) (by simp [τ6, τ5, τ4, τ3, τ2]) (by simp [τ6, τ5, τ4, τ3])
      (by rw [hcs1_m1]; simp [τ6, τ5, τ4]) (by rw [hcs2_m2]; simp [τ6, τ5]) (by simp [τ6])
      hArrA hArrM1 hArrM2 hArrW
  have hKL_eq : KL' = KL := l5SortNat_eq_of_perm hKL'p hKL's
  subst hKL_eq
  have hSigLenL : (sigOut (2 ^ m) j₂ cs2).length ≤ m₂.choose j₂ * 2 ^ j₂ := by
    rw [← hcs2_m2]; exact sigOut_length_le m j₂ cs2 hnd2 hlt2
  have hc_ne := l5Side_nonemit_bound n m m₁ m₂ j₁ j₂ e₁ e₂ LA.length logExt hn hm_eq hm1_m2 (by omega) (by omega)
    hLA_le (by omega) h2j2 hDj2
  have hcS' : cS ≤ LA.length * 2 ^ e₁ * (26 * e₁ + 56) +
      300 * (LA.length * 2 ^ e₁ * (Nat.log 2 (LA.length * 2 ^ e₁) + 1) + 1) +
      (m₂ + 1) * (100 * (∑ r ∈ range (j₂ + 1), m₂.choose r * 2 ^ r) + 40) +
      2 ^ m₁ * (42 * m₁ + 30 + m₂.choose j₂ * 2 ^ j₂ * (45 * m + 150 * logExt + 165)) +
      62 * resL.1.length + 160 := by
    have hcS0 : cS ≤ LA.length * 2 ^ e₁ * (26 * e₁ + 56) +
        300 * (LA.length * 2 ^ e₁ * (Nat.log 2 (LA.length * 2 ^ e₁) + 1) + 1) +
        (cs2.length + 1) * (100 * (∑ r ∈ range (j₂ + 1), cs2.length.choose r * 2 ^ r) + 40) +
        2 ^ cs1.length * (42 * cs1.length + 30 + (sigOut (2 ^ m) j₂ cs2).length * (45 * m + 150 * logExt + 165)) +
        62 * resL.1.length + 160 := hcS
    set rLenL := resL.1.length
    rw [hcs1_m1, hcs2_m2] at hcS0
    have hmul : (sigOut (2 ^ m) j₂ cs2).length * (45 * m + 150 * logExt + 165) ≤
        m₂.choose j₂ * 2 ^ j₂ * (45 * m + 150 * logExt + 165) := Nat.mul_le_mul_right _ hSigLenL
    have hmul2 : 2 ^ m₁ * (42 * m₁ + 30 + (sigOut (2 ^ m) j₂ cs2).length * (45 * m + 150 * logExt + 165)) ≤
        2 ^ m₁ * (42 * m₁ + 30 + m₂.choose j₂ * 2 ^ j₂ * (45 * m + 150 * logExt + 165)) :=
      Nat.mul_le_mul_left _ (by omega)
    exact hcS0.trans (by omega)
  have hall : den E l5TrialLeftC σ1 = (.ok σ2, _) :=
    den_seq e1 (den_seq e2 (den_seq e3 (den_seq e4 (den_seq e5 (den_seq e6 dS)))))
  refine ⟨σ2, _, hall, by omega, hOK, hOD, hLenL, hTotL, hRL_le, hTot_le, hSubL,
    fun y hy => den_frame (E := E) l5TrialLeftC σ1 σ2 (by rw [hall]) y hy,
    fun arr harr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at harr
      rcases harr with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
        exact haS _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
    hpS⟩

private theorem l5TrialRightPre_den (m nB e₁ e₂ m₁ m₂ j₁ : ℕ) (σ2 : St)
    (h3 : 3 < 2 ^ E.w) (hm : 3 * m + e₁ < 2 ^ E.w) (hnB : nB < 2 ^ E.w)
    (he2 : e₂ < 2 ^ E.w) (hm1 : m₁ < 2 ^ E.w) (hm2 : m₂ < 2 ^ E.w) (hj1 : j₁ < 2 ^ E.w)
    (rm : σ2.reg l5m = m) (rNB : σ2.reg l5NB = nB) (re1 : σ2.reg l5e1 = e₁)
    (re2 : σ2.reg l5e2 = e₂) (rm1 : σ2.reg l5m1 = m₁) (rm2 : σ2.reg l5m2 = m₂) (rj1 : σ2.reg l5j1 = j₁) :
    ∃ τ6, den E l5TrialRightPreCmd σ2 = (.ok τ6, 20) ∧
      τ6.reg l5T0 = nB ∧ τ6.reg l5T1 = 3 * m + e₁ ∧ τ6.reg l5T2 = e₂ ∧
      τ6.reg l5T3 = m₂ ∧ τ6.reg l5T4 = m₁ ∧ τ6.reg l5T5 = j₁ ∧
      (∀ y, y ∉ [l5T0, l5T1, l5T2, l5T3, l5T4, l5T5] → τ6.reg y = σ2.reg y) ∧
      τ6.arr = σ2.arr ∧ τ6.pos = σ2.pos := by
  set τ1 := σ2.set l5T0 nB
  have e1 : den E (.asg l5T0 (.r l5NB)) σ2 = (.ok τ1, 2) :=
    al_asg rfl (by simp [ev, rNB, Nat.mod_eq_of_lt hnB])
  set τ2 := τ1.set l5T1 (3 * m + e₁)
  have e2 : den E (.asg l5T1 (.bin .add (.bin .mul (.k 3) (.r l5m)) (.r l5e1))) τ1 = (.ok τ2, 10) := by
    simpa [ecost, cc] using al_asg (E := E) (σ := τ1) (x := l5T1)
      (e := .bin .add (.bin .mul (.k 3) (.r l5m)) (.r l5e1)) (v := 3 * m + e₁) rfl (by
      simp only [ev, τ1, St.set_reg, show l5m ≠ l5T0 by decide, show l5e1 ≠ l5T0 by decide, ↓reduceIte, rm, re1,
        Nat.mod_eq_of_lt h3, Nat.mod_eq_of_lt (by omega : m < 2 ^ E.w), Nat.mod_eq_of_lt (by omega : e₁ < 2 ^ E.w)]
      rw [opv_mul (by omega), opv_add hm, Nat.mod_eq_of_lt hm])
  set τ3 := τ2.set l5T2 e₂
  have e3 : den E (.asg l5T2 (.r l5e2)) τ2 = (.ok τ3, 2) :=
    al_asg rfl (by simp [ev, τ2, τ1, re2, Nat.mod_eq_of_lt he2])
  set τ4 := τ3.set l5T3 m₂
  have e4 : den E (.asg l5T3 (.r l5m2)) τ3 = (.ok τ4, 2) :=
    al_asg rfl (by simp [ev, τ3, τ2, τ1, rm2, Nat.mod_eq_of_lt hm2])
  set τ5 := τ4.set l5T4 m₁
  have e5 : den E (.asg l5T4 (.r l5m1)) τ4 = (.ok τ5, 2) :=
    al_asg rfl (by simp [ev, τ4, τ3, τ2, τ1, rm1, Nat.mod_eq_of_lt hm1])
  set τ6 := τ5.set l5T5 j₁
  have e6 : den E (.asg l5T5 (.r l5j1)) τ5 = (.ok τ6, 2) :=
    al_asg rfl (by simp [ev, τ5, τ4, τ3, τ2, τ1, rj1, Nat.mod_eq_of_lt hj1])
  refine ⟨τ6, den_seq e1 (den_seq e2 (den_seq e3 (den_seq e4 (den_seq e5 e6)))),
    by simp [τ6, τ5, τ4, τ3, τ2, τ1], by simp [τ6, τ5, τ4, τ3, τ2], by simp [τ6, τ5, τ4, τ3],
    by simp [τ6, τ5, τ4], by simp [τ6, τ5], by simp [τ6],
    fun y hy => by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hy; simp [τ6, τ5, τ4, τ3, τ2, τ1, hy.1, hy.2.1, hy.2.2.1, hy.2.2.2.1, hy.2.2.2.2.1, hy.2.2.2.2.2],
    rfl, rfl⟩

private theorem l5TrialRightC_den (n m blkM W Tgt P cap logExt totL m₁ m₂ j₁ j₂ e₁ e₂ a s_sh L : ℕ)
    (c : ℕ → ℕ) (LB cs1 cs2 : List ℕ) (σ2 : St)
    (hn : 100000 ≤ n) (hm_eq : m = 31909 * n / 100000) (hA : 1 ≤ E.A) (hw : 1 ≤ E.w)
    (hbm : blkM * m + m ≤ n) (hP0 : 0 < P) (ha : a < P) (hs_sh : s_sh < P) (hLP : L ≤ P)
    (hPP : P * P < 2 ^ E.w) (hP_ks_cap : P * (5 * W + Tgt + 2) * (cap + 1) < 2 ^ E.w)
    (h2n : 2 ^ (n + m + 4) < 2 ^ E.w) (hE_cap : E.A * (4 * cap + 4) ≤ 2 ^ (E.w - 1))
    (hcap_ge : 2 ^ (4823794 * n / 10000000) ≤ cap) (hLogExt_eq : logExt = m + (n - 3 * m) + 1)
    (hm1_m2 : m₁ + m₂ = m) (he1_e2 : e₁ + e₂ = n - 3 * m) (h2j1 : 2 * j₁ ≤ m₁)
    (hDj1 : 2 ^ j₁ * m₁.choose j₁ ≤ 2 ^ m₁) (hLB_pos : 0 < LB.length) (hLB_le : LB.length ≤ 2 ^ m)
    (hcs1_m1 : cs1.length = m₁) (hcs2_m2 : cs2.length = m₂)
    (hnd1 : cs1.Nodup) (hlt1 : ∀ d ∈ cs1, d < m) (hnd2 : cs2.Nodup) (hlt2 : ∀ d ∈ cs2, d < m)
    (hdisj12 : ∀ d, d ∈ cs1 → d ∈ cs2 → False) (hSumW : ∑ j ∈ range n, c j ≤ W)
    (hRawB : ∀ v < LB.length, ∀ bMask < 2 ^ e₂, LB.getD v 0 + blkMaskSum c (3 * m + e₁) e₂ bMask ≤ W)
    (hTotL : totL ≤ cap)
    (rm : σ2.reg l5m = m) (rRM : σ2.reg l5RM = blkM) (rW : σ2.reg l5Wtot = W)
    (rPowM : σ2.reg l5PowM = 2 ^ m) (rTgt : σ2.reg l5Tgt = Tgt) (rP : σ2.reg l5P = P)
    (rA2 : σ2.reg l5A = a) (rSsh2 : σ2.reg l5Ssh = s_sh) (rLen : σ2.reg l5Len = L)
    (rLogExt : σ2.reg l5LogExt = logExt) (rCap : σ2.reg l5Cap = cap) (rTot : σ2.reg l5Tot = totL)
    (rNB : σ2.reg l5NB = LB.length) (re1 : σ2.reg l5e1 = e₁) (re2 : σ2.reg l5e2 = e₂)
    (rm1 : σ2.reg l5m1 = m₁) (rm2 : σ2.reg l5m2 = m₂) (rj1 : σ2.reg l5j1 = j₁)
    (hArrB : ArrL aL5SumB LB σ2) (hArrM2 : ArrL aL5M2 cs2 σ2) (hArrM1 : ArrL aL5M1 cs1 σ2)
    (hArrW : ∀ j < n, σ2.arr aL5W j = c j) :
    let KR := l5SortNat (l5ExtKeysRaw true W P a (3 * m + e₁) e₂ c LB)
    let chunksR := (List.range (2 ^ cs2.length)).flatMap fun xPos =>
      (sigOut (2 ^ m) j₁ cs1).map fun sigW =>
        sideProbeRecs true W Tgt P a s_sh L (3 * m + e₁) e₂ (blkM * m) m c LB cs2 KR xPos sigW
    let resR := budgetAccum cap ([], totL) chunksR
    ∃ σ3 c3, den E l5TrialRightC σ2 = (.ok σ3, c3) ∧
      c3 ≤ 700 * (n + 1) ^ 2 * 2 ^ (n - 2 * m) + 62 * resR.1.length + 30 ∧
      ArrL aL5RRKey (resR.1.map Prod.fst) σ3 ∧ ArrL aL5RRDat (resR.1.map Prod.snd) σ3 ∧
      σ3.reg l5LenR = resR.1.length ∧ σ3.reg l5Tot = resR.2 ∧
      resR.1.length ≤ cap - totL ∧ resR.2 ≤ cap + 1 ∧
      (∀ rec ∈ resR.1, rec ∈ sideAllRecs true W Tgt P a s_sh L (3 * m + e₁) e₂ (blkM * m) m j₁ c LB cs2 cs1 KR) ∧
      (∀ y, y ∉ wr l5TrialRightC → σ3.reg y = σ2.reg y) ∧
      (∀ arr, arr ∈ [aL5W, aL5Bin, aL5SumA, aL5SumB, aL5RLKey, aL5RLDat, aL5Fnd] → σ3.arr arr = σ2.arr arr) ∧
      σ3.pos = σ2.pos := by
  intro KR chunksR resR
  have h2m_cap : 2 ^ (n - 2 * m) ≤ cap :=
    (Nat.pow_le_pow_right (by decide) (by clear * - hn hm_eq; omega : n - 2 * m ≤ 4823794 * n / 10000000)).trans hcap_ge
  have hcap_w : 4 * cap + 4 < 2 ^ E.w := by
    have h1 : 4 * cap + 4 ≤ 2 ^ (E.w - 1) := le_trans (Nat.le_mul_of_pos_left _ hA) hE_cap
    have h2 : 2 ^ (E.w - 1) < 2 ^ E.w := Nat.pow_lt_pow_right (by decide) (by clear * - hw; omega)
    exact lt_of_le_of_lt h1 h2
  have hmw : m < E.w := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
    (lt_trans (Nat.pow_lt_pow_right (by decide) (by clear * - hn hm_eq; omega : m < n + m + 4)) h2n)
  have hExt_le : LB.length * 2 ^ e₂ ≤ 2 ^ (n - 2 * m) :=
    (Nat.mul_le_mul hLB_le (Nat.pow_le_pow_right (by decide) (by clear * - he1_e2; omega : e₂ ≤ n - 3 * m))).trans
      (by rw [← pow_add]; exact Nat.pow_le_pow_right (by decide) (by clear * - hn hm_eq; omega))
  have hKeyW : Tgt + 5 * W < 2 ^ E.w := by
    have h1 : 1 * (5 * W + Tgt + 2) * 1 ≤ P * (5 * W + Tgt + 2) * (cap + 1) :=
      Nat.mul_le_mul (Nat.mul_le_mul hP0 le_rfl) (Nat.succ_pos cap)
    clear * - h1 hP_ks_cap; omega
  have h2Pext : 2 * P * (LB.length * 2 ^ e₂ + 1) < 2 ^ E.w := by
    have h1 : 2 * P ≤ P * (5 * W + Tgt + 2) := by rw [mul_comm 2 P]; exact Nat.mul_le_mul_left P (Nat.le_add_left 2 _)
    have h2 := Nat.mul_le_mul h1 (by clear * - hExt_le h2m_cap; omega : LB.length * 2 ^ e₂ + 1 ≤ cap + 1)
    exact lt_of_le_of_lt h2 hP_ks_cap
  have hDatW : (LB.length * 2 ^ e₂ + 1) * 2 ^ m * 2 ^ m * 2 ^ m < 2 ^ E.w := by
    have h1 : LB.length * 2 ^ e₂ + 1 ≤ 2 ^ (n - 2 * m + 1) := by
      have : 1 ≤ 2 ^ (n - 2 * m) := Nat.one_le_two_pow; rw [pow_succ]; clear * - hExt_le this; omega
    have h2 : (LB.length * 2 ^ e₂ + 1) * (2 ^ m * 2 ^ m * 2 ^ m) ≤ 2 ^ (n + m + 1) := by
      calc (LB.length * 2 ^ e₂ + 1) * (2 ^ m * 2 ^ m * 2 ^ m)
          ≤ 2 ^ (n - 2 * m + 1) * (2 ^ m * 2 ^ m * 2 ^ m) := Nat.mul_le_mul_right _ h1
        _ = 2 ^ (n + m + 1) := by rw [← pow_add, ← pow_add, ← pow_add]; congr 1; clear * - hn hm_eq; omega
    have h3 : (LB.length * 2 ^ e₂ + 1) * 2 ^ m * 2 ^ m * 2 ^ m = (LB.length * 2 ^ e₂ + 1) * (2 ^ m * 2 ^ m * 2 ^ m) := by ring
    exact lt_of_le_of_lt (h3 ▸ h2) (lt_trans (Nat.pow_lt_pow_right (by decide) (by clear * - hn; omega : n + m + 1 < n + m + 4)) h2n)
  have hZw : (j₁ + 2) * (2 ^ m * 2 ^ m) < 2 ^ E.w := by
    have hn_pow : n + 2 ≤ 2 ^ (n - m) := by
      have hq := quad_le_two_pow_div10 n hn
      have : n + 2 ≤ 65 * (n + 1) * (n + 1) := by
        have : 2 * (n + 1) ≤ 65 * (n + 1) * (n + 1) := Nat.mul_le_mul_right _ (by clear * - hn; omega)
        clear * - this; omega
      exact this.trans (hq.trans (Nat.pow_le_pow_right (by decide) (by clear * - hn hm_eq; omega)))
    have h2 : (j₁ + 2) * (2 ^ m * 2 ^ m) ≤ 2 ^ (n + m) :=
      calc (j₁ + 2) * (2 ^ m * 2 ^ m) ≤ 2 ^ (n - m) * (2 ^ m * 2 ^ m) :=
            Nat.mul_le_mul_right _ (by clear * - h2j1 hm1_m2 hm_eq hn hn_pow; omega)
        _ = 2 ^ (n + m) := by rw [← pow_add, ← pow_add]; congr 1; clear * - hn hm_eq; omega
    exact lt_of_le_of_lt h2 (lt_trans (Nat.pow_lt_pow_right (by decide) (by clear * - hn; omega : n + m < n + m + 4)) h2n)
  have hLogExt : LB.length * 2 ^ e₂ < 2 ^ logExt := by
    rw [hLogExt_eq]
    calc LB.length * 2 ^ e₂ ≤ 2 ^ m * 2 ^ (n - 3 * m) := Nat.mul_le_mul hLB_le (Nat.pow_le_pow_right (by decide) (by clear * - he1_e2; omega))
      _ = 2 ^ (m + (n - 3 * m)) := (pow_add 2 _ _).symm
      _ < 2 ^ (m + (n - 3 * m) + 1) := Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _)
  have hn_cap : n + 1 ≤ 4 * cap + 4 := by
    have hq := quad_le_two_pow_div10 n hn
    have : n + 1 ≤ 65 * (n + 1) * (n + 1) := by
      have := Nat.mul_le_mul_right (n + 1) (by clear * - hn; omega : 1 ≤ 65 * (n + 1)); clear * - this; omega
    have hle := this.trans (hq.trans (Nat.pow_le_pow_right (by decide) (by clear * - hn hm_eq; omega : n / 10 ≤ n - 2 * m)))
    clear * - hle h2m_cap; omega
  have h2m_w : 2 ^ m < 2 ^ E.w := lt_trans (Nat.pow_lt_pow_right (by decide) (by clear * - hn hm_eq; omega : m < n + m + 4)) h2n
  have hn_w : n + 1 < 2 ^ E.w := lt_trans (lt_trans (by clear * - hn hm_eq; omega : n + 1 < n + m + 4) Nat.lt_two_pow_self) h2n
  have hblk_le : blkM ≤ n := by
    have h1 : blkM * 1 ≤ blkM * m := Nat.mul_le_mul_left blkM (by clear * - hn hm_eq; omega)
    clear * - h1 hbm; omega
  obtain ⟨τ6, dPre, rT0_6, rT1_6, rT2_6, rT3_6, rT4_6, rT5_6, hfr6, ha6, hp6⟩ :=
    l5TrialRightPre_den (E := E) m LB.length e₁ e₂ m₁ m₂ j₁ σ2
      (by clear * - hn hn_w; omega) (by clear * - he1_e2 hn hm_eq hn_w; omega)
      (lt_of_le_of_lt hLB_le h2m_w) (by clear * - he1_e2 hn hm_eq hn_w; omega)
      (by clear * - hm1_m2 hn hm_eq hn_w; omega) (by clear * - hm1_m2 hn hm_eq hn_w; omega)
      (by clear * - h2j1 hm1_m2 hn hm_eq hn_w; omega) rm rNB re1 re2 rm1 rm2 rj1
  obtain ⟨σ3, cS, KR', dS, hKR'p, hKR's, _, hcS, hOK, hOD, hLenR, hTotR, hRR_le, hTot_le, hSubR, _, _, _, haS, hpS⟩ :=
    l5SideC_den (E := E) true aL5SumB aL5M2 aL5M1 aL5RRKey aL5RRDat l5LenR
      n m blkM (3 * m + e₁) e₂ j₁ W Tgt P a s_sh L cap logExt totL c LB cs2 cs1 τ6
      (Or.inr rfl) (Or.inr ⟨rfl, rfl⟩) (Or.inr ⟨rfl, rfl⟩) (Or.inr rfl)
      hA hw hmw (by clear * - hblk_le hn_w; omega) hbm (by clear * - he1_e2 hn hm_eq; omega) hP0 ha hs_sh hLP hLB_pos
      hPP h2Pext hZw hLogExt (by clear * - hLogExt_eq hn hm_eq hn_w; omega)
      (le_trans (Nat.mul_le_mul_left _ (by clear * - hExt_le h2m_cap; omega : 4 * (LB.length * 2 ^ e₂) + 4 ≤ 4 * cap + 4)) hE_cap)
      (by rw [hcs1_m1]; exact l5SigCap_bound n m m₁ j₁ cap E.A E.w hn hm_eq hcap_ge hE_cap (by clear * - hm1_m2; omega) h2j1 hDj1)
      (le_trans (Nat.mul_le_mul_left _ (by clear * - hcap_ge; omega : cap + 1 ≤ 4 * cap + 4)) hE_cap)
      (le_trans (Nat.mul_le_mul_left _ hn_cap) hE_cap)
      (by clear * - hExt_le h2m_cap hcap_w; omega) hKeyW hDatW hnd2 hlt2 hnd1 hlt1 (fun d h2 h1 => hdisj12 d h1 h2) hSumW hRawB
      (Nat.le_succ_of_le hTotL)
      (by rw [hfr6 l5m (by decide)]; exact rm) (by rw [hfr6 l5RM (by decide)]; exact rRM)
      (by rw [hfr6 l5Wtot (by decide)]; exact rW) (by rw [hfr6 l5PowM (by decide)]; exact rPowM)
      (by rw [hfr6 l5Tgt (by decide)]; exact rTgt) (by rw [hfr6 l5P (by decide)]; exact rP)
      (by rw [hfr6 l5A (by decide)]; exact rA2) (by rw [hfr6 l5Ssh (by decide)]; exact rSsh2)
      (by rw [hfr6 l5Len (by decide)]; exact rLen) (by rw [hfr6 l5LogExt (by decide)]; exact rLogExt)
      (by rw [hfr6 l5Cap (by decide)]; exact rCap) (by rw [hfr6 l5Tot (by decide)]; exact rTot)
      rT0_6 rT1_6 rT2_6 (by rw [hcs2_m2]; exact rT3_6) (by rw [hcs1_m1]; exact rT4_6) rT5_6
      (fun i hi => by rw [ha6]; exact hArrB i hi) (fun i hi => by rw [ha6]; exact hArrM2 i hi)
      (fun i hi => by rw [ha6]; exact hArrM1 i hi) (fun j hj => by rw [ha6]; exact hArrW j hj)
  have hKR_eq : KR' = KR := l5SortNat_eq_of_perm hKR'p hKR's
  subst hKR_eq
  have hSigLenR : (sigOut (2 ^ m) j₁ cs1).length ≤ m₁.choose j₁ * 2 ^ j₁ := by
    rw [← hcs1_m1]; exact sigOut_length_le m j₁ cs1 hnd1 hlt1
  have hc_ne := l5Side_nonemit_bound n m m₂ m₁ j₂ j₁ e₂ e₁ LB.length logExt hn hm_eq
    (by clear * - hm1_m2; omega) (by clear * - he1_e2; omega) (by clear * - he1_e2; omega)
    hLB_le (by clear * - hLogExt_eq hn hm_eq; omega) h2j1 hDj1
  have hcS' : cS ≤ LB.length * 2 ^ e₂ * (26 * e₂ + 56) +
      300 * (LB.length * 2 ^ e₂ * (Nat.log 2 (LB.length * 2 ^ e₂) + 1) + 1) +
      (m₁ + 1) * (100 * (∑ r ∈ range (j₁ + 1), m₁.choose r * 2 ^ r) + 40) +
      2 ^ m₂ * (42 * m₂ + 30 + m₁.choose j₁ * 2 ^ j₁ * (45 * m + 150 * logExt + 165)) +
      62 * resR.1.length + 160 := by
    have hcS0 : cS ≤ LB.length * 2 ^ e₂ * (26 * e₂ + 56) +
        300 * (LB.length * 2 ^ e₂ * (Nat.log 2 (LB.length * 2 ^ e₂) + 1) + 1) +
        (cs1.length + 1) * (100 * (∑ r ∈ range (j₁ + 1), cs1.length.choose r * 2 ^ r) + 40) +
        2 ^ cs2.length * (42 * cs2.length + 30 + (sigOut (2 ^ m) j₁ cs1).length * (45 * m + 150 * logExt + 165)) +
        62 * resR.1.length + 160 := hcS
    set rLenR := resR.1.length
    rw [hcs2_m2, hcs1_m1] at hcS0
    have hmul : (sigOut (2 ^ m) j₁ cs1).length * (45 * m + 150 * logExt + 165) ≤
        m₁.choose j₁ * 2 ^ j₁ * (45 * m + 150 * logExt + 165) := Nat.mul_le_mul_right _ hSigLenR
    have hmul2 : 2 ^ m₂ * (42 * m₂ + 30 + (sigOut (2 ^ m) j₁ cs1).length * (45 * m + 150 * logExt + 165)) ≤
        2 ^ m₂ * (42 * m₂ + 30 + m₁.choose j₁ * 2 ^ j₁ * (45 * m + 150 * logExt + 165)) :=
      Nat.mul_le_mul_left _ (Nat.add_le_add_left hmul _)
    exact hcS0.trans (by clear * - hmul2; omega)
  have hall : den E l5TrialRightC σ2 = (.ok σ3, 20 + cS) := den_seq dPre dS
  refine ⟨σ3, 20 + cS, hall, by clear * - hc_ne hcS'; omega, hOK, hOD, hLenR, hTotR, hRR_le, hTot_le, hSubR,
    fun y hy => den_frame (E := E) l5TrialRightC σ2 σ3 (by rw [hall]) y hy,
    fun arr harr => by
      have haS' := haS arr
        (by simp only [List.mem_cons, List.not_mem_nil, or_false] at harr; rcases harr with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
        (by simp only [List.mem_cons, List.not_mem_nil, or_false] at harr; rcases harr with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
        (by simp only [List.mem_cons, List.not_mem_nil, or_false] at harr; rcases harr with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
        (by simp only [List.mem_cons, List.not_mem_nil, or_false] at harr; rcases harr with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
        (by simp only [List.mem_cons, List.not_mem_nil, or_false] at harr; rcases harr with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
        (by simp only [List.mem_cons, List.not_mem_nil, or_false] at harr; rcases harr with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
        (by simp only [List.mem_cons, List.not_mem_nil, or_false] at harr; rcases harr with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
      rw [haS', ha6],
    by rw [hpS, hp6]⟩

private theorem l5Setup_pres : ∀ r, r ∈ [l5m, l5P, l5Cap, l5Wtot, l5RM, l5NA, l5NB, l5PowM, l5PowF, l5Tgt, l5Tot, l5Fnd,
    l5LogCap, l5LogExt, l5m1, l5m2, l5j1, l5j2, l5e1, l5e2, l5Len] → r ∉ wr l5TrialSetupC := by
  intro r hr
  have hall : ([l5m, l5P, l5Cap, l5Wtot, l5RM, l5NA, l5NB, l5PowM, l5PowF, l5Tgt, l5Tot, l5Fnd,
      l5LogCap, l5LogExt, l5m1, l5m2, l5j1, l5j2, l5e1, l5e2, l5Len]).all
      (fun x => decide (x ∉ wr l5TrialSetupC)) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp hall r hr)

private theorem l5Left_pres : ∀ r, r ∈ [l5m, l5P, l5Cap, l5Wtot, l5RM, l5NB, l5PowM, l5PowF, l5Tgt, l5Fnd,
    l5LogCap, l5LogExt, l5m1, l5m2, l5j1, l5e1, l5e2, l5Len, l5A, l5Ssh] → r ∉ wr l5TrialLeftC := by
  intro r hr
  have hall : ([l5m, l5P, l5Cap, l5Wtot, l5RM, l5NB, l5PowM, l5PowF, l5Tgt, l5Fnd,
      l5LogCap, l5LogExt, l5m1, l5m2, l5j1, l5e1, l5e2, l5Len, l5A, l5Ssh]).all
      (fun x => decide (x ∉ wr l5TrialLeftC)) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp hall r hr)

private theorem l5Right_pres : ∀ r, r ∈ [l5PowM, l5PowF, l5Wtot, l5Tgt, l5P, l5Cap, l5LogCap, l5e1, l5e2, l5LenL, l5Fnd] →
    r ∉ wr l5TrialRightC := by
  intro r hr
  have hall : ([l5PowM, l5PowF, l5Wtot, l5Tgt, l5P, l5Cap, l5LogCap, l5e1, l5e2, l5LenL, l5Fnd]).all
      (fun x => decide (x ∉ wr l5TrialRightC)) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp hall r hr)

private theorem l5TrialJoinWrap_den (n m e₁ e₂ f W Tgt P cap logCap totR : ℕ)
    (recsL recsR : List (ℕ × ℕ)) (fnd0 : List ℕ) (σ3 : St)
    (hA : 1 ≤ E.A) (hw : 1 ≤ E.w) (hP0 : 0 < P) (hmw : m < E.w) (hfw : f < E.w)
    (he_eq : e₁ + e₂ = f) (hP_ks_cap : P * (5 * W + Tgt + 2) * (cap + 1) < 2 ^ E.w)
    (h2n : 2 ^ (n + m + 4) < 2 ^ E.w) (h3mf : 3 * m + f = n)
    (hcap_w : 4 * cap + 4 < 2 ^ E.w) (hLogCap_w : logCap < 2 ^ E.w) (hCapLog : cap + 1 < 2 ^ logCap)
    (hE_cap : E.A * (4 * cap + 4) ≤ 2 ^ (E.w - 1))
    (hLVal : ∀ r ∈ recsL, L5RecValid (2 ^ m) (2 ^ m * 2 ^ e₁) (5 * W + Tgt + 2) r ∧ r.2 < 2 ^ E.w)
    (hRVal : ∀ r ∈ recsR, L5RecValid (2 ^ m) (2 ^ m * 2 ^ e₂) (5 * W + Tgt + 2) r ∧ r.2 < 2 ^ E.w)
    (hTotR : totR ≤ cap) (hRL_le : recsL.length ≤ cap) (hRR_le : recsR.length ≤ cap)
    (hFnd0_t : fnd0.length ≤ totR) (hFnd0_c : fnd0.length ≤ cap)
    (rPowM : σ3.reg l5PowM = 2 ^ m) (rPowF : σ3.reg l5PowF = 2 ^ f) (rW : σ3.reg l5Wtot = W)
    (rTgt : σ3.reg l5Tgt = Tgt) (rP : σ3.reg l5P = P) (rCap : σ3.reg l5Cap = cap)
    (rLogCap : σ3.reg l5LogCap = logCap) (re1 : σ3.reg l5e1 = e₁) (re2 : σ3.reg l5e2 = e₂)
    (rLenL : σ3.reg l5LenL = recsL.length) (rLenR : σ3.reg l5LenR = recsR.length)
    (rTot : σ3.reg l5Tot = totR) (rFnd : σ3.reg l5Fnd = fnd0.length)
    (hOK2 : ArrL aL5RLKey (recsL.map Prod.fst) σ3) (hOD2 : ArrL aL5RLDat (recsL.map Prod.snd) σ3)
    (hOK3 : ArrL aL5RRKey (recsR.map Prod.fst) σ3) (hOD3 : ArrL aL5RRDat (recsR.map Prod.snd) σ3)
    (hArrF3 : ArrL aL5Fnd fnd0 σ3) :
    let keySpan := 5 * W + Tgt + 2
    let rCapN := recsR.length + 1
    let J := l5SortNat (jKeysRaw P keySpan recsR)
    let sliceOf : ℕ → List ℕ := fun i =>
      let kL := (recsL.getD i (0, 0)).1
      let remL := kL % P
      let lo1 := (J.filter (· < (remL * keySpan) * rCapN)).length
      let hi1 := (J.filter (· < (remL * keySpan + kL) * rCapN)).length
      let lo2 := (J.filter (· < (remL * keySpan + kL + 1) * rCapN)).length
      let hi2 := (J.filter (· < ((remL + 1) * keySpan) * rCapN)).length
      (J.drop lo1).take (hi1 - lo1) ++ (J.drop lo2).take (hi2 - lo2)
    let chunksJ := (List.range recsL.length).map fun i =>
      (joinRangeWords m e₁ e₂ f rCapN (recsL.getD i (0, 0)).2 recsR (sliceOf i), (sliceOf i).length)
    let res := joinAccum cap (fnd0, totR) chunksJ
    ∃ σ4 c4, den E l5JoinC σ3 = (.ok σ4, c4) ∧
      c4 ≤ 350 * (recsR.length * logCap + 1) + 32 * recsR.length + recsL.length * (172 * logCap + 225) +
        144 * (res.2 - totR) + 100 ∧
      ArrL aL5Fnd res.1 σ4 ∧ σ4.reg l5Fnd = res.1.length ∧ σ4.reg l5Tot = res.2 ∧
      (∀ arr, arr ∈ [aL5W, aL5Bin, aL5SumA, aL5SumB] → σ4.arr arr = σ3.arr arr) ∧ σ4.pos = σ3.pos := by
  intro keySpan rCapN J sliceOf chunksJ res
  have hClW : ((2 ^ m * 2 ^ m + 2 ^ m) * 2 ^ m + 2 * 2 ^ m) * 2 ^ f + 2 ^ f < 2 ^ E.w := by
    have h1 : (2 ^ m * 2 ^ m + 2 ^ m) * 2 ^ m + 2 * 2 ^ m ≤ 2 ^ (3 * m + 2) := by
      have hpm : 1 ≤ 2 ^ m := Nat.one_le_two_pow
      have hpow : 2 ^ (3 * m + 2) = 4 * (2 ^ m * 2 ^ m * 2 ^ m) := by
        rw [pow_add, show 3 * m = m + m + m by omega, pow_add, pow_add]; ring
      clear * - hpm hpow; nlinarith
    have h2 := Nat.mul_le_mul_right (2 ^ f) h1
    have h3 : 2 ^ (3 * m + 2) * 2 ^ f = 2 ^ (n + 2) := by rw [← pow_add]; congr 1; omega
    have h4 : 2 ^ f ≤ 2 ^ (n + 2) := Nat.pow_le_pow_right (by decide) (by omega)
    have h5 : 2 ^ (n + 2) + 2 ^ (n + 2) = 2 ^ (n + 3) := by rw [pow_succ]; ring
    have h6 : 2 ^ (n + 3) < 2 ^ (n + m + 4) := Nat.pow_lt_pow_right (by decide) (by omega)
    omega
  obtain ⟨σ4, c4, J', d4, hJ'p, hJ's, hc4, hArrF4, rFnd4, rTot4, _, _, _, _, ha4, hp4⟩ :=
    l5JoinC_den (E := E) m e₁ e₂ f W Tgt P cap logCap totR recsL recsR fnd0 σ3
      hA hw hP0 hmw hfw he_eq
      (lt_of_le_of_lt (Nat.mul_le_mul_left _ (by omega : recsR.length + 1 ≤ cap + 1)) hP_ks_cap)
      hClW (by omega) hLogCap_w (by omega)
      (le_trans (Nat.mul_le_mul_left _ (by omega : recsL.length + 2 ≤ 4 * cap + 4)) hE_cap)
      (le_trans (Nat.mul_le_mul_left _ (by omega : 4 * recsR.length + 4 ≤ 4 * cap + 4)) hE_cap)
      (le_trans (Nat.mul_le_mul_left _ (by omega : cap + 2 ≤ 4 * cap + 4)) hE_cap)
      hLVal hRVal (by omega) hFnd0_t hFnd0_c
      rPowM rPowF rW rTgt rP rCap rLogCap re1 re2 rLenL rLenR rTot rFnd hOK2 hOD2 hOK3 hOD3 hArrF3
  have hJ_eq : J' = J := l5SortNat_eq_of_perm hJ'p hJ's
  subst hJ_eq
  have hlogR : Nat.log 2 recsR.length + 1 ≤ logCap := by
    rcases Nat.eq_zero_or_pos recsR.length with h0 | hpos
    · rw [h0]; simp; cases logCap with | zero => simp at hCapLog | succ _ => omega
    · have := (Nat.log_lt_iff_lt_pow (by decide) (Nat.ne_of_gt hpos)).mpr (by omega : recsR.length < 2 ^ logCap); omega
  have hmulR : recsR.length * (Nat.log 2 recsR.length + 1) ≤ recsR.length * logCap := Nat.mul_le_mul_left _ hlogR
  have h350 : 350 * (recsR.length * (Nat.log 2 recsR.length + 1) + 1) ≤ 350 * (recsR.length * logCap + 1) :=
    Nat.mul_le_mul_left 350 (Nat.add_le_add_right hmulR 1)
  change c4 ≤ 350 * (recsR.length * (Nat.log 2 recsR.length + 1) + 1) + 32 * recsR.length +
      recsL.length * (172 * logCap + 225) + 144 * (res.2 - totR) + 100 at hc4
  refine ⟨σ4, c4, d4, by clear * - hc4 h350; omega, hArrF4, rFnd4, rTot4, fun arr harr => by
    exact ha4 arr
      (by simp only [List.mem_cons, List.not_mem_nil, or_false] at harr; rcases harr with rfl|rfl|rfl|rfl <;> decide)
      (by simp only [List.mem_cons, List.not_mem_nil, or_false] at harr; rcases harr with rfl|rfl|rfl|rfl <;> decide)
      (by simp only [List.mem_cons, List.not_mem_nil, or_false] at harr; rcases harr with rfl|rfl|rfl|rfl <;> decide), hp4⟩

/-- One trial body execution theorem (`l5TrialBodyC_den`). -/
private theorem l5TrialBodyC_den (n W Tgt P cap logCap logExt k a0 s0 tot0 : ℕ)
    (c : ℕ → ℕ) (LA LB : List ℕ) (fnd0 : List ℕ) (S : Finset ℕ) (σ : St)
    (hn : 100000 ≤ n) (hA : 1 ≤ E.A) (hw : 1 ≤ E.w)
    (hact : activeLayerR3 n k)
    (hP_lo : 2 ^ Liu5.L0R3 n ≤ P) (hPP : P * P < 2 ^ E.w)
    (hP_ks_cap : P * (5 * W + Tgt + 2) * (cap + 1) < 2 ^ E.w)
    (h2n : 2 ^ (n + mBlock cfgR3 n + 4) < 2 ^ E.w)
    (hE_cap : E.A * (4 * cap + 4) ≤ 2 ^ (E.w - 1))
    (hcap_ge : 2 ^ (4823794 * n / 10000000) ≤ cap)
    (hLogCap_w : logCap < 2 ^ E.w) (hCapLog : cap + 1 < 2 ^ logCap)
    (hLogExt_eq : logExt = mBlock cfgR3 n + (n - 3 * mBlock cfgR3 n) + 1)
    (hSsub : S ⊆ range (mBlock cfgR3 n)) (hScard : S.card = m1Layer cfgR3 (mBlock cfgR3 n) k)
    (ha0 : a0 < P - 1) (hs0 : s0 < P)
    (hSumW : ∑ j ∈ range n, c j ≤ W)
    (hLA_pos : 0 < LA.length) (hLB_pos : 0 < LB.length)
    (hLA_nd : LA.Nodup) (hLB_nd : LB.Nodup)
    (hLA_le : LA.length ≤ 2 ^ mBlock cfgR3 n) (hLB_le : LB.length ≤ 2 ^ mBlock cfgR3 n)
    (hLA_mem : ∀ x : ℕ, x ∈ LA ↔ (x : ℤ) ∈ sumSet (fun i : Fin n => (c i.val : ℤ)) (bpOf n (mBlock cfgR3 n) (fun i => (c i.val : ℤ))).A)
    (hLB_mem : ∀ x : ℕ, x ∈ LB ↔ (x : ℤ) ∈ sumSet (fun i : Fin n => (c i.val : ℤ)) (bpOf n (mBlock cfgR3 n) (fun i => (c i.val : ℤ))).B)
    (hTot0 : tot0 ≤ cap) (hFnd0_t : fnd0.length ≤ tot0) (hFnd0_c : fnd0.length ≤ cap)
    (rm : σ.reg l5m = mBlock cfgR3 n) (rP : σ.reg l5P = P) (rCap : σ.reg l5Cap = cap)
    (rW : σ.reg l5Wtot = W) (rRM : σ.reg l5RM = bpMIdx n (mBlock cfgR3 n) (fun i => (c i.val : ℤ)))
    (rNA : σ.reg l5NA = LA.length) (rNB : σ.reg l5NB = LB.length)
    (rPowM : σ.reg l5PowM = 2 ^ mBlock cfgR3 n) (rPowF : σ.reg l5PowF = 2 ^ (n - 3 * mBlock cfgR3 n))
    (rTgt : σ.reg l5Tgt = Tgt) (rTot : σ.reg l5Tot = tot0) (rFnd : σ.reg l5Fnd = fnd0.length)
    (rLogCap : σ.reg l5LogCap = logCap) (rLogExt : σ.reg l5LogExt = logExt)
    (rm1 : σ.reg l5m1 = m1Layer cfgR3 (mBlock cfgR3 n) k)
    (rm2 : σ.reg l5m2 = mBlock cfgR3 n - m1Layer cfgR3 (mBlock cfgR3 n) k)
    (rj1 : σ.reg l5j1 = j1Layer cfgR3 (mBlock cfgR3 n) k)
    (rj2 : σ.reg l5j2 = j2Layer cfgR3 (mBlock cfgR3 n) k)
    (re1 : σ.reg l5e1 = e1Layer cfgR3 n (mBlock cfgR3 n) k)
    (re2 : σ.reg l5e2 = (n - 3 * mBlock cfgR3 n) - e1Layer cfgR3 n (mBlock cfgR3 n) k)
    (rLen : σ.reg l5Len = intervalLen P (l5LayerK (mBlock cfgR3 n) k))
    (rM1 : σ.reg l5M1 = ∑ x ∈ S, 2 ^ x) (rA0 : σ.reg l5A0 = a0) (rS0 : σ.reg l5S0 = s0)
    (hArrW : ∀ j < n, σ.arr aL5W j = c j)
    (hArrA : ArrL aL5SumA LA σ) (hArrB : ArrL aL5SumB LB σ) (hArrFnd : ArrL aL5Fnd fnd0 σ) :
    let m := mBlock cfgR3 n
    let w : Fin n → ℤ := fun i => (c i.val : ℤ)
    let blkM := bpMIdx n m w
    let res := l5TrialStep n m blkM W Tgt P cap c LA LB (fnd0, tot0) (k, some (S, a0, s0))
    ∃ τ c_st, den E l5TrialBodyC σ = (.ok τ, c_st) ∧
      c_st ≤ 1450 * (n + 1) ^ 2 * 2 ^ (n - 2 * m) + (350 * logCap + 290) * (res.2 - tot0) + 600 ∧
      τ.reg l5Tot = res.2 ∧ τ.reg l5Fnd = res.1.length ∧ ArrL aL5Fnd res.1 τ ∧
      (∀ y, y ∉ wr l5TrialBodyC → τ.reg y = σ.reg y) ∧
      (∀ arr, arr ∈ [aL5W, aL5Bin, aL5SumA, aL5SumB] → τ.arr arr = σ.arr arr) ∧ τ.pos = σ.pos := by
  intro m w blkM res
  change 2 ^ (n + m + 4) < 2 ^ E.w at h2n
  change logExt = m + (n - 3 * m) + 1 at hLogExt_eq
  change S ⊆ range m at hSsub
  change S.card = m1Layer cfgR3 m k at hScard
  change LA.length ≤ 2 ^ m at hLA_le
  change LB.length ≤ 2 ^ m at hLB_le
  change ∀ x : ℕ, x ∈ LA ↔ (x : ℤ) ∈ sumSet w (bpOf n m w).A at hLA_mem
  change ∀ x : ℕ, x ∈ LB ↔ (x : ℤ) ∈ sumSet w (bpOf n m w).B at hLB_mem
  change σ.reg l5m = m at rm
  change σ.reg l5RM = blkM at rRM
  change σ.reg l5PowM = 2 ^ m at rPowM
  change σ.reg l5PowF = 2 ^ (n - 3 * m) at rPowF
  change σ.reg l5m1 = m1Layer cfgR3 m k at rm1
  change σ.reg l5m2 = m - m1Layer cfgR3 m k at rm2
  change σ.reg l5j1 = j1Layer cfgR3 m k at rj1
  change σ.reg l5j2 = j2Layer cfgR3 m k at rj2
  change σ.reg l5e1 = e1Layer cfgR3 n m k at re1
  change σ.reg l5e2 = (n - 3 * m) - e1Layer cfgR3 n m k at re2
  change σ.reg l5Len = intervalLen P (l5LayerK m k) at rLen
  have hm_eq : m = 31909 * n / 100000 := rfl
  have hm3 : 3 * m ≤ n := by omega
  set f := n - 3 * m
  set m₁ := m1Layer cfgR3 m k; set m₂ := m - m₁
  set j₁ := j1Layer cfgR3 m k; set j₂ := j2Layer cfgR3 m k
  set e₁ := e1Layer cfgR3 n m k; set e₂ := f - e₁
  set L := intervalLen P (l5LayerK m k)
  set a := a0 + 1
  set s_sh := (P - (s0 + (a * ((2 * W) % P)) % P) % P) % P
  set mask := ∑ x ∈ S, 2 ^ x
  set cs1 := splitCoords m mask true; set cs2 := splitCoords m mask false
  have hp := activeLayerR3_params n k hn hact
  change m₁ ≤ m ∧ 34 * m / 100 ≤ m₁ ∧ m₁ ≤ 66 * m / 100 ∧
      j₁ ≤ m₁ ∧ j₁ ≤ k ∧ j₂ ≤ m₂ ∧ k = j₁ + (m₂ - j₂) ∧
      2 * (j₁ + j₂) ≤ sR3 m ∧
      Int.natAbs ((j₂ : ℤ) - (((m₂ + 1) * 17663 / 1000000 : ℕ) : ℤ)) ≤ 2 ∧ _ at hp
  obtain ⟨hm1, hm1lo, hm1hi, hj1, _, hj2, _, _, hnear2, _⟩ := hp
  have hKbd := activeLayerR3_K_bounds n k hn hact
  change 0 < l5LayerK m k ∧ l5LayerK m k ≤ 2 ^ Liu5.L0R3 n ∧
      2 ^ j₁ * m₁.choose j₁ ≤ 2 ^ m₁ ∧ 2 ^ j₂ * m₂.choose j₂ ≤ 2 ^ m₂ at hKbd
  have hP0 : 0 < P := lt_of_lt_of_le (Nat.two_pow_pos _) hP_lo
  have hLP : L ≤ P := (intervalLen_bounds hKbd.1 (hKbd.2.1.trans hP_lo)).2.1
  have hblk_lt : blkM < 3 := by unfold blkM bpMIdx; dsimp only; split_ifs <;> decide
  have hbm : blkM * m + m ≤ n := by
    have h1 : (blkM + 1) * m ≤ 3 * m := Nat.mul_le_mul_right m (by clear * - hblk_lt; omega)
    have h2 : (blkM + 1) * m = blkM * m + m := by ring
    clear * - h1 h2 hm3; omega
  have he1_le : e₁ ≤ f := by
    change e1Layer cfgR3 n m k ≤ f; unfold e1Layer; dsimp only; split_ifs
    · exact Nat.zero_le _
    · exact le_trans (Nat.sub_le _ _) (Nat.div_le_self _ _)
    · exact Nat.min_le_left _ _
  have h2m_cap : 2 ^ (n - 2 * m) ≤ cap :=
    (Nat.pow_le_pow_right (by decide) (by clear * - hn hm_eq; omega : n - 2 * m ≤ 4823794 * n / 10000000)).trans hcap_ge
  have hcap_w : 4 * cap + 4 < 2 ^ E.w := by
    have h1 : 4 * cap + 4 ≤ 2 ^ (E.w - 1) := le_trans (Nat.le_mul_of_pos_left _ hA) hE_cap
    have h2 : 2 ^ (E.w - 1) < 2 ^ E.w := Nat.pow_lt_pow_right (by decide) (by clear * - hw; omega)
    exact lt_of_le_of_lt h1 h2
  have hmw : m < E.w := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
    (lt_trans (Nat.pow_lt_pow_right (by decide) (by clear * - hn hm_eq; omega : m < n + m + 4)) h2n)
  have hfw : f < E.w := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
    (lt_trans (Nat.pow_lt_pow_right (by decide) (by clear * - hn hm_eq; omega : f < n + m + 4)) h2n)
  have h2W : 2 * W < 2 ^ E.w := by
    have h1 : 1 * (5 * W + Tgt + 2) * 1 ≤ P * (5 * W + Tgt + 2) * (cap + 1) :=
      Nat.mul_le_mul (Nat.mul_le_mul hP0 le_rfl) (Nat.succ_pos cap)
    clear * - h1 hP_ks_cap; omega
  have hmask_lt : mask < 2 ^ m := lt_of_le_of_lt (sum_le_sum_of_subset hSsub) (sum_two_pow_lt m)
  obtain ⟨hnd1, hnd2, hlt1, hlt2, hdisj12, hcs1_eq, hcs2_eq, hcs1_len, hcs2_len⟩ := splitCoords_props hSsub
  have hcs1_m1 : cs1.length = m₁ := hcs1_len.trans hScard
  have hcs2_m2 : cs2.length = m₂ := by rw [hcs2_len, hScard]
  have h2j1 : 2 * j₁ ≤ m₁ := by change 2 * ((m₁ + 1) * 17663 / 1000000) ≤ m₁; clear * - hm1lo hm1hi hm_eq hn; omega
  have h2j2 : 2 * j₂ ≤ m₂ := l5_two_j2_le_m2 n m m₁ m₂ j₂ hn hm_eq hm1hi rfl hnear2
  have hDisjA : ∀ i ∈ (bpOf n m w).A, ¬ (3 * m ≤ i.val ∧ i.val < 3 * m + e₁) := by
    intro i hi ⟨hlo, _⟩
    exact disjoint_left.mp (bpOf n m w).disj_AE hi (by rw [bpOf_E_eq]; simp [blockE, hlo])
  have hDisjB : ∀ i ∈ (bpOf n m w).B, ¬ (3 * m + e₁ ≤ i.val ∧ i.val < 3 * m + e₁ + e₂) := by
    intro i hi ⟨hlo, _⟩
    exact disjoint_left.mp (bpOf n m w).disj_BE hi (by rw [bpOf_E_eq]; simp only [blockE, mem_filter, mem_univ, true_and]; clear * - hlo; omega)
  have hRawA := l5_rawLe_of_disj (heN := by clear * - hm3 he1_le; omega) hSumW hDisjA hLA_mem
  have hRawB := l5_rawLe_of_disj (heN := by clear * - hm3 he1_le; omega) hSumW hDisjB hLB_mem
  have hDatW_fn : ∀ (Llen eBit : ℕ), Llen ≤ 2 ^ m → eBit ≤ f → (Llen * 2 ^ eBit + 1) * 2 ^ m * 2 ^ m * 2 ^ m < 2 ^ E.w := by
    intro Llen eBit hL he
    have hExt : Llen * 2 ^ eBit ≤ 2 ^ (n - 2 * m) :=
      (Nat.mul_le_mul hL (Nat.pow_le_pow_right (by decide) he)).trans
        (by rw [← pow_add]; exact Nat.pow_le_pow_right (by decide) (by clear * - hm3; omega))
    have h1 : Llen * 2 ^ eBit + 1 ≤ 2 ^ (n - 2 * m + 1) := by
      have : 1 ≤ 2 ^ (n - 2 * m) := Nat.one_le_two_pow; rw [pow_succ]; clear * - hExt this; omega
    have h2 : (Llen * 2 ^ eBit + 1) * (2 ^ m * 2 ^ m * 2 ^ m) ≤ 2 ^ (n + m + 1) :=
      calc (Llen * 2 ^ eBit + 1) * (2 ^ m * 2 ^ m * 2 ^ m)
          ≤ 2 ^ (n - 2 * m + 1) * (2 ^ m * 2 ^ m * 2 ^ m) := Nat.mul_le_mul_right _ h1
        _ = 2 ^ (n + m + 1) := by rw [← pow_add, ← pow_add, ← pow_add]; congr 1; clear * - hm3; omega
    have h3 : (Llen * 2 ^ eBit + 1) * 2 ^ m * 2 ^ m * 2 ^ m = (Llen * 2 ^ eBit + 1) * (2 ^ m * 2 ^ m * 2 ^ m) := by ring
    exact lt_of_le_of_lt (h3 ▸ h2) (lt_trans (Nat.pow_lt_pow_right (by decide) (by clear * - hn; omega : n + m + 1 < n + m + 4)) h2n)
  -- 1. `l5TrialSetupC`
  have hm_cap : m + 1 ≤ 4 * cap + 4 := by
    have h1 : m + 1 ≤ 2 ^ m := Nat.lt_two_pow_self
    have h2 : 2 ^ m ≤ 2 ^ (n - 2 * m) := Nat.pow_le_pow_right (by decide) (by clear * - hm3; omega)
    clear * - h1 h2 h2m_cap; omega
  obtain ⟨σ1, c1, d1, hc1, rA1, rS1, rSsh1, hArrM1_1, hArrM2_1, hfr1, ha1, hp1⟩ :=
    l5TrialSetupC_den (E := E) m W P a0 s0 mask σ hw hmw hP0 ha0 hs0 h2W hPP hmask_lt
      (le_trans (Nat.mul_le_mul_left _ hm_cap) hE_cap) rm rW rP rM1 rA0 rS0
  -- 2. `l5TrialLeftC`
  obtain ⟨σ2, c2, d2, hc2, hOK2, hOD2, rLenL2, rTot2, hRL_le, hTot2_le, hSubL2, hfr2, ha2, hp2⟩ :=
    l5TrialLeftC_den (E := E) n m blkM W Tgt P cap logExt tot0 m₁ m₂ j₁ j₂ e₁ e₂ a s_sh L c LA cs1 cs2 σ1
      hn hm_eq hA hw hbm hP0 (by clear * - ha0 hP0; omega) (Nat.mod_lt _ hP0) hLP hPP hP_ks_cap h2n hE_cap hcap_ge hLogExt_eq
      (Nat.add_sub_of_le hm1) (Nat.add_sub_of_le he1_le) h2j2 hKbd.2.2.2 hLA_pos hLA_le hcs1_m1 hcs2_m2 hnd1 hlt1 hnd2 hlt2 hdisj12
      hSumW hRawA hTot0
      (by rw [hfr1 l5m (l5Setup_pres l5m (by simp))]; exact rm)
      (by rw [hfr1 l5RM (l5Setup_pres l5RM (by simp))]; exact rRM)
      (by rw [hfr1 l5Wtot (l5Setup_pres l5Wtot (by simp))]; exact rW)
      (by rw [hfr1 l5PowM (l5Setup_pres l5PowM (by simp))]; exact rPowM)
      (by rw [hfr1 l5Tgt (l5Setup_pres l5Tgt (by simp))]; exact rTgt)
      (by rw [hfr1 l5P (l5Setup_pres l5P (by simp))]; exact rP)
      rA1 rSsh1
      (by rw [hfr1 l5Len (l5Setup_pres l5Len (by simp))]; exact rLen)
      (by rw [hfr1 l5LogExt (l5Setup_pres l5LogExt (by simp))]; exact rLogExt)
      (by rw [hfr1 l5Cap (l5Setup_pres l5Cap (by simp))]; exact rCap)
      (by rw [hfr1 l5Tot (l5Setup_pres l5Tot (by simp))]; exact rTot)
      (by rw [hfr1 l5NA (l5Setup_pres l5NA (by simp))]; exact rNA)
      (by rw [hfr1 l5e1 (l5Setup_pres l5e1 (by simp))]; exact re1)
      (by rw [hfr1 l5m1 (l5Setup_pres l5m1 (by simp))]; exact rm1)
      (by rw [hfr1 l5m2 (l5Setup_pres l5m2 (by simp))]; exact rm2)
      (by rw [hfr1 l5j2 (l5Setup_pres l5j2 (by simp))]; exact rj2)
      (fun idx hidx => by rw [ha1 aL5SumA (by decide) (by decide)]; exact hArrA idx hidx)
      hArrM1_1 hArrM2_1
      (fun j hj => by rw [ha1 aL5W (by decide) (by decide)]; exact hArrW j hj)
  set KL := l5SortNat (l5ExtKeysRaw false W P a (3 * m) e₁ c LA)
  set chunksL := (List.range (2 ^ cs1.length)).flatMap fun xPos =>
    (sigOut (2 ^ m) j₂ cs2).map fun sigW =>
      sideProbeRecs false W Tgt P a s_sh L (3 * m) e₁ (blkM * m) m c LA cs1 KL xPos sigW
  set resL := budgetAccum cap ([], tot0) chunksL
  have hMonoL := budgetAccum_len_add_tot_le cap [] tot0 chunksL (Nat.le_succ_of_le hTot0)
  have hLenL_diff : resL.1.length ≤ resL.2 - tot0 := by
    have h0 : tot0 + resL.1.length ≤ resL.2 := by simpa [resL] using hMonoL.1
    clear * - h0; omega
  have h2_orig : ∀ r, r ∈ [l5m, l5P, l5Cap, l5Wtot, l5RM, l5NB, l5PowM, l5PowF, l5Tgt, l5Fnd,
      l5LogCap, l5LogExt, l5m1, l5m2, l5j1, l5e1, l5e2, l5Len] → σ2.reg r = σ.reg r := fun r hr => by
    rw [hfr2 r (l5Left_pres r (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr ⊢; rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp))]
    exact hfr1 r (l5Setup_pres r (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr ⊢; rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp))
  have hArrF2 : ArrL aL5Fnd fnd0 σ2 := fun idx hidx => by
    rw [ha2 aL5Fnd (by simp), ha1 aL5Fnd (by decide) (by decide)]; exact hArrFnd idx hidx
  have eCap2 : ev E σ2 (.r l5Cap) = cap := by simp [ev, h2_orig l5Cap (by simp), rCap, Nat.mod_eq_of_lt (by clear * - hcap_w; omega : cap < 2 ^ E.w)]
  have eTot2 : ev E σ2 (.r l5Tot) = resL.2 := by simp [ev, rTot2, Nat.mod_eq_of_lt (by clear * - hTot2_le hcap_w; omega : resL.2 < 2 ^ E.w)]
  have hres_eq : res =
      if cap < resL.2 then (fnd0, resL.2)
      else
        let KR := l5SortNat (l5ExtKeysRaw true W P a (3 * m + e₁) e₂ c LB)
        let chunksR := (List.range (2 ^ cs2.length)).flatMap fun xPos =>
          (sigOut (2 ^ m) j₁ cs1).map fun sigW =>
            sideProbeRecs true W Tgt P a s_sh L (3 * m + e₁) e₂ (blkM * m) m c LB cs2 KR xPos sigW
        let resR := budgetAccum cap ([], resL.2) chunksR
        if cap < resR.2 then (fnd0, resR.2)
        else
          let keySpan := 5 * W + Tgt + 2
          let rCap := resR.1.length + 1
          let J := l5SortNat (jKeysRaw P keySpan resR.1)
          let sliceOf : ℕ → List ℕ := fun i =>
            let kL := (resL.1.getD i (0, 0)).1
            let remL := kL % P
            let lo1 := (J.filter (· < (remL * keySpan) * rCap)).length
            let hi1 := (J.filter (· < (remL * keySpan + kL) * rCap)).length
            let lo2 := (J.filter (· < (remL * keySpan + kL + 1) * rCap)).length
            let hi2 := (J.filter (· < ((remL + 1) * keySpan) * rCap)).length
            (J.drop lo1).take (hi1 - lo1) ++ (J.drop lo2).take (hi2 - lo2)
          let chunksJ := (List.range resL.1.length).map fun i =>
            (joinRangeWords m e₁ e₂ f rCap (resL.1.getD i (0, 0)).2 resR.1 (sliceOf i), (sliceOf i).length)
          joinAccum cap (fnd0, resR.2) chunksJ := by
    simp only [res, l5TrialStep, show ¬ (cap < tot0) by clear * - hTot0; omega, ↓reduceIte]; rfl
  have h35m : 35 * m ≤ 35 * (n + 1) ^ 2 * 2 ^ (n - 2 * m) := by
    have hmn : m ≤ n := by clear * - hm_eq hn; omega
    have h1 : m ≤ (n + 1) ^ 2 := by clear * - hmn; nlinarith
    have h2 := Nat.le_mul_of_pos_right ((n + 1) ^ 2) (Nat.two_pow_pos (n - 2 * m))
    have h3 : 35 * m ≤ 35 * ((n + 1) ^ 2 * 2 ^ (n - 2 * m)) := Nat.mul_le_mul_left 35 (h1.trans h2)
    clear * - h3; linarith [show 35 * (n + 1) ^ 2 * 2 ^ (n - 2 * m) = 35 * ((n + 1) ^ 2 * 2 ^ (n - 2 * m)) by ring]
  have h1450 : 35 * (n + 1) ^ 2 * 2 ^ (n - 2 * m) + 700 * (n + 1) ^ 2 * 2 ^ (n - 2 * m) +
      700 * (n + 1) ^ 2 * 2 ^ (n - 2 * m) ≤ 1450 * (n + 1) ^ 2 * 2 ^ (n - 2 * m) := by
    have hsum : 35 * (n + 1) ^ 2 * 2 ^ (n - 2 * m) + 700 * (n + 1) ^ 2 * 2 ^ (n - 2 * m) +
        700 * (n + 1) ^ 2 * 2 ^ (n - 2 * m) = 1435 * (n + 1) ^ 2 * 2 ^ (n - 2 * m) := by ring
    rw [hsum]; exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide : 1435 ≤ 1450))
  by_cases hov1 : cap < resL.2
  · have dskip : den E (.ite (.r l5Cap) (.r l5Tot) .skip (.seq l5TrialRightC (.ite (.r l5Cap) (.r l5Tot) .skip l5JoinC))) σ2 = (.ok σ2, _) :=
      l5_den_ite_t (e1 := .r l5Cap) (e2 := .r l5Tot) rfl rfl (by rw [eCap2, eTot2]; exact hov1) (rfl : den E .skip σ2 = (.ok σ2, 0))
    have hall : den E l5TrialBodyC σ = (.ok σ2, _) := den_seq d1 (den_seq d2 dskip)
    have hres1 : res = (fnd0, resL.2) := by rw [hres_eq, if_pos hov1]
    refine ⟨σ2, _, hall, ?_, by rw [hres1]; exact rTot2, by rw [hres1, h2_orig l5Fnd (by simp)]; exact rFnd,
      by rw [hres1]; exact hArrF2, fun y hy => den_frame (E := E) l5TrialBodyC σ σ2 (by rw [hall]) y hy,
      fun arr harr => by
        have h2a := ha2 arr (by simp only [List.mem_cons, List.not_mem_nil, or_false] at harr ⊢; rcases harr with rfl|rfl|rfl|rfl <;> simp)
        have h1a : σ1.arr arr = σ.arr arr := ha1 arr
          (by simp only [List.mem_cons, List.not_mem_nil, or_false] at harr; rcases harr with rfl|rfl|rfl|rfl <;> decide)
          (by simp only [List.mem_cons, List.not_mem_nil, or_false] at harr; rcases harr with rfl|rfl|rfl|rfl <;> decide)
        exact h2a.trans h1a, hp2.trans hp1⟩
    rw [hres1]; dsimp only
    have h62 : 62 * resL.1.length ≤ (350 * logCap + 290) * (resL.2 - tot0) :=
      Nat.mul_le_mul (by clear * - hLogCap_w; omega) hLenL_diff
    simp only [ecost]; clear * - hc1 hc2 h35m h62 h1450; omega
  · -- 3. `l5TrialRightC`
    obtain ⟨σ3, c3, d3, hc3, hOK3, hOD3, rLenR3, rTot3, hRR_le, hTot3_le, hSubR3, hfr3, ha3, hp3⟩ :=
      l5TrialRightC_den (E := E) n m blkM W Tgt P cap logExt resL.2 m₁ m₂ j₁ j₂ e₁ e₂ a s_sh L c LB cs1 cs2 σ2
        hn hm_eq hA hw hbm hP0 (by clear * - ha0 hP0; omega) (Nat.mod_lt _ hP0) hLP hPP hP_ks_cap h2n hE_cap hcap_ge hLogExt_eq
        (Nat.add_sub_of_le hm1) (Nat.add_sub_of_le he1_le) h2j1 hKbd.2.2.1 hLB_pos hLB_le hcs1_m1 hcs2_m2 hnd1 hlt1 hnd2 hlt2 hdisj12
        hSumW hRawB (Nat.le_of_not_lt hov1)
        (by rw [h2_orig l5m (by simp)]; exact rm) (by rw [h2_orig l5RM (by simp)]; exact rRM)
        (by rw [h2_orig l5Wtot (by simp)]; exact rW) (by rw [h2_orig l5PowM (by simp)]; exact rPowM)
        (by rw [h2_orig l5Tgt (by simp)]; exact rTgt) (by rw [h2_orig l5P (by simp)]; exact rP)
        (by rw [hfr2 l5A (l5Left_pres l5A (by simp))]; exact rA1)
        (by rw [hfr2 l5Ssh (l5Left_pres l5Ssh (by simp))]; exact rSsh1)
        (by rw [h2_orig l5Len (by simp)]; exact rLen) (by rw [h2_orig l5LogExt (by simp)]; exact rLogExt)
        (by rw [h2_orig l5Cap (by simp)]; exact rCap) rTot2
        (by rw [h2_orig l5NB (by simp)]; exact rNB) (by rw [h2_orig l5e1 (by simp)]; exact re1)
        (by rw [h2_orig l5e2 (by simp)]; exact re2) (by rw [h2_orig l5m1 (by simp)]; exact rm1)
        (by rw [h2_orig l5m2 (by simp)]; exact rm2) (by rw [h2_orig l5j1 (by simp)]; exact rj1)
        (fun idx hidx => by rw [ha2 aL5SumB (by simp), ha1 aL5SumB (by decide) (by decide)]; exact hArrB idx hidx)
        (fun idx hidx => by rw [ha2 aL5M2 (by simp)]; exact hArrM2_1 idx hidx)
        (fun idx hidx => by rw [ha2 aL5M1 (by simp)]; exact hArrM1_1 idx hidx)
        (fun j hj => by rw [ha2 aL5W (by simp), ha1 aL5W (by decide) (by decide)]; exact hArrW j hj)
    set KR := l5SortNat (l5ExtKeysRaw true W P a (3 * m + e₁) e₂ c LB)
    set chunksR := (List.range (2 ^ cs2.length)).flatMap fun xPos =>
      (sigOut (2 ^ m) j₁ cs1).map fun sigW =>
        sideProbeRecs true W Tgt P a s_sh L (3 * m + e₁) e₂ (blkM * m) m c LB cs2 KR xPos sigW
    set resR := budgetAccum cap ([], resL.2) chunksR
    have hMonoR := budgetAccum_len_add_tot_le cap [] resL.2 chunksR hTot2_le
    have hLenR_diff : resR.1.length ≤ resR.2 - resL.2 := by
      have h0 : resL.2 + resR.1.length ≤ resR.2 := by simpa [resR] using hMonoR.1
      clear * - h0; omega
    have h3_orig : ∀ r, r ∈ [l5PowM, l5PowF, l5Wtot, l5Tgt, l5P, l5Cap, l5LogCap, l5e1, l5e2, l5Fnd] → σ3.reg r = σ.reg r :=
      fun r hr => by
        rw [hfr3 r (l5Right_pres r (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr ⊢; rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp))]
        exact h2_orig r (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr ⊢; rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp)
    have hArrF3 : ArrL aL5Fnd fnd0 σ3 := fun idx hidx => by rw [ha3 aL5Fnd (by simp)]; exact hArrF2 idx hidx
    have eCap3 : ev E σ3 (.r l5Cap) = cap := by simp [ev, h3_orig l5Cap (by simp), rCap, Nat.mod_eq_of_lt (by clear * - hcap_w; omega : cap < 2 ^ E.w)]
    have eTot3 : ev E σ3 (.r l5Tot) = resR.2 := by simp [ev, rTot3, Nat.mod_eq_of_lt (by clear * - hTot3_le hcap_w; omega : resR.2 < 2 ^ E.w)]
    by_cases hov2 : cap < resR.2
    · have dskip2 : den E (.ite (.r l5Cap) (.r l5Tot) .skip l5JoinC) σ3 = (.ok σ3, _) :=
        l5_den_ite_t (e1 := .r l5Cap) (e2 := .r l5Tot) rfl rfl (by rw [eCap3, eTot3]; exact hov2) (rfl : den E .skip σ3 = (.ok σ3, 0))
      have dite1 := l5_den_ite_f (e1 := .r l5Cap) (e2 := .r l5Tot) (s1 := .skip) rfl rfl (by rw [eCap2, eTot2]; exact hov1) (den_seq d3 dskip2)
      have hall : den E l5TrialBodyC σ = (.ok σ3, _) := den_seq d1 (den_seq d2 dite1)
      have hres2 : res = (fnd0, resR.2) := by rw [hres_eq, if_neg hov1, if_pos hov2]
      refine ⟨σ3, _, hall, ?_, by rw [hres2]; exact rTot3, by rw [hres2, h3_orig l5Fnd (by simp)]; exact rFnd,
        by rw [hres2]; exact hArrF3, fun y hy => den_frame (E := E) l5TrialBodyC σ σ3 (by rw [hall]) y hy,
        fun arr harr => by
          have h3a := ha3 arr (by simp only [List.mem_cons, List.not_mem_nil, or_false] at harr ⊢; rcases harr with rfl|rfl|rfl|rfl <;> simp)
          have h2a := ha2 arr (by simp only [List.mem_cons, List.not_mem_nil, or_false] at harr ⊢; rcases harr with rfl|rfl|rfl|rfl <;> simp)
          have h1a : σ1.arr arr = σ.arr arr := ha1 arr
            (by simp only [List.mem_cons, List.not_mem_nil, or_false] at harr; rcases harr with rfl|rfl|rfl|rfl <;> decide)
            (by simp only [List.mem_cons, List.not_mem_nil, or_false] at harr; rcases harr with rfl|rfl|rfl|rfl <;> decide)
          exact h3a.trans (h2a.trans h1a), hp3.trans (hp2.trans hp1)⟩
      rw [hres2]; dsimp only
      have htot_mono1 : tot0 ≤ resL.2 := hMonoL.2
      have htot_mono2 : resL.2 ≤ resR.2 := hMonoR.2
      have h62 : 62 * resL.1.length + 62 * resR.1.length ≤ (350 * logCap + 290) * (resR.2 - tot0) := by
        have h1 : resL.1.length + resR.1.length ≤ resR.2 - tot0 := by clear * - hLenL_diff hLenR_diff htot_mono1 htot_mono2; omega
        exact (by ring : 62 * resL.1.length + 62 * resR.1.length = 62 * (resL.1.length + resR.1.length)) ▸
          Nat.mul_le_mul (by clear * - hLogCap_w; omega) h1
      simp only [ecost]; clear * - hc1 hc2 hc3 h35m h62 h1450; omega
    · -- 4. `l5JoinC` via factored `l5TrialJoinWrap_den`
      have hSumW_bm : ∑ i ∈ range (blkM * m + m), c i ≤ W :=
        le_trans (sum_le_sum_of_subset fun i hi => mem_range.mpr (lt_of_lt_of_le (mem_range.mp hi) hbm)) hSumW
      have hRecW_fn : ∀ (Llen eBit : ℕ) (r : ℕ × ℕ), Llen ≤ 2 ^ m → eBit ≤ f →
          L5RecValid (2 ^ m) (Llen * 2 ^ eBit) (5 * W + Tgt + 2) r → r.2 < 2 ^ E.w := by
        intro Llen eBit r hL he hV
        have hBpos : 0 < 2 ^ m := Nat.two_pow_pos m
        have h1 : r.2 < (Llen * 2 ^ eBit) * 2 ^ m * 2 ^ m * 2 ^ m :=
          (Nat.div_lt_iff_lt_mul hBpos).mp ((Nat.div_lt_iff_lt_mul hBpos).mp ((Nat.div_lt_iff_lt_mul hBpos).mp hV.2.1))
        have h2 := hDatW_fn Llen eBit hL he
        have h3 : Llen * 2 ^ eBit * 2 ^ m * 2 ^ m * 2 ^ m ≤ (Llen * 2 ^ eBit + 1) * 2 ^ m * 2 ^ m * 2 ^ m :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.le_succ _)))
        exact lt_of_lt_of_le h1 (le_trans h3 h2.le) |> fun _ => lt_of_lt_of_le h1 h3 |>.trans h2
      have hLVal : ∀ r ∈ resL.1, L5RecValid (2 ^ m) (2 ^ m * 2 ^ e₁) (5 * W + Tgt + 2) r ∧ r.2 < 2 ^ E.w := by
        intro r hr
        have hv := sideAllRecs_recValid
          hP0 hLP hnd1 hlt1 hnd2 hlt2 (l5SortNat_perm (l5ExtKeysRaw false W P a (3 * m) e₁ c LA))
          (l5SortNat_sorted (l5ExtKeysRaw false W P a (3 * m) e₁ c LA))
          ((l5SortNat_perm (l5ExtKeysRaw false W P a (3 * m) e₁ c LA)).nodup_iff.mpr (l5ExtKeysRaw_nodup _ _ _ _ _ _ _ _))
          hSumW_bm hRawA (hSubL2 r hr)
        exact ⟨⟨hv.1, lt_of_lt_of_le hv.2.1 (Nat.mul_le_mul_right _ hLA_le), hv.2.2⟩, hRecW_fn LA.length e₁ r hLA_le he1_le hv⟩
      have hRVal : ∀ r ∈ resR.1, L5RecValid (2 ^ m) (2 ^ m * 2 ^ e₂) (5 * W + Tgt + 2) r ∧ r.2 < 2 ^ E.w := by
        intro r hr
        have hv := sideAllRecs_recValid
          hP0 hLP hnd2 hlt2 hnd1 hlt1 (l5SortNat_perm (l5ExtKeysRaw true W P a (3 * m + e₁) e₂ c LB))
          (l5SortNat_sorted (l5ExtKeysRaw true W P a (3 * m + e₁) e₂ c LB))
          ((l5SortNat_perm (l5ExtKeysRaw true W P a (3 * m + e₁) e₂ c LB)).nodup_iff.mpr (l5ExtKeysRaw_nodup _ _ _ _ _ _ _ _))
          hSumW_bm hRawB (hSubR3 r hr)
        exact ⟨⟨hv.1, lt_of_lt_of_le hv.2.1 (Nat.mul_le_mul_right _ hLB_le), hv.2.2⟩, hRecW_fn LB.length e₂ r hLB_le (Nat.sub_le _ _) hv⟩
      obtain ⟨σ4, c4, d4, hc4, hArrF4, rFnd4, rTot4, ha4, hp4⟩ :=
        l5TrialJoinWrap_den (E := E) n m e₁ e₂ f W Tgt P cap logCap resR.2 resL.1 resR.1 fnd0 σ3
          hA hw hP0 hmw hfw (Nat.add_sub_of_le he1_le) hP_ks_cap h2n (Nat.add_sub_of_le hm3) hcap_w hLogCap_w hCapLog hE_cap
          hLVal hRVal (Nat.le_of_not_lt hov2) (hRL_le.trans (Nat.sub_le _ _)) (hRR_le.trans (Nat.sub_le _ _))
          (hFnd0_t.trans (hMonoL.2.trans hMonoR.2)) hFnd0_c
          (by rw [h3_orig l5PowM (by simp)]; exact rPowM) (by rw [h3_orig l5PowF (by simp)]; exact rPowF)
          (by rw [h3_orig l5Wtot (by simp)]; exact rW) (by rw [h3_orig l5Tgt (by simp)]; exact rTgt)
          (by rw [h3_orig l5P (by simp)]; exact rP) (by rw [h3_orig l5Cap (by simp)]; exact rCap)
          (by rw [h3_orig l5LogCap (by simp)]; exact rLogCap) (by rw [h3_orig l5e1 (by simp)]; exact re1)
          (by rw [h3_orig l5e2 (by simp)]; exact re2)
          (by rw [hfr3 l5LenL (l5Right_pres l5LenL (by simp))]; exact rLenL2)
          rLenR3 rTot3 (by rw [h3_orig l5Fnd (by simp)]; exact rFnd)
          (fun idx hidx => by rw [ha3 aL5RLKey (by simp)]; exact hOK2 idx hidx)
          (fun idx hidx => by rw [ha3 aL5RLDat (by simp)]; exact hOD2 idx hidx)
          hOK3 hOD3 hArrF3
      have dite2 := l5_den_ite_f (e1 := .r l5Cap) (e2 := .r l5Tot) (s1 := .skip) rfl rfl (by rw [eCap3, eTot3]; exact hov2) d4
      have dite1 := l5_den_ite_f (e1 := .r l5Cap) (e2 := .r l5Tot) (s1 := .skip) rfl rfl (by rw [eCap2, eTot2]; exact hov1) (den_seq d3 dite2)
      have hall : den E l5TrialBodyC σ = (.ok σ4, _) := den_seq d1 (den_seq d2 dite1)
      have hres3 := hres_eq
      rw [if_neg hov1, if_neg hov2] at hres3
      refine ⟨σ4, _, hall, ?_, by rw [hres3]; exact rTot4, by rw [hres3]; exact rFnd4,
        by rw [hres3]; exact hArrF4, fun y hy => den_frame (E := E) l5TrialBodyC σ σ4 (by rw [hall]) y hy,
        fun arr harr => by
          have h4a := ha4 arr harr
          have h3a := ha3 arr (by simp only [List.mem_cons, List.not_mem_nil, or_false] at harr ⊢; rcases harr with rfl|rfl|rfl|rfl <;> simp)
          have h2a := ha2 arr (by simp only [List.mem_cons, List.not_mem_nil, or_false] at harr ⊢; rcases harr with rfl|rfl|rfl|rfl <;> simp)
          have h1a : σ1.arr arr = σ.arr arr := ha1 arr
            (by simp only [List.mem_cons, List.not_mem_nil, or_false] at harr; rcases harr with rfl|rfl|rfl|rfl <;> decide)
            (by simp only [List.mem_cons, List.not_mem_nil, or_false] at harr; rcases harr with rfl|rfl|rfl|rfl <;> decide)
          exact h4a.trans (h3a.trans (h2a.trans h1a)), hp4.trans (hp3.trans (hp2.trans hp1))⟩
      have htot1 : tot0 ≤ resL.2 := hMonoL.2
      have htot2 : resL.2 ≤ resR.2 := hMonoR.2
      have htot3 : resR.2 ≤ res.2 := by rw [hres3]; exact (joinAccum_mono_tot cap fnd0 resR.2 (Nat.le_succ_of_le (Nat.le_of_not_lt hov2)) _).1
      have hR_term : 62 * resR.1.length + 350 * (resR.1.length * logCap) + 32 * resR.1.length ≤
          (350 * logCap + 290) * (resR.2 - resL.2) := by
        have h2 : (350 * logCap + 94) * resR.1.length ≤ (350 * logCap + 290) * (resR.2 - resL.2) :=
          Nat.mul_le_mul (by clear * - hLogCap_w; omega) hLenR_diff
        have hring : 62 * resR.1.length + 350 * (resR.1.length * logCap) + 32 * resR.1.length = (350 * logCap + 94) * resR.1.length := by ring
        clear * - h2 hring; omega
      have hL_term : 62 * resL.1.length + resL.1.length * (172 * logCap + 225) ≤
          (350 * logCap + 290) * (resL.2 - tot0) := by
        have h1 : (172 * logCap + 287) * resL.1.length ≤ (350 * logCap + 290) * (resL.2 - tot0) :=
          Nat.mul_le_mul (by clear * - hLogCap_w; omega) hLenL_diff
        have hring : 62 * resL.1.length + resL.1.length * (172 * logCap + 225) = (172 * logCap + 287) * resL.1.length := by ring
        clear * - h1 hring; omega
      have hJ_term : 144 * (res.2 - resR.2) ≤ (350 * logCap + 290) * (res.2 - resR.2) :=
        Nat.mul_le_mul_right _ (by clear * - hLogCap_w; omega)
      have hsum_tel : (350 * logCap + 290) * (resL.2 - tot0) + (350 * logCap + 290) * (resR.2 - resL.2) +
          (350 * logCap + 290) * (res.2 - resR.2) = (350 * logCap + 290) * (res.2 - tot0) := by
        rw [← mul_add, ← mul_add]; congr 1; clear * - htot1 htot2 htot3; omega
      rw [← hres3] at hc4
      simp only [ecost]
      clear * - hc1 hc2 hc3 hc4 h35m h1450 hR_term hL_term hJ_term hsum_tel; omega

private def l5PersRegs : List ℕ :=
  [l5N, l5m, l5f, l5P, l5Ka, l5LcP, l5Cap, l5Wtot, l5RM, l5NM, l5NA, l5NB,
    l5PowM, l5PowF, l5Tgt, l5LogCap, l5LogExt]

private def l5LayerRegs : List ℕ :=
  l5PersRegs ++ [l5K, l5m1, l5m2, l5j1, l5j2, l5e1, l5e2, l5LayK, l5Len, l5Rk]

private theorem l5Layer_pres : ∀ r ∈ l5PersRegs, r ∉ wr l5LayerC := by
  intro r hr
  have hall : l5PersRegs.all (fun x => decide (x ∉ wr l5LayerC)) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp hall r hr)

private theorem l5Trial_pres : ∀ r ∈ l5LayerRegs, r ∉ wr l5TrialC := by
  intro r hr
  have hall : l5LayerRegs.all (fun x => decide (x ∉ wr l5TrialC)) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp hall r hr)

private theorem l5Draw_pres : ∀ r ∈ l5LayerRegs ++ [l5Tot, l5Fnd], r ∉ wr l5DrawC := by
  intro r hr
  have hall : (l5LayerRegs ++ [l5Tot, l5Fnd]).all (fun x => decide (x ∉ wr l5DrawC)) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp hall r hr)

private theorem l5LP_pres : ∀ r ∈ l5PersRegs ++ [l5K, l5Tot, l5Fnd], r ∉ wr l5LayerParamsC := by
  intro r hr
  have hall : (l5PersRegs ++ [l5K, l5Tot, l5Fnd]).all (fun x => decide (x ∉ wr l5LayerParamsC)) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp hall r hr)

private theorem l5_seqL_dsValid {w n P m : ℕ} (hm : m = mBlock cfgR3 n) (ρw : ℕ → BitVec w) (L : List ℕ) (q : ℕ)
    (hall : ∀ j ∈ L, activeLayerR3 n j) :
    l5DsValid n P (runP (seqL L fun j => l5DrawTrial P m (m1Layer cfgR3 m j) (n ^ 2)) ρw q).1 := by
  subst hm
  exact l5_seqL_valid_aux (m := mBlock cfgR3 n) (act := activeLayerR3 n)
    (fm := m1Layer cfgR3 (mBlock cfgR3 n)) ρw L q hall

private theorem l5_fold_props {n W Tgt P cap : ℕ} [NeZero P]
    (hn : 100000 ≤ n) (hP_lo : 2 ^ Liu5.L0R3 n ≤ P) (c : ℕ → ℕ) (LA LB : List ℕ)
    (hSumW : ∑ j ∈ range n, c j ≤ W) (hLA_nd : LA.Nodup) (hLB_nd : LB.Nodup)
    (hLA_le : LA.length ≤ 2 ^ mBlock cfgR3 n) (hLB_le : LB.length ≤ 2 ^ mBlock cfgR3 n)
    (hLA_mem : ∀ x : ℕ, x ∈ LA ↔ (x : ℤ) ∈ sumSet (fun i : Fin n => (c i.val : ℤ)) (bpOf n (mBlock cfgR3 n) (fun i => (c i.val : ℤ))).A)
    (hLB_mem : ∀ x : ℕ, x ∈ LB ↔ (x : ℤ) ∈ sumSet (fun i : Fin n => (c i.val : ℤ)) (bpOf n (mBlock cfgR3 n) (fun i => (c i.val : ℤ))).B)
    (ds : List (ℕ × Option (Finset ℕ × ℕ × ℕ))) (st0 : List ℕ × ℕ)
    (hval : l5DsValid n P ds) (h1 : st0.2 ≤ cap + 1) (h2 : st0.1.length ≤ st0.2) (h3 : st0.1.length ≤ cap)
    (h4 : ∀ cw ∈ st0.1, ClWordValid n (mBlock cfgR3 n) LA LB cw) :
    let m := mBlock cfgR3 n
    let blkM := bpMIdx n m (fun i => (c i.val : ℤ))
    let st' := ds.foldl (l5TrialStep n m blkM W Tgt P cap c LA LB) st0
    st'.2 ≤ cap + 1 ∧ st'.1.length ≤ st'.2 ∧ st'.1.length ≤ cap ∧ st0.2 ≤ st'.2 ∧
    (∀ cw ∈ st'.1, ClWordValid n m LA LB cw) := by
  induction ds generalizing st0 with
  | nil => exact ⟨h1, h2, h3, le_rfl, h4⟩
  | cons p rest ih =>
    have hpv := hval p List.mem_cons_self
    obtain ⟨ht1, hft1, hfc1, hmo1, _, hgood1, _⟩ :=
      l5TrialStep_props hn hP_lo c LA LB hSumW hLA_nd hLB_nd hLA_le hLB_le hLA_mem hLB_mem h1 h2 h3 hpv.1 hpv.2
    have hcw1 : ∀ cw ∈ (l5TrialStep n (mBlock cfgR3 n) (bpMIdx n (mBlock cfgR3 n) (fun i => (c i.val : ℤ))) W Tgt P cap c LA LB st0 p).1,
        ClWordValid n (mBlock cfgR3 n) LA LB cw := fun cw hcw => by
      rcases hgood1 cw hcw with h | h; exact h4 cw h; exact h.1
    obtain ⟨ht2, hft2, hfc2, hmo2, hcw2⟩ :=
      ih _ (fun q hq => hval q (List.mem_cons_of_mem _ hq)) ht1 hft1 hfc1 hcw1
    exact ⟨ht2, hft2, hfc2, hmo1.trans hmo2, hcw2⟩

private theorem runP_seqL_nil {w : ℕ} {α : Type} (f : ℕ → Prog (BitVec w) α)
    (ρ : ℕ → BitVec w) (pos0 : ℕ) :
    runP (seqL [] f) ρ pos0 = ([], pos0) := by
  simp only [seqL, runP_ret]

private def repSnoc (k : ℕ) : ℕ → List ℕ
  | 0 => []
  | t + 1 => repSnoc k t ++ [k]

private theorem repSnoc_eq_replicate (k : ℕ) : ∀ t, repSnoc k t = List.replicate t k
  | 0 => rfl
  | t + 1 => by rw [repSnoc, repSnoc_eq_replicate k t, List.replicate_succ']

private theorem runP_seqL_repSnoc_succ {w : ℕ} {α : Type} (f : ℕ → Prog (BitVec w) α)
    (ρ : ℕ → BitVec w) (k pos0 t : ℕ) :
    let prev := runP (seqL (repSnoc k t) f) ρ pos0
    let one := runP (f k) ρ prev.2
    runP (seqL (repSnoc k (t + 1)) f) ρ pos0 = (prev.1 ++ [(k, one.1)], one.2) := by
  intro prev one
  rw [repSnoc, runP_seqL_append, runP_seqL_cons]
  simp only [seqL, runP_ret]; rfl

private theorem runP_seqL_repSnoc_snd {w : ℕ} {α : Type} (f : ℕ → Prog (BitVec w) α)
    (ρ : ℕ → BitVec w) (k pos0 t : ℕ) :
    (runP (seqL (repSnoc k (t + 1)) f) ρ pos0).2 =
      (runP (f k) ρ (runP (seqL (repSnoc k t) f) ρ pos0).2).2 := by
  rw [runP_seqL_repSnoc_succ]

private theorem runP_seqL_repSnoc_app {w : ℕ} {α : Type} (f : ℕ → Prog (BitVec w) α)
    (ρ : ℕ → BitVec w) (k pos0 t : ℕ) :
    let prev := runP (seqL (repSnoc k t) f) ρ pos0
    let one := runP (seqL [k] f) ρ prev.2
    runP (seqL (repSnoc k (t + 1)) f) ρ pos0 = (prev.1 ++ one.1, one.2) := by
  intro prev one
  rw [repSnoc, runP_seqL_append]

private theorem foldl_append_eq {α β : Type} (step : α → β → α) (st0 : α)
    {l l1 l2 : List β} (hl : l = l1 ++ l2) :
    l.foldl step st0 = l2.foldl step (l1.foldl step st0) := by
  rw [hl, List.foldl_append]

private theorem foldl_append_single {α β : Type} (step : α → β → α) (st0 : α)
    {l l1 : List β} {x : β} (hl : l = l1 ++ [x]) :
    l.foldl step st0 = step (l1.foldl step st0) x := by
  rw [hl, List.foldl_append, List.foldl_cons, List.foldl_nil]

private theorem l5_fold_eq_mono {n W Tgt P cap : ℕ} [NeZero P]
    (hn : 100000 ≤ n) (hP_lo : 2 ^ Liu5.L0R3 n ≤ P) (c : ℕ → ℕ) (LA LB : List ℕ)
    (hSumW : ∑ j ∈ range n, c j ≤ W) (hLA_nd : LA.Nodup) (hLB_nd : LB.Nodup)
    (hLA_le : LA.length ≤ 2 ^ mBlock cfgR3 n) (hLB_le : LB.length ≤ 2 ^ mBlock cfgR3 n)
    (hLA_mem : ∀ x : ℕ, x ∈ LA ↔ (x : ℤ) ∈ sumSet (fun i : Fin n => (c i.val : ℤ)) (bpOf n (mBlock cfgR3 n) (fun i => (c i.val : ℤ))).A)
    (hLB_mem : ∀ x : ℕ, x ∈ LB ↔ (x : ℤ) ∈ sumSet (fun i : Fin n => (c i.val : ℤ)) (bpOf n (mBlock cfgR3 n) (fun i => (c i.val : ℤ))).B)
    (ds1 ds2 ds3 : List (ℕ × Option (Finset ℕ × ℕ × ℕ))) (st0 : List ℕ × ℕ)
    (heq : ds3 = ds1 ++ ds2) (hval1 : l5DsValid n P ds1) (hval2 : l5DsValid n P ds2)
    (h1 : st0.2 ≤ cap + 1) (h2 : st0.1.length ≤ st0.2) (h3 : st0.1.length ≤ cap)
    (h4 : ∀ cw ∈ st0.1, ClWordValid n (mBlock cfgR3 n) LA LB cw) :
    let m := mBlock cfgR3 n
    let blkM := bpMIdx n m (fun i => (c i.val : ℤ))
    (ds1.foldl (l5TrialStep n m blkM W Tgt P cap c LA LB) st0).2 ≤
      (ds3.foldl (l5TrialStep n m blkM W Tgt P cap c LA LB) st0).2 := by
  subst heq
  intro m blkM
  rw [List.foldl_append]
  set st1 := ds1.foldl (l5TrialStep n m blkM W Tgt P cap c LA LB) st0
  have hp1 := l5_fold_props (Tgt := Tgt) (cap := cap) hn hP_lo c LA LB hSumW hLA_nd hLB_nd hLA_le hLB_le hLA_mem hLB_mem
    ds1 st0 hval1 h1 h2 h3 h4
  exact (l5_fold_props (Tgt := Tgt) (cap := cap) hn hP_lo c LA LB hSumW hLA_nd hLB_nd hLA_le hLB_le hLA_mem hLB_mem
    ds2 st1 hval2 hp1.1 hp1.2.1 hp1.2.2.1 hp1.2.2.2.2).2.2.2.1

private theorem arrL_of_eq {a : ℕ} {L1 L2 : List ℕ} {σ : St} (h : L1 = L2) (hA : ArrL a L1 σ) :
    ArrL a L2 σ := h ▸ hA

private theorem l5TrialStep_of_gt {n m blkM W Tgt P cap : ℕ} {c : ℕ → ℕ} {LA LB : List ℕ}
    {st : List ℕ × ℕ} {k a0 s0 : ℕ} {S : Finset ℕ} (hov : cap < st.2) :
    l5TrialStep n m blkM W Tgt P cap c LA LB st (k, some (S, a0, s0)) = st := by
  unfold l5TrialStep; simp only [hov, ↓reduceIte]

private theorem l5LayerTrialsC_den (ρw : ℕ → BitVec E.w) (hρ : ∀ p, E.ρ p = (ρw p).toNat)
    (n W Tgt P LcP cap logCap logExt k Rk pos0 : ℕ) [NeZero P]
    (c : ℕ → ℕ) (LA LB : List ℕ) (st0 : List ℕ × ℕ) (τ2 : St)
    (hn : 100000 ≤ n) (hA : 1 ≤ E.A) (hw : 1 ≤ E.w) (hactk : activeLayerR3 n k)
    (hP_lo : 2 ^ Liu5.L0R3 n ≤ P) (hP2 : 2 ≤ P) (hPP : P * P < 2 ^ E.w)
    (hP_ks_cap : P * (5 * W + Tgt + 2) * (cap + 1) < 2 ^ E.w)
    (h2n : 2 ^ (n + mBlock cfgR3 n + 4) < 2 ^ E.w)
    (hE_cap : E.A * (4 * cap + 4) ≤ 2 ^ (E.w - 1))
    (hcap_ge : 2 ^ (4823794 * n / 10000000) ≤ cap) (hcap_w : 4 * cap + 4 < 2 ^ E.w)
    (hmw : mBlock cfgR3 n < E.w) (hn2_2w : n ^ 2 < 2 ^ E.w) (hLcP_w : LcP < 2 ^ E.w)
    (hbL : bitsFor P ≤ LcP + 1) (hbw : bitsFor P < E.w) (hρw : ∀ p, E.ρ p < 2 ^ E.w)
    (hLogCap_w : logCap < 2 ^ E.w) (hCapLog : cap + 1 < 2 ^ logCap)
    (hLogExt_eq : logExt = mBlock cfgR3 n + (n - 3 * mBlock cfgR3 n) + 1)
    (hRk_w : Rk < 2 ^ E.w)
    (hDraw_le_base : m1Layer cfgR3 (mBlock cfgR3 n) k * (50 * mBlock cfgR3 n + 23 * n ^ 2 + 203) +
      10 * mBlock cfgR3 n + 30 * LcP + 46 * n ^ 2 + 220 + 650 ≤
      50 * (n + 1) ^ 2 * 2 ^ (n - 2 * mBlock cfgR3 n))
    (hSumW : ∑ j ∈ range n, c j ≤ W) (hLA_pos : 0 < LA.length) (hLB_pos : 0 < LB.length)
    (hLA_nd : LA.Nodup) (hLB_nd : LB.Nodup)
    (hLA_le : LA.length ≤ 2 ^ mBlock cfgR3 n) (hLB_le : LB.length ≤ 2 ^ mBlock cfgR3 n)
    (hLA_mem : ∀ x : ℕ, x ∈ LA ↔ (x : ℤ) ∈ sumSet (fun i : Fin n => (c i.val : ℤ)) (bpOf n (mBlock cfgR3 n) (fun i => (c i.val : ℤ))).A)
    (hLB_mem : ∀ x : ℕ, x ∈ LB ↔ (x : ℤ) ∈ sumSet (fun i : Fin n => (c i.val : ℤ)) (bpOf n (mBlock cfgR3 n) (fun i => (c i.val : ℤ))).B)
    (hst0_1 : st0.2 ≤ cap + 1) (hst0_2 : st0.1.length ≤ st0.2) (hst0_3 : st0.1.length ≤ cap)
    (hst0_4 : ∀ cw ∈ st0.1, ClWordValid n (mBlock cfgR3 n) LA LB cw)
    (rm : τ2.reg l5m = mBlock cfgR3 n) (rP : τ2.reg l5P = P) (rKa : τ2.reg l5Ka = n ^ 2)
    (rLcP : τ2.reg l5LcP = LcP) (rCap : τ2.reg l5Cap = cap) (rW : τ2.reg l5Wtot = W)
    (rRM : τ2.reg l5RM = bpMIdx n (mBlock cfgR3 n) (fun i => (c i.val : ℤ)))
    (rNA : τ2.reg l5NA = LA.length) (rNB : τ2.reg l5NB = LB.length)
    (rPowM : τ2.reg l5PowM = 2 ^ mBlock cfgR3 n) (rPowF : τ2.reg l5PowF = 2 ^ (n - 3 * mBlock cfgR3 n))
    (rTgt : τ2.reg l5Tgt = Tgt) (rLogCap : τ2.reg l5LogCap = logCap) (rLogExt : τ2.reg l5LogExt = logExt)
    (rm1 : τ2.reg l5m1 = m1Layer cfgR3 (mBlock cfgR3 n) k)
    (rm2 : τ2.reg l5m2 = mBlock cfgR3 n - m1Layer cfgR3 (mBlock cfgR3 n) k)
    (rj1 : τ2.reg l5j1 = j1Layer cfgR3 (mBlock cfgR3 n) k)
    (rj2 : τ2.reg l5j2 = j2Layer cfgR3 (mBlock cfgR3 n) k)
    (re1 : τ2.reg l5e1 = e1Layer cfgR3 n (mBlock cfgR3 n) k)
    (re2 : τ2.reg l5e2 = (n - 3 * mBlock cfgR3 n) - e1Layer cfgR3 n (mBlock cfgR3 n) k)
    (rLen : τ2.reg l5Len = intervalLen P (l5LayerK (mBlock cfgR3 n) k))
    (rRk : τ2.reg l5Rk = Rk)
    (hp2 : τ2.pos = pos0) (rTot2 : τ2.reg l5Tot = st0.2) (rFnd2 : τ2.reg l5Fnd = st0.1.length)
    (hArrF2 : ArrL aL5Fnd st0.1 τ2)
    (hArrW : ∀ j < n, τ2.arr aL5W j = c j)
    (hArrA : ArrL aL5SumA LA τ2) (hArrB : ArrL aL5SumB LB τ2) :
    let m := mBlock cfgR3 n
    let blkM := bpMIdx n m (fun i => (c i.val : ℤ))
    let Cbase := 1500 * (n + 1) ^ 2 * 2 ^ (n - 2 * m)
    let trDraw := runP (seqL (List.replicate Rk k) fun j => l5DrawTrial P m (m1Layer cfgR3 m j) (n ^ 2)) ρw pos0
    let trSt := trDraw.1.foldl (l5TrialStep n m blkM W Tgt P cap c LA LB) st0
    ∃ τ3 cTr, den E (.rep l5Tr l5Rk l5TrialC) τ2 = (.ok (τ3.set l5Tr Rk), cTr) ∧
      cTr ≤ Rk * (Cbase + 3) + (350 * logCap + 290) * (trSt.2 - st0.2) + 4 ∧
      τ3.pos = trDraw.2 ∧ τ3.reg l5Tot = trSt.2 ∧ τ3.reg l5Fnd = trSt.1.length ∧
      ArrL aL5Fnd trSt.1 τ3 ∧
      (∀ arr, arr ∈ [aL5W, aL5Bin, aL5SumA, aL5SumB] → τ3.arr arr = τ2.arr arr) := by
  intro m blkM Cbase
  have hm_eq : m = 31909 * n / 100000 := rfl
  have hPw : P < 2 ^ E.w := lt_of_le_of_lt (Nat.le_mul_of_pos_left P (by clear * - hP2; omega)) hPP
  have hm1_le : m1Layer cfgR3 m k ≤ m := (activeLayerR3_params n k hn hactk).1
  have hm_cap_t : m + 1 ≤ 4 * cap + 4 := by
    have hmn : m + 1 ≤ n + 1 := by clear * - hn hm_eq; omega
    have hsq : m + 1 ≤ (n + 1) * (n + 1) := hmn.trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos n))
    have hq := quad_le_two_pow_div10 n hn
    have h65 : (n + 1) * (n + 1) ≤ 65 * (n + 1) * (n + 1) := by
      have : 1 * ((n + 1) * (n + 1)) ≤ 65 * ((n + 1) * (n + 1)) := Nat.mul_le_mul_right _ (by decide)
      clear * - this; linarith [show 65 * (n + 1) * (n + 1) = 65 * ((n + 1) * (n + 1)) by ring]
    have h2m_cap : 2 ^ (n - 2 * m) ≤ cap :=
      (Nat.pow_le_pow_right (by decide) (by clear * - hn hm_eq; omega : n - 2 * m ≤ 4823794 * n / 10000000)).trans hcap_ge
    have h2d : 2 ^ (n / 10) ≤ 2 ^ (n - 2 * m) := Nat.pow_le_pow_right (by decide) (by clear * - hn hm_eq; omega)
    clear * - hsq h65 hq h2d h2m_cap; omega
  let trDrawF : ℕ → List (ℕ × Option (Finset ℕ × ℕ × ℕ)) × ℕ := fun t =>
    runP (seqL (repSnoc k t) fun j => l5DrawTrial P m (m1Layer cfgR3 m j) (n ^ 2)) ρw pos0
  let trStF : ℕ → List ℕ × ℕ := fun t =>
    (trDrawF t).1.foldl (l5TrialStep n m blkM W Tgt P cap c LA LB) st0
  have htrDraw0 : trDrawF 0 = ([], pos0) :=
    runP_seqL_nil (fun j => l5DrawTrial P m (m1Layer cfgR3 m j) (n ^ 2)) ρw pos0
  have htrSt0 : trStF 0 = st0 := by dsimp only [trStF]; rw [htrDraw0]; rfl
  have hTrDraw_succ : ∀ t,
      let one := runP (l5DrawTrial (w := E.w) P m (m1Layer cfgR3 m k) (n ^ 2)) ρw (trDrawF t).2
      trDrawF (t + 1) = ((trDrawF t).1 ++ [(k, one.1)], one.2) := fun t =>
    runP_seqL_repSnoc_succ (fun j => l5DrawTrial P m (m1Layer cfgR3 m j) (n ^ 2)) ρw k pos0 t
  have hTrValid : ∀ t, l5DsValid n P (trDrawF t).1 := fun t =>
    l5_seqL_dsValid rfl ρw (repSnoc k t) pos0 (fun j hj => by
      rw [repSnoc_eq_replicate] at hj
      obtain ⟨_, rfl⟩ := List.mem_replicate.mp hj; exact hactk)
  have hTrProps : ∀ t, (trStF t).2 ≤ cap + 1 ∧ (trStF t).1.length ≤ (trStF t).2 ∧ (trStF t).1.length ≤ cap ∧
      (∀ cw ∈ (trStF t).1, ClWordValid n m LA LB cw) := by
    intro t
    have := l5_fold_props (Tgt := Tgt) (cap := cap) hn hP_lo c LA LB hSumW hLA_nd hLB_nd hLA_le hLB_le hLA_mem hLB_mem
      (trDrawF t).1 st0 (hTrValid t) hst0_1 hst0_2 hst0_3 hst0_4
    exact ⟨this.1, this.2.1, this.2.2.1, this.2.2.2.2⟩
  have hTrMono : ∀ t, (trStF t).2 ≤ (trStF (t + 1)).2 := fun t =>
    l5_fold_eq_mono (Tgt := Tgt) (cap := cap) hn hP_lo c LA LB hSumW hLA_nd hLB_nd hLA_le hLB_le hLA_mem hLB_mem
      (trDrawF t).1 _ (trDrawF (t + 1)).1 st0
      (congrArg Prod.fst (runP_seqL_repSnoc_app (fun j => l5DrawTrial P m (m1Layer cfgR3 m j) (n ^ 2)) ρw k pos0 t))
      (hTrValid t)
      (l5_seqL_dsValid rfl ρw [k] (trDrawF t).2 (fun j hj => by rw [List.mem_singleton.mp hj]; exact hactk))
      hst0_1 hst0_2 hst0_3 hst0_4
  let IT : ℕ → St → Prop := fun t ρ =>
    (∀ r ∈ l5LayerRegs, ρ.reg r = τ2.reg r) ∧
    ρ.pos = (trDrawF t).2 ∧ ρ.reg l5Tot = (trStF t).2 ∧ ρ.reg l5Fnd = (trStF t).1.length ∧
    ArrL aL5Fnd (trStF t).1 ρ ∧
    (∀ arr, arr ∈ [aL5W, aL5Bin, aL5SumA, aL5SumB] → ρ.arr arr = τ2.arr arr)
  have hIT0 : IT 0 τ2 := ⟨fun _ _ => rfl, by rw [htrDraw0]; exact hp2,
    by rw [htrSt0]; exact rTot2, by rw [htrSt0]; exact rFnd2,
    by rw [htrSt0]; exact hArrF2, fun _ _ => rfl⟩
  have hTrNotMem : l5Tr ∉ l5LayerRegs := by decide
  obtain ⟨τ3, cTr, dTr, hcTr, hITEnd⟩ := rep_invV (E := E) (s := l5TrialC) (c := l5Tr) (n := l5Rk) (σ := τ2)
    (by rw [rRk]; exact hRk_w)
    (fun t => Cbase + (350 * logCap + 290) * ((trStF (t + 1)).2 - (trStF t).2)) IT hIT0 (by
      intro t ht ρ ⟨hPρ, hpρ, rTotρ, rFndρ, hArrFρ, haρ⟩
      set ρ0 := ρ.set l5Tr t
      have h0ρ : ∀ r ∈ l5LayerRegs, ρ0.reg r = τ2.reg r := fun r hr => by
        have hne : r ≠ l5Tr := fun h => hTrNotMem (h ▸ hr)
        simp [ρ0, hne, hPρ r hr]
      obtain ⟨ρ1, cDr, dDr, hcDr, hpDr, hOKDr, hValDr, hfrDr, haDr⟩ :=
        l5DrawC_den (E := E) ρw (fun p => (hρ p).symm) P m (m1Layer cfgR3 m k) (n ^ 2) LcP ρ0
          hw hP2 hmw hm1_le hPw hn2_2w hLcP_w hbL hbw
          (le_trans (Nat.mul_le_mul_left _ hm_cap_t) hE_cap) hρw
          ((h0ρ l5m (by decide)).trans rm) ((h0ρ l5m1 (by decide)).trans rm1)
          ((h0ρ l5Ka (by decide)).trans rKa) ((h0ρ l5P (by decide)).trans rP)
          ((h0ρ l5LcP (by decide)).trans rLcP)
      have hp0 : ρ0.pos = (trDrawF t).2 := hpρ
      rw [hp0] at hpDr hOKDr hValDr
      have hds_snd : (trDrawF (t + 1)).2 =
          (runP (l5DrawTrial (w := E.w) P m (m1Layer cfgR3 m k) (n ^ 2)) ρw (trDrawF t).2).2 :=
        runP_seqL_repSnoc_snd (fun j => l5DrawTrial P m (m1Layer cfgR3 m j) (n ^ 2)) ρw k pos0 t
      have hst_next : trStF (t + 1) =
          l5TrialStep n m blkM W Tgt P cap c LA LB (trStF t)
            (k, (runP (l5DrawTrial (w := E.w) P m (m1Layer cfgR3 m k) (n ^ 2)) ρw (trDrawF t).2).1) :=
        foldl_append_single (l5TrialStep n m blkM W Tgt P cap c LA LB) st0 (congrArg Prod.fst (hTrDraw_succ t))
      have hDr_pers : ∀ r ∈ l5LayerRegs, ρ1.reg r = τ2.reg r := fun r hr => by
        rw [hfrDr r (l5Draw_pres r (List.mem_append_left _ hr))]; exact h0ρ r hr
      have rTot1 : ρ1.reg l5Tot = (trStF t).2 := by
        rw [hfrDr l5Tot (l5Draw_pres l5Tot (by decide))]; simp [ρ0, rTotρ]
      have rFnd1 : ρ1.reg l5Fnd = (trStF t).1.length := by
        rw [hfrDr l5Fnd (l5Draw_pres l5Fnd (by decide))]; simp [ρ0, rFndρ]
      have hArrF1 : ArrL aL5Fnd (trStF t).1 ρ1 := fun idx hidx => by rw [haDr aL5Fnd (by decide)]; exact hArrFρ idx hidx
      have ha1_arr : ∀ arr, arr ∈ [aL5W, aL5Bin, aL5SumA, aL5SumB] → ρ1.arr arr = τ2.arr arr := fun arr harr => by
        rw [haDr arr (by simp only [List.mem_cons, List.not_mem_nil, or_false] at harr; rcases harr with rfl|rfl|rfl|rfl <;> decide)]
        exact haρ arr harr
      rcases hdraw_o : (runP (l5DrawTrial (w := E.w) P m (m1Layer cfgR3 m k) (n ^ 2)) ρw (trDrawF t).2).1 with _ | ⟨S, a0, s0⟩
      · rw [hdraw_o] at hOKDr hst_next
        have dskip : den E (.ite (.k 0) (.r l5DrOK) (.ite (.r l5Cap) (.r l5Tot) .skip l5TrialBodyC) .skip) ρ1 = (.ok ρ1, _) :=
          l5_den_ite_f (e1 := .k 0) (e2 := .r l5DrOK) rfl rfl
            (by rw [show ev E ρ1 (.k 0) = 0 from by simp [ev], show ev E ρ1 (.r l5DrOK) = 0 from by simp [ev, hOKDr]]; decide)
            (rfl : den E .skip ρ1 = (.ok ρ1, 0))
        have dTr1 : den E l5TrialC ρ0 = (.ok ρ1, _) := den_seq dDr dskip
        have hst_eq : trStF (t + 1) = trStF t := by rw [hst_next]; rfl
        refine ⟨ρ1, _, dTr1, ?_, hDr_pers, hpDr.trans hds_snd.symm,
          rTot1.trans (congrArg Prod.snd hst_eq).symm,
          rFnd1.trans (congrArg (fun p : List ℕ × ℕ => p.1.length) hst_eq).symm,
          arrL_of_eq (congrArg Prod.fst hst_eq).symm hArrF1, ha1_arr⟩
        change m1Layer cfgR3 m k * (50 * m + 23 * n ^ 2 + 203) + 10 * m + 30 * LcP + 46 * n ^ 2 + 220 + 650 ≤
          50 * (n + 1) ^ 2 * 2 ^ (n - 2 * m) at hDraw_le_base
        have h50_le : 50 * (n + 1) ^ 2 * 2 ^ (n - 2 * m) ≤ Cbase :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide : 50 ≤ 1500))
        simp only [ecost, cc_zero]; clear * - hcDr hDraw_le_base h50_le; omega
      · rw [hdraw_o] at hOKDr hst_next
        obtain ⟨rM1_1, rA0_1, rS0_1⟩ := hValDr S a0 s0 hdraw_o
        have htp := hTrProps t
        have h1_w : 1 < 2 ^ E.w := lt_of_lt_of_le (by decide : 1 < 2 ^ 1) (Nat.pow_le_pow_right (by decide) hw)
        have eCap1 : ev E ρ1 (.r l5Cap) = cap := by
          simp [ev, (hDr_pers l5Cap (by decide)).trans rCap, Nat.mod_eq_of_lt (by clear * - hcap_w; omega : cap < 2 ^ E.w)]
        have eTot1 : ev E ρ1 (.r l5Tot) = (trStF t).2 := by
          simp [ev, rTot1, Nat.mod_eq_of_lt (by clear * - htp hcap_w; omega : (trStF t).2 < 2 ^ E.w)]
        have eOK1 : ev E ρ1 (.r l5DrOK) = 1 := by simp [ev, hOKDr, Nat.mod_eq_of_lt h1_w]
        by_cases hovT : cap < (trStF t).2
        · have dskip2 : den E (.ite (.r l5Cap) (.r l5Tot) .skip l5TrialBodyC) ρ1 = (.ok ρ1, _) :=
            l5_den_ite_t (e1 := .r l5Cap) (e2 := .r l5Tot) rfl rfl (by rw [eCap1, eTot1]; exact hovT)
              (rfl : den E .skip ρ1 = (.ok ρ1, 0))
          have dTr1 : den E l5TrialC ρ0 = (.ok ρ1, _) :=
            den_seq dDr (l5_den_ite_t (e1 := .k 0) (e2 := .r l5DrOK) rfl rfl
              (by rw [eOK1, show ev E ρ1 (.k 0) = 0 from by simp [ev]]; decide) dskip2)
          have hst_eq : trStF (t + 1) = trStF t := by rw [hst_next]; exact l5TrialStep_of_gt hovT
          refine ⟨ρ1, _, dTr1, ?_, hDr_pers, hpDr.trans hds_snd.symm,
            rTot1.trans (congrArg Prod.snd hst_eq).symm,
            rFnd1.trans (congrArg (fun p : List ℕ × ℕ => p.1.length) hst_eq).symm,
            arrL_of_eq (congrArg Prod.fst hst_eq).symm hArrF1, ha1_arr⟩
          change m1Layer cfgR3 m k * (50 * m + 23 * n ^ 2 + 203) + 10 * m + 30 * LcP + 46 * n ^ 2 + 220 + 650 ≤
            50 * (n + 1) ^ 2 * 2 ^ (n - 2 * m) at hDraw_le_base
          have h50_le : 50 * (n + 1) ^ 2 * 2 ^ (n - 2 * m) ≤ Cbase :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide : 50 ≤ 1500))
          simp only [ecost, cc_zero]; clear * - hcDr hDraw_le_base h50_le; omega
        · have hSv : S ⊆ range m ∧ S.card = m1Layer cfgR3 m k ∧ a0 < P - 1 ∧ s0 < P :=
            l5_drawTrial_some_props ρw (trDrawF t).2 hdraw_o
          obtain ⟨ρ2, cBd, dBd, hcBd, rTot2', rFnd2', hArrF2', _, haBd, hpBd⟩ :=
            l5TrialBodyC_den (E := E) n W Tgt P cap logCap logExt k a0 s0 (trStF t).2 c LA LB (trStF t).1 S ρ1
              hn hA hw hactk hP_lo hPP hP_ks_cap h2n hE_cap hcap_ge hLogCap_w hCapLog hLogExt_eq
              hSv.1 hSv.2.1 hSv.2.2.1 hSv.2.2.2 hSumW hLA_pos hLB_pos hLA_nd hLB_nd hLA_le hLB_le hLA_mem hLB_mem
              (Nat.le_of_not_lt hovT) htp.2.1 htp.2.2.1
              ((hDr_pers l5m (by decide)).trans rm) ((hDr_pers l5P (by decide)).trans rP)
              ((hDr_pers l5Cap (by decide)).trans rCap) ((hDr_pers l5Wtot (by decide)).trans rW)
              ((hDr_pers l5RM (by decide)).trans rRM) ((hDr_pers l5NA (by decide)).trans rNA)
              ((hDr_pers l5NB (by decide)).trans rNB) ((hDr_pers l5PowM (by decide)).trans rPowM)
              ((hDr_pers l5PowF (by decide)).trans rPowF) ((hDr_pers l5Tgt (by decide)).trans rTgt)
              rTot1 rFnd1 ((hDr_pers l5LogCap (by decide)).trans rLogCap) ((hDr_pers l5LogExt (by decide)).trans rLogExt)
              ((hDr_pers l5m1 (by decide)).trans rm1) ((hDr_pers l5m2 (by decide)).trans rm2)
              ((hDr_pers l5j1 (by decide)).trans rj1) ((hDr_pers l5j2 (by decide)).trans rj2)
              ((hDr_pers l5e1 (by decide)).trans re1) ((hDr_pers l5e2 (by decide)).trans re2)
              ((hDr_pers l5Len (by decide)).trans rLen) rM1_1 rA0_1 rS0_1
              (fun j hj => by rw [ha1_arr aL5W (by simp)]; exact hArrW j hj)
              (fun idx hidx => by rw [ha1_arr aL5SumA (by simp)]; exact hArrA idx hidx)
              (fun idx hidx => by rw [ha1_arr aL5SumB (by simp)]; exact hArrB idx hidx) hArrF1
          have hst_eta : ((trStF t).1, (trStF t).2) = trStF t := Prod.mk.eta
          rw [hst_eta] at hcBd rTot2' rFnd2' hArrF2'
          have dTr1 : den E l5TrialC ρ0 = (.ok ρ2, _) :=
            den_seq dDr (l5_den_ite_t (e1 := .k 0) (e2 := .r l5DrOK) rfl rfl
              (by rw [eOK1, show ev E ρ1 (.k 0) = 0 from by simp [ev]]; decide)
              (l5_den_ite_f (e1 := .r l5Cap) (e2 := .r l5Tot) (s1 := .skip) rfl rfl (by rw [eCap1, eTot1]; exact hovT) dBd))
          refine ⟨ρ2, _, dTr1, ?_,
            fun r hr => by rw [den_frame (E := E) l5TrialC ρ0 ρ2 (by rw [dTr1]) r (l5Trial_pres r hr)]; exact h0ρ r hr,
            hpBd.trans (hpDr.trans hds_snd.symm),
            rTot2'.trans (congrArg Prod.snd hst_next).symm,
            rFnd2'.trans (congrArg (fun p : List ℕ × ℕ => p.1.length) hst_next).symm,
            arrL_of_eq (congrArg Prod.fst hst_next).symm hArrF2',
            fun arr harr => (haBd arr harr).trans (ha1_arr arr harr)⟩
          rw [← hst_next] at hcBd
          change cBd ≤ 1450 * (n + 1) ^ 2 * 2 ^ (n - 2 * m) + (350 * logCap + 290) * ((trStF (t + 1)).2 - (trStF t).2) + 600 at hcBd
          change m1Layer cfgR3 m k * (50 * m + 23 * n ^ 2 + 203) + 10 * m + 30 * LcP + 46 * n ^ 2 + 220 + 650 ≤
            50 * (n + 1) ^ 2 * 2 ^ (n - 2 * m) at hDraw_le_base
          have h50_1450 : 50 * (n + 1) ^ 2 * 2 ^ (n - 2 * m) + 1450 * (n + 1) ^ 2 * 2 ^ (n - 2 * m) = Cbase := by
            dsimp only [Cbase]; ring
          simp only [ecost, cc_zero]
          clear * - hcDr hcBd hDraw_le_base h50_1450; omega)
  rw [rRk] at dTr hcTr hITEnd
  have hSumTr : ∑ t ∈ range Rk, (Cbase + (350 * logCap + 290) * ((trStF (t + 1)).2 - (trStF t).2) + 3) =
      Rk * (Cbase + 3) + (350 * logCap + 290) * ((trStF Rk).2 - st0.2) := by
    have h1 : ∀ t ∈ range Rk, Cbase + (350 * logCap + 290) * ((trStF (t + 1)).2 - (trStF t).2) + 3 =
        (Cbase + 3) + (350 * logCap + 290) * ((trStF (t + 1)).2 - (trStF t).2) := fun _ _ => by ring
    rw [sum_congr rfl h1, sum_add_distrib, sum_const, card_range, smul_eq_mul, ← mul_sum]
    have htel := sum_sub_telescope (fun t => (trStF t).2) Rk (fun t _ => hTrMono t)
    have ht0 : (trStF 0).2 = st0.2 := by rw [htrSt0]
    rw [ht0] at htel; rw [htel]
  rw [hSumTr] at hcTr
  have hDraw_end : trDrawF Rk =
      runP (seqL (List.replicate Rk k) fun j => l5DrawTrial P m (m1Layer cfgR3 m j) (n ^ 2)) ρw pos0 := by
    dsimp only [trDrawF]; rw [repSnoc_eq_replicate]
  have hSt_end : trStF Rk =
      (runP (seqL (List.replicate Rk k) fun j => l5DrawTrial P m (m1Layer cfgR3 m j) (n ^ 2)) ρw pos0).1.foldl
        (l5TrialStep n m blkM W Tgt P cap c LA LB) st0 := by
    dsimp only [trStF]; rw [hDraw_end]
  exact ⟨τ3, cTr, dTr, by rw [← hSt_end]; exact hcTr.trans (Nat.le_succ _),
    by rw [← hDraw_end]; exact hITEnd.2.1, by rw [← hSt_end]; exact hITEnd.2.2.1,
    by rw [← hSt_end]; exact hITEnd.2.2.2.1, by rw [← hSt_end]; exact hITEnd.2.2.2.2.1,
    hITEnd.2.2.2.2.2⟩

/-- Full Liu §5 Word-RAM stage execution theorem `l5StageC_den`:
1. Exact random-tape equivalence with `seqL (l5ScheduleR3 n NM) (l5DrawTrial ...)`.
2. Output array `aL5Fnd[0..l5Fnd)` equals `(l5EvalWordsR3 ... ds).1`, whose decoded `Finset` equals
   `l5EvalR3 ... ds` on EVERY tape `ρw` (matching `Liu5/StageErr.l5StageProg`).
3. Worst-case deterministic step bound `c ≤ (350 * logCap + 400) * (cap + 1) + 200 * (n + 1)`
   unconditionally across ALL random tapes! -/
theorem l5StageC_den (ρw : ℕ → BitVec E.w) (hρ : ∀ p, E.ρ p = (ρw p).toNat)
    (n W Tgt P LcP cap logCap logExt : ℕ) [NeZero P]
    (c : ℕ → ℕ) (LA LB : List ℕ) (σ : St)
    (hn : 100000 ≤ n) (hA : 1 ≤ E.A) (hw : 1 ≤ E.w)
    (hP_lo : 2 ^ Liu5.L0R3 n ≤ P) (hPP : P * P < 2 ^ E.w)
    (hP_ks_cap : P * (5 * W + Tgt + 2) * (cap + 1) < 2 ^ E.w)
    (h2n : 2 ^ (n + mBlock cfgR3 n + 4) < 2 ^ E.w)
    (hE_cap : E.A * (4 * cap + 4) ≤ 2 ^ (E.w - 1))
    (hcap_ge : 2 ^ (4823794 * n / 10000000) ≤ cap)
    (hLcP_le : LcP ≤ n) (hbL : bitsFor P ≤ LcP + 1) (hbw : bitsFor P < E.w)
    (hLogCap_w : logCap < 2 ^ E.w) (hCapLog : cap + 1 < 2 ^ logCap)
    (hLogExt_eq : logExt = mBlock cfgR3 n + (n - 3 * mBlock cfgR3 n) + 1)
    (hSumW : ∑ j ∈ range n, c j ≤ W)
    (hNM_gt : 2 ^ (mBlock cfgR3 n - 18 * n / 1000) <
      (sumSet (fun i : Fin n => (c i.val : ℤ)) (bpOf n (mBlock cfgR3 n) (fun i => (c i.val : ℤ))).M).card)
    (hLA_pos : 0 < LA.length) (hLB_pos : 0 < LB.length)
    (hLA_nd : LA.Nodup) (hLB_nd : LB.Nodup)
    (hLA_le : LA.length ≤ 2 ^ mBlock cfgR3 n) (hLB_le : LB.length ≤ 2 ^ mBlock cfgR3 n)
    (hLA_mem : ∀ x : ℕ, x ∈ LA ↔ (x : ℤ) ∈ sumSet (fun i : Fin n => (c i.val : ℤ)) (bpOf n (mBlock cfgR3 n) (fun i => (c i.val : ℤ))).A)
    (hLB_mem : ∀ x : ℕ, x ∈ LB ↔ (x : ℤ) ∈ sumSet (fun i : Fin n => (c i.val : ℤ)) (bpOf n (mBlock cfgR3 n) (fun i => (c i.val : ℤ))).B)
    (rN : σ.reg l5N = n) (rm : σ.reg l5m = mBlock cfgR3 n) (rf : σ.reg l5f = n - 3 * mBlock cfgR3 n)
    (rP : σ.reg l5P = P) (rKa : σ.reg l5Ka = n ^ 2) (rLcP : σ.reg l5LcP = LcP)
    (rCap : σ.reg l5Cap = cap) (rW : σ.reg l5Wtot = W)
    (rRM : σ.reg l5RM = bpMIdx n (mBlock cfgR3 n) (fun i => (c i.val : ℤ)))
    (rNM : σ.reg l5NM = (sumSet (fun i : Fin n => (c i.val : ℤ)) (bpOf n (mBlock cfgR3 n) (fun i => (c i.val : ℤ))).M).card)
    (rNA : σ.reg l5NA = LA.length) (rNB : σ.reg l5NB = LB.length)
    (rPowM : σ.reg l5PowM = 2 ^ mBlock cfgR3 n) (rPowF : σ.reg l5PowF = 2 ^ (n - 3 * mBlock cfgR3 n))
    (rTgt : σ.reg l5Tgt = Tgt) (rLogCap : σ.reg l5LogCap = logCap) (rLogExt : σ.reg l5LogExt = logExt)
    (hArrW : ∀ j < n, σ.arr aL5W j = c j)
    (hBin : ∀ i ≤ mBlock cfgR3 n, ∀ j ≤ mBlock cfgR3 n,
      σ.arr aL5Bin (i * (mBlock cfgR3 n + 1) + j) = i.choose j)
    (hArrA : ArrL aL5SumA LA σ) (hArrB : ArrL aL5SumB LB σ) :
    let m := mBlock cfgR3 n
    let w : Fin n → ℤ := fun i => (c i.val : ℤ)
    let bp := bpOf n m w
    let blkM := bpMIdx n m w
    let NM := (sumSet w bp.M).card
    let draw := runP (seqL (l5ScheduleR3 n NM) fun k => l5DrawTrial P m (m1Layer cfgR3 m k) (n ^ 2)) ρw σ.pos
    let res := l5EvalWordsR3 n m blkM W Tgt P cap c LA LB draw.1
    ∃ τ c_st, den E l5StageC σ = (.ok τ, c_st) ∧
      c_st ≤ (350 * logCap + 400) * (cap + 1) + 200 * (n + 1) ∧
      τ.pos = draw.2 ∧
      ArrL aL5Fnd res.1 τ ∧ τ.reg l5Fnd = res.1.length ∧ τ.reg l5Tot = res.2 ∧
      res.1.length ≤ cap ∧
      (∀ cw ∈ res.1, ClWordValid n m LA LB cw) ∧
      res.1.toFinset.image (decodeClWord n m blkM LA LB) = l5EvalR3 n blkM W Tgt P cap c LA LB draw.1 ∧
      (∀ y, y ∉ wr l5StageC → τ.reg y = σ.reg y) ∧
      (∀ arr, arr ∈ [aL5W, aL5Bin, aL5SumA, aL5SumB] → τ.arr arr = σ.arr arr) := by
  intro m w bp blkM NM draw res
  change 2 ^ (n + m + 4) < 2 ^ E.w at h2n
  change logExt = m + (n - 3 * m) + 1 at hLogExt_eq
  change 2 ^ (m - 18 * n / 1000) < NM at hNM_gt
  change LA.length ≤ 2 ^ m at hLA_le
  change LB.length ≤ 2 ^ m at hLB_le
  change ∀ x : ℕ, x ∈ LA ↔ (x : ℤ) ∈ sumSet w bp.A at hLA_mem
  change ∀ x : ℕ, x ∈ LB ↔ (x : ℤ) ∈ sumSet w bp.B at hLB_mem
  change σ.reg l5m = m at rm
  change σ.reg l5f = n - 3 * m at rf
  change σ.reg l5RM = blkM at rRM
  change σ.reg l5NM = NM at rNM
  change σ.reg l5PowM = 2 ^ m at rPowM
  change σ.reg l5PowF = 2 ^ (n - 3 * m) at rPowF
  change ∀ i ≤ m, ∀ j ≤ m, σ.arr aL5Bin (i * (m + 1) + j) = i.choose j at hBin
  have hm_eq : m = 31909 * n / 100000 := rfl
  have hm3 : 3 * m ≤ n := by omega
  have hbp := bpOf_props hm3 w
  have hP2 : 2 ≤ P := le_trans ((by norm_num : 2 = 2 ^ 1) ▸ Nat.pow_le_pow_right (by norm_num) (by unfold Liu5.L0R3; omega : 1 ≤ Liu5.L0R3 n)) hP_lo
  have hP0 : 0 < P := by omega
  have hNM_pos : 0 < NM := lt_of_le_of_lt (Nat.zero_le (2 ^ (mBlock cfgR3 n - 18 * n / 1000))) hNM_gt
  have hNM_le : NM ≤ 2 ^ m := by
    calc (sumSet w bp.M).card ≤ bp.M.powerset.card := card_image_le
      _ = 2 ^ bp.M.card := card_powerset _
      _ = 2 ^ m := by rw [hbp.2.2.1]
  have h2m_cap : 2 ^ (n - 2 * m) ≤ cap :=
    (Nat.pow_le_pow_right (by norm_num) (by omega : n - 2 * m ≤ 4823794 * n / 10000000)).trans hcap_ge
  have hmw : m < E.w := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp
    (lt_trans (Nat.pow_lt_pow_right (by norm_num) (by omega : m < n + m + 4)) h2n)
  have h2m_2w : 2 ^ m < 2 ^ E.w := lt_trans (Nat.pow_lt_pow_right (by decide) (by omega : m < n + m + 4)) h2n
  have hm_2w : m < 2 ^ E.w := lt_trans Nat.lt_two_pow_self h2m_2w
  have hn_2w : n + 1 < 2 ^ E.w := lt_trans (lt_trans (by omega : n + 1 < n + m + 4) Nat.lt_two_pow_self) h2n
  have hn2_2w : n ^ 2 < 2 ^ E.w := by
    have : n ^ 2 ≤ (n + 1) * (n + 1) := by rw [sq]; exact Nat.mul_le_mul (Nat.le_succ _) (Nat.le_succ _)
    have hq := quad_le_two_pow_div10 n hn
    have h65 : (n + 1) * (n + 1) ≤ 65 * (n + 1) * (n + 1) := by
      have : 1 * ((n + 1) * (n + 1)) ≤ 65 * ((n + 1) * (n + 1)) := Nat.mul_le_mul_right _ (by omega)
      linarith [show 65 * (n + 1) * (n + 1) = 65 * ((n + 1) * (n + 1)) by ring]
    have h2d : 2 ^ (n / 10) < 2 ^ E.w := lt_trans (Nat.pow_lt_pow_right (by decide) (by omega : n / 10 < n + m + 4)) h2n
    omega
  have hPw : 2 * P < 2 ^ E.w := lt_of_le_of_lt (Nat.mul_le_mul_right P hP2) hPP
  have hρw : ∀ p, E.ρ p < 2 ^ E.w := fun p => by rw [hρ p]; exact (ρw p).isLt
  have hcap_w : 4 * cap + 4 < 2 ^ E.w := by
    have h1 : 4 * cap + 4 ≤ 2 ^ (E.w - 1) := le_trans (Nat.le_mul_of_pos_left _ hA) hE_cap
    have h2 : 2 ^ (E.w - 1) < 2 ^ E.w := Nat.pow_lt_pow_right (by norm_num) (by omega)
    omega
  have hn2_cap : (n + 1) * (n + 1) + 1 ≤ 4 * cap + 4 := by
    have h1 : (n + 1) * (n + 1) + 1 ≤ 2 ^ (n / 10) := by
      have hq := quad_le_two_pow_div10 n hn
      have hge1 : 1 ≤ (n + 1) * (n + 1) := Nat.mul_pos (Nat.succ_pos n) (Nat.succ_pos n)
      have hmul : 65 * (n + 1) * (n + 1) = 65 * ((n + 1) * (n + 1)) := by ring
      omega
    have h2 : 2 ^ (n / 10) ≤ 2 ^ (n - 2 * m) := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  -- Per-trial non-emitted cost budget `Cbase` and total across all layers `≤ cap`
  set Cbase := 1500 * (n + 1) ^ 2 * 2 ^ (n - 2 * m)
  have hDraw_le_base : ∀ m₁ ≤ m,
      m₁ * (50 * m + 23 * n ^ 2 + 203) + 10 * m + 30 * LcP + 46 * n ^ 2 + 220 + 650 ≤
        50 * (n + 1) ^ 2 * 2 ^ (n - 2 * m) := by
    intro m₁ hm1
    have h1 : n + 1 ≤ 2 ^ (n - 2 * m) := by
      have hq := quad_le_two_pow_div10 n hn
      have hge1 : n + 1 ≤ 65 * (n + 1) * (n + 1) := by
        have : 1 ≤ 65 * (n + 1) := by omega
        calc n + 1 = 1 * (n + 1) := (one_mul _).symm
          _ ≤ 65 * (n + 1) * (n + 1) := Nat.mul_le_mul_right _ this
      exact hge1.trans (hq.trans (Nat.pow_le_pow_right (by omega) (by omega)))
    have h2 : m₁ * (50 * m + 23 * n ^ 2 + 203) ≤ 25 * (n + 1) * (n + 1) ^ 2 := by
      have ha : m₁ ≤ n + 1 := by omega
      have hb : 50 * m + 23 * n ^ 2 + 203 ≤ 25 * (n + 1) ^ 2 := by
        have hmn : m ≤ n := by omega
        have hsq : n ^ 2 ≤ (n + 1) ^ 2 := Nat.pow_le_pow_left (Nat.le_succ n) 2
        have hsmall : 50 * m + 203 ≤ 2 * (n + 1) ^ 2 := by
          have h50 : 50 * n + 203 ≤ 2 * (n + 1) ^ 2 := by clear * - hn; nlinarith
          omega
        omega
      exact (Nat.mul_le_mul ha hb).trans (by ring_nf; exact le_rfl)
    have h3 : 10 * m + 30 * LcP + 46 * n ^ 2 + 220 + 650 ≤ 25 * (n + 1) * (n + 1) ^ 2 := by
      have hsq : n ^ 2 ≤ (n + 1) ^ 2 := Nat.pow_le_pow_left (Nat.le_succ n) 2
      have hsmall : 10 * m + 30 * LcP + 870 ≤ 2 * (n + 1) ^ 2 := by
        have h40 : 40 * n + 870 ≤ 2 * (n + 1) ^ 2 := by clear * - hn; nlinarith
        omega
      have h48 : 48 * (n + 1) ^ 2 ≤ 25 * (n + 1) * (n + 1) ^ 2 :=
        Nat.mul_le_mul_right _ (by omega : 48 ≤ 25 * (n + 1))
      omega
    have h4 : 50 * (n + 1) * (n + 1) ^ 2 ≤ 50 * (n + 1) ^ 2 * 2 ^ (n - 2 * m) := by
      calc 50 * (n + 1) * (n + 1) ^ 2 = 50 * (n + 1) ^ 2 * (n + 1) := by ring
        _ ≤ 50 * (n + 1) ^ 2 * 2 ^ (n - 2 * m) := Nat.mul_le_mul_left _ h1
    have h50 : 25 * (n + 1) * (n + 1) ^ 2 + 25 * (n + 1) * (n + 1) ^ 2 = 50 * (n + 1) * (n + 1) ^ 2 := by ring
    omega
  have hRk_ub : ∀ k ≤ m, trialsLayer n m k NM ≤ 65 * (n + 1) ^ 2 * 2 ^ (18 * n / 1000) := by
    intro k _
    unfold trialsLayer
    have hck : m.choose k ≤ 2 ^ m := Nat.choose_le_two_pow m k
    have h2m_split : 2 ^ m = 2 ^ (m - 18 * n / 1000) * 2 ^ (18 * n / 1000) := by
      rw [← pow_add]; congr 1; omega
    have hck_NM : m.choose k ≤ NM * 2 ^ (18 * n / 1000) := by
      calc m.choose k ≤ 2 ^ (m - 18 * n / 1000) * 2 ^ (18 * n / 1000) := h2m_split ▸ hck
        _ ≤ NM * 2 ^ (18 * n / 1000) := Nat.mul_le_mul_right _ hNM_gt.le
    have hNM_1 : NM ≤ NM * 2 ^ (18 * n / 1000) := Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)
    have hnum : 64 * (n + 1) ^ 2 * m.choose k + NM - 1 ≤ NM * (65 * (n + 1) ^ 2 * 2 ^ (18 * n / 1000)) := by
      have h1 : 64 * (n + 1) ^ 2 * m.choose k ≤ 64 * (n + 1) ^ 2 * (NM * 2 ^ (18 * n / 1000)) :=
        Nat.mul_le_mul_left _ hck_NM
      have h2 : NM ≤ (n + 1) ^ 2 * (NM * 2 ^ (18 * n / 1000)) :=
        hNM_1.trans (Nat.le_mul_of_pos_left _ (Nat.pow_pos (Nat.succ_pos n)))
      have h3 : 64 * (n + 1) ^ 2 * (NM * 2 ^ (18 * n / 1000)) + (n + 1) ^ 2 * (NM * 2 ^ (18 * n / 1000)) =
          NM * (65 * (n + 1) ^ 2 * 2 ^ (18 * n / 1000)) := by ring
      omega
    exact (Nat.div_le_iff_le_mul_add_pred hNM_pos).mpr (by omega)
  have hNonEmit_tot_le_cap : (m + 1) * (65 * (n + 1) ^ 2 * 2 ^ (18 * n / 1000) * (Cbase + 3)) ≤ cap := by
    have h1 : (m + 1) * (65 * (n + 1) ^ 2 * (1501 * (n + 1) ^ 2)) ≤ 2 ^ (n / 10) := by
      have h2 := poly5_le_two_pow_div10 n hn
      have h3 : (m + 1) * (65 * (n + 1) ^ 2 * (1501 * (n + 1) ^ 2)) ≤ 100000 * (n + 1) ^ 5 := by
        have hmn : m + 1 ≤ n + 1 := by omega
        calc (m + 1) * (65 * (n + 1) ^ 2 * (1501 * (n + 1) ^ 2))
            ≤ (n + 1) * (65 * (n + 1) ^ 2 * (1501 * (n + 1) ^ 2)) := Nat.mul_le_mul_right _ hmn
          _ = 97565 * (n + 1) ^ 5 := by ring
          _ ≤ 100000 * (n + 1) ^ 5 := Nat.mul_le_mul_right _ (by omega)
      exact h3.trans h2
    have hC3 : Cbase + 3 ≤ 1501 * (n + 1) ^ 2 * 2 ^ (n - 2 * m) := by
      have hpos : 3 ≤ (n + 1) ^ 2 * 2 ^ (n - 2 * m) := by
        have : 3 ≤ (n + 1) ^ 2 := by clear * - hn; nlinarith
        exact this.trans (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _))
      have h1501 : 1500 * (n + 1) ^ 2 * 2 ^ (n - 2 * m) + (n + 1) ^ 2 * 2 ^ (n - 2 * m) =
          1501 * (n + 1) ^ 2 * 2 ^ (n - 2 * m) := by ring
      dsimp only [Cbase]; omega
    calc (m + 1) * (65 * (n + 1) ^ 2 * 2 ^ (18 * n / 1000) * (Cbase + 3))
        ≤ (m + 1) * (65 * (n + 1) ^ 2 * 2 ^ (18 * n / 1000) * (1501 * (n + 1) ^ 2 * 2 ^ (n - 2 * m))) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hC3)
      _ = ((m + 1) * (65 * (n + 1) ^ 2 * (1501 * (n + 1) ^ 2))) * (2 ^ (18 * n / 1000) * 2 ^ (n - 2 * m)) := by ring
      _ ≤ 2 ^ (n / 10) * (2 ^ (18 * n / 1000) * 2 ^ (n - 2 * m)) := Nat.mul_le_mul_right _ h1
      _ = 2 ^ (n / 10 + 18 * n / 1000 + (n - 2 * m)) := by rw [← pow_add, ← pow_add]; congr 1; omega
      _ ≤ 2 ^ (4823794 * n / 10000000) := Nat.pow_le_pow_right (by norm_num) (by omega)
      _ ≤ cap := hcap_ge
  -- Prefix setup of `l5StageC`: `l5Tot := 0; l5Fnd := 0; l5KMax := m + 1`
  set σ1 := σ.set l5Tot 0
  have d1 : den E (.asg l5Tot (.k 0)) σ = (.ok σ1, 2) := by simp [den, ev, sf, ecost, σ1]
  set σ2 := σ1.set l5Fnd 0
  have d2 : den E (.asg l5Fnd (.k 0)) σ1 = (.ok σ2, 2) := by simp [den, ev, sf, ecost, σ2]
  set σ3 := σ2.set l5KMax (m + 1)
  have d3 : den E (.asg l5KMax (.bin .add (.r l5m) (.k 1))) σ2 = (.ok σ3, 6) := by
    simpa [ecost, cc] using al_asg (E := E) (σ := σ2) (x := l5KMax) (e := .bin .add (.r l5m) (.k 1)) (v := m + 1) rfl (by
      simp only [ev, σ2, σ1, St.set_reg, show l5m ≠ l5Fnd by decide, show l5m ≠ l5Tot by decide, ↓reduceIte, rm,
        Nat.mod_eq_of_lt (by omega : m < 2 ^ E.w), Nat.mod_eq_of_lt (by omega : 1 < 2 ^ E.w)]
      rw [opv_add (by omega), Nat.mod_eq_of_lt (by omega)])
  -- Prefix schedule up to layer `k`
  let layerSched : ℕ → List ℕ := fun k =>
    if NM ≤ (m + 1) * m.choose k then List.replicate (trialsLayer n m k NM) k else []
  let schedPre : ℕ → List ℕ := fun k => (List.range k).flatMap layerSched
  let drawPre : ℕ → List (ℕ × Option (Finset ℕ × ℕ × ℕ)) × ℕ := fun k =>
    runP (seqL (schedPre k) fun j => l5DrawTrial P m (m1Layer cfgR3 m j) (n ^ 2)) ρw σ.pos
  let stPre : ℕ → List ℕ × ℕ := fun k => l5EvalWordsR3 n m blkM W Tgt P cap c LA LB (drawPre k).1
  have hPreValid : ∀ k ≤ m + 1, l5DsValid n P (drawPre k).1 := fun k hk =>
    l5_seqL_dsValid rfl ρw (schedPre k) σ.pos fun j hj => by
      simp only [schedPre, List.mem_flatMap, List.mem_range, layerSched] at hj
      obtain ⟨j', hj'lt, hjmem⟩ := hj
      split_ifs at hjmem with hactj
      · obtain ⟨_, rfl⟩ := List.mem_replicate.mp hjmem
        change j ≤ m ∧ 2 ^ (m - 18 * n / 1000) ≤ (m + 1) * m.choose j
        exact ⟨by clear * - hj'lt hk; omega, (lt_of_lt_of_le hNM_gt hactj).le⟩
      · simp at hjmem
  have hStPreProps : ∀ k ≤ m + 1,
      (stPre k).2 ≤ cap + 1 ∧ (stPre k).1.length ≤ (stPre k).2 ∧ (stPre k).1.length ≤ cap ∧
      (∀ cw ∈ (stPre k).1, ClWordValid n m LA LB cw) := fun k hk => by
    have := l5_fold_props (Tgt := Tgt) (cap := cap) hn hP_lo c LA LB hSumW hLA_nd hLB_nd hLA_le hLB_le hLA_mem hLB_mem
      (drawPre k).1 ([], 0) (hPreValid k hk) (Nat.zero_le _) le_rfl (Nat.zero_le _) (fun _ h => absurd h List.not_mem_nil)
    exact ⟨this.1, this.2.1, this.2.2.1, this.2.2.2.2⟩
  have hDrawPre_succ : ∀ k,
      let dLayer := runP (seqL (layerSched k) fun j => l5DrawTrial P m (m1Layer cfgR3 m j) (n ^ 2)) ρw (drawPre k).2
      drawPre (k + 1) = ((drawPre k).1 ++ dLayer.1, dLayer.2) := by
    intro k
    have hsc : schedPre (k + 1) = schedPre k ++ layerSched k := by
      simp only [schedPre, List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    simp only [drawPre, hsc]
    exact runP_seqL_append (schedPre k) (layerSched k) _ ρw σ.pos
  have hStPre_mono : ∀ k < m + 1, (stPre k).2 ≤ (stPre (k + 1)).2 := by
    intro k hk
    have hd := hDrawPre_succ k
    have hsp := hStPreProps k (by omega)
    have hval1 := hPreValid (k + 1) (by omega)
    have hvalL : l5DsValid n P (runP (seqL (layerSched k) fun j => l5DrawTrial P m (m1Layer cfgR3 m j) (n ^ 2)) ρw (drawPre k).2).1 := by
      intro p hp; apply hval1 p; rw [hd]; exact List.mem_append_right _ hp
    have hfold : stPre (k + 1) =
        (runP (seqL (layerSched k) fun j => l5DrawTrial P m (m1Layer cfgR3 m j) (n ^ 2)) ρw (drawPre k).2).1.foldl
          (l5TrialStep n m blkM W Tgt P cap c LA LB) (stPre k) := by
      simp only [stPre, l5EvalWordsR3, hd, List.foldl_append]
    rw [hfold]
    exact (l5_fold_props hn hP_lo c LA LB hSumW hLA_nd hLB_nd hLA_le hLB_le hLA_mem hLB_mem
      _ _ hvalL hsp.1 hsp.2.1 hsp.2.2.1 hsp.2.2.2).2.2.2.1
  -- Outer loop invariant across `k = 0..m`
  let I : ℕ → St → Prop := fun k τ =>
    (∀ r ∈ l5PersRegs, τ.reg r = σ.reg r) ∧
    τ.pos = (drawPre k).2 ∧ τ.reg l5Tot = (stPre k).2 ∧ τ.reg l5Fnd = (stPre k).1.length ∧
    ArrL aL5Fnd (stPre k).1 τ ∧
    (∀ arr, arr ∈ [aL5W, aL5Bin, aL5SumA, aL5SumB] → τ.arr arr = σ.arr arr)
  have hDrawPre0 : drawPre 0 = ([], σ.pos) :=
    runP_seqL_nil (fun j => l5DrawTrial P m (m1Layer cfgR3 m j) (n ^ 2)) ρw σ.pos
  have hStPre0 : stPre 0 = ([], 0) := by dsimp only [stPre, l5EvalWordsR3]; rw [hDrawPre0]; rfl
  have hI0 : I 0 σ3 := ⟨fun r hr => by
      have hne : r ≠ l5KMax ∧ r ≠ l5Fnd ∧ r ≠ l5Tot := by
        have h0 : l5PersRegs.all (fun x => decide (x ≠ l5KMax ∧ x ≠ l5Fnd ∧ x ≠ l5Tot)) = true := by decide
        exact of_decide_eq_true (List.all_eq_true.mp h0 r hr)
      simp [σ3, σ2, σ1, hne.1, hne.2.1, hne.2.2],
    by rw [hDrawPre0]; rfl, by rw [hStPre0]; simp [σ3, σ2, σ1],
    by rw [hStPre0]; simp [σ3, σ2, σ1],
    fun _ h => by rw [hStPre0] at h; exact absurd h (Nat.not_lt_zero _),
    fun _ _ => rfl⟩
  let layerCost : ℕ → ℕ := fun k =>
    65 * (n + 1) ^ 2 * 2 ^ (18 * n / 1000) * (Cbase + 3) +
      (350 * logCap + 290) * ((stPre (k + 1)).2 - (stPre k).2) + 600
  have hKNotMem : l5K ∉ l5PersRegs := by decide
  have hT0NotMem : l5T0 ∉ l5PersRegs := by decide
  obtain ⟨τEnd, cLoop, dLoop, hcLoop, hIEnd⟩ := rep_invV (E := E) (s := l5LayerC) (c := l5K) (n := l5KMax) (σ := σ3)
    (by simp [σ3]; omega) layerCost I hI0 (by
      intro k hk τ ⟨hPers, hpτ, rTotτ, rFndτ, hArrFτ, haτ⟩
      have hkm : k < m + 1 := by simp [σ3] at hk; omega
      set τ0 := τ.set l5K k
      have hk_w : k < 2 ^ E.w := by omega
      have h0p : ∀ r ∈ l5PersRegs, τ0.reg r = σ.reg r := fun r hr => by
        have hne : r ≠ l5K := fun h => hKNotMem (h ▸ hr)
        simp [τ0, hne, hPers r hr]
      have hBin0 : ∀ i ≤ m, ∀ j ≤ m, τ0.arr aL5Bin (i * (m + 1) + j) = i.choose j := fun i hi j hj => by
        rw [show τ0.arr aL5Bin = τ.arr aL5Bin from rfl, haτ aL5Bin (by simp)]; exact hBin i hi j hj
      have hIdx_le : m * (m + 1) + k ≤ (n + 1) * (n + 1) := by
        have : m * (m + 1) ≤ n * (n + 1) := Nat.mul_le_mul (by omega) (by omega)
        have : n * (n + 1) + (n + 1) = (n + 1) * (n + 1) := by ring
        omega
      have hIdx_lt : m * (m + 1) + k < 2 ^ E.w := by omega
      have hSfBin : E.A * (m * (m + 1) + k + 1) ≤ 2 ^ (E.w - 1) :=
        le_trans (Nat.mul_le_mul_left _ (by omega : m * (m + 1) + k + 1 ≤ 4 * cap + 4)) hE_cap
      have hProd_w : (m + 1) * m.choose k < 2 ^ E.w := by
        have h1 : (m + 1) * m.choose k ≤ 2 ^ (n + m) := by
          have hm1_le : m + 1 ≤ 2 ^ n := by
            have hq := quad_le_two_pow_div10 n hn
            have : m + 1 ≤ 65 * (n + 1) * (n + 1) := by
              have := Nat.mul_le_mul_right (n + 1) (by omega : 1 ≤ 65 * (n + 1)); omega
            exact this.trans (hq.trans (Nat.pow_le_pow_right (by decide) (by omega)))
          have hck : m.choose k ≤ 2 ^ m := Nat.choose_le_two_pow m k
          calc (m + 1) * m.choose k ≤ 2 ^ n * 2 ^ m := Nat.mul_le_mul hm1_le hck
            _ = 2 ^ (n + m) := (pow_add 2 n m).symm
        exact lt_of_le_of_lt h1 (lt_trans (Nat.pow_lt_pow_right (by decide) (by omega : n + m < n + m + 4)) h2n)
      set τ1 := τ0.set l5T0 ((m + 1) * m.choose k)
      have dChk : den E (.asg l5T0 (.bin .mul (.bin .add (.r l5m) (.k 1))
          (.ld aL5Bin (.bin .add (.bin .mul (.r l5m) (.bin .add (.r l5m) (.k 1))) (.r l5K))))) τ0 =
          (.ok τ1, ecost (.bin .mul (.bin .add (.r l5m) (.k 1))
          (.ld aL5Bin (.bin .add (.bin .mul (.r l5m) (.bin .add (.r l5m) (.k 1))) (.r l5K)))) + 1) := by
        have hsf : sf E τ0 (.bin .mul (.bin .add (.r l5m) (.k 1))
            (.ld aL5Bin (.bin .add (.bin .mul (.r l5m) (.bin .add (.r l5m) (.k 1))) (.r l5K)))) = true := by
          simp only [sf, ev, h0p l5m (by decide), rm, τ0, St.set_reg, ↓reduceIte,
            Nat.mod_eq_of_lt (by omega : m < 2 ^ E.w), Nat.mod_eq_of_lt (by omega : 1 < 2 ^ E.w),
            Nat.mod_eq_of_lt hk_w, Bool.true_and, Bool.and_true]
          rw [opv_add (by omega : m + 1 < 2 ^ E.w), opv_mul (by omega : m * (m + 1) < 2 ^ E.w), opv_add hIdx_lt]
          exact decide_eq_true hSfBin
        exact al_asg hsf (by
          simp only [ev, h0p l5m (by decide), rm, τ0, St.set_reg, ↓reduceIte,
            Nat.mod_eq_of_lt (by omega : m < 2 ^ E.w), Nat.mod_eq_of_lt (by omega : 1 < 2 ^ E.w),
            Nat.mod_eq_of_lt hk_w]
          rw [opv_add (by omega : m + 1 < 2 ^ E.w), opv_mul (by omega : m * (m + 1) < 2 ^ E.w), opv_add hIdx_lt,
              hBin0 m le_rfl k (by omega), opv_mul hProd_w, Nat.mod_eq_of_lt hProd_w])
      have eT0_1 : ev E τ1 (.r l5T0) = (m + 1) * m.choose k := by simp [ev, τ1, Nat.mod_eq_of_lt hProd_w]
      have eNM_1 : ev E τ1 (.r l5NM) = NM := by
        simp [ev, τ1, h0p l5NM (by decide), rNM, Nat.mod_eq_of_lt (by omega : NM < 2 ^ E.w)]
      have h1p : ∀ r ∈ l5PersRegs, τ1.reg r = σ.reg r := fun r hr => by
        have hne : r ≠ l5T0 := fun h => hT0NotMem (h ▸ hr)
        simp [τ1, hne, h0p r hr]
      by_cases hskip : (m + 1) * m.choose k < NM
      · -- Inactive layer: `.skip`
        have dite := l5_den_ite_t (e1 := .r l5T0) (e2 := .r l5NM)
          (s2 := .seq l5LayerParamsC (.rep l5Tr l5Rk l5TrialC)) rfl rfl
          (by rw [eT0_1, eNM_1]; exact hskip) (rfl : den E .skip τ1 = (.ok τ1, 0))
        have dLay : den E l5LayerC τ0 = (.ok τ1, _) := den_seq dChk dite
        have hLS_nil : layerSched k = [] := by simp [layerSched, show ¬ (NM ≤ (m + 1) * m.choose k) by omega]
        have hdp_eq : drawPre (k + 1) = drawPre k := by
          rw [hDrawPre_succ k, hLS_nil, runP_seqL_nil]
          simp only [List.append_nil, Prod.mk.eta]
        have hsp_eq : stPre (k + 1) = stPre k := by simp [stPre, hdp_eq]
        refine ⟨τ1, _, dLay, ?_, h1p, by rw [hdp_eq]; exact hpτ, by rw [hsp_eq]; simp [τ1, τ0, rTotτ],
          by rw [hsp_eq]; simp [τ1, τ0, rFndτ], by rw [hsp_eq]; exact hArrFτ, haτ⟩
        have := cc_consts_le; simp only [ecost, layerCost]; omega
      · -- Active layer `k`: `NM ≤ (m + 1) * m.choose k`
        have hactk : activeLayerR3 n k := by
          change k ≤ m ∧ 2 ^ (m - 18 * n / 1000) ≤ (m + 1) * m.choose k
          exact ⟨by omega, by omega⟩
        have hLS_eq : layerSched k = List.replicate (trialsLayer n m k NM) k := by
          simp [layerSched, show NM ≤ (m + 1) * m.choose k by omega]
        have hAbin_k : E.A * ((mBlock cfgR3 n + 1) * (mBlock cfgR3 n + 1) + 1) ≤ 2 ^ (E.w - 1) := by
          change E.A * ((m + 1) * (m + 1) + 1) ≤ 2 ^ (E.w - 1)
          have h1 : (m + 1) * (m + 1) ≤ (n + 1) * (n + 1) := Nat.mul_le_mul (by omega) (by omega)
          exact le_trans (Nat.mul_le_mul_left _ (by omega : (m + 1) * (m + 1) + 1 ≤ 4 * cap + 4)) hE_cap
        obtain ⟨τ2, cLP, dLP, hcLP, rm1_2, rm2_2, rj1_2, rj2_2, re1_2, re2_2, _, rLen_2, rRk_2, hfrLP, haLP, hpLP⟩ :=
          l5LayerParamsC_den (E := E) n P NM k τ1 hn hA hw hactk hP_lo hPw hNM_pos hNM_le h2n hAbin_k
            ((h1p l5N (by decide)).trans rN) ((h1p l5m (by decide)).trans rm)
            ((h1p l5f (by decide)).trans rf) ((h1p l5P (by decide)).trans rP)
            ((h1p l5NM (by decide)).trans rNM) (by simp [τ1, τ0]) hBin0
        set Rk := trialsLayer n m k NM
        have hRk_w : Rk < 2 ^ E.w := by
          have h1 := hRk_ub k (by clear * - hkm; omega)
          have h2 : Rk ≤ cap := by
            have h3 : 65 * (n + 1) ^ 2 * 2 ^ (18 * n / 1000) ≤ (m + 1) * (65 * (n + 1) ^ 2 * 2 ^ (18 * n / 1000) * (Cbase + 3)) := by
              have ha := Nat.le_mul_of_pos_right (65 * (n + 1) ^ 2 * 2 ^ (18 * n / 1000)) (Nat.succ_pos (Cbase + 2))
              exact ha.trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos m))
            exact h1.trans (h3.trans hNonEmit_tot_le_cap)
          clear * - h2 hcap_w; omega
        have h2p : ∀ r ∈ l5PersRegs, τ2.reg r = σ.reg r := fun r hr => by
          rw [hfrLP r (l5LP_pres r (List.mem_append_left _ hr)), h1p r hr]
        have hsp_k := hStPreProps k (by clear * - hkm; omega)
        have hhm1_le : m1Layer cfgR3 m k ≤ m := (activeLayerR3_params n k hn hactk).1
        obtain ⟨τ3, cTr, dTr, hcTr, hp3, rTot3, rFnd3, hArrF3, ha3⟩ :=
          l5LayerTrialsC_den (E := E) ρw hρ n W Tgt P LcP cap logCap logExt k Rk (drawPre k).2 c LA LB (stPre k) τ2
            hn hA hw hactk hP_lo hP2 hPP hP_ks_cap h2n hE_cap hcap_ge hcap_w hmw hn2_2w (by clear * - hLcP_le hn_2w; omega) hbL hbw hρw
            hLogCap_w hCapLog hLogExt_eq hRk_w (hDraw_le_base _ hhm1_le)
            hSumW hLA_pos hLB_pos hLA_nd hLB_nd hLA_le hLB_le hLA_mem hLB_mem
            hsp_k.1 hsp_k.2.1 hsp_k.2.2.1 hsp_k.2.2.2
            ((h2p l5m (by decide)).trans rm) ((h2p l5P (by decide)).trans rP) ((h2p l5Ka (by decide)).trans rKa)
            ((h2p l5LcP (by decide)).trans rLcP) ((h2p l5Cap (by decide)).trans rCap) ((h2p l5Wtot (by decide)).trans rW)
            ((h2p l5RM (by decide)).trans rRM) ((h2p l5NA (by decide)).trans rNA) ((h2p l5NB (by decide)).trans rNB)
            ((h2p l5PowM (by decide)).trans rPowM) ((h2p l5PowF (by decide)).trans rPowF) ((h2p l5Tgt (by decide)).trans rTgt)
            ((h2p l5LogCap (by decide)).trans rLogCap) ((h2p l5LogExt (by decide)).trans rLogExt)
            rm1_2 rm2_2 rj1_2 rj2_2 re1_2 re2_2 rLen_2 rRk_2
            (by rw [hpLP]; exact hpτ)
            (by rw [hfrLP l5Tot (l5LP_pres l5Tot (by decide))]; simp [τ1, τ0, rTotτ])
            (by rw [hfrLP l5Fnd (l5LP_pres l5Fnd (by decide))]; simp [τ1, τ0, rFndτ])
            (fun idx hidx => by rw [haLP]; exact hArrFτ idx hidx)
            (fun j hj => by rw [haLP, show τ1.arr aL5W = τ.arr aL5W from rfl, haτ aL5W (by simp)]; exact hArrW j hj)
            (fun idx hidx => by rw [haLP, show τ1.arr aL5SumA = τ.arr aL5SumA from rfl, haτ aL5SumA (by simp)]; exact hArrA idx hidx)
            (fun idx hidx => by rw [haLP, show τ1.arr aL5SumB = τ.arr aL5SumB from rfl, haτ aL5SumB (by simp)]; exact hArrB idx hidx)
        have hd_end : drawPre (k + 1) =
            ((drawPre k).1 ++ (runP (seqL (List.replicate Rk k) fun j => l5DrawTrial P m (m1Layer cfgR3 m j) (n ^ 2)) ρw (drawPre k).2).1,
             (runP (seqL (List.replicate Rk k) fun j => l5DrawTrial P m (m1Layer cfgR3 m j) (n ^ 2)) ρw (drawPre k).2).2) := by
          rw [hDrawPre_succ k, hLS_eq]
        have hs_end : stPre (k + 1) =
            (runP (seqL (List.replicate Rk k) fun j => l5DrawTrial P m (m1Layer cfgR3 m j) (n ^ 2)) ρw (drawPre k).2).1.foldl
              (l5TrialStep n m blkM W Tgt P cap c LA LB) (stPre k) := by
          simp only [stPre, l5EvalWordsR3, hd_end, List.foldl_append]
        have dLay : den E l5LayerC τ0 = (.ok (τ3.set l5Tr Rk), _) :=
          den_seq dChk (l5_den_ite_f (e1 := .r l5T0) (e2 := .r l5NM) (s1 := .skip) rfl rfl (by rw [eT0_1, eNM_1]; exact hskip) (den_seq dLP dTr))
        have hRk_C : Rk * (Cbase + 3) ≤ 65 * (n + 1) ^ 2 * 2 ^ (18 * n / 1000) * (Cbase + 3) :=
          Nat.mul_le_mul_right _ (hRk_ub k (by clear * - hkm; omega))
        refine ⟨τ3.set l5Tr Rk, _, dLay, ?_,
          fun r hr => by rw [den_frame (E := E) l5LayerC τ0 _ (by rw [dLay]) r (l5Layer_pres r hr)]; exact h0p r hr,
          by rw [hd_end]; exact hp3,
          by rw [hs_end]; simpa using rTot3,
          by rw [hs_end]; simpa using rFnd3,
          by rw [hs_end]; exact ArrL.set hArrF3 _ _,
          fun arr harr => by rw [show (τ3.set l5Tr Rk).arr arr = τ3.arr arr from rfl, ha3 arr harr, haLP]; exact haτ arr harr⟩
        have hcc := cc_consts_le
        change cTr ≤ Rk * (Cbase + 3) + (350 * logCap + 290) *
            ((List.foldl (l5TrialStep n m blkM W Tgt P cap c LA LB) (stPre k)
              ((seqL (List.replicate Rk k) fun j => l5DrawTrial P m (m1Layer cfgR3 m j) (n ^ 2)).runP ρw (drawPre k).2).1).2 -
              (stPre k).2) + 4 at hcTr
        rw [← hs_end] at hcTr
        simp only [ecost, layerCost]
        clear * - hcc hcLP hcTr hRk_C; omega)
  have rG3 : σ3.reg l5KMax = m + 1 := by simp [σ3]
  rw [rG3] at dLoop hcLoop hIEnd
  have hall : den E l5StageC σ = (.ok (τEnd.set l5K (m + 1)), _) :=
    den_seq d1 (den_seq d2 (den_seq d3 dLoop))
  have hSched_end : schedPre (m + 1) = l5ScheduleR3 n NM := (l5ScheduleR3_eq_flatMap n NM).symm
  have hDraw_end : drawPre (m + 1) = draw := by simp only [drawPre, hSched_end, draw]
  have hSt_end : stPre (m + 1) = res := by simp only [stPre, hDraw_end, res]
  have hEndProps := hStPreProps (m + 1) le_rfl
  rw [hSt_end] at hEndProps
  have hEval_eq : res.1.toFinset.image (decodeClWord n m blkM LA LB) = l5EvalR3 n blkM W Tgt P cap c LA LB draw.1 := by
    unfold l5EvalR3; dsimp only
    rw [if_pos (runP_seqL_l5ScheduleR3_valid hP2 hNM_gt ρw σ.pos)]
  -- Telescope outer layer loop cost!
  have hOuterSum : ∑ k ∈ range (m + 1), (layerCost k + 3) ≤
      (350 * logCap + 291) * (cap + 1) + 610 * (m + 1) := by
    have h1 : ∀ k ∈ range (m + 1), layerCost k + 3 =
        (65 * (n + 1) ^ 2 * 2 ^ (18 * n / 1000) * (Cbase + 3) + 603) +
          (350 * logCap + 290) * ((stPre (k + 1)).2 - (stPre k).2) := fun _ _ => by dsimp only [layerCost]; omega
    rw [sum_congr rfl h1, sum_add_distrib, sum_const, card_range, smul_eq_mul, ← mul_sum]
    have htel := sum_sub_telescope (fun k => (stPre k).2) (m + 1) hStPre_mono
    have ht0 : (stPre 0).2 = 0 := by rw [hStPre0]
    rw [ht0, Nat.sub_zero, hSt_end] at htel
    rw [htel, mul_add]
    have hres_le : res.2 ≤ cap + 1 := hEndProps.1
    have h2 : (350 * logCap + 290) * res.2 ≤ (350 * logCap + 290) * (cap + 1) := Nat.mul_le_mul_left _ hres_le
    have h3 : (350 * logCap + 291) * (cap + 1) = (350 * logCap + 290) * (cap + 1) + (cap + 1) := by ring
    omega
  refine ⟨τEnd.set l5K (m + 1), _, hall, ?_,
    by rw [← hDraw_end]; exact hIEnd.2.1,
    by rw [← hSt_end]; exact ArrL.set hIEnd.2.2.2.2.1 _ _,
    by rw [← hSt_end]; simp [hIEnd.2.2.2.1],
    by rw [← hSt_end]; simp [hIEnd.2.2.1],
    hEndProps.2.2.1, hEndProps.2.2.2, hEval_eq,
    fun y hy => den_frame (E := E) l5StageC σ _ (by rw [hall]) y hy,
    hIEnd.2.2.2.2.2⟩
  have h610m : 610 * (m + 1) ≤ 200 * (n + 1) := by omega
  have hcap_diff : (350 * logCap + 291) * (cap + 1) + 109 * (cap + 1) = (350 * logCap + 400) * (cap + 1) := by ring
  omega

end StageExec

end SS.Fast.Impl.HL

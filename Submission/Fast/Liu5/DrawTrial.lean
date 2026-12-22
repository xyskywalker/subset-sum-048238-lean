import Submission.Fast.Liu5.BoundsR3
import Submission.Fast.Liu5.Stage
import Submission.Fast.Prob.Subset
import Submission.Fast.Prob.Sample

/-!
# Liu §5 trial draw, deterministic 3-block partition, and uncapped trial soundness/completeness

Provides:
1. `blockFin`, `blockE`, and `bpOf`.
2. `E_pickSub_le`, `l5DrawTrial`, `shiftSub`, `E_l5DrawTrial_le`, `E_l5DrawTrial_ge`.
3. `l5LeftRecs`, `l5RightRecs`, `l5LeftKey`, `l5RightKey`, `l5Key_diff_abs_le`,
   `l5RetLeft`, `l5RetRight`, `l5CollPairs`, `l5TrialFound`,
   `l5TrialFound_subset_aliasClasses`, and `mem_l5TrialFound_of_compatible`.
-/

open Finset Real SS.Prob SS.Prob.Prog

namespace SS.Fast.Liu5

/-! ## 1. Deterministic 3-block partition & high-deficiency MITM contrapositive -/

def blockFin (n m r : ℕ) : Finset (Fin n) :=
  univ.filter fun i : Fin n => r * m ≤ i.val ∧ i.val < (r + 1) * m

def blockE (n m : ℕ) : Finset (Fin n) :=
  univ.filter fun i : Fin n => 3 * m ≤ i.val

theorem card_blockFin {n m r : ℕ} (h : (r + 1) * m ≤ n) : (blockFin n m r).card = m := by
  have hrm : r * m + m ≤ n := by nlinarith
  have hrm_eq : (r + 1) * m = r * m + m := by ring
  have hbij : (blockFin n m r).card = (range m).card := by
    refine card_bij (fun (i : Fin n) _ => i.val - r * m) ?_ ?_ ?_
    · intro i hi
      simp only [blockFin, mem_filter, mem_univ, true_and, hrm_eq] at hi
      exact mem_range.mpr (by omega)
    · intro i1 hi1 i2 hi2 heq
      simp only [blockFin, mem_filter, mem_univ, true_and, hrm_eq] at hi1 hi2
      exact Fin.ext (by omega)
    · intro k hk
      have hk' := mem_range.mp hk
      refine ⟨⟨r * m + k, by omega⟩, ?_, by dsimp only; omega⟩
      simp only [blockFin, mem_filter, mem_univ, true_and, hrm_eq]; omega
  rw [hbij, card_range]

theorem card_blockE {n m : ℕ} (h : 3 * m ≤ n) : (blockE n m).card = n - 3 * m := by
  have hbij : (blockE n m).card = (range (n - 3 * m)).card := by
    refine card_bij (fun (i : Fin n) _ => i.val - 3 * m) ?_ ?_ ?_
    · intro i hi
      simp only [blockE, mem_filter, mem_univ, true_and] at hi
      exact mem_range.mpr (by omega)
    · intro i1 hi1 i2 hi2 heq
      simp only [blockE, mem_filter, mem_univ, true_and] at hi1 hi2
      exact Fin.ext (by omega)
    · intro k hk
      have hk' := mem_range.mp hk
      refine ⟨⟨3 * m + k, by omega⟩, ?_, by dsimp only; omega⟩
      simp only [blockE, mem_filter, mem_univ, true_and]; omega
  rw [hbij, card_range]

def bpOf (n m : ℕ) (w : Fin n → ℤ) : BlockPart n :=
  let B0 := blockFin n m 0
  let B1 := blockFin n m 1
  let B2 := blockFin n m 2
  let E  := blockE n m
  let n0 := (sumSet w B0).card
  let n1 := (sumSet w B1).card
  let n2 := (sumSet w B2).card
  have h01 : Disjoint B0 B1 := by
    rw [disjoint_left]; intro i h0 h1
    simp only [B0, B1, blockFin, mem_filter, mem_univ, true_and] at h0 h1; omega
  have h02 : Disjoint B0 B2 := by
    rw [disjoint_left]; intro i h0 h2
    simp only [B0, B2, blockFin, mem_filter, mem_univ, true_and] at h0 h2; omega
  have h12 : Disjoint B1 B2 := by
    rw [disjoint_left]; intro i h1 h2
    simp only [B1, B2, blockFin, mem_filter, mem_univ, true_and] at h1 h2; omega
  have h0E : Disjoint B0 E := by
    rw [disjoint_left]; intro i h0 hE
    simp only [B0, E, blockFin, blockE, mem_filter, mem_univ, true_and] at h0 hE; omega
  have h1E : Disjoint B1 E := by
    rw [disjoint_left]; intro i h1 hE
    simp only [B1, E, blockFin, blockE, mem_filter, mem_univ, true_and] at h1 hE; omega
  have h2E : Disjoint B2 E := by
    rw [disjoint_left]; intro i h2 hE
    simp only [B2, E, blockFin, blockE, mem_filter, mem_univ, true_and] at h2 hE; omega
  have hcov : B0 ∪ B1 ∪ B2 ∪ E = univ := by
    ext i; simp only [B0, B1, B2, E, blockFin, blockE, mem_union, mem_filter, mem_univ, true_and, iff_true]; omega
  if n0 ≥ n1 ∧ n0 ≥ n2 then
    { A := B1, B := B2, M := B0, E := E,
      disj_AB := h12, disj_AM := h01.symm, disj_AE := h1E,
      disj_BM := h02.symm, disj_BE := h2E, disj_ME := h0E,
      cover := by rw [← hcov]; ext i; simp only [mem_union]; tauto }
  else if n1 ≥ n2 then
    { A := B0, B := B2, M := B1, E := E,
      disj_AB := h02, disj_AM := h01, disj_AE := h0E,
      disj_BM := h12.symm, disj_BE := h2E, disj_ME := h1E,
      cover := by rw [← hcov]; ext i; simp only [mem_union]; tauto }
  else
    { A := B0, B := B1, M := B2, E := E,
      disj_AB := h01, disj_AM := h02, disj_AE := h0E,
      disj_BM := h12, disj_BE := h1E, disj_ME := h2E,
      cover := hcov }

def bpMIdx (n m : ℕ) (w : Fin n → ℤ) : ℕ :=
  let n0 := (sumSet w (blockFin n m 0)).card
  let n1 := (sumSet w (blockFin n m 1)).card
  let n2 := (sumSet w (blockFin n m 2)).card
  if n0 ≥ n1 ∧ n0 ≥ n2 then 0 else if n1 ≥ n2 then 1 else 2

theorem bpOf_M_eq (n m : ℕ) (w : Fin n → ℤ) :
    (bpOf n m w).M = blockFin n m (bpMIdx n m w) := by
  unfold bpOf bpMIdx; dsimp only; split_ifs <;> rfl

theorem bpOf_E_eq (n m : ℕ) (w : Fin n → ℤ) :
    (bpOf n m w).E = blockE n m := by
  unfold bpOf; dsimp only; split_ifs <;> rfl

theorem bpMIdx_lt (n m : ℕ) (w : Fin n → ℤ) : bpMIdx n m w < 3 := by
  unfold bpMIdx; dsimp only; split_ifs <;> omega

theorem bpOf_props {n m : ℕ} (hm : 3 * m ≤ n) (w : Fin n → ℤ) :
    let bp := bpOf n m w
    bp.A.card = m ∧ bp.B.card = m ∧ bp.M.card = m ∧ bp.E.card = n - 3 * m ∧
      (sumSet w bp.A).card ≤ (sumSet w bp.M).card ∧
      (sumSet w bp.B).card ≤ (sumSet w bp.M).card ∧
      (sumSet w (blockFin n m 0)).card ≤ (sumSet w bp.M).card ∧
      (sumSet w (blockFin n m 1)).card ≤ (sumSet w bp.M).card ∧
      (sumSet w (blockFin n m 2)).card ≤ (sumSet w bp.M).card := by
  unfold bpOf
  dsimp only
  split_ifs with h1 h2
  · exact ⟨card_blockFin (by omega), card_blockFin (by omega), card_blockFin (by omega), card_blockE hm,
      h1.1, h1.2, le_rfl, h1.1, h1.2⟩
  · have h01 : (sumSet w (blockFin n m 0)).card ≤ (sumSet w (blockFin n m 1)).card := by omega
    exact ⟨card_blockFin (by omega), card_blockFin (by omega), card_blockFin (by omega), card_blockE hm,
      h01, h2, h01, le_rfl, h2⟩
  · have h02 : (sumSet w (blockFin n m 0)).card ≤ (sumSet w (blockFin n m 2)).card := by omega
    have h12 : (sumSet w (blockFin n m 1)).card ≤ (sumSet w (blockFin n m 2)).card := by omega
    exact ⟨card_blockFin (by omega), card_blockFin (by omega), card_blockFin (by omega), card_blockE hm,
      h02, h12, h02, h12, le_rfl⟩


/-! ## 2. Sub-uniformity of `pickSub` and `l5DrawTrial` -/

theorem accSet_lt_eq (m L : ℕ) (hm : m ≤ 2 ^ L) :
    accSet (fun x => decide (x < m)) L = range m := by
  ext x
  simp only [accSet, mem_filter, mem_range, decide_eq_true_eq]
  exact ⟨fun h => h.2, fun h => ⟨lt_of_lt_of_le h hm, h⟩⟩

theorem E_unifCapped_le {w : ℕ} (m L K : ℕ) (hm : 0 < m) (hL : m ≤ 2 ^ L) (hLw : L ≤ w)
    (g : Option ℕ → ℝ) (hgn : g none = 0) (hg : ∀ o, 0 ≤ g o) :
    E (unifCapped (w := w) m L K) g ≤ (∑ i ∈ range m, g (some i)) / (m : ℝ) := by
  have ha : 0 < (accSet (fun x => decide (x < m)) L).card := by
    rw [accSet_lt_eq m L hL, card_range]; exact hm
  have h := E_unifSet_le (w := w) (fun x => decide (x < m)) L hLw ha g hg K
  rw [accSet_lt_eq m L hL, card_range, hgn, mul_zero, add_zero] at h
  have heq : ∀ K', unifCapped (w := w) m L K' = unifSet (fun x => decide (x < m)) L K' := by
    intro K'
    induction K' with
    | zero => rfl
    | succ K' ih => simp only [unifCapped, unifSet, ih]; congr 1; funext x; by_cases hx : x < m <;> simp [hx]
  rw [heq K]; exact h

theorem E_pickSub_le {w : ℕ} (K N : ℕ) (hK : ∀ c, c ≤ N → bitsFor c ≤ w) :
    ∀ (m : ℕ) (G : Finset ℕ) (g : Option (Finset ℕ) → ℝ),
      g none = 0 → (∀ o, 0 ≤ g o) → m ≤ G.card → G.card ≤ N →
      E (pickSub (w := w) G m K) g ≤ avg (G.powersetCard m) (fun S => g (some S)) := by
  intro m
  induction m with
  | zero =>
    intro G g _ _ _ _
    simp [pickSub, avg]
  | succ m ih =>
    intro G g hgn hg hm hN
    have hG : 0 < G.card := by omega
    have hGL : bitsFor G.card ≤ w := hK G.card hN
    simp only [pickSub, E_bind]
    let inner : Option ℕ → ℝ := fun o =>
      E (match o with
        | none => ret none
        | some d => Prog.bind (pickSub (w := w) (G.erase (nth G d)) m K) fun r =>
            ret (r.map (insert (nth G d)))) g
    have h_inner_none : inner none = 0 := by simp [inner, hgn]
    have h_inner_nonneg : ∀ o, 0 ≤ inner o := fun o => by
      cases o with
      | none => simp [inner, hgn]
      | some d => exact E_nonneg _ fun _ => hg _
    have hu := E_unifCapped_le (w := w) G.card (bitsFor G.card) K hG (bitsFor_le G.card) hGL inner
      h_inner_none h_inner_nonneg
    change E (unifCapped (w := w) G.card (bitsFor G.card) K) inner ≤ _
    refine hu.trans ?_
    unfold avg
    have hstep : ∀ d ∈ range G.card,
        inner (some d) ≤ avg ((G.erase (nth G d)).powersetCard m) (fun T => g (some (insert (nth G d) T))) := by
      intro d hd
      have hd' : d < G.card := mem_range.mp hd
      have hmem : nth G d ∈ G := by
        rw [← mem_elems, nth]
        have hlen : d < (elems G).length := by rw [length_elems]; exact hd'
        rw [List.getD_eq_getElem _ _ hlen]
        exact List.getElem_mem hlen
      have hcard_er : (G.erase (nth G d)).card = G.card - 1 := card_erase_of_mem hmem
      simp only [inner, E_bind, E_ret]
      exact ih (G.erase (nth G d)) (fun r => g (r.map (insert (nth G d)))) (by simp [hgn])
        (fun r => hg _) (by omega) (by omega)
    have hsum_le := sum_le_sum hstep
    have hcard_er_const : ∀ d ∈ range G.card,
        ((G.erase (nth G d)).powersetCard m).card = (G.card - 1).choose m := by
      intro d hd
      have hd' : d < G.card := mem_range.mp hd
      have hmem : nth G d ∈ G := by
        rw [← mem_elems, nth]
        have hlen : d < (elems G).length := by rw [length_elems]; exact hd'
        rw [List.getD_eq_getElem _ _ hlen]
        exact List.getElem_mem hlen
      rw [card_powersetCard, card_erase_of_mem hmem]
    have hsum_eq : ∑ d ∈ range G.card,
        avg ((G.erase (nth G d)).powersetCard m) (fun T => g (some (insert (nth G d) T))) =
        (∑ x ∈ G, ∑ T ∈ (G.erase x).powersetCard m, g (some (insert x T))) /
          (((G.card - 1).choose m : ℕ) : ℝ) := by
      unfold avg
      have h1 : ∀ d ∈ range G.card,
          (∑ T ∈ (G.erase (nth G d)).powersetCard m, g (some (insert (nth G d) T))) /
            (((G.erase (nth G d)).powersetCard m).card : ℝ) =
          (∑ T ∈ (G.erase (nth G d)).powersetCard m, g (some (insert (nth G d) T))) /
            (((G.card - 1).choose m : ℕ) : ℝ) := fun d hd => by rw [hcard_er_const d hd]
      rw [sum_congr rfl h1, ← sum_div]
      congr 1
      exact sum_nth G (fun x => ∑ T ∈ (G.erase x).powersetCard m, g (some (insert x T)))
    calc (∑ d ∈ range G.card, inner (some d)) / (G.card : ℝ)
        ≤ (∑ d ∈ range G.card,
            avg ((G.erase (nth G d)).powersetCard m) (fun T => g (some (insert (nth G d) T)))) / (G.card : ℝ) :=
          div_le_div_of_nonneg_right hsum_le (Nat.cast_nonneg _)
      _ = ((m + 1 : ℝ) * ∑ S ∈ G.powersetCard (m + 1), g (some S)) /
            (((G.card - 1).choose m : ℕ) : ℝ) / (G.card : ℝ) := by
          rw [hsum_eq, sum_insert_count G m (fun S => g (some S))]
      _ = (∑ S ∈ G.powersetCard (m + 1), g (some S)) / ((G.powersetCard (m + 1)).card : ℝ) := by
          rw [card_powersetCard, div_div]
          have hchoose : (m + 1) * G.card.choose (m + 1) = G.card * (G.card - 1).choose m := by
            obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hG.ne'
            rw [hk, Nat.succ_sub_one]
            have h1 := Nat.choose_mul (n := k + 1) (k := m + 1) (s := 1) (by omega)
            simp only [Nat.choose_one_right, Nat.add_sub_cancel] at h1
            linarith
          have hchooseR : ((m + 1 : ℕ) : ℝ) * (G.card.choose (m + 1) : ℝ) =
              (G.card : ℝ) * ((G.card - 1).choose m : ℝ) := by exact_mod_cast hchoose
          have hc_pos : (0 : ℝ) < G.card.choose (m + 1) := by exact_mod_cast Nat.choose_pos hm
          have hG_pos : (0 : ℝ) < G.card := by exact_mod_cast hG
          have her_pos : (0 : ℝ) < (G.card - 1).choose m := by exact_mod_cast Nat.choose_pos (by omega : m ≤ G.card - 1)
          rw [div_eq_div_iff (by positivity) (by positivity)]
          push_cast at hchooseR ⊢
          linear_combination (∑ S ∈ G.powersetCard (m + 1), g (some S)) * hchooseR

def l5DrawTrial {w : ℕ} (P m m₁ Ka : ℕ) : Prog (BitVec w) (Option (Finset ℕ × ℕ × ℕ)) :=
  Prog.bind (pickSub (range m) m₁ Ka) fun oS =>
    match oS with
    | none => ret none
    | some S =>
      Prog.bind (unifCapped (P - 1) (bitsFor (P - 1)) Ka) fun oa =>
        match oa with
        | none => ret none
        | some a0 =>
          Prog.bind (unifCapped P (bitsFor P) Ka) fun os =>
            match os with
            | none => ret none
            | some s0 => ret (some (S, a0, s0))

def shiftSub (n m r : ℕ) (S : Finset ℕ) : Finset (Fin n) :=
  (S.filter fun j => j < m ∧ r * m + j < n).attach.image fun x =>
    ⟨r * m + x.1, (mem_filter.mp x.2).2.2⟩

theorem shiftSub_subset_blockFin (n m r : ℕ) (S : Finset ℕ) :
    shiftSub n m r S ⊆ blockFin n m r := by
  have hrm_eq : (r + 1) * m = r * m + m := by ring
  intro i hi
  simp only [shiftSub, mem_image, mem_attach, true_and, Subtype.exists] at hi
  obtain ⟨j, hj, rfl⟩ := hi
  have hjf := (mem_filter.mp hj).2
  simp only [blockFin, mem_filter, mem_univ, true_and, hrm_eq]; omega

theorem shiftSub_bij {n m r : ℕ} (h : (r + 1) * m ≤ n) (m₁ : ℕ) :
    ∀ f : Finset (Fin n) → ℝ,
      ∑ S ∈ (range m).powersetCard m₁, f (shiftSub n m r S) =
        ∑ M₁ ∈ (blockFin n m r).powersetCard m₁, f M₁ := by
  have hrm : r * m + m ≤ n := by nlinarith
  have hrm_eq : (r + 1) * m = r * m + m := by ring
  intro f
  refine sum_nbij' (fun S => shiftSub n m r S) (fun M₁ => M₁.image fun i : Fin n => i.val - r * m)
    ?_ ?_ ?_ ?_ ?_
  · intro S hS
    rw [mem_powersetCard] at hS ⊢
    constructor
    · exact shiftSub_subset_blockFin n m r S
    · have hfilt : S.filter (fun j => j < m ∧ r * m + j < n) = S := by
        refine filter_true_of_mem fun j hj => ?_
        have := mem_range.mp (hS.1 hj); exact ⟨this, by omega⟩
      unfold shiftSub
      rw [card_image_of_injective]
      · rw [card_attach, hfilt, hS.2]
      · intro x1 x2 heq
        apply Subtype.ext
        have := congrArg Fin.val heq; dsimp only at this; omega
  · intro M₁ hM₁
    rw [mem_powersetCard] at hM₁ ⊢
    constructor
    · intro j hj
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hj
      have hiB := hM₁.1 hi
      simp only [blockFin, mem_filter, mem_univ, true_and, hrm_eq] at hiB
      exact mem_range.mpr (by omega)
    · rw [card_image_of_injOn, hM₁.2]
      intro i1 h1 i2 h2 heq
      have hb1 := hM₁.1 h1; have hb2 := hM₁.1 h2
      simp only [blockFin, mem_filter, mem_univ, true_and, hrm_eq] at hb1 hb2
      dsimp only at heq
      exact Fin.ext (by omega)
  · intro S hS
    rw [mem_powersetCard] at hS
    ext j
    simp only [mem_image, shiftSub, mem_attach, true_and, Subtype.exists, mem_filter]
    constructor
    · rintro ⟨i, ⟨k, ⟨hkS, _⟩, rfl⟩, rfl⟩
      simpa [Nat.add_sub_cancel_left] using hkS
    · intro hj
      have hjm := mem_range.mp (hS.1 hj)
      exact ⟨⟨r * m + j, by omega⟩, ⟨j, ⟨hj, hjm, by omega⟩, rfl⟩, by simp⟩
  · intro M₁ hM₁
    rw [mem_powersetCard] at hM₁
    ext i
    simp only [shiftSub, mem_image, mem_attach, true_and, Subtype.exists, mem_filter]
    constructor
    · rintro ⟨j, ⟨⟨i', hi', rfl⟩, _⟩, heq⟩
      have hb := hM₁.1 hi'
      simp only [blockFin, mem_filter, mem_univ, true_and, hrm_eq] at hb
      have : i = i' := Fin.ext (by have := congrArg Fin.val heq; dsimp only at this; omega)
      rwa [this]
    · intro hi
      have hb := hM₁.1 hi
      simp only [blockFin, mem_filter, mem_univ, true_and, hrm_eq] at hb
      refine ⟨i.val - r * m, ⟨⟨i, hi, rfl⟩, by omega, by omega⟩, Fin.ext (by dsimp only; omega)⟩
  · intro _ _; rfl

private theorem sum_range_affDom {P : ℕ} [NeZero P] (hP2 : 2 ≤ P) (f : ZMod P → ZMod P → ℝ) :
    ∑ a0 ∈ range (P - 1), ∑ s0 ∈ range P, f ((a0 + 1 : ℕ) : ZMod P) (s0 : ZMod P) =
      ∑ q ∈ affDom P, f q.1 q.2 := by
  rw [← sum_product']
  refine sum_nbij'
    (fun p : ℕ × ℕ => (((p.1 + 1 : ℕ) : ZMod P), (p.2 : ZMod P)))
    (fun q : ZMod P × ZMod P => (q.1.val - 1, q.2.val)) ?_ ?_ ?_ ?_ ?_
  · intro p hp
    rw [mem_product, mem_range, mem_range] at hp
    simp only [affDom, mem_product, mem_erase, mem_univ, and_true]
    intro h0
    have hval := congrArg ZMod.val h0
    rw [ZMod.val_natCast, ZMod.val_zero, Nat.mod_eq_of_lt (by omega)] at hval
    omega
  · intro q hq
    rw [affDom, mem_product, mem_erase] at hq
    rw [mem_product, mem_range, mem_range]
    have hq1_pos : 0 < q.1.val := Nat.pos_of_ne_zero fun h => hq.1.1 ((ZMod.val_eq_zero _).mp h)
    exact ⟨by have := ZMod.val_lt q.1; omega, ZMod.val_lt q.2⟩
  · intro p hp
    rw [mem_product, mem_range, mem_range] at hp
    ext
    · dsimp only; rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]; omega
    · dsimp only; rw [ZMod.val_natCast, Nat.mod_eq_of_lt hp.2]
  · intro q hq
    rw [affDom, mem_product, mem_erase] at hq
    have hq1_pos : 0 < q.1.val := Nat.pos_of_ne_zero fun h => hq.1.1 ((ZMod.val_eq_zero _).mp h)
    ext
    · dsimp only; rw [show q.1.val - 1 + 1 = q.1.val by omega, ZMod.natCast_zmod_val]
    · dsimp only; rw [ZMod.natCast_zmod_val]
  · intro _ _; rfl

theorem E_l5DrawTrial_le {w n : ℕ} {P m m₁ r Ka : ℕ} [NeZero P]
    (hP2 : 2 ≤ P) (hmr : (r + 1) * m ≤ n) (hm1 : m₁ ≤ m)
    (hwm : ∀ c, c ≤ m → bitsFor c ≤ w) (hwP : bitsFor P ≤ w)
    (g : Finset (Fin n) → ZMod P → ZMod P → ℝ) (hg : ∀ M₁ a s, 0 ≤ g M₁ a s) :
    E (l5DrawTrial (w := w) P m m₁ Ka)
      (fun o => o.elim 0 fun d => g (shiftSub n m r d.1) ((d.2.1 + 1 : ℕ) : ZMod P) (d.2.2 : ZMod P)) ≤
      (∑ M₁ ∈ (blockFin n m r).powersetCard m₁,
        (∑ q ∈ affDom P, g M₁ q.1 q.2) / ((affDom P).card : ℝ)) /
        (((blockFin n m r).powersetCard m₁).card : ℝ) := by
  have hP1_pos : 0 < P - 1 := by omega
  have hP_pos : 0 < P := by omega
  have hwP1 : bitsFor (P - 1) ≤ w := le_trans (by
    unfold bitsFor; refine Nat.succ_le_succ ?_
    rw [Nat.log2_eq_log_two, Nat.log2_eq_log_two]
    exact Nat.log_mono_right (by omega)) hwP
  unfold l5DrawTrial
  rw [E_bind]
  let hS : Option (Finset ℕ) → ℝ := fun oS =>
    match oS with
    | none => 0
    | some S => (∑ q ∈ affDom P, g (shiftSub n m r S) q.1 q.2) / ((affDom P).card : ℝ)
  have hinner : ∀ oS,
      E (match oS with
        | none => ret none
        | some S =>
          Prog.bind (unifCapped (w := w) (P - 1) (bitsFor (P - 1)) Ka) fun oa =>
            match oa with
            | none => ret none
            | some a0 =>
              Prog.bind (unifCapped P (bitsFor P) Ka) fun os =>
                match os with
                | none => ret none
                | some s0 => ret (some (S, a0, s0)))
        (fun o => o.elim 0 fun d => g (shiftSub n m r d.1) ((d.2.1 + 1 : ℕ) : ZMod P) (d.2.2 : ZMod P)) ≤
      hS oS := by
    intro oS
    cases oS with
    | none => simp [hS]
    | some S =>
      dsimp only [hS]
      rw [E_bind]
      let ha : Option ℕ → ℝ := fun oa =>
        match oa with
        | none => 0
        | some a0 => (∑ s0 ∈ range P, g (shiftSub n m r S) ((a0 + 1 : ℕ) : ZMod P) (s0 : ZMod P)) / (P : ℝ)
      have ha_step : ∀ oa,
          E (match oa with
            | none => ret none
            | some a0 =>
              Prog.bind (unifCapped (w := w) P (bitsFor P) Ka) fun os =>
                match os with
                | none => ret none
                | some s0 => ret (some (S, a0, s0)))
            (fun o => o.elim 0 fun d => g (shiftSub n m r d.1) ((d.2.1 + 1 : ℕ) : ZMod P) (d.2.2 : ZMod P)) ≤
          ha oa := by
        intro oa
        cases oa with
        | none => simp [ha]
        | some a0 =>
          dsimp only [ha]
          rw [E_bind]
          have hs := E_unifCapped_le (w := w) P (bitsFor P) Ka hP_pos (bitsFor_le P) hwP
            (fun os => match os with
              | none => 0
              | some s0 => g (shiftSub n m r S) ((a0 + 1 : ℕ) : ZMod P) (s0 : ZMod P))
            rfl (fun os => by cases os <;> [exact le_rfl; exact hg _ _ _])
          convert hs using 1
          congr 1; funext os; cases os <;> simp
      have h1 := (E_mono _ ha_step).trans (E_unifCapped_le (w := w) (P - 1) (bitsFor (P - 1)) Ka hP1_pos
        (bitsFor_le (P - 1)) hwP1 ha rfl (fun oa => by
          cases oa with
          | none => exact le_rfl
          | some a0 => exact div_nonneg (sum_nonneg fun _ _ => hg _ _ _) (Nat.cast_nonneg _)))
      refine h1.trans (le_of_eq ?_)
      simp only [ha, ← sum_div, div_div, card_affDom, Nat.cast_mul, mul_comm (P : ℝ)]
      rw [sum_range_affDom hP2]
  have houter := (E_mono _ hinner).trans (E_pickSub_le Ka m hwm m₁ (range m) hS rfl
    (fun oS => by
      cases oS with
      | none => exact le_rfl
      | some S => exact div_nonneg (sum_nonneg fun _ _ => hg _ _ _) (Nat.cast_nonneg _))
    (by rw [card_range]; exact hm1) (by rw [card_range]))
  refine houter.trans (le_of_eq ?_)
  unfold avg
  rw [card_powersetCard, card_range, card_powersetCard, card_blockFin hmr]
  congr 1
  exact shiftSub_bij hmr m₁ (fun M₁ => (∑ q ∈ affDom P, g M₁ q.1 q.2) / ((affDom P).card : ℝ))

theorem E_l5DrawTrial_ge {w n : ℕ} {P m m₁ r Ka : ℕ} [NeZero P]
    (hP2 : 2 ≤ P) (hmr : (r + 1) * m ≤ n) (hm1 : m₁ ≤ m)
    (hwm : ∀ c, c ≤ m → bitsFor c ≤ w) (hwP : bitsFor P ≤ w)
    (g : Finset (Fin n) → ZMod P → ZMod P → ℝ) (hg : ∀ M₁ a s, 0 ≤ g M₁ a s) :
    (1 - (1 / 2 : ℝ) ^ Ka) ^ (m₁ + 2) *
      ((∑ M₁ ∈ (blockFin n m r).powersetCard m₁,
        (∑ q ∈ affDom P, g M₁ q.1 q.2) / ((affDom P).card : ℝ)) /
        (((blockFin n m r).powersetCard m₁).card : ℝ)) ≤
      E (l5DrawTrial (w := w) P m m₁ Ka)
        (fun o => o.elim 0 fun d => g (shiftSub n m r d.1) ((d.2.1 + 1 : ℕ) : ZMod P) (d.2.2 : ZMod P)) := by
  have hP1_pos : 0 < P - 1 := by omega
  have hP_pos : 0 < P := by omega
  have hwP1 : bitsFor (P - 1) ≤ w := le_trans (by
    unfold bitsFor; refine Nat.succ_le_succ ?_
    rw [Nat.log2_eq_log_two, Nat.log2_eq_log_two]
    exact Nat.log_mono_right (by omega)) hwP
  set p := (1 : ℝ) - (1 / 2 : ℝ) ^ Ka
  have hp0 : 0 ≤ p := by
    have : ((1 / 2 : ℝ) ^ Ka) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    linarith
  unfold l5DrawTrial
  rw [E_bind]
  let hS : Option (Finset ℕ) → ℝ := fun oS =>
    match oS with
    | none => 0
    | some S => p ^ 2 * ((∑ q ∈ affDom P, g (shiftSub n m r S) q.1 q.2) / ((affDom P).card : ℝ))
  have hinner : ∀ oS,
      hS oS ≤ E (match oS with
        | none => ret none
        | some S =>
          Prog.bind (unifCapped (w := w) (P - 1) (bitsFor (P - 1)) Ka) fun oa =>
            match oa with
            | none => ret none
            | some a0 =>
              Prog.bind (unifCapped P (bitsFor P) Ka) fun os =>
                match os with
                | none => ret none
                | some s0 => ret (some (S, a0, s0)))
        (fun o => o.elim 0 fun d => g (shiftSub n m r d.1) ((d.2.1 + 1 : ℕ) : ZMod P) (d.2.2 : ZMod P)) := by
    intro oS
    cases oS with
    | none => simp [hS]
    | some S =>
      dsimp only [hS]
      rw [E_bind]
      let ha : Option ℕ → ℝ := fun oa =>
        match oa with
        | none => 0
        | some a0 => p * ((∑ s0 ∈ range P, g (shiftSub n m r S) ((a0 + 1 : ℕ) : ZMod P) (s0 : ZMod P)) / (P : ℝ))
      have ha_step : ∀ oa,
          ha oa ≤ E (match oa with
            | none => ret none
            | some a0 =>
              Prog.bind (unifCapped (w := w) P (bitsFor P) Ka) fun os =>
                match os with
                | none => ret none
                | some s0 => ret (some (S, a0, s0)))
            (fun o => o.elim 0 fun d => g (shiftSub n m r d.1) ((d.2.1 + 1 : ℕ) : ZMod P) (d.2.2 : ZMod P)) := by
        intro oa
        cases oa with
        | none => simp [ha]
        | some a0 =>
          dsimp only [ha]
          rw [E_bind]
          have hs := E_unifCapped_ge (w := w) P (bitsFor P) hP_pos (bitsFor_le P) (bitsFor_ge P hP_pos) hwP
            (fun os => match os with
              | none => 0
              | some s0 => g (shiftSub n m r S) ((a0 + 1 : ℕ) : ZMod P) (s0 : ZMod P))
            (fun os => by cases os <;> [exact le_rfl; exact hg _ _ _]) Ka
          convert hs using 1
          · simp [avg, p]
          · congr 1; funext os; cases os <;> simp
      have h1 := (E_unifCapped_ge (w := w) (P - 1) (bitsFor (P - 1)) hP1_pos (bitsFor_le (P - 1))
        (bitsFor_ge (P - 1) hP1_pos) hwP1 ha
        (fun oa => by
          cases oa with
          | none => exact le_rfl
          | some a0 => exact mul_nonneg hp0 (div_nonneg (sum_nonneg fun _ _ => hg _ _ _) (Nat.cast_nonneg _))) Ka).trans
        (E_mono _ ha_step)
      refine le_trans (le_of_eq ?_) h1
      unfold avg
      simp only [ha, card_range, p]
      rw [← mul_sum, ← sum_div, sum_range_affDom hP2, card_affDom, Nat.cast_mul]
      ring
  have houter := (E_pickSub_ge Ka m hwm m₁ (range m) hS
    (fun oS => by
      cases oS with
      | none => exact le_rfl
      | some S => exact mul_nonneg (sq_nonneg p) (div_nonneg (sum_nonneg fun _ _ => hg _ _ _) (Nat.cast_nonneg _)))
    (by rw [card_range]; exact hm1) (by rw [card_range])).trans (E_mono _ hinner)
  refine le_trans (le_of_eq ?_) houter
  unfold avg
  rw [card_powersetCard, card_powersetCard, card_range, card_blockFin hmr]
  dsimp only [hS]
  rw [← mul_sum, mul_div_assoc, ← mul_assoc, ← pow_add,
      shiftSub_bij hmr m₁ (fun M₁ => (∑ q ∈ affDom P, g M₁ q.1 q.2) / ((affDom P).card : ℝ))]

/-! ## 3. Concrete uncapped Liu §5 trial records, costs, and found classes -/

def blockE1 (n m e₁ : ℕ) : Finset (Fin n) :=
  univ.filter fun i : Fin n => 3 * m ≤ i.val ∧ i.val < 3 * m + e₁

def blockE2 (n m e₁ : ℕ) : Finset (Fin n) :=
  univ.filter fun i : Fin n => 3 * m + e₁ ≤ i.val

theorem card_blockE1 {n m e₁ : ℕ} (h : 3 * m + e₁ ≤ n) : (blockE1 n m e₁).card = e₁ := by
  have hbij : (blockE1 n m e₁).card = (range e₁).card := by
    refine card_bij (fun (i : Fin n) _ => i.val - 3 * m) ?_ ?_ ?_
    · intro i hi; simp only [blockE1, mem_filter, mem_univ, true_and] at hi; exact mem_range.mpr (by omega)
    · intro i1 h1 i2 h2 heq; simp only [blockE1, mem_filter, mem_univ, true_and] at h1 h2; exact Fin.ext (by omega)
    · intro k hk; have hk' := mem_range.mp hk
      refine ⟨⟨3 * m + k, by omega⟩, ?_, by dsimp only; omega⟩
      simp only [blockE1, mem_filter, mem_univ, true_and]; omega
  rw [hbij, card_range]

theorem card_blockE2 {n m e₁ : ℕ} (h : 3 * m + e₁ ≤ n) : (blockE2 n m e₁).card = n - 3 * m - e₁ := by
  have hbij : (blockE2 n m e₁).card = (range (n - 3 * m - e₁)).card := by
    refine card_bij (fun (i : Fin n) _ => i.val - (3 * m + e₁)) ?_ ?_ ?_
    · intro i hi; simp only [blockE2, mem_filter, mem_univ, true_and] at hi; exact mem_range.mpr (by omega)
    · intro i1 h1 i2 h2 heq; simp only [blockE2, mem_filter, mem_univ, true_and] at h1 h2; exact Fin.ext (by omega)
    · intro k hk; have hk' := mem_range.mp hk
      refine ⟨⟨3 * m + e₁ + k, by omega⟩, ?_, by dsimp only; omega⟩
      simp only [blockE2, mem_filter, mem_univ, true_and]; omega
  rw [hbij, card_range]

def signedVecs {n : ℕ} (S : Finset (Fin n)) (j : ℕ) : Finset (Finset (Fin n) × Finset (Fin n)) :=
  (S.powersetCard j).sigma (fun T => T.powerset) |>.map
    ⟨fun x => (x.1, x.2), fun _ _ h => Sigma.ext (congrArg Prod.fst h) (heq_of_eq (congrArg Prod.snd h))⟩

theorem card_signedVecs {n : ℕ} (S : Finset (Fin n)) (j : ℕ) :
    (signedVecs S j).card = S.card.choose j * 2 ^ j := by
  unfold signedVecs
  rw [card_map, card_sigma]
  have h1 : ∀ T ∈ S.powersetCard j, T.powerset.card = 2 ^ j := fun T hT => by
    rw [card_powerset, (mem_powersetCard.mp hT).2]
  rw [sum_congr rfl h1, sum_const, card_powersetCard, smul_eq_mul]

def signedSum {n : ℕ} (w : Fin n → ℤ) (e : Finset (Fin n) × Finset (Fin n)) : ℤ :=
  (∑ i ∈ e.2, w i) - (∑ i ∈ e.1 \ e.2, w i)

def binAddOK {n : ℕ} (x : Finset (Fin n)) (e : Finset (Fin n) × Finset (Fin n)) : Prop :=
  Disjoint x e.2 ∧ (e.1 \ e.2) ⊆ x

instance {n : ℕ} (x : Finset (Fin n)) (e : Finset (Fin n) × Finset (Fin n)) : Decidable (binAddOK x e) := by
  unfold binAddOK; infer_instance

def binAddSet {n : ℕ} (x : Finset (Fin n)) (e : Finset (Fin n) × Finset (Fin n)) : Finset (Fin n) :=
  (x ∪ e.2) \ (e.1 \ e.2)

theorem sum_binAddSet {n : ℕ} (w : Fin n → ℤ) (x : Finset (Fin n)) (e : Finset (Fin n) × Finset (Fin n))
    (_he : e.2 ⊆ e.1) (hok : binAddOK x e) :
    ∑ i ∈ binAddSet x e, w i = (∑ i ∈ x, w i) + signedSum w e := by
  obtain ⟨hd, hsub⟩ := hok
  have h1 : ∑ i ∈ x ∪ e.2, w i = (∑ i ∈ x, w i) + ∑ i ∈ e.2, w i := sum_union hd
  have hsub2 : e.1 \ e.2 ⊆ x ∪ e.2 := hsub.trans subset_union_left
  have h2 := sum_sdiff hsub2 (f := w)
  unfold binAddSet signedSum
  linarith

abbrev L5LRec (n : ℕ) := ℤ × Finset (Fin n) × Finset (Fin n) × (Finset (Fin n) × Finset (Fin n))
abbrev L5RRec (n : ℕ) := ℤ × Finset (Fin n) × Finset (Fin n) × (Finset (Fin n) × Finset (Fin n))

def l5LeftRecs {n : ℕ} (w : Fin n → ℤ) (bp : BlockPart n) (m k : ℕ) (M₁ : Finset (Fin n)) :
    Finset (L5LRec n) :=
  let e₁ := e1Layer cfgR3 n m k
  let j₂ := j2Layer cfgR3 m k
  sumSet w bp.A ×ˢ (blockE1 n m e₁).powerset ×ˢ M₁.powerset ×ˢ signedVecs (bp.M \ M₁) j₂

def l5RightRecs {n : ℕ} (w : Fin n → ℤ) (bp : BlockPart n) (m k : ℕ) (M₁ : Finset (Fin n)) :
    Finset (L5RRec n) :=
  let e₁ := e1Layer cfgR3 n m k
  let j₁ := j1Layer cfgR3 m k
  sumSet w bp.B ×ˢ (blockE2 n m e₁).powerset ×ˢ (bp.M \ M₁).powerset ×ˢ signedVecs M₁ j₁

def l5LeftKey {n : ℕ} (w : Fin n → ℤ) (r : L5LRec n) : ℤ :=
  r.1 + (∑ i ∈ r.2.1, w i) + (∑ i ∈ r.2.2.1, w i) + signedSum w r.2.2.2

def l5RightKey {n : ℕ} (w : Fin n → ℤ) (t : ℤ) (r : L5RRec n) : ℤ :=
  t - r.1 - (∑ i ∈ r.2.1, w i) - (∑ i ∈ r.2.2.1, w i) - signedSum w r.2.2.2

theorem l5Key_diff_abs_le {n : ℕ} (w : Fin n → ℤ) (t : ℤ) (bp : BlockPart n) (m k : ℕ)
    (M₁ : Finset (Fin n)) (hM₁ : M₁ ⊆ bp.M) (hE : bp.E = blockE n m)
    (rL : L5LRec n) (hrL : rL ∈ l5LeftRecs w bp m k M₁)
    (rR : L5RRec n) (hrR : rR ∈ l5RightRecs w bp m k M₁) :
    |l5LeftKey w rL - l5RightKey w t rR| ≤ 2 * (∑ i : Fin n, |w i|) + |t| := by
  have hsum_le : ∀ S : Finset (Fin n), |∑ i ∈ S, w i| ≤ ∑ i ∈ S, |w i| := fun S => abs_sum_le_sum_abs _ _
  have hsigned : ∀ (S : Finset (Fin n)) (j : ℕ) (e : Finset (Fin n) × Finset (Fin n)),
      e ∈ signedVecs S j → |signedSum w e| ≤ ∑ i ∈ S, |w i| := by
    intro S j e he
    simp only [signedVecs, mem_map, mem_sigma, mem_powersetCard, mem_powerset] at he
    obtain ⟨⟨T, pos⟩, ⟨⟨hTS, _⟩, hposT⟩, rfl⟩ := he
    unfold signedSum
    have hd : Disjoint pos (T \ pos) := disjoint_sdiff_self_right
    have hu : pos ∪ (T \ pos) = T := union_sdiff_of_subset hposT
    calc |(∑ i ∈ pos, w i) - (∑ i ∈ T \ pos, w i)|
        ≤ |∑ i ∈ pos, w i| + |∑ i ∈ T \ pos, w i| := abs_sub _ _
      _ ≤ (∑ i ∈ pos, |w i|) + (∑ i ∈ T \ pos, |w i|) := add_le_add (hsum_le _) (hsum_le _)
      _ = ∑ i ∈ T, |w i| := by rw [← sum_union hd, hu]
      _ ≤ ∑ i ∈ S, |w i| := sum_le_sum_of_subset_of_nonneg hTS fun _ _ _ => abs_nonneg _
  simp only [l5LeftRecs, l5RightRecs, mem_product, mem_powerset] at hrL hrR
  obtain ⟨hu, hb1, hx1, he2⟩ := hrL
  obtain ⟨hv, hb2, hx2, he1⟩ := hrR
  obtain ⟨IA, hIA, hIA_sum⟩ := mem_image.mp hu
  obtain ⟨IB, hIB, hIB_sum⟩ := mem_image.mp hv
  have hIA' := mem_powerset.mp hIA
  have hIB' := mem_powerset.mp hIB
  have hbe1 : rL.2.1 ⊆ bp.E := hb1.trans (fun i hi => by
    rw [hE]; simp only [blockE1, blockE, mem_filter, mem_univ, true_and] at hi ⊢; exact hi.1)
  have hbe2 : rR.2.1 ⊆ bp.E := hb2.trans (fun i hi => by
    rw [hE]; simp only [blockE2, blockE, mem_filter, mem_univ, true_and] at hi ⊢; omega)
  have hM : (∑ i ∈ M₁, |w i|) + (∑ i ∈ bp.M \ M₁, |w i|) = ∑ i ∈ bp.M, |w i| := by
    rw [← sum_union disjoint_sdiff_self_right, union_sdiff_of_subset hM₁]
  have htot : (∑ i ∈ bp.A, |w i|) + (∑ i ∈ bp.B, |w i|) + (∑ i ∈ bp.M, |w i|) + (∑ i ∈ bp.E, |w i|) =
      ∑ i : Fin n, |w i| := by
    have dM : Disjoint (bp.A ∪ bp.B) bp.M := disjoint_union_left.mpr ⟨bp.disj_AM, bp.disj_BM⟩
    have dE : Disjoint (bp.A ∪ bp.B ∪ bp.M) bp.E :=
      disjoint_union_left.mpr ⟨disjoint_union_left.mpr ⟨bp.disj_AE, bp.disj_BE⟩, bp.disj_ME⟩
    rw [← sum_union bp.disj_AB, ← sum_union dM, ← sum_union dE, bp.cover]
  have hB0 : 0 ≤ ∑ i ∈ bp.B, |w i| := sum_nonneg fun _ _ => abs_nonneg _
  have hA0 : 0 ≤ ∑ i ∈ bp.A, |w i| := sum_nonneg fun _ _ => abs_nonneg _
  have hL : |l5LeftKey w rL| ≤ ∑ i : Fin n, |w i| := by
    unfold l5LeftKey
    rw [← hIA_sum]
    have a1 := (hsum_le IA).trans (sum_le_sum_of_subset_of_nonneg hIA' fun _ _ _ => abs_nonneg _)
    have a2 := (hsum_le rL.2.1).trans (sum_le_sum_of_subset_of_nonneg hbe1 fun _ _ _ => abs_nonneg _)
    have a3 := (hsum_le rL.2.2.1).trans (sum_le_sum_of_subset_of_nonneg hx1 fun _ _ _ => abs_nonneg _)
    have a4 := hsigned _ _ _ he2
    have htr1 := abs_add_le ((∑ i ∈ IA, w i) + (∑ i ∈ rL.2.1, w i) + (∑ i ∈ rL.2.2.1, w i)) (signedSum w rL.2.2.2)
    have htr2 := abs_add_le ((∑ i ∈ IA, w i) + (∑ i ∈ rL.2.1, w i)) (∑ i ∈ rL.2.2.1, w i)
    have htr3 := abs_add_le (∑ i ∈ IA, w i) (∑ i ∈ rL.2.1, w i)
    linarith
  have hR : |l5RightKey w t rR| ≤ |t| + ∑ i : Fin n, |w i| := by
    unfold l5RightKey
    rw [← hIB_sum]
    have b1 := (hsum_le IB).trans (sum_le_sum_of_subset_of_nonneg hIB' fun _ _ _ => abs_nonneg _)
    have b2 := (hsum_le rR.2.1).trans (sum_le_sum_of_subset_of_nonneg hbe2 fun _ _ _ => abs_nonneg _)
    have b3 := (hsum_le rR.2.2.1).trans (sum_le_sum_of_subset_of_nonneg hx2 fun _ _ _ => abs_nonneg _)
    have b4 := hsigned _ _ _ he1
    have htr1 := abs_sub (t - (∑ i ∈ IB, w i) - (∑ i ∈ rR.2.1, w i) - (∑ i ∈ rR.2.2.1, w i)) (signedSum w rR.2.2.2)
    have htr2 := abs_sub (t - (∑ i ∈ IB, w i) - (∑ i ∈ rR.2.1, w i)) (∑ i ∈ rR.2.2.1, w i)
    have htr3 := abs_sub (t - (∑ i ∈ IB, w i)) (∑ i ∈ rR.2.1, w i)
    have htr4 := abs_sub t (∑ i ∈ IB, w i)
    linarith
  exact (abs_sub _ _).trans (by linarith)

def l5LayerK (m k : ℕ) : ℕ :=
  let m₁ := m1Layer cfgR3 m k
  m₁.choose (j1Layer cfgR3 m k) * (m - m₁).choose (j2Layer cfgR3 m k)

def l5RetLeft {n : ℕ} (w : Fin n → ℤ) (P : ℕ) [NeZero P] (bp : BlockPart n) (m k : ℕ)
    (M₁ : Finset (Fin n)) (a s : ZMod P) : Finset (L5LRec n) :=
  let L := intervalLen P (l5LayerK m k)
  (l5LeftRecs w bp m k M₁).filter fun r => affHit a s L ((l5LeftKey w r : ℤ) : ZMod P)

def l5RetRight {n : ℕ} (w : Fin n → ℤ) (P : ℕ) [NeZero P] (t : ℤ) (bp : BlockPart n) (m k : ℕ)
    (M₁ : Finset (Fin n)) (a s : ZMod P) : Finset (L5RRec n) :=
  let L := intervalLen P (l5LayerK m k)
  (l5RightRecs w bp m k M₁).filter fun r => affHit a s L ((l5RightKey w t r : ℤ) : ZMod P)

def l5CollPairs {n : ℕ} (w : Fin n → ℤ) (P : ℕ) [NeZero P] (t : ℤ) (bp : BlockPart n) (m k : ℕ)
    (M₁ : Finset (Fin n)) (a s : ZMod P) : Finset (L5LRec n × L5RRec n) :=
  (l5RetLeft w P bp m k M₁ a s ×ˢ l5RetRight w P t bp m k M₁ a s).filter fun pq =>
    l5LeftKey w pq.1 ≠ l5RightKey w t pq.2 ∧
      ((l5LeftKey w pq.1 : ℤ) : ZMod P) = ((l5RightKey w t pq.2 : ℤ) : ZMod P)

def l5TrialFound {n : ℕ} (w : Fin n → ℤ) (P : ℕ) [NeZero P] (t : ℤ) (bp : BlockPart n) (m k : ℕ)
    (M₁ : Finset (Fin n)) (a s : ZMod P) : Finset (AliasCl n) :=
  ((l5CollPairs w P t bp m k M₁ a s).filter fun pq =>
      binAddOK pq.1.2.2.1 pq.2.2.2.2 ∧ binAddOK pq.2.2.2.1 pq.1.2.2.2).image fun pq =>
    (pq.1.1, pq.2.1, binAddSet pq.1.2.2.1 pq.2.2.2.2 ∪ binAddSet pq.2.2.2.1 pq.1.2.2.2,
      pq.1.2.1 ∪ pq.2.2.1)

theorem l5TrialFound_subset_aliasClasses {n : ℕ} (w : Fin n → ℤ) (P : ℕ) [NeZero P] (t : ℤ)
    (bp : BlockPart n) (m k : ℕ) (M₁ : Finset (Fin n)) (hM₁ : M₁ ⊆ bp.M) (hE : bp.E = blockE n m)
    (a s : ZMod P) :
    l5TrialFound w P t bp m k M₁ a s ⊆ aliasClasses w P t bp := by
  intro cl hcl
  simp only [l5TrialFound, mem_image, mem_filter, l5CollPairs, mem_product, l5RetLeft, l5RetRight,
    l5LeftRecs, l5RightRecs, mem_powerset] at hcl
  obtain ⟨⟨rL, rR⟩, ⟨⟨⟨⟨⟨hu, hb1, hx1, he2⟩, _⟩, ⟨⟨hv, hb2, hx2, he1'⟩, _⟩⟩, hne, hmod⟩, hok1, hok2⟩, rfl⟩ := hcl
  have he2_sub : rL.2.2.2.2 ⊆ rL.2.2.2.1 ∧ rL.2.2.2.1 ⊆ bp.M \ M₁ := by
    simp only [signedVecs, mem_map, mem_sigma, mem_powersetCard, mem_powerset] at he2
    obtain ⟨⟨T, pos⟩, ⟨⟨hTS, _⟩, hpos⟩, heq⟩ := he2
    have h1 := congrArg Prod.fst heq; have h2 := congrArg Prod.snd heq
    rw [← h1, ← h2]; exact ⟨hpos, hTS⟩
  have he1_sub : rR.2.2.2.2 ⊆ rR.2.2.2.1 ∧ rR.2.2.2.1 ⊆ M₁ := by
    simp only [signedVecs, mem_map, mem_sigma, mem_powersetCard, mem_powerset] at he1'
    obtain ⟨⟨T, pos⟩, ⟨⟨hTS, _⟩, hpos⟩, heq⟩ := he1'
    have h1 := congrArg Prod.fst heq; have h2 := congrArg Prod.snd heq
    rw [← h1, ← h2]; exact ⟨hpos, hTS⟩
  set z₁ := binAddSet rL.2.2.1 rR.2.2.2
  set z₂ := binAddSet rR.2.2.1 rL.2.2.2
  have hz₁ : z₁ ⊆ M₁ := sdiff_subset.trans (union_subset hx1 (he1_sub.1.trans he1_sub.2))
  have hz₂ : z₂ ⊆ bp.M \ M₁ := sdiff_subset.trans (union_subset hx2 (he2_sub.1.trans he2_sub.2))
  have hdz : Disjoint z₁ z₂ := disjoint_sdiff_self_right.mono hz₁ hz₂
  have hzM : z₁ ∪ z₂ ⊆ bp.M := union_subset (hz₁.trans hM₁) (hz₂.trans sdiff_subset)
  have hb1E : rL.2.1 ⊆ bp.E := hb1.trans fun i hi => by
    rw [hE]; simp only [blockE1, blockE, mem_filter, mem_univ, true_and] at hi ⊢; exact hi.1
  have hb2E : rR.2.1 ⊆ bp.E := hb2.trans fun i hi => by
    rw [hE]; simp only [blockE2, blockE, mem_filter, mem_univ, true_and] at hi ⊢; omega
  have hdb : Disjoint rL.2.1 rR.2.1 := by
    rw [disjoint_left]; intro i h1 h2
    have h1' := hb1 h1; have h2' := hb2 h2
    simp only [blockE1, blockE2, mem_filter, mem_univ, true_and] at h1' h2'; omega
  have hbE : rL.2.1 ∪ rR.2.1 ⊆ bp.E := union_subset hb1E hb2E
  have hsum_z : ∑ i ∈ z₁ ∪ z₂, w i =
      (∑ i ∈ rL.2.2.1, w i) + signedSum w rR.2.2.2 + ((∑ i ∈ rR.2.2.1, w i) + signedSum w rL.2.2.2) := by
    rw [sum_union hdz, sum_binAddSet w _ _ he1_sub.1 hok1, sum_binAddSet w _ _ he2_sub.1 hok2]
  have hsum_b : ∑ i ∈ rL.2.1 ∪ rR.2.1, w i = (∑ i ∈ rL.2.1, w i) + (∑ i ∈ rR.2.1, w i) := sum_union hdb
  have hdiff : classSum w (rL.1, rR.1, z₁ ∪ z₂, rL.2.1 ∪ rR.2.1) - t = l5LeftKey w rL - l5RightKey w t rR := by
    unfold classSum l5LeftKey l5RightKey
    rw [hsum_z, hsum_b]; ring
  rw [aliasClasses, mem_filter, allClasses, mem_product, mem_product, mem_product, mem_powerset, mem_powerset]
  refine ⟨⟨hu, hv, hzM, hbE⟩, ?_, ?_⟩
  · have hdvd : (P : ℤ) ∣ l5LeftKey w rL - l5RightKey w t rR := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, sub_eq_zero]; exact hmod
    rwa [← hdiff] at hdvd
  · intro heq; exact hne (by linarith)

theorem mem_l5TrialFound_of_compatible {n : ℕ} (w : Fin n → ℤ) (P : ℕ) [NeZero P] (t : ℤ)
    (bp : BlockPart n) (m k : ℕ) (M₁ : Finset (Fin n)) (hM₁ : M₁ ⊆ bp.M) (hE : bp.E = blockE n m)
    (hj₂ : j2Layer cfgR3 m k ≤ (bp.M \ M₁).card)
    (a s : ZMod P) (cl : AliasCl n) (hcl : cl ∈ aliasClasses w P t bp)
    (c : Finset (Fin n)) (hc : c ⊆ bp.M)
    (hcomp : Compatible bp.M M₁ cl.2.2.1 c (j1Layer cfgR3 m k) (j2Layer cfgR3 m k))
    (hhit : affHit a s (intervalLen P (l5LayerK m k))
      (((∑ i ∈ c, w i) + (cl.1 + (∑ i ∈ cl.2.2.2 ∩ blockE1 n m (e1Layer cfgR3 n m k), w i) +
        (∑ i ∈ cl.2.2.1 ∩ (bp.M \ M₁), w i) - ∑ i ∈ bp.M \ M₁, w i) : ℤ) : ZMod P)) :
    cl ∈ l5TrialFound w P t bp m k M₁ a s := by
  rcases cl with ⟨u, v, z, b⟩
  rw [aliasClasses, mem_filter, allClasses, mem_product, mem_product, mem_product, mem_powerset, mem_powerset] at hcl
  obtain ⟨⟨hu, hv, hzM, hbE⟩, hmod, hne⟩ := hcl
  set e₁ := e1Layer cfgR3 n m k
  set j₁ := j1Layer cfgR3 m k
  set j₂ := j2Layer cfgR3 m k
  set M₂ := bp.M \ M₁
  set b₁ := b ∩ blockE1 n m e₁
  set b₂ := b ∩ blockE2 n m e₁
  set x₁ := c ∩ M₁
  set x₂ := M₂ \ (c ∩ M₂)
  set z₁ := z ∩ M₁
  set z₂ := z ∩ M₂
  set S₁ := symmDiff x₁ z₁
  set P₁ := z₁ \ x₁
  set S₂ := symmDiff x₂ z₂
  set P₂ := z₂ \ x₂
  let rL : L5LRec n := (u, b₁, x₁, (S₂, P₂))
  let rR : L5RRec n := (v, b₂, x₂, (S₁, P₁))
  have hS₁_card : S₁.card = j₁ := hcomp.1
  have hS₂_card : S₂.card = j₂ := by
    have h := opposite_symmDiff_card (M₂ := M₂) (c := c) (z := z) hj₂ hcomp.2
    have hx2 : x₂ = M₂ \ c := by ext i; simp only [x₂, mem_sdiff, mem_inter]; tauto
    simpa only [S₂, hx2, z₂] using h
  have hS₁_sub : S₁ ⊆ M₁ := by
    intro i hi; rcases mem_symmDiff.mp hi with ⟨h, _⟩ | ⟨h, _⟩ <;> exact (mem_inter.mp h).2
  have hS₂_sub : S₂ ⊆ M₂ := by
    intro i hi; rcases mem_symmDiff.mp hi with ⟨h, _⟩ | ⟨h, _⟩
    · exact (mem_sdiff.mp h).1
    · exact (mem_inter.mp h).2
  have hP₁_sub : P₁ ⊆ S₁ := fun i hi => mem_symmDiff.mpr (Or.inr (mem_sdiff.mp hi))
  have hP₂_sub : P₂ ⊆ S₂ := fun i hi => mem_symmDiff.mpr (Or.inr (mem_sdiff.mp hi))
  have hM₁_diff : S₁ \ P₁ = x₁ \ z₁ := by
    ext i; simp only [S₁, P₁, mem_sdiff, mem_symmDiff]; tauto
  have hM₂_diff : S₂ \ P₂ = x₂ \ z₂ := by
    ext i; simp only [S₂, P₂, mem_sdiff, mem_symmDiff]; tauto
  have hok1 : binAddOK x₁ (S₁, P₁) := by
    refine ⟨disjoint_left.mpr fun i h1 h2 => (mem_sdiff.mp h2).2 h1, ?_⟩
    rw [hM₁_diff]; exact sdiff_subset
  have hok2 : binAddOK x₂ (S₂, P₂) := by
    refine ⟨disjoint_left.mpr fun i h1 h2 => (mem_sdiff.mp h2).2 h1, ?_⟩
    rw [hM₂_diff]; exact sdiff_subset
  have hbin1 : binAddSet x₁ (S₁, P₁) = z₁ := by
    unfold binAddSet; rw [hM₁_diff]; ext i; simp only [P₁, mem_sdiff, mem_union]; tauto
  have hbin2 : binAddSet x₂ (S₂, P₂) = z₂ := by
    unfold binAddSet; rw [hM₂_diff]; ext i; simp only [P₂, mem_sdiff, mem_union]; tauto
  have hz_eq : z₁ ∪ z₂ = z := by
    ext i; simp only [z₁, z₂, M₂, mem_union, mem_inter, mem_sdiff]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro h; by_cases hi : i ∈ M₁
      · exact Or.inl ⟨h, hi⟩
      · exact Or.inr ⟨h, hzM h, hi⟩
  have hb_eq : b₁ ∪ b₂ = b := by
    ext i; simp only [b₁, b₂, blockE1, blockE2, mem_union, mem_inter, mem_filter, mem_univ, true_and]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro h
      have hbi := hbE h; rw [hE] at hbi
      simp only [blockE, mem_filter, mem_univ, true_and] at hbi
      by_cases hlt : i.val < 3 * m + e₁
      · exact Or.inl ⟨h, hbi, hlt⟩
      · exact Or.inr ⟨h, by omega⟩
  have hdb : Disjoint b₁ b₂ := by
    rw [disjoint_left]; intro i h1 h2
    simp only [b₁, b₂, blockE1, blockE2, mem_inter, mem_filter, mem_univ, true_and] at h1 h2; omega
  have hdz : Disjoint z₁ z₂ := disjoint_sdiff_self_right.mono inter_subset_right inter_subset_right
  have hkeyL : l5LeftKey w rL =
      (∑ i ∈ c, w i) + (u + (∑ i ∈ b₁, w i) + (∑ i ∈ z₂, w i) - ∑ i ∈ M₂, w i) := by
    have hs2 : signedSum w (S₂, P₂) = (∑ i ∈ z₂, w i) - ∑ i ∈ x₂, w i := by
      have h := sum_binAddSet w x₂ (S₂, P₂) hP₂_sub hok2
      rw [hbin2] at h; linarith
    have horient := oriented_key_identity (z := z) w hM₁ hc
    have hx2 : x₂ = (bp.M \ M₁) \ c := by ext i; simp only [x₂, M₂, mem_sdiff, mem_inter]; tauto
    unfold l5LeftKey; dsimp only [rL]
    rw [hs2, hx2]
    linarith
  have hdiff : l5LeftKey w rL - l5RightKey w t rR = classSum w (u, v, z, b) - t := by
    have hs1 : signedSum w (S₁, P₁) = (∑ i ∈ z₁, w i) - ∑ i ∈ x₁, w i := by
      have h := sum_binAddSet w x₁ (S₁, P₁) hP₁_sub hok1
      rw [hbin1] at h; linarith
    have hs2 : signedSum w (S₂, P₂) = (∑ i ∈ z₂, w i) - ∑ i ∈ x₂, w i := by
      have h := sum_binAddSet w x₂ (S₂, P₂) hP₂_sub hok2
      rw [hbin2] at h; linarith
    have hzb : ∑ i ∈ z, w i = (∑ i ∈ z₁, w i) + ∑ i ∈ z₂, w i := by rw [← hz_eq, sum_union hdz]
    have hbb : ∑ i ∈ b, w i = (∑ i ∈ b₁, w i) + ∑ i ∈ b₂, w i := by rw [← hb_eq, sum_union hdb]
    unfold l5LeftKey l5RightKey classSum; dsimp only [rL, rR]
    rw [hs1, hs2, hzb, hbb]; ring
  have hmod_keys : ((l5LeftKey w rL : ℤ) : ZMod P) = ((l5RightKey w t rR : ℤ) : ZMod P) := by
    rw [← sub_eq_zero, ← Int.cast_sub, ZMod.intCast_zmod_eq_zero_iff_dvd, hdiff]
    exact hmod
  have hne_keys : l5LeftKey w rL ≠ l5RightKey w t rR := by intro h; exact hne (by linarith)
  have hhitL : affHit a s (intervalLen P (l5LayerK m k)) ((l5LeftKey w rL : ℤ) : ZMod P) := by
    rw [hkeyL]; exact hhit
  have hhitR : affHit a s (intervalLen P (l5LayerK m k)) ((l5RightKey w t rR : ℤ) : ZMod P) := by
    rw [← hmod_keys]; exact hhitL
  rw [l5TrialFound, mem_image]
  refine ⟨(rL, rR), ?_, ?_⟩
  · rw [mem_filter]
    refine ⟨?_, hok1, hok2⟩
    rw [l5CollPairs, mem_filter]
    refine ⟨mem_product.mpr ⟨?_, ?_⟩, hne_keys, hmod_keys⟩
    · rw [l5RetLeft, mem_filter]
      refine ⟨?_, hhitL⟩
      rw [l5LeftRecs, mem_product, mem_product, mem_product, mem_powerset, mem_powerset]
      refine ⟨hu, inter_subset_right, inter_subset_right, ?_⟩
      simp only [signedVecs, mem_map, mem_sigma, mem_powersetCard, mem_powerset]
      exact ⟨⟨S₂, P₂⟩, ⟨⟨hS₂_sub, hS₂_card⟩, hP₂_sub⟩, rfl⟩
    · rw [l5RetRight, mem_filter]
      refine ⟨?_, hhitR⟩
      rw [l5RightRecs, mem_product, mem_product, mem_product, mem_powerset, mem_powerset]
      refine ⟨hv, inter_subset_right, sdiff_subset, ?_⟩
      simp only [signedVecs, mem_map, mem_sigma, mem_powersetCard, mem_powerset]
      exact ⟨⟨S₁, P₁⟩, ⟨⟨hS₁_sub, hS₁_card⟩, hP₁_sub⟩, rfl⟩
  · dsimp only [rL, rR]; rw [hbin1, hbin2, hz_eq, hb_eq]

end SS.Fast.Liu5

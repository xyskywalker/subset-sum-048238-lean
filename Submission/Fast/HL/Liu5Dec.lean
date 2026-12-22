import Submission.Fast.HL.Liu5Stage
import Submission.Fast.HL.Dec

/-!
# Liu §5 Word-RAM Factored Checksum Verdict (`HL/Liu5Dec.lean`)

Implements and verifies the carry-free alias-class checksum decision rule `l5DecC aPhi`:
1. Pure fixed-point parameters `l5DecF n := 11 * n / 10 + 20`, `l5DecL n := n + 20`.
2. Pure factored evaluator `l5DecR` matching `Liu5.L5DecSpec` unconditionally for ALL `n : ℕ`.
3. `cmulWideC_den`: general-bound execution theorem for `Fix.cmulC` (arbitrary `Ma, Mb` with
   `2 * Ma * Mb < 2^(E.w - 2)`).
4. `l5ZrC` & `l5ZrC_den`: cancels `2^G` (`G ≤ n + F`), evaluating `zR F (scl n P * toC G A)` as
   `A.i * 2^(n + F - G) / P` with zero word-size overflow (`|A.i| * 2^(n + F - G) < 2^(E.w - 2)`).
5. `l5BuildPhiC`: builds `aL5PhiARe/Im[0..NA)` and `aL5PhiBRe/Im[0..NB)` in `O(n * 2^m)` steps via
   binary search `bsC` into the strictly sorted dictionaries `aL5SumA`, `aL5SumB` and `eeC`.
6. `l5SumClassesC`: deduplicates `aL5Fnd[0..l5Fnd)` into `aL5FndDD[0..oL)` via `sortDD` and
   accumulates `(dR1, dR2) = ∑_{cl ∈ A} cmulF F (cmulF F Φ_A[u] Φ_B[v]) (eeA (φ(z)+φ(b)))` in
   `O(cap * (n + log cap))` steps.
7. `l5DecC` & `l5DecC_den`: composes `tabC aL5Re aL5Im`, both `l5BuildPhiC`, `l5ZrC`,
   `l5SumClassesC`, and `Dec.dcFinC` to write `dO = if l5DecR ... then 1 else 0`, leaving all
   persistent Liu §5 registers/arrays and `chkM`'s trig arrays untouched.
-/

open Finset Complex SS.Fast SS.Fast.Det SS.Fast.Checksum SS.Fast.Liu5

namespace SS.Fast.Impl.HL

-- Dedicated trig table arrays for `l5DecC` (completely disjoint from `chkM`'s `tgA.aRe/aIm`).
scoped notation "aL5Re" => (126 : ℕ)
scoped notation "aL5Im" => (127 : ℕ)

/-! ## 1. Pure Factored Decision Rule `l5DecR` & Unconditional `L5DecSpec` -/

/-- Fixed-point fractional bit precision for `l5DecC`. -/
def l5DecF (n : ℕ) : ℕ := 11 * n / 10 + 20

/-- Trigonometric table bit precision for `l5DecC`. -/
def l5DecL (n : ℕ) : ℕ := n + 20

/-- Factored fixed-point weight table entry `Φ_A(u)` for block `bp.A`. -/
def l5PhiAR (n P : ℕ) [NeZero P] (c : Fin n → ℤ) (φ : Fin n → ZMod P) (bp : BlockPart n) (u : ℤ) : ℤ × ℤ :=
  ∑ I ∈ bp.A.powerset.filter (fun I => ∑ i ∈ I, c i = u),
    eeA (l5DecF n) (l5DecL n) P (∑ i ∈ I, φ i).val

/-- Factored fixed-point weight table entry `Φ_B(v)` for block `bp.B`. -/
def l5PhiBR (n P : ℕ) [NeZero P] (c : Fin n → ℤ) (φ : Fin n → ZMod P) (bp : BlockPart n) (v : ℤ) : ℤ × ℤ :=
  ∑ J ∈ bp.B.powerset.filter (fun J => ∑ j ∈ J, c j = v),
    eeA (l5DecF n) (l5DecL n) P (∑ j ∈ J, φ j).val

/-- Single alias-class fixed-point contribution `cmulF (cmulF Φ_A(u) Φ_B(v)) (eeA (φ(z) + φ(b)))`. -/
def l5ClassTermR (n P : ℕ) [NeZero P] (c : Fin n → ℤ) (φ : Fin n → ZMod P) (bp : BlockPart n)
    (cl : AliasCl n) : ℤ × ℤ :=
  let F := l5DecF n
  let L := l5DecL n
  cmulF F (cmulF F (l5PhiAR n P c φ bp cl.1) (l5PhiBR n P c φ bp cl.2.1))
    (eeA F L P ((∑ i ∈ cl.2.2.1, φ i) + (∑ i ∈ cl.2.2.2, φ i)).val)

/-- Sum of `l5ClassTermR` over a finite set `A : Finset (AliasCl n)`. -/
def l5SumR (n P : ℕ) [NeZero P] (c : Fin n → ℤ) (φ : Fin n → ZMod P) (bp : BlockPart n)
    (A : Finset (AliasCl n)) : ℤ × ℤ :=
  ∑ cl ∈ A, l5ClassTermR n P c φ bp cl

/-- Structural validity of an alias class with respect to `c` and `bp`. -/
def l5ValidCl {n : ℕ} (c : Fin n → ℤ) (bp : BlockPart n) (cl : AliasCl n) : Prop :=
  cl.1 ∈ sumSet c bp.A ∧ cl.2.1 ∈ sumSet c bp.B ∧ cl.2.2.1 ⊆ bp.M ∧ cl.2.2.2 ⊆ bp.E

/-- Pure factored decision rule satisfying `L5DecSpec` unconditionally for ALL `n : ℕ`. -/
noncomputable def l5DecR (n P : ℕ) [NeZero P] (c : Fin n → ℤ) (bp : BlockPart n)
    (φ : Fin n → ZMod P) (z : ℂ) (A : Finset (AliasCl n)) : Bool :=
  letI := Classical.propDecidable (∀ cl ∈ A, l5ValidCl c bp cl)
  letI := Classical.propDecidable (1 / 2 ≤ ‖z - ∑ cl ∈ A, aliasClassCWeight c φ bp cl‖)
  if ∀ cl ∈ A, l5ValidCl c bp cl then
    bigT (l5DecF n) (zR (l5DecF n) z - l5SumR n P c φ bp A)
  else
    decide (1 / 2 ≤ ‖z - ∑ cl ∈ A, aliasClassCWeight c φ bp cl‖)

theorem l5DecF_ge_20 (n : ℕ) : 20 ≤ l5DecF n := by unfold l5DecF; omega

theorem l5DecL_le_F (n : ℕ) : l5DecL n ≤ l5DecF n := by unfold l5DecL l5DecF; omega

theorem l5_30L_le_2F (n : ℕ) : 30 * l5DecL n ≤ 2 ^ l5DecF n := by
  have h1 : n + 1 ≤ 2 ^ n := Nat.lt_two_pow_self
  have h2 : 2 ^ (n + 20) ≤ 2 ^ l5DecF n := Nat.pow_le_pow_right (by decide) (by unfold l5DecF; omega)
  have h3 : 2 ^ (n + 20) = 1048576 * 2 ^ n := by rw [pow_add]; ring
  have h4 : 30 * (n + 20) ≤ 1048576 * (n + 1) := by omega
  have h5 : 1048576 * (n + 1) ≤ 1048576 * 2 ^ n := Nat.mul_le_mul_left _ h1
  unfold l5DecL; omega

theorem l5_n_add_20_le_30_pow (n : ℕ) : n + 20 ≤ 30 * 2 ^ (n / 10) := by
  have h1 : n / 10 + 1 ≤ 2 ^ (n / 10) := Nat.lt_two_pow_self
  have h2 : n ≤ 10 * (n / 10) + 9 := by omega
  omega

theorem l5_eps_bound (n : ℕ) :
    (30 * (l5DecL n : ℝ) / (2 : ℝ) ^ l5DecF n + 7 / (2 : ℝ) ^ l5DecL n) ≤
      1 / (1000 * (2 : ℝ) ^ n) := by
  have hF_ge : n + n / 10 + 20 ≤ l5DecF n := by unfold l5DecF; omega
  have h2F : (2 : ℝ) ^ (n + n / 10 + 20) ≤ (2 : ℝ) ^ l5DecF n :=
    pow_le_pow_right₀ (by norm_num) hF_ge
  have h2F_eq : (2 : ℝ) ^ (n + n / 10 + 20) = 1048576 * (2 : ℝ) ^ n * (2 : ℝ) ^ (n / 10) := by
    rw [pow_add, pow_add]; norm_num; ring
  have h2L_eq : (2 : ℝ) ^ l5DecL n = 1048576 * (2 : ℝ) ^ n := by
    unfold l5DecL; rw [pow_add]; norm_num; ring
  have hL_le : (l5DecL n : ℝ) ≤ 30 * (2 : ℝ) ^ (n / 10) := by
    unfold l5DecL; exact_mod_cast l5_n_add_20_le_30_pow n
  have h1 : 30 * (l5DecL n : ℝ) / (2 : ℝ) ^ l5DecF n ≤ 900 / (1048576 * (2 : ℝ) ^ n) := by
    calc 30 * (l5DecL n : ℝ) / (2 : ℝ) ^ l5DecF n
        ≤ 30 * (30 * (2 : ℝ) ^ (n / 10)) / (1048576 * (2 : ℝ) ^ n * (2 : ℝ) ^ (n / 10)) := by
          apply div_le_div₀ (by positivity) (by linarith) (by positivity) (h2F_eq ▸ h2F)
      _ = 900 / (1048576 * (2 : ℝ) ^ n) := by
          have hp : (2 : ℝ) ^ (n / 10) ≠ 0 := by positivity
          field_simp; ring
  have h2 : 7 / (2 : ℝ) ^ l5DecL n = 7 / (1048576 * (2 : ℝ) ^ n) := by rw [h2L_eq]
  rw [h2]
  have h3 : (900 : ℝ) / (1048576 * (2 : ℝ) ^ n) + 7 / (1048576 * (2 : ℝ) ^ n) =
      907 / (1048576 * (2 : ℝ) ^ n) := by ring
  have h4 : (907 : ℝ) / (1048576 * (2 : ℝ) ^ n) ≤ 1 / (1000 * (2 : ℝ) ^ n) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hp : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    nlinarith
  linarith

theorem eeA_coord_le {F L P x : ℕ} (hF : 8 ≤ F) (hL : 30 * L ≤ 2 ^ F) (hP : 0 < P)
    (heps : 30 * (L : ℝ) / (2 : ℝ) ^ F + 7 / (2 : ℝ) ^ L ≤ 1) :
    |(eeA F L P x).1| ≤ 2 ^ (F + 1) ∧ |(eeA F L P x).2| ≤ 2 ^ (F + 1) := by
  have herr := eeA_err F L P x hF hL hP
  have hcis : ‖cis1 ((x : ℝ) / P)‖ = 1 := by
    unfold cis1
    rw [show (2 : ℂ) * Real.pi * Complex.I * (((x : ℝ) / P : ℝ) : ℂ) = ↑(2 * Real.pi * ((x : ℝ) / P)) * Complex.I by
      push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I _
  have hnorm : ‖toC F (eeA F L P x)‖ ≤ 2 := by
    have h1 := norm_sub_norm_le (toC F (eeA F L P x)) (cis1 ((x : ℝ) / P))
    linarith
  have hre : |(toC F (eeA F L P x)).re| ≤ 2 := (Complex.abs_re_le_norm _).trans hnorm
  have him : |(toC F (eeA F L P x)).im| ≤ 2 := (Complex.abs_im_le_norm _).trans hnorm
  have hpos : (0 : ℝ) < (2 : ℝ) ^ F := by positivity
  simp only [toC] at hre him
  rw [abs_div, abs_of_pos hpos, div_le_iff₀ hpos] at hre him
  have hpow : (2 : ℝ) * (2 : ℝ) ^ F = ((2 ^ (F + 1) : ℤ) : ℝ) := by push_cast; rw [pow_succ']
  rw [hpow] at hre him
  exact ⟨by exact_mod_cast hre, by exact_mod_cast him⟩

theorem l5_eeA_coord_le (n P x : ℕ) [NeZero P] :
    |(eeA (l5DecF n) (l5DecL n) P x).1| ≤ 2 ^ (l5DecF n + 1) ∧
    |(eeA (l5DecF n) (l5DecL n) P x).2| ≤ 2 ^ (l5DecF n + 1) := by
  apply eeA_coord_le (by have := l5DecF_ge_20 n; omega) (l5_30L_le_2F n) (Nat.pos_of_ne_zero (NeZero.ne P))
  refine (l5_eps_bound n).trans ?_
  have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num)
  rw [div_le_one (by positivity)]; linarith

theorem l5_sum_pair_abs_le {ι : Type*} (s : Finset ι) (f : ι → ℤ × ℤ) (B : ℤ)
    (hf : ∀ i ∈ s, |(f i).1| ≤ B ∧ |(f i).2| ≤ B) :
    |(∑ i ∈ s, f i).1| ≤ s.card * B ∧ |(∑ i ∈ s, f i).2| ≤ s.card * B := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [sum_insert ha, card_insert_of_notMem ha]
    have haB := hf a (mem_insert_self a s)
    obtain ⟨h1, h2⟩ := ih (fun i hi => hf i (mem_insert_of_mem hi))
    push_cast
    exact ⟨(abs_add_le _ _).trans (by linarith [haB.1]), (abs_add_le _ _).trans (by linarith [haB.2])⟩

theorem l5_int_ediv_abs_le {z K d : ℤ} (hd : 0 < d) (hz : |z| ≤ K * d) : |z / d| ≤ K := by
  rw [abs_le] at hz ⊢
  constructor
  · have h1 : (-K * d) / d ≤ z / d := Int.ediv_le_ediv hd (by linarith)
    rw [Int.mul_ediv_cancel _ (ne_of_gt hd)] at h1; exact h1
  · have h2 : z / d ≤ (K * d) / d := Int.ediv_le_ediv hd hz.2
    rw [Int.mul_ediv_cancel _ (ne_of_gt hd)] at h2; exact h2

theorem l5_blockPart_card_sum {n : ℕ} (bp : BlockPart n) :
    bp.A.card + bp.B.card + bp.M.card + bp.E.card = n := by
  have dAB : Disjoint bp.A bp.B := bp.disj_AB
  have hdM : Disjoint (bp.A ∪ bp.B) bp.M := disjoint_union_left.mpr ⟨bp.disj_AM, bp.disj_BM⟩
  have dE : Disjoint ((bp.A ∪ bp.B) ∪ bp.M) bp.E :=
    disjoint_union_left.mpr ⟨disjoint_union_left.mpr ⟨bp.disj_AE, bp.disj_BE⟩, bp.disj_ME⟩
  have h1 : ((bp.A ∪ bp.B) ∪ bp.M ∪ bp.E).card = n := by
    rw [bp.cover, card_univ, Fintype.card_fin]
  rw [card_union_of_disjoint dE, card_union_of_disjoint hdM, card_union_of_disjoint dAB] at h1
  exact h1

private theorem l5_sum_filter_card {α : Type*} [DecidableEq α] (S : Finset α) (f : α → ℤ) :
    ∑ u ∈ S.image f, (S.filter (fun x => f x = u)).card = S.card := by
  have h := Finset.card_eq_sum_card_fiberwise (f := f) (s := S) (t := S.image f) (fun x hx => mem_image_of_mem f hx)
  exact h.symm

private theorem l5_valid_mult_sum_le {n : ℕ} (c : Fin n → ℤ) (bp : BlockPart n)
    (A : Finset (AliasCl n)) (hA : ∀ cl ∈ A, l5ValidCl c bp cl) :
    A.card ≤ ∑ cl ∈ A,
      (bp.A.powerset.filter (fun I => ∑ i ∈ I, c i = cl.1)).card *
      (bp.B.powerset.filter (fun J => ∑ j ∈ J, c j = cl.2.1)).card ∧
    ∑ cl ∈ A,
      (bp.A.powerset.filter (fun I => ∑ i ∈ I, c i = cl.1)).card *
      (bp.B.powerset.filter (fun J => ∑ j ∈ J, c j = cl.2.1)).card ≤ 2 ^ n := by
  set cA : ℤ → ℕ := fun u => (bp.A.powerset.filter (fun I => ∑ i ∈ I, c i = u)).card
  set cB : ℤ → ℕ := fun v => (bp.B.powerset.filter (fun J => ∑ j ∈ J, c j = v)).card
  constructor
  · rw [Finset.card_eq_sum_ones]
    refine Finset.sum_le_sum fun cl hcl => ?_
    obtain ⟨hu, hv, _, _⟩ := hA cl hcl
    obtain ⟨I, hI, hIu⟩ := mem_sumSet.mp hu
    obtain ⟨J, hJ, hJv⟩ := mem_sumSet.mp hv
    have h1 : 1 ≤ cA cl.1 := Finset.card_pos.mpr ⟨I, mem_filter.mpr ⟨mem_powerset.mpr hI, hIu⟩⟩
    have h2 : 1 ≤ cB cl.2.1 := Finset.card_pos.mpr ⟨J, mem_filter.mpr ⟨mem_powerset.mpr hJ, hJv⟩⟩
    exact Nat.mul_pos h1 h2
  · set dom : Finset (AliasCl n) := sumSet c bp.A ×ˢ (sumSet c bp.B ×ˢ (bp.M.powerset ×ˢ bp.E.powerset))
    have hsub : A ⊆ dom := by
      intro cl hcl
      obtain ⟨hu, hv, hz, hb⟩ := hA cl hcl
      exact mem_product.mpr ⟨hu, mem_product.mpr ⟨hv, mem_product.mpr ⟨mem_powerset.mpr hz, mem_powerset.mpr hb⟩⟩⟩
    calc ∑ cl ∈ A, cA cl.1 * cB cl.2.1
        ≤ ∑ cl ∈ dom, cA cl.1 * cB cl.2.1 := Finset.sum_le_sum_of_subset hsub
      _ = ∑ u ∈ sumSet c bp.A, ∑ v ∈ sumSet c bp.B, ∑ _z ∈ bp.M.powerset, ∑ _b ∈ bp.E.powerset, cA u * cB v := by
          simp only [dom, sum_product]
      _ = (∑ u ∈ sumSet c bp.A, cA u) * (∑ v ∈ sumSet c bp.B, cB v) * 2 ^ bp.M.card * 2 ^ bp.E.card := by
          simp only [sum_const, card_powerset, smul_eq_mul, ← mul_sum, ← sum_mul]
          ring
      _ = 2 ^ bp.A.card * 2 ^ bp.B.card * 2 ^ bp.M.card * 2 ^ bp.E.card := by
          have h1 : ∑ u ∈ sumSet c bp.A, cA u = 2 ^ bp.A.card := by
            simpa [sumSet, cA, card_powerset] using l5_sum_filter_card bp.A.powerset (fun I => ∑ i ∈ I, c i)
          have h2 : ∑ v ∈ sumSet c bp.B, cB v = 2 ^ bp.B.card := by
            simpa [sumSet, cB, card_powerset] using l5_sum_filter_card bp.B.powerset (fun J => ∑ j ∈ J, c j)
          rw [h1, h2]
      _ = 2 ^ n := by
          rw [← pow_add, ← pow_add, ← pow_add, l5_blockPart_card_sum bp]

private theorem l5_classTerm_err (n P : ℕ) [NeZero P] (c : Fin n → ℤ) (φ : Fin n → ZMod P)
    (bp : BlockPart n) (cl : AliasCl n) :
    let F := l5DecF n
    let L := l5DecL n
    let ε : ℝ := 30 * (L : ℝ) / (2 : ℝ) ^ F + 7 / (2 : ℝ) ^ L
    let cA := (bp.A.powerset.filter (fun I => ∑ i ∈ I, c i = cl.1)).card
    let cB := (bp.B.powerset.filter (fun J => ∑ j ∈ J, c j = cl.2.1)).card
    ‖toC F (l5ClassTermR n P c φ bp cl) - aliasClassCWeight c φ bp cl‖ ≤
      6 / (2 : ℝ) ^ F + 7 * (cA * cB : ℝ) * ε := by
  intro F L ε cA cB
  have hF8 : 8 ≤ F := by have := l5DecF_ge_20 n; omega
  have h30L : 30 * L ≤ 2 ^ F := l5_30L_le_2F n
  have hP0 : 0 < P := Nat.pos_of_ne_zero (NeZero.ne P)
  have hε0 : 0 ≤ ε :=
    add_nonneg (div_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) (pow_nonneg (by norm_num) _))
      (div_nonneg (by norm_num) (pow_nonneg (by norm_num) _))
  have hε1 : ε ≤ 1 := by
    refine (l5_eps_bound n).trans ?_
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num)
    rw [div_le_one (mul_pos (by norm_num) (pow_pos (by norm_num) _))]; linarith
  set PA : ℂ := ∑ I ∈ bp.A.powerset.filter (fun I => ∑ i ∈ I, c i = cl.1), ee (∑ i ∈ I, φ i)
  set PB : ℂ := ∑ J ∈ bp.B.powerset.filter (fun J => ∑ j ∈ J, c j = cl.2.1), ee (∑ j ∈ J, φ j)
  set Ezb : ℂ := ee ((∑ i ∈ cl.2.2.1, φ i) + (∑ i ∈ cl.2.2.2, φ i))
  set pA := l5PhiAR n P c φ bp cl.1
  set phiB := l5PhiBR n P c φ bp cl.2.1
  set eZ := eeA F L P ((∑ i ∈ cl.2.2.1, φ i) + (∑ i ∈ cl.2.2.2, φ i)).val
  have hPA_norm : ‖PA‖ ≤ cA := by
    calc ‖PA‖ ≤ ∑ I ∈ bp.A.powerset.filter (fun I => ∑ i ∈ I, c i = cl.1), ‖ee (∑ i ∈ I, φ i)‖ := norm_sum_le _ _
      _ = cA := by simp [ee_norm, cA]
  have hPB_norm : ‖PB‖ ≤ cB := by
    calc ‖PB‖ ≤ ∑ J ∈ bp.B.powerset.filter (fun J => ∑ j ∈ J, c j = cl.2.1), ‖ee (∑ j ∈ J, φ j)‖ := norm_sum_le _ _
      _ = cB := by simp [ee_norm, cB]
  have hEzb_norm : ‖Ezb‖ = 1 := ee_norm _
  have hpA_err : ‖toC F pA - PA‖ ≤ cA * ε := by
    simp only [pA, l5PhiAR, PA]; rw [toC_sum, ← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans ?_
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun I _ => ?_
    rw [ee_eq_cis1]; exact eeA_err F L P _ hF8 h30L hP0
  have hpB_err : ‖toC F phiB - PB‖ ≤ cB * ε := by
    simp only [phiB, l5PhiBR, PB]; rw [toC_sum, ← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans ?_
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun J _ => ?_
    rw [ee_eq_cis1]; exact eeA_err F L P _ hF8 h30L hP0
  have heZ_err : ‖toC F eZ - Ezb‖ ≤ ε := by
    simp only [eZ, Ezb]; rw [ee_eq_cis1]; exact eeA_err F L P _ hF8 h30L hP0
  have hpB_norm : ‖toC F phiB‖ ≤ 2 * (cB : ℝ) := by
    have h1 : ‖toC F phiB‖ ≤ ‖toC F phiB - PB‖ + ‖PB‖ := by
      have := norm_add_le (toC F phiB - PB) PB; rwa [sub_add_cancel] at this
    have h2 : (cB : ℝ) * ε ≤ cB := mul_le_of_le_one_right (Nat.cast_nonneg _) hε1
    linarith
  have heZ_norm : ‖toC F eZ‖ ≤ 2 := by
    have h1 : ‖toC F eZ‖ ≤ ‖toC F eZ - Ezb‖ + ‖Ezb‖ := by
      have := norm_add_le (toC F eZ - Ezb) Ezb; rwa [sub_add_cancel] at this
    linarith
  set pAB := cmulF F pA phiB
  have hpAB_err : ‖toC F pAB - PA * PB‖ ≤ 2 / (2 : ℝ) ^ F + 3 * (cA * cB : ℝ) * ε := by
    have hsplit : toC F pAB - PA * PB =
        (toC F pAB - toC F pA * toC F phiB) + (toC F pA - PA) * toC F phiB + PA * (toC F phiB - PB) := by ring
    rw [hsplit]
    have h1 := (norm_add_le ((toC F pAB - toC F pA * toC F phiB) + (toC F pA - PA) * toC F phiB)
      (PA * (toC F phiB - PB))).trans (add_le_add (norm_add_le (toC F pAB - toC F pA * toC F phiB)
      ((toC F pA - PA) * toC F phiB)) le_rfl)
    rw [norm_mul, norm_mul] at h1
    have h2 := cmulF_err F pA phiB
    have h3 : ‖toC F pA - PA‖ * ‖toC F phiB‖ ≤ (cA * ε) * (2 * cB) :=
      mul_le_mul hpA_err hpB_norm (norm_nonneg _) (mul_nonneg (Nat.cast_nonneg _) hε0)
    have h4 : ‖PA‖ * ‖toC F phiB - PB‖ ≤ cA * (cB * ε) :=
      mul_le_mul hPA_norm hpB_err (norm_nonneg _) (Nat.cast_nonneg _)
    linarith
  have hsplit2 : toC F (l5ClassTermR n P c φ bp cl) - aliasClassCWeight c φ bp cl =
      (toC F (cmulF F pAB eZ) - toC F pAB * toC F eZ) + (toC F pAB - PA * PB) * toC F eZ +
        (PA * PB) * (toC F eZ - Ezb) := by
    unfold l5ClassTermR aliasClassCWeight; ring
  rw [hsplit2]
  have h1 := (norm_add_le ((toC F (cmulF F pAB eZ) - toC F pAB * toC F eZ) + (toC F pAB - PA * PB) * toC F eZ)
    ((PA * PB) * (toC F eZ - Ezb))).trans (add_le_add (norm_add_le (toC F (cmulF F pAB eZ) - toC F pAB * toC F eZ)
    ((toC F pAB - PA * PB) * toC F eZ)) le_rfl)
  rw [norm_mul, norm_mul, norm_mul] at h1
  have h2 := cmulF_err F pAB eZ
  have h3 : ‖toC F pAB - PA * PB‖ * ‖toC F eZ‖ ≤ (2 / (2 : ℝ) ^ F + 3 * (cA * cB : ℝ) * ε) * 2 :=
    mul_le_mul hpAB_err heZ_norm (norm_nonneg _)
      (add_nonneg (div_nonneg (by norm_num) (pow_nonneg (by norm_num) _))
        (mul_nonneg (mul_nonneg (by norm_num) (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))) hε0))
  have h4 : ‖PA‖ * ‖PB‖ * ‖toC F eZ - Ezb‖ ≤ (cA * cB : ℝ) * ε :=
    mul_le_mul (mul_le_mul hPA_norm hPB_norm (norm_nonneg _) (Nat.cast_nonneg _)) heZ_err
      (norm_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
  calc ‖(toC F (cmulF F pAB eZ) - toC F pAB * toC F eZ) + (toC F pAB - PA * PB) * toC F eZ +
          (PA * PB) * (toC F eZ - Ezb)‖
      ≤ ‖toC F (cmulF F pAB eZ) - toC F pAB * toC F eZ‖ + ‖toC F pAB - PA * PB‖ * ‖toC F eZ‖ +
          ‖PA‖ * ‖PB‖ * ‖toC F eZ - Ezb‖ := h1
    _ ≤ 2 / (2 : ℝ) ^ F + (2 / (2 : ℝ) ^ F + 3 * (cA * cB : ℝ) * ε) * 2 + (cA * cB : ℝ) * ε :=
        add_le_add (add_le_add h2 h3) h4
    _ = 6 / (2 : ℝ) ^ F + 7 * (cA * cB : ℝ) * ε := by ring

/-- Unconditional decision specification `L5DecSpec` for `l5DecR` across ALL `n : ℕ`. -/
theorem l5DecR_spec (n P : ℕ) [NeZero P] (c : Fin n → ℤ) (bp : BlockPart n) :
    L5DecSpec c bp (l5DecR n P c bp) := by
  intro φ z A
  unfold l5DecR
  split_ifs with hvalid
  · set F := l5DecF n
    set L := l5DecL n
    set ε : ℝ := 30 * (L : ℝ) / (2 : ℝ) ^ F + 7 / (2 : ℝ) ^ L
    set S := ∑ cl ∈ A, aliasClassCWeight c φ bp cl
    set D := zR F z - l5SumR n P c φ bp A
    obtain ⟨hCard_le, hMult_le⟩ := l5_valid_mult_sum_le c bp A hvalid
    have hsum_err : ‖toC F (l5SumR n P c φ bp A) - S‖ ≤ (2 : ℝ) ^ n * (6 / (2 : ℝ) ^ F + 7 * ε) := by
      simp only [l5SumR, S]; rw [toC_sum, ← Finset.sum_sub_distrib]
      refine (norm_sum_le _ _).trans ?_
      calc ∑ cl ∈ A, ‖toC F (l5ClassTermR n P c φ bp cl) - aliasClassCWeight c φ bp cl‖
          ≤ ∑ cl ∈ A, (6 / (2 : ℝ) ^ F + 7 *
              ((bp.A.powerset.filter (fun I => ∑ i ∈ I, c i = cl.1)).card *
               (bp.B.powerset.filter (fun J => ∑ j ∈ J, c j = cl.2.1)).card : ℝ) * ε) :=
            Finset.sum_le_sum fun cl _ => l5_classTerm_err n P c φ bp cl
        _ = (A.card : ℝ) * (6 / (2 : ℝ) ^ F) + 7 *
              ((∑ cl ∈ A, (bp.A.powerset.filter (fun I => ∑ i ∈ I, c i = cl.1)).card *
                (bp.B.powerset.filter (fun J => ∑ j ∈ J, c j = cl.2.1)).card : ℕ) : ℝ) * ε := by
            rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.sum_mul, ← Finset.mul_sum]
            push_cast; ring
        _ ≤ (2 : ℝ) ^ n * (6 / (2 : ℝ) ^ F) + 7 * (2 : ℝ) ^ n * ε := by
            have hA2 : (A.card : ℝ) ≤ (2 : ℝ) ^ n := by exact_mod_cast hCard_le.trans hMult_le
            have hM2 : ((∑ cl ∈ A, (bp.A.powerset.filter (fun I => ∑ i ∈ I, c i = cl.1)).card *
                (bp.B.powerset.filter (fun J => ∑ j ∈ J, c j = cl.2.1)).card : ℕ) : ℝ) ≤ (2 : ℝ) ^ n := by
              exact_mod_cast hMult_le
            have h1 := mul_le_mul_of_nonneg_right hA2 (by positivity : (0 : ℝ) ≤ 6 / (2 : ℝ) ^ F)
            have h2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hM2 (by norm_num : (0 : ℝ) ≤ 7))
              (by positivity : (0 : ℝ) ≤ ε)
            linarith
        _ = (2 : ℝ) ^ n * (6 / (2 : ℝ) ^ F + 7 * ε) := by ring
    have h2F_ge : (1048576 : ℝ) * (2 : ℝ) ^ n ≤ (2 : ℝ) ^ F := by
      have h1 : n + 20 ≤ F := by unfold F l5DecF; omega
      have h2 : (2 : ℝ) ^ (n + 20) ≤ (2 : ℝ) ^ F := pow_le_pow_right₀ (by norm_num) h1
      rw [pow_add] at h2; linarith [show (2 : ℝ) ^ 20 = 1048576 by norm_num]
    have h2F_1 : (1048576 : ℝ) ≤ (2 : ℝ) ^ F := by
      have : (1 : ℝ) ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num); nlinarith
    have h_small : 2 / (2 : ℝ) ^ F + (2 : ℝ) ^ n * (6 / (2 : ℝ) ^ F + 7 * ε) ≤ 1 / 5 := by
      have ha : 2 / (2 : ℝ) ^ F ≤ 2 / 1048576 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) h2F_1
      have hb : (2 : ℝ) ^ n * (6 / (2 : ℝ) ^ F) ≤ 6 / 1048576 := by
        rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
      have hc : (2 : ℝ) ^ n * (7 * ε) ≤ 7 / 1000 := by
        have he := l5_eps_bound n
        have h1 : (2 : ℝ) ^ n * (7 * ε) ≤ (2 : ℝ) ^ n * (7 * (1 / (1000 * (2 : ℝ) ^ n))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left he (by norm_num)) (by positivity)
        have h2 : (2 : ℝ) ^ n * (7 * (1 / (1000 * (2 : ℝ) ^ n))) = 7 / 1000 := by
          have hp : (2 : ℝ) ^ n ≠ 0 := by positivity
          field_simp
        linarith
      linarith
    have herr : ‖toC F D - (z - S)‖ ≤ 1 / 5 := by
      have e : toC F D - (z - S) = (toC F (zR F z) - z) - (toC F (l5SumR n P c φ bp A) - S) := by
        simp only [D, toC_sub]; ring
      rw [e]
      refine (norm_sub_le _ _).trans ?_
      have := zR_err F z
      linarith
    have key : bigT F D = true ↔ 1 / 4 ≤ ‖toC F D‖ ^ 2 := by
      rw [toC_norm_sq, le_div_iff₀ (by positivity)]
      simp only [bigT, decide_eq_true_iff]
      constructor
      · intro h
        have : ((2 : ℤ) ^ (2 * F) : ℝ) ≤ ((4 * (D.1 ^ 2 + D.2 ^ 2) : ℤ) : ℝ) := by exact_mod_cast h
        push_cast at this; linarith
      · intro h
        have : ((2 : ℤ) ^ (2 * F) : ℝ) ≤ ((4 * (D.1 ^ 2 + D.2 ^ 2) : ℤ) : ℝ) := by push_cast; linarith
        exact_mod_cast this
    have tri := norm_sub_norm_le (toC F D) (z - S)
    have tri2 := norm_sub_norm_le (z - S) (toC F D)
    rw [norm_sub_rev (z - S)] at tri2
    constructor
    · intro h
      rw [key]
      have : 1 / 2 ≤ ‖toC F D‖ := by linarith
      nlinarith
    · intro h; by_contra hb; rw [Bool.not_eq_false, key] at hb
      have h0 : 0 ≤ ‖toC F D‖ := norm_nonneg _
      have : ‖toC F D‖ < 1 / 2 := by linarith
      nlinarith
  · constructor
    · intro h; simp only [decide_eq_true_eq]; linarith
    · intro h; simp only [decide_eq_false_iff_not]; linarith

/-! ## 2. General-Bounds Spec for `cmulC` & `2^G`-Cancelling `l5ZrC` -/

theorem cmulWideC_den {E : Env} (σ : St) (u1 u2 v1 v2 m1 m2 F : ℕ) (a b : ℤ × ℤ) (Ma Mb : ℤ)
    (hww : 2 ≤ E.w) (hQ : 2 ^ F < 2 ^ (E.w - 2)) (hrQ : σ.reg fQ = 2 ^ F) (hrH : σ.reg fH = 2 ^ (E.w - 1))
    (r1 : σ.reg u1 = zenc E.w a.1) (r2 : σ.reg u2 = zenc E.w a.2)
    (r3 : σ.reg v1 = zenc E.w b.1) (r4 : σ.reg v2 = zenc E.w b.2)
    (ha1 : |a.1| ≤ Ma) (ha2 : |a.2| ≤ Ma) (hb1 : |b.1| ≤ Mb) (hb2 : |b.2| ≤ Mb)
    (hProd : 2 * (Ma * Mb) < 2 ^ (E.w - 2))
    (d12 : u1 ≠ u2) (dm : m1 ≠ m2) (d1m2 : u1 ≠ m2) (d1Q : u1 ≠ fQ) (d1H : u1 ≠ fH) (dm2Q : m2 ≠ fQ)
    (dm2H : m2 ≠ fH) (dm1Q : m1 ≠ fQ) (dm1H : m1 ≠ fH) (dm1 : m1 ≠ u1 ∧ m1 ≠ u2 ∧ m1 ≠ v1 ∧ m1 ≠ v2)
    (dm2' : m2 ≠ u1 ∧ m2 ≠ u2 ∧ m2 ≠ v1 ∧ m2 ≠ v2) (d2Q : u2 ≠ fQ) (d2H : u2 ≠ fH) :
    ∃ c, den E (cmulC u1 u2 v1 v2 m1 m2) σ =
      (.ok ((((σ.set m1 (zenc E.w (a.1 * b.1 - a.2 * b.2))).set m2 (zenc E.w (a.1 * b.2 + a.2 * b.1))).set u1
        (zenc E.w (cmulF F a b).1)).set u2 (zenc E.w (cmulF F a b).2)), c) ∧ c ≤ 60 := by
  have hab : ∀ x y z w : ℤ, |x| ≤ Ma → |y| ≤ Mb → |z| ≤ Ma → |w| ≤ Mb →
      |x * y - z * w| ≤ 2 * (Ma * Mb) ∧ |x * y + z * w| ≤ 2 * (Ma * Mb) := by
    intro x y z w hx hy hz hw
    have hxy : |x * y| ≤ Ma * Mb := by rw [abs_mul]; exact mul_le_mul hx hy (abs_nonneg _) (le_trans (abs_nonneg _) hx)
    have hzw : |z * w| ≤ Ma * Mb := by rw [abs_mul]; exact mul_le_mul hz hw (abs_nonneg _) (le_trans (abs_nonneg _) hz)
    exact ⟨(abs_sub _ _).trans (by linarith), (abs_add_le _ _).trans (by linarith)⟩
  have p1 := (hab a.1 b.1 a.2 b.2 ha1 hb1 ha2 hb2).1
  have p3 := (hab a.1 b.2 a.2 b.1 ha1 hb2 ha2 hb1).2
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
    (by simp [σ2, σ1, dm]) (by simp [σ2, σ1, hrQ, s2, s3]) (by positivity) hQ
    (by simp [σ2, σ1, hrH, s4, s5]) (by rw [abs_le] at p1; linarith) (by rw [abs_le] at p1; linarith)
  set σ3 := σ2.set u1 (zenc E.w ((a.1 * b.1 - a.2 * b.2) / ((2 ^ F : ℕ) : ℤ)))
  obtain ⟨c4, d4, hc4⟩ := sdivC_den E hww u2 m2 fQ fH σ3 (a.1 * b.2 + a.2 * b.1) (2 ^ F)
    (by simp [σ3, σ2, σ1, s8]) (by simp [σ3, σ2, σ1, hrQ, s2, s3, s6])
    (by positivity) hQ (by simp [σ3, σ2, σ1, hrH, s4, s5, s7]) (by rw [abs_le] at p3; linarith)
    (by rw [abs_le] at p3; linarith)
  have hd := den_seq d1 (den_seq d2 (den_seq d3 d4))
  have ec : cmulF F a b = ((a.1 * b.1 - a.2 * b.2) / ((2 ^ F : ℕ) : ℤ),
      (a.1 * b.2 + a.2 * b.1) / ((2 ^ F : ℕ) : ℤ)) := by
    simp only [cmulF]; push_cast; rfl
  rw [ec]
  refine ⟨_, hd, ?_⟩
  simp only [ecost_bin, ecost_r]; omega

/-- Cancelling `2^G` from `zR_scl`: exact equality with `(A.i * 2^(n + F - G)) / P` when `G ≤ n + F`. -/
theorem zR_scl_cancel (n P G F : ℕ) (hP : 0 < P) (hG : G ≤ n + F) (A : ℤ × ℤ) :
    zR F (scl n P * toC G A) =
      (A.1 * 2 ^ (n + F - G) / (P : ℤ), A.2 * 2 ^ (n + F - G) / (P : ℤ)) := by
  rw [zR_scl n P G F hP A]
  have hpow : (2 : ℤ) ^ (n + F) = (2 : ℤ) ^ (n + F - G) * (2 : ℤ) ^ G := by
    rw [← pow_add, Nat.sub_add_cancel hG]
  have hpos : (0 : ℤ) < (2 : ℤ) ^ G := by positivity
  ext <;> dsimp only <;>
    (push_cast; rw [hpow, ← mul_assoc, mul_comm _ ((2 : ℤ) ^ G), mul_comm (P : ℤ)]; exact Int.mul_ediv_mul_of_pos _ _ hpos)

/-- `2^G`-cancelling checksum scaler: `(dZ1, dZ2) := (A.1 * 2^(n + F - G) / P, A.2 * 2^(n + F - G) / P)`. -/
def l5ZrC : Cm :=
  .seq (.asg dcW (.bin .shl (.k 1) (.bin .sub (.bin .add (.r dn) (.r fF)) (.r dG))))
  (.seq (.asg dX1 (.bin .mul (.r dA1) (.r dcW)))
  (.seq (.asg dX2 (.bin .mul (.r dA2) (.r dcW)))
  (.seq (sdivC dZ1 dX1 fP fH)
        (sdivC dZ2 dX2 fP fH))))

theorem l5ZrC_den {E : Env} (σ : St) (n P G F : ℕ) (A : ℤ × ℤ) (hw : 2 ≤ E.w) (hG : G ≤ n + F)
    (r1 : σ.reg dA1 = zenc E.w A.1) (r2 : σ.reg dA2 = zenc E.w A.2)
    (hrG : σ.reg dG = G) (rn : σ.reg dn = n) (rF : σ.reg fF = F)
    (rP : σ.reg fP = P) (hrH : σ.reg fH = 2 ^ (E.w - 1))
    (hP : 0 < P) (hPw : P < 2 ^ (E.w - 2))
    (hA1 : |A.1| * 2 ^ (n + F - G) < 2 ^ (E.w - 2)) (hA2 : |A.2| * 2 ^ (n + F - G) < 2 ^ (E.w - 2))
    (hnFw : n + F < 2 ^ E.w) (h2nFG : 2 ^ (n + F - G) < 2 ^ E.w) :
    ∃ τ c, den E l5ZrC σ = (.ok τ, c) ∧ c ≤ 65 ∧
      τ.reg dZ1 = zenc E.w (A.1 * 2 ^ (n + F - G) / (P : ℤ)) ∧
      τ.reg dZ2 = zenc E.w (A.2 * 2 ^ (n + F - G) / (P : ℤ)) ∧
      (∀ v, v ∉ wr l5ZrC → τ.reg v = σ.reg v) ∧ τ.arr = σ.arr ∧ τ.pos = σ.pos := by
  have h1w : 1 < 2 ^ E.w := Nat.one_lt_two_pow (by omega)
  have hGw : G < 2 ^ E.w := by omega
  have hsh : ev E σ (.bin .shl (.k 1) (.bin .sub (.bin .add (.r dn) (.r fF)) (.r dG))) = 2 ^ (n + F - G) := by
    have hadd : ev E σ (.bin .add (.r dn) (.r fF)) = n + F :=
      ev_add (ev_r' rn (by omega)) (ev_r' rF (by omega)) hnFw
    have hsub : ev E σ (.bin .sub (.bin .add (.r dn) (.r fF)) (.r dG)) = n + F - G := by
      rw [ev, hadd, ev_r' hrG hGw]; exact opv_sub hG (by omega)
    rw [ev_shl (ev_k h1w) hsub (by rw [one_mul]; exact h2nFG), one_mul]
  have s1 := den_asg_eq (E := E) (σ := σ) (x := dcW) (by simp [sf]) hsh h2nFG
  set σ1 := σ.set dcW (2 ^ (n + F - G))
  have hW1 : σ1.reg dcW = zenc E.w ((2 ^ (n + F - G) : ℕ) : ℤ) := by
    rw [zenc_natCast _ _ h2nFG]; simp [σ1]
  have hA1_1 : σ1.reg dA1 = zenc E.w A.1 := by simp [σ1, r1]
  have s2 := den_asg_eq (E := E) (σ := σ1) (x := dX1) (by simp [sf])
    (ev_zmul (ev_zr hA1_1) (ev_zr hW1)) (zenc_lt _ _)
  set σ2 := σ1.set dX1 (zenc E.w (A.1 * ((2 ^ (n + F - G) : ℕ) : ℤ)))
  have hA2_2 : σ2.reg dA2 = zenc E.w A.2 := by simp [σ2, σ1, r2]
  have hW2 : σ2.reg dcW = zenc E.w ((2 ^ (n + F - G) : ℕ) : ℤ) := by
    rw [zenc_natCast _ _ h2nFG]; simp [σ2, σ1]
  have s3 := den_asg_eq (E := E) (σ := σ2) (x := dX2) (by simp [sf])
    (ev_zmul (ev_zr hA2_2) (ev_zr hW2)) (zenc_lt _ _)
  set σ3 := σ2.set dX2 (zenc E.w (A.2 * ((2 ^ (n + F - G) : ℕ) : ℤ)))
  have b1 : |A.1 * ((2 ^ (n + F - G) : ℕ) : ℤ)| < 2 ^ (E.w - 2) := by
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℤ) < ((2 ^ (n + F - G) : ℕ) : ℤ))]; exact_mod_cast hA1
  have b2 : |A.2 * ((2 ^ (n + F - G) : ℕ) : ℤ)| < 2 ^ (E.w - 2) := by
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℤ) < ((2 ^ (n + F - G) : ℕ) : ℤ))]; exact_mod_cast hA2
  rw [abs_lt] at b1 b2
  obtain ⟨c4, s4, hc4⟩ := sdivC_den E hw dZ1 dX1 fP fH σ3 _ P (by simp [σ3, σ2])
    (by simp [σ3, σ2, σ1, rP]) hP hPw (by simp [σ3, σ2, σ1, hrH]) b1.1.le b1.2
  set σ4 := σ3.set dZ1 (zenc E.w (A.1 * ((2 ^ (n + F - G) : ℕ) : ℤ) / (P : ℤ)))
  obtain ⟨c5, s5, hc5⟩ := sdivC_den E hw dZ2 dX2 fP fH σ4 _ P (by simp [σ4, σ3])
    (by simp [σ4, σ3, σ2, σ1, rP]) hP hPw (by simp [σ4, σ3, σ2, σ1, hrH]) b2.1.le b2.2
  have hd : den E l5ZrC σ = (.ok _, _) := den_seq s1 (den_seq s2 (den_seq s3 (den_seq s4 s5)))
  refine ⟨_, _, hd, ?_, by simp [σ4], by simp,
    fun v hv => den_frame (E := E) l5ZrC σ _ (by rw [hd]) v hv,
    den_arr (E := E) l5ZrC σ _ (by simp [l5ZrC, sdivC, noSto]) (by rw [hd]),
    den_pos (E := E) l5ZrC σ _ (by simp [l5ZrC, sdivC, noRnd]) (by rw [hd])⟩
  simp only [ecost_bin, ecost_r, ecost_k, cc_one]; omega

/-! ## 3. Word-RAM Block Table Builder `l5BuildPhiC` -/

/-- Branchless inner step computing subset weight `l5U` and subset phase `eX` mod `fP` for one bit. -/
def l5PhiBitStep (aPhi : ℕ) : Cm :=
  .seq (.asg l5T0 (.bin .and (.r l5V) (.k 1)))
  (.seq (.asg l5T1 (.bin .add (.r l5Base) (.r l5J)))
  (.seq (.asg l5U (.bin .add (.r l5U) (.bin .mul (.r l5T0) (.ld aL5W (.r l5T1)))))
  (.seq (.asg eX (.bin .rem (.bin .add (.r eX) (.bin .mul (.r l5T0) (.ld aPhi (.r l5T1)))) (.r fP)))
        (.asg l5V (.bin .shr (.r l5V) (.k 1))))))

/-- Compute `(l5U, eX)` for subset mask `l5I` on block `[l5Base, l5Base + l5m)`. -/
def l5PhiMaskEval (aPhi : ℕ) : Cm :=
  .seq (.asg l5U (.k 0))
  (.seq (.asg eX (.k 0))
  (.seq (.asg l5V (.r l5I))
        (.rep l5J l5m (l5PhiBitStep aPhi))))

/-- One mask `l5I ∈ [0, 2^m)` iteration of `l5BuildPhiC`: evaluate weight + phase, binary-search
bucket `bLo` in `aSum`, compute `eeC aL5Re aL5Im`, and add `(ez1, ez2)` into `aPhiRe/Im[bLo]`. -/
def l5BuildPhiOne (aSum aPhi aPhiRe aPhiIm : ℕ) : Cm :=
  .seq (l5PhiMaskEval aPhi)
  (.seq (.asg bV (.r l5U))
  (.seq (bsC aSum)
  (.seq (eeC aL5Re aL5Im)
  (.seq (.sto aPhiRe (.r bLo) (.bin .add (.ld aPhiRe (.r bLo)) (.r ez1)))
        (.sto aPhiIm (.r bLo) (.bin .add (.ld aPhiIm (.r bLo)) (.r ez2)))))))

/-- Zero `aPhiRe/Im[0..rN)` and accumulate all `2^m` subset phases of block `[l5Base, l5Base + l5m)`. -/
def l5BuildPhiC (aSum aPhi aPhiRe aPhiIm rN : ℕ) : Cm :=
  .seq (.rep l5I rN (.seq (.sto aPhiRe (.r l5I) (.k 0)) (.sto aPhiIm (.r l5I) (.k 0))))
  (.seq (.asg bN (.r rN))
  (.seq (.asg bS (.bin .add (.r l5m) (.k 1)))
        (.rep l5I l5PowM (l5BuildPhiOne aSum aPhi aPhiRe aPhiIm))))

/-! ## 4. Word-RAM Deduplication & Class Sum `l5SumClassesC`, plus Master `l5DecC` -/

/-- Compute phase sum mod `fP` for a mask `l5V` of length `rLen` starting at `rBase`, accumulating into `eX`. -/
def l5MaskPhiAddC (aPhi rBase rLen : ℕ) : Cm :=
  .rep l5J rLen
    (.seq (.asg eX (.bin .rem (.bin .add (.r eX) (.bin .mul (.bin .and (.r l5V) (.k 1)) (.ld aPhi (.bin .add (.r rBase) (.r l5J))))) (.r fP)))
          (.asg l5V (.bin .shr (.r l5V) (.k 1))))

/-- First half of `l5SumOneC`: unpack `aL5FndDD[l5I]`, sum `φ` over `zM` and `bM`, compute `eeC`. -/
def l5SumOnePre (aPhi : ℕ) : Cm :=
  .seq (.asg l5U (.ld aL5FndDD (.r l5I)))
  (.seq (.asg l5J7 (.bin .rem (.r l5U) (.r l5PowF)))
  (.seq (.asg l5V (.bin .div (.r l5U) (.r l5PowF)))
  (.seq (.asg l5J8 (.bin .rem (.r l5V) (.r l5PowM)))
  (.seq (.asg l5V (.bin .div (.r l5V) (.r l5PowM)))
  (.seq (.asg l5J9 (.bin .rem (.r l5V) (.r l5PowM)))
  (.seq (.asg l5J10 (.bin .div (.r l5V) (.r l5PowM)))
  (.seq (.asg eX (.k 0))
  (.seq (.asg l5V (.r l5J8))
  (.seq (l5MaskPhiAddC aPhi l5Base l5m)
  (.seq (.asg l5V (.r l5J7))
  (.seq (l5MaskPhiAddC aPhi l5J6 l5f)
        (eeC aL5Re aL5Im))))))))))))

/-- Second half of `l5SumOneC`: load `Φ_A[uIdx], Φ_B[vIdx]`, multiply by `eeC`, add to `(dR1, dR2)`. -/
def l5SumOnePost : Cm :=
  .seq (.asg l5J0 (.ld aL5PhiARe (.r l5J10)))
  (.seq (.asg l5J1 (.ld aL5PhiAIm (.r l5J10)))
  (.seq (.asg l5J2 (.ld aL5PhiBRe (.r l5J9)))
  (.seq (.asg l5J3 (.ld aL5PhiBIm (.r l5J9)))
  (.seq (cmulC l5J0 l5J1 l5J2 l5J3 l5J4 l5J5)
  (.seq (cmulC l5J0 l5J1 ez1 ez2 l5J4 l5J5)
  (.seq (.asg dR1 (.bin .add (.r dR1) (.r l5J0)))
        (.asg dR2 (.bin .add (.r dR2) (.r l5J1)))))))))

/-- Evaluate and accumulate one deduplicated alias class word `aL5FndDD[l5I]` into `(dR1, dR2)`. -/
def l5SumOneC (aPhi : ℕ) : Cm := .seq (l5SumOnePre aPhi) l5SumOnePost

/-- Deduplicate `aL5Fnd[0..l5Fnd)` into `aL5FndDD[0..oL)` and sum all alias class terms into `(dR1, dR2)`. -/
def l5SumClassesC (aPhi : ℕ) : Cm :=
  .seq (.asg oN (.r l5Fnd))
  (.seq (sortDD aL5Fnd aL5FndDD)
  (.seq (.asg dR1 (.k 0))
  (.seq (.asg dR2 (.k 0))
  (.seq (.asg l5Base (.bin .mul (.r l5RM) (.r l5m)))
  (.seq (.asg l5J6 (.bin .mul (.k 3) (.r l5m)))
        (.rep l5I oL (l5SumOneC aPhi)))))))

/-- Set fixed-point parameters `fF := 11*n/10 + 20`, `fQ := 2^fF`, `fL := n + 20`, `fP := P`, `dn := n`. -/
def l5DecInitC : Cm :=
  .seq (.asg fF (.bin .add (.bin .div (.bin .mul (.k 11) (.r l5N)) (.k 10)) (.k 20)))
  (.seq (.asg fQ (.bin .shl (.k 1) (.r fF)))
  (.seq (.asg fL (.bin .add (.r l5N) (.k 20)))
  (.seq (.asg fP (.r l5P))
        (.asg dn (.r l5N)))))

/-- Full Liu §5 factored checksum decision command writing `dO = if l5DecR ... then 1 else 0`. -/
def l5DecC (aPhi : ℕ) : Cm :=
  .seq l5DecInitC
  (.seq (tabC aL5Re aL5Im)
  (.seq (.ite (.r l5RM) (.k 1) (.asg l5Base (.r l5m)) (.asg l5Base (.k 0)))
  (.seq (l5BuildPhiC aL5SumA aPhi aL5PhiARe aL5PhiAIm l5NA)
  (.seq (.ite (.r l5RM) (.k 2) (.asg l5Base (.bin .mul (.k 2) (.r l5m))) (.asg l5Base (.r l5m)))
  (.seq (l5BuildPhiC aL5SumB aPhi aL5PhiBRe aL5PhiBIm l5NB)
  (.seq l5ZrC
  (.seq (l5SumClassesC aPhi)
        dcFinC)))))))

theorem l5DecC_wfB_3 : wfcB 2300 (l5DecC 3) = true := by decide +kernel

private theorem wfcB_l5PhiBitStep_eq (aPhi : ℕ) (ha : aPhi < 2300) :
    wfcB 2300 (l5PhiBitStep aPhi) = wfcB 2300 (l5PhiBitStep 3) := by
  have h1 : decide (aPhi < 2300) = true := decide_eq_true ha
  have h2 : decide (3 < 2300) = true := by decide
  simp only [l5PhiBitStep, wfcB, wfeB, need, h1, h2]; rfl

private theorem wfcB_l5MaskPhiAddC_eq (aPhi rBase rLen : ℕ) (ha : aPhi < 2300) :
    wfcB 2300 (l5MaskPhiAddC aPhi rBase rLen) = wfcB 2300 (l5MaskPhiAddC 3 rBase rLen) := by
  have h1 : decide (aPhi < 2300) = true := decide_eq_true ha
  have h2 : decide (3 < 2300) = true := by decide
  simp only [l5MaskPhiAddC, wfcB, wfeB, need, wr, h1, h2]; rfl

private theorem wfcB_l5DecC_eq (aPhi : ℕ) (ha : aPhi < 2300) :
    wfcB 2300 (l5DecC aPhi) = wfcB 2300 (l5DecC 3) := by
  have hwr1 : wr (l5PhiBitStep aPhi) = wr (l5PhiBitStep 3) := rfl
  have hwr2 : wr (l5BuildPhiOne aL5SumA aPhi aL5PhiARe aL5PhiAIm) = wr (l5BuildPhiOne aL5SumA 3 aL5PhiARe aL5PhiAIm) := by
    simp only [l5BuildPhiOne, l5PhiMaskEval, l5PhiBitStep, wr]
  have hwr3 : wr (l5BuildPhiOne aL5SumB aPhi aL5PhiBRe aL5PhiBIm) = wr (l5BuildPhiOne aL5SumB 3 aL5PhiBRe aL5PhiBIm) := by
    simp only [l5BuildPhiOne, l5PhiMaskEval, l5PhiBitStep, wr]
  have hwr4 : wr (l5SumOneC aPhi) = wr (l5SumOneC 3) := by
    simp only [l5SumOneC, l5SumOnePre, l5MaskPhiAddC, wr]
  simp only [l5DecC, l5BuildPhiC, l5BuildPhiOne, l5PhiMaskEval, l5SumClassesC, l5SumOneC, l5SumOnePre, wfcB,
    hwr1, hwr2, hwr3, hwr4, wfcB_l5PhiBitStep_eq aPhi ha, wfcB_l5MaskPhiAddC_eq aPhi _ _ ha]; rfl

theorem l5DecC_wfB (aPhi : ℕ) (ha : aPhi < 2300) : wfcB 2300 (l5DecC aPhi) = true := by
  rw [wfcB_l5DecC_eq aPhi ha]; exact l5DecC_wfB_3

/-! ## 5. Word-RAM Execution Proofs (`l5BuildPhiC_den`, `l5SumClassesC_den`, `l5DecC_den`) -/

section DecProofs
variable {E : Env}

/-- Strictly sorted list index lookup via `filter (· < v)`. -/
private theorem sorted_lt_index {l : List ℕ} (hs : l.Pairwise (· < ·)) {idx : ℕ} (hidx : idx < l.length) :
    (l.filter (· < l[idx])).length = idx := by
  have hle : l.Pairwise (· ≤ ·) := hs.imp (fun h => le_of_lt h)
  refine filter_lt_len l l[idx] idx (le_of_lt hidx) ?_ ?_
  · intro i hi hilt; exact List.pairwise_iff_getElem.mp hs i idx hi hidx hilt
  · intro i hi hge
    rcases eq_or_lt_of_le hge with rfl | hlt
    · exact le_rfl
    · exact le_of_lt (List.pairwise_iff_getElem.mp hs idx i hidx hi hlt)

/-- Partial phase sum of a mask `mask` over `[base, base + t)` in `ZMod P`. -/
private def l5MaskPhiPart {n P : ℕ} (φ : Fin n → ZMod P) (base mask t : ℕ) : ZMod P :=
  ∑ j ∈ range t, if h : base + j < n then (if mask.testBit j then φ ⟨base + j, h⟩ else 0) else 0

private theorem l5MaskPhiPart_succ {n P : ℕ} (φ : Fin n → ZMod P) (base mask t : ℕ) (ht : base + t < n) :
    l5MaskPhiPart φ base mask (t + 1) =
      l5MaskPhiPart φ base mask t + (if mask.testBit t then φ ⟨base + t, ht⟩ else 0) := by
  unfold l5MaskPhiPart; rw [sum_range_succ]; simp [ht]

private theorem l5MaskPhiPart_eq_maskFin {n P : ℕ} (φ : Fin n → ZMod P) {base len mask : ℕ} (hbn : base + len ≤ n) :
    l5MaskPhiPart φ base mask len = ∑ i ∈ maskFin n base len mask, φ i := by
  unfold l5MaskPhiPart
  have hfilt : (∑ j ∈ range len, if h : base + j < n then (if mask.testBit j then φ ⟨base + j, h⟩ else 0) else 0) =
      ∑ j ∈ (range len).filter (fun j => mask.testBit j), if h : base + j < n then φ ⟨base + j, h⟩ else 0 := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjlt : base + j < n := by have := mem_range.mp hj; omega
    simp [hjlt]
  rw [hfilt]
  symm
  refine Finset.sum_bij (fun i _ => i.val - base) ?_ ?_ ?_ ?_
  · intro i hi
    rw [mem_maskFin] at hi
    exact mem_filter.mpr ⟨mem_range.mpr (by omega), hi.2.2⟩
  · intro i1 hi1 i2 hi2 heq
    rw [mem_maskFin] at hi1 hi2; exact Fin.ext (by omega)
  · intro j hj
    obtain ⟨hj1, hj2⟩ := mem_filter.mp hj
    have hjlt := mem_range.mp hj1
    exact ⟨⟨base + j, by omega⟩, mem_maskFin.mpr ⟨by dsimp only; omega, by dsimp only; omega, by simpa using hj2⟩, by simp⟩
  · intro i hi
    rw [mem_maskFin] at hi
    have hlt : base + (i.val - base) < n := by omega
    rw [dif_pos hlt]
    congr 1; exact Fin.ext (by dsimp only; omega)

private theorem l5_blkMaskSum_eq_maskFin {n base len mask : ℕ} (c : ℕ → ℕ) (hbn : base + len ≤ n) :
    blkMaskSum c base len mask = ∑ i ∈ maskFin n base len mask, c i.val := by
  unfold blkMaskSum
  symm
  refine Finset.sum_bij (fun i _ => i.val - base) ?_ ?_ ?_ ?_
  · intro i hi; rw [mem_maskFin] at hi; exact mem_filter.mpr ⟨mem_range.mpr (by omega), hi.2.2⟩
  · intro i1 hi1 i2 hi2 heq; rw [mem_maskFin] at hi1 hi2; exact Fin.ext (by omega)
  · intro j hj
    obtain ⟨hj1, hj2⟩ := mem_filter.mp hj
    have hjlt := mem_range.mp hj1
    exact ⟨⟨base + j, by omega⟩, mem_maskFin.mpr ⟨by dsimp only; omega, by dsimp only; omega, by simpa using hj2⟩, by simp⟩
  · intro i hi; rw [mem_maskFin] at hi; congr 1; omega

private theorem l5_blkMaskSum_le {n base len mask W : ℕ} (c : ℕ → ℕ) (hbn : base + len ≤ n)
    (hSumW : ∑ j ∈ range n, c j ≤ W) :
    blkMaskSum c base len mask ≤ W := by
  rw [l5_blkMaskSum_eq_maskFin c hbn]
  calc ∑ i ∈ maskFin n base len mask, c i.val
      ≤ ∑ i : Fin n, c i.val := Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
    _ = ∑ j ∈ range n, c j := Fin.sum_univ_eq_sum_range c n
    _ ≤ W := hSumW

private theorem l5_maskFin_bij_powerset {n m blk : ℕ} (hbm : blk * m + m ≤ n) :
    ∀ I ∈ (blockFin n m blk).powerset,
      ∃! mask ∈ range (2 ^ m), maskFin n (blk * m) m mask = I := by
  intro I hI
  have hIsub : I ⊆ blockFin n m blk := mem_powerset.mp hI
  have hrm : (blk + 1) * m = blk * m + m := by ring
  let mask := ∑ i ∈ I, 2 ^ (i.val - blk * m)
  have hImg : I.image (fun i : Fin n => i.val - blk * m) ⊆ range m := by
    intro d hd
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hd
    have hbi := hIsub hi
    simp only [blockFin, mem_filter, mem_univ, true_and, hrm] at hbi
    exact mem_range.mpr (by omega)
  have hinj : Set.InjOn (fun i : Fin n => i.val - blk * m) (I : Set (Fin n)) := by
    intro i1 hi1 i2 hi2 heq
    have h1 := hIsub hi1; have h2 := hIsub hi2
    simp only [blockFin, mem_filter, mem_univ, true_and, hrm] at h1 h2
    dsimp only at heq
    exact Fin.ext (by omega)
  have hmask_eq : mask = ∑ d ∈ I.image (fun i : Fin n => i.val - blk * m), 2 ^ d := by
    dsimp only [mask]; exact (Finset.sum_image hinj).symm
  have hmask_lt : mask < 2 ^ m := by
    rw [hmask_eq]; exact lt_of_le_of_lt (sum_le_sum_of_subset hImg) (sum_two_pow_lt m)
  have hEq : maskFin n (blk * m) m mask = I := by
    ext i
    simp only [mem_maskFin, hmask_eq, l5_testBit_sum_two_pow, decide_eq_true_eq, mem_image]
    constructor
    · rintro ⟨hlo, hhi, j, hjI, hjeq⟩
      have hjb := hIsub hjI
      simp only [blockFin, mem_filter, mem_univ, true_and, hrm] at hjb
      have : i = j := Fin.ext (by omega)
      exact this ▸ hjI
    · intro hiI
      have hib := hIsub hiI
      simp only [blockFin, mem_filter, mem_univ, true_and, hrm] at hib
      exact ⟨hib.1, hib.2, i, hiI, rfl⟩
  refine ⟨mask, ⟨mem_range.mpr hmask_lt, hEq⟩, ?_⟩
  rintro mask' ⟨hm', hEq'⟩
  exact maskFin_inj hbm (mem_range.mp hm') hmask_lt (hEq'.trans hEq.symm)

private theorem l5_sum_range_eq_powerset_filter {n m blk : ℕ} {α : Type*} [AddCommMonoid α]
    (hbm : blk * m + m ≤ n) (c : ℕ → ℕ) (u : ℕ) (f : Finset (Fin n) → α) :
    (∑ mask ∈ (range (2 ^ m)).filter (fun mask => blkMaskSum c (blk * m) m mask = u),
      f (maskFin n (blk * m) m mask)) =
    ∑ I ∈ (blockFin n m blk).powerset.filter (fun I => ∑ i ∈ I, (c i.val : ℤ) = (u : ℤ)), f I := by
  refine Finset.sum_bij (fun mask _ => maskFin n (blk * m) m mask) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro mask hmask
    obtain ⟨hm1, hm2⟩ := mem_filter.mp hmask
    refine mem_filter.mpr ⟨mem_powerset.mpr (maskFin_subset_blockFin n m blk mask), ?_⟩
    rw [l5_blkMaskSum_eq_maskFin c hbm] at hm2
    exact_mod_cast hm2
  · intro m1 hm1 m2 hm2 heq
    exact maskFin_inj hbm (mem_range.mp (mem_filter.mp hm1).1) (mem_range.mp (mem_filter.mp hm2).1) heq
  · intro I hI
    obtain ⟨hI1, hI2⟩ := mem_filter.mp hI
    obtain ⟨mask, ⟨hmR, hEq⟩, _⟩ := l5_maskFin_bij_powerset hbm I hI1
    refine ⟨mask, mem_filter.mpr ⟨hmR, ?_⟩, hEq⟩
    rw [l5_blkMaskSum_eq_maskFin c hbm, hEq]
    exact_mod_cast hI2

/-- Evaluate subset weight `l5U` and subset phase `eX` mod `P` for `mask` on `[base, base + m)`. -/
private theorem l5PhiMaskEval_den (aPhi n m base W P mask : ℕ) [NeZero P]
    (c : ℕ → ℕ) (φ : Fin n → ZMod P) (σ : St)
    (hw : 1 ≤ E.w) (hbm : base + m ≤ n) (hP0 : 0 < P)
    (hW_w : W < 2 ^ E.w) (h2P_w : 2 * P < 2 ^ E.w) (hn_w : n < 2 ^ E.w) (hmask_w : mask < 2 ^ E.w)
    (hAn : E.A * n ≤ 2 ^ (E.w - 1)) (hSumW : ∑ j ∈ range n, c j ≤ W)
    (rm : σ.reg l5m = m) (rBase : σ.reg l5Base = base) (hrI : σ.reg l5I = mask) (rP : σ.reg fP = P)
    (hArrW : ∀ j < n, σ.arr aL5W j = c j) (hArrPhi : ∀ j (h : j < n), σ.arr aPhi j = (φ ⟨j, h⟩).val) :
    ∃ τ c_st, den E (l5PhiMaskEval aPhi) σ = (.ok τ, c_st) ∧
      c_st ≤ 55 * m + 15 ∧
      τ.reg l5U = blkMaskSum c base m mask ∧
      τ.reg eX = (∑ i ∈ maskFin n base m mask, φ i).val ∧
      (∀ y, y ∉ wr (l5PhiMaskEval aPhi) → τ.reg y = σ.reg y) ∧ τ.arr = σ.arr ∧ τ.pos = σ.pos := by
  have h1w : 1 < 2 ^ E.w := Nat.one_lt_two_pow (by omega)
  have hPw : P < 2 ^ E.w := by omega
  set σ1 := σ.set l5U 0
  have d1 : den E (.asg l5U (.k 0)) σ = (.ok σ1, 2) := by simp [den, ev, sf, ecost, σ1]
  set σ2 := σ1.set eX 0
  have d2 : den E (.asg eX (.k 0)) σ1 = (.ok σ2, 2) := by simp [den, ev, sf, ecost, σ2]
  set σ3 := σ2.set l5V mask
  have d3 : den E (.asg l5V (.r l5I)) σ2 = (.ok σ3, 2) :=
    al_asg rfl (by simp [ev, σ2, σ1, hrI, Nat.mod_eq_of_lt hmask_w])
  let I : ℕ → St → Prop := fun j τ =>
    τ.reg l5U = blkMaskSum c base j mask ∧
    τ.reg eX = (l5MaskPhiPart φ base mask j).val ∧
    τ.reg l5V = mask / 2 ^ j ∧
    τ.reg l5Base = base ∧ τ.reg fP = P ∧ τ.arr = σ.arr ∧ τ.pos = σ.pos
  have hI0 : I 0 σ3 := ⟨by simp [σ3, σ2, σ1, blkMaskSum], by simp [σ3, σ2, l5MaskPhiPart],
    by simp [σ3], by simp [σ3, σ2, σ1, rBase], by simp [σ3, σ2, σ1, rP], rfl, rfl⟩
  have rm3 : σ3.reg l5m = m := by simp [σ3, σ2, σ1, rm]
  obtain ⟨τ, cL, dL, hcL, hIEnd⟩ := rep_inv (E := E) (s := l5PhiBitStep aPhi) (c := l5J) (n := l5m) (σ := σ3)
    (by rw [rm3]; omega) 52 I hI0 (by
      intro j hj τ ⟨hU, heX, hV, hBase, hPτ, haτ, hpτ⟩
      rw [rm3] at hj
      have hj_n : base + j < n := by omega
      have hAj : E.A * (base + j + 1) ≤ 2 ^ (E.w - 1) := le_trans (Nat.mul_le_mul_left _ (by omega)) hAn
      have hVj_w : mask / 2 ^ j < 2 ^ E.w := lt_of_le_of_lt (Nat.div_le_self _ _) hmask_w
      have hbit_eq : (mask / 2 ^ j) &&& 1 = if mask.testBit j then 1 else 0 := by
        rw [← Nat.shiftRight_eq_div_pow]; exact l5_shr_and_one mask j
      have hbit_le : (if mask.testBit j then 1 else 0) ≤ 1 := by split_ifs <;> omega
      set τ0 := τ.set l5J j
      set b := if mask.testBit j then 1 else 0
      set τ1 := τ0.set l5T0 b
      have s1 : den E (.asg l5T0 (.bin .and (.r l5V) (.k 1))) τ0 = (.ok τ1, _) :=
        al_asg rfl (by
          simp only [ev, opv, τ0, St.set_reg, show l5V ≠ l5J by decide, ↓reduceIte, hV,
            Nat.mod_eq_of_lt hVj_w, Nat.mod_eq_of_lt h1w, hbit_eq]
          exact Nat.mod_eq_of_lt (by omega))
      set τ2 := τ1.set l5T1 (base + j)
      have s2 : den E (.asg l5T1 (.bin .add (.r l5Base) (.r l5J))) τ1 = (.ok τ2, 4) := by
        simpa [ecost] using al_asg (E := E) (σ := τ1) (x := l5T1) (e := .bin .add (.r l5Base) (.r l5J)) (v := base + j) rfl (by
          simp only [ev, τ1, τ0, St.set_reg, show l5Base ≠ l5T0 by decide, show l5Base ≠ l5J by decide,
            show l5J ≠ l5T0 by decide, ↓reduceIte, hBase, Nat.mod_eq_of_lt (by omega : base < 2 ^ E.w),
            Nat.mod_eq_of_lt (by omega : j < 2 ^ E.w)]
          rw [opv_add (by omega), Nat.mod_eq_of_lt (by omega)])
      have hU_next_le : blkMaskSum c base (j + 1) mask ≤ W := l5_blkMaskSum_le c (by omega) hSumW
      have hU_succ : blkMaskSum c base (j + 1) mask = blkMaskSum c base j mask + b * c (base + j) := by
        unfold blkMaskSum
        rw [Finset.range_add_one, Finset.filter_insert]
        have hnotj : j ∉ (range j).filter (fun k => mask.testBit k) :=
          fun hm => Nat.lt_irrefl j (mem_range.mp (mem_filter.mp hm).1)
        dsimp only [b]; split_ifs <;> simp [Finset.sum_insert hnotj, add_comm]
      have hc_le_W : c (base + j) ≤ W := by
        calc c (base + j) ≤ ∑ i ∈ range n, c i := single_le_sum (fun _ _ => Nat.zero_le _) (mem_range.mpr hj_n)
          _ ≤ W := hSumW
      set τ3 := τ2.set l5U (blkMaskSum c base (j + 1) mask)
      have hsf3 : sf E τ2 (.bin .add (.r l5U) (.bin .mul (.r l5T0) (.ld aL5W (.r l5T1)))) = true := by
        simp only [sf, ev, τ2, St.set_reg, ↓reduceIte, Nat.mod_eq_of_lt (by omega : base + j < 2 ^ E.w),
          Bool.true_and, Bool.and_true]
        exact decide_eq_true hAj
      have s3 := al_asg (E := E) (σ := τ2) (x := l5U)
        (e := .bin .add (.r l5U) (.bin .mul (.r l5T0) (.ld aL5W (.r l5T1))))
        (v := blkMaskSum c base (j + 1) mask) hsf3 (by
          simp only [ev, τ2, τ1, τ0, St.set_reg, show l5U ≠ l5T1 by decide, show l5U ≠ l5T0 by decide,
            show l5U ≠ l5J by decide, show l5T0 ≠ l5T1 by decide, ↓reduceIte, hU,
            Nat.mod_eq_of_lt (by omega : blkMaskSum c base j mask < 2 ^ E.w),
            Nat.mod_eq_of_lt (by omega : b < 2 ^ E.w), Nat.mod_eq_of_lt (by omega : base + j < 2 ^ E.w),
            show τ2.arr aL5W = σ.arr aL5W from haτ ▸ rfl, hArrW (base + j) hj_n]
          have hmul_lt : b * c (base + j) < 2 ^ E.w := by dsimp only [b]; split_ifs <;> omega
          rw [opv_mul hmul_lt, opv_add (by omega), ← hU_succ, Nat.mod_eq_of_lt (by omega)])
      have hphi_lt : (φ ⟨base + j, hj_n⟩).val < P := ZMod.val_lt _
      have heX_lt : (l5MaskPhiPart φ base mask j).val < P := ZMod.val_lt _
      have hnext_phi : ((l5MaskPhiPart φ base mask j).val + b * (φ ⟨base + j, hj_n⟩).val) % P =
          (l5MaskPhiPart φ base mask (j + 1)).val := by
        rw [l5MaskPhiPart_succ φ base mask j hj_n]
        have h1 : (((l5MaskPhiPart φ base mask j).val + b * (φ ⟨base + j, hj_n⟩).val : ℕ) : ZMod P).val =
            ((l5MaskPhiPart φ base mask j).val + b * (φ ⟨base + j, hj_n⟩).val) % P := by
          rw [ZMod.val_natCast]
        rw [← h1]; congr 1
        dsimp only [b]; split_ifs <;> simp
      set τ4 := τ3.set eX (l5MaskPhiPart φ base mask (j + 1)).val
      have hsf4 : sf E τ3 (.bin .rem (.bin .add (.r eX) (.bin .mul (.r l5T0) (.ld aPhi (.r l5T1)))) (.r fP)) = true := by
        simp only [sf, ev, τ3, τ2, St.set_reg, show l5T1 ≠ l5U by decide, ↓reduceIte,
          Nat.mod_eq_of_lt (by omega : base + j < 2 ^ E.w), Bool.true_and, Bool.and_true]
        exact decide_eq_true hAj
      have s4 := al_asg (E := E) (σ := τ3) (x := eX)
        (e := .bin .rem (.bin .add (.r eX) (.bin .mul (.r l5T0) (.ld aPhi (.r l5T1)))) (.r fP))
        (v := (l5MaskPhiPart φ base mask (j + 1)).val) hsf4 (by
          simp only [ev, τ3, τ2, τ1, τ0, St.set_reg, show eX ≠ l5U by decide, show eX ≠ l5T1 by decide,
            show eX ≠ l5T0 by decide, show eX ≠ l5J by decide, show l5T0 ≠ l5U by decide,
            show l5T0 ≠ l5T1 by decide, show l5T1 ≠ l5U by decide, show fP ≠ l5U by decide,
            show fP ≠ l5T1 by decide, show fP ≠ l5T0 by decide, show fP ≠ l5J by decide, ↓reduceIte,
            heX, hPτ, Nat.mod_eq_of_lt (by omega : (l5MaskPhiPart φ base mask j).val < 2 ^ E.w),
            Nat.mod_eq_of_lt (by omega : b < 2 ^ E.w), Nat.mod_eq_of_lt (by omega : base + j < 2 ^ E.w),
            Nat.mod_eq_of_lt hPw, show τ3.arr aPhi = σ.arr aPhi from haτ ▸ rfl, hArrPhi (base + j) hj_n]
          have hbmul : b * (φ ⟨base + j, hj_n⟩).val < 2 ^ E.w := by dsimp only [b]; split_ifs <;> omega
          have hbadd : (l5MaskPhiPart φ base mask j).val + b * (φ ⟨base + j, hj_n⟩).val < 2 ^ E.w := by
            dsimp only [b]; split_ifs <;> omega
          rw [opv_mul hbmul, opv_add hbadd, opv_rem, hnext_phi,
              Nat.mod_eq_of_lt (lt_trans (ZMod.val_lt _) hPw)])
      set τ5 := τ4.set l5V (mask / 2 ^ (j + 1))
      have s5 : den E (.asg l5V (.bin .shr (.r l5V) (.k 1))) τ4 = (.ok τ5, _) :=
        al_asg rfl (by
          simp only [ev, τ4, τ3, τ2, τ1, τ0, St.set_reg, show l5V ≠ eX by decide, show l5V ≠ l5U by decide,
            show l5V ≠ l5T1 by decide, show l5V ≠ l5T0 by decide, show l5V ≠ l5J by decide, ↓reduceIte,
            hV, Nat.mod_eq_of_lt hVj_w, Nat.mod_eq_of_lt h1w, opv_shr, Nat.shiftRight_eq_div_pow, pow_one,
            Nat.div_div_eq_div_mul, ← pow_succ]
          exact Nat.mod_eq_of_lt (lt_of_le_of_lt (Nat.div_le_self _ _) hmask_w))
      refine ⟨τ5, _, den_seq s1 (den_seq s2 (den_seq s3 (den_seq s4 s5))), ?_,
        by simp [τ5, τ4, τ3], by simp [τ5, τ4], by simp [τ5], by simp [τ5, τ4, τ3, τ2, τ1, τ0, hBase],
        by simp [τ5, τ4, τ3, τ2, τ1, τ0, hPτ], by simp [τ5, τ4, τ3, τ2, τ1, τ0, haτ],
        by simp [τ5, τ4, τ3, τ2, τ1, τ0, hpτ]⟩
      simp only [ecost, cc_one]; omega)
  rw [rm3] at dL hcL hIEnd
  have hall : den E (l5PhiMaskEval aPhi) σ = (.ok (τ.set l5J m), _) :=
    den_seq d1 (den_seq d2 (den_seq d3 dL))
  refine ⟨τ.set l5J m, _, hall, by omega, by simp [hIEnd.1],
    by simp [hIEnd.2.1, l5MaskPhiPart_eq_maskFin φ hbm],
    fun y hy => den_frame (E := E) (l5PhiMaskEval aPhi) σ _ (by rw [hall]) y hy,
    by simp [hIEnd.2.2.2.2.2.1], by simp [hIEnd.2.2.2.2.2.2]⟩

private theorem l5BuildPhiOne_pres :
    ∀ r ∈ [l5m, l5Base, l5PowM, fF, fQ, fH, fL, fP, bN, bS],
      r ∉ wr (l5BuildPhiOne aL5SumA 3 aL5PhiARe aL5PhiAIm) := by
  intro r hr
  have hall : ([l5m, l5Base, l5PowM, fF, fQ, fH, fL, fP, bN, bS]).all
      (fun x => decide (x ∉ wr (l5BuildPhiOne aL5SumA 3 aL5PhiARe aL5PhiAIm))) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp hall r hr)

private theorem wr_l5BuildPhiOne_indep (aSum aPhi aPhiRe aPhiIm : ℕ) :
    wr (l5BuildPhiOne aSum aPhi aPhiRe aPhiIm) = wr (l5BuildPhiOne aL5SumA 3 aL5PhiARe aL5PhiAIm) := by
  simp only [l5BuildPhiOne, l5PhiMaskEval, l5PhiBitStep, bsC, bsBody, bsStep, eeC, expC, expB, cmulC, sdivC, wr]

/-- Build factored fixed-point weight tables `aPhiRe/Im[0..LSum.length)` for block `blk`. -/
private theorem l5BuildPhiC_den (aSum aPhi aPhiRe aPhiIm rN : ℕ)
    (n m blk W P : ℕ) [NeZero P] (c : ℕ → ℕ) (φ : Fin n → ZMod P) (LSum : List ℕ) (σ : St)
    (hA : 1 ≤ E.A) (hw : 1 ≤ E.w)
    (haReIm : aPhiRe ≠ aPhiIm) (haSum : aSum ≠ aPhiRe ∧ aSum ≠ aPhiIm)
    (haW : aL5W ≠ aPhiRe ∧ aL5W ≠ aPhiIm) (haP : aPhi ≠ aPhiRe ∧ aPhi ≠ aPhiIm)
    (haTab : aL5Re ≠ aPhiRe ∧ aL5Re ≠ aPhiIm ∧ aL5Im ≠ aPhiRe ∧ aL5Im ≠ aPhiIm)
    (hrN_ne : rN ≠ l5I)
    (hbm : blk * m + m ≤ n) (hP0 : 0 < P) (hPL : P * 2 ^ l5DecL n < 2 ^ E.w)
    (h2P : 2 * P < 2 ^ E.w) (hW_w : W < 2 ^ E.w) (h2m_w : 2 ^ m < 2 ^ E.w) (hn_w : n < 2 ^ E.w)
    (hAL : E.A * (l5DecL n + 2) ≤ 2 ^ (E.w - 1)) (hAn : E.A * n ≤ 2 ^ (E.w - 1))
    (hAN : E.A * (2 * LSum.length + 2) ≤ 2 ^ (E.w - 1))
    (hSumW : ∑ j ∈ range n, c j ≤ W)
    (hL_lt : LSum.Pairwise (· < ·)) (hL_le : LSum.length ≤ 2 ^ m)
    (hL_mem : ∀ x : ℕ, x ∈ LSum ↔ (x : ℤ) ∈ sumSet (fun i : Fin n => (c i.val : ℤ)) (blockFin n m blk))
    (hx : FixH E σ (l5DecF n) (l5DecL n)) (hT : TabP E aL5Re aL5Im (l5DecF n) (l5DecL n) σ)
    (rP : σ.reg fP = P) (rm : σ.reg l5m = m) (rPowM : σ.reg l5PowM = 2 ^ m)
    (rBase : σ.reg l5Base = blk * m) (rN_eq : σ.reg rN = LSum.length)
    (hArrW : ∀ j < n, σ.arr aL5W j = c j) (hArrPhi : ∀ j (h : j < n), σ.arr aPhi j = (φ ⟨j, h⟩).val)
    (hArrSum : ArrL aSum LSum σ) :
    let w : Fin n → ℤ := fun i => (c i.val : ℤ)
    ∃ τ c_st, den E (l5BuildPhiC aSum aPhi aPhiRe aPhiIm rN) σ = (.ok τ, c_st) ∧
      c_st ≤ 2 ^ m * (98 * m + 103 * l5DecL n + 200) + 18 * LSum.length + 40 ∧
      (∀ idx (h : idx < LSum.length),
        let S := ∑ I ∈ (blockFin n m blk).powerset.filter (fun I => ∑ i ∈ I, w i = (LSum[idx] : ℤ)),
          eeA (l5DecF n) (l5DecL n) P (∑ i ∈ I, φ i).val
        τ.arr aPhiRe idx = zenc E.w S.1 ∧ τ.arr aPhiIm idx = zenc E.w S.2) ∧
      (∀ y, y ∉ wr (l5BuildPhiC aSum aPhi aPhiRe aPhiIm rN) → τ.reg y = σ.reg y) ∧
      (∀ a, a ≠ aPhiRe → a ≠ aPhiIm → τ.arr a = σ.arr a) ∧ τ.pos = σ.pos := by
  intro w
  let F := l5DecF n; let L := l5DecL n
  have h1w : 1 < 2 ^ E.w := Nat.one_lt_two_pow (by clear * - hw; omega)
  have hN_w : LSum.length < 2 ^ E.w := lt_of_le_of_lt hL_le h2m_w
  -- 1. Zero `aPhiRe/Im[0..LSum.length)`
  let IZ : ℕ → St → Prop := fun i τ =>
    (∀ j < i, τ.arr aPhiRe j = zenc E.w 0 ∧ τ.arr aPhiIm j = zenc E.w 0) ∧
    (∀ a, a ≠ aPhiRe → a ≠ aPhiIm → τ.arr a = σ.arr a) ∧
    (∀ y, y ≠ l5I → τ.reg y = σ.reg y) ∧ τ.pos = σ.pos
  obtain ⟨τ0, cZ, dZ, hcZ, hIZ⟩ := rep_inv (E := E) (s := .seq (.sto aPhiRe (.r l5I) (.k 0)) (.sto aPhiIm (.r l5I) (.k 0)))
    (c := l5I) (n := rN) (σ := σ) (by rw [rN_eq]; exact hN_w) 15 IZ
    ⟨fun _ h => absurd h (Nat.not_lt_zero _), fun _ _ _ => rfl, fun _ _ => rfl, rfl⟩ (by
      intro i hi τ ⟨h0, ha, hr, hp⟩
      rw [rN_eq] at hi
      set τa := τ.set l5I i
      have hiA : E.A * (i + 1) ≤ 2 ^ (E.w - 1) := le_trans (Nat.mul_le_mul_left _ (by clear * - hi; omega)) hAN
      have s1 := den_sto_eq (E := E) (σ := τa) (a := aPhiRe) (i := .r l5I) (v := .k 0) (x := i) (y := 0)
        (by simp [sf]) (by simp [sf]) (ev_r' (by simp [τa]) (lt_trans hi hN_w)) (ev_k (Nat.two_pow_pos _)) hiA
      set τb := τa.setA aPhiRe i 0
      have s2 := den_sto_eq (E := E) (σ := τb) (a := aPhiIm) (i := .r l5I) (v := .k 0) (x := i) (y := 0)
        (by simp [sf]) (by simp [sf]) (ev_r' (by simp [τb, τa]) (lt_trans hi hN_w)) (ev_k (Nat.two_pow_pos _)) hiA
      set τc := τb.setA aPhiIm i 0
      refine ⟨τc, _, den_seq s1 s2, by simp only [ecost, cc_zero]; decide, ?_, ?_, ?_, by simp [τc, τb, τa, hp]⟩
      · intro j hj
        by_cases hji : j = i
        · subst hji; simp [τc, τb, haReIm, zenc]
        · have hjlt : j < i := by clear * - hj hji; omega
          simp [τc, τb, τa, hji, (h0 j hjlt).1, (h0 j hjlt).2]
      · intro a h1 h2; funext k; simp [τc, τb, τa, h1, h2]; exact congrFun (ha a h1 h2) k
      · intro y hy; simp [τc, τb, τa, hy, hr y hy])
  rw [rN_eq] at dZ hcZ hIZ
  set σ1 := τ0.set l5I LSum.length
  have h1_reg : ∀ y, y ≠ l5I → σ1.reg y = σ.reg y := fun y hy => by simp [σ1, hy, hIZ.2.2.1 y hy]
  -- 2. Set `bN := rN`, `bS := m + 1`
  set σ2 := σ1.set bN LSum.length
  have dBN : den E (.asg bN (.r rN)) σ1 = (.ok σ2, 2) :=
    al_asg rfl (by simp [ev, h1_reg rN hrN_ne, rN_eq, Nat.mod_eq_of_lt hN_w])
  set σ3 := σ2.set bS (m + 1)
  have hm1_w : m + 1 < 2 ^ E.w := lt_of_le_of_lt (Nat.lt_two_pow_self) h2m_w
  have dBS : den E (.asg bS (.bin .add (.r l5m) (.k 1))) σ2 = (.ok σ3, 6) := by
    simpa [ecost, cc] using al_asg (E := E) (σ := σ2) (x := bS) (e := .bin .add (.r l5m) (.k 1)) (v := m + 1) rfl (by
      simp only [ev, σ2, St.set_reg, show l5m ≠ bN by decide, ↓reduceIte, h1_reg l5m (by decide), rm,
        Nat.mod_eq_of_lt (by clear * - hm1_w; omega : m < 2 ^ E.w), Nat.mod_eq_of_lt h1w]
      rw [opv_add hm1_w, Nat.mod_eq_of_lt hm1_w])
  -- 3. Loop `mask ∈ [0, 2^m)`
  let partSum : ℕ → ℕ → ℤ × ℤ := fun t idx =>
    ∑ mask ∈ (range t).filter (fun mask => blkMaskSum c (blk * m) m mask = LSum.getD idx 0),
      eeA F L P (∑ i ∈ maskFin n (blk * m) m mask, φ i).val
  let IM : ℕ → St → Prop := fun t τ =>
    (∀ idx < LSum.length, τ.arr aPhiRe idx = zenc E.w (partSum t idx).1 ∧ τ.arr aPhiIm idx = zenc E.w (partSum t idx).2) ∧
    (∀ a, a ≠ aPhiRe → a ≠ aPhiIm → τ.arr a = σ.arr a) ∧
    (∀ r ∈ [l5m, l5Base, l5PowM, fF, fQ, fH, fL, fP, bN, bS], τ.reg r = σ3.reg r) ∧ τ.pos = σ.pos
  have hIM0 : IM 0 σ3 := ⟨fun idx hidx => by
      simp only [partSum, range_zero, filter_empty, sum_empty]; exact hIZ.1 idx hidx,
    fun a h1 h2 => by exact hIZ.2.1 a h1 h2, fun _ _ => rfl, hIZ.2.2.2⟩
  have h3_regs : σ3.reg l5m = m ∧ σ3.reg l5Base = blk * m ∧ σ3.reg l5PowM = 2 ^ m ∧
      σ3.reg fF = F ∧ σ3.reg fQ = 2 ^ F ∧ σ3.reg fH = 2 ^ (E.w - 1) ∧ σ3.reg fL = L ∧
      σ3.reg fP = P ∧ σ3.reg bN = LSum.length ∧ σ3.reg bS = m + 1 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      first | (simp [σ3, σ2]; done) | (simp only [σ3, σ2, St.set_reg]; rw [if_neg (by decide), if_neg (by decide), h1_reg _ (by decide)]; first | exact rm | exact rBase | exact rPowM | exact hx.rF | exact hx.rQ | exact hx.rH | exact hx.rL | exact rP)
  have hL_le_sort : LSum.Pairwise (· ≤ ·) := hL_lt.imp (fun h => le_of_lt h)
  obtain ⟨τEnd, cM, hdM, hcM, hIMEnd⟩ := rep_inv (E := E) (s := l5BuildPhiOne aSum aPhi aPhiRe aPhiIm)
    (c := l5I) (n := l5PowM) (σ := σ3) (by rw [h3_regs.2.2.1]; exact h2m_w)
    (98 * m + 103 * L + 195) IM hIM0 (by
      intro mask hmask τ ⟨hTab, ha, hpers, hp⟩
      rw [h3_regs.2.2.1] at hmask
      set τa := τ.set l5I mask
      have hpers_a : ∀ r ∈ [l5m, l5Base, l5PowM, fF, fQ, fH, fL, fP, bN, bS], τa.reg r = σ3.reg r := fun r hr => by
        have hne : r ≠ l5I := by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
        simp [τa, hne, hpers r hr]
      -- Step A: `l5PhiMaskEval aPhi`
      obtain ⟨τb, cb, db, hcb, rUb, reXb, hfrb, hab, hpb⟩ :=
        l5PhiMaskEval_den aPhi n m (blk * m) W P mask c φ τa
          hw hbm hP0 hW_w h2P hn_w (lt_trans hmask h2m_w) hAn hSumW
          ((hpers_a l5m (by simp)).trans h3_regs.1) ((hpers_a l5Base (by simp)).trans h3_regs.2.1)
          (by simp [τa]) ((hpers_a fP (by simp)).trans h3_regs.2.2.2.2.2.2.2.1)
          (fun j hj => by rw [show τa.arr aL5W = τ.arr aL5W from rfl, ha aL5W haW.1 haW.2]; exact hArrW j hj)
          (fun j hj => by rw [show τa.arr aPhi = τ.arr aPhi from rfl, ha aPhi haP.1 haP.2]; exact hArrPhi j hj)
      have hEval_pres : ∀ r ∈ [fF, fQ, fH, fL, fP, bN, bS], r ∉ wr (l5PhiMaskEval aPhi) := by
        intro r hr
        have heq : wr (l5PhiMaskEval aPhi) = wr (l5PhiMaskEval 3) := by simp [l5PhiMaskEval, l5PhiBitStep, wr]
        rw [heq]
        have h0 : ([fF, fQ, fH, fL, fP, bN, bS]).all (fun x => decide (x ∉ wr (l5PhiMaskEval 3))) = true := by decide +kernel
        exact of_decide_eq_true (List.all_eq_true.mp h0 r hr)
      -- Step B: `bV := l5U; bsC aSum`
      set u := blkMaskSum c (blk * m) m mask
      have hu_lt : u < 2 ^ E.w := lt_of_le_of_lt (l5_blkMaskSum_le c hbm hSumW) hW_w
      set τc := τb.set bV u
      have dc : den E (.asg bV (.r l5U)) τb = (.ok τc, 2) :=
        al_asg rfl (by simp [ev, rUb, Nat.mod_eq_of_lt hu_lt])
      have hu_mem : u ∈ LSum := by
        rw [hL_mem u, mem_sumSet]
        refine ⟨maskFin n (blk * m) m mask, maskFin_subset_blockFin n m blk mask, ?_⟩
        have h1 := l5_blkMaskSum_eq_maskFin (base := blk * m) (len := m) (mask := mask) c hbm
        exact_mod_cast h1.symm
      obtain ⟨idx, hidx, hLidx⟩ := List.getElem_of_mem hu_mem
      have hfilt_idx : (LSum.filter (· < u)).length = idx := by rw [← hLidx]; exact sorted_lt_index hL_lt hidx
      obtain ⟨τd, cd, dd, hcd, rLod, hfrd, had, hpd⟩ :=
        bs_den aSum LSum u (m + 1) τc hA hw hAN
          (fun i hi => by rw [show τc.arr aSum = τb.arr aSum from rfl, hab, show τa.arr aSum = τ.arr aSum from rfl, ha aSum haSum.1 haSum.2]; exact hArrSum i hi)
          hL_le_sort
          (by simp only [τc, St.set_reg, show bN ≠ bV by decide, ↓reduceIte, hfrb bN (hEval_pres bN (by simp)), hpers_a bN (by simp), h3_regs.2.2.2.2.2.2.2.2.1])
          (by simp [τc]) hu_lt
          (by simp only [τc, St.set_reg, show bS ≠ bV by decide, ↓reduceIte, hfrb bS (hEval_pres bS (by simp)), hpers_a bS (by simp), h3_regs.2.2.2.2.2.2.2.2.2])
          hm1_w (lt_of_le_of_lt hL_le (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self m)))
      rw [hfilt_idx] at rLod
      -- Step C: `eeC aL5Re aL5Im`
      have hxd : FixH E τd F L := by
        refine ⟨hx.hF, hx.hL, hx.hLF, hx.hw, ?_, ?_, ?_, ?_⟩
        · rw [hfrd fF (by decide) (by decide) (by decide) (by decide)]
          simp only [τc, St.set_reg, show fF ≠ bV by decide, ↓reduceIte]
          rw [hfrb fF (hEval_pres fF (by simp)), hpers_a fF (by simp)]; exact h3_regs.2.2.2.1
        · rw [hfrd fQ (by decide) (by decide) (by decide) (by decide)]
          simp only [τc, St.set_reg, show fQ ≠ bV by decide, ↓reduceIte]
          rw [hfrb fQ (hEval_pres fQ (by simp)), hpers_a fQ (by simp)]; exact h3_regs.2.2.2.2.1
        · rw [hfrd fH (by decide) (by decide) (by decide) (by decide)]
          simp only [τc, St.set_reg, show fH ≠ bV by decide, ↓reduceIte]
          rw [hfrb fH (hEval_pres fH (by simp)), hpers_a fH (by simp)]; exact h3_regs.2.2.2.2.2.1
        · rw [hfrd fL (by decide) (by decide) (by decide) (by decide)]
          simp only [τc, St.set_reg, show fL ≠ bV by decide, ↓reduceIte]
          rw [hfrb fL (hEval_pres fL (by simp)), hpers_a fL (by simp)]; exact h3_regs.2.2.2.2.2.2.1
      have hTd : TabP E aL5Re aL5Im F L τd := fun j hj => by
        rw [had, show τc.arr aL5Re = τb.arr aL5Re from rfl, show τc.arr aL5Im = τb.arr aL5Im from rfl, hab,
            show τa.arr aL5Re = τ.arr aL5Re from rfl, show τa.arr aL5Im = τ.arr aL5Im from rfl,
            ha aL5Re haTab.1 haTab.2.1, ha aL5Im haTab.2.2.1 haTab.2.2.2]
        exact hT j hj
      obtain ⟨τe, ce, de, hce, rez1, rez2, hfre, hae, hpe⟩ :=
        eeC_den E τd aL5Re aL5Im F L P (∑ i ∈ maskFin n (blk * m) m mask, φ i).val hxd hTd hAL
          (by rw [hfrd fP (by decide) (by decide) (by decide) (by decide)]; simp only [τc, St.set_reg, show fP ≠ bV by decide, ↓reduceIte]; rw [hfrb fP (hEval_pres fP (by simp)), hpers_a fP (by simp)]; exact h3_regs.2.2.2.2.2.2.2.1)
          hPL (by rw [hfrd eX (by decide) (by decide) (by decide) (by decide)]; simp [τc, reXb]) (ZMod.val_lt _)
      have hLo_e : τe.reg bLo = idx := by
        have hnot : bLo ∉ wr (eeC aL5Re aL5Im) := by decide +kernel
        rw [hfre bLo hnot, rLod]
      -- Step D: store `aPhiRe/Im[bLo] += ez1/ez2`
      have hidx_w : idx < 2 ^ E.w := lt_trans hidx hN_w
      have hidx_A : E.A * (idx + 1) ≤ 2 ^ (E.w - 1) := le_trans (Nat.mul_le_mul_left _ (by clear * - hidx; omega)) hAN
      have hRe_e : τe.arr aPhiRe idx = zenc E.w (partSum mask idx).1 := by
        rw [hae, had, show τc.arr aPhiRe = τb.arr aPhiRe from rfl, hab]; exact (hTab idx hidx).1
      have hIm_e : τe.arr aPhiIm idx = zenc E.w (partSum mask idx).2 := by
        rw [hae, had, show τc.arr aPhiIm = τb.arr aPhiIm from rfl, hab]; exact (hTab idx hidx).2
      have dS1 := den_sto_eq (E := E) (σ := τe) (a := aPhiRe) (i := .r bLo) (v := .bin .add (.ld aPhiRe (.r bLo)) (.r ez1))
        (x := idx) (y := zenc E.w ((partSum mask idx).1 + (eeA F L P (∑ i ∈ maskFin n (blk * m) m mask, φ i).val).1))
        (by simp [sf]) (by simp [sf, ev, hLo_e, Nat.mod_eq_of_lt hidx_w, hidx_A]) (ev_r' hLo_e hidx_w)
        (by simp only [ev, hLo_e, Nat.mod_eq_of_lt hidx_w, hRe_e, rez1, Nat.mod_eq_of_lt (zenc_lt _ _)]; exact zenc_add E.w _ _)
        hidx_A
      set τf := τe.setA aPhiRe idx (zenc E.w ((partSum mask idx).1 + (eeA F L P (∑ i ∈ maskFin n (blk * m) m mask, φ i).val).1))
      have dS2 := den_sto_eq (E := E) (σ := τf) (a := aPhiIm) (i := .r bLo) (v := .bin .add (.ld aPhiIm (.r bLo)) (.r ez2))
        (x := idx) (y := zenc E.w ((partSum mask idx).2 + (eeA F L P (∑ i ∈ maskFin n (blk * m) m mask, φ i).val).2))
        (by simp [sf]) (by simp [sf, ev, τf, hLo_e, Nat.mod_eq_of_lt hidx_w, hidx_A]) (ev_r' (by simp [τf, hLo_e]) hidx_w)
        (by simp only [ev, τf, St.setA_reg, St.setA_arr, Ne.symm haReIm, false_and, ↓reduceIte, hLo_e,
              Nat.mod_eq_of_lt hidx_w, hIm_e, rez2, Nat.mod_eq_of_lt (zenc_lt _ _)]; exact zenc_add E.w _ _)
        hidx_A
      set τg := τf.setA aPhiIm idx (zenc E.w ((partSum mask idx).2 + (eeA F L P (∑ i ∈ maskFin n (blk * m) m mask, φ i).val).2))
      have dOne : den E (l5BuildPhiOne aSum aPhi aPhiRe aPhiIm) τa = (.ok τg, _) :=
        den_seq db (den_seq dc (den_seq dd (den_seq de (den_seq dS1 dS2))))
      refine ⟨τg, _, dOne, ?_, ?_, ?_, ?_, by simp [τg, τf, τc, τa, hpe, hpd, hpb, hp]⟩
      · simp only [ecost]; clear * - hcb hcd hce; omega
      · intro j hj
        have hpart_succ : partSum (mask + 1) j =
            if j = idx then partSum mask j + eeA F L P (∑ i ∈ maskFin n (blk * m) m mask, φ i).val else partSum mask j := by
          unfold partSum
          rw [Finset.range_add_one, Finset.filter_insert]
          have hnotm : mask ∉ (range mask).filter (fun mask' => blkMaskSum c (blk * m) m mask' = LSum.getD j 0) :=
            fun hm => Nat.lt_irrefl mask (mem_range.mp (mem_filter.mp hm).1)
          have hiff : blkMaskSum c (blk * m) m mask = LSum.getD j 0 ↔ j = idx := by
            rw [List.getD_eq_getElem _ _ hj]
            constructor
            · intro h; exact (List.Nodup.getElem_inj_iff hL_lt.nodup).mp (h.symm.trans hLidx.symm)
            · rintro rfl; exact hLidx.symm
          by_cases hji : j = idx
          · rw [if_pos (hiff.mpr hji), if_pos hji, Finset.sum_insert hnotm, add_comm]
          · rw [if_neg (mt hiff.mp hji), if_neg hji]
        rw [hpart_succ]
        by_cases hji : j = idx
        · subst hji; simp [τg, τf, haReIm]
        · simp [τg, τf, hji, hae, had, show τc.arr aPhiRe = τb.arr aPhiRe from rfl,
            show τc.arr aPhiIm = τb.arr aPhiIm from rfl, hab, show τa.arr aPhiRe = τ.arr aPhiRe from rfl,
            show τa.arr aPhiIm = τ.arr aPhiIm from rfl, (hTab j hj).1, (hTab j hj).2]
      · intro a h1 h2; funext k
        simp [τg, τf, h1, h2, hae, had, show τc.arr a = τb.arr a from rfl, hab, show τa.arr a = τ.arr a from rfl]
        exact congrFun (ha a h1 h2) k
      · intro r hr
        rw [den_frame (E := E) (l5BuildPhiOne aSum aPhi aPhiRe aPhiIm) τa τg (by rw [dOne]) r
          (by rw [wr_l5BuildPhiOne_indep]; exact l5BuildPhiOne_pres r hr)]
        exact hpers_a r hr)
  rw [h3_regs.2.2.1] at hdM hcM hIMEnd
  have hall : den E (l5BuildPhiC aSum aPhi aPhiRe aPhiIm rN) σ = (.ok (τEnd.set l5I (2 ^ m)), _) :=
    den_seq dZ (den_seq dBN (den_seq dBS hdM))
  have hM_le : 2 ^ m * (98 * m + 103 * l5DecL n + 195 + 3) ≤ 2 ^ m * (98 * m + 103 * l5DecL n + 200) :=
    Nat.mul_le_mul_left _ (by clear * - m n; omega)
  change cM ≤ 2 ^ m * (98 * m + 103 * l5DecL n + 195 + 3) + 3 at hcM
  refine ⟨τEnd.set l5I (2 ^ m), _, hall, by clear * - hcZ hcM hM_le; omega, ?_,
    fun y hy => den_frame (E := E) (l5BuildPhiC aSum aPhi aPhiRe aPhiIm rN) σ _ (by rw [hall]) y hy,
    fun a h1 h2 => hIMEnd.2.1 a h1 h2, hIMEnd.2.2.2⟩
  intro idx hidx
  have hEq := l5_sum_range_eq_powerset_filter hbm c LSum[idx] (fun I => eeA F L P (∑ i ∈ I, φ i).val)
  have hget : partSum (2 ^ m) idx =
      ∑ I ∈ (blockFin n m blk).powerset.filter (fun I => ∑ i ∈ I, w i = (LSum[idx] : ℤ)),
        eeA F L P (∑ i ∈ I, φ i).val := by
    unfold partSum; rw [List.getD_eq_getElem _ _ hidx]; exact hEq
  rw [← hget]; exact hIMEnd.1 idx hidx

/-- Accumulate `∑_{i ∈ maskFin n base len mask} φ i` into `eX` mod `P`. -/
private theorem l5MaskPhiAddC_den (aPhi rBase rLen n base len P mask : ℕ) [NeZero P]
    (φ : Fin n → ZMod P) (acc : ZMod P) (σ : St)
    (hw : 1 ≤ E.w) (hbn : base + len ≤ n) (hP0 : 0 < P) (h2P : 2 * P < 2 ^ E.w)
    (hn_w : n < 2 ^ E.w) (hmask_w : mask < 2 ^ E.w) (hAn : E.A * n ≤ 2 ^ (E.w - 1))
    (hrBase_ne : rBase ≠ l5J ∧ rBase ≠ eX ∧ rBase ≠ l5V)
    (hrLen_ne : rLen ≠ l5J ∧ rLen ≠ eX ∧ rLen ≠ l5V)
    (rB : σ.reg rBase = base) (rL : σ.reg rLen = len) (rP : σ.reg fP = P)
    (rV : σ.reg l5V = mask) (reX : σ.reg eX = acc.val)
    (hArrPhi : ∀ j (h : j < n), σ.arr aPhi j = (φ ⟨j, h⟩).val) :
    ∃ τ c_st, den E (l5MaskPhiAddC aPhi rBase rLen) σ = (.ok τ, c_st) ∧
      c_st ≤ 35 * len + 5 ∧
      τ.reg eX = (acc + ∑ i ∈ maskFin n base len mask, φ i).val ∧
      (∀ y, y ≠ l5J → y ≠ eX → y ≠ l5V → τ.reg y = σ.reg y) ∧ τ.arr = σ.arr ∧ τ.pos = σ.pos := by
  have h1w : 1 < 2 ^ E.w := Nat.one_lt_two_pow (by clear * - hw; omega)
  have hPw : P < 2 ^ E.w := by clear * - h2P; omega
  let I : ℕ → St → Prop := fun j τ =>
    τ.reg eX = (acc + l5MaskPhiPart φ base mask j).val ∧
    τ.reg l5V = mask / 2 ^ j ∧
    (∀ y, y ≠ l5J → y ≠ eX → y ≠ l5V → τ.reg y = σ.reg y) ∧ τ.arr = σ.arr ∧ τ.pos = σ.pos
  have hI0 : I 0 σ := ⟨by simp [reX, l5MaskPhiPart], by simp [rV], fun _ _ _ _ => rfl, rfl, rfl⟩
  obtain ⟨τ, cL, dL, hcL, hIEnd⟩ := rep_inv (E := E)
    (s := .seq (.asg eX (.bin .rem (.bin .add (.r eX) (.bin .mul (.bin .and (.r l5V) (.k 1)) (.ld aPhi (.bin .add (.r rBase) (.r l5J))))) (.r fP)))
               (.asg l5V (.bin .shr (.r l5V) (.k 1))))
    (c := l5J) (n := rLen) (σ := σ) (by rw [rL]; clear * - hbn hn_w; omega) 32 I hI0 (by
      intro j hj τ ⟨heX, hV, hfr, ha, hp⟩
      rw [rL] at hj
      have hj_n : base + j < n := by clear * - hbn hj; omega
      have hAj : E.A * (base + j + 1) ≤ 2 ^ (E.w - 1) := le_trans (Nat.mul_le_mul_left _ (by clear * - hj_n; omega)) hAn
      have hVj_w : mask / 2 ^ j < 2 ^ E.w := lt_of_le_of_lt (Nat.div_le_self _ _) hmask_w
      have hbit_eq : (mask / 2 ^ j) &&& 1 = if mask.testBit j then 1 else 0 := by
        rw [← Nat.shiftRight_eq_div_pow]; exact l5_shr_and_one mask j
      set b := if mask.testBit j then 1 else 0
      set τ0 := τ.set l5J j
      have hBase0 : τ0.reg rBase = base := by simp [τ0, hrBase_ne.1, hfr rBase hrBase_ne.1 hrBase_ne.2.1 hrBase_ne.2.2, rB]
      have hP0_τ : τ0.reg fP = P := by simp [τ0, hfr fP (by decide) (by decide) (by decide), rP]
      have hphi_lt : (φ ⟨base + j, hj_n⟩).val < P := ZMod.val_lt _
      have hacc_lt : (acc + l5MaskPhiPart φ base mask j).val < P := ZMod.val_lt _
      have hnext_phi : ((acc + l5MaskPhiPart φ base mask j).val + b * (φ ⟨base + j, hj_n⟩).val) % P =
          (acc + l5MaskPhiPart φ base mask (j + 1)).val := by
        rw [l5MaskPhiPart_succ φ base mask j hj_n, ← add_assoc]
        have h1 : (((acc + l5MaskPhiPart φ base mask j).val + b * (φ ⟨base + j, hj_n⟩).val : ℕ) : ZMod P).val =
            ((acc + l5MaskPhiPart φ base mask j).val + b * (φ ⟨base + j, hj_n⟩).val) % P := by
          rw [ZMod.val_natCast]
        rw [← h1]; congr 1; dsimp only [b]; split_ifs <;> simp
      set τ1 := τ0.set eX (acc + l5MaskPhiPart φ base mask (j + 1)).val
      have hsf1 : sf E τ0 (.bin .rem (.bin .add (.r eX) (.bin .mul (.bin .and (.r l5V) (.k 1)) (.ld aPhi (.bin .add (.r rBase) (.r l5J))))) (.r fP)) = true := by
        simp only [sf, ev, hBase0, τ0, St.set_reg, ↓reduceIte,
          Nat.mod_eq_of_lt (by clear * - hbn hn_w; omega : base < 2 ^ E.w),
          Nat.mod_eq_of_lt (by clear * - hj_n hn_w; omega : j < 2 ^ E.w), Bool.true_and, Bool.and_true]
        rw [opv_add (by clear * - hj_n hn_w; omega)]
        exact decide_eq_true hAj
      have hbit_opv : opv E.w .and (mask / 2 ^ j) 1 = b := by simp only [opv, hbit_eq]
      have s1 := al_asg (E := E) (σ := τ0) (x := eX)
        (e := .bin .rem (.bin .add (.r eX) (.bin .mul (.bin .and (.r l5V) (.k 1)) (.ld aPhi (.bin .add (.r rBase) (.r l5J))))) (.r fP))
        (v := (acc + l5MaskPhiPart φ base mask (j + 1)).val) hsf1 (by
          have hBase0' : τ0.reg rBase = base := hBase0
          have hP0_τ' : τ0.reg fP = P := hP0_τ
          have heX0' : τ0.reg eX = (acc + l5MaskPhiPart φ base mask j).val := by simp [τ0, heX]
          have hV0' : τ0.reg l5V = mask / 2 ^ j := by simp [τ0, hV]
          have hJ0' : τ0.reg l5J = j := by simp [τ0]
          have hArr0' : τ0.arr aPhi = σ.arr aPhi := ha ▸ rfl
          simp only [ev, hBase0', hP0_τ', heX0', hV0', hJ0', hArr0',
            Nat.mod_eq_of_lt (lt_trans hacc_lt hPw), Nat.mod_eq_of_lt hVj_w,
            Nat.mod_eq_of_lt h1w, Nat.mod_eq_of_lt (by clear * - hbn hn_w; omega : base < 2 ^ E.w),
            Nat.mod_eq_of_lt (by clear * - hj_n hn_w; omega : j < 2 ^ E.w), Nat.mod_eq_of_lt hPw, hbit_opv]
          have hidx_add : opv E.w .add base j = base + j := opv_add (by clear * - hj_n hn_w; omega)
          rw [hidx_add, hArrPhi (base + j) hj_n]
          have hbmul : b * (φ ⟨base + j, hj_n⟩).val < 2 ^ E.w := by dsimp only [b]; split_ifs <;> (clear * - hphi_lt hPw; omega)
          have hbadd : (acc + l5MaskPhiPart φ base mask j).val + b * (φ ⟨base + j, hj_n⟩).val < 2 ^ E.w := by
            dsimp only [b]; split_ifs <;> (clear * - hacc_lt hphi_lt h2P; omega)
          rw [opv_mul hbmul, opv_add hbadd, opv_rem, hnext_phi, Nat.mod_eq_of_lt (lt_trans (ZMod.val_lt _) hPw)])
      set τ2 := τ1.set l5V (mask / 2 ^ (j + 1))
      have s2 : den E (.asg l5V (.bin .shr (.r l5V) (.k 1))) τ1 = (.ok τ2, _) :=
        al_asg rfl (by
          simp only [ev, τ1, τ0, St.set_reg, show l5V ≠ eX by decide, show l5V ≠ l5J by decide, ↓reduceIte,
            hV, Nat.mod_eq_of_lt hVj_w, Nat.mod_eq_of_lt h1w, opv_shr, Nat.shiftRight_eq_div_pow, pow_one,
            Nat.div_div_eq_div_mul, ← pow_succ]
          exact Nat.mod_eq_of_lt (lt_of_le_of_lt (Nat.div_le_self _ _) hmask_w))
      refine ⟨τ2, _, den_seq s1 s2, by simp only [ecost, cc_one]; decide,
        by simp [τ2, τ1], by simp [τ2],
        fun y h1 h2 h3 => by simp [τ2, τ1, τ0, h1, h2, h3, hfr y h1 h2 h3],
        by simp [τ2, τ1, τ0, ha], by simp [τ2, τ1, τ0, hp]⟩)
  rw [rL] at dL hcL hIEnd
  refine ⟨τ.set l5J len, _, dL, by clear * - hcL; omega,
    by simp [hIEnd.1, l5MaskPhiPart_eq_maskFin φ hbn],
    fun y h1 h2 h3 => by simp [h1, hIEnd.2.2.1 y h1 h2 h3],
    hIEnd.2.2.2.1, hIEnd.2.2.2.2⟩

/-- First half of `l5SumOneC_den`: unpack `aL5FndDD[idx]`, compute phase sum & `eeC`. -/
private theorem l5SumOnePre_den (aPhi n m blkM P : ℕ) [NeZero P]
    (φ : Fin n → ZMod P) (LA LB L' : List ℕ) (idx : ℕ) (σ : St)
    (hw : 2 ≤ E.w) (hm3 : 3 * m ≤ n) (hbm : blkM * m + m ≤ n)
    (hP0 : 0 < P) (hPL : P * 2 ^ l5DecL n < 2 ^ E.w) (h2P : 2 * P < 2 ^ E.w)
    (hn_w : n < 2 ^ E.w)
    (hAL : E.A * (l5DecL n + 2) ≤ 2 ^ (E.w - 1)) (hAn : E.A * n ≤ 2 ^ (E.w - 1))
    (hAL' : E.A * (L'.length + 1) ≤ 2 ^ (E.w - 1))
    (hidx : idx < L'.length) (hidx_w : idx < 2 ^ E.w)
    (hCw_w : L'[idx] < 2 ^ E.w) (hCw_val : ClWordValid n m LA LB L'[idx])
    (hLA_le : LA.length ≤ 2 ^ m) (hLB_le : LB.length ≤ 2 ^ m)
    (h2m_w : 2 ^ m < 2 ^ E.w) (h2f_w : 2 ^ (n - 3 * m) < 2 ^ E.w)
    (hx : FixH E σ (l5DecF n) (l5DecL n)) (hT : TabP E aL5Re aL5Im (l5DecF n) (l5DecL n) σ)
    (rP : σ.reg fP = P) (rm : σ.reg l5m = m) (rf : σ.reg l5f = n - 3 * m)
    (rPowM : σ.reg l5PowM = 2 ^ m) (rPowF : σ.reg l5PowF = 2 ^ (n - 3 * m))
    (rBase : σ.reg l5Base = blkM * m) (rJ6 : σ.reg l5J6 = 3 * m) (hrI : σ.reg l5I = idx)
    (hArrFnd : ArrL aL5FndDD L' σ) (hArrPhi : ∀ j (h : j < n), σ.arr aPhi j = (φ ⟨j, h⟩).val) :
    let cw := L'[idx]
    let f := n - 3 * m
    let bM := cw % 2 ^ f
    let zM := (cw / 2 ^ f) % 2 ^ m
    let vIdx := ((cw / 2 ^ f) / 2 ^ m) % 2 ^ m
    let uIdx := ((cw / 2 ^ f) / 2 ^ m) / 2 ^ m
    let phSum : ZMod P := (∑ i ∈ maskFin n (blkM * m) m zM, φ i) + (∑ i ∈ maskFin n (3 * m) f bM, φ i)
    let eZ := eeA (l5DecF n) (l5DecL n) P phSum.val
    ∃ τ c_st, den E (l5SumOnePre aPhi) σ = (.ok τ, c_st) ∧
      c_st ≤ 35 * n + 103 * l5DecL n + 95 ∧
      τ.reg l5J9 = vIdx ∧ τ.reg l5J10 = uIdx ∧
      τ.reg ez1 = zenc E.w eZ.1 ∧ τ.reg ez2 = zenc E.w eZ.2 ∧
      (∀ r ∈ [fQ, fH, dR1, dR2], τ.reg r = σ.reg r) ∧
      τ.arr = σ.arr ∧ τ.pos = σ.pos := by
  intro cw f bM zM vIdx uIdx phSum eZ
  let F := l5DecF n; let L := l5DecL n
  let q1 := cw / 2 ^ f; let q2 := q1 / 2 ^ m
  have hCw_w' : cw < 2 ^ E.w := hCw_w
  have hq1_w : q1 < 2 ^ E.w := lt_of_le_of_lt (Nat.div_le_self _ _) hCw_w'
  have hq2_w : q2 < 2 ^ E.w := lt_of_le_of_lt (Nat.div_le_self _ _) hq1_w
  have hbM_w : bM < 2 ^ E.w := lt_trans (Nat.mod_lt _ (Nat.two_pow_pos f)) h2f_w
  have hzM_w : zM < 2 ^ E.w := lt_trans (Nat.mod_lt _ (Nat.two_pow_pos m)) h2m_w
  have hv_lt : vIdx < LB.length := hCw_val.1
  have hu_lt : uIdx < LA.length := hCw_val.2
  have hv_w : vIdx < 2 ^ E.w := lt_trans (lt_of_lt_of_le hv_lt hLB_le) h2m_w
  have hu_w : uIdx < 2 ^ E.w := lt_trans (lt_of_lt_of_le hu_lt hLA_le) h2m_w
  have hidx_A : E.A * (idx + 1) ≤ 2 ^ (E.w - 1) := le_trans (Nat.mul_le_mul_left _ (by clear * - hidx; omega)) hAL'
  set σ1 := σ.set l5U cw
  have d1 : den E (.asg l5U (.ld aL5FndDD (.r l5I))) σ = (.ok σ1, 5) := by
    simpa [ecost] using al_asg (E := E) (σ := σ) (x := l5U) (e := .ld aL5FndDD (.r l5I)) (v := cw)
      (by simp [sf, ev, hrI, Nat.mod_eq_of_lt hidx_w, hidx_A])
      (by simp [ev, hrI, Nat.mod_eq_of_lt hidx_w, hArrFnd idx hidx, Nat.mod_eq_of_lt hCw_w]; rfl)
  set σ2 := σ1.set l5J7 bM
  have d2 : den E (.asg l5J7 (.bin .rem (.r l5U) (.r l5PowF))) σ1 = (.ok σ2, 4) := by
    simpa [ecost] using al_asg (E := E) (σ := σ1) (x := l5J7) (e := .bin .rem (.r l5U) (.r l5PowF)) (v := bM) rfl
      (by simp only [ev, σ1, St.set_reg, ↓reduceIte, show l5PowF ≠ l5U by decide, rPowF,
            Nat.mod_eq_of_lt hCw_w', Nat.mod_eq_of_lt h2f_w, opv_rem]
          exact Nat.mod_eq_of_lt hbM_w)
  set σ3 := σ2.set l5V q1
  have d3 : den E (.asg l5V (.bin .div (.r l5U) (.r l5PowF))) σ2 = (.ok σ3, 4) := by
    simpa [ecost] using al_asg (E := E) (σ := σ2) (x := l5V) (e := .bin .div (.r l5U) (.r l5PowF)) (v := q1) rfl
      (by simp only [ev, σ2, σ1, St.set_reg, show l5U ≠ l5J7 by decide, show l5PowF ≠ l5J7 by decide,
            show l5PowF ≠ l5U by decide, ↓reduceIte, rPowF, Nat.mod_eq_of_lt hCw_w', Nat.mod_eq_of_lt h2f_w, opv_div]
          exact Nat.mod_eq_of_lt hq1_w)
  set σ4 := σ3.set l5J8 zM
  have d4 : den E (.asg l5J8 (.bin .rem (.r l5V) (.r l5PowM))) σ3 = (.ok σ4, 4) := by
    simpa [ecost] using al_asg (E := E) (σ := σ3) (x := l5J8) (e := .bin .rem (.r l5V) (.r l5PowM)) (v := zM) rfl
      (by simp only [ev, σ3, σ2, σ1, St.set_reg, show l5PowM ≠ l5V by decide, show l5PowM ≠ l5J7 by decide,
            show l5PowM ≠ l5U by decide, ↓reduceIte, rPowM, Nat.mod_eq_of_lt hq1_w, Nat.mod_eq_of_lt h2m_w, opv_rem]
          exact Nat.mod_eq_of_lt hzM_w)
  set σ5 := σ4.set l5V q2
  have d5 : den E (.asg l5V (.bin .div (.r l5V) (.r l5PowM))) σ4 = (.ok σ5, 4) := by
    simpa [ecost] using al_asg (E := E) (σ := σ4) (x := l5V) (e := .bin .div (.r l5V) (.r l5PowM)) (v := q2) rfl
      (by simp only [ev, σ4, σ3, σ2, σ1, St.set_reg, show l5V ≠ l5J8 by decide, show l5PowM ≠ l5J8 by decide,
            show l5PowM ≠ l5V by decide, show l5PowM ≠ l5J7 by decide, show l5PowM ≠ l5U by decide, ↓reduceIte,
            rPowM, Nat.mod_eq_of_lt hq1_w, Nat.mod_eq_of_lt h2m_w, opv_div]
          exact Nat.mod_eq_of_lt hq2_w)
  set σ6 := σ5.set l5J9 vIdx
  have d6 : den E (.asg l5J9 (.bin .rem (.r l5V) (.r l5PowM))) σ5 = (.ok σ6, 4) := by
    simpa [ecost] using al_asg (E := E) (σ := σ5) (x := l5J9) (e := .bin .rem (.r l5V) (.r l5PowM)) (v := vIdx) rfl
      (by simp only [ev, σ5, σ4, σ3, σ2, σ1, St.set_reg, show l5PowM ≠ l5V by decide, show l5PowM ≠ l5J8 by decide,
            show l5PowM ≠ l5J7 by decide, show l5PowM ≠ l5U by decide, ↓reduceIte,
            rPowM, Nat.mod_eq_of_lt hq2_w, Nat.mod_eq_of_lt h2m_w, opv_rem]
          exact Nat.mod_eq_of_lt hv_w)
  set σ7 := σ6.set l5J10 uIdx
  have d7 : den E (.asg l5J10 (.bin .div (.r l5V) (.r l5PowM))) σ6 = (.ok σ7, 4) := by
    simpa [ecost] using al_asg (E := E) (σ := σ6) (x := l5J10) (e := .bin .div (.r l5V) (.r l5PowM)) (v := uIdx) rfl
      (by simp only [ev, σ6, σ5, σ4, σ3, σ2, σ1, St.set_reg, show l5V ≠ l5J9 by decide, show l5PowM ≠ l5J9 by decide,
            show l5PowM ≠ l5V by decide, show l5PowM ≠ l5J8 by decide, show l5PowM ≠ l5J7 by decide,
            show l5PowM ≠ l5U by decide, ↓reduceIte, rPowM, Nat.mod_eq_of_lt hq2_w, Nat.mod_eq_of_lt h2m_w, opv_div]
          exact Nat.mod_eq_of_lt hu_w)
  set σ8 := σ7.set eX 0
  have d8 : den E (.asg eX (.k 0)) σ7 = (.ok σ8, 2) := by simp [den, ev, sf, ecost, σ8]
  set σ9 := σ8.set l5V zM
  have d9 : den E (.asg l5V (.r l5J8)) σ8 = (.ok σ9, 2) :=
    al_asg rfl (by simp [ev, σ8, σ7, σ6, σ5, σ4, Nat.mod_eq_of_lt hzM_w])
  obtain ⟨σ10, c10, d10, hc10, reX10, hfr10, ha10, hp10⟩ :=
    l5MaskPhiAddC_den aPhi l5Base l5m n (blkM * m) m P zM φ 0 σ9
      (by clear * - hw; omega) hbm hP0 h2P hn_w hzM_w hAn
      ⟨by decide, by decide, by decide⟩ ⟨by decide, by decide, by decide⟩
      (by simp [σ9, σ8, σ7, σ6, σ5, σ4, σ3, σ2, σ1, rBase])
      (by simp [σ9, σ8, σ7, σ6, σ5, σ4, σ3, σ2, σ1, rm])
      (by simp [σ9, σ8, σ7, σ6, σ5, σ4, σ3, σ2, σ1, rP])
      (by simp [σ9]) (by simp [σ9, σ8]) hArrPhi
  set σ11 := σ10.set l5V bM
  have rJ7_10 : σ10.reg l5J7 = bM := by
    rw [hfr10 l5J7 (by decide) (by decide) (by decide)]; simp [σ9, σ8, σ7, σ6, σ5, σ4, σ3, σ2]
  have d11 : den E (.asg l5V (.r l5J7)) σ10 = (.ok σ11, 2) :=
    al_asg rfl (by simp [ev, rJ7_10, Nat.mod_eq_of_lt hbM_w])
  have h10_orig : ∀ r, r ∉ [l5U, l5V, l5J, eX, l5J7, l5J8, l5J9, l5J10] → σ10.reg r = σ.reg r := fun r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    rw [hfr10 r hr.2.2.1 hr.2.2.2.1 hr.2.1]
    simp [σ9, σ8, σ7, σ6, σ5, σ4, σ3, σ2, σ1, hr.1, hr.2.1, hr.2.2.2.1, hr.2.2.2.2.1, hr.2.2.2.2.2.1,
          hr.2.2.2.2.2.2.1, hr.2.2.2.2.2.2.2]
  obtain ⟨σ12, c12, d12, hc12, reX12, hfr12, ha12, hp12⟩ :=
    l5MaskPhiAddC_den aPhi l5J6 l5f n (3 * m) f P bM φ (0 + ∑ i ∈ maskFin n (blkM * m) m zM, φ i) σ11
      (by clear * - hw; omega) (by clear * - hm3; omega) hP0 h2P hn_w hbM_w hAn
      ⟨by decide, by decide, by decide⟩ ⟨by decide, by decide, by decide⟩
      (by simp [σ11, h10_orig l5J6 (by decide), rJ6])
      (by simp [σ11, h10_orig l5f (by decide), rf]; rfl)
      (by simp [σ11, h10_orig fP (by decide), rP])
      (by simp [σ11]) (by simp [σ11, reX10]) (by rw [show σ11.arr aPhi = σ10.arr aPhi from rfl, ha10]; exact hArrPhi)
  have h12_orig : ∀ r, r ∉ [l5U, l5V, l5J, eX, l5J7, l5J8, l5J9, l5J10] → σ12.reg r = σ.reg r := fun r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    rw [hfr12 r hr.2.2.1 hr.2.2.2.1 hr.2.1]; simp [σ11, hr.2.1]; exact h10_orig r (by simp [hr])
  have rJ9_12 : σ12.reg l5J9 = vIdx := by
    rw [hfr12 l5J9 (by decide) (by decide) (by decide)]; simp only [σ11, St.set_reg, show l5J9 ≠ l5V by decide, ↓reduceIte]
    rw [hfr10 l5J9 (by decide) (by decide) (by decide)]; simp [σ9, σ8, σ7, σ6]
  have rJ10_12 : σ12.reg l5J10 = uIdx := by
    rw [hfr12 l5J10 (by decide) (by decide) (by decide)]; simp only [σ11, St.set_reg, show l5J10 ≠ l5V by decide, ↓reduceIte]
    rw [hfr10 l5J10 (by decide) (by decide) (by decide)]; simp [σ9, σ8, σ7]
  rw [zero_add] at reX12
  have hx12 : FixH E σ12 F L :=
    ⟨hx.hF, hx.hL, hx.hLF, hx.hw, (h12_orig fF (by decide)).trans hx.rF, (h12_orig fQ (by decide)).trans hx.rQ,
      (h12_orig fH (by decide)).trans hx.rH, (h12_orig fL (by decide)).trans hx.rL⟩
  have ha12_eq : σ12.arr = σ.arr := ha12.trans ha10
  obtain ⟨σ13, c13, d13, hc13, rez1, rez2, hfr13, ha13, hp13⟩ :=
    eeC_den E σ12 aL5Re aL5Im F L P phSum.val hx12 (hT.of_arr ha12_eq) hAL
      ((h12_orig fP (by decide)).trans rP) hPL reX12 (ZMod.val_lt _)
  have hEE_pres : ∀ r ∈ [fQ, fH, l5J9, l5J10, dR1, dR2], r ∉ wr (eeC aL5Re aL5Im) := by
    intro r hr
    have h0 : ([fQ, fH, l5J9, l5J10, dR1, dR2]).all (fun x => decide (x ∉ wr (eeC aL5Re aL5Im))) = true := by decide +kernel
    exact of_decide_eq_true (List.all_eq_true.mp h0 r hr)
  have dPre : den E (l5SumOnePre aPhi) σ = (.ok σ13, _) :=
    den_seq d1 (den_seq d2 (den_seq d3 (den_seq d4 (den_seq d5 (den_seq d6 (den_seq d7
      (den_seq d8 (den_seq d9 (den_seq d10 (den_seq d11 (den_seq d12 d13)))))))))))
  refine ⟨σ13, _, dPre, ?_,
    (hfr13 l5J9 (hEE_pres l5J9 (by simp))).trans rJ9_12,
    (hfr13 l5J10 (hEE_pres l5J10 (by simp))).trans rJ10_12, rez1, rez2, ?_,
    ha13.trans ha12_eq, by simp [hp13, hp12, σ11, hp10, σ9, σ8, σ7, σ6, σ5, σ4, σ3, σ2, σ1]⟩
  · have hmf : m + f ≤ n := by clear * - hm3; omega
    change c13 ≤ 103 * l5DecL n + 30 at hc13
    clear * - hc10 hc12 hc13 hmf; omega
  · intro r hr
    rw [hfr13 r (hEE_pres r (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr ⊢; rcases hr with rfl|rfl|rfl|rfl <;> simp))]
    exact h12_orig r (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl|rfl|rfl|rfl <;> decide)

/-- One iteration of `l5SumOneC`: unpack `aL5FndDD[i]`, compute `l5ClassTermR`, add to `(dR1, dR2)`. -/
private theorem l5SumOneC_den (aPhi n m blkM P : ℕ) [NeZero P]
    (c : ℕ → ℕ) (φ : Fin n → ZMod P) (LA LB L' : List ℕ) (acc : ℤ × ℤ) (idx : ℕ) (σ : St)
    (hw : 2 ≤ E.w) (hm3 : 3 * m ≤ n) (hbm : blkM * m + m ≤ n)
    (hbpA : (bpOf n m (fun i => (c i.val : ℤ))).A = blockFin n m (if blkM = 0 then 1 else 0))
    (hbpB : (bpOf n m (fun i => (c i.val : ℤ))).B = blockFin n m (if blkM = 2 then 1 else 2))
    (hP0 : 0 < P) (hPL : P * 2 ^ l5DecL n < 2 ^ E.w) (h2P : 2 * P < 2 ^ E.w)
    (hn_w : n < 2 ^ E.w) (h2mF_w : 2 ^ (2 * m + 2 * l5DecF n + 5) < 2 ^ (E.w - 2))
    (hAL : E.A * (l5DecL n + 2) ≤ 2 ^ (E.w - 1)) (hAn : E.A * n ≤ 2 ^ (E.w - 1))
    (hAN_A : E.A * (LA.length + 1) ≤ 2 ^ (E.w - 1)) (hAN_B : E.A * (LB.length + 1) ≤ 2 ^ (E.w - 1))
    (hAL' : E.A * (L'.length + 1) ≤ 2 ^ (E.w - 1))
    (hidx : idx < L'.length) (hidx_w : idx < 2 ^ E.w)
    (hCw_w : L'[idx] < 2 ^ E.w) (hCw_val : ClWordValid n m LA LB L'[idx])
    (hLA_le : LA.length ≤ 2 ^ m) (hLB_le : LB.length ≤ 2 ^ m)
    (h2m_w : 2 ^ m < 2 ^ E.w) (h2f_w : 2 ^ (n - 3 * m) < 2 ^ E.w)
    (hx : FixH E σ (l5DecF n) (l5DecL n)) (hT : TabP E aL5Re aL5Im (l5DecF n) (l5DecL n) σ)
    (rP : σ.reg fP = P) (rm : σ.reg l5m = m) (rf : σ.reg l5f = n - 3 * m)
    (rPowM : σ.reg l5PowM = 2 ^ m) (rPowF : σ.reg l5PowF = 2 ^ (n - 3 * m))
    (rBase : σ.reg l5Base = blkM * m) (rJ6 : σ.reg l5J6 = 3 * m)
    (hrI : σ.reg l5I = idx) (rR1 : σ.reg dR1 = zenc E.w acc.1) (rR2 : σ.reg dR2 = zenc E.w acc.2)
    (hArrFnd : ArrL aL5FndDD L' σ) (hArrPhi : ∀ j (h : j < n), σ.arr aPhi j = (φ ⟨j, h⟩).val)
    (hPhiA : ∀ u (hu : u < LA.length),
      let w : Fin n → ℤ := fun i => (c i.val : ℤ)
      let S := l5PhiAR n P w φ (bpOf n m w) (LA[u] : ℤ)
      σ.arr aL5PhiARe u = zenc E.w S.1 ∧ σ.arr aL5PhiAIm u = zenc E.w S.2)
    (hPhiB : ∀ v (hv : v < LB.length),
      let w : Fin n → ℤ := fun i => (c i.val : ℤ)
      let S := l5PhiBR n P w φ (bpOf n m w) (LB[v] : ℤ)
      σ.arr aL5PhiBRe v = zenc E.w S.1 ∧ σ.arr aL5PhiBIm v = zenc E.w S.2) :
    let w : Fin n → ℤ := fun i => (c i.val : ℤ)
    let term := l5ClassTermR n P w φ (bpOf n m w) (decodeClWord n m blkM LA LB L'[idx])
    ∃ τ c_st, den E (l5SumOneC aPhi) σ = (.ok τ, c_st) ∧
      c_st ≤ 35 * n + 103 * l5DecL n + 260 ∧
      τ.reg dR1 = zenc E.w (acc.1 + term.1) ∧ τ.reg dR2 = zenc E.w (acc.2 + term.2) ∧
      (∀ y, y ∉ wr (l5SumOneC aPhi) → τ.reg y = σ.reg y) ∧ τ.arr = σ.arr ∧ τ.pos = σ.pos := by
  intro w term
  let F := l5DecF n; let L := l5DecL n
  let cw := L'[idx]; let f := n - 3 * m
  let bM := cw % 2 ^ f; let zM := (cw / 2 ^ f) % 2 ^ m
  let vIdx := ((cw / 2 ^ f) / 2 ^ m) % 2 ^ m; let uIdx := ((cw / 2 ^ f) / 2 ^ m) / 2 ^ m
  let phSum : ZMod P := (∑ i ∈ maskFin n (blkM * m) m zM, φ i) + (∑ i ∈ maskFin n (3 * m) f bM, φ i)
  obtain ⟨σ13, cPre, dPre, hcPre, rJ9_13, rJ10_13, rez1, rez2, hpres13, ha13_eq, hp13⟩ :=
    l5SumOnePre_den aPhi n m blkM P φ LA LB L' idx σ hw hm3 hbm hP0 hPL h2P hn_w hAL hAn hAL'
      hidx hidx_w hCw_w hCw_val hLA_le hLB_le h2m_w h2f_w hx hT rP rm rf rPowM rPowF rBase rJ6 hrI hArrFnd hArrPhi
  change σ13.reg l5J9 = vIdx at rJ9_13
  change σ13.reg l5J10 = uIdx at rJ10_13
  have hv_lt : vIdx < LB.length := hCw_val.1
  have hu_lt : uIdx < LA.length := hCw_val.2
  have hv_w : vIdx < 2 ^ E.w := lt_trans (lt_of_lt_of_le hv_lt hLB_le) h2m_w
  have hu_w : uIdx < 2 ^ E.w := lt_trans (lt_of_lt_of_le hu_lt hLA_le) h2m_w
  -- 4. Load `Φ_A[uIdx], Φ_B[vIdx]`
  set pA := l5PhiAR n P w φ (bpOf n m w) (LA[uIdx] : ℤ)
  set phiB := l5PhiBR n P w φ (bpOf n m w) (LB[vIdx] : ℤ)
  set eZ := eeA F L P phSum.val
  have hu_A : E.A * (uIdx + 1) ≤ 2 ^ (E.w - 1) := le_trans (Nat.mul_le_mul_left _ (by clear * - hu_lt; omega)) hAN_A
  have hv_A : E.A * (vIdx + 1) ≤ 2 ^ (E.w - 1) := le_trans (Nat.mul_le_mul_left _ (by clear * - hv_lt; omega)) hAN_B
  set σ14 := σ13.set l5J0 (zenc E.w pA.1)
  have d14 : den E (.asg l5J0 (.ld aL5PhiARe (.r l5J10))) σ13 = (.ok σ14, 5) := by
    simpa [ecost] using al_asg (E := E) (σ := σ13) (x := l5J0) (e := .ld aL5PhiARe (.r l5J10)) (v := zenc E.w pA.1)
      (by simp [sf, ev, rJ10_13, Nat.mod_eq_of_lt hu_w, hu_A])
      (by simp [ev, rJ10_13, Nat.mod_eq_of_lt hu_w, ha13_eq, (hPhiA uIdx hu_lt).1, Nat.mod_eq_of_lt (zenc_lt _ _)]; rfl)
  set σ15 := σ14.set l5J1 (zenc E.w pA.2)
  have d15 : den E (.asg l5J1 (.ld aL5PhiAIm (.r l5J10))) σ14 = (.ok σ15, 5) := by
    simpa [ecost] using al_asg (E := E) (σ := σ14) (x := l5J1) (e := .ld aL5PhiAIm (.r l5J10)) (v := zenc E.w pA.2)
      (by simp [sf, ev, σ14, rJ10_13, Nat.mod_eq_of_lt hu_w, hu_A])
      (by simp [ev, σ14, rJ10_13, Nat.mod_eq_of_lt hu_w, ha13_eq, (hPhiA uIdx hu_lt).2, Nat.mod_eq_of_lt (zenc_lt _ _)]; rfl)
  set σ16 := σ15.set l5J2 (zenc E.w phiB.1)
  have d16 : den E (.asg l5J2 (.ld aL5PhiBRe (.r l5J9))) σ15 = (.ok σ16, 5) := by
    simpa [ecost] using al_asg (E := E) (σ := σ15) (x := l5J2) (e := .ld aL5PhiBRe (.r l5J9)) (v := zenc E.w phiB.1)
      (by simp [sf, ev, σ15, σ14, rJ9_13, Nat.mod_eq_of_lt hv_w, hv_A])
      (by simp [ev, σ15, σ14, rJ9_13, Nat.mod_eq_of_lt hv_w, ha13_eq, (hPhiB vIdx hv_lt).1, Nat.mod_eq_of_lt (zenc_lt _ _)]; rfl)
  set σ17 := σ16.set l5J3 (zenc E.w phiB.2)
  have d17 : den E (.asg l5J3 (.ld aL5PhiBIm (.r l5J9))) σ16 = (.ok σ17, 5) := by
    simpa [ecost] using al_asg (E := E) (σ := σ16) (x := l5J3) (e := .ld aL5PhiBIm (.r l5J9)) (v := zenc E.w phiB.2)
      (by simp [sf, ev, σ16, σ15, σ14, rJ9_13, Nat.mod_eq_of_lt hv_w, hv_A])
      (by simp [ev, σ16, σ15, σ14, rJ9_13, Nat.mod_eq_of_lt hv_w, ha13_eq, (hPhiB vIdx hv_lt).2, Nat.mod_eq_of_lt (zenc_lt _ _)]; rfl)
  -- 5. Two wide complex fixed-point multiplications via `cmulWideC_den`
  have h2F_pos : (0 : ℤ) < 2 ^ F := pow_pos (by norm_num) _
  have h2F1_nonneg : (0 : ℤ) ≤ 2 ^ (F + 1) := pow_nonneg (by norm_num) _
  have h2mF1_nonneg : (0 : ℤ) ≤ 2 ^ (m + F + 1) := pow_nonneg (by norm_num) _
  have hpA_bd : |pA.1| ≤ 2 ^ (m + F + 1) ∧ |pA.2| ≤ 2 ^ (m + F + 1) := by
    have h1 := l5_sum_pair_abs_le ((bpOf n m w).A.powerset.filter (fun I => ∑ i ∈ I, w i = (LA[uIdx] : ℤ)))
      (fun I => eeA F L P (∑ i ∈ I, φ i).val) (2 ^ (F + 1)) (fun _ _ => l5_eeA_coord_le n P _)
    have hcard : ((bpOf n m w).A.powerset.filter (fun I => ∑ i ∈ I, w i = (LA[uIdx] : ℤ))).card ≤ 2 ^ m := by
      have hAcard : (bpOf n m w).A.card = m := (bpOf_props hm3 w).1
      calc _ ≤ (bpOf n m w).A.powerset.card := card_filter_le _ _
        _ = 2 ^ m := by rw [card_powerset, hAcard]
    have hpow : ((2 ^ m : ℕ) : ℤ) * 2 ^ (F + 1) = 2 ^ (m + F + 1) := by push_cast; rw [← pow_add, add_assoc]
    have hcardZ : (((bpOf n m w).A.powerset.filter (fun I => ∑ i ∈ I, w i = (LA[uIdx] : ℤ))).card : ℤ) ≤ 2 ^ m := by
      exact_mod_cast hcard
    exact ⟨h1.1.trans (by rw [← hpow]; exact mul_le_mul_of_nonneg_right hcardZ h2F1_nonneg),
           h1.2.trans (by rw [← hpow]; exact mul_le_mul_of_nonneg_right hcardZ h2F1_nonneg)⟩
  have hpB_bd : |phiB.1| ≤ 2 ^ (m + F + 1) ∧ |phiB.2| ≤ 2 ^ (m + F + 1) := by
    have h1 := l5_sum_pair_abs_le ((bpOf n m w).B.powerset.filter (fun J => ∑ j ∈ J, w j = (LB[vIdx] : ℤ)))
      (fun J => eeA F L P (∑ j ∈ J, φ j).val) (2 ^ (F + 1)) (fun _ _ => l5_eeA_coord_le n P _)
    have hcard : ((bpOf n m w).B.powerset.filter (fun J => ∑ j ∈ J, w j = (LB[vIdx] : ℤ))).card ≤ 2 ^ m := by
      have hBcard : (bpOf n m w).B.card = m := (bpOf_props hm3 w).2.1
      calc _ ≤ (bpOf n m w).B.powerset.card := card_filter_le _ _
        _ = 2 ^ m := by rw [card_powerset, hBcard]
    have hpow : ((2 ^ m : ℕ) : ℤ) * 2 ^ (F + 1) = 2 ^ (m + F + 1) := by push_cast; rw [← pow_add, add_assoc]
    have hcardZ : (((bpOf n m w).B.powerset.filter (fun J => ∑ j ∈ J, w j = (LB[vIdx] : ℤ))).card : ℤ) ≤ 2 ^ m := by
      exact_mod_cast hcard
    exact ⟨h1.1.trans (by rw [← hpow]; exact mul_le_mul_of_nonneg_right hcardZ h2F1_nonneg),
           h1.2.trans (by rw [← hpow]; exact mul_le_mul_of_nonneg_right hcardZ h2F1_nonneg)⟩
  have hProd1 : (2 : ℤ) * (2 ^ (m + F + 1) * 2 ^ (m + F + 1)) < 2 ^ (E.w - 2) := by
    have hpow : (2 : ℤ) * (2 ^ (m + F + 1) * 2 ^ (m + F + 1)) = 2 ^ (2 * m + 2 * F + 3) := by
      rw [← pow_add, ← pow_succ']; congr 1; ring
    rw [hpow]
    have hlt : 2 ^ (2 * m + 2 * F + 3) < 2 ^ (2 * m + 2 * F + 5) :=
      Nat.pow_lt_pow_right (by decide) (by clear * - m F; omega)
    exact_mod_cast lt_trans hlt h2mF_w
  have hQ_lt : 2 ^ F < 2 ^ (E.w - 2) :=
    lt_trans (Nat.pow_lt_pow_right (by decide) (by clear * - m F; omega : F < 2 * m + 2 * F + 5)) h2mF_w
  have rQ17 : σ17.reg fQ = 2 ^ F := by
    simp only [σ17, σ16, σ15, σ14, St.set_reg, show fQ ≠ l5J3 by decide, show fQ ≠ l5J2 by decide,
      show fQ ≠ l5J1 by decide, show fQ ≠ l5J0 by decide, ↓reduceIte]
    exact (hpres13 fQ (by simp)).trans hx.rQ
  have rH17 : σ17.reg fH = 2 ^ (E.w - 1) := by
    simp only [σ17, σ16, σ15, σ14, St.set_reg, show fH ≠ l5J3 by decide, show fH ≠ l5J2 by decide,
      show fH ≠ l5J1 by decide, show fH ≠ l5J0 by decide, ↓reduceIte]
    exact (hpres13 fH (by simp)).trans hx.rH
  obtain ⟨c18, d18, hc18⟩ := cmulWideC_den σ17 l5J0 l5J1 l5J2 l5J3 l5J4 l5J5 F pA phiB (2 ^ (m + F + 1)) (2 ^ (m + F + 1))
    hw hQ_lt rQ17 rH17 (by simp [σ17, σ16, σ15, σ14]) (by simp [σ17, σ16, σ15]) (by simp [σ17, σ16]) (by simp [σ17])
    hpA_bd.1 hpA_bd.2 hpB_bd.1 hpB_bd.2 hProd1
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) ⟨by decide, by decide, by decide, by decide⟩ ⟨by decide, by decide, by decide, by decide⟩
    (by decide) (by decide)
  set pAB := cmulF F pA phiB
  set σ18 := (((σ17.set l5J4 (zenc E.w (pA.1 * phiB.1 - pA.2 * phiB.2))).set l5J5 (zenc E.w (pA.1 * phiB.2 + pA.2 * phiB.1))).set l5J0 (zenc E.w pAB.1)).set l5J1 (zenc E.w pAB.2)
  have hpAB_bd : |pAB.1| ≤ 2 ^ (2 * m + F + 3) ∧ |pAB.2| ≤ 2 ^ (2 * m + F + 3) := by
    have hmul_bd : |pA.1 * phiB.1 - pA.2 * phiB.2| ≤ 2 ^ (2 * m + F + 3) * 2 ^ F ∧
        |pA.1 * phiB.2 + pA.2 * phiB.1| ≤ 2 ^ (2 * m + F + 3) * 2 ^ F := by
      have hpow : (2 : ℤ) * (2 ^ (m + F + 1) * 2 ^ (m + F + 1)) = 2 ^ (2 * m + F + 3) * 2 ^ F := by
        rw [← pow_add, ← pow_succ', ← pow_add]; congr 1; ring
      have h1 : |pA.1 * phiB.1| ≤ 2 ^ (m + F + 1) * 2 ^ (m + F + 1) := by
        rw [abs_mul]; exact mul_le_mul hpA_bd.1 hpB_bd.1 (abs_nonneg _) h2mF1_nonneg
      have h2 : |pA.2 * phiB.2| ≤ 2 ^ (m + F + 1) * 2 ^ (m + F + 1) := by
        rw [abs_mul]; exact mul_le_mul hpA_bd.2 hpB_bd.2 (abs_nonneg _) h2mF1_nonneg
      have h3 : |pA.1 * phiB.2| ≤ 2 ^ (m + F + 1) * 2 ^ (m + F + 1) := by
        rw [abs_mul]; exact mul_le_mul hpA_bd.1 hpB_bd.2 (abs_nonneg _) h2mF1_nonneg
      have h4 : |pA.2 * phiB.1| ≤ 2 ^ (m + F + 1) * 2 ^ (m + F + 1) := by
        rw [abs_mul]; exact mul_le_mul hpA_bd.2 hpB_bd.1 (abs_nonneg _) h2mF1_nonneg
      exact ⟨(abs_sub _ _).trans (by linarith), (abs_add_le _ _).trans (by linarith)⟩
    exact ⟨l5_int_ediv_abs_le h2F_pos hmul_bd.1, l5_int_ediv_abs_le h2F_pos hmul_bd.2⟩
  have heZ_bd := l5_eeA_coord_le n P phSum.val
  have hProd2 : (2 : ℤ) * (2 ^ (2 * m + F + 3) * 2 ^ (F + 1)) < 2 ^ (E.w - 2) := by
    have hpow : (2 : ℤ) * (2 ^ (2 * m + F + 3) * 2 ^ (F + 1)) = 2 ^ (2 * m + 2 * F + 5) := by
      rw [← pow_add, ← pow_succ']; congr 1; ring
    rw [hpow]; exact_mod_cast h2mF_w
  obtain ⟨c19, d19, hc19⟩ := cmulWideC_den σ18 l5J0 l5J1 ez1 ez2 l5J4 l5J5 F pAB eZ (2 ^ (2 * m + F + 3)) (2 ^ (F + 1))
    hw hQ_lt (by simp [σ18, rQ17]) (by simp [σ18, rH17]) (by simp [σ18]) (by simp [σ18])
    (by simp [σ18, σ17, σ16, σ15, σ14, rez1]) (by simp [σ18, σ17, σ16, σ15, σ14, rez2])
    hpAB_bd.1 hpAB_bd.2 heZ_bd.1 heZ_bd.2 hProd2
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) ⟨by decide, by decide, by decide, by decide⟩ ⟨by decide, by decide, by decide, by decide⟩
    (by decide) (by decide)
  set pAll := cmulF F pAB eZ
  set σ19 := (((σ18.set l5J4 (zenc E.w (pAB.1 * eZ.1 - pAB.2 * eZ.2))).set l5J5 (zenc E.w (pAB.1 * eZ.2 + pAB.2 * eZ.1))).set l5J0 (zenc E.w pAll.1)).set l5J1 (zenc E.w pAll.2)
  have hpAll_eq : pAll = term := by
    simp only [pAll, pAB, pA, phiB, eZ, phSum, term, l5ClassTermR, decodeClWord]
    rw [List.getD_eq_getElem _ _ hu_lt, List.getD_eq_getElem _ _ hv_lt]
  -- 6. Accumulate `dR1 += l5J0`, `dR2 += l5J1`
  have rR1_19 : σ19.reg dR1 = zenc E.w acc.1 := by
    simp only [σ19, σ18, σ17, σ16, σ15, σ14, St.set_reg, show dR1 ≠ l5J1 by decide, show dR1 ≠ l5J0 by decide,
      show dR1 ≠ l5J5 by decide, show dR1 ≠ l5J4 by decide, show dR1 ≠ l5J3 by decide, show dR1 ≠ l5J2 by decide, ↓reduceIte]
    exact (hpres13 dR1 (by simp)).trans rR1
  have rR2_19 : σ19.reg dR2 = zenc E.w acc.2 := by
    simp only [σ19, σ18, σ17, σ16, σ15, σ14, St.set_reg, show dR2 ≠ l5J1 by decide, show dR2 ≠ l5J0 by decide,
      show dR2 ≠ l5J5 by decide, show dR2 ≠ l5J4 by decide, show dR2 ≠ l5J3 by decide, show dR2 ≠ l5J2 by decide, ↓reduceIte]
    exact (hpres13 dR2 (by simp)).trans rR2
  set σ20 := σ19.set dR1 (zenc E.w (acc.1 + pAll.1))
  have d20 : den E (.asg dR1 (.bin .add (.r dR1) (.r l5J0))) σ19 = (.ok σ20, 4) := by
    simpa [ecost] using al_asg (E := E) (σ := σ19) (x := dR1) (e := .bin .add (.r dR1) (.r l5J0))
      (v := zenc E.w (acc.1 + pAll.1)) rfl
      (by simp only [ev, rR1_19, σ19, St.set_reg, show l5J0 ≠ l5J1 by decide, ↓reduceIte,
            Nat.mod_eq_of_lt (zenc_lt _ _)]; rw [zenc_add, Nat.mod_eq_of_lt (zenc_lt _ _)])
  set σ21 := σ20.set dR2 (zenc E.w (acc.2 + pAll.2))
  have d21 : den E (.asg dR2 (.bin .add (.r dR2) (.r l5J1))) σ20 = (.ok σ21, 4) := by
    simpa [ecost] using al_asg (E := E) (σ := σ20) (x := dR2) (e := .bin .add (.r dR2) (.r l5J1))
      (v := zenc E.w (acc.2 + pAll.2)) rfl
      (by simp only [ev, σ20, St.set_reg, show dR2 ≠ dR1 by decide, show l5J1 ≠ dR1 by decide, ↓reduceIte, rR2_19,
            show σ19.reg l5J1 = zenc E.w pAll.2 by simp [σ19], Nat.mod_eq_of_lt (zenc_lt _ _)]
          rw [zenc_add, Nat.mod_eq_of_lt (zenc_lt _ _)])
  have dPost : den E l5SumOnePost σ13 = (.ok σ21, _) :=
    den_seq d14 (den_seq d15 (den_seq d16 (den_seq d17 (den_seq d18 (den_seq d19 (den_seq d20 d21))))))
  have hall : den E (l5SumOneC aPhi) σ = (.ok σ21, _) := den_seq dPre dPost
  refine ⟨σ21, _, hall, ?_, by rw [← hpAll_eq]; simp [σ21, σ20], by rw [← hpAll_eq]; simp [σ21],
    fun y hy => den_frame (E := E) (l5SumOneC aPhi) σ σ21 (by rw [hall]) y hy,
    by simp [σ21, σ20, σ19, σ18, σ17, σ16, σ15, σ14, ha13_eq],
    by simp [σ21, σ20, σ19, σ18, σ17, σ16, σ15, σ14, hp13]⟩
  clear * - hcPre hc18 hc19; omega

private theorem l5SumOneC_pres :
    ∀ r ∈ [l5m, l5f, l5PowM, l5PowF, l5Base, l5J6, fF, fQ, fH, fL, fP, oL],
      r ∉ wr (l5SumOneC 3) := by
  intro r hr
  have h0 : ([l5m, l5f, l5PowM, l5PowF, l5Base, l5J6, fF, fQ, fH, fL, fP, oL]).all
      (fun x => decide (x ∉ wr (l5SumOneC 3))) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp h0 r hr)

private theorem wr_l5SumOneC_indep (aPhi : ℕ) : wr (l5SumOneC aPhi) = wr (l5SumOneC 3) := by
  simp only [l5SumOneC, l5SumOnePre, l5MaskPhiAddC, eeC, expC, expB, cmulC, sdivC, wr]

/-- Deduplicate `aL5Fnd` into `aL5FndDD` and sum `l5ClassTermR` over the deduplicated alias classes. -/
private theorem l5SumClassesC_den (aPhi n m blkM P : ℕ) [NeZero P]
    (c : ℕ → ℕ) (φ : Fin n → ZMod P) (LA LB fnd : List ℕ) (σ : St)
    (hA : 1 ≤ E.A) (hw : 2 ≤ E.w) (hm3 : 3 * m ≤ n) (hblk_lt : blkM < 3)
    (hbpA : (bpOf n m (fun i => (c i.val : ℤ))).A = blockFin n m (if blkM = 0 then 1 else 0))
    (hbpB : (bpOf n m (fun i => (c i.val : ℤ))).B = blockFin n m (if blkM = 2 then 1 else 2))
    (hP0 : 0 < P) (hPL : P * 2 ^ l5DecL n < 2 ^ E.w) (h2P : 2 * P < 2 ^ E.w)
    (hn_w : n < 2 ^ E.w) (h2mF_w : 2 ^ (2 * m + 2 * l5DecF n + 5) < 2 ^ (E.w - 2))
    (hAL : E.A * (l5DecL n + 2) ≤ 2 ^ (E.w - 1)) (hAn : E.A * n ≤ 2 ^ (E.w - 1))
    (hAN_A : E.A * (LA.length + 1) ≤ 2 ^ (E.w - 1)) (hAN_B : E.A * (LB.length + 1) ≤ 2 ^ (E.w - 1))
    (hAfnd : E.A * (4 * fnd.length + 4) ≤ 2 ^ (E.w - 1)) (hfnd_w : fnd.length < 2 ^ E.w)
    (hLA_nd : LA.Nodup) (hLB_nd : LB.Nodup) (hLA_le : LA.length ≤ 2 ^ m) (hLB_le : LB.length ≤ 2 ^ m)
    (h2m_w : 2 ^ m < 2 ^ E.w) (h2f_w : 2 ^ (n - 3 * m) < 2 ^ E.w)
    (hFnd_val : ∀ cw ∈ fnd, ClWordValid n m LA LB cw ∧ cw < 2 ^ E.w)
    (hx : FixH E σ (l5DecF n) (l5DecL n)) (hT : TabP E aL5Re aL5Im (l5DecF n) (l5DecL n) σ)
    (rP : σ.reg fP = P) (rm : σ.reg l5m = m) (rf : σ.reg l5f = n - 3 * m)
    (rRM : σ.reg l5RM = blkM) (rPowM : σ.reg l5PowM = 2 ^ m) (rPowF : σ.reg l5PowF = 2 ^ (n - 3 * m))
    (rFnd : σ.reg l5Fnd = fnd.length)
    (hArrFnd : ArrL aL5Fnd fnd σ) (hArrPhi : ∀ j (h : j < n), σ.arr aPhi j = (φ ⟨j, h⟩).val)
    (haPhi_ne : aPhi ≠ aL5Fnd ∧ aPhi ≠ aL5FndDD)
    (hPhiA : ∀ u (hu : u < LA.length),
      let w : Fin n → ℤ := fun i => (c i.val : ℤ)
      let S := l5PhiAR n P w φ (bpOf n m w) (LA[u] : ℤ)
      σ.arr aL5PhiARe u = zenc E.w S.1 ∧ σ.arr aL5PhiAIm u = zenc E.w S.2)
    (hPhiB : ∀ v (hv : v < LB.length),
      let w : Fin n → ℤ := fun i => (c i.val : ℤ)
      let S := l5PhiBR n P w φ (bpOf n m w) (LB[v] : ℤ)
      σ.arr aL5PhiBRe v = zenc E.w S.1 ∧ σ.arr aL5PhiBIm v = zenc E.w S.2) :
    let w : Fin n → ℤ := fun i => (c i.val : ℤ)
    let A := fnd.toFinset.image (decodeClWord n m blkM LA LB)
    let S := l5SumR n P w φ (bpOf n m w) A
    ∃ τ c_st, den E (l5SumClassesC aPhi) σ = (.ok τ, c_st) ∧
      c_st ≤ 350 * (fnd.length * (Nat.log 2 fnd.length + 1) + 1) +
        fnd.length * (35 * n + 103 * l5DecL n + 265) + 40 ∧
      τ.reg dR1 = zenc E.w S.1 ∧ τ.reg dR2 = zenc E.w S.2 ∧
      (∀ y, y ∉ wr (l5SumClassesC aPhi) → τ.reg y = σ.reg y) ∧
      (∀ a, a ≠ aL5Fnd → a ≠ aL5FndDD → τ.arr a = σ.arr a) ∧ τ.pos = σ.pos := by
  intro w A S
  have hblk : (blkM + 1) * m ≤ n := le_trans (Nat.mul_le_mul_right m hblk_lt) hm3
  have hbm : blkM * m + m ≤ n := by rw [add_mul, one_mul] at hblk; exact hblk
  -- 1. `oN := l5Fnd; sortDD aL5Fnd aL5FndDD`
  set σ1 := σ.set oN fnd.length
  have d1 : den E (.asg oN (.r l5Fnd)) σ = (.ok σ1, 2) :=
    al_asg rfl (by simp [ev, rFnd, Nat.mod_eq_of_lt hfnd_w])
  obtain ⟨σ2, cS, hdS, hcS, ⟨L', hArrL', roL2, hL'lt, hL'mem⟩, hfrS, haS, hpS⟩ :=
    sortDD_den aL5Fnd aL5FndDD fnd σ1 (by decide) hA (by clear * - hw; omega) hAfnd hArrFnd (by simp [σ1])
  have hL'nd : L'.Nodup := hL'lt.nodup
  have hL'len_le : L'.length ≤ fnd.length := by
    have hsub : L'.toFinset ⊆ fnd.toFinset := fun x hx => List.mem_toFinset.mpr ((hL'mem x).mp (List.mem_toFinset.mp hx))
    calc L'.length = L'.toFinset.card := (List.toFinset_card_of_nodup hL'nd).symm
      _ ≤ fnd.toFinset.card := card_le_card hsub
      _ ≤ fnd.length := List.toFinset_card_le fnd
  have h2_orig : ∀ r, r ∉ [oN] → (r < oW ∨ oL < r) → σ2.reg r = σ.reg r := fun r h1 h2 => by
    rw [hfrS r h2]; simp [σ1, show r ≠ oN by simpa using h1]
  -- 2. `dR1 := 0; dR2 := 0; l5Base := l5RM * l5m; l5J6 := 3 * l5m`
  set σ3 := σ2.set dR1 0
  have d3 : den E (.asg dR1 (.k 0)) σ2 = (.ok σ3, 2) := by simp [den, ev, sf, ecost, σ3]
  set σ4 := σ3.set dR2 0
  have d4 : den E (.asg dR2 (.k 0)) σ3 = (.ok σ4, 2) := by simp [den, ev, sf, ecost, σ4]
  have h3w : 3 < 2 ^ E.w := lt_of_lt_of_le (by decide : 3 < 4) (Nat.pow_le_pow_right (n := 2) (by decide) hw)
  have hblk_lt_w : blkM < 2 ^ E.w := lt_trans hblk_lt h3w
  set σ5 := σ4.set l5Base (blkM * m)
  have d5 : den E (.asg l5Base (.bin .mul (.r l5RM) (.r l5m))) σ4 = (.ok σ5, 4) := by
    simpa [ecost] using al_asg (E := E) (σ := σ4) (x := l5Base) (e := .bin .mul (.r l5RM) (.r l5m)) (v := blkM * m) rfl (by
      simp only [ev, σ4, σ3, St.set_reg, show l5RM ≠ dR2 by decide, show l5RM ≠ dR1 by decide,
        show l5m ≠ dR2 by decide, show l5m ≠ dR1 by decide, ↓reduceIte,
        h2_orig l5RM (by decide) (by decide), h2_orig l5m (by decide) (by decide), rRM, rm,
        Nat.mod_eq_of_lt hblk_lt_w, Nat.mod_eq_of_lt (by clear * - hm3 hn_w; omega : m < 2 ^ E.w)]
      rw [opv_mul (by clear * - hbm hn_w; omega), Nat.mod_eq_of_lt (by clear * - hbm hn_w; omega)])
  set σ6 := σ5.set l5J6 (3 * m)
  have d6 : den E (.asg l5J6 (.bin .mul (.k 3) (.r l5m))) σ5 = (.ok σ6, _) :=
    al_asg rfl (by
      simp only [ev, σ5, σ4, σ3, St.set_reg, show l5m ≠ l5Base by decide, show l5m ≠ dR2 by decide,
        show l5m ≠ dR1 by decide, ↓reduceIte, h2_orig l5m (by decide) (by decide), rm,
        Nat.mod_eq_of_lt h3w, Nat.mod_eq_of_lt (by clear * - hm3 hn_w; omega : m < 2 ^ E.w)]
      rw [opv_mul (by clear * - hm3 hn_w; omega), Nat.mod_eq_of_lt (by clear * - hm3 hn_w; omega)])
  have hcc3 : cc 3 ≤ 5 := by rw [cc, show (3 : ℕ) / 2 = 1 by decide, cc_one]; decide
  -- 3. Loop `i ∈ [0, L'.length)` calling `l5SumOneC aPhi`
  let prefSum : ℕ → ℤ × ℤ := fun t =>
    ((L'.take t).map fun cw => l5ClassTermR n P w φ (bpOf n m w) (decodeClWord n m blkM LA LB cw)).sum
  let IS : ℕ → St → Prop := fun t τ =>
    τ.reg dR1 = zenc E.w (prefSum t).1 ∧ τ.reg dR2 = zenc E.w (prefSum t).2 ∧
    (∀ r ∈ [l5m, l5f, l5PowM, l5PowF, l5Base, l5J6, fF, fQ, fH, fL, fP, oL], τ.reg r = σ6.reg r) ∧
    τ.arr = σ2.arr ∧ τ.pos = σ.pos
  have hIS0 : IS 0 σ6 := ⟨by simp [σ6, σ5, σ4, σ3, prefSum, zenc], by simp [σ6, σ5, σ4, prefSum, zenc],
    fun _ _ => rfl, rfl, hpS⟩
  have h6_regs : σ6.reg l5m = m ∧ σ6.reg l5f = n - 3 * m ∧ σ6.reg l5PowM = 2 ^ m ∧
      σ6.reg l5PowF = 2 ^ (n - 3 * m) ∧ σ6.reg l5Base = blkM * m ∧ σ6.reg l5J6 = 3 * m ∧
      σ6.reg fF = l5DecF n ∧ σ6.reg fQ = 2 ^ l5DecF n ∧ σ6.reg fH = 2 ^ (E.w - 1) ∧
      σ6.reg fL = l5DecL n ∧ σ6.reg fP = P ∧ σ6.reg oL = L'.length := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      first | (simp [σ6, σ5, σ4, σ3, roL2]; done) |
        (simp only [σ6, σ5, σ4, σ3, St.set_reg];
         rw [if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide),
             h2_orig _ (by decide) (by decide)];
         first | exact rm | exact rf | exact rPowM | exact rPowF | exact hx.rF | exact hx.rQ | exact hx.rH | exact hx.rL | exact rP)
  have h6_arr_ne : ∀ a, a ≠ aL5Fnd → a ≠ aL5FndDD → σ2.arr a = σ.arr a := haS
  obtain ⟨τEnd, cLoop, dLoop, hcLoop, hISEnd⟩ := rep_inv (E := E) (s := l5SumOneC aPhi) (c := l5I) (n := oL) (σ := σ6)
    (by rw [h6_regs.2.2.2.2.2.2.2.2.2.2.2]; exact lt_of_le_of_lt hL'len_le hfnd_w)
    (35 * n + 103 * l5DecL n + 260) IS hIS0 (by
      intro i hi τ ⟨hR1, hR2, hpers, haτ, hpτ⟩
      rw [h6_regs.2.2.2.2.2.2.2.2.2.2.2] at hi
      set τ0 := τ.set l5I i
      have hpers0 : ∀ r ∈ [l5m, l5f, l5PowM, l5PowF, l5Base, l5J6, fF, fQ, fH, fL, fP, oL], τ0.reg r = σ6.reg r := fun r hr => by
        have hne : r ≠ l5I := by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
        simp [τ0, hne, hpers r hr]
      have hCw_mem : L'[i] ∈ fnd := (hL'mem _).mp (List.getElem_mem hi)
      have hCw_ok := hFnd_val L'[i] hCw_mem
      have hx0 : FixH E τ0 (l5DecF n) (l5DecL n) :=
        ⟨hx.hF, hx.hL, hx.hLF, hx.hw,
          (hpers0 fF (by simp)).trans h6_regs.2.2.2.2.2.2.1,
          (hpers0 fQ (by simp)).trans h6_regs.2.2.2.2.2.2.2.1,
          (hpers0 fH (by simp)).trans h6_regs.2.2.2.2.2.2.2.2.1,
          (hpers0 fL (by simp)).trans h6_regs.2.2.2.2.2.2.2.2.2.1⟩
      have hT0 : TabP E aL5Re aL5Im (l5DecF n) (l5DecL n) τ0 := fun j hj => by
        rw [show τ0.arr aL5Re = τ.arr aL5Re from rfl, show τ0.arr aL5Im = τ.arr aL5Im from rfl,
            haτ, h6_arr_ne aL5Re (by decide) (by decide), h6_arr_ne aL5Im (by decide) (by decide)]
        exact hT j hj
      obtain ⟨τ1, c1, dOne, hc1, rR1_1, rR2_1, hfr1, ha1, hp1⟩ :=
        l5SumOneC_den aPhi n m blkM P c φ LA LB L' (prefSum i) i τ0
          hw hm3 hbm hbpA hbpB hP0 hPL h2P hn_w h2mF_w hAL hAn hAN_A hAN_B
          (le_trans (Nat.mul_le_mul_left _ (by clear * - hL'len_le; omega)) hAfnd)
          hi (lt_of_lt_of_le hi (hL'len_le.trans hfnd_w.le)) hCw_ok.2 hCw_ok.1 hLA_le hLB_le h2m_w h2f_w
          hx0 hT0 ((hpers0 fP (by simp)).trans h6_regs.2.2.2.2.2.2.2.2.2.2.1)
          ((hpers0 l5m (by simp)).trans h6_regs.1) ((hpers0 l5f (by simp)).trans h6_regs.2.1)
          ((hpers0 l5PowM (by simp)).trans h6_regs.2.2.1) ((hpers0 l5PowF (by simp)).trans h6_regs.2.2.2.1)
          ((hpers0 l5Base (by simp)).trans h6_regs.2.2.2.2.1) ((hpers0 l5J6 (by simp)).trans h6_regs.2.2.2.2.2.1)
          (by simp [τ0]) (by simp [τ0, hR1]) (by simp [τ0, hR2])
          (fun j hj => by rw [show τ0.arr aL5FndDD = τ.arr aL5FndDD from rfl, haτ]; exact hArrL' j hj)
          (fun j hj => by rw [show τ0.arr aPhi = τ.arr aPhi from rfl, haτ, h6_arr_ne aPhi haPhi_ne.1 haPhi_ne.2]; exact hArrPhi j hj)
          (fun u hu => by rw [show τ0.arr aL5PhiARe = τ.arr aL5PhiARe from rfl, show τ0.arr aL5PhiAIm = τ.arr aL5PhiAIm from rfl,
            haτ, h6_arr_ne aL5PhiARe (by decide) (by decide), h6_arr_ne aL5PhiAIm (by decide) (by decide)]; exact hPhiA u hu)
          (fun v hv => by rw [show τ0.arr aL5PhiBRe = τ.arr aL5PhiBRe from rfl, show τ0.arr aL5PhiBIm = τ.arr aL5PhiBIm from rfl,
            haτ, h6_arr_ne aL5PhiBRe (by decide) (by decide), h6_arr_ne aL5PhiBIm (by decide) (by decide)]; exact hPhiB v hv)
      have hpref_succ : prefSum (i + 1) = prefSum i + l5ClassTermR n P w φ (bpOf n m w) (decodeClWord n m blkM LA LB L'[i]) := by
        unfold prefSum
        rw [List.take_succ_eq_append_getElem hi, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
      refine ⟨τ1, c1, dOne, hc1, by rw [hpref_succ]; exact rR1_1, by rw [hpref_succ]; exact rR2_1,
        fun r hr => by rw [hfr1 r (by rw [wr_l5SumOneC_indep]; exact l5SumOneC_pres r hr)]; exact hpers0 r hr,
        ha1.trans haτ, hp1.trans hpτ⟩)
  rw [h6_regs.2.2.2.2.2.2.2.2.2.2.2] at dLoop hcLoop hISEnd
  have hS_eq : prefSum L'.length = S := by
    unfold prefSum S l5SumR A
    rw [List.take_length]
    have hset_eq : fnd.toFinset = L'.toFinset := by
      ext x; simp only [List.mem_toFinset]; exact (hL'mem x).symm
    rw [hset_eq, Finset.sum_image]
    · rw [← List.sum_toFinset _ hL'nd]
    · intro x hx y hy heq
      exact decodeClWord_inj hm3 hblk hLA_nd hLB_nd hLB_le
        (hFnd_val x ((hL'mem x).mp (List.mem_toFinset.mp hx))).1
        (hFnd_val y ((hL'mem y).mp (List.mem_toFinset.mp hy))).1 heq
  have hall : den E (l5SumClassesC aPhi) σ = (.ok (τEnd.set l5I L'.length), _) :=
    den_seq d1 (den_seq hdS (den_seq d3 (den_seq d4 (den_seq d5 (den_seq d6 dLoop)))))
  have hLoop_le : L'.length * (35 * n + 103 * l5DecL n + 260 + 3) ≤ fnd.length * (35 * n + 103 * l5DecL n + 265) :=
    Nat.mul_le_mul hL'len_le (by clear * - n; omega)
  refine ⟨τEnd.set l5I L'.length, _, hall, ?_,
    by rw [← hS_eq]; simp [hISEnd.1], by rw [← hS_eq]; simp [hISEnd.2.1],
    fun y hy => den_frame (E := E) (l5SumClassesC aPhi) σ _ (by rw [hall]) y hy,
    fun a h1 h2 => by rw [show (τEnd.set l5I L'.length).arr a = τEnd.arr a from rfl, hISEnd.2.2.2.1]; exact haS a h1 h2,
    hISEnd.2.2.2.2⟩
  simp only [ecost]; clear * - hcS hcLoop hLoop_le hcc3; omega

/-! ## 6. Master Decision Execution Theorem `l5DecC_den` -/

private theorem l5DecInitC_pres :
    ∀ r ∈ [l5N, l5m, l5f, l5P, l5RM, l5NA, l5NB, l5PowM, l5PowF, l5Fnd, fH, dG, dA1, dA2],
      r ∉ wr l5DecInitC := by
  intro r hr
  have h0 : ([l5N, l5m, l5f, l5P, l5RM, l5NA, l5NB, l5PowM, l5PowF, l5Fnd, fH, dG, dA1, dA2]).all
      (fun x => decide (x ∉ wr l5DecInitC)) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp h0 r hr)

private theorem l5TabC_pres :
    ∀ r ∈ [l5N, l5m, l5f, l5P, l5RM, l5NA, l5NB, l5PowM, l5PowF, l5Fnd, fF, fQ, fH, fL, fP, dn, dG, dA1, dA2],
      r ∉ wr (tabC aL5Re aL5Im) := by
  intro r hr
  have h0 : ([l5N, l5m, l5f, l5P, l5RM, l5NA, l5NB, l5PowM, l5PowF, l5Fnd, fF, fQ, fH, fL, fP, dn, dG, dA1, dA2]).all
      (fun x => decide (x ∉ wr (tabC aL5Re aL5Im))) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp h0 r hr)

private theorem l5BuildPhiC_pres :
    ∀ r ∈ [l5N, l5m, l5f, l5P, l5RM, l5NA, l5NB, l5PowM, l5PowF, l5Fnd, fF, fQ, fH, fL, fP, dn, dG, dA1, dA2],
      r ∉ wr (l5BuildPhiC aL5SumA 3 aL5PhiARe aL5PhiAIm l5NA) ∧
      r ∉ wr (l5BuildPhiC aL5SumB 3 aL5PhiBRe aL5PhiBIm l5NB) := by
  intro r hr
  have h0 : ([l5N, l5m, l5f, l5P, l5RM, l5NA, l5NB, l5PowM, l5PowF, l5Fnd, fF, fQ, fH, fL, fP, dn, dG, dA1, dA2]).all
      (fun x => decide (x ∉ wr (l5BuildPhiC aL5SumA 3 aL5PhiARe aL5PhiAIm l5NA) ∧
        x ∉ wr (l5BuildPhiC aL5SumB 3 aL5PhiBRe aL5PhiBIm l5NB))) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp h0 r hr)

private theorem l5ZrC_pres :
    ∀ r ∈ [l5m, l5f, l5RM, l5PowM, l5PowF, l5Fnd, fF, fQ, fH, fL, fP],
      r ∉ wr l5ZrC := by
  intro r hr
  have h0 : ([l5m, l5f, l5RM, l5PowM, l5PowF, l5Fnd, fF, fQ, fH, fL, fP]).all
      (fun x => decide (x ∉ wr l5ZrC)) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp h0 r hr)

private theorem l5SumClassesC_pres :
    ∀ r ∈ [fQ, fH, dZ1, dZ2], r ∉ wr (l5SumClassesC 3) := by
  intro r hr
  have h0 : ([fQ, fH, dZ1, dZ2]).all (fun x => decide (x ∉ wr (l5SumClassesC 3))) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp h0 r hr)

private theorem wr_l5BuildPhiC_indep (aSum aPhi aPhiRe aPhiIm rN : ℕ) :
    wr (l5BuildPhiC aSum aPhi aPhiRe aPhiIm rN) = wr (l5BuildPhiC aL5SumA 3 aL5PhiARe aL5PhiAIm l5NA) := by
  simp only [l5BuildPhiC, l5BuildPhiOne, l5PhiMaskEval, l5PhiBitStep, bsC, bsBody, bsStep, eeC, expC, expB, cmulC, sdivC, wr]

private theorem wr_l5SumClassesC_indep (aPhi : ℕ) :
    wr (l5SumClassesC aPhi) = wr (l5SumClassesC 3) := by
  simp only [l5SumClassesC, l5SumOneC, l5SumOnePre, l5MaskPhiAddC, sortDD, sortC, eeC, expC, expB, cmulC, sdivC, wr]

private theorem l5_classTerm_abs_le (n m P : ℕ) [NeZero P] (hm3 : 3 * m ≤ n)
    (w : Fin n → ℤ) (φ : Fin n → ZMod P) (cl : AliasCl n) :
    let bp := bpOf n m w
    |(l5ClassTermR n P w φ bp cl).1| ≤ 2 ^ (2 * m + l5DecF n + 5) ∧
    |(l5ClassTermR n P w φ bp cl).2| ≤ 2 ^ (2 * m + l5DecF n + 5) := by
  intro bp
  let F := l5DecF n; let L := l5DecL n
  have h2F_pos : (0 : ℤ) < 2 ^ F := pow_pos (by norm_num) _
  have h2F1_nonneg : (0 : ℤ) ≤ 2 ^ (F + 1) := pow_nonneg (by norm_num) _
  have h2mF1_nonneg : (0 : ℤ) ≤ 2 ^ (m + F + 1) := pow_nonneg (by norm_num) _
  have h2mF3_nonneg : (0 : ℤ) ≤ 2 ^ (2 * m + F + 3) := pow_nonneg (by norm_num) _
  have hAcard : bp.A.card = m := (bpOf_props hm3 w).1
  have hBcard : bp.B.card = m := (bpOf_props hm3 w).2.1
  have hPA : |(l5PhiAR n P w φ bp cl.1).1| ≤ 2 ^ (m + F + 1) ∧ |(l5PhiAR n P w φ bp cl.1).2| ≤ 2 ^ (m + F + 1) := by
    have h1 := l5_sum_pair_abs_le (bp.A.powerset.filter (fun I => ∑ i ∈ I, w i = cl.1))
      (fun I => eeA F L P (∑ i ∈ I, φ i).val) (2 ^ (F + 1)) (fun _ _ => l5_eeA_coord_le n P _)
    have hc : ((bp.A.powerset.filter (fun I => ∑ i ∈ I, w i = cl.1)).card : ℤ) ≤ 2 ^ m := by
      exact_mod_cast (card_filter_le _ _).trans (by rw [card_powerset, hAcard])
    have hp : (2 : ℤ) ^ m * 2 ^ (F + 1) = 2 ^ (m + F + 1) := by rw [← pow_add, ← add_assoc]
    exact ⟨h1.1.trans (by rw [← hp]; exact mul_le_mul_of_nonneg_right hc h2F1_nonneg),
           h1.2.trans (by rw [← hp]; exact mul_le_mul_of_nonneg_right hc h2F1_nonneg)⟩
  have hPB : |(l5PhiBR n P w φ bp cl.2.1).1| ≤ 2 ^ (m + F + 1) ∧ |(l5PhiBR n P w φ bp cl.2.1).2| ≤ 2 ^ (m + F + 1) := by
    have h1 := l5_sum_pair_abs_le (bp.B.powerset.filter (fun J => ∑ j ∈ J, w j = cl.2.1))
      (fun J => eeA F L P (∑ j ∈ J, φ j).val) (2 ^ (F + 1)) (fun _ _ => l5_eeA_coord_le n P _)
    have hc : ((bp.B.powerset.filter (fun J => ∑ j ∈ J, w j = cl.2.1)).card : ℤ) ≤ 2 ^ m := by
      exact_mod_cast (card_filter_le _ _).trans (by rw [card_powerset, hBcard])
    have hp : (2 : ℤ) ^ m * 2 ^ (F + 1) = 2 ^ (m + F + 1) := by rw [← pow_add, ← add_assoc]
    exact ⟨h1.1.trans (by rw [← hp]; exact mul_le_mul_of_nonneg_right hc h2F1_nonneg),
           h1.2.trans (by rw [← hp]; exact mul_le_mul_of_nonneg_right hc h2F1_nonneg)⟩
  let pA := l5PhiAR n P w φ bp cl.1; let phiB := l5PhiBR n P w φ bp cl.2.1
  let pAB := cmulF F pA phiB; let eZ := eeA F L P ((∑ i ∈ cl.2.2.1, φ i) + (∑ i ∈ cl.2.2.2, φ i)).val
  have hpAB : |pAB.1| ≤ 2 ^ (2 * m + F + 3) ∧ |pAB.2| ≤ 2 ^ (2 * m + F + 3) := by
    have hpow : (2 : ℤ) * (2 ^ (m + F + 1) * 2 ^ (m + F + 1)) = 2 ^ (2 * m + F + 3) * 2 ^ F := by
      rw [← pow_add, ← pow_succ', ← pow_add]; congr 1; ring
    have h1 : |pA.1 * phiB.1| ≤ 2 ^ (m + F + 1) * 2 ^ (m + F + 1) := by rw [abs_mul]; exact mul_le_mul hPA.1 hPB.1 (abs_nonneg _) h2mF1_nonneg
    have h2 : |pA.2 * phiB.2| ≤ 2 ^ (m + F + 1) * 2 ^ (m + F + 1) := by rw [abs_mul]; exact mul_le_mul hPA.2 hPB.2 (abs_nonneg _) h2mF1_nonneg
    have h3 : |pA.1 * phiB.2| ≤ 2 ^ (m + F + 1) * 2 ^ (m + F + 1) := by rw [abs_mul]; exact mul_le_mul hPA.1 hPB.2 (abs_nonneg _) h2mF1_nonneg
    have h4 : |pA.2 * phiB.1| ≤ 2 ^ (m + F + 1) * 2 ^ (m + F + 1) := by rw [abs_mul]; exact mul_le_mul hPA.2 hPB.1 (abs_nonneg _) h2mF1_nonneg
    exact ⟨l5_int_ediv_abs_le h2F_pos ((abs_sub _ _).trans (by linarith)),
           l5_int_ediv_abs_le h2F_pos ((abs_add_le _ _).trans (by linarith))⟩
  have heZ := l5_eeA_coord_le n P ((∑ i ∈ cl.2.2.1, φ i) + (∑ i ∈ cl.2.2.2, φ i)).val
  have hpow2 : (2 : ℤ) * (2 ^ (2 * m + F + 3) * 2 ^ (F + 1)) = 2 ^ (2 * m + F + 5) * 2 ^ F := by
    rw [← pow_add, ← pow_succ', ← pow_add]; congr 1; ring
  have h1 : |pAB.1 * eZ.1| ≤ 2 ^ (2 * m + F + 3) * 2 ^ (F + 1) := by rw [abs_mul]; exact mul_le_mul hpAB.1 heZ.1 (abs_nonneg _) h2mF3_nonneg
  have h2 : |pAB.2 * eZ.2| ≤ 2 ^ (2 * m + F + 3) * 2 ^ (F + 1) := by rw [abs_mul]; exact mul_le_mul hpAB.2 heZ.2 (abs_nonneg _) h2mF3_nonneg
  have h3 : |pAB.1 * eZ.2| ≤ 2 ^ (2 * m + F + 3) * 2 ^ (F + 1) := by rw [abs_mul]; exact mul_le_mul hpAB.1 heZ.2 (abs_nonneg _) h2mF3_nonneg
  have h4 : |pAB.2 * eZ.1| ≤ 2 ^ (2 * m + F + 3) * 2 ^ (F + 1) := by rw [abs_mul]; exact mul_le_mul hpAB.2 heZ.1 (abs_nonneg _) h2mF3_nonneg
  exact ⟨l5_int_ediv_abs_le h2F_pos ((abs_sub _ _).trans (by linarith)),
         l5_int_ediv_abs_le h2F_pos ((abs_add_le _ _).trans (by linarith))⟩

private lemma l5DecInitC_den (n P : ℕ) (σ : St) (hw : 2 ≤ E.w)
    (h2P : 2 * P < 2 ^ E.w) (hn_w : 11 * n + 200 < 2 ^ E.w) (h2F_w : 2 * l5DecF n + 6 ≤ E.w)
    (rN : σ.reg l5N = n) (rP : σ.reg l5P = P) :
    ∃ σ1 c1, den E l5DecInitC σ = (.ok σ1, c1) ∧ c1 ≤ 150 ∧
      σ1.reg fF = l5DecF n ∧ σ1.reg fQ = 2 ^ l5DecF n ∧ σ1.reg fL = l5DecL n ∧
      σ1.reg fP = P ∧ σ1.reg dn = n ∧
      (∀ r ∈ [l5N, l5m, l5f, l5P, l5RM, l5NA, l5NB, l5PowM, l5PowF, l5Fnd, fH, dG, dA1, dA2], σ1.reg r = σ.reg r) ∧
      σ1.arr = σ.arr ∧ σ1.pos = σ.pos := by
  have h1w : 1 < 2 ^ E.w := Nat.one_lt_two_pow (by clear * - hw; omega)
  have hF_w : l5DecF n < 2 ^ E.w := by clear * - hn_w; unfold l5DecF; omega
  have h2F_lt : 2 ^ l5DecF n < 2 ^ E.w := Nat.pow_lt_pow_right (by decide) (by clear * - h2F_w; omega)
  have hcc : cc 10 ≤ 21 ∧ cc 11 ≤ 23 ∧ cc 20 ≤ 41 :=
    ⟨(cc_le 10).trans (by decide), (cc_le 11).trans (by decide), (cc_le 20).trans (by decide)⟩
  set σ1a := σ.set fF (l5DecF n)
  have d1a : den E (.asg fF (.bin .add (.bin .div (.bin .mul (.k 11) (.r l5N)) (.k 10)) (.k 20))) σ = (.ok σ1a, _) :=
    al_asg rfl (by
      simp only [ev, rN, Nat.mod_eq_of_lt (by clear * - hn_w; omega : 11 < 2 ^ E.w),
        Nat.mod_eq_of_lt (by clear * - hn_w; omega : n < 2 ^ E.w),
        Nat.mod_eq_of_lt (by clear * - hn_w; omega : 10 < 2 ^ E.w),
        Nat.mod_eq_of_lt (by clear * - hn_w; omega : 20 < 2 ^ E.w)]
      rw [opv_mul (by clear * - hn_w; omega), opv_div, opv_add (by clear * - hn_w; omega)]
      exact Nat.mod_eq_of_lt (by clear * - hn_w; omega))
  set σ1b := σ1a.set fQ (2 ^ l5DecF n)
  have d1b : den E (.asg fQ (.bin .shl (.k 1) (.r fF))) σ1a = (.ok σ1b, _) :=
    al_asg rfl (by
      simp only [ev, σ1a, St.set_reg, ↓reduceIte, Nat.mod_eq_of_lt h1w, Nat.mod_eq_of_lt hF_w]
      rw [opv_shl (by rw [one_mul]; exact h2F_lt), one_mul, Nat.mod_eq_of_lt h2F_lt])
  set σ1c := σ1b.set fL (l5DecL n)
  have d1c : den E (.asg fL (.bin .add (.r l5N) (.k 20))) σ1b = (.ok σ1c, _) :=
    al_asg rfl (by
      simp only [ev, σ1b, σ1a, St.set_reg, show l5N ≠ fQ by decide, show l5N ≠ fF by decide, ↓reduceIte, rN,
        Nat.mod_eq_of_lt (by clear * - hn_w; omega : n < 2 ^ E.w),
        Nat.mod_eq_of_lt (by clear * - hn_w; omega : 20 < 2 ^ E.w)]
      rw [opv_add (by clear * - hn_w; omega), Nat.mod_eq_of_lt (by clear * - hn_w; omega)]; rfl)
  set σ1d := σ1c.set fP P
  have d1d : den E (.asg fP (.r l5P)) σ1c = (.ok σ1d, 2) :=
    al_asg rfl (by
      simp only [ev, σ1c, σ1b, σ1a, St.set_reg, show l5P ≠ fL by decide, show l5P ≠ fQ by decide,
        show l5P ≠ fF by decide, ↓reduceIte, rP, Nat.mod_eq_of_lt (by clear * - h2P; omega : P < 2 ^ E.w)])
  set σ1 := σ1d.set dn n
  have d1e : den E (.asg dn (.r l5N)) σ1d = (.ok σ1, 2) :=
    al_asg rfl (by
      simp only [ev, σ1d, σ1c, σ1b, σ1a, St.set_reg, show l5N ≠ fP by decide, show l5N ≠ fL by decide,
        show l5N ≠ fQ by decide, show l5N ≠ fF by decide, ↓reduceIte, rN, Nat.mod_eq_of_lt (by clear * - hn_w; omega : n < 2 ^ E.w)])
  have d1 : den E l5DecInitC σ = (.ok σ1, _) := den_seq d1a (den_seq d1b (den_seq d1c (den_seq d1d d1e)))
  refine ⟨σ1, _, d1, ?_, by simp [σ1, σ1d, σ1c, σ1b, σ1a], by simp [σ1, σ1d, σ1c, σ1b],
    by simp [σ1, σ1d, σ1c], by simp [σ1, σ1d], by simp [σ1],
    fun r hr => den_frame (E := E) l5DecInitC σ σ1 (by rw [d1]) r (l5DecInitC_pres r hr), rfl, rfl⟩
  simp only [ecost, cc_one]
  clear * - hcc; omega

private lemma l5DecC_post_den (aPhi n m blkM P G : ℕ) [NeZero P]
    (c : ℕ → ℕ) (φ : Fin n → ZMod P) (A : ℤ × ℤ) (LA LB fnd : List ℕ) (σ4 : St)
    (hA : 1 ≤ E.A) (hw : 2 ≤ E.w) (haPhi : aPhi < 100)
    (hm3 : 3 * m ≤ n) (hblk_lt : blkM < 3)
    (hblkM_eq : blkM = bpMIdx n m (fun i => (c i.val : ℤ)))
    (hbpA : (bpOf n m (fun i => (c i.val : ℤ))).A = blockFin n m (if blkM = 0 then 1 else 0))
    (hbpB : (bpOf n m (fun i => (c i.val : ℤ))).B = blockFin n m (if blkM = 2 then 1 else 2))
    (hbpM : (bpOf n m (fun i => (c i.val : ℤ))).M = blockFin n m blkM)
    (hP0 : 0 < P) (hG_le : G ≤ n + l5DecF n)
    (hPL : P * 2 ^ l5DecL n < 2 ^ E.w) (h2P : 2 * P < 2 ^ E.w) (hPw2 : P < 2 ^ (E.w - 2))
    (hn_w : 11 * n + 200 < 2 ^ E.w)
    (h2F_w : 2 * l5DecF n + 6 ≤ E.w)
    (h2mF_w : 2 ^ (2 * m + 2 * l5DecF n + 5) < 2 ^ (E.w - 2))
    (hSumR_w : (fnd.length : ℤ) * 2 ^ (2 * m + l5DecF n + 5) < 2 ^ (E.w - 2))
    (hA1 : |A.1| * 2 ^ (n + l5DecF n - G) < 2 ^ (E.w - 2))
    (hA2 : |A.2| * 2 ^ (n + l5DecF n - G) < 2 ^ (E.w - 2))
    (h2nFG : 2 ^ (n + l5DecF n - G) < 2 ^ E.w)
    (hAL : E.A * (l5DecL n + 2) ≤ 2 ^ (E.w - 1))
    (hAn : E.A * n ≤ 2 ^ (E.w - 1))
    (hAN_A : E.A * (2 * LA.length + 2) ≤ 2 ^ (E.w - 1))
    (hAN_B : E.A * (2 * LB.length + 2) ≤ 2 ^ (E.w - 1))
    (hAfnd : E.A * (4 * fnd.length + 4) ≤ 2 ^ (E.w - 1)) (hfnd_w : fnd.length < 2 ^ E.w)
    (hLA_nd : LA.Nodup) (hLB_nd : LB.Nodup)
    (hLA_le : LA.length ≤ 2 ^ m) (hLB_le : LB.length ≤ 2 ^ m)
    (hLA_mem : ∀ x : ℕ, x ∈ LA ↔ (x : ℤ) ∈ sumSet (fun i : Fin n => (c i.val : ℤ)) (bpOf n m (fun i => (c i.val : ℤ))).A)
    (hLB_mem : ∀ x : ℕ, x ∈ LB ↔ (x : ℤ) ∈ sumSet (fun i : Fin n => (c i.val : ℤ)) (bpOf n m (fun i => (c i.val : ℤ))).B)
    (hFnd_val : ∀ cw ∈ fnd, ClWordValid n m LA LB cw ∧ cw < 2 ^ E.w)
    (h2m_lt : 2 ^ m < 2 ^ E.w) (h2f_lt : 2 ^ (n - 3 * m) < 2 ^ E.w)
    (hFix4 : FixH E σ4 (l5DecF n) (l5DecL n)) (hT4 : TabP E aL5Re aL5Im (l5DecF n) (l5DecL n) σ4)
    (rP4 : σ4.reg fP = P) (rdn4 : σ4.reg dn = n) (hrG4 : σ4.reg dG = G)
    (rA1_4 : σ4.reg dA1 = zenc E.w A.1) (rA2_4 : σ4.reg dA2 = zenc E.w A.2)
    (rm4 : σ4.reg l5m = m) (rf4 : σ4.reg l5f = n - 3 * m) (rRM4 : σ4.reg l5RM = blkM)
    (rPowM4 : σ4.reg l5PowM = 2 ^ m) (rPowF4 : σ4.reg l5PowF = 2 ^ (n - 3 * m))
    (rFnd4 : σ4.reg l5Fnd = fnd.length)
    (hArrFnd4 : ArrL aL5Fnd fnd σ4) (hArrPhi4 : ∀ j (h : j < n), σ4.arr aPhi j = (φ ⟨j, h⟩).val)
    (hPhiA4 : ∀ u (hu : u < LA.length),
      let S := l5PhiAR n P (fun i => (c i.val : ℤ)) φ (bpOf n m (fun i => (c i.val : ℤ))) (LA[u]'hu)
      σ4.arr aL5PhiARe u = zenc E.w S.1 ∧ σ4.arr aL5PhiAIm u = zenc E.w S.2)
    (hPhiB4 : ∀ v (hv : v < LB.length),
      let S := l5PhiBR n P (fun i => (c i.val : ℤ)) φ (bpOf n m (fun i => (c i.val : ℤ))) (LB[v]'hv)
      σ4.arr aL5PhiBRe v = zenc E.w S.1 ∧ σ4.arr aL5PhiBIm v = zenc E.w S.2) :
    let w : Fin n → ℤ := fun i => (c i.val : ℤ)
    let bp := bpOf n m w
    let clSet := fnd.toFinset.image (decodeClWord n m blkM LA LB)
    ∃ σ7 c_post, den E (.seq l5ZrC (.seq (l5SumClassesC aPhi) dcFinC)) σ4 = (.ok σ7, c_post) ∧
      c_post ≤ 350 * (fnd.length * (Nat.log 2 fnd.length + 1) + 1) +
        fnd.length * (35 * n + 103 * l5DecL n + 265) + 200 ∧
      σ7.reg dO = (if l5DecR n P w bp φ (scl n P * toC G A) clSet then 1 else 0) ∧
      (∀ a, a ≠ aL5Fnd → a ≠ 121 → σ7.arr a = σ4.arr a) ∧ σ7.pos = σ4.pos := by
  intro w bp clSet
  let F := l5DecF n; let L := l5DecL n
  set Z : ℤ × ℤ := (A.1 * 2 ^ (n + F - G) / (P : ℤ), A.2 * 2 ^ (n + F - G) / (P : ℤ))
  obtain ⟨σ5, c5, d5, hc5, rZ1_5, rZ2_5, hfr5, ha5, hp5⟩ :=
    l5ZrC_den σ4 n P G F A hw hG_le rA1_4 rA2_4 hrG4 rdn4 hFix4.rF rP4 hFix4.rH
      hP0 hPw2 hA1 hA2 (by clear * - hn_w; dsimp only [F, l5DecF]; omega) h2nFG
  have hx5 : FixH E σ5 F L :=
    ⟨hFix4.hF, hFix4.hL, hFix4.hLF, hFix4.hw,
      (hfr5 fF (l5ZrC_pres fF (by simp))).trans hFix4.rF,
      (hfr5 fQ (l5ZrC_pres fQ (by simp))).trans hFix4.rQ,
      (hfr5 fH (l5ZrC_pres fH (by simp))).trans hFix4.rH,
      (hfr5 fL (l5ZrC_pres fL (by simp))).trans hFix4.rL⟩
  have hT5 : TabP E aL5Re aL5Im F L σ5 := fun j hj => by rw [ha5]; exact hT4 j hj
  obtain ⟨σ6, c6, d6, hc6, rR1_6, rR2_6, hfr6, ha6, hp6⟩ :=
    l5SumClassesC_den aPhi n m blkM P c φ LA LB fnd σ5
      hA hw hm3 hblk_lt hbpA hbpB hP0 hPL h2P (by clear * - hn_w; omega) h2mF_w
      hAL hAn (le_trans (Nat.mul_le_mul_left _ (by clear * - LA; omega : LA.length + 1 ≤ 2 * LA.length + 2)) hAN_A)
      (le_trans (Nat.mul_le_mul_left _ (by clear * - LB; omega : LB.length + 1 ≤ 2 * LB.length + 2)) hAN_B)
      hAfnd hfnd_w hLA_nd hLB_nd hLA_le hLB_le h2m_lt h2f_lt hFnd_val
      hx5 hT5 ((hfr5 fP (l5ZrC_pres fP (by simp))).trans rP4)
      ((hfr5 l5m (l5ZrC_pres l5m (by simp))).trans rm4)
      ((hfr5 l5f (l5ZrC_pres l5f (by simp))).trans rf4)
      ((hfr5 l5RM (l5ZrC_pres l5RM (by simp))).trans rRM4)
      ((hfr5 l5PowM (l5ZrC_pres l5PowM (by simp))).trans rPowM4)
      ((hfr5 l5PowF (l5ZrC_pres l5PowF (by simp))).trans rPowF4)
      ((hfr5 l5Fnd (l5ZrC_pres l5Fnd (by simp))).trans rFnd4)
      (fun i hi => by rw [ha5]; exact hArrFnd4 i hi)
      (fun j hj => by rw [ha5]; exact hArrPhi4 j hj)
      ⟨by clear * - haPhi; omega, by clear * - haPhi; omega⟩
      (fun u hu => by rw [ha5]; exact hPhiA4 u hu)
      (fun v hv => by rw [ha5]; exact hPhiB4 v hv)
  let Rr := l5SumR n P w φ bp clSet
  have h2nFG_pos : (0 : ℤ) < 2 ^ (n + F - G) := pow_pos (by norm_num) _
  have hZb1 : |Z.1| < 2 ^ (E.w - 2) := by
    have h1 : |A.1 * 2 ^ (n + F - G) / (P : ℤ)| ≤ |A.1 * 2 ^ (n + F - G)| := Int.abs_ediv_le_abs _ _
    rw [abs_mul, abs_of_pos h2nFG_pos] at h1
    exact lt_of_le_of_lt h1 hA1
  have hZb2 : |Z.2| < 2 ^ (E.w - 2) := by
    have h1 : |A.2 * 2 ^ (n + F - G) / (P : ℤ)| ≤ |A.2 * 2 ^ (n + F - G)| := Int.abs_ediv_le_abs _ _
    rw [abs_mul, abs_of_pos h2nFG_pos] at h1
    exact lt_of_le_of_lt h1 hA2
  have hRb := l5_sum_pair_abs_le clSet (l5ClassTermR n P w φ bp) (2 ^ (2 * m + F + 5))
    (fun cl _ => l5_classTerm_abs_le n m P hm3 w φ cl)
  have hCard_le : (clSet.card : ℤ) ≤ fnd.length := by
    exact_mod_cast (card_image_le.trans (List.toFinset_card_le fnd))
  have h2mF5_nonneg : (0 : ℤ) ≤ 2 ^ (2 * m + F + 5) := pow_nonneg (by norm_num) _
  have hRb1 : |Rr.1| < 2 ^ (E.w - 2) := lt_of_le_of_lt (hRb.1.trans (mul_le_mul_of_nonneg_right hCard_le h2mF5_nonneg)) hSumR_w
  have hRb2 : |Rr.2| < 2 ^ (E.w - 2) := lt_of_le_of_lt (hRb.2.trans (mul_le_mul_of_nonneg_right hCard_le h2mF5_nonneg)) hSumR_w
  have hw21 : (2 : ℤ) ^ (E.w - 2) + 2 ^ (E.w - 2) = 2 ^ (E.w - 1) := by
    have : E.w - 1 = (E.w - 2) + 1 := by clear * - hw; omega
    rw [this, pow_succ]; ring
  have hD1 : |Z.1 - Rr.1| < 2 ^ (E.w - 1) := (abs_sub Z.1 Rr.1).trans_lt (by linarith)
  have hD2 : |Z.2 - Rr.2| < 2 ^ (E.w - 1) := (abs_sub Z.2 Rr.2).trans_lt (by linarith)
  obtain ⟨σ7, c7, d7, hc7, hO7, hfr7, ha7, hp7⟩ :=
    dcFinC_den E σ6 F Z Rr (by clear * - h2F_w; omega)
      ((hfr6 dZ1 (by rw [wr_l5SumClassesC_indep]; exact l5SumClassesC_pres dZ1 (by simp))).trans rZ1_5)
      ((hfr6 dZ2 (by rw [wr_l5SumClassesC_indep]; exact l5SumClassesC_pres dZ2 (by simp))).trans rZ2_5)
      rR1_6 rR2_6
      ((hfr6 fH (by rw [wr_l5SumClassesC_indep]; exact l5SumClassesC_pres fH (by simp))).trans hx5.rH)
      ((hfr6 fQ (by rw [wr_l5SumClassesC_indep]; exact l5SumClassesC_pres fQ (by simp))).trans hx5.rQ)
      hD1 hD2
  have hAllValid : ∀ cl ∈ clSet, l5ValidCl w bp cl := by
    intro cl hcl
    obtain ⟨cw, hcw, rfl⟩ := mem_image.mp hcl
    have hv := (hFnd_val cw (List.mem_toFinset.mp hcw)).1
    unfold decodeClWord l5ValidCl; dsimp only
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [List.getD_eq_getElem _ _ hv.2]; exact (hLA_mem _).mp (List.getElem_mem hv.2)
    · rw [List.getD_eq_getElem _ _ hv.1]; exact (hLB_mem _).mp (List.getElem_mem hv.1)
    · rw [hbpM]; exact maskFin_subset_blockFin n m blkM _
    · rw [bpOf_E_eq n m w]; intro i hi; rw [mem_maskFin] at hi; simp only [blockE, mem_filter, mem_univ, true_and]; exact hi.1
  have hDec_eq : l5DecR n P w bp φ (scl n P * toC G A) clSet = bigT F (Z - Rr) := by
    unfold l5DecR
    rw [if_pos hAllValid, zR_scl_cancel n P G F hP0 hG_le A]
  refine ⟨σ7, c5 + (c6 + c7), den_seq d5 (den_seq d6 d7), by clear * - hc5 hc6 hc7; omega,
    by rw [hDec_eq, hO7], fun a ha1 ha2 => by rw [ha7, ha6 a ha1 ha2, ha5], by rw [hp7, hp6, hp5]⟩

/-- Master Liu §5 factored decision theorem `l5DecC_den`:
Computes `dO := if l5DecR n P w bp φ (scl n P * toC G A) (fnd.toFinset.image decodeClWord) then 1 else 0`
in worst-case `O(n^2 + n * 2^m + fnd.length * (n + log fnd.length))` steps, preserving all
persistent registers (`1400..1421`), all arrays outside `120..127`, and `σ.pos`. -/
theorem l5DecC_den (aPhi n m W P G : ℕ) [NeZero P]
    (c : ℕ → ℕ) (φ : Fin n → ZMod P) (A : ℤ × ℤ) (LA LB fnd : List ℕ) (σ : St)
    (hA : 1 ≤ E.A) (hw : 2 ≤ E.w) (haPhi : aPhi < 100)
    (hm3 : 3 * m ≤ n) (hP0 : 0 < P) (hG_le : G ≤ n + l5DecF n)
    (hPL : P * 2 ^ l5DecL n < 2 ^ E.w) (h2P : 2 * P < 2 ^ E.w) (hPw2 : P < 2 ^ (E.w - 2))
    (hW_w : W < 2 ^ E.w) (hn_w : 11 * n + 200 < 2 ^ E.w)
    (h2F_w : 2 * l5DecF n + 6 ≤ E.w)
    (h2mF_w : 2 ^ (2 * m + 2 * l5DecF n + 5) < 2 ^ (E.w - 2))
    (hSumR_w : (fnd.length : ℤ) * 2 ^ (2 * m + l5DecF n + 5) < 2 ^ (E.w - 2))
    (hA1 : |A.1| * 2 ^ (n + l5DecF n - G) < 2 ^ (E.w - 2))
    (hA2 : |A.2| * 2 ^ (n + l5DecF n - G) < 2 ^ (E.w - 2))
    (h2nFG : 2 ^ (n + l5DecF n - G) < 2 ^ E.w)
    (hAL : E.A * (l5DecL n + 2) ≤ 2 ^ (E.w - 1))
    (hAN_A : E.A * (2 * LA.length + 2) ≤ 2 ^ (E.w - 1))
    (hAN_B : E.A * (2 * LB.length + 2) ≤ 2 ^ (E.w - 1))
    (hAfnd : E.A * (4 * fnd.length + 4) ≤ 2 ^ (E.w - 1)) (hfnd_w : fnd.length < 2 ^ E.w)
    (hSumW : ∑ j ∈ range n, c j ≤ W)
    (hLA_lt : LA.Pairwise (· < ·)) (hLB_lt : LB.Pairwise (· < ·))
    (hLA_le : LA.length ≤ 2 ^ m) (hLB_le : LB.length ≤ 2 ^ m)
    (hLA_mem : ∀ x : ℕ, x ∈ LA ↔ (x : ℤ) ∈ sumSet (fun i : Fin n => (c i.val : ℤ)) (bpOf n m (fun i => (c i.val : ℤ))).A)
    (hLB_mem : ∀ x : ℕ, x ∈ LB ↔ (x : ℤ) ∈ sumSet (fun i : Fin n => (c i.val : ℤ)) (bpOf n m (fun i => (c i.val : ℤ))).B)
    (hFnd_val : ∀ cw ∈ fnd, ClWordValid n m LA LB cw ∧ cw < 2 ^ E.w)
    (rN : σ.reg l5N = n) (rm : σ.reg l5m = m) (rf : σ.reg l5f = n - 3 * m) (rP : σ.reg l5P = P)
    (rRM : σ.reg l5RM = bpMIdx n m (fun i => (c i.val : ℤ)))
    (rNA : σ.reg l5NA = LA.length) (rNB : σ.reg l5NB = LB.length)
    (rPowM : σ.reg l5PowM = 2 ^ m) (rPowF : σ.reg l5PowF = 2 ^ (n - 3 * m))
    (rFnd : σ.reg l5Fnd = fnd.length)
    (hrH : σ.reg fH = 2 ^ (E.w - 1)) (hrG : σ.reg dG = G)
    (rA1 : σ.reg dA1 = zenc E.w A.1) (rA2 : σ.reg dA2 = zenc E.w A.2)
    (hArrW : ∀ j < n, σ.arr aL5W j = c j) (hArrPhi : ∀ j (h : j < n), σ.arr aPhi j = (φ ⟨j, h⟩).val)
    (hArrA : ArrL aL5SumA LA σ) (hArrB : ArrL aL5SumB LB σ) (hArrFnd : ArrL aL5Fnd fnd σ) :
    let w : Fin n → ℤ := fun i => (c i.val : ℤ)
    let bp := bpOf n m w
    let blkM := bpMIdx n m w
    let clSet := fnd.toFinset.image (decodeClWord n m blkM LA LB)
    ∃ τ c_st, den E (l5DecC aPhi) σ = (.ok τ, c_st) ∧
      c_st ≤ l5DecL n * (33 * l5DecF n + 110) +
        2 * (2 ^ m * (98 * m + 103 * l5DecL n + 200) + 18 * 2 ^ m) +
        350 * (fnd.length * (Nat.log 2 fnd.length + 1) + 1) +
        fnd.length * (35 * n + 103 * l5DecL n + 265) + 550 ∧
      τ.reg dO = (if l5DecR n P w bp φ (scl n P * toC G A) clSet then 1 else 0) ∧
      (∀ y, y ∉ wr (l5DecC aPhi) → τ.reg y = σ.reg y) ∧
      (∀ a, a < 120 ∨ 127 < a → τ.arr a = σ.arr a) ∧ τ.pos = σ.pos := by
  intro w bp blkM clSet
  let F := l5DecF n; let L := l5DecL n
  have h1w : 1 < 2 ^ E.w := Nat.one_lt_two_pow (by clear * - hw; omega)
  have h3w : 3 < 2 ^ E.w := lt_of_lt_of_le (by decide : 3 < 4) (Nat.pow_le_pow_right (n := 2) (by decide) hw)
  have h2w : 2 < 2 ^ E.w := lt_trans (by decide : 2 < 3) h3w
  have hblk_lt : blkM < 3 := by unfold blkM bpMIdx; dsimp only; split_ifs <;> decide
  have hblk_w : blkM < 2 ^ E.w := lt_trans hblk_lt h3w
  have hbp_blks : bp.A = blockFin n m (if blkM = 0 then 1 else 0) ∧
      bp.B = blockFin n m (if blkM = 2 then 1 else 2) ∧ bp.M = blockFin n m blkM := by
    unfold bp bpOf blkM bpMIdx; dsimp only
    by_cases h1 : (sumSet w (blockFin n m 0)).card ≥ (sumSet w (blockFin n m 1)).card ∧
        (sumSet w (blockFin n m 0)).card ≥ (sumSet w (blockFin n m 2)).card
    · simp [h1]
    · by_cases h2 : (sumSet w (blockFin n m 1)).card ≥ (sumSet w (blockFin n m 2)).card <;> simp [h1, h2]
  have h2m_lt : 2 ^ m < 2 ^ E.w :=
    Nat.pow_lt_pow_right (by decide) (by clear * - h2F_w hm3; dsimp only [l5DecF] at h2F_w; omega : m < E.w)
  have h2f_lt : 2 ^ (n - 3 * m) < 2 ^ E.w :=
    Nat.pow_lt_pow_right (by decide) (by clear * - h2F_w hm3; dsimp only [l5DecF] at h2F_w; omega : n - 3 * m < E.w)
  have hAn : E.A * n ≤ 2 ^ (E.w - 1) :=
    le_trans (Nat.mul_le_mul_left _ (by clear * - n; unfold l5DecL; omega : n ≤ l5DecL n + 2)) hAL
  -- 1. `l5DecInitC`
  obtain ⟨σ1, c1, d1, hc1, h1_fF, h1_fQ, h1_fL, h1_fP, h1_dn, h1_orig, h1_arr, h1_pos⟩ :=
    l5DecInitC_den n P σ hw h2P hn_w h2F_w rN rP
  -- 2. `tabC aL5Re aL5Im`
  obtain ⟨σ2, c2, d2, hc2, hT2, ha2, hfr2, hp2⟩ :=
    tabC_den E σ1 aL5Re aL5Im F L (by decide) hA hAL (by have := l5DecF_ge_20 n; clear * - this; omega)
      (by clear * - h2F_w; omega) h1_fF h1_fQ h1_fL
  have h2_orig : ∀ r ∈ [l5N, l5m, l5f, l5P, l5RM, l5NA, l5NB, l5PowM, l5PowF, l5Fnd, fH, dG, dA1, dA2], σ2.reg r = σ.reg r :=
    fun r hr => (hfr2 r (l5TabC_pres r (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr ⊢; rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp))).trans (h1_orig r hr)
  have h2_fix : FixH E σ2 F L :=
    ⟨by have := l5DecF_ge_20 n; clear * - this; omega, l5_30L_le_2F n, l5DecL_le_F n, h2F_w,
      (hfr2 fF (l5TabC_pres fF (by simp))).trans h1_fF,
      (hfr2 fQ (l5TabC_pres fQ (by simp))).trans h1_fQ,
      (h2_orig fH (by simp)).trans hrH,
      (hfr2 fL (l5TabC_pres fL (by simp))).trans h1_fL⟩
  have h2_fP : σ2.reg fP = P := (hfr2 fP (l5TabC_pres fP (by simp))).trans h1_fP
  have h2_dn : σ2.reg dn = n := (hfr2 dn (l5TabC_pres dn (by simp))).trans h1_dn
  -- 3. `l5Base := blkA * m; l5BuildPhiC` for `A`
  set blkA := if blkM = 0 then 1 else 0
  set σ3a := σ2.set l5Base (blkA * m)
  have d3a : ∃ c3a, den E (.ite (.r l5RM) (.k 1) (.asg l5Base (.r l5m)) (.asg l5Base (.k 0))) σ2 = (.ok σ3a, c3a) ∧ c3a ≤ 10 := by
    have eRM : ev E σ2 (.r l5RM) = blkM := by
      simp only [ev, (h2_orig l5RM (by simp)).trans rRM]
      exact Nat.mod_eq_of_lt hblk_w
    have e1 : ev E σ2 (.k 1) = 1 := ev_k h1w
    by_cases h0 : blkM = 0
    · have hlt : ev E σ2 (.r l5RM) < ev E σ2 (.k 1) := by rw [eRM, e1, h0]; decide
      have hdT : den E (.asg l5Base (.r l5m)) σ2 = (.ok σ3a, 2) :=
        al_asg rfl (by simp [ev, (h2_orig l5m (by simp)).trans rm, Nat.mod_eq_of_lt (by clear * - hm3 hn_w; omega : m < 2 ^ E.w), blkA, h0])
      exact ⟨_, l5_den_ite_t (e1 := .r l5RM) (e2 := .k 1) rfl rfl hlt hdT, by simp [ecost, cc_one]⟩
    · have hge : ¬ (ev E σ2 (.r l5RM) < ev E σ2 (.k 1)) := by rw [eRM, e1]; clear * - h0; omega
      have hdF : den E (.asg l5Base (.k 0)) σ2 = (.ok σ3a, 2) := by
        have hba : blkA = 0 := if_neg h0
        simp [den, ev, sf, ecost, σ3a, hba]
      exact ⟨_, l5_den_ite_f (e1 := .r l5RM) (e2 := .k 1) rfl rfl hge hdF, by simp [ecost, cc_one]⟩
  obtain ⟨c3a, d3a, hc3a⟩ := d3a
  have hblkA_bm : blkA * m + m ≤ n := by dsimp only [blkA]; split_ifs <;> (clear * - hm3; omega)
  obtain ⟨σ3, c3, d3, hc3, hPhiA3, hfr3, ha3, hp3⟩ :=
    l5BuildPhiC_den aL5SumA aPhi aL5PhiARe aL5PhiAIm l5NA n m blkA W P c φ LA σ3a
      hA (by clear * - hw; omega) (by decide) ⟨by decide, by decide⟩ ⟨by decide, by decide⟩
      ⟨by clear * - haPhi; omega, by clear * - haPhi; omega⟩ ⟨by decide, by decide, by decide, by decide⟩
      (by decide) hblkA_bm hP0 hPL h2P hW_w h2m_lt (by clear * - hn_w; omega) hAL hAn hAN_A hSumW
      hLA_lt hLA_le (by rw [← hbp_blks.1]; exact hLA_mem)
      (h2_fix.of (by simp [σ3a]) (by simp [σ3a]) (by simp [σ3a]) (by simp [σ3a]))
      (hT2.of_arr rfl) (by simp [σ3a, h2_fP])
      (by simp [σ3a, (h2_orig l5m (by simp)).trans rm]) (by simp [σ3a, (h2_orig l5PowM (by simp)).trans rPowM])
      (by simp [σ3a]) (by simp [σ3a, (h2_orig l5NA (by simp)).trans rNA])
      (fun j hj => by rw [show σ3a.arr aL5W = σ2.arr aL5W from rfl, ha2 aL5W (by decide) (by decide), h1_arr]; exact hArrW j hj)
      (fun j hj => by rw [show σ3a.arr aPhi = σ2.arr aPhi from rfl, ha2 aPhi (by clear * - haPhi; omega) (by clear * - haPhi; omega), h1_arr]; exact hArrPhi j hj)
      (fun i hi => by rw [show σ3a.arr aL5SumA = σ2.arr aL5SumA from rfl, ha2 aL5SumA (by decide) (by decide), h1_arr]; exact hArrA i hi)
  have h3_pres : ∀ r ∈ [l5N, l5m, l5f, l5P, l5RM, l5NA, l5NB, l5PowM, l5PowF, l5Fnd, fF, fQ, fH, fL, fP, dn, dG, dA1, dA2], σ3.reg r = σ2.reg r :=
    fun r hr => by
      rw [hfr3 r (by rw [wr_l5BuildPhiC_indep]; exact (l5BuildPhiC_pres r hr).1)]
      have hne : r ≠ l5Base := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      simp [σ3a, hne]
  -- 4. `l5Base := blkB * m; l5BuildPhiC` for `B`
  set blkB := if blkM = 2 then 1 else 2
  set σ4a := σ3.set l5Base (blkB * m)
  have d4a : ∃ c4a, den E (.ite (.r l5RM) (.k 2) (.asg l5Base (.bin .mul (.k 2) (.r l5m))) (.asg l5Base (.r l5m))) σ3 = (.ok σ4a, c4a) ∧ c4a ≤ 15 := by
    have eRM : ev E σ3 (.r l5RM) = blkM := by
      simp only [ev, (h3_pres l5RM (by simp)).trans ((h2_orig l5RM (by simp)).trans rRM)]
      exact Nat.mod_eq_of_lt hblk_w
    have e2 : ev E σ3 (.k 2) = 2 := ev_k h2w
    by_cases hlt2 : blkM < 2
    · have hbb : blkB = 2 := if_neg (by clear * - hlt2; omega)
      have hdT : den E (.asg l5Base (.bin .mul (.k 2) (.r l5m))) σ3 = (.ok σ4a, _) :=
        al_asg rfl (by
          simp only [ev, (h3_pres l5m (by simp)).trans ((h2_orig l5m (by simp)).trans rm),
            Nat.mod_eq_of_lt h2w, Nat.mod_eq_of_lt (by clear * - hm3 hn_w; omega : m < 2 ^ E.w), hbb]
          rw [opv_mul (by clear * - hm3 hn_w; omega), Nat.mod_eq_of_lt (by clear * - hm3 hn_w; omega)])
      exact ⟨_, l5_den_ite_t (e1 := .r l5RM) (e2 := .k 2) rfl rfl (by rw [eRM, e2]; exact hlt2) hdT,
        by simp only [ecost, cc_two]; norm_num⟩
    · have hbb : blkB = 1 := if_pos (by clear * - hblk_lt hlt2; omega)
      have hdF : den E (.asg l5Base (.r l5m)) σ3 = (.ok σ4a, 2) :=
        al_asg rfl (by simp [ev, (h3_pres l5m (by simp)).trans ((h2_orig l5m (by simp)).trans rm),
          Nat.mod_eq_of_lt (by clear * - hm3 hn_w; omega : m < 2 ^ E.w), hbb])
      exact ⟨_, l5_den_ite_f (e1 := .r l5RM) (e2 := .k 2) rfl rfl (by rw [eRM, e2]; exact hlt2) hdF,
        by simp only [ecost, cc_two]; norm_num⟩
  obtain ⟨c4a, d4a, hc4a⟩ := d4a
  have hblkB_bm : blkB * m + m ≤ n := by dsimp only [blkB]; split_ifs <;> (clear * - hm3; omega)
  have hT3 : TabP E aL5Re aL5Im F L σ3a := fun j hj => by
    rw [show σ3a.arr aL5Re = σ2.arr aL5Re from rfl, show σ3a.arr aL5Im = σ2.arr aL5Im from rfl]; exact hT2 j hj
  have hT4a : TabP E aL5Re aL5Im F L σ4a := fun j hj => by
    rw [show σ4a.arr aL5Re = σ3.arr aL5Re from rfl, show σ4a.arr aL5Im = σ3.arr aL5Im from rfl,
        ha3 aL5Re (by decide) (by decide), ha3 aL5Im (by decide) (by decide)]
    exact hT3 j hj
  obtain ⟨σ4, c4, d4, hc4, hPhiB4, hfr4, ha4, hp4⟩ :=
    l5BuildPhiC_den aL5SumB aPhi aL5PhiBRe aL5PhiBIm l5NB n m blkB W P c φ LB σ4a
      hA (by clear * - hw; omega) (by decide) ⟨by decide, by decide⟩ ⟨by decide, by decide⟩
      ⟨by clear * - haPhi; omega, by clear * - haPhi; omega⟩ ⟨by decide, by decide, by decide, by decide⟩
      (by decide) hblkB_bm hP0 hPL h2P hW_w h2m_lt (by clear * - hn_w; omega) hAL hAn hAN_B hSumW
      hLB_lt hLB_le (by rw [← hbp_blks.2.1]; exact hLB_mem)
      (h2_fix.of (by simp [σ4a, h3_pres fF (by simp)]) (by simp [σ4a, h3_pres fQ (by simp)])
        (by simp [σ4a, h3_pres fH (by simp)]) (by simp [σ4a, h3_pres fL (by simp)]))
      hT4a (by simp [σ4a, h3_pres fP (by simp), h2_fP])
      (by simp [σ4a, h3_pres l5m (by simp), (h2_orig l5m (by simp)).trans rm])
      (by simp [σ4a, h3_pres l5PowM (by simp), (h2_orig l5PowM (by simp)).trans rPowM])
      (by simp [σ4a]) (by simp [σ4a, h3_pres l5NB (by simp), (h2_orig l5NB (by simp)).trans rNB])
      (fun j hj => by rw [show σ4a.arr aL5W = σ3.arr aL5W from rfl, ha3 aL5W (by decide) (by decide), show σ3a.arr aL5W = σ2.arr aL5W from rfl, ha2 aL5W (by decide) (by decide), h1_arr]; exact hArrW j hj)
      (fun j hj => by rw [show σ4a.arr aPhi = σ3.arr aPhi from rfl, ha3 aPhi (by clear * - haPhi; omega) (by clear * - haPhi; omega), show σ3a.arr aPhi = σ2.arr aPhi from rfl, ha2 aPhi (by clear * - haPhi; omega) (by clear * - haPhi; omega), h1_arr]; exact hArrPhi j hj)
      (fun i hi => by rw [show σ4a.arr aL5SumB = σ3.arr aL5SumB from rfl, ha3 aL5SumB (by decide) (by decide), show σ3a.arr aL5SumB = σ2.arr aL5SumB from rfl, ha2 aL5SumB (by decide) (by decide), h1_arr]; exact hArrB i hi)
  have h4_pres : ∀ r ∈ [l5N, l5m, l5f, l5P, l5RM, l5NA, l5NB, l5PowM, l5PowF, l5Fnd, fF, fQ, fH, fL, fP, dn, dG, dA1, dA2], σ4.reg r = σ2.reg r :=
    fun r hr => by
      rw [hfr4 r (by rw [wr_l5BuildPhiC_indep]; exact (l5BuildPhiC_pres r hr).1)]
      have hne : r ≠ l5Base := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      simp [σ4a, hne, h3_pres r hr]
  have h4_arr_orig : ∀ a, a < 120 ∨ 127 < a → σ4.arr a = σ.arr a := fun a ha => by
    rw [ha4 a (by clear * - ha; omega) (by clear * - ha; omega),
        show σ4a.arr a = σ3.arr a from rfl, ha3 a (by clear * - ha; omega) (by clear * - ha; omega),
        show σ3a.arr a = σ2.arr a from rfl, ha2 a (by clear * - ha; omega) (by clear * - ha; omega), h1_arr]
  -- 5..7. `l5ZrC ; l5SumClassesC aPhi ; dcFinC`
  obtain ⟨σ7, c_post, d_post, hc_post, hO7, ha7, hp7⟩ :=
    l5DecC_post_den aPhi n m blkM P G c φ A LA LB fnd σ4
      hA hw haPhi hm3 hblk_lt rfl hbp_blks.1 hbp_blks.2.1 hbp_blks.2.2 hP0 hG_le hPL h2P hPw2 hn_w
      h2F_w h2mF_w hSumR_w hA1 hA2 h2nFG hAL hAn hAN_A hAN_B hAfnd hfnd_w hLA_lt.nodup hLB_lt.nodup
      hLA_le hLB_le hLA_mem hLB_mem hFnd_val h2m_lt h2f_lt
      (h2_fix.of (h4_pres fF (by simp)) (h4_pres fQ (by simp)) (h4_pres fH (by simp)) (h4_pres fL (by simp)))
      (fun j hj => by rw [ha4 aL5Re (by decide) (by decide), ha4 aL5Im (by decide) (by decide)]; exact hT4a j hj)
      ((h4_pres fP (by simp)).trans h2_fP) ((h4_pres dn (by simp)).trans h2_dn)
      ((h4_pres dG (by simp)).trans ((h2_orig dG (by simp)).trans hrG))
      ((h4_pres dA1 (by simp)).trans ((h2_orig dA1 (by simp)).trans rA1))
      ((h4_pres dA2 (by simp)).trans ((h2_orig dA2 (by simp)).trans rA2))
      ((h4_pres l5m (by simp)).trans ((h2_orig l5m (by simp)).trans rm))
      ((h4_pres l5f (by simp)).trans ((h2_orig l5f (by simp)).trans rf))
      ((h4_pres l5RM (by simp)).trans ((h2_orig l5RM (by simp)).trans rRM))
      ((h4_pres l5PowM (by simp)).trans ((h2_orig l5PowM (by simp)).trans rPowM))
      ((h4_pres l5PowF (by simp)).trans ((h2_orig l5PowF (by simp)).trans rPowF))
      ((h4_pres l5Fnd (by simp)).trans ((h2_orig l5Fnd (by simp)).trans rFnd))
      (fun i hi => by rw [ha4 aL5Fnd (by decide) (by decide), show σ4a.arr aL5Fnd = σ3.arr aL5Fnd from rfl,
        ha3 aL5Fnd (by decide) (by decide), show σ3a.arr aL5Fnd = σ2.arr aL5Fnd from rfl, ha2 aL5Fnd (by decide) (by decide), h1_arr]; exact hArrFnd i hi)
      (fun j hj => by rw [h4_arr_orig aPhi (Or.inl (by clear * - haPhi; omega))]; exact hArrPhi j hj)
      (fun u hu => by
        dsimp only [l5PhiAR]
        rw [hbp_blks.1, ha4 aL5PhiARe (by decide) (by decide), ha4 aL5PhiAIm (by decide) (by decide)]
        exact hPhiA3 u hu)
      (fun v hv => by
        dsimp only [l5PhiBR]
        rw [hbp_blks.2.1]
        exact hPhiB4 v hv)
  have hall : den E (l5DecC aPhi) σ = (.ok σ7, c1 + (c2 + (c3a + (c3 + (c4a + (c4 + c_post)))))) :=
    den_seq d1 (den_seq d2 (den_seq d3a (den_seq d3 (den_seq d4a (den_seq d4 d_post)))))
  refine ⟨σ7, _, hall, ?_, hO7,
    fun y hy => den_frame (E := E) (l5DecC aPhi) σ σ7 (by rw [hall]) y hy,
    fun a ha => by rw [ha7 a (by clear * - ha; omega) (by clear * - ha; omega)]; exact h4_arr_orig a ha,
    by rw [hp7, hp4, show σ4a.pos = σ3.pos from rfl, hp3, show σ3a.pos = σ2.pos from rfl, hp2, h1_pos]⟩
  have h18A : 18 * LA.length ≤ 18 * 2 ^ m := Nat.mul_le_mul_left 18 hLA_le
  have h18B : 18 * LB.length ≤ 18 * 2 ^ m := Nat.mul_le_mul_left 18 hLB_le
  change c2 ≤ l5DecL n * (33 * l5DecF n + 110) + 60 at hc2
  clear * - hc1 hc2 hc3a hc3 hc4a hc4 hc_post h18A h18B; omega

end DecProofs

end SS.Fast.Impl.HL

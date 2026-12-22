import Submission.Fast.Det.Cexp
import Submission.Fast.Checksum.Fourier
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Fixed-point Fourier coefficients

`eeA F L P x ≈ 2^F e(x / P)` rounds `x / P` down to `L` bits. `jcA` multiplies `e(-kρ)` by the halved factors
`(1 + e(φ_i + k b_i)) / 2`; `jcA_err` bounds its distance to `J_ρ(k) / 2^m` (with `m` factors) by
`(m + 1) D`, `D = 30L/2^F + 7/2^L + 4/2^F`, as long as `(m + 1) D ≤ 1`.
-/

open Real Complex Finset SS.Fast.Checksum

namespace SS.Fast.Det

theorem ee_eq_cis1 {P : ℕ} [NeZero P] (x : ZMod P) : ee x = cis1 ((x.val : ℝ) / P) := by
  unfold ee cis1
  rw [ZMod.stdAddChar_apply, ZMod.toCircle_apply]
  congr 1; push_cast; ring

/-- `2^F e(x / P)`, rounded. -/
def eeA (F L P x : ℕ) : ℤ × ℤ := expA F L (x * 2 ^ L / P)

theorem eeA_err (F L P x : ℕ) (hF : 8 ≤ F) (hL : 30 * L ≤ 2 ^ F) (hP : 0 < P) :
    ‖toC F (eeA F L P x) - cis1 ((x : ℝ) / P)‖ ≤ 30 * L / 2 ^ F + 7 / 2 ^ L := by
  have h1 := expA_err F hF L (x * 2 ^ L / P) hL
  have hPr : (0 : ℝ) < P := by exact_mod_cast hP
  have hLr : (0 : ℝ) < 2 ^ L := by positivity
  have h2 := cis1_sub_le (((x * 2 ^ L / P : ℕ) : ℝ) / 2 ^ L) ((x : ℝ) / P)
  have hy1 : ((x * 2 ^ L / P : ℕ) : ℝ) * P ≤ x * 2 ^ L := by
    exact_mod_cast Nat.div_mul_le_self (x * 2 ^ L) P
  have hy2 : (x : ℝ) * 2 ^ L < (((x * 2 ^ L / P : ℕ) : ℝ) + 1) * P := by
    have := Nat.lt_div_mul_add (a := x * 2 ^ L) hP
    have : x * 2 ^ L < (x * 2 ^ L / P + 1) * P := by rw [add_mul, one_mul]; exact this
    exact_mod_cast this
  have hd : |((x * 2 ^ L / P : ℕ) : ℝ) / 2 ^ L - (x : ℝ) / P| ≤ 1 / 2 ^ L := by
    rw [abs_sub_comm]
    have e : (x : ℝ) / P - ((x * 2 ^ L / P : ℕ) : ℝ) / 2 ^ L =
        ((x : ℝ) * 2 ^ L - ((x * 2 ^ L / P : ℕ) : ℝ) * P) / (P * 2 ^ L) := by field_simp
    rw [e, abs_of_nonneg (div_nonneg (by linarith) (by positivity)), div_le_div_iff₀ (by positivity) hLr]
    nlinarith
  calc _ = ‖(toC F (eeA F L P x) - cis1 (((x * 2 ^ L / P : ℕ) : ℝ) / 2 ^ L)) +
        (cis1 (((x * 2 ^ L / P : ℕ) : ℝ) / 2 ^ L) - cis1 ((x : ℝ) / P))‖ := by ring_nf
    _ ≤ _ := norm_add_le _ _
    _ ≤ 30 * L / 2 ^ F + 2 * π * (1 / 2 ^ L) := by
        apply add_le_add h1 (le_trans h2 (mul_le_mul_of_nonneg_left hd (by positivity)))
    _ ≤ 30 * L / 2 ^ F + 7 / 2 ^ L := by
        have := Real.pi_lt_d2
        have : 2 * π * (1 / 2 ^ L) ≤ 7 / 2 ^ L := by
          rw [mul_one_div]; apply div_le_div_of_nonneg_right _ hLr.le; linarith
        linarith

/-- Halving `1 + z`. -/
def hlf (F : ℕ) (g : ℤ × ℤ) : ℤ × ℤ := ((2 ^ F + g.1) / 2, g.2 / 2)

theorem hlf_err (F : ℕ) (g : ℤ × ℤ) (E : ℂ) :
    ‖toC F (hlf F g) - (1 + E) / 2‖ ≤ ‖toC F g - E‖ / 2 + 1 / 2 ^ F := by
  have hK : (0 : ℝ) < 2 ^ F := by positivity
  have h1 := floor_div_err (2 ^ F + g.1) 2 (by norm_num)
  have h2 := floor_div_err g.2 2 (by norm_num)
  have e : toC F (hlf F g) - (1 + E) / 2 = (toC F g - E) / 2 +
      (⟨(((2 ^ F + g.1) / 2 : ℤ) : ℝ) / 2 ^ F - ((2 ^ F + g.1 : ℤ) : ℝ) / 2 / 2 ^ F,
        ((g.2 / 2 : ℤ) : ℝ) / 2 ^ F - (g.2 : ℝ) / 2 / 2 ^ F⟩ : ℂ) := by
    apply Complex.ext <;> simp [toC, hlf] <;> field_simp <;> ring
  rw [e]
  refine le_trans (norm_add_le _ _) ?_
  rw [norm_div, Complex.norm_two]
  refine add_le_add le_rfl ?_
  refine le_trans (Complex.norm_le_abs_re_add_abs_im _) ?_
  simp only
  rw [← sub_div, ← sub_div, abs_div, abs_div, abs_of_pos hK]
  push_cast at h1 h2 ⊢
  rw [← add_div, div_le_div_iff_of_pos_right hK]
  have : |((g.2 / 2 : ℤ) : ℝ) - (g.2 : ℝ) / 2| ≤ 1 / 2 := by
    rcases Int.emod_two_eq_zero_or_one g.2 with h | h
    · have : (g.2 : ℝ) = 2 * ((g.2 / 2 : ℤ) : ℝ) := by
        have := Int.emod_add_mul_ediv g.2 2; rw [h, zero_add] at this; exact_mod_cast this.symm
      rw [this]; norm_num
    · have : (g.2 : ℝ) = 2 * ((g.2 / 2 : ℤ) : ℝ) + 1 := by
        have := Int.emod_add_mul_ediv g.2 2; rw [h, add_comm] at this; exact_mod_cast this.symm
      rw [this, abs_le]; constructor <;> linarith
  have : |((2 ^ F + g.1) / 2 : ℤ) - ((2 : ℝ) ^ F + g.1) / 2| ≤ 1 / 2 := by
    rcases Int.emod_two_eq_zero_or_one (2 ^ F + g.1) with h | h
    · have : ((2 : ℝ) ^ F + g.1) = 2 * (((2 ^ F + g.1) / 2 : ℤ) : ℝ) := by
        have := Int.emod_add_mul_ediv (2 ^ F + g.1) 2; rw [h, zero_add] at this; exact_mod_cast this.symm
      rw [this]; norm_num
    · have : ((2 : ℝ) ^ F + g.1) = 2 * (((2 ^ F + g.1) / 2 : ℤ) : ℝ) + 1 := by
        have := Int.emod_add_mul_ediv (2 ^ F + g.1) 2; rw [h, add_comm] at this; exact_mod_cast this.symm
      rw [this, abs_le]; constructor <;> linarith
  linarith

/-- The per-coordinate residue `(a + k b) mod P`. -/
def linM (P a k b : ℕ) : ℕ := (a + k * b) % P

theorem linM_val {P : ℕ} [NeZero P] (a k b : ZMod P) : linM P a.val k.val b.val = (a + k * b).val := by
  unfold linM
  rw [ZMod.val_add, ZMod.val_mul]
  conv_rhs => rw [Nat.add_mod, Nat.mod_mod]
  rw [← Nat.add_mod, Nat.add_mod (a.val), ZMod.val_lt a |> Nat.mod_eq_of_lt]

/-- `(-(k ρ)) mod P`. -/
def negM (P k ρ : ℕ) : ℕ := (P - k * ρ % P) % P

theorem negM_val {P : ℕ} [NeZero P] (k ρ : ZMod P) : negM P k.val ρ.val = (-(k * ρ)).val := by
  have hP : 0 < P := Nat.pos_of_ne_zero (NeZero.ne P)
  unfold negM
  rw [ZMod.neg_val, ZMod.val_mul]
  split_ifs with h
  · have : (k.val * ρ.val) % P = 0 := by
      rw [← ZMod.val_mul, h, ZMod.val_zero]
    rw [this, Nat.sub_zero, Nat.mod_self]
  · have h1 : (k.val * ρ.val) % P ≠ 0 := by rwa [← ZMod.val_mul, Ne, ZMod.val_eq_zero]
    rw [Nat.mod_eq_of_lt]; exact Nat.sub_lt hP (Nat.pos_of_ne_zero h1)

/-- The fixed-point coefficient: `e(-kρ) ∏ (1 + e(a_i + k b_i)) / 2`, over the list of pairs `(a_i, b_i)`. -/
def jcA (F L P ρ k : ℕ) (l : List (ℕ × ℕ)) : ℤ × ℤ :=
  l.foldl (fun p ab => cmulF F p (hlf F (eeA F L P (linM P ab.1 k ab.2)))) (eeA F L P (negM P k ρ))

theorem foldl_err (F : ℕ) (D : ℝ) (hD : 4 / 2 ^ F ≤ D) (f : ℕ × ℕ → ℤ × ℤ) (G : ℕ × ℕ → ℂ)
    (hG : ∀ ab, ‖G ab‖ ≤ 1) (hf : ∀ ab, ‖toC F (f ab) - G ab‖ ≤ (D - 4 / 2 ^ F) / 2 + 1 / 2 ^ F)
    (l : List (ℕ × ℕ)) (p : ℤ × ℤ) (U : ℂ) (hU : ‖U‖ ≤ 1) (e : ℝ) (he : ‖toC F p - U‖ ≤ e)
    (hle : e + l.length * D ≤ 1) :
    ‖toC F (l.foldl (fun p ab => cmulF F p (f ab)) p) - U * (l.map G).prod‖ ≤ e + l.length * D := by
  induction l generalizing p U e with
  | nil => simpa using he
  | cons ab l ih =>
    simp only [List.foldl_cons, List.map_cons, List.prod_cons, List.length_cons] at hle ⊢
    push_cast at hle
    have hD0 : 0 ≤ D := le_trans (by positivity) hD
    have he1 : e ≤ 1 := by
      have : (0 : ℝ) ≤ l.length * D := by positivity
      push_cast at hle; nlinarith
    have hstep := cmulF_step F p (f ab) U (G ab) hU (hG ab) e _ he he1 (hf ab) (by
      have : (0 : ℝ) ≤ D - 4 / 2 ^ F := by linarith
      positivity)
    have hUG : ‖U * G ab‖ ≤ 1 := by rw [norm_mul]; nlinarith [norm_nonneg U, norm_nonneg (G ab), hG ab]
    have hee : e + 2 * ((D - 4 / 2 ^ F) / 2 + 1 / 2 ^ F) + 2 / 2 ^ F = e + D := by ring
    have := ih (cmulF F p (f ab)) (U * G ab) hUG _ hstep (by rw [hee]; linarith)
    rw [mul_assoc] at this
    refine le_trans this (le_of_eq ?_)
    push_cast; ring

theorem norm_one_add_cis1_half (t : ℝ) : ‖(1 + cis1 t) / 2‖ ≤ 1 := by
  rw [norm_div, Complex.norm_two]
  have := norm_add_le 1 (cis1 t)
  rw [norm_one, norm_cis1] at this
  linarith

theorem jcA_err (F L P ρ k : ℕ) [NeZero P] (hF : 8 ≤ F) (hL : 30 * L ≤ 2 ^ F) (l : List (ℕ × ℕ))
    (hD : ((l.length : ℝ) + 1) * (30 * L / 2 ^ F + 7 / 2 ^ L + 4 / 2 ^ F) ≤ 1) :
    ‖toC F (jcA F L P ρ k l) - cis1 ((negM P k ρ : ℝ) / P) *
        (l.map fun ab => (1 + cis1 ((linM P ab.1 k ab.2 : ℝ) / P)) / 2).prod‖ ≤
      ((l.length : ℝ) + 1) * (30 * L / 2 ^ F + 7 / 2 ^ L + 4 / 2 ^ F) := by
  have hP : 0 < P := Nat.pos_of_ne_zero (NeZero.ne P)
  set D : ℝ := 30 * L / 2 ^ F + 7 / 2 ^ L + 4 / 2 ^ F with hDdef
  have hD4 : 4 / 2 ^ F ≤ D := by
    rw [hDdef]; have : (0 : ℝ) ≤ 30 * L / 2 ^ F + 7 / 2 ^ L := by positivity
    linarith
  have he0 := eeA_err F L P (negM P k ρ) hF hL hP
  have h4 : (0 : ℝ) ≤ 4 / 2 ^ F := by positivity
  have := foldl_err F D hD4 (fun ab => hlf F (eeA F L P (linM P ab.1 k ab.2)))
    (fun ab => (1 + cis1 ((linM P ab.1 k ab.2 : ℝ) / P)) / 2) (fun ab => norm_one_add_cis1_half _)
    (fun ab => by
      refine le_trans (hlf_err F _ _) ?_
      have := eeA_err F L P (linM P ab.1 k ab.2) hF hL hP
      have : (D - 4 / 2 ^ F) = 30 * L / 2 ^ F + 7 / 2 ^ L := by rw [hDdef]; ring
      rw [this]; linarith)
    l (eeA F L P (negM P k ρ)) (cis1 ((negM P k ρ : ℝ) / P)) (le_of_eq (norm_cis1 _)) D
    (by linarith) (by nlinarith)
  unfold jcA
  refine le_trans this (le_of_eq ?_)
  ring

end SS.Fast.Det

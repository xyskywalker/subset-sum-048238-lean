import Submission.Fast.Checksum.Prog
import Submission.Fast.Det.PatPar

/-!
# The concrete coordinate samplers of the checksum stage

* phases: `unifZ P (bitsFor P) K` reaches `unifP`;
* labels: `labSamp` with the numerator and denominator of `αq` reaches `labLaw`;
* sample indices: `idxSamp m MM K` (uniform below `m`, placed in `Fin MM`) reaches `sLaw` when `m = Mc1`.
-/

open Finset SS.Prob SS.Prob.Prog SS.Fast.Checksum

namespace SS.Fast

variable {w : ℕ} {P : ℕ} [NeZero P] {q d s : ℕ}

theorem hφ_unifZ (K : ℕ) (hw : bitsFor P ≤ w) (i : Co q d s) (f : Option (ZMod P) → ℝ) (hf : ∀ o, 0 ≤ f o) :
    (1 - (1 / 2 : ℝ) ^ K) * ∑ x, unifP (P := P) (Co q d s) i x * f (some x) ≤
      E (unifZ (w := w) P (bitsFor P) K) f := by
  have hP := Nat.pos_of_ne_zero (NeZero.ne P)
  exact E_unifZ_ge (bitsFor P) K (bitsFor_le P) (bitsFor_ge P hP) hw f hf

/-- The label sampler of index `l` (probability `aQ/bQ = αq`, unreduced). -/
def labOf (s : ℕ) (K : ℕ) (l : LI q d) : Prog (BitVec w) (Option (Option (ZMod P))) :=
  labSamp P (Det.aQ s l.1) (Det.bQ s l.1) (bitsFor (Det.bQ s l.1 * P)) K

theorem αq_cast' (pt : Pat q d) :
    ((Det.aQ s pt : ℕ) : ℝ) / ((Det.bQ s pt : ℕ) : ℝ) = ((αq s pt : ℚ) : ℝ) := by
  rw [Det.αq_eq]; push_cast; rfl

theorem αq_cast (pt : Pat q d) :
    (((αq s pt).num.toNat : ℕ) : ℝ) / ((αq s pt).den : ℝ) = ((αq s pt : ℚ) : ℝ) := by
  have h0 := αq_nonneg (s := s) pt
  have hn : 0 ≤ (αq s pt).num := Rat.num_nonneg.mpr h0
  rw [show (((αq s pt).num.toNat : ℕ) : ℝ) = ((αq s pt).num : ℝ) by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg hn]]
  rw [Rat.cast_def]

theorem αq_num_le (pt : Pat q d) : (αq s pt).num.toNat ≤ (αq s pt).den := by
  have h0 := αq_nonneg (s := s) pt
  have h1 := αq_le_one (s := s) pt
  have hn : 0 ≤ (αq s pt).num := Rat.num_nonneg.mpr h0
  have : (αq s pt).num ≤ (αq s pt).den := Rat.num_le_denom_iff.mpr h1
  omega

theorem hω_labOf (K : ℕ) (hw : ∀ pt : Pat q d, bitsFor (Det.bQ s pt * P) ≤ w) (i : LI q d)
    (f : Option (Option (ZMod P)) → ℝ) (hf : ∀ o, 0 ≤ f o) :
    (1 - (1 / 2 : ℝ) ^ K) * ∑ x, labLaw (P := P) (q := q) (d := d) s i x * f (some x) ≤
      E (labOf (w := w) (P := P) s K i) f := by
  have hP := Nat.pos_of_ne_zero (NeZero.ne P)
  have hb : 0 < Det.bQ s i.1 := Det.bQ_pos s i.1
  have hbP : 1 ≤ Det.bQ s i.1 * P := Nat.mul_pos hb hP
  have := E_labSamp_ge (w := w) (P := P) _ _ (bitsFor (Det.bQ s i.1 * P)) K (Det.aQ_le_bQ s i.1) hb
    (bitsFor_le _) (bitsFor_ge _ hbP) (hw i.1) f hf
  rw [αq_cast'] at this
  exact this

/-- A uniform index below `m`, placed in `Fin MM`. -/
def idxSamp (m MM K : ℕ) : Prog (BitVec w) (Option (Fin MM)) :=
  obind (unifCapped m (bitsFor m) K) fun v => if h : v < MM then ret (some ⟨v, h⟩) else ret none

theorem hI_idxSamp (b φ : Co q d s → ZMod P) (ω : LI q d → Option (ZMod P)) (N MM K : ℕ)
    (hMM1 : 0 < MM) (hw : bitsFor MM ≤ w) (i : Pat q d × Fin N)
    (f : Option (Fin MM) → ℝ) (hf : ∀ o, 0 ≤ f o) :
    (1 - (1 / 2 : ℝ) ^ K) * ∑ x, sLaw b φ ω N MM i x * f (some x) ≤
      E (idxSamp (w := w) (sCnt b φ ω MM i.1) MM K) f := by
  set m := sCnt b φ ω MM i.1
  have hm : 0 < m := sCnt_pos b φ ω MM hMM1 i.1
  have hmM : m ≤ MM := sCnt_le b φ ω MM hMM1 i.1
  have hwm : bitsFor m ≤ w := le_trans (by
    unfold bitsFor; refine Nat.succ_le_succ ?_
    rw [Nat.log2_eq_log_two, Nat.log2_eq_log_two]
    exact Nat.log_mono_right (Nat.sub_le_sub_right hmM 1)) hw
  have := E_obind_ge (unifCapped (w := w) m (bitsFor m) K)
    (fun v => if h : v < MM then ret (some ⟨v, h⟩) else ret none) f hf (1 - (1 / 2 : ℝ) ^ K) (range m)
    (fun g hg => E_unifCapped_ge m (bitsFor m) hm (bitsFor_le m) (bitsFor_ge m hm) hwm g hg K)
  refine le_trans (le_of_eq ?_) this
  congr 1
  unfold avg sLaw
  rw [card_range]
  set g : ℕ → ℝ := fun v => (if v < m then 1 / (m : ℝ) else 0) * (if h : v < MM then f (some ⟨v, h⟩) else 0)
  have e1 : ∑ x : Fin MM, (if x.val < m then 1 / ((m : ℕ) : ℝ) else 0) * f (some x) =
      ∑ v ∈ range MM, g v := by
    rw [← Fin.sum_univ_eq_sum_range g MM]
    refine sum_congr rfl fun x _ => ?_
    simp only [g, dif_pos x.2, Fin.eta]
  rw [e1, ← sum_range_add_sum_Ico _ hmM]
  have e2 : ∑ v ∈ Ico m MM, g v = 0 := sum_eq_zero fun v hv => by
    simp only [g]; rw [if_neg (by simp at hv; omega), zero_mul]
  rw [e2, add_zero, sum_div]
  refine sum_congr rfl fun v hv => ?_
  have hv' : v < m := mem_range.mp hv
  simp only [g, if_pos hv', dif_pos (lt_of_lt_of_le hv' hmM), E_ret]
  ring

end SS.Fast

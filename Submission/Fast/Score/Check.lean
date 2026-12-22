import Submission.Fast.Score.CheckR0
import Submission.Fast.Score.CheckR1
import Submission.Fast.Score.CheckR2
import Submission.Fast.Score.CheckR3

/-! Aggregated kernel checks of the sub-0.49 score certificate (zero Mathlib imports,
lockstep O(N) list traversal for < 2 GiB peak RSS). -/

namespace SS.Fast.Score

set_option maxRecDepth 200000

private def powOkPair (sc : Int) : List Nat → List Nat → Bool
  | k :: ks, lo :: los => powOk (sc * ((k : Int) - 2 ^ 24)) lo && powOkPair sc ks los
  | [], [] => true
  | _, _ => false

private def powHiPair : List Nat → List Nat → Bool
  | r :: rs, h :: hs => powHi ((r : Int) - 2 ^ 24) h && powHiPair rs hs
  | [], [] => true
  | _, _ => false

private theorem powOkPair_getD (sc : Int) :
    ∀ (ks los : List Nat) (i : Nat),
      powOkPair sc ks los = true → i < ks.length →
      powOk (sc * ((ks.getD i 0 : Int) - 2 ^ 24)) (los.getD i 0) = true := by
  intro ks
  induction ks with
  | nil => intro _ _ _ hi; simp at hi
  | cons k ks ih =>
    intro los i h hi
    cases los with
    | nil => simp [powOkPair] at h
    | cons lo los =>
      simp only [powOkPair, Bool.and_eq_true] at h
      cases i with
      | zero => simpa using h.1
      | succ i => exact ih los i h.2 (by simpa using hi)

private theorem powHiPair_getD :
    ∀ (rs hs : List Nat) (i : Nat),
      powHiPair rs hs = true → i < rs.length →
      powHi ((rs.getD i 0 : Int) - 2 ^ 24) (hs.getD i 0) = true := by
  intro rs
  induction rs with
  | nil => intro _ _ _ hi; simp at hi
  | cons r rs ih =>
    intro hs i h hi
    cases hs with
    | nil => simp [powHiPair] at h
    | cons hd hs =>
      simp only [powHiPair, Bool.and_eq_true] at h
      cases i with
      | zero => simpa using h.1
      | succ i => exact ih hs i h.2 (by simpa using hi)

private theorem powF_all : powOkPair 16 kFn loF = true := by decide +kernel
private theorem powG_all : powOkPair 16 kGn loG = true := by decide +kernel
private theorem powWF0_all : powOkPair 1 wF0n loWF0 = true := by decide +kernel
private theorem powWF1_all : powOkPair 1 wF1n loWF1 = true := by decide +kernel
private theorem powWF2_all : powOkPair 1 wF2n loWF2 = true := by decide +kernel
private theorem powWF3_all : powOkPair 1 wF3n loWF3 = true := by decide +kernel
private theorem powWG_all : powOkPair 1 wGn loWG = true := by decide +kernel

private def powR1Chunk (c : Nat) : Bool :=
  powHiPair ((R1n.drop (256 * c)).take 256) ((h1.drop (256 * c)).take 256)

private def powR2Chunk (c : Nat) : Bool :=
  powHiPair ((R2n.drop (256 * c)).take 256) ((h2.drop (256 * c)).take 256)

private theorem powR1_0 : powR1Chunk 0 = true := by decide +kernel
private theorem powR1_1 : powR1Chunk 1 = true := by decide +kernel
private theorem powR1_2 : powR1Chunk 2 = true := by decide +kernel
private theorem powR1_3 : powR1Chunk 3 = true := by decide +kernel
private theorem powR1_4 : powR1Chunk 4 = true := by decide +kernel
private theorem powR1_5 : powR1Chunk 5 = true := by decide +kernel
private theorem powR1_6 : powR1Chunk 6 = true := by decide +kernel
private theorem powR1_7 : powR1Chunk 7 = true := by decide +kernel

private theorem powR2_0 : powR2Chunk 0 = true := by decide +kernel
private theorem powR2_1 : powR2Chunk 1 = true := by decide +kernel
private theorem powR2_2 : powR2Chunk 2 = true := by decide +kernel
private theorem powR2_3 : powR2Chunk 3 = true := by decide +kernel
private theorem powR2_4 : powR2Chunk 4 = true := by decide +kernel
private theorem powR2_5 : powR2Chunk 5 = true := by decide +kernel
private theorem powR2_6 : powR2Chunk 6 = true := by decide +kernel
private theorem powR2_7 : powR2Chunk 7 = true := by decide +kernel

private def goMomentF (C : Nat) (f : Nat → Nat) (r : Nat) : List Nat → List Nat → Nat → Nat → Bool
  | x1 :: xs1, x2 :: xs2, s1, s2 =>
    match f r with
    | 0 => goMomentF C f (r + 1) xs1 xs2 (s1 + C * x1) (s2 + C * x2)
    | c' + 1 =>
      match C + 4 * (c' + 1) * (c' + 1) with
      | 0 => false
      | w' + 1 =>
        goMomentF C f (r + 1) xs1 xs2 (s1 + (w' + 1) * x1) (s2 + (w' + 1) * x2)
  | [], [], s1, s2 =>
    decide (536870913 * s1 ≤ 2048 * 536870912 * BC * BC * lm) &&
    decide (536870913 * s2 ≤ 2048 * 536870912 * BC * BC * lm)
  | _, _, _, _ => false

private theorem goMomentF_ok : goMomentF (17 * 288230376151711744) cosUBN 0 h1 h2 0 0 = true := by
  decide +kernel

private theorem lm_bound_ok :
    lm * Bp ≤ (2 : Nat) ^ ((mStar + Kb * T) / T) * expLo 16 ((mStar + Kb * T) % T) := by
  decide +kernel

private theorem len_sub24 (l : List Nat) :
    ((l.flatMap fun (a : Nat) => [(a : Int)]).map fun n => n - 2 ^ 24).length = l.length := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    show (((x : Int) - 2 ^ 24) :: ((xs.flatMap fun (a : Nat) => [(a : Int)]).map fun n => n - 2 ^ 24)).length =
      xs.length + 1
    rw [List.length_cons, ih]

private theorem lens512n_ok : kFn.length = 512 ∧ kGn.length = 512 ∧ loF.length = 512 ∧ loG.length = 512 ∧
    wF0n.length = 512 ∧ wF1n.length = 512 ∧ wF2n.length = 512 ∧ wF3n.length = 512 ∧
    loWF0.length = 512 ∧ loWF1.length = 512 ∧ loWF2.length = 512 ∧ loWF3.length = 512 ∧
    wGn.length = 512 ∧ loWG.length = 512 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

theorem lens512_ok : kF.length = 512 ∧ kG.length = 512 ∧ loF.length = 512 ∧ loG.length = 512 ∧
    wF0.length = 512 ∧ wF1.length = 512 ∧ wF2.length = 512 ∧ wF3.length = 512 ∧
    loWF0.length = 512 ∧ loWF1.length = 512 ∧ loWF2.length = 512 ∧ loWF3.length = 512 ∧
    wG.length = 512 ∧ loWG.length = 512 := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩ := lens512n_ok
  exact ⟨by rw [kF, len_sub24]; exact h1, by rw [kG, len_sub24]; exact h2, h3, h4,
    by rw [wF0, len_sub24]; exact h5, by rw [wF1, len_sub24]; exact h6,
    by rw [wF2, len_sub24]; exact h7, by rw [wF3, len_sub24]; exact h8,
    h9, h10, h11, h12, by rw [wG, len_sub24]; exact h13, h14⟩

theorem lens2048n_ok : Dtnn.length = 2048 ∧ Atnn.length = 2048 ∧ Etnn.length = 2048 ∧
    ljn.length = 2048 ∧ hiL.length = 2048 ∧ R1n.length = 2048 ∧ R2n.length = 2048 ∧
    h1.length = 2048 ∧ h2.length = 2048 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

theorem lens2048_ok : Dtn.length = 2048 ∧ Atn.length = 2048 ∧ Etn.length = 2048 ∧ lj.length = 2048 ∧
    hiL.length = 2048 ∧ R1.length = 2048 ∧ R2.length = 2048 ∧ h1.length = 2048 ∧ h2.length = 2048 := by
  obtain ⟨d1, d2, d3, d4, d5, d6, d7, d8, d9⟩ := lens2048n_ok
  exact ⟨by rw [Dtn, len_sub24]; exact d1, by rw [Atn, len_sub24]; exact d2,
    by rw [Etn, len_sub24]; exact d3, by rw [lj, len_sub24]; exact d4, d5,
    by rw [R1, len_sub24]; exact d6, by rw [R2, len_sub24]; exact d7, d8, d9⟩

def sumSucc : List Nat → Nat
  | [] => 0
  | x :: xs => (x + 1) + sumSucc xs

theorem sumF_ok : 2147483649 * sumSucc loF ≤ 512 * 1099511627776 * 2147483648 := by decide +kernel
theorem sumG_ok : 2147483649 * sumSucc loG ≤ 512 * 1099511627776 * 2147483648 := by decide +kernel

def momentSumF (C : Nat) (f : Nat → Nat) : Nat → List Nat → Nat
  | _, [] => 0
  | r, x :: xs => (C + 4 * f r * f r) * x + momentSumF C f (r + 1) xs

private theorem goMomentF_sound (C : Nat) (f : Nat → Nat) :
    ∀ (l1 l2 : List Nat) (r s1 s2 : Nat),
      goMomentF C f r l1 l2 s1 s2 = true →
      536870913 * (s1 + momentSumF C f r l1) ≤ 2048 * 536870912 * BC * BC * lm ∧
      536870913 * (s2 + momentSumF C f r l2) ≤ 2048 * 536870912 * BC * BC * lm := by
  intro l1
  induction l1 with
  | nil =>
    intro l2 r s1 s2 h
    cases l2 with
    | nil =>
      simp only [goMomentF, Bool.and_eq_true, decide_eq_true_eq] at h
      simp only [momentSumF, Nat.add_zero]
      exact h
    | cons _ _ => simp [goMomentF] at h
  | cons x1 xs1 ih =>
    intro l2 r s1 s2 h
    cases l2 with
    | nil => simp [goMomentF] at h
    | cons x2 xs2 =>
      have hstep : goMomentF C f (r + 1) xs1 xs2
          (s1 + (C + 4 * f r * f r) * x1)
          (s2 + (C + 4 * f r * f r) * x2) = true := by
        unfold goMomentF at h
        generalize f r = c at h ⊢
        cases c with
        | zero =>
          dsimp only at h
          simpa only [Nat.mul_zero, Nat.add_zero] using h
        | succ c0 =>
          dsimp only at h
          generalize C + 4 * (c0 + 1) * (c0 + 1) = w at h ⊢
          cases w with
          | zero => cases h
          | succ w0 => exact h
      obtain ⟨h1, h2⟩ := ih xs2 (r + 1) _ _ hstep
      have e1 : s1 + momentSumF C f r (x1 :: xs1) =
          s1 + (C + 4 * f r * f r) * x1 + momentSumF C f (r + 1) xs1 := by
        simp only [momentSumF, Nat.add_assoc]
      have e2 : s2 + momentSumF C f r (x2 :: xs2) =
          s2 + (C + 4 * f r * f r) * x2 + momentSumF C f (r + 1) xs2 := by
        simp only [momentSumF, Nat.add_assoc]
      rw [e1, e2]; exact ⟨h1, h2⟩

theorem moment_bounds :
    536870913 * momentSumF (17 * 288230376151711744) cosUBN 0 h1 ≤ 2048 * 536870912 * BC * BC * lm ∧
    536870913 * momentSumF (17 * 288230376151711744) cosUBN 0 h2 ≤ 2048 * 536870912 * BC * BC * lm ∧
    lm * Bp ≤ (2 : Nat) ^ ((mStar + Kb * T) / T) * expLo 16 ((mStar + Kb * T) % T) := by
  obtain ⟨h1b, h2b⟩ := goMomentF_sound (17 * 288230376151711744) cosUBN h1 h2 0 0 0 goMomentF_ok
  rw [Nat.zero_add] at h1b h2b
  exact ⟨h1b, h2b, lm_bound_ok⟩

private theorem powR1_all (c : Nat) (hc : c < 8) : powR1Chunk c = true := by
  match c with
  | 0 => exact powR1_0 | 1 => exact powR1_1 | 2 => exact powR1_2 | 3 => exact powR1_3
  | 4 => exact powR1_4 | 5 => exact powR1_5 | 6 => exact powR1_6 | 7 => exact powR1_7
  | _ + 8 => omega

private theorem powR2_all (c : Nat) (hc : c < 8) : powR2Chunk c = true := by
  match c with
  | 0 => exact powR2_0 | 1 => exact powR2_1 | 2 => exact powR2_2 | 3 => exact powR2_3
  | 4 => exact powR2_4 | 5 => exact powR2_5 | 6 => exact powR2_6 | 7 => exact powR2_7
  | _ + 8 => omega

theorem rowChunk8_all (i : Nat) (hi : i < 256) : rowChunk8 i = true := by
  have hq : i / 64 < 4 := by omega
  have hr : i % 64 < 64 := Nat.mod_lt i (by omega)
  have heq : 64 * (i / 64) + i % 64 = i := Nat.div_add_mod i 64
  rw [← heq]
  generalize i / 64 = q at hq ⊢
  match q with
  | 0 => simpa using rowChunk8_part_0 (i % 64) hr
  | 1 => exact rowChunk8_part_1 (i % 64) hr
  | 2 => exact rowChunk8_part_2 (i % 64) hr
  | 3 => exact rowChunk8_part_3 (i % 64) hr
  | _ + 4 => omega

theorem pow512At_ok (i : Nat) (hi : i < 512) : pow512At i = true := by
  obtain ⟨lkF, lkG, _, _, lw0, lw1, lw2, lw3, _, _, _, _, lwG, _⟩ := lens512n_ok
  have h1 := powOkPair_getD 16 kFn loF i powF_all (by omega)
  have h2 := powOkPair_getD 16 kGn loG i powG_all (by omega)
  have h3 := powOkPair_getD 1 wF0n loWF0 i powWF0_all (by omega)
  have h4 := powOkPair_getD 1 wF1n loWF1 i powWF1_all (by omega)
  have h5 := powOkPair_getD 1 wF2n loWF2 i powWF2_all (by omega)
  have h6 := powOkPair_getD 1 wF3n loWF3 i powWF3_all (by omega)
  have h7 := powOkPair_getD 1 wGn loWG i powWG_all (by omega)
  simp only [Int.one_mul] at h3 h4 h5 h6 h7
  simp only [pow512At, Bool.and_eq_true]
  exact ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩

theorem pow2048At_ok (r : Nat) (hr : r < 2048) : pow2048At r = true := by
  obtain ⟨_, _, _, _, _, lR1, lR2, _, _⟩ := lens2048n_ok
  have hk : r % 256 < 256 := Nat.mod_lt r (by omega)
  have hdiv : 256 * (r / 256) + r % 256 = r := Nat.div_add_mod r 256
  have hp1 := powHiPair_getD _ _ (r % 256) (powR1_all (r / 256) (by omega))
    (by simp only [List.length_take, List.length_drop, lR1]; omega)
  have hp2 := powHiPair_getD _ _ (r % 256) (powR2_all (r / 256) (by omega))
    (by simp only [List.length_take, List.length_drop, lR2]; omega)
  rw [drop_take_getD R1n _ 256 _ hk, drop_take_getD h1 _ 256 _ hk, hdiv] at hp1
  rw [drop_take_getD R2n _ 256 _ hk, drop_take_getD h2 _ 256 _ hk, hdiv] at hp2
  simp only [pow2048At, Bool.and_eq_true]
  exact ⟨hp1, hp2⟩

theorem rowAt_ok (r : Nat) (hr : r < 2048) : rowAt r = true := by
  obtain ⟨lD, _, _, _, _, _, _, _, _⟩ := lens2048n_ok
  have hc := rowChunk8_all (r / 8) (by omega)
  unfold rowChunk8 at hc
  have hk : r % 8 < 8 := Nat.mod_lt r (by omega)
  have hlen : r % 8 < ((Dtnn.drop (8 * (r / 8))).take 8).length := by
    simp only [List.length_take, List.length_drop, lD]; omega
  have hrow := rowsListOk_getD _ _ _ _ _ _ _ (8 * (r / 8)) (r % 8) hc hlen
  have hdiv : 8 * (r / 8) + r % 8 = r := Nat.div_add_mod r 8
  rw [drop_take_getD Dtnn _ 8 _ hk,
      drop_take_getD Atnn _ 8 _ hk,
      drop_take_getD Etnn _ 8 _ hk,
      drop_take_getD ljn _ 8 _ hk,
      drop_take_getD hiL _ 8 _ hk,
      drop_take_getD R1n _ 8 _ hk,
      drop_take_getD R2n _ 8 _ hk, hdiv] at hrow
  exact hrow

end SS.Fast.Score

import Submission.Fast.Impl.BrSL

/-!
# The prologue

The input sits in cells `0 … n+1`, overlapping the registers. The prologue
1. doubles cell `0` seventeen times (`B = n·2^17 ≥ 2^17 > brS`),
2. saves cell `k` (`1 ≤ k < brS`) at cell `B + k - 1`, stepping cell `0` (cell `1` is set to `1` once saved),
3. leaves `n` in register `2000`, `B` in `2001`, `0` in cell `0`, `brA` in cell `3`, `2^(w-1) + a` in cell `bB + a`.
`br_pro_reach`: from `pc = 0` it runs to `brPL` without halting; `brMf` is the memory it leaves.
-/

open BigOSpeedrun.SubsetSum

namespace SS.Fast.Impl

/-- Number of arrays. -/
@[irreducible] def brA : ℕ := 2300
/-- Number of registers. -/
@[irreducible] def brS : ℕ := bB + brA

theorem brA_eq : brA = 2300 := by unfold brA; rfl
theorem brS_eq : brS = 102300 := by unfold brS; rw [brA_eq]; rfl
theorem bB_eq : bB = 100000 := rfl

/-- The doubling factor `2^17`. -/
@[irreducible] def brD : ℕ := 2 ^ 17
theorem brD_eq : brD = 2 ^ 17 := by unfold brD; rfl

def brSv (j : ℕ) : List Instr := [.add 0 0 1, .store 0 (j + 2)]

def brP1 : List Instr := List.replicate 17 (.add 0 0 0)
def brP2 : List Instr := [.store 0 1, .one 1]
def brP3 : List Instr := (List.range (brS - 2)).flatMap brSv
def brTA : List Instr := brK 2002 (brS - 2)
def brTB : List Instr := [.sub 2001 0 2002]
def brTC : List Instr := brK 2002 17
def brTD : List Instr := [.shr 2000 2001 2002, .sub 0 0 0]
def brTE : List Instr := brK 3 brA
def brTF : List Instr := [.sub 2003 0 1, .shr 2003 2003 1, .add 2003 2003 1, .add bB 2003 0]
def brTG : List Instr := (List.range (brA - 1)).map fun a => .add (bB + a + 1) (bB + a) 1

def brPro : List Instr := brP1 ++ brP2 ++ brP3 ++ brTA ++ brTB ++ brTC ++ brTD ++ brTE ++ brTF ++ brTG

def brPL : ℕ := brPro.length

theorem brPro_sl : ∀ I ∈ brPro, brSL I = true := by
  intro I hI
  simp only [brPro, List.mem_append] at hI
  rcases hI with ((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h
  · simp only [brP1, List.mem_replicate] at h; rw [h.2]; rfl
  · simp only [brP2, List.mem_cons, List.mem_nil_iff, or_false] at h; rcases h with rfl | rfl <;> rfl
  · simp only [brP3, List.mem_flatMap, brSv, List.mem_cons, List.mem_nil_iff, or_false] at h
    obtain ⟨_, _, rfl | rfl⟩ := h <;> rfl
  · exact brK_sl _ _ I h
  · simp only [brTB, List.mem_cons, List.mem_nil_iff, or_false] at h; rw [h]; rfl
  · exact brK_sl _ _ I h
  · simp only [brTD, List.mem_cons, List.mem_nil_iff, or_false] at h; rcases h with rfl | rfl <;> rfl
  · exact brK_sl _ _ I h
  · simp only [brTF, List.mem_cons, List.mem_nil_iff, or_false] at h
    rcases h with rfl | rfl | rfl | rfl <;> rfl
  · simp only [brTG, List.mem_map] at h; obtain ⟨_, _, rfl⟩ := h; rfl

/-- The memory after the prologue. -/
def brMf {w : ℕ} (mi : ℕ → BitVec w) : ℕ → BitVec w := brMs brPro mi

theorem br_pro_reach {w : ℕ} (P : List Instr) (ρ : ℕ → BitVec w) (hP : Contains P 0 brPro) (r : ℕ)
    (mi : ℕ → BitVec w) : Reach P ρ brPL ⟨0, r, mi⟩ ⟨brPL, r, brMf mi⟩ := by
  have := br_reach (ρ := ρ) brPro 0 r mi hP brPro_sl
  rw [Nat.zero_add] at this; unfold brPL brMf; exact this

/-! ## What the saving loop leaves -/

section
variable {w : ℕ} (mi : ℕ → BitVec w) (B : ℕ)

/-- Memory after `J` saving steps. -/
def brMsv (J : ℕ) : ℕ → BitVec w := fun x =>
  if x = 0 then BitVec.ofNat w (B + J) else if x = 1 then 1 else if B ≤ x ∧ x ≤ B + J then mi (x - B + 1) else mi x

theorem brMsv_0 (J : ℕ) : brMsv mi B J 0 = BitVec.ofNat w (B + J) := by simp [brMsv]
theorem brMsv_1 (J : ℕ) : brMsv mi B J 1 = 1 := by simp [brMsv]

theorem br_sv_step (hw : 1 ≤ w) (J : ℕ) (hJ : J + 2 < B) (hBw : B + J + 1 < 2 ^ w) :
    brMs (brSv J) (brMsv mi B J) = brMsv mi B (J + 1) := by
  have e0 : (brMsv mi B J 0 + brMsv mi B J 1).toNat = B + J + 1 := by
    rw [brMsv_0, brMsv_1, BitVec.toNat_add, BitVec.toNat_ofNat, br_one w hw,
      Nat.mod_eq_of_lt (by omega : B + J < 2 ^ w), Nat.mod_eq_of_lt hBw]
  have e1 : brMsv mi B J 0 + brMsv mi B J 1 = BitVec.ofNat w (B + (J + 1)) := by
    apply BitVec.eq_of_toNat_eq; rw [e0, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; ring
  have e2 : brMsv mi B J (J + 2) = mi (J + 2) := by
    simp only [brMsv]; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  funext x
  simp only [brSv, brMs_cons, brMs_nil, brM]
  rw [br_upd_same, e1, br_upd_ne _ _ (show J + 2 ≠ 0 by omega), e2]
  have et : (BitVec.ofNat w (B + (J + 1))).toNat = B + J + 1 := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; ring
  rw [et]
  simp only [upd, brMsv]
  by_cases h0 : x = 0
  · subst h0; rw [if_neg (by omega), if_pos rfl, if_pos rfl]
  rw [if_neg h0]
  by_cases hx : x = B + J + 1
  · subst hx; rw [if_pos rfl, if_neg (by omega), if_neg (by omega), if_pos ⟨by omega, by omega⟩]; congr 1; omega
  rw [if_neg hx, if_neg h0, if_neg h0]
  by_cases h1 : x = 1
  · rw [if_pos h1, if_pos h1]
  rw [if_neg h1, if_neg h1]
  by_cases hr : B ≤ x ∧ x ≤ B + J
  · rw [if_pos hr, if_pos ⟨hr.1, by omega⟩]
  · rw [if_neg hr, if_neg (by omega)]

theorem br_sv_loop (hw : 1 ≤ w) : ∀ J, J + 2 ≤ B → B + J + 1 < 2 ^ w →
    brMs ((List.range J).flatMap brSv) (brMsv mi B 0) = brMsv mi B J
  | 0, _, _ => rfl
  | J + 1, hJ, hBw => by
    rw [List.range_succ, List.flatMap_append, brMs_append, br_sv_loop hw J (by omega) (by omega)]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    exact br_sv_step mi B hw J (by omega) (by omega)

end

/-- The chain of array bases. -/
theorem br_chain {w : ℕ} (hw : 1 ≤ w) : ∀ (J : ℕ) (m : ℕ → BitVec w), m 1 = 1 → (m bB).toNat + J < 2 ^ w →
    brMs ((List.range J).map fun a => .add (bB + a + 1) (bB + a) 1) m =
      fun x => if bB ≤ x ∧ x ≤ bB + J then BitVec.ofNat w ((m bB).toNat + (x - bB)) else m x
  | 0, m, _, _ => by
    funext x; simp only [List.range_zero, List.map_nil, brMs_nil]
    split_ifs with h
    · have : x = bB := by omega
      subst this; simp
    · rfl
  | J + 1, m, h1, hJ => by
    rw [List.range_succ, List.map_append, brMs_append, br_chain hw J m h1 (by omega)]
    funext x
    simp only [List.map_cons, List.map_nil, brMs_cons, brMs_nil, brM, upd]
    have hb : (1 : ℕ) < bB := by rw [bB_eq]; omega
    rw [if_neg (show ¬ (bB ≤ 1 ∧ 1 ≤ bB + J) by omega), h1,
      if_pos (show bB ≤ bB + J ∧ bB + J ≤ bB + J by omega)]
    by_cases hx : x = bB + J + 1
    · rw [if_pos hx, if_pos (by omega)]
      subst hx
      rw [show bB + J - bB = J by omega, show bB + J + 1 - bB = J + 1 by omega]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, br_one w hw,
        Nat.mod_eq_of_lt (show (m bB).toNat + J < 2 ^ w by omega),
        Nat.mod_eq_of_lt (show (m bB).toNat + J + 1 < 2 ^ w by omega),
        Nat.mod_eq_of_lt (show (m bB).toNat + (J + 1) < 2 ^ w by omega), Nat.add_assoc]
    · rw [if_neg hx]
      by_cases hr : bB ≤ x ∧ x ≤ bB + J
      · rw [if_pos hr, if_pos ⟨hr.1, by omega⟩]
      · rw [if_neg hr, if_neg (by omega)]

/-! ## Frame: data lists without stores leave other cells alone -/

def brDst : Instr → ℕ
  | .one i => i
  | .add i _ _ => i
  | .sub i _ _ => i
  | .mul i _ _ => i
  | .div i _ _ => i
  | .rem i _ _ => i
  | .and i _ _ => i
  | .or i _ _ => i
  | .xor i _ _ => i
  | .shl i _ _ => i
  | .shr i _ _ => i
  | .load i _ => i
  | _ => 0

def brNS : Instr → Bool
  | .store .. => false
  | _ => true

theorem brM_frame {w : ℕ} (I : Instr) (m : ℕ → BitVec w) (x : ℕ) (hI : brNS I = true) (hx : brDst I ≠ x) :
    brM I m x = m x := by
  cases I <;> simp only [brM, brNS, brDst, Bool.false_eq_true] at hI hx ⊢ <;>
    first | rfl | exact br_upd_ne _ _ (Ne.symm hx)

theorem brMs_frame {w : ℕ} (x : ℕ) : ∀ (l : List Instr) (m : ℕ → BitVec w),
    (∀ I ∈ l, brNS I = true ∧ brDst I ≠ x) → brMs l m x = m x
  | [], _, _ => rfl
  | I :: l, m, h => by
    rw [brMs_cons, brMs_frame x l _ (fun J hJ => h J (by simp [hJ])),
      brM_frame I m x (h I (by simp)).1 (h I (by simp)).2]

theorem brK_frame (t c x : ℕ) (hx : t ≠ x) : ∀ I ∈ brK t c, brNS I = true ∧ brDst I ≠ x := by
  intro I hI; simp only [brK, List.mem_cons, List.mem_replicate] at hI
  rcases hI with rfl | ⟨-, rfl⟩ <;> exact ⟨rfl, hx⟩

/-! ## The memory the prologue leaves -/

section
variable {w : ℕ} (mi : ℕ → BitVec w) (n : ℕ)

/-- Size conditions: `n ≥ 1`, cell `0` holds `n`, and `n·2^17 + brS < 2^(w-1)`. -/
structure BrSz : Prop where
  w1 : 1 ≤ w
  n1 : 1 ≤ n
  c0 : (mi 0).toNat = n
  big : n * brD + brS < 2 ^ (w - 1)

variable {mi n}

theorem BrSz.pw (h : BrSz mi n) : 2 ^ w = 2 * 2 ^ (w - 1) := pow_w w h.w1

theorem BrSz.Bge (h : BrSz mi n) : brD ≤ n * brD := Nat.le_mul_of_pos_left _ h.n1

/-- After the saving loop. -/
theorem br_after_save (h : BrSz mi n) :
    brMs (brP1 ++ brP2 ++ brP3) mi = brMsv mi (n * brD) (brS - 2) := by
  have hpw := h.pw; have hbig := h.big; have hBg := h.Bge; have hw := h.w1
  have hd : (mi 0).toNat * 2 ^ 17 < 2 ^ w := by rw [h.c0, ← brD_eq]; omega
  rw [brMs_append, brMs_append, brP1, br_dbl 17 mi hd, h.c0, ← brD_eq]
  have hBw : n * brD < 2 ^ w := by omega
  have hS : 2 ≤ brS := by rw [brS_eq]; omega
  have hDS : brS ≤ brD := by rw [brS_eq, brD_eq]; omega
  have e2 : brMs brP2 (upd mi 0 (BitVec.ofNat w (n * brD))) = brMsv mi (n * brD) 0 := by
    funext x
    simp only [brP2, brMs_cons, brMs_nil, brM, upd, brMsv, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hBw,
      Nat.add_zero, if_true]
    have hB0 : n * brD ≠ 0 := by omega
    have hB1 : n * brD ≠ 1 := by omega
    by_cases h1 : x = 1
    · subst h1; simp
    by_cases h0 : x = 0
    · subst h0; simp [hB0, Ne.symm hB0]
    by_cases hx : x = n * brD
    · subst hx; simp [hB0, hB1]
    · have : ¬ (n * brD ≤ x ∧ x ≤ n * brD) := by omega
      simp [h1, h0, hx, this]
  rw [e2, brP3]
  exact br_sv_loop mi _ hw _ (by omega) (by omega)

end


/-! ## The tail and the final memory -/

theorem brPro_split : brPro = brP1 ++ brP2 ++ brP3 ++ (brTA ++ brTB ++ brTC ++ brTD ++ brTE ++ brTF) ++ brTG := by
  simp only [brPro, List.append_assoc]

theorem br_after_save' {w : ℕ} {mi : ℕ → BitVec w} {n : ℕ} (h : BrSz mi n) :
    brMs brP3 (brMs brP2 (brMs brP1 mi)) = brMsv mi (n * brD) (brS - 2) := by
  have := br_after_save h; simp only [brMs_append] at this; exact this

theorem br_shr {w : ℕ} (x y : BitVec w) : (x >>> y).toNat = x.toNat / 2 ^ y.toNat := by
  simp [Nat.shiftRight_eq_div_pow]

theorem brTail_frame (x : ℕ) (hx : brS ≤ x) :
    ∀ I ∈ brTA ++ brTB ++ brTC ++ brTD ++ brTE ++ brTF ++ brTG, brNS I = true ∧ brDst I ≠ x := by
  have hS := brS_eq; have hA := brA_eq; have hb := bB_eq
  intro I hI
  simp only [List.mem_append] at hI
  rcases hI with (((((h | h) | h) | h) | h) | h) | h
  · exact brK_frame _ _ _ (by omega) I h
  · simp only [brTB, List.mem_cons, List.mem_nil_iff, or_false] at h; subst h
    exact ⟨rfl, by simp only [brDst]; omega⟩
  · exact brK_frame _ _ _ (by omega) I h
  · simp only [brTD, List.mem_cons, List.mem_nil_iff, or_false] at h
    rcases h with rfl | rfl <;> exact ⟨rfl, by simp only [brDst]; omega⟩
  · exact brK_frame _ _ _ (by omega) I h
  · simp only [brTF, List.mem_cons, List.mem_nil_iff, or_false] at h
    rcases h with rfl | rfl | rfl | rfl <;> exact ⟨rfl, by simp only [brDst]; omega⟩
  · simp only [brTG, List.mem_map, List.mem_range] at h; obtain ⟨a, ha, rfl⟩ := h
    exact ⟨rfl, by simp only [brDst]; omega⟩

section
variable {w : ℕ} (mi : ℕ → BitVec w) (n : ℕ)

/-- What the prologue leaves in memory `M`. -/
structure BrOut (M : ℕ → BitVec w) : Prop where
  z : M 0 = 0
  o : M 1 = 1
  a3 : (M 3).toNat = brA
  rn : (M 2000).toNat = n
  rb : (M 2001).toNat = n * brD
  base : ∀ a < brA, (M (bB + a)).toNat = 2 ^ (w - 1) + a
  sv : ∀ k, 1 ≤ k → k < brS → M (n * brD + k - 1) = mi k
  hi : ∀ x, brS ≤ x → (x < n * brD ∨ n * brD + (brS - 2) < x) → M x = mi x

variable {mi n}

theorem br_out (h : BrSz mi n) : BrOut mi n (brMf mi) := by
  have hpw := h.pw; have hbig := h.big; have hBg := h.Bge; have hw := h.w1
  have hS := brS_eq; have hA := brA_eq; have hb := bB_eq
  have hDS : brS ≤ brD := by rw [brS_eq, brD_eq]; omega
  have hBw : n * brD + brS < 2 ^ w := by omega
  have hH : 1 ≤ 2 ^ (w - 1) := Nat.one_le_two_pow
  have e : brMf mi = brMs brTG (brMs brTF (brMs brTE (brMs brTD (brMs brTC (brMs brTB (brMs brTA
      (brMsv mi (n * brD) (brS - 2)))))))) := by
    rw [brMf, brPro]; simp only [brMs_append]; rw [br_after_save' h]
  obtain ⟨M1, hM1⟩ : ∃ M, M = brMsv mi (n * brD) (brS - 2) := ⟨_, rfl⟩
  have f0 : M1 0 = BitVec.ofNat w (n * brD + (brS - 2)) := by rw [hM1]; exact brMsv_0 _ _ _
  have f1 : M1 1 = 1 := by rw [hM1]; exact brMsv_1 _ _ _
  rw [← hM1] at e
  -- brTA
  rw [show brMs brTA M1 = upd M1 2002 (BitVec.ofNat w (brS - 2)) from
    brK_eff hw _ _ (by omega) _ f1 (by omega)] at e
  obtain ⟨M2, hM2⟩ : ∃ M, M = upd M1 2002 (BitVec.ofNat w (brS - 2)) := ⟨_, rfl⟩
  rw [← hM2] at e
  have g0 : M2 0 = M1 0 := by rw [hM2]; simp [upd]
  have g1 : M2 1 = 1 := by rw [hM2]; simp [upd, f1]
  have g2 : M2 2002 = BitVec.ofNat w (brS - 2) := by rw [hM2]; simp [upd]
  -- brTB
  obtain ⟨M3, hM3⟩ : ∃ M, M = brMs brTB M2 := ⟨_, rfl⟩
  rw [← hM3] at e
  have k1 : M3 1 = 1 := by rw [hM3]; simp [brTB, brM, upd, g1]
  have k0 : M3 0 = M1 0 := by rw [hM3]; simp [brTB, brM, upd, g0]
  have k2 : (M3 2001).toNat = n * brD := by
    rw [hM3]; simp only [brTB, brMs_cons, brMs_nil, brM, br_upd_same, g0, g2, f0]
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (show brS - 2 < 2 ^ w by omega),
      Nat.mod_eq_of_lt (show n * brD + (brS - 2) < 2 ^ w by omega), show 2 ^ w - (brS - 2) + (n * brD + (brS - 2)) = n * brD + 2 ^ w by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  -- brTC
  rw [show brMs brTC M3 = upd M3 2002 (BitVec.ofNat w 17) from
    brK_eff hw _ _ (by omega) _ k1 (by omega)] at e
  obtain ⟨M4, hM4⟩ : ∃ M, M = upd M3 2002 (BitVec.ofNat w 17) := ⟨_, rfl⟩
  rw [← hM4] at e
  have l1 : M4 1 = 1 := by rw [hM4]; simp [upd, k1]
  have l2 : M4 2002 = BitVec.ofNat w 17 := by rw [hM4]; simp [upd]
  have l3 : M4 2001 = M3 2001 := by rw [hM4]; simp [upd]
  -- brTD
  obtain ⟨M5, hM5⟩ : ∃ M, M = brMs brTD M4 := ⟨_, rfl⟩
  rw [← hM5] at e
  have m0 : M5 0 = 0 := by rw [hM5]; simp [brTD, brM, upd]
  have m1 : M5 1 = 1 := by rw [hM5]; simp [brTD, brM, upd, l1]
  have m3 : M5 2001 = M3 2001 := by rw [hM5]; simp [brTD, brM, upd, l3]
  have m2 : (M5 2000).toNat = n := by
    rw [hM5]; simp only [brTD, brMs_cons, brMs_nil, brM]
    rw [br_upd_ne _ _ (by omega), br_upd_same, l3, l2, br_shr, k2, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (show 17 < 2 ^ w by omega), ← brD_eq, Nat.mul_div_cancel _ (by rw [brD_eq]; omega)]
  -- brTE
  rw [show brMs brTE M5 = upd M5 3 (BitVec.ofNat w brA) from
    brK_eff hw _ _ (by omega) _ m1 (by omega)] at e
  obtain ⟨M6, hM6⟩ : ∃ M, M = upd M5 3 (BitVec.ofNat w brA) := ⟨_, rfl⟩
  rw [← hM6] at e
  have p0 : M6 0 = 0 := by rw [hM6]; simp [upd, m0]
  have p1 : M6 1 = 1 := by rw [hM6]; simp [upd, m1]
  have p3 : (M6 3).toNat = brA := by
    rw [hM6]; simp only [br_upd_same, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  have p4 : (M6 2000).toNat = n := by rw [hM6, br_upd_ne _ _ (by omega)]; exact m2
  have p5 : (M6 2001).toNat = n * brD := by rw [hM6, br_upd_ne _ _ (by omega), m3]; exact k2
  -- brTF
  obtain ⟨M7, hM7⟩ : ∃ M, M = brMs brTF M6 := ⟨_, rfl⟩
  rw [← hM7] at e
  have q : ∀ x, x ≠ 2003 → x ≠ bB → M7 x = M6 x := by
    intro x h1 h2; rw [hM7]; simp [brTF, brM, upd, h1, h2]
  have qe : M7 bB = (((M6 0 - M6 1) >>> M6 1) + M6 1) + M6 0 := by
    rw [hM7]; simp [brTF, brM, upd, bB_eq]
  have qb : (M7 bB).toNat = 2 ^ (w - 1) := by
    have hz : (0 : BitVec w).toNat = 0 := by simp
    rw [qe, p0, p1]
    simp only [BitVec.toNat_add, br_shr, BitVec.toNat_sub, br_one w hw, hz, Nat.add_zero, Nat.pow_one]
    rw [Nat.mod_eq_of_lt (show 2 ^ w - 1 < 2 ^ w by omega), show (2 ^ w - 1) / 2 = 2 ^ (w - 1) - 1 by omega,
      show 2 ^ (w - 1) - 1 + 1 = 2 ^ (w - 1) by omega, Nat.mod_eq_of_lt (show 2 ^ (w - 1) < 2 ^ w by omega)]
    try rw [Nat.mod_eq_of_lt (show 2 ^ (w - 1) < 2 ^ w by omega)]
  -- brTG
  have hch := br_chain hw (brA - 1) M7 (by rw [q 1 (by omega) (by omega)]; exact p1)
    (by rw [qb]; omega)
  rw [brTG, hch] at e
  have hlo : ∀ x, x < bB → x ≠ 2003 → brMf mi x = M6 x := by
    intro x hx hx3; rw [e]; dsimp only; rw [if_neg (by omega), q x hx3 (by omega)]
  have hS2 : ∀ x, brS ≤ x → brMf mi x = M1 x := by
    intro x hx
    have := brMs_frame x (brTA ++ brTB ++ brTC ++ brTD ++ brTE ++ brTF ++ brTG) M1 (brTail_frame x hx)
    rw [← this, brMf, brPro]; simp only [brMs_append]; rw [br_after_save' h, ← hM1]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hlo 0 (by omega) (by omega)]; exact p0
  · rw [hlo 1 (by omega) (by omega)]; exact p1
  · rw [hlo 3 (by omega) (by omega)]; exact p3
  · rw [hlo 2000 (by omega) (by omega)]; exact p4
  · rw [hlo 2001 (by omega) (by omega)]; exact p5
  · intro a ha
    rw [e]; dsimp only; rw [if_pos ⟨by omega, by omega⟩, BitVec.toNat_ofNat, qb, Nat.mod_eq_of_lt (by omega)]; omega
  · intro k hk1 hk2
    rw [hS2 _ (by omega), hM1, brMsv, if_neg (by omega), if_neg (by omega), if_pos ⟨by omega, by omega⟩]
    congr 1; omega
  · intro x hx hr
    rw [hS2 _ hx, hM1, brMsv, if_neg (by omega), if_neg (by omega), if_neg (by omega)]

end

end SS.Fast.Impl

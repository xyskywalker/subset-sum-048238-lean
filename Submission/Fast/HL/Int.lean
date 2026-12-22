import Submission.Fast.HL.Fold

/-!
# Signed integers in words (two's complement)

`zenc w z = z mod 2^w` as a natural number. Addition, subtraction and multiplication of words agree with the
integer operations; the sign is the test `zenc z < 2^(w-1)` when `|z| < 2^(w-1)`.
-/

namespace SS.Fast.Impl.HL

/-- Two's complement code of an integer. -/
def zenc (w : ℕ) (z : ℤ) : ℕ := (z % (2 ^ w : ℤ)).toNat

theorem zenc_cast (w : ℕ) (z : ℤ) : (zenc w z : ℤ) = z % (2 ^ w : ℤ) := by
  unfold zenc; rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by positivity))]

theorem zenc_lt (w : ℕ) (z : ℤ) : zenc w z < 2 ^ w := by
  have h := Int.emod_lt_of_pos z (show (0 : ℤ) < 2 ^ w by positivity)
  have := zenc_cast w z
  have h2 : ((zenc w z : ℕ) : ℤ) < ((2 ^ w : ℕ) : ℤ) := by push_cast; omega
  exact_mod_cast h2

theorem zenc_mod (w : ℕ) (z : ℤ) : ((zenc w z : ℕ) : ℤ) % 2 ^ w = z % 2 ^ w := by
  rw [zenc_cast, Int.emod_emod_of_dvd _ (dvd_refl _)]

theorem zenc_natCast (w x : ℕ) (hx : x < 2 ^ w) : zenc w x = x := by
  have : ((x : ℤ) % (2 ^ w : ℤ)) = x := Int.emod_eq_of_lt (by omega) (by exact_mod_cast hx)
  unfold zenc; rw [this]; simp

theorem zenc_eq_iff (w : ℕ) (z : ℤ) (u : ℕ) : zenc w z = u ↔ (u : ℤ) = z % (2 ^ w : ℤ) := by
  rw [← zenc_cast]; omega

theorem zenc_add (w : ℕ) (a b : ℤ) : opv w .add (zenc w a) (zenc w b) = zenc w (a + b) := by
  unfold opv
  rw [eq_comm, zenc_eq_iff]
  push_cast
  rw [Int.add_emod, zenc_mod, zenc_mod, ← Int.add_emod]

theorem zenc_mul (w : ℕ) (a b : ℤ) : opv w .mul (zenc w a) (zenc w b) = zenc w (a * b) := by
  unfold opv
  rw [eq_comm, zenc_eq_iff]
  push_cast
  rw [Int.mul_emod, zenc_mod, zenc_mod, ← Int.mul_emod]

theorem zenc_sub (w : ℕ) (a b : ℤ) : opv w .sub (zenc w a) (zenc w b) = zenc w (a - b) := by
  unfold opv
  rw [eq_comm, zenc_eq_iff]
  have hb := zenc_lt w b
  rw [Int.natCast_mod, Nat.cast_add, Nat.cast_sub hb.le, zenc_cast, zenc_cast]; push_cast
  rw [show (2 ^ w - b % 2 ^ w + a % 2 ^ w : ℤ) = (a % 2 ^ w - b % 2 ^ w) + 2 ^ w * 1 by ring,
    Int.add_mul_emod_self_left, ← Int.sub_emod]

theorem zenc_neg (w : ℕ) (b : ℤ) : opv w .sub 0 (zenc w b) = zenc w (-b) := by
  have := zenc_sub w 0 b
  rw [show zenc w 0 = 0 by simp [zenc]] at this
  simpa using this

theorem emod_small (w : ℕ) (hw : 1 ≤ w) (z : ℤ) (hz1 : -2 ^ (w - 1) ≤ z) (hz2 : z < 2 ^ (w - 1)) :
    z % 2 ^ w = if 0 ≤ z then z else z + 2 ^ w := by
  have e : (2 : ℤ) ^ w = 2 * 2 ^ (w - 1) := by
    rw [← pow_succ']; congr 1; omega
  split_ifs with h
  · exact Int.emod_eq_of_lt h (by omega)
  · rw [← Int.add_mul_emod_self_left z (2 ^ w) 1, mul_one]
    exact Int.emod_eq_of_lt (by omega) (by omega)

/-- The sign test. -/
theorem zenc_nonneg_iff (w : ℕ) (hw : 1 ≤ w) (z : ℤ) (hz1 : -2 ^ (w - 1) ≤ z) (hz2 : z < 2 ^ (w - 1)) :
    zenc w z < 2 ^ (w - 1) ↔ 0 ≤ z := by
  have e : (2 : ℤ) ^ w = 2 * 2 ^ (w - 1) := by
    rw [← pow_succ']; congr 1; omega
  have hc := zenc_cast w z
  rw [emod_small w hw z hz1 hz2] at hc
  have key : ((zenc w z : ℕ) : ℤ) < ((2 ^ (w - 1) : ℕ) : ℤ) ↔ 0 ≤ z := by
    push_cast; split_ifs at hc with h <;> constructor <;> intro <;> omega
  rw [← key]; exact_mod_cast Iff.rfl

theorem zenc_of_nonneg (w : ℕ) (z : ℤ) (h0 : 0 ≤ z) (h1 : z < 2 ^ w) : (zenc w z : ℤ) = z := by
  rw [zenc_cast, Int.emod_eq_of_lt h0 h1]

/-- `zenc` is injective on `[-2^(w-1), 2^(w-1))`. -/
theorem zenc_inj (w : ℕ) (hw : 1 ≤ w) (a b : ℤ) (ha1 : -2 ^ (w - 1) ≤ a) (ha2 : a < 2 ^ (w - 1))
    (hb1 : -2 ^ (w - 1) ≤ b) (hb2 : b < 2 ^ (w - 1)) (h : zenc w a = zenc w b) : a = b := by
  have e : (2 : ℤ) ^ w = 2 * 2 ^ (w - 1) := by
    rw [← pow_succ']; congr 1; omega
  have h1 := zenc_cast w a
  have h2 := zenc_cast w b
  rw [emod_small w hw a ha1 ha2] at h1
  rw [emod_small w hw b hb1 hb2] at h2
  rw [h] at h1
  split_ifs at h1 h2 <;> omega

theorem neg_ceil_div (z Y : ℤ) (hY : 0 < Y) : -((-z + Y - 1) / Y) = z / Y := by
  have h1 := Int.emod_add_mul_ediv (-z + Y - 1) Y
  have h2 := Int.emod_add_mul_ediv z Y
  have h3 := Int.emod_nonneg (-z + Y - 1) hY.ne'
  have h4 := Int.emod_lt_of_pos (-z + Y - 1) hY
  have h5 := Int.emod_nonneg z hY.ne'
  have h6 := Int.emod_lt_of_pos z hY
  set q1 := (-z + Y - 1) / Y
  set q := z / Y
  have key : Y * (q + q1) = -(z % Y) - (-z + Y - 1) % Y + Y - 1 := by linarith
  have hlo : q + q1 ≤ 0 := by
    by_contra h; push_neg at h
    have : Y * 1 ≤ Y * (q + q1) := mul_le_mul_of_nonneg_left (by omega) hY.le
    linarith
  have hhi : 0 ≤ q + q1 := by
    by_contra h; push_neg at h
    have : Y * (q + q1) ≤ Y * (-1) := mul_le_mul_of_nonneg_left (by omega) hY.le
    linarith
  omega

/-- Floor division of a signed word by a positive word; register `h` holds `2^(w-1)`. -/
def sdivC (t x y h : ℕ) : Cm :=
  .ite (.r x) (.r h) (.asg t (.bin .div (.r x) (.r y)))
    (.asg t (.bin .sub (.k 0) (.bin .div (.bin .sub (.bin .add (.bin .sub (.k 0) (.r x)) (.r y)) (.k 1)) (.r y))))

theorem sdivC_den (E : Env) (hw : 2 ≤ E.w) (t x y h : ℕ) (σ : St) (z : ℤ) (Y : ℕ)
    (hx : σ.reg x = zenc E.w z) (hy : σ.reg y = Y) (hY : 0 < Y) (hYw : Y < 2 ^ (E.w - 2))
    (hh : σ.reg h = 2 ^ (E.w - 1)) (hz1 : -2 ^ (E.w - 2) ≤ z) (hz2 : z < 2 ^ (E.w - 2)) :
    ∃ c, den E (sdivC t x y h) σ = (.ok (σ.set t (zenc E.w (z / Y))), c) ∧ c ≤ 20 := by
  have e1 : (2 : ℤ) ^ (E.w - 1) = 2 * 2 ^ (E.w - 2) := by rw [← pow_succ']; congr 1; omega
  have e0 : (2 : ℤ) ^ E.w = 2 * 2 ^ (E.w - 1) := by rw [← pow_succ']; congr 1; omega
  have n1 : (2 : ℕ) ^ (E.w - 1) = 2 * 2 ^ (E.w - 2) := by rw [← pow_succ']; congr 1; omega
  have n0 : (2 : ℕ) ^ E.w = 2 * 2 ^ (E.w - 1) := by rw [← pow_succ']; congr 1; omega
  have hxl := zenc_lt E.w z
  have hxm : σ.reg x % 2 ^ E.w = σ.reg x := Nat.mod_eq_of_lt (by rw [hx]; exact hxl)
  have hym : σ.reg y % 2 ^ E.w = σ.reg y := Nat.mod_eq_of_lt (by rw [hy]; omega)
  have hhm : σ.reg h % 2 ^ E.w = σ.reg h := Nat.mod_eq_of_lt (by rw [hh]; omega)
  have h0 : (0 : ℕ) % 2 ^ E.w = 0 := by simp
  have h1 : (1 : ℕ) % 2 ^ E.w = 1 := Nat.mod_eq_of_lt (Nat.one_lt_two_pow (by omega))
  have hsg := zenc_nonneg_iff E.w (by omega) z (by omega) (by omega)
  by_cases hz : 0 ≤ z
  · have hlt : σ.reg x < σ.reg h := by rw [hx, hh]; exact hsg.2 hz
    have hv : zenc E.w z = z.toNat := by
      have := zenc_of_nonneg E.w z hz (by omega); omega
    have hq : zenc E.w (z / Y) = z.toNat / Y := by
      have hq0 : 0 ≤ z / Y := Int.ediv_nonneg hz (by omega)
      have hq1 : z / Y ≤ z := Int.ediv_le_self _ hz
      have := zenc_of_nonneg E.w (z / Y) hq0 (by omega)
      have h2 : ((z.toNat / Y : ℕ) : ℤ) = z / Y := by
        rw [Int.natCast_ediv, Int.toNat_of_nonneg hz]
      omega
    have hd : (z.toNat / Y) % 2 ^ E.w = z.toNat / Y := Nat.mod_eq_of_lt (by
      have := Nat.div_le_self z.toNat Y; omega)
    refine ⟨7, ?_, by norm_num⟩
    simp only [sdivC, den, ev, sf, hxm, hym, hhm, Bool.and_self, if_true]
    rw [if_pos hlt]
    simp only [opv, hx, hy, hv, hd, hq, hym, Nat.mod_eq_of_lt (show Y < 2 ^ E.w by omega), ecost_r, ecost_bin]
  · have hlt : ¬ σ.reg x < σ.reg h := by rw [hx, hh]; exact fun h' => hz (hsg.1 h')
    refine ⟨18, ?_, by norm_num⟩
    simp only [sdivC, den, ev, sf, hxm, hym, hhm, Bool.and_self, if_true, h0, h1]
    rw [if_neg hlt]
    simp only [ecost_r, ecost_bin, ecost_k, cc_zero, cc_one]
    have hY' : σ.reg y = zenc E.w Y := by rw [hy, zenc_natCast _ _ (by omega)]
    have hA : opv E.w .sub (opv E.w .add (opv E.w .sub 0 (σ.reg x)) (σ.reg y)) 1 = zenc E.w (-z + Y - 1) := by
      rw [hx, zenc_neg, hY', ← zenc_natCast E.w 1 (Nat.one_lt_two_pow (by omega)), zenc_add, zenc_sub]
      push_cast; rfl
    have hpos : 0 ≤ -z + Y - 1 := by omega
    have hlt2 : -z + Y - 1 < 2 ^ E.w := by
      have : (Y : ℤ) < 2 ^ (E.w - 2) := by exact_mod_cast hYw
      omega
    have hu := zenc_of_nonneg E.w _ hpos hlt2
    have hq0 : 0 ≤ (-z + Y - 1) / Y := Int.ediv_nonneg hpos (by omega)
    have hq1 : (-z + Y - 1) / Y ≤ -z + Y - 1 := Int.ediv_le_self _ hpos
    have hB : opv E.w .div (zenc E.w (-z + Y - 1)) (σ.reg y) = zenc E.w ((-z + Y - 1) / Y) := by
      simp only [opv, hy]
      have h3 := zenc_of_nonneg E.w ((-z + Y - 1) / Y) hq0 (by omega)
      have : ((zenc E.w (-z + Y - 1) / Y : ℕ) : ℤ) = (-z + Y - 1) / Y := by
        rw [Int.natCast_ediv, hu]
      omega
    rw [hA, hB, zenc_neg, neg_ceil_div z Y (by omega), Nat.mod_eq_of_lt (zenc_lt _ _)]

end SS.Fast.Impl.HL

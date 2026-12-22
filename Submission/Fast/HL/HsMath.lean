import Submission.Fast.Harmonic.HsEst
import Submission.Fast.HL.Fix
import Submission.Fast.HL.WfB

/-!
# Pillar A Word-RAM Shared Register/Array Map & Core Math Subroutines (`HL/HsMath.lean`)

Establishes the conflict-free Pillar A Word-RAM layout (registers `700..1099` avoiding `900..919`
reserved by `Draw/p2C`; arrays `130..165` plus read-only `arr 2` (`wt % P`), `arr 9, 10` (`tabE F F`),
and `arr 3` (`aPhi`)), and verifies the core arithmetic building blocks matching `Harmonic/*`
bit-for-bit:
1. `hsCmulWide_den`: general-magnitude `Fix.cmulC` theorem (`2 * Ma * Mb < 2^(E.w - 2)`).
2. `hsLog2C`: `O(lim)` exact `Nat.log2 X` via `lim` right-shifts (`X < 2^(lim + 1)`).
3. `hsE16TabC`: populates `aHsE16Re/Im[0..15] = zenc (e16Tab k)` via `tabC`/`expC` at `(16, 4)`.
4. `hsTwopiC`: `O(1)` lookup `hsTwopi = twopiF F` directly from `arr 10 (F / 2 + 2)`.
5. `hsWJTabC`: `O(n)` construction of `aHsWJ` (`wJ F j`), `aHsWJP` (`wJPref F j`), `hsWJT`,
   `hsZpow` (`ZpowF F n`), `aHsRs` (`RsNat n s`), `aHsSkOff`, and `hsSkTot`.
6. `hsGeomSumC`: `O(F)` exact `geomSumF F F P L a`.
7. `hsFNormC` & `hsClassIdxC`: `O(n^2 F)` exact `fNormF` and `O(F)` exact `classIdx`.
8. `hsJcQC`: `O(n F)` exact `jcQ F F P (Qmod n) t k φ wt`.
-/

open Finset SS.Fast SS.Fast.Det SS.Fast.Harmonic

namespace SS.Fast.Impl.HL

/-! ## 1. Canonical Pillar A Register & Array Map -/

-- Persistent Pillar A parameters (700..735, preserved across targets and subcalls)
scoped notation "hsN" => (700 : ℕ)
scoped notation "hsF" => (701 : ℕ)
scoped notation "hsQ2F" => (702 : ℕ)
scoped notation "hsQmod" => (703 : ℕ)
scoped notation "hsQShift" => (704 : ℕ)
scoped notation "hsEpsD" => (705 : ℕ)
scoped notation "hsTwopi" => (706 : ℕ)
scoped notation "hsWJT" => (707 : ℕ)
scoped notation "hsWJP2" => (708 : ℕ)
scoped notation "hsZpow" => (709 : ℕ)
scoped notation "hsSMax" => (710 : ℕ)
scoped notation "hsKa" => (711 : ℕ)
scoped notation "hsTRec" => (712 : ℕ)
scoped notation "hsMTay" => (713 : ℕ)
scoped notation "hsLmP2" => (714 : ℕ)
scoped notation "hsLmKmP2" => (715 : ℕ)
scoped notation "hsRm" => (716 : ℕ)
scoped notation "hsKpr" => (717 : ℕ)
scoped notation "hsFftK" => (718 : ℕ)
scoped notation "hsFftN" => (719 : ℕ)
scoped notation "hsWBase" => (720 : ℕ)
scoped notation "hsShiftOut" => (721 : ℕ)
scoped notation "hsDGR3" => (722 : ℕ)
scoped notation "hsP" => (723 : ℕ)
scoped notation "hsP2" => (724 : ℕ)
scoped notation "hsPm1P2" => (725 : ℕ)
scoped notation "hsDCls" => (726 : ℕ)
scoped notation "hsRPh" => (727 : ℕ)
scoped notation "hsTgt" => (728 : ℕ)
scoped notation "hsOk" => (729 : ℕ)
scoped notation "hsA1" => (730 : ℕ)
scoped notation "hsA2" => (731 : ℕ)
scoped notation "hsSkTot" => (732 : ℕ)
scoped notation "hsLogQ" => (733 : ℕ)
scoped notation "hsTwo" => (734 : ℕ)

-- HsMath scratch registers (740..789)
scoped notation "hmI" => (740 : ℕ)
scoped notation "hmJ" => (741 : ℕ)
scoped notation "hmK" => (742 : ℕ)
scoped notation "hmP" => (743 : ℕ)
scoped notation "hmL" => (744 : ℕ)
scoped notation "hmA" => (745 : ℕ)
scoped notation "hmR1" => (746 : ℕ)
scoped notation "hmR2" => (747 : ℕ)
scoped notation "hmT1" => (748 : ℕ)
scoped notation "hmT2" => (749 : ℕ)
scoped notation "hmT3" => (750 : ℕ)
scoped notation "hmT4" => (751 : ℕ)
scoped notation "hmT5" => (752 : ℕ)
scoped notation "hmT6" => (753 : ℕ)
scoped notation "hmT7" => (754 : ℕ)
scoped notation "hmT8" => (755 : ℕ)
scoped notation "hmOut" => (756 : ℕ)
scoped notation "hmCls" => (757 : ℕ)
scoped notation "hmLim" => (758 : ℕ)
scoped notation "hmAcc" => (759 : ℕ)
scoped notation "hmS" => (760 : ℕ)
scoped notation "hmAng" => (761 : ℕ)
scoped notation "hmCh" => (762 : ℕ)
scoped notation "hmP10" => (763 : ℕ)
scoped notation "hmP137" => (764 : ℕ)
scoped notation "hmN30" => (765 : ℕ)
scoped notation "hmOff" => (766 : ℕ)
scoped notation "hmM1" => (767 : ℕ)
scoped notation "hmM2" => (768 : ℕ)
scoped notation "hmLim1" => (769 : ℕ)
scoped notation "hmLim2" => (770 : ℕ)
scoped notation "hmSavF" => (771 : ℕ)
scoped notation "hmSavQ" => (772 : ℕ)
scoped notation "hmSavL" => (773 : ℕ)

-- HsFft scratch registers (790..849)
scoped notation "hfK" => (790 : ℕ)
scoped notation "hfN" => (791 : ℕ)
scoped notation "hfS" => (792 : ℕ)
scoped notation "hfLen" => (793 : ℕ)
scoped notation "hfStr" => (794 : ℕ)
scoped notation "hfStr2" => (795 : ℕ)
scoped notation "hfJ" => (796 : ℕ)
scoped notation "hfQ" => (797 : ℕ)
scoped notation "hfIdxE" => (798 : ℕ)
scoped notation "hfIdxO" => (799 : ℕ)
scoped notation "hfIdx1" => (800 : ℕ)
scoped notation "hfIdx2" => (801 : ℕ)
scoped notation "hfE1" => (802 : ℕ)
scoped notation "hfE2" => (803 : ℕ)
scoped notation "hfO1" => (804 : ℕ)
scoped notation "hfO2" => (805 : ℕ)
scoped notation "hfTw1" => (806 : ℕ)
scoped notation "hfTw2" => (807 : ℕ)
scoped notation "hfM1" => (808 : ℕ)
scoped notation "hfM2" => (809 : ℕ)
scoped notation "hfI" => (810 : ℕ)
scoped notation "hfD" => (811 : ℕ)
scoped notation "hfR" => (812 : ℕ)
scoped notation "hfM" => (813 : ℕ)
scoped notation "hfMTay" => (814 : ℕ)
scoped notation "hfT1" => (815 : ℕ)
scoped notation "hfT2" => (816 : ℕ)
scoped notation "hfT3" => (817 : ℕ)
scoped notation "hfT4" => (818 : ℕ)
scoped notation "hfDen" => (819 : ℕ)
scoped notation "hfOff" => (820 : ℕ)
scoped notation "hfQ0" => (821 : ℕ)
scoped notation "hfR0" => (822 : ℕ)
scoped notation "hfA" => (823 : ℕ)
scoped notation "hfB" => (824 : ℕ)
scoped notation "hfC0" => (825 : ℕ)
scoped notation "hfCr" => (826 : ℕ)
scoped notation "hfKlen" => (827 : ℕ)
scoped notation "hfG" => (828 : ℕ)
scoped notation "hfPbin" => (829 : ℕ)
scoped notation "hfRem" => (830 : ℕ)
scoped notation "hfU" => (831 : ℕ)
scoped notation "hfAng" => (832 : ℕ)
scoped notation "hfB1" => (833 : ℕ)
scoped notation "hfB2" => (834 : ℕ)
scoped notation "hfSg" => (835 : ℕ)
scoped notation "hfW" => (836 : ℕ)
scoped notation "hfPh" => (837 : ℕ)
scoped notation "hfP2K" => (838 : ℕ)
scoped notation "hfSavL" => (839 : ℕ)
scoped notation "hfUBase" => (840 : ℕ)

-- HsRec scratch registers (850..899)
scoped notation "hrR" => (850 : ℕ)
scoped notation "hrM" => (851 : ℕ)
scoped notation "hrH" => (852 : ℕ)
scoped notation "hrQ" => (853 : ℕ)
scoped notation "hrBest" => (854 : ℕ)
scoped notation "hrBestV" => (855 : ℕ)
scoped notation "hrK" => (856 : ℕ)
scoped notation "hrJ" => (857 : ℕ)
scoped notation "hrIdx" => (858 : ℕ)
scoped notation "hrU01" => (859 : ℕ)
scoped notation "hrU02" => (860 : ℕ)
scoped notation "hrUr1" => (861 : ℕ)
scoped notation "hrUr2" => (862 : ℕ)
scoped notation "hrW1" => (863 : ℕ)
scoped notation "hrW2" => (864 : ℕ)
scoped notation "hrD1" => (865 : ℕ)
scoped notation "hrD2" => (866 : ℕ)
scoped notation "hrVal" => (867 : ℕ)
scoped notation "hrPow" => (868 : ℕ)
scoped notation "hrLim" => (869 : ℕ)
scoped notation "hrOut" => (870 : ℕ)
scoped notation "hrStep" => (871 : ℕ)
scoped notation "hrT" => (872 : ℕ)

-- HsSketch scratch registers (920..969) (900..919 reserved for Draw/p2C!)
scoped notation "hkI" => (920 : ℕ)
scoped notation "hkS" => (921 : ℕ)
scoped notation "hkT" => (922 : ℕ)
scoped notation "hkR" => (923 : ℕ)
scoped notation "hkOff" => (924 : ℕ)
scoped notation "hkMask" => (925 : ℕ)
scoped notation "hkBit" => (926 : ℕ)
scoped notation "hkSg" => (927 : ℕ)
scoped notation "hkW" => (928 : ℕ)
scoped notation "hkPh" => (929 : ℕ)
scoped notation "hkOk" => (930 : ℕ)
scoped notation "hkU" => (931 : ℕ)
scoped notation "hkJ" => (932 : ℕ)
scoped notation "hkB" => (933 : ℕ)
scoped notation "hkL" => (934 : ℕ)
scoped notation "hkDW" => (935 : ℕ)
scoped notation "hkDPh" => (936 : ℕ)
scoped notation "hkX" => (937 : ℕ)
scoped notation "hkSM1" => (938 : ℕ)

-- HsTop scratch registers (970..1049)
scoped notation "htI" => (970 : ℕ)
scoped notation "htJ" => (971 : ℕ)
scoped notation "htTr" => (972 : ℕ)
scoped notation "htS" => (973 : ℕ)
scoped notation "htR" => (974 : ℕ)
scoped notation "htH" => (975 : ℕ)
scoped notation "htA" => (976 : ℕ)
scoped notation "htB" => (977 : ℕ)
scoped notation "htM" => (978 : ℕ)
scoped notation "htC0" => (979 : ℕ)
scoped notation "htCr" => (980 : ℕ)
scoped notation "htKj" => (981 : ℕ)
scoped notation "htCandN" => (982 : ℕ)
scoped notation "htSum1" => (983 : ℕ)
scoped notation "htSum2" => (984 : ℕ)
scoped notation "htRaw1" => (985 : ℕ)
scoped notation "htRaw2" => (986 : ℕ)
scoped notation "htL" => (987 : ℕ)
scoped notation "htKmod" => (988 : ℕ)
scoped notation "htD1" => (989 : ℕ)
scoped notation "htR1" => (990 : ℕ)
scoped notation "htSM1" => (991 : ℕ)
scoped notation "htOK" => (992 : ℕ)
scoped notation "htPow2" => (993 : ℕ)
scoped notation "htLval" => (994 : ℕ)

-- Pillar A arrays (130..165, completely disjoint from Liu5 100..127 and inputs 2, 9, 10)
scoped notation "aHsPhi" => (3 : ℕ)
scoped notation "aHsE16Re" => (130 : ℕ)
scoped notation "aHsE16Im" => (131 : ℕ)
scoped notation "aHsWJ" => (132 : ℕ)
scoped notation "aHsWJP" => (133 : ℕ)
scoped notation "aHsRs" => (134 : ℕ)
scoped notation "aHsSkOff" => (135 : ℕ)
scoped notation "aHsSkSg" => (136 : ℕ)
scoped notation "aHsSkW" => (137 : ℕ)
scoped notation "aHsSkPh" => (138 : ℕ)
scoped notation "aHsPick" => (139 : ℕ)
scoped notation "aHsTrM" => (140 : ℕ)
scoped notation "aHsTrC0" => (141 : ℕ)
scoped notation "aHsTrOk" => (142 : ℕ)
scoped notation "aHsTermP" => (143 : ℕ)
scoped notation "aHsTermU" => (144 : ℕ)
scoped notation "aHsTermRe" => (145 : ℕ)
scoped notation "aHsTermIm" => (146 : ℕ)
scoped notation "aHsFft0Re" => (147 : ℕ)
scoped notation "aHsFft0Im" => (148 : ℕ)
scoped notation "aHsFft1Re" => (149 : ℕ)
scoped notation "aHsFft1Im" => (150 : ℕ)
scoped notation "aHsOutRe" => (151 : ℕ)
scoped notation "aHsOutIm" => (152 : ℕ)
scoped notation "aHsHPow" => (153 : ℕ)
scoped notation "aHsBktRe" => (154 : ℕ)
scoped notation "aHsBktIm" => (155 : ℕ)
scoped notation "aHsURe" => (156 : ℕ)
scoped notation "aHsUIm" => (157 : ℕ)
scoped notation "aHsCand" => (158 : ℕ)
scoped notation "aHsCandDD" => (159 : ℕ)
scoped notation "aHsE16TmpRe" => (160 : ℕ)
scoped notation "aHsE16TmpIm" => (161 : ℕ)

/-! ## 2. General-Magnitude `cmulC`, `hsCc_lt_pow`, & `O(lim)` `hsLog2C` -/

theorem hsCc_lt_pow : ∀ (k v : ℕ), v < 2 ^ k → cc v ≤ 2 * k + 1
  | 0, v, hv => by
      have hv0 : v = 0 := by omega
      rw [hv0, cc_zero]
  | k + 1, v, hv => by
      rcases v with _ | v'
      · rw [cc_zero]; omega
      · rw [cc]
        have hdiv : (v' + 1) / 2 < 2 ^ k := by rw [pow_succ'] at hv; omega
        have ih := hsCc_lt_pow k ((v' + 1) / 2) hdiv
        split_ifs <;> omega

section
variable (E : Env)

/-- General-magnitude execution theorem for `Fix.cmulC` (`2 * Ma * Mb < 2^(E.w - 2)`). -/
theorem hsCmulWide_den (σ : St) (u1 u2 v1 v2 m1 m2 F : ℕ) (Ma Mb : ℤ) (a b : ℤ × ℤ)
    (hww : 2 ≤ E.w) (hregQ : σ.reg fQ = 2 ^ F) (hregH : σ.reg fH = 2 ^ (E.w - 1))
    (hQ : 2 ^ F < 2 ^ (E.w - 2)) (hB : 2 * (Ma * Mb) < 2 ^ (E.w - 2))
    (r1 : σ.reg u1 = zenc E.w a.1) (r2 : σ.reg u2 = zenc E.w a.2)
    (r3 : σ.reg v1 = zenc E.w b.1) (r4 : σ.reg v2 = zenc E.w b.2)
    (ha1 : |a.1| ≤ Ma) (ha2 : |a.2| ≤ Ma) (hb1 : |b.1| ≤ Mb) (hb2 : |b.2| ≤ Mb)
    (d12 : u1 ≠ u2) (dm : m1 ≠ m2) (d1m2 : u1 ≠ m2) (d1Q : u1 ≠ fQ) (d1H : u1 ≠ fH)
    (dm2Q : m2 ≠ fQ) (dm2H : m2 ≠ fH) (dm1Q : m1 ≠ fQ) (dm1H : m1 ≠ fH)
    (dm1 : m1 ≠ u1 ∧ m1 ≠ u2 ∧ m1 ≠ v1 ∧ m1 ≠ v2)
    (dm2' : m2 ≠ u1 ∧ m2 ≠ u2 ∧ m2 ≠ v1 ∧ m2 ≠ v2) (d2Q : u2 ≠ fQ) (d2H : u2 ≠ fH) :
    ∃ c, den E (cmulC u1 u2 v1 v2 m1 m2) σ =
      (.ok ((((σ.set m1 (zenc E.w (a.1 * b.1 - a.2 * b.2))).set m2 (zenc E.w (a.1 * b.2 + a.2 * b.1))).set u1
        (zenc E.w (cmulF F a b).1)).set u2 (zenc E.w (cmulF F a b).2)), c) ∧ c ≤ 60 := by
  have hab : ∀ x y z w : ℤ, |x| ≤ Ma → |y| ≤ Mb → |z| ≤ Ma → |w| ≤ Mb →
      |x * y - z * w| ≤ 2 * (Ma * Mb) ∧ |x * y + z * w| ≤ 2 * (Ma * Mb) := by
    intro x y z w hx hy hz hw
    have hxy : |x * y| ≤ Ma * Mb := by
      rw [abs_mul]; exact mul_le_mul hx hy (abs_nonneg _) (le_trans (abs_nonneg _) hx)
    have hzw : |z * w| ≤ Ma * Mb := by
      rw [abs_mul]; exact mul_le_mul hz hw (abs_nonneg _) (le_trans (abs_nonneg _) hz)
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
    (by simp [σ2, σ1, dm]) (by simp [σ2, σ1, hregQ, s2, s3]) (by positivity) hQ
    (by simp [σ2, σ1, hregH, s4, s5]) (by rw [abs_le] at p1; linarith) (by rw [abs_le] at p1; linarith)
  set σ3 := σ2.set u1 (zenc E.w ((a.1 * b.1 - a.2 * b.2) / ((2 ^ F : ℕ) : ℤ)))
  obtain ⟨c4, d4, hc4⟩ := sdivC_den E hww u2 m2 fQ fH σ3 (a.1 * b.2 + a.2 * b.1) (2 ^ F)
    (by simp [σ3, σ2, σ1, s8]) (by simp [σ3, σ2, σ1, hregQ, s2, s3, s6])
    (by positivity) hQ (by simp [σ3, σ2, σ1, hregH, s4, s5, s7]) (by rw [abs_le] at p3; linarith)
    (by rw [abs_le] at p3; linarith)
  have hd := den_seq d1 (den_seq d2 (den_seq d3 d4))
  have ec : cmulF F a b = ((a.1 * b.1 - a.2 * b.2) / ((2 ^ F : ℕ) : ℤ),
      (a.1 * b.2 + a.2 * b.1) / ((2 ^ F : ℕ) : ℤ)) := by
    simp only [cmulF]; push_cast; rfl
  rw [ec]
  refine ⟨_, hd, ?_⟩
  simp only [ecost_bin, ecost_r]; omega

/-- Absolute value of a signed word `x` into `t` (`|z| < 2^(E.w - 1)`). -/
def hsZabsC (t x : ℕ) : Cm :=
  .ite (.r x) (.r fH) (.asg t (.r x)) (.asg t (.bin .sub (.k 0) (.r x)))

theorem hsZabsC_den (σ : St) (t x : ℕ) (z : ℤ) (hw : 1 ≤ E.w)
    (rx : σ.reg x = zenc E.w z) (rH : σ.reg fH = 2 ^ (E.w - 1))
    (hz1 : -2 ^ (E.w - 1) < z) (hz2 : z < 2 ^ (E.w - 1)) :
    ∃ c, den E (hsZabsC t x) σ = (.ok (σ.set t z.natAbs), c) ∧ c ≤ 15 := by
  have hHlt : 2 ^ (E.w - 1) < 2 ^ E.w := Nat.pow_lt_pow_right (by norm_num) (by omega)
  have hHltZ : (2 : ℤ) ^ (E.w - 1) ≤ 2 ^ E.w := pow_le_pow_right₀ (by norm_num) (by omega)
  have hsg := zenc_nonneg_iff E.w hw z (by omega) hz2
  have ex : ev E σ (.r x) = zenc E.w z := ev_r' rx (zenc_lt _ _)
  have eH : ev E σ (.r fH) = 2 ^ (E.w - 1) := ev_r' rH hHlt
  by_cases hz : 0 ≤ z
  · have hlt : zenc E.w z < 2 ^ (E.w - 1) := hsg.mpr hz
    have hv : zenc E.w z = z.natAbs := by
      have h1 := zenc_of_nonneg E.w z hz (by omega)
      omega
    have h1 : den E (.asg t (.r x)) σ = (.ok (σ.set t z.natAbs), ecost (.r x) + 1) := by
      rw [den_asg_eq (by simp [sf]) ex (zenc_lt _ _), hv]
    refine ⟨_, by rw [hsZabsC, den_ite_lt (by simp [sf]) (by simp [sf]) ex eH hlt, h1], ?_⟩
    simp [ecost_r]
  · have hge : ¬ zenc E.w z < 2 ^ (E.w - 1) := fun h => hz (hsg.mp h)
    have hneg : ev E σ (.bin .sub (.k 0) (.r x)) = zenc E.w (-z) := by
      have e0 : ev E σ (.k 0) = zenc E.w 0 := by simp [ev, zenc]
      simpa using ev_zsub e0 (ev_zr rx)
    have hv : zenc E.w (-z) = z.natAbs := by
      have h1 := zenc_of_nonneg E.w (-z) (by omega) (by omega)
      omega
    have h1 : den E (.asg t (.bin .sub (.k 0) (.r x))) σ =
        (.ok (σ.set t z.natAbs), ecost (.bin .sub (.k 0) (.r x)) + 1) := by
      rw [den_asg_eq (by simp [sf]) hneg (zenc_lt _ _), hv]
    refine ⟨_, by rw [hsZabsC, den_ite_ge (by simp [sf]) (by simp [sf]) ex eH hge, h1], ?_⟩
    simp [ecost_bin, ecost_r, ecost_k, cc_zero]

/-- `O(lim)` exact `Nat.log2 X` (`lg := Nat.log2 (reg x)` for any `X < 2^(lim + 1)`). -/
def hsLog2C (x lg i lim : ℕ) : Cm :=
  .seq (.asg lg (.k 0))
    (.rep i lim
      (.ite (.k 0) (.bin .shr (.r x) (.bin .add (.r i) (.k 1)))
        (.asg lg (.bin .add (.r i) (.k 1))) .skip))

theorem hsLog2C_den (σ : St) (x lg i lim X L : ℕ)
    (hlx : lg ≠ x) (hix : i ≠ x) (hil : i ≠ lg) (hll : lg ≠ lim) (hilm : i ≠ lim)
    (hw : 1 ≤ E.w) (hX : σ.reg x = X) (hL : σ.reg lim = L)
    (hXw : X < 2 ^ E.w) (hLw : L + 1 < 2 ^ E.w) (hXL : Nat.log2 X ≤ L) :
    ∃ τ c, den E (hsLog2C x lg i lim) σ = (.ok τ, c) ∧ c ≤ 18 * L + 5 ∧
      τ.reg lg = Nat.log2 X ∧ (∀ y, y ≠ lg → y ≠ i → τ.reg y = σ.reg y) ∧
      τ.arr = σ.arr ∧ τ.pos = σ.pos := by
  have hp0 : (0 : ℕ) < 2 ^ E.w := by positivity
  have h1 : den E (.asg lg (.k 0)) σ = (.ok (σ.set lg 0), cc 0 + 1) :=
    den_asg_eq rfl (ev_k hp0) hp0
  set σ1 := σ.set lg 0
  have hN : σ1.reg lim = L := by simp [σ1, St.set_reg, Ne.symm hll, hL]
  let I : ℕ → St → Prop := fun k τ => τ.reg lg = min k (Nat.log2 X) ∧
    (∀ y, y ≠ lg → y ≠ i → τ.reg y = σ.reg y) ∧ τ.arr = σ.arr ∧ τ.pos = σ.pos
  have hI0 : I 0 σ1 := ⟨by simp [σ1], fun y h1 _ => by simp [σ1, h1], rfl, rfl⟩
  have hstep_iff : ∀ k : ℕ, 0 < X >>> (k + 1) ↔ k + 1 ≤ Nat.log2 X := fun k => by
    rw [Nat.shiftRight_eq_div_pow, Nat.div_pos_iff]
    by_cases hX0 : X = 0
    · subst hX0; simp
    · rw [Nat.le_log2 hX0]; exact ⟨fun h => h.2, fun h => ⟨by positivity, h⟩⟩
  obtain ⟨τ, c', hd, hc, hI⟩ := rep_inv (E := E)
      (s := .ite (.k 0) (.bin .shr (.r x) (.bin .add (.r i) (.k 1)))
        (.asg lg (.bin .add (.r i) (.k 1))) .skip)
      (c := i) (n := lim) (σ := σ1) (by rw [hN]; omega) 15 I hI0 (by
    intro k hk τ ⟨hl, hr, ha, hpo⟩
    rw [hN] at hk
    have hxk : (τ.set i k).reg x = X := by
      simp [St.set_reg, Ne.symm hix, hr x (Ne.symm hlx) (Ne.symm hix), hX]
    have hik : (τ.set i k).reg i = k := by simp
    have e1 : ev E (τ.set i k) (.bin .add (.r i) (.k 1)) = k + 1 :=
      ev_add (ev_r' hik (by omega)) (ev_k (by omega)) (by omega)
    have e2 : ev E (τ.set i k) (.bin .shr (.r x) (.bin .add (.r i) (.k 1))) = X >>> (k + 1) := by
      rw [show ev E (τ.set i k) (.bin .shr (.r x) (.bin .add (.r i) (.k 1))) =
        opv E.w .shr (ev E (τ.set i k) (.r x)) (ev E (τ.set i k) (.bin .add (.r i) (.k 1))) from rfl,
        ev_r' hxk hXw, e1]
      rfl
    by_cases hc : k + 1 ≤ Nat.log2 X
    · rw [den_ite_lt rfl rfl (ev_k hp0) e2 ((hstep_iff k).2 hc), den_asg_eq rfl e1 (by omega)]
      refine ⟨_, _, rfl, by simp, ?_, fun y h1 h2 => ?_, ha, hpo⟩
      · simp only [St.set_reg, if_true]; omega
      · simp [St.set_reg, h1, h2, hr y h1 h2]
    · rw [den_ite_ge rfl rfl (ev_k hp0) e2 (fun h => hc ((hstep_iff k).1 h))]
      refine ⟨_, _, rfl, by simp [den], ?_, fun y h1 h2 => ?_, ha, hpo⟩
      · simp only [St.set_reg, if_neg (Ne.symm hil)]; rw [hl]; omega
      · simp [St.set_reg, h2, hr y h1 h2])
  refine ⟨τ.set i (σ1.reg lim), _, den_seq h1 hd, ?_, ?_, ?_, hI.2.2.1, hI.2.2.2⟩
  · rw [hN] at hc; simp at hc ⊢; omega
  · simp only [St.set_reg, if_neg (Ne.symm hil)]; rw [hI.1, hN]; exact min_eq_right hXL
  · intro y h1 h2; simp only [St.set_reg, if_neg h2]; exact hI.2.1 y h1 h2

end

/-! ## 3. `hsE16TabC` (`aHsE16Re/Im[0..15] = e16Tab`) & `hsTwopiC` (`hsTwopi = twopiF F`) -/

/-- Fill `aHsE16Re[0..15]` and `aHsE16Im[0..15]` with `zenc E.w (e16Tab k)` using `tabC` + `expC`
at `(F = 16, L = 4)`, saving and restoring `(fF, fQ, fL)`. -/
def hsE16TabC : Cm :=
  .seq (.asg hmSavF (.r fF))
  (.seq (.asg hmSavQ (.r fQ))
  (.seq (.asg hmSavL (.r fL))
  (.seq (.asg fF (.k 16))
  (.seq (.asg fQ (.k 65536))
  (.seq (.asg fL (.k 4))
  (.seq (tabC aHsE16TmpRe aHsE16TmpIm)
  (.seq (.asg hmLim (.k 16))
  (.seq (.rep hmI hmLim
          (.seq (.asg ey (.r hmI))
          (.seq (expC aHsE16TmpRe aHsE16TmpIm)
          (.seq (.sto aHsE16Re (.r hmI) (.r ez1))
                (.sto aHsE16Im (.r hmI) (.r ez2))))))
  (.seq (.asg fF (.r hmSavF))
  (.seq (.asg fQ (.r hmSavQ))
        (.asg fL (.r hmSavL))))))))))))

theorem hsE16TabC_wfB : wfcB 2300 hsE16TabC = true := by decide +kernel

section
variable (E : Env)

theorem hsE16TabC_den (σ : St) (hw : 40 ≤ E.w) (hA0 : 0 < E.A) (hA : E.A * 20 ≤ 2 ^ (E.w - 1))
    (rH : σ.reg fH = 2 ^ (E.w - 1)) (hFlt : σ.reg fF < 2 ^ E.w) (hQlt : σ.reg fQ < 2 ^ E.w)
    (hLlt : σ.reg fL < 2 ^ E.w) :
    ∃ τ c, den E hsE16TabC σ = (.ok τ, c) ∧ c ≤ 30000 ∧
      (∀ k < 16, τ.arr aHsE16Re k = zenc E.w (e16Tab k).1 ∧
        τ.arr aHsE16Im k = zenc E.w (e16Tab k).2) ∧
      τ.reg fF = σ.reg fF ∧ τ.reg fQ = σ.reg fQ ∧ τ.reg fL = σ.reg fL ∧
      (∀ y, y ∉ wr hsE16TabC → τ.reg y = σ.reg y) ∧
      (∀ a, a ≠ aHsE16Re → a ≠ aHsE16Im → a ≠ aHsE16TmpRe → a ≠ aHsE16TmpIm → τ.arr a = σ.arr a) ∧
      τ.pos = σ.pos := by
  have h2_40 : 2 ^ 40 ≤ 2 ^ E.w := Nat.pow_le_pow_right (by norm_num) hw
  have h16w : 16 < 2 ^ E.w := by omega
  have h65w : 65536 < 2 ^ E.w := by omega
  have h4w : 4 < 2 ^ E.w := by omega
  have d1 := den_asg_eq (E := E) (σ := σ) (x := hmSavF) (e := .r fF) (by simp [sf]) (ev_r' rfl hFlt) hFlt
  set σ1 := σ.set hmSavF (σ.reg fF)
  have d2 := den_asg_eq (E := E) (σ := σ1) (x := hmSavQ) (e := .r fQ) (by simp [sf]) (ev_r' (by simp [σ1]) hQlt) hQlt
  set σ2 := σ1.set hmSavQ (σ.reg fQ)
  have d3 := den_asg_eq (E := E) (σ := σ2) (x := hmSavL) (e := .r fL) (by simp [sf]) (ev_r' (by simp [σ2, σ1]) hLlt) hLlt
  set σ3 := σ2.set hmSavL (σ.reg fL)
  have d4 := den_asg_eq (E := E) (σ := σ3) (x := fF) (by simp [sf]) (ev_k h16w) h16w
  set σ4 := σ3.set fF 16
  have d5 := den_asg_eq (E := E) (σ := σ4) (x := fQ) (by simp [sf]) (ev_k h65w) h65w
  set σ5 := σ4.set fQ 65536
  have d6 := den_asg_eq (E := E) (σ := σ5) (x := fL) (by simp [sf]) (ev_k h4w) h4w
  set σ6 := σ5.set fL 4
  have hA6 : E.A * (4 + 2) ≤ 2 ^ (E.w - 1) := le_trans (Nat.mul_le_mul_left _ (by norm_num)) hA
  obtain ⟨σ7, c7, d7, hc7, hTab, hArr7, hFr7, hPos7⟩ :=
    tabC_den E σ6 aHsE16TmpRe aHsE16TmpIm 16 4 (by decide) hA0 hA6 (by norm_num) (by omega)
      (by simp [σ6, σ5, σ4]) (by simp [σ6, σ5]) (by simp [σ6])
  have hKeep7 : ∀ v ∈ [fF, fQ, fH, fL, hmSavF, hmSavQ, hmSavL], v ∉ wr (tabC aHsE16TmpRe aHsE16TmpIm) := by
    simp [wr, tabC, tabB, halfB, sqrtC, sqrtB]
  have hF7 : σ7.reg fF = 16 := by rw [hFr7 _ (hKeep7 _ (by simp))]; simp [σ6, σ5, σ4]
  have hQ7 : σ7.reg fQ = 65536 := by rw [hFr7 _ (hKeep7 _ (by simp))]; simp [σ6, σ5]
  have hH7 : σ7.reg fH = 2 ^ (E.w - 1) := by rw [hFr7 _ (hKeep7 _ (by simp))]; simp [σ6, σ5, σ4, σ3, σ2, σ1, rH]
  have hL7 : σ7.reg fL = 4 := by rw [hFr7 _ (hKeep7 _ (by simp))]; simp [σ6]
  have hSF7 : σ7.reg hmSavF = σ.reg fF := by rw [hFr7 _ (hKeep7 _ (by simp))]; simp [σ6, σ5, σ4, σ3, σ2, σ1]
  have hSQ7 : σ7.reg hmSavQ = σ.reg fQ := by rw [hFr7 _ (hKeep7 _ (by simp))]; simp [σ6, σ5, σ4, σ3, σ2]
  have hSL7 : σ7.reg hmSavL = σ.reg fL := by rw [hFr7 _ (hKeep7 _ (by simp))]; simp [σ6, σ5, σ4, σ3]
  have d8 := den_asg_eq (E := E) (σ := σ7) (x := hmLim) (by simp [sf]) (ev_k h16w) h16w
  set σ8 := σ7.set hmLim 16
  have hx8 : FixH E σ8 16 4 := ⟨by norm_num, by norm_num, by norm_num, by omega,
    by simp [σ8, hF7], by simp [σ8, hQ7], by simp [σ8, hH7], by simp [σ8, hL7]⟩
  have hT8 : TabP E aHsE16TmpRe aHsE16TmpIm 16 4 σ8 := hTab
  let body := Cm.seq (.asg ey (.r hmI))
    (.seq (expC aHsE16TmpRe aHsE16TmpIm)
    (.seq (.sto aHsE16Re (.r hmI) (.r ez1)) (.sto aHsE16Im (.r hmI) (.r ez2))))
  let I : ℕ → St → Prop := fun k τ =>
    FixH E τ 16 4 ∧ TabP E aHsE16TmpRe aHsE16TmpIm 16 4 τ ∧
    τ.reg hmSavF = σ.reg fF ∧ τ.reg hmSavQ = σ.reg fQ ∧ τ.reg hmSavL = σ.reg fL ∧
    (∀ j < k, τ.arr aHsE16Re j = zenc E.w (e16Tab j).1 ∧ τ.arr aHsE16Im j = zenc E.w (e16Tab j).2) ∧
    (∀ a, a ≠ aHsE16Re → a ≠ aHsE16Im → a ≠ aHsE16TmpRe → a ≠ aHsE16TmpIm → τ.arr a = σ.arr a) ∧
    τ.pos = σ.pos
  have hI0 : I 0 σ8 := ⟨hx8, hT8, by simp [σ8, hSF7], by simp [σ8, hSQ7], by simp [σ8, hSL7],
    by intro j hj; omega, fun a h1 h2 h3 h4 => by rw [show σ8.arr a = σ7.arr a from rfl, hArr7 a h3 h4]; simp [σ6, σ5, σ4, σ3, σ2, σ1],
    by rw [show σ8.pos = σ7.pos from rfl, hPos7]; simp [σ6, σ5, σ4, σ3, σ2, σ1]⟩
  obtain ⟨τ9, c9, d9, hc9, hI9⟩ := rep_inv (E := E) (s := body) (c := hmI) (n := hmLim) (σ := σ8)
    (by simp [σ8, h16w]) 500 I hI0 (by
      intro k hk τ ⟨hxτ, hTτ, hSF, hSQ, hSL, hE16, hArrτ, hPosτ⟩
      simp only [σ8, St.set_reg, if_true] at hk
      set τ0 := τ.set hmI k
      have hk16 : k < 2 ^ E.w := by omega
      have s1 := den_asg_eq (E := E) (σ := τ0) (x := ey) (e := .r hmI) (by simp [sf]) (ev_r' (by simp [τ0]) hk16) hk16
      set τ1 := τ0.set ey k
      have hx1 : FixH E τ1 16 4 := hxτ.of (by simp [τ1, τ0]) (by simp [τ1, τ0]) (by simp [τ1, τ0]) (by simp [τ1, τ0])
      obtain ⟨τ2, c2, s2, hc2, h21, h22, hFr2, hArr2, hPos2⟩ :=
        expC_den E τ1 aHsE16TmpRe aHsE16TmpIm 16 4 k hx1 (hTτ.of_arr (by simp [τ1, τ0])) hA6 (by simp [τ1]) hk16
      have hK2 : ∀ v ∈ [fF, fQ, fH, fL, hmI, hmSavF, hmSavQ, hmSavL], v ∉ wr (expC aHsE16TmpRe aHsE16TmpIm) := by
        simp [wr, expC, expB, cmulC, sdivC]
      have f2 : ∀ v ∈ [fF, fQ, fH, fL, hmI, hmSavF, hmSavQ, hmSavL], τ2.reg v = τ1.reg v :=
        fun v hv => hFr2 v (hK2 v hv)
      have hI2 : τ2.reg hmI = k := by rw [f2 hmI (by simp)]; simp [τ1, τ0]
      have hAk : E.A * (k + 1) ≤ 2 ^ (E.w - 1) := le_trans (Nat.mul_le_mul_left _ (by omega)) hA
      have s3 := den_sto_eq (E := E) (σ := τ2) (a := aHsE16Re) (i := .r hmI) (v := .r ez1)
        (by simp [sf]) (by simp [sf]) (ev_r' hI2 hk16) (ev_zr h21) hAk
      set τ3 := τ2.setA aHsE16Re k (zenc E.w (expA 16 4 k).1)
      have s4 := den_sto_eq (E := E) (σ := τ3) (a := aHsE16Im) (i := .r hmI) (v := .r ez2)
        (by simp [sf]) (by simp [sf]) (ev_r' (by simp [τ3, hI2]) hk16) (ev_zr (z := (expA 16 4 k).2) (by simp [τ3, h22])) hAk
      set τ4 := τ3.setA aHsE16Im k (zenc E.w (expA 16 4 k).2)
      refine ⟨τ4, _, den_seq s1 (den_seq s2 (den_seq s3 s4)), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp only [ecost_r]; omega
      · exact hx1.of (by simp [τ4, τ3, f2 fF (by simp)]) (by simp [τ4, τ3, f2 fQ (by simp)])
          (by simp [τ4, τ3, f2 fH (by simp)]) (by simp [τ4, τ3, f2 fL (by simp)])
      · intro m hm; simp only [τ4, τ3, St.setA_arr, show aHsE16TmpRe ≠ aHsE16Im from by decide,
          show aHsE16TmpRe ≠ aHsE16Re from by decide, show aHsE16TmpIm ≠ aHsE16Im from by decide,
          show aHsE16TmpIm ≠ aHsE16Re from by decide, false_and, if_false, hArr2]
        exact hTτ m hm
      · simp [τ4, τ3, f2 hmSavF (by simp), τ1, τ0, hSF]
      · simp [τ4, τ3, f2 hmSavQ (by simp), τ1, τ0, hSQ]
      · simp [τ4, τ3, f2 hmSavL (by simp), τ1, τ0, hSL]
      · intro j hj
        by_cases hjk : j = k
        · subst hjk; unfold e16Tab; rw [Nat.mod_eq_of_lt hk]
          simp [τ4, τ3, St.setA_arr]
        · have hprev := hE16 j (by omega)
          simp only [τ4, τ3, St.setA_arr, show aHsE16Re ≠ aHsE16Im from by decide, false_and, if_false,
            hjk, and_false, hArr2]
          exact hprev
      · intro a h1 h2 h3 h4
        funext j
        simp only [τ4, τ3, St.setA_arr, h1, h2, false_and, if_false, hArr2]
        exact congrFun (hArrτ a h1 h2 h3 h4) j
      · rw [show τ4.pos = τ2.pos from rfl, hPos2]; simp [τ1, τ0, hPosτ])
  set τ10 := τ9.set hmI 16
  have d10 := den_asg_eq (E := E) (σ := τ10) (x := fF) (e := .r hmSavF) (by simp [sf])
    (ev_r' (by simp [τ10, hI9.2.2.1]) hFlt) hFlt
  set τ11 := τ10.set fF (σ.reg fF)
  have d11 := den_asg_eq (E := E) (σ := τ11) (x := fQ) (e := .r hmSavQ) (by simp [sf])
    (ev_r' (by simp [τ11, τ10, hI9.2.2.2.1]) hQlt) hQlt
  set τ12 := τ11.set fQ (σ.reg fQ)
  have d12 := den_asg_eq (E := E) (σ := τ12) (x := fL) (e := .r hmSavL) (by simp [sf])
    (ev_r' (by simp [τ12, τ11, τ10, hI9.2.2.2.2.1]) hLlt) hLlt
  set τ13 := τ12.set fL (σ.reg fL)
  have hd : den E hsE16TabC σ = (.ok τ13, _) :=
    den_seq d1 (den_seq d2 (den_seq d3 (den_seq d4 (den_seq d5 (den_seq d6
      (den_seq d7 (den_seq d8 (den_seq (by simpa [σ8] using d9) (den_seq d10 (den_seq d11 d12))))))))))
  refine ⟨τ13, _, hd, ?_, ?_, by simp [τ13, τ12, τ11], by simp [τ13, τ12], by simp [τ13],
    fun y hy => den_frame hsE16TabC σ _ (by rw [hd]) y hy,
    fun a h1 h2 h3 h4 => by simpa [τ13, τ12, τ11, τ10] using hI9.2.2.2.2.2.2.1 a h1 h2 h3 h4,
    by simpa [τ13, τ12, τ11, τ10] using hI9.2.2.2.2.2.2.2⟩
  · simp only [σ8, St.set_reg, if_true] at hc9
    have hcc16 : cc 16 ≤ 20 := le_trans (hsCc_lt_pow 5 16 (by norm_num)) (by norm_num)
    have hcc65 : cc 65536 ≤ 50 := le_trans (hsCc_lt_pow 17 65536 (by norm_num)) (by norm_num)
    have hcc4 : cc 4 ≤ 10 := le_trans (hsCc_lt_pow 3 4 (by norm_num)) (by norm_num)
    simp only [ecost_r, ecost_k]; omega
  · intro k hk; simpa [τ13, τ12, τ11, τ10] using hI9.2.2.2.2.2.1 k hk

end

/-- `O(1)` lookup `hsTwopi := twopiF F` from `arr 10 (F / 2 + 2)`. -/
def hsTwopiC : Cm :=
  .asg hsTwopi (.bin .shl (.ld 10 (.bin .add (.bin .div (.r fF) (.k 2)) (.k 2)))
    (.bin .add (.bin .div (.r fF) (.k 2)) (.k 2)))

theorem hsTwopiC_wfB : wfcB 2300 hsTwopiC = true := by decide +kernel

section
variable (E : Env)

theorem hsTwopiC_den (σ : St) (F : ℕ) (hF : 4 ≤ F) (hw : 2 * F + 6 ≤ E.w)
    (rF : σ.reg fF = F) (hT : TabP E 9 10 F F σ) (hAF : E.A * (F + 2) ≤ 2 ^ (E.w - 1)) :
    ∃ c, den E hsTwopiC σ = (.ok (σ.set hsTwopi (zenc E.w (twopiF F))), c) ∧ c ≤ 30 := by
  have h2w : 2 < 2 ^ E.w := Nat.lt_of_lt_of_le (by norm_num : 2 < 2 ^ 2) (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hFw : F < 2 ^ E.w := lt_trans Nat.lt_two_pow_self (Nat.pow_lt_pow_right (by norm_num) (by omega))
  have hidx_le : F / 2 + 2 ≤ F + 1 := by omega
  have hidx_w : F / 2 + 2 < 2 ^ E.w := by omega
  have eidx : ev E σ (.bin .add (.bin .div (.r fF) (.k 2)) (.k 2)) = F / 2 + 2 :=
    ev_add (ev_div (ev_r' rF hFw) (ev_k h2w)) (ev_k h2w) hidx_w
  have hsf_idx : sf E σ (.ld 10 (.bin .add (.bin .div (.r fF) (.k 2)) (.k 2))) = true := by
    simp only [sf, Bool.true_and, eidx, decide_eq_true_eq]
    exact le_trans (Nat.mul_le_mul_left _ (by omega)) hAF
  have hhv := hT (F / 2 + 2) hidx_le
  have htab : (tabE F (F / 2 + 2)).2 = ((hvN F (F / 2)).2 : ℤ) := by
    rw [tabE_eq]
  have hbd := (hvN_bd F (by omega) (F / 2)).2
  have hlt1 : (hvN F (F / 2)).2 < 2 ^ E.w :=
    lt_of_le_of_lt hbd (Nat.pow_lt_pow_right (by norm_num) (by omega))
  have hld : σ.arr 10 (F / 2 + 2) = (hvN F (F / 2)).2 := by
    rw [hhv.2, htab, zenc_natCast E.w _ hlt1]
  have hsh_lt : (hvN F (F / 2)).2 * 2 ^ (F / 2 + 2) < 2 ^ E.w := by
    calc (hvN F (F / 2)).2 * 2 ^ (F / 2 + 2) ≤ 2 ^ F * 2 ^ (F / 2 + 2) := Nat.mul_le_mul_right _ hbd
      _ = 2 ^ (F + (F / 2 + 2)) := (pow_add 2 F _).symm
      _ < 2 ^ E.w := Nat.pow_lt_pow_right (by norm_num) (by omega)
  have eall : ev E σ (.bin .shl (.ld 10 (.bin .add (.bin .div (.r fF) (.k 2)) (.k 2)))
      (.bin .add (.bin .div (.r fF) (.k 2)) (.k 2))) = (hvN F (F / 2)).2 * 2 ^ (F / 2 + 2) := by
    refine ev_shl ?_ eidx hsh_lt
    rw [ev_ld eidx, hld]
  have htw : zenc E.w (twopiF F) = (hvN F (F / 2)).2 * 2 ^ (F / 2 + 2) := by
    unfold twopiF; rw [hv_eq]
    have : ((hvN F (F / 2)).2 : ℤ) * 2 ^ (F / 2 + 2) = (((hvN F (F / 2)).2 * 2 ^ (F / 2 + 2) : ℕ) : ℤ) := by
      push_cast; rfl
    rw [this, zenc_natCast E.w _ hsh_lt]
  have hAFidx : E.A * (F / 2 + 2 + 1) ≤ 2 ^ (E.w - 1) :=
    le_trans (Nat.mul_le_mul_left _ (by omega : F / 2 + 2 + 1 ≤ F + 2)) hAF
  have hd := den_asg_eq (E := E) (σ := σ) (x := hsTwopi)
    (by simp [sf, eidx, hAFidx]) eall hsh_lt
  rw [← htw] at hd
  refine ⟨_, hd, ?_⟩
  simp only [ecost_bin, ecost_ld, ecost_r, ecost_k, cc_two]; omega

end

/-! ## 4. `hsWJTabC`: `aHsWJ`, `aHsWJP`, `hsWJT`, `hsZpow`, `aHsRs`, `aHsSkOff`, `hsSkTot` -/

/-- Part 1 of `hsWJTabC`: fill `aHsWJ[1..n]`, `aHsWJP[0..n]`, `hsWJT`, and `hsZpow = ZpowF F n`. -/
def hsWJCoreC : Cm :=
  .seq (.sto aHsWJ (.k 0) (.k 0))
  (.seq (.sto aHsWJP (.k 0) (.k 0))
  (.seq (.asg hmT1 (.bin .div (.bin .mul (.r hsQ2F) (.k 323)) (.k 4323)))
  (.seq (.sto aHsWJ (.k 1) (.r hmT1))
  (.seq (.sto aHsWJP (.k 1) (.r hmT1))
  (.seq (.asg hmAcc (.r hmT1))
  (.seq (.asg hmLim (.bin .sub (.r hsN) (.k 1)))
  (.seq (.rep hmI hmLim
          (.seq (.asg hmJ (.bin .add (.r hmI) (.k 1)))
          (.seq (.asg hmT1 (.bin .div
                  (.bin .mul (.r hmT1) (.bin .sub (.bin .mul (.k 4000) (.r hmJ)) (.k 323)))
                  (.bin .add (.bin .mul (.k 4000) (.bin .add (.r hmJ) (.k 1))) (.k 323))))
          (.seq (.asg hmAcc (.bin .add (.r hmAcc) (.r hmT1)))
          (.seq (.sto aHsWJ (.bin .add (.r hmJ) (.k 1)) (.r hmT1))
                (.sto aHsWJP (.bin .add (.r hmJ) (.k 1)) (.r hmAcc)))))))
  (.seq (.asg hsWJT (.r hmAcc))
  (.seq (.asg hmS (.k 0))
  (.seq (.rep hmI hsN
          (.seq (.asg hmT2 (.ld aHsWJ (.bin .add (.r hmI) (.k 1))))
                (.asg hmS (.bin .add (.r hmS) (.bin .div (.bin .mul (.r hmT2) (.r hmT2)) (.r hsQ2F))))))
  (.seq (.asg hmT3 (.bin .add (.r hsQ2F)
          (.bin .div (.bin .mul (.bin .mul (.k 2) (.bin .mul (.r hsEpsD) (.r hsEpsD))) (.r hmS))
            (.bin .mul (.bin .add (.r hsEpsD) (.k 1)) (.bin .add (.r hsEpsD) (.k 1))))))
  (.seq (.asg hmT4 (.bin .shl (.k 1) (.bin .sub (.bin .mul (.k 2) (.r hsF)) (.bin .mul (.k 2) (.r hsN)))))
  (.seq (.rep hmI hsN
          (.asg hmT4 (.bin .div (.bin .mul (.r hmT4) (.r hmT3)) (.r hsQ2F))))
        (.asg hsZpow (.r hmT4)))))))))))))))

/-- Part 2 of `hsWJTabC`: fill `aHsRs[0..sMax] = RsNat n s`, `aHsSkOff[0..sMax]`, and `hsSkTot`. -/
def hsRsTabC : Cm :=
  .seq (.asg hmT1 (.bin .mul (.r hsN) (.r hsN)))
  (.seq (.asg hmT2 (.bin .mul (.r hmT1) (.r hmT1)))
  (.seq (.asg hmT3 (.bin .mul (.r hmT2) (.r hmT2)))
  (.seq (.asg hmT4 (.bin .mul (.r hmT3) (.r hmT3)))
  (.seq (.asg hmN30 (.bin .mul (.bin .mul (.r hmT4) (.r hmT3)) (.bin .mul (.r hmT2) (.r hmT1))))
  (.seq (.asg hmCh (.k 1))
  (.seq (.asg hmP10 (.k 1))
  (.seq (.asg hmP137 (.k 1))
  (.seq (.asg hmOff (.k 0))
  (.seq (.asg hmLim (.bin .add (.r hsSMax) (.k 1)))
  (.seq (.rep hmI hmLim
          (.seq (.asg hmT5 (.bin .div
                  (.bin .sub (.bin .add (.bin .mul (.bin .mul (.r hmCh) (.r hmN30)) (.r hmP10)) (.r hmP137)) (.k 1))
                  (.r hmP137)))
          (.seq (.sto aHsRs (.r hmI) (.r hmT5))
          (.seq (.sto aHsSkOff (.r hmI) (.r hmOff))
          (.seq (.asg hmOff (.bin .add (.r hmOff) (.r hmT5)))
          (.seq (.asg hmCh (.bin .div (.bin .mul (.r hmCh) (.bin .sub (.r hsN) (.r hmI))) (.bin .add (.r hmI) (.k 1))))
          (.seq (.asg hmP10 (.bin .mul (.r hmP10) (.k 10000)))
                (.asg hmP137 (.bin .mul (.r hmP137) (.k 137))))))))))
        (.asg hsSkTot (.r hmOff))))))))))))

/-- Combined Pillar A table setup (`hsWJCoreC ; hsRsTabC`). -/
def hsWJTabC : Cm := .seq hsWJCoreC hsRsTabC

theorem hsWJCoreC_wfB : wfcB 2300 hsWJCoreC = true := by decide +kernel
theorem hsRsTabC_wfB : wfcB 2300 hsRsTabC = true := by decide +kernel
theorem hsWJTabC_wfB : wfcB 2300 hsWJTabC = true := by decide +kernel

section
variable (E : Env)

/-- Helper: `wJ F j ≤ 2^F` for all `j : ℕ`. -/
theorem wJ_le_two_pow (F : ℕ) : ∀ j, wJ F j ≤ 2 ^ F
  | 0 => by simp [wJ]
  | 1 => by unfold wJ; exact Nat.div_le_of_le_mul (by omega)
  | j + 2 => by
    unfold wJ
    have ih := wJ_le_two_pow F (j + 1)
    have h1 : wJ F (j + 1) * (4000 * (j + 1) - 323) ≤ 2 ^ F * (4000 * (j + 2) + 323) :=
      Nat.mul_le_mul ih (by omega)
    exact Nat.div_le_of_le_mul (by linarith)

/-- Helper: `zOneF F n ≤ 3 * 2^F` whenever `wJ_tot F n ≤ 2^F` (so `ZpowF` stays `< 2^(2F + n)`). -/
theorem zOneF_le_three (F n : ℕ) (hW : wJ_tot F n ≤ 2 ^ F) : zOneF F n ≤ 3 * 2 ^ F := by
  have hsum : ∀ m, (List.range m).foldl (fun acc j0 => acc + (wJ F (j0 + 1)) ^ 2 / 2 ^ F) 0 ≤
      ∑ j ∈ Icc 1 m, wJ F j := by
    intro m; induction m with
    | zero => simp
    | succ k ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      have hIcc : Icc 1 (k + 1) = insert (k + 1) (Icc 1 k) := by ext x; simp only [mem_Icc, mem_insert]; omega
      rw [hIcc, sum_insert (by simp)]
      have hsq : (wJ F (k + 1)) ^ 2 / 2 ^ F ≤ wJ F (k + 1) := by
        rw [sq]; exact Nat.div_le_of_le_mul (Nat.mul_le_mul_right _ (wJ_le_two_pow F (k + 1)))
      omega
  unfold zOneF
  have hS : (List.range n).foldl (fun acc j0 => acc + (wJ F (j0 + 1)) ^ 2 / 2 ^ F) 0 ≤ 2 ^ F :=
    (hsum n).trans hW
  have hfrac : 2 * epsDen n ^ 2 * (List.range n).foldl (fun acc j0 => acc + (wJ F (j0 + 1)) ^ 2 / 2 ^ F) 0 /
      (epsDen n + 1) ^ 2 ≤ 2 * 2 ^ F := by
    refine Nat.div_le_of_le_mul ?_
    have h1 : epsDen n ^ 2 ≤ (epsDen n + 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    nlinarith
  dsimp only; omega

set_option maxHeartbeats 400000 in
theorem hsWJCoreC_den (σ : St) (n F : ℕ) (hn : 1 ≤ n) (hFn : n ≤ F)
    (hw : 3 * F - n + 20 ≤ E.w) (hA : E.A * (n + 2) ≤ 2 ^ (E.w - 1))
    (rN : σ.reg hsN = n) (rF : σ.reg hsF = F) (rQ : σ.reg hsQ2F = 2 ^ F)
    (rEps : σ.reg hsEpsD = epsDen n) (hWle : wJ_tot F n ≤ 2 ^ F)
    (hZ1 : zOneF F n ≤ 2 * 2 ^ F) (hEps_le : epsDen n ≤ 2 * n)
    (hEps_w2 : 2 * (epsDen n * epsDen n) * 2 ^ F < 2 ^ E.w)
    (hN4000 : 4000 * (n + 2) * 2 ^ F < 2 ^ E.w) :
    ∃ τ c, den E hsWJCoreC σ = (.ok τ, c) ∧ c ≤ 260 * n + 200 ∧
      (∀ j ≤ n, τ.arr aHsWJ j = wJ F j ∧ τ.arr aHsWJP j = wJPref F j) ∧
      τ.reg hsWJT = wJ_tot F n ∧ τ.reg hsZpow = ZpowF F n ∧
      (∀ y, y ∉ wr hsWJCoreC → τ.reg y = σ.reg y) ∧
      (∀ a, a ≠ aHsWJ → a ≠ aHsWJP → τ.arr a = σ.arr a) ∧ τ.pos = σ.pos := by
  have h2F_w : 2 ^ F < 2 ^ E.w := Nat.pow_lt_pow_right (by norm_num) (by omega)
  have h2_20 : 2 ^ 20 ≤ 2 ^ E.w := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h2_2F : 2 ^ (2 * F) < 2 ^ E.w := Nat.pow_lt_pow_right (by norm_num) (by omega)
  have hNw : n + 2 < 2 ^ E.w := by
    have : n + 2 ≤ 4000 * (n + 2) * 2 ^ F := by nlinarith [Nat.one_le_two_pow (n := F)]
    omega
  have h1w : 1 < 2 ^ E.w := by omega
  have hA0 : E.A * (0 + 1) ≤ 2 ^ (E.w - 1) := le_trans (Nat.mul_le_mul_left _ (by omega)) hA
  have hA1 : E.A * (1 + 1) ≤ 2 ^ (E.w - 1) := le_trans (Nat.mul_le_mul_left _ (by omega)) hA
  -- Initialize j = 0, 1
  have d0 := den_sto_eq (E := E) (σ := σ) (a := aHsWJ) (i := .k 0) (v := .k 0) rfl rfl (ev_k (by omega)) (ev_k (by omega)) hA0
  set σ0 := σ.setA aHsWJ 0 0
  have d1 := den_sto_eq (E := E) (σ := σ0) (a := aHsWJP) (i := .k 0) (v := .k 0) rfl rfl (ev_k (by omega)) (ev_k (by omega)) hA0
  set σ1 := σ0.setA aHsWJP 0 0
  have hw1_mul : 2 ^ F * 323 < 2 ^ E.w := by nlinarith [Nat.one_le_two_pow (n := F)]
  have hw1_lt : wJ F 1 < 2 ^ E.w := lt_of_le_of_lt (wJ_le_two_pow F 1) h2F_w
  have e_w1 : ev E σ1 (.bin .div (.bin .mul (.r hsQ2F) (.k 323)) (.k 4323)) = wJ F 1 := by
    refine ev_div (ev_mul (ev_r' (by simp [σ1, σ0, rQ]) h2F_w) (ev_k (by omega)) hw1_mul) (ev_k (by omega))
  have d2 := den_asg_eq (E := E) (σ := σ1) (x := hmT1) (by simp [sf]) e_w1 hw1_lt
  set σ2 := σ1.set hmT1 (wJ F 1)
  have d3 := den_sto_eq (E := E) (σ := σ2) (a := aHsWJ) (i := .k 1) (v := .r hmT1)
    rfl rfl (ev_k h1w) (ev_r' (by simp [σ2]) hw1_lt) hA1
  set σ3 := σ2.setA aHsWJ 1 (wJ F 1)
  have d4 := den_sto_eq (E := E) (σ := σ3) (a := aHsWJP) (i := .k 1) (v := .r hmT1)
    rfl rfl (ev_k h1w) (ev_r' (by simp [σ3, σ2]) hw1_lt) hA1
  set σ4 := σ3.setA aHsWJP 1 (wJ F 1)
  have d5 := den_asg_eq (E := E) (σ := σ4) (x := hmAcc) (e := .r hmT1) (by simp [sf]) (ev_r' (by simp [σ4, σ3, σ2]) hw1_lt) hw1_lt
  set σ5 := σ4.set hmAcc (wJ F 1)
  have d6 := den_asg_eq (E := E) (σ := σ5) (x := hmLim) (e := .bin .sub (.r hsN) (.k 1)) (by simp [sf])
    (ev_sub (ev_r' (by simp [σ5, σ4, σ3, σ2, σ1, σ0, rN]) (by omega)) (ev_k h1w) hn (by omega)) (by omega)
  set σ6 := σ5.set hmLim (n - 1)
  -- Loop 1: j = 1 .. n - 1 -> fills aHsWJ[j+1] = wJ F (j+1) and aHsWJP[j+1] = wJPref F (j+1)
  let b1 : Cm :=
    .seq (.asg hmJ (.bin .add (.r hmI) (.k 1)))
    (.seq (.asg hmT1 (.bin .div
            (.bin .mul (.r hmT1) (.bin .sub (.bin .mul (.k 4000) (.r hmJ)) (.k 323)))
            (.bin .add (.bin .mul (.k 4000) (.bin .add (.r hmJ) (.k 1))) (.k 323))))
    (.seq (.asg hmAcc (.bin .add (.r hmAcc) (.r hmT1)))
    (.seq (.sto aHsWJ (.bin .add (.r hmJ) (.k 1)) (.r hmT1))
          (.sto aHsWJP (.bin .add (.r hmJ) (.k 1)) (.r hmAcc)))))
  let I1 : ℕ → St → Prop := fun k τ =>
    τ.reg hmT1 = wJ F (k + 1) ∧ τ.reg hmAcc = wJPref F (k + 1) ∧
    (∀ j ≤ k + 1, τ.arr aHsWJ j = wJ F j ∧ τ.arr aHsWJP j = wJPref F j) ∧
    (∀ y, y ≠ hmI → y ≠ hmJ → y ≠ hmT1 → y ≠ hmAcc → τ.reg y = σ6.reg y) ∧
    (∀ a, a ≠ aHsWJ → a ≠ aHsWJP → τ.arr a = σ.arr a) ∧ τ.pos = σ.pos
  have hI1_0 : I1 0 σ6 := ⟨by simp [σ6, σ5, σ4, σ3, σ2], by simp [σ6, σ5, wJPref],
    fun j hj => by
      rcases Nat.eq_zero_or_pos j with rfl | hj1
      · simp [σ6, σ5, σ4, σ3, σ2, σ1, σ0, St.setA_arr, wJ, wJPref]
      · have : j = 1 := by omega
        subst this; simp [σ6, σ5, σ4, σ3, σ2, St.setA_arr, wJPref],
    fun _ _ _ _ _ => rfl,
    fun a h1 h2 => by funext j; simp [σ6, σ5, σ4, σ3, σ2, σ1, σ0, St.setA_arr, h1, h2],
    by simp [σ6, σ5, σ4, σ3, σ2, σ1, σ0]⟩
  obtain ⟨τ7, c7, d7, hc7, hI7⟩ := rep_inv (E := E) (s := b1) (c := hmI) (n := hmLim) (σ := σ6)
    (by simp [σ6]; omega) 150 I1 hI1_0 (by
      intro k hk τ ⟨hT1, hAcc, hArr, hFr, hOth, hPos⟩
      simp only [σ6, St.set_reg, if_true] at hk
      set τ0 := τ.set hmI k
      have hk1w : k + 1 < 2 ^ E.w := by omega
      have s1 := den_asg_eq (E := E) (σ := τ0) (x := hmJ) (e := .bin .add (.r hmI) (.k 1)) (by simp [sf])
        (ev_add (ev_r' (by simp [τ0]) (by omega)) (ev_k h1w) hk1w) hk1w
      set τ1 := τ0.set hmJ (k + 1)
      have hw_le := wJ_le_two_pow F (k + 1)
      have hnum_lt : wJ F (k + 1) * (4000 * (k + 1) - 323) < 2 ^ E.w := by
        calc wJ F (k + 1) * (4000 * (k + 1) - 323) ≤ 2 ^ F * (4000 * (n + 2)) :=
              Nat.mul_le_mul hw_le (by omega)
          _ = 4000 * (n + 2) * 2 ^ F := by ring
          _ < 2 ^ E.w := hN4000
      have hden_lt : 4000 * (k + 2) + 323 < 2 ^ E.w := by
        have h1 : 4000 * (k + 2) + 323 ≤ 4000 * (n + 2) := by omega
        have h2 : 4000 * (n + 2) ≤ 4000 * (n + 2) * 2 ^ F := Nat.le_mul_of_pos_right _ (by positivity)
        omega
      have e_step : ev E τ1 (.bin .div
          (.bin .mul (.r hmT1) (.bin .sub (.bin .mul (.k 4000) (.r hmJ)) (.k 323)))
          (.bin .add (.bin .mul (.k 4000) (.bin .add (.r hmJ) (.k 1))) (.k 323))) = wJ F (k + 2) := by
        rw [wJ]
        have he1 : ev E τ1 (.bin .add (.r hmJ) (.k 1)) = (k + 1) + 1 :=
          ev_add (ev_r' (show τ1.reg hmJ = k + 1 by simp [τ1]) hk1w) (ev_k h1w) (by omega)
        exact ev_div (ev_mul (ev_r' (show τ1.reg hmT1 = wJ F (k + 1) by simp [τ1, τ0, hT1]) (by omega))
          (ev_sub (ev_mul (ev_k (by omega)) (ev_r' (show τ1.reg hmJ = k + 1 by simp [τ1]) hk1w) (by omega))
            (ev_k (by omega)) (by omega) (by omega))
          hnum_lt)
          (ev_add (ev_mul (ev_k (by omega)) he1 (by omega)) (ev_k (by omega)) hden_lt)
      have hw2_lt : wJ F (k + 2) < 2 ^ E.w := lt_of_le_of_lt (wJ_le_two_pow F (k + 2)) h2F_w
      have s2 := den_asg_eq (E := E) (σ := τ1) (x := hmT1) (by simp [sf]) e_step hw2_lt
      set τ2 := τ1.set hmT1 (wJ F (k + 2))
      have hpref_le : wJPref F (k + 2) ≤ wJ_tot F n := by
        rw [← wJPref_eq_wJ_tot]; exact wJPref_mono F (by omega)
      have hpref_lt : wJPref F (k + 2) < 2 ^ E.w := by omega
      have hpref_step : wJPref F (k + 1) + wJ F (k + 2) = wJPref F (k + 2) := rfl
      have hpref1_lt : wJPref F (k + 1) < 2 ^ E.w := by omega
      have e3 : ev E τ2 (.bin .add (.r hmAcc) (.r hmT1)) = wJPref F (k + 2) := by
        rw [← hpref_step]
        exact ev_add (ev_r' (show τ2.reg hmAcc = wJPref F (k + 1) by simp [τ2, τ1, τ0, hAcc]) hpref1_lt)
          (ev_r' (show τ2.reg hmT1 = wJ F (k + 2) by simp [τ2]) hw2_lt) (by rw [hpref_step]; exact hpref_lt)
      have s3 := den_asg_eq (E := E) (σ := τ2) (x := hmAcc) (e := .bin .add (.r hmAcc) (.r hmT1)) (by simp [sf]) e3 hpref_lt
      set τ3 := τ2.set hmAcc (wJPref F (k + 2))
      have ek2 : ev E τ3 (.bin .add (.r hmJ) (.k 1)) = k + 2 := by
        rw [show k + 2 = (k + 1) + 1 from rfl]
        exact ev_add (ev_r' (show τ3.reg hmJ = k + 1 by simp [τ3, τ2, τ1]) hk1w) (ev_k h1w) (by omega)
      have hAk2 : E.A * (k + 2 + 1) ≤ 2 ^ (E.w - 1) := le_trans (Nat.mul_le_mul_left _ (by omega)) hA
      have s4 := den_sto_eq (E := E) (σ := τ3) (a := aHsWJ) (i := .bin .add (.r hmJ) (.k 1)) (v := .r hmT1)
        (by simp [sf]) (by simp [sf]) ek2 (ev_r' (show τ3.reg hmT1 = wJ F (k + 2) by simp [τ3, τ2]) hw2_lt) hAk2
      set τ4 := τ3.setA aHsWJ (k + 2) (wJ F (k + 2))
      have s5 := den_sto_eq (E := E) (σ := τ4) (a := aHsWJP) (i := .bin .add (.r hmJ) (.k 1)) (v := .r hmAcc)
        (by simp [sf]) (by simp [sf])
        (by rw [show k + 2 = (k + 1) + 1 from rfl]; exact ev_add (ev_r' (show τ4.reg hmJ = k + 1 by simp [τ4, τ3, τ2, τ1]) hk1w) (ev_k h1w) (by omega))
        (ev_r' (show τ4.reg hmAcc = wJPref F (k + 2) by simp [τ4, τ3]) hpref_lt) hAk2
      set τ5 := τ4.setA aHsWJP (k + 2) (wJPref F (k + 2))
      refine ⟨τ5, _, den_seq s1 (den_seq s2 (den_seq s3 (den_seq s4 s5))), ?_,
        by simp [τ5, τ4, τ3, τ2], by simp [τ5, τ4, τ3], ?_, ?_, ?_, by simp [τ5, τ4, τ3, τ2, τ1, τ0, hPos]⟩
      · have hcc4000 : cc 4000 ≤ 25 := le_trans (hsCc_lt_pow 12 4000 (by norm_num)) (by norm_num)
        have hcc323 : cc 323 ≤ 20 := le_trans (hsCc_lt_pow 9 323 (by norm_num)) (by norm_num)
        simp only [ecost_bin, ecost_r, ecost_k, cc_one]; omega
      · intro j hj
        by_cases hjk : j = k + 2
        · subst hjk; simp [τ5, τ4, St.setA_arr]
        · have hp := hArr j (by omega)
          simp [τ5, τ4, τ3, τ2, τ1, τ0, St.setA_arr, hjk, hp]
      · intro y h1 h2 h3 h4; simp [τ5, τ4, τ3, τ2, τ1, τ0, h1, h2, h3, h4, hFr y h1 h2 h3 h4]
      · intro a h1 h2; funext j; simp [τ5, τ4, τ3, τ2, τ1, τ0, St.setA_arr, h1, h2, congrFun (hOth a h1 h2) j])
  simp only [σ6, St.set_reg, if_true] at hI7
  set τ8 := τ7.set hmI (n - 1)
  have hAcc8 : τ8.reg hmAcc = wJ_tot F n := by
    have : n - 1 + 1 = n := by omega
    rw [show τ8.reg hmAcc = τ7.reg hmAcc by simp [τ8], hI7.2.1, this, wJPref_eq_wJ_tot]
  have hWJ8 : ∀ j ≤ n, τ8.arr aHsWJ j = wJ F j ∧ τ8.arr aHsWJP j = wJPref F j := fun j hj => by
    have : n - 1 + 1 = n := by omega
    exact hI7.2.2.1 j (by omega)
  have hFr8 : ∀ y, y ≠ hmI → y ≠ hmJ → y ≠ hmT1 → y ≠ hmAcc → y ≠ hmLim → τ8.reg y = σ.reg y := by
    intro y h1 h2 h3 h4 h5
    rw [show τ8.reg y = τ7.reg y by simp [τ8, h1], hI7.2.2.2.1 y h1 h2 h3 h4]
    simp [σ6, σ5, σ4, σ3, σ2, σ1, σ0, h3, h4, h5]
  -- Assign hsWJT, compute sumSq, zOne, ZpowF
  have d8 := den_asg_eq (E := E) (σ := τ8) (x := hsWJT) (by simp [sf]) (ev_r' hAcc8 (by omega)) (by omega)
  set τ9 := τ8.set hsWJT (wJ_tot F n)
  have d9 := den_asg_eq (E := E) (σ := τ9) (x := hmS) (e := .k 0) (by simp [sf]) (ev_k (by omega)) (by omega)
  set τ10 := τ9.set hmS 0
  let sumSqF : ℕ → ℕ := fun m => (List.range m).foldl (fun acc j0 => acc + (wJ F (j0 + 1)) ^ 2 / 2 ^ F) 0
  have hsumSq_le : ∀ m ≤ n, sumSqF m ≤ wJ_tot F n := by
    intro m hm
    have h1 : sumSqF m ≤ wJPref F m := by
      induction m with
      | zero => simp [sumSqF, wJPref]
      | succ k ih =>
        dsimp only [sumSqF] at ih ⊢
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, wJPref]
        have hsq : (wJ F (k + 1)) ^ 2 / 2 ^ F ≤ wJ F (k + 1) := by
          rw [sq]; exact Nat.div_le_of_le_mul (Nat.mul_le_mul_right _ (wJ_le_two_pow F (k + 1)))
        omega
    exact h1.trans (by rw [← wJPref_eq_wJ_tot]; exact wJPref_mono F hm)
  let b2 : Cm := .seq (.asg hmT2 (.ld aHsWJ (.bin .add (.r hmI) (.k 1))))
    (.asg hmS (.bin .add (.r hmS) (.bin .div (.bin .mul (.r hmT2) (.r hmT2)) (.r hsQ2F))))
  let I2 : ℕ → St → Prop := fun k τ =>
    τ.reg hmS = sumSqF k ∧ (∀ y, y ≠ hmI → y ≠ hmT2 → y ≠ hmS → τ.reg y = τ10.reg y) ∧
    τ.arr = τ8.arr ∧ τ.pos = σ.pos
  have rN10 : τ10.reg hsN = n := by simp [τ10, τ9, hFr8 hsN (by decide) (by decide) (by decide) (by decide) (by decide), rN]
  have rQ10 : τ10.reg hsQ2F = 2 ^ F := by simp [τ10, τ9, hFr8 hsQ2F (by decide) (by decide) (by decide) (by decide) (by decide), rQ]
  obtain ⟨τ11, c11, d11, hc11, hI11⟩ := rep_inv (E := E) (s := b2) (c := hmI) (n := hsN) (σ := τ10)
    (by rw [rN10]; omega) 25 I2 ⟨by simp [τ10, sumSqF], fun _ _ _ _ => rfl, rfl, by simp [τ10, τ9, τ8, hI7.2.2.2.2.2]⟩ (by
      intro k hk τ ⟨hS, hFr, hArr, hPos⟩
      rw [rN10] at hk
      set τ0 := τ.set hmI k
      have ek1 : ev E τ0 (.bin .add (.r hmI) (.k 1)) = k + 1 :=
        ev_add (ev_r' (by simp [τ0]) (by omega)) (ev_k h1w) (by omega)
      have hsf1 : sf E τ0 (.ld aHsWJ (.bin .add (.r hmI) (.k 1))) = true := by
        simp only [sf, Bool.true_and, ek1, decide_eq_true_eq]
        exact le_trans (Nat.mul_le_mul_left _ (by omega)) hA
      have hwk : τ0.arr aHsWJ (k + 1) = wJ F (k + 1) := by rw [show τ0.arr = τ8.arr from hArr]; exact (hWJ8 (k + 1) hk).1
      have hwk_lt : wJ F (k + 1) < 2 ^ E.w := lt_of_le_of_lt (wJ_le_two_pow F (k + 1)) h2F_w
      have s1 := den_asg_eq (E := E) (σ := τ0) (x := hmT2) hsf1 (by rw [ev_ld ek1, hwk]) hwk_lt
      set τ1 := τ0.set hmT2 (wJ F (k + 1))
      have hsq_lt : wJ F (k + 1) * wJ F (k + 1) < 2 ^ E.w := by
        have hle := Nat.mul_le_mul (wJ_le_two_pow F (k + 1)) (wJ_le_two_pow F (k + 1))
        rw [← pow_add, ← two_mul] at hle; omega
      have hsum_lt : sumSqF (k + 1) < 2 ^ E.w := lt_of_le_of_lt (hsumSq_le (k + 1) hk) (by omega)
      have hstep : sumSqF (k + 1) = sumSqF k + wJ F (k + 1) * wJ F (k + 1) / 2 ^ F := by
        dsimp only [sumSqF]; rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, sq]
      have rQ1 : τ1.reg hsQ2F = 2 ^ F := by simp [τ1, τ0, hFr hsQ2F (by decide) (by decide) (by decide), rQ10]
      have e2 : ev E τ1 (.bin .add (.r hmS) (.bin .div (.bin .mul (.r hmT2) (.r hmT2)) (.r hsQ2F))) = sumSqF (k + 1) := by
        rw [hstep]
        have hSk_lt : sumSqF k < 2 ^ E.w := lt_of_le_of_lt (hsumSq_le k (by omega)) (by omega)
        exact ev_add (ev_r' (by simp [τ1, τ0, hS]) hSk_lt)
          (ev_div (ev_mul (ev_r' (by simp [τ1]) hwk_lt) (ev_r' (by simp [τ1]) hwk_lt) hsq_lt) (ev_r' rQ1 h2F_w))
          (by rwa [← hstep])
      have s2 := den_asg_eq (E := E) (σ := τ1) (x := hmS) (by simp [sf]) e2 hsum_lt
      refine ⟨_, _, den_seq s1 s2, by simp [ecost_bin, ecost_ld, ecost_r, ecost_k, cc_one],
        by simp, fun y h1 h2 h3 => by simp [τ1, τ0, h1, h2, h3, hFr y h1 h2 h3], hArr, hPos⟩)
  rw [rN10] at hI11
  set τ12 := τ11.set hmI n
  have hS12 : τ12.reg hmS = sumSqF n := by simp [τ12, hI11.1]
  have hQ12 : τ12.reg hsQ2F = 2 ^ F := by simp [τ12, hI11.2.1 hsQ2F (by decide) (by decide) (by decide), rQ10]
  have hEps12 : τ12.reg hsEpsD = epsDen n := by
    simp [τ12, hI11.2.1 hsEpsD (by decide) (by decide) (by decide), τ10, τ9,
      hFr8 hsEpsD (by decide) (by decide) (by decide) (by decide) (by decide), rEps]
  have hF12 : τ12.reg hsF = F := by
    simp [τ12, hI11.2.1 hsF (by decide) (by decide) (by decide), τ10, τ9,
      hFr8 hsF (by decide) (by decide) (by decide) (by decide) (by decide), rF]
  have hN12 : τ12.reg hsN = n := by simp [τ12, hI11.2.1 hsN (by decide) (by decide) (by decide), rN10]
  -- Compute zOne = zOneF F n in hmT3
  have hn_lt_2F : n < 2 ^ F := lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_right (by norm_num) hFn)
  have h2F_p2 : 2 ^ (F + 2) = 4 * 2 ^ F := by rw [pow_add]; ring
  have h2n1_le : 2 * n + 1 ≤ 2 ^ (F + 2) := by omega
  have h2_2F4 : 2 ^ (2 * F + 4) < 2 ^ E.w := Nat.pow_lt_pow_right (by norm_num) (by omega)
  have heps_sq : (epsDen n + 1) * (epsDen n + 1) < 2 ^ E.w := by
    have h1 : (epsDen n + 1) * (epsDen n + 1) ≤ 2 ^ (F + 2) * 2 ^ (F + 2) := Nat.mul_le_mul (by omega) (by omega)
    have h2 : 2 ^ (F + 2) * 2 ^ (F + 2) = 2 ^ (2 * F + 4) := by rw [← pow_add]; ring_nf
    omega
  have heps_le_2F2 : epsDen n ≤ 2 ^ (F + 2) := by omega
  have hEps_w : epsDen n < 2 ^ E.w := lt_of_le_of_lt heps_le_2F2 (Nat.pow_lt_pow_right (by norm_num) (by omega))
  have hEps1_w : epsDen n + 1 < 2 ^ E.w := lt_of_le_of_lt (by omega : epsDen n + 1 ≤ 2 ^ (F + 2)) (Nat.pow_lt_pow_right (by norm_num) (by omega))
  have hEpsSq_le : epsDen n * epsDen n ≤ 2 ^ (2 * F + 4) := by
    have h1 := Nat.mul_le_mul heps_le_2F2 heps_le_2F2
    rwa [← pow_add, show F + 2 + (F + 2) = 2 * F + 4 by omega] at h1
  have hEpsSq_w : epsDen n * epsDen n < 2 ^ E.w := lt_of_le_of_lt hEpsSq_le h2_2F4
  have h2EpsSq_w : 2 * (epsDen n * epsDen n) < 2 ^ E.w := by
    have h1 : 2 * (epsDen n * epsDen n) ≤ 2 ^ (2 * F + 5) := by rw [pow_succ']; omega
    exact lt_of_le_of_lt h1 (Nat.pow_lt_pow_right (by norm_num) (by omega))
  have hS12_le : sumSqF n ≤ 2 ^ F := (hsumSq_le n le_rfl).trans hWle
  have hnum_z1 : 2 * (epsDen n * epsDen n) * sumSqF n < 2 ^ E.w :=
    lt_of_le_of_lt (Nat.mul_le_mul_left _ hS12_le) hEps_w2
  have hz1_lt : zOneF F n < 2 ^ E.w := by
    have : 2 * 2 ^ F = 2 ^ (F + 1) := by rw [pow_succ']
    have : 2 ^ (F + 1) < 2 ^ E.w := Nat.pow_lt_pow_right (by norm_num) (by omega)
    omega
  have e_z1 : ev E τ12 (.bin .add (.r hsQ2F)
      (.bin .div (.bin .mul (.bin .mul (.k 2) (.bin .mul (.r hsEpsD) (.r hsEpsD))) (.r hmS))
        (.bin .mul (.bin .add (.r hsEpsD) (.k 1)) (.bin .add (.r hsEpsD) (.k 1))))) = zOneF F n := by
    unfold zOneF
    have hsq1 : epsDen n ^ 2 = epsDen n * epsDen n := sq _
    have hsq2 : (epsDen n + 1) ^ 2 = (epsDen n + 1) * (epsDen n + 1) := sq _
    rw [hsq1, hsq2]
    refine ev_add (ev_r' hQ12 h2F_w) (ev_div (ev_mul (ev_mul (ev_k (by omega))
      (ev_mul (ev_r' hEps12 hEps_w) (ev_r' hEps12 hEps_w) hEpsSq_w) h2EpsSq_w)
      (ev_r' hS12 (lt_of_le_of_lt hS12_le h2F_w)) hnum_z1)
      (ev_mul (ev_add (ev_r' hEps12 hEps_w) (ev_k h1w) hEps1_w)
        (ev_add (ev_r' hEps12 hEps_w) (ev_k h1w) hEps1_w) heps_sq)) (by
      rw [← hsq1, ← hsq2]; exact hz1_lt)
  have d12 := den_asg_eq (E := E) (σ := τ12) (x := hmT3) (by simp [sf]) e_z1 hz1_lt
  set τ13 := τ12.set hmT3 (zOneF F n)
  -- Initial ZpowF = 2^(2F - 2n) in hmT4
  have h2F2n_lt : 2 ^ (2 * F - 2 * n) < 2 ^ E.w := Nat.pow_lt_pow_right (by norm_num) (by omega)
  have hFw_lt : F < 2 ^ E.w := lt_trans Nat.lt_two_pow_self h2F_w
  have h2F_lt : 2 * F < 2 ^ E.w := lt_of_le_of_lt (Nat.mul_le_mul_left 2 Nat.lt_two_pow_self.le)
    (by rw [← pow_succ']; exact Nat.pow_lt_pow_right (by norm_num) (by omega))
  have h2n_lt : 2 * n < 2 ^ E.w := by omega
  have e_z0 : ev E τ13 (.bin .shl (.k 1) (.bin .sub (.bin .mul (.k 2) (.r hsF)) (.bin .mul (.k 2) (.r hsN)))) =
      2 ^ (2 * F - 2 * n) := by
    have h1 := ev_shl (ev_k h1w)
      (ev_sub (ev_mul (ev_k (by omega)) (ev_r' (show τ13.reg hsF = F by simp [τ13, hF12]) hFw_lt) h2F_lt)
        (ev_mul (ev_k (by omega)) (ev_r' (show τ13.reg hsN = n by simp [τ13, hN12]) (by omega)) h2n_lt)
        (by omega) h2F_lt)
      (by rw [one_mul]; exact h2F2n_lt)
    rw [one_mul] at h1; exact h1
  have d13 := den_asg_eq (E := E) (σ := τ13) (x := hmT4) (by simp [sf]) e_z0 h2F2n_lt
  set τ14 := τ13.set hmT4 (2 ^ (2 * F - 2 * n))
  -- Loop 3: n steps of `hmT4 := (hmT4 * hmT3) / hsQ2F`
  let zpowP : ℕ → ℕ := fun k => (List.range k).foldl (fun acc _ => (acc * zOneF F n) / 2 ^ F) (2 ^ (2 * F - 2 * n))
  have hzpow_bd : ∀ k ≤ n, zpowP k ≤ 2 ^ (2 * F - 2 * n + k) := by
    intro k hk; induction k with
    | zero => simp [zpowP]
    | succ m ih =>
      dsimp only [zpowP] at ih ⊢
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      refine Nat.div_le_of_le_mul ?_
      calc zpowP m * zOneF F n ≤ 2 ^ (2 * F - 2 * n + m) * (2 * 2 ^ F) := Nat.mul_le_mul (ih (by omega)) hZ1
        _ = 2 ^ F * 2 ^ (2 * F - 2 * n + (m + 1)) := by rw [← add_assoc, pow_succ']; ring
  let I3 : ℕ → St → Prop := fun k τ =>
    τ.reg hmT4 = zpowP k ∧ (∀ y, y ≠ hmI → y ≠ hmT4 → τ.reg y = τ14.reg y) ∧
    τ.arr = τ8.arr ∧ τ.pos = σ.pos
  have rN14 : τ14.reg hsN = n := by simp [τ14, τ13, hN12]
  obtain ⟨τ15, c15, d15, hc15, hI15⟩ := rep_inv (E := E)
    (s := .asg hmT4 (.bin .div (.bin .mul (.r hmT4) (.r hmT3)) (.r hsQ2F)))
    (c := hmI) (n := hsN) (σ := τ14) (by rw [rN14]; omega) 10 I3
    ⟨by simp only [τ14, St.set_reg, if_true, zpowP, List.range_zero, List.foldl_nil],
      fun _ _ _ => rfl, by simp [τ14, τ13, τ12, hI11.2.2.1], by simp [τ14, τ13, τ12, hI11.2.2.2]⟩ (by
      intro k hk τ ⟨hT4, hFr, hArr, hPos⟩
      rw [rN14] at hk
      set τ0 := τ.set hmI k
      have hzk_le := hzpow_bd k (by omega)
      have hmul_lt : zpowP k * zOneF F n < 2 ^ E.w := by
        calc zpowP k * zOneF F n ≤ 2 ^ (2 * F - 2 * n + k) * (2 * 2 ^ F) := Nat.mul_le_mul hzk_le hZ1
          _ = 2 ^ (2 * F - 2 * n + k + F + 1) := by
              rw [mul_comm 2 (2 ^ F), ← mul_assoc, ← pow_add, ← pow_succ]
          _ < 2 ^ E.w := Nat.pow_lt_pow_right (by norm_num) (by omega)
      have hstep : zpowP (k + 1) = (zpowP k * zOneF F n) / 2 ^ F := by
        dsimp only [zpowP]; rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      have rT3 : τ0.reg hmT3 = zOneF F n := by simp [τ0, hFr hmT3 (by decide) (by decide), τ14, τ13]
      have rQ0 : τ0.reg hsQ2F = 2 ^ F := by simp [τ0, hFr hsQ2F (by decide) (by decide), τ14, τ13, hQ12]
      have e1 : ev E τ0 (.bin .div (.bin .mul (.r hmT4) (.r hmT3)) (.r hsQ2F)) = zpowP (k + 1) := by
        rw [hstep]
        exact ev_div (ev_mul (ev_r' (show τ0.reg hmT4 = zpowP k by simp [τ0, hT4])
          (lt_of_le_of_lt hzk_le (Nat.pow_lt_pow_right (by norm_num) (by omega))))
          (ev_r' rT3 hz1_lt) hmul_lt) (ev_r' rQ0 h2F_w)
      have s1 := den_asg_eq (E := E) (σ := τ0) (x := hmT4) (by simp [sf]) e1
        (lt_of_le_of_lt (hzpow_bd (k + 1) hk) (Nat.pow_lt_pow_right (by norm_num) (by omega)))
      refine ⟨_, _, s1, by simp [ecost_bin, ecost_r], by simp,
        fun y h1 h2 => by simp [τ0, h1, h2, hFr y h1 h2], hArr, hPos⟩)
  rw [rN14] at hI15
  set τ16 := τ15.set hmI n
  have hZp_lt : ZpowF F n < 2 ^ E.w := lt_of_le_of_lt (hzpow_bd n le_rfl) (Nat.pow_lt_pow_right (by norm_num) (by omega))
  have d16 := den_asg_eq (E := E) (σ := τ16) (x := hsZpow) (e := .r hmT4) (by simp [sf])
    (ev_r' (show τ16.reg hmT4 = ZpowF F n by simpa [τ16, ZpowF] using hI15.1) hZp_lt) hZp_lt
  set τ17 := τ16.set hsZpow (ZpowF F n)
  have hd : den E hsWJCoreC σ = (.ok τ17, _) :=
    den_seq d0 (den_seq d1 (den_seq d2 (den_seq d3 (den_seq d4 (den_seq d5 (den_seq d6
      (den_seq (by simpa [σ6] using d7) (den_seq d8 (den_seq d9
        (den_seq (by simpa [rN10] using d11) (den_seq d12 (den_seq d13
          (den_seq (by simpa [rN14] using d15) d16)))))))))))))
  refine ⟨τ17, _, hd, ?_, ?_, ?_, by simp [τ17],
    fun y hy => den_frame hsWJCoreC σ _ (by rw [hd]) y hy,
    fun a h1 h2 => by rw [show τ17.arr = τ8.arr from hI15.2.2.1]; exact hI7.2.2.2.2.1 a h1 h2,
    by simpa [τ17, τ16] using hI15.2.2.2⟩
  · simp only [σ6, St.set_reg, if_true] at hc7
    rw [rN10] at hc11; rw [rN14] at hc15
    have hcc323 : cc 323 ≤ 20 := le_trans (hsCc_lt_pow 9 323 (by norm_num)) (by norm_num)
    have hcc4323 : cc 4323 ≤ 28 := le_trans (hsCc_lt_pow 13 4323 (by norm_num)) (by norm_num)
    simp only [ecost_bin, ecost_r, ecost_k, cc_zero, cc_one, cc_two]
    have hnm1 : n - 1 ≤ n := Nat.sub_le n 1
    nlinarith only [hc7, hc11, hc15, hcc323, hcc4323, hnm1]
  · intro j hj; rw [show τ17.arr = τ8.arr from hI15.2.2.1]; exact hWJ8 j hj
  · simp [τ17, τ16, hI15.2.1 hsWJT (by decide) (by decide), τ14, τ13, τ12,
      hI11.2.1 hsWJT (by decide) (by decide) (by decide), τ10, τ9]

/-- Exact execution of `hsRsTabC`: fills `aHsRs[s] = RsNat n s`, `aHsSkOff[s]`, `hsSkTot`. -/
theorem hsRsTabC_den (σ : St) (n : ℕ) (hn : 1 ≤ n)
    (hA : E.A * (sMaxR3 n + 2) ≤ 2 ^ (E.w - 1))
    (rN : σ.reg hsN = n) (rSM : σ.reg hsSMax = sMaxR3 n)
    (hTop : 2 ^ n * n ^ 30 * 10000 ^ (sMaxR3 n + 1) + 137 ^ (sMaxR3 n + 1) < 2 ^ E.w) :
    ∃ τ c, den E hsRsTabC σ = (.ok τ, c) ∧ c ≤ 150 * (sMaxR3 n + 1) + 100 ∧
      (∀ s ≤ sMaxR3 n, τ.arr aHsRs s = RsNat n s ∧
        τ.arr aHsSkOff s = ∑ r ∈ range s, RsNat n r) ∧
      τ.reg hsSkTot = ∑ s ∈ range (sMaxR3 n + 1), RsNat n s ∧
      (∀ y, y ∉ wr hsRsTabC → τ.reg y = σ.reg y) ∧
      (∀ a, a ≠ aHsRs → a ≠ aHsSkOff → τ.arr a = σ.arr a) ∧ τ.pos = σ.pos := by
  have h10000_ge : 1 ≤ 10000 ^ (sMaxR3 n + 1) := Nat.one_le_pow _ _ (by norm_num)
  have h2n_ge : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  have hTop1 : 2 ^ n * n ^ 30 * 10000 ^ (sMaxR3 n + 1) < 2 ^ E.w :=
    lt_of_le_of_lt (Nat.le_add_right _ _) hTop
  have hn30_lt : n ^ 30 < 2 ^ E.w := by
    have h1 : n ^ 30 ≤ 2 ^ n * n ^ 30 := Nat.le_mul_of_pos_left _ (by positivity)
    have h2 : 2 ^ n * n ^ 30 ≤ 2 ^ n * n ^ 30 * 10000 ^ (sMaxR3 n + 1) := Nat.le_mul_of_pos_right _ h10000_ge
    exact lt_of_le_of_lt (h1.trans h2) hTop1
  have hn16_lt : n ^ 16 < 2 ^ E.w := lt_of_le_of_lt (Nat.pow_le_pow_right hn (by norm_num)) hn30_lt
  have hn8_lt : n ^ 8 < 2 ^ E.w := lt_of_le_of_lt (Nat.pow_le_pow_right hn (by norm_num)) hn30_lt
  have hn4_lt : n ^ 4 < 2 ^ E.w := lt_of_le_of_lt (Nat.pow_le_pow_right hn (by norm_num)) hn30_lt
  have hn2_lt : n ^ 2 < 2 ^ E.w := lt_of_le_of_lt (Nat.pow_le_pow_right hn (by norm_num)) hn30_lt
  have hn_lt : n < 2 ^ E.w := lt_of_le_of_lt (by simpa using Nat.pow_le_pow_right hn (by norm_num : 1 ≤ 2)) hn2_lt
  have h10kw : 10000 < 2 ^ E.w := by
    have h0 : 10000 ≤ 10000 ^ (sMaxR3 n + 1) := by
      simpa using Nat.pow_le_pow_right (by norm_num : 1 ≤ 10000) (show 1 ≤ sMaxR3 n + 1 by omega)
    have h1 : 1 ≤ 2 ^ n * n ^ 30 := Nat.mul_pos (by positivity) (Nat.pow_pos (by omega))
    have h2 : 10000 ^ (sMaxR3 n + 1) ≤ 2 ^ n * n ^ 30 * 10000 ^ (sMaxR3 n + 1) := Nat.le_mul_of_pos_left _ h1
    exact lt_of_le_of_lt (h0.trans h2) hTop1
  have h1w : 1 < 2 ^ E.w := by omega
  have d1 := den_asg_eq (E := E) (σ := σ) (x := hmT1) (e := .bin .mul (.r hsN) (.r hsN)) (by simp [sf])
    (ev_mul (ev_r' rN hn_lt) (ev_r' rN hn_lt) (by simpa [sq] using hn2_lt)) (by simpa [sq] using hn2_lt)
  set σ1 := σ.set hmT1 (n * n)
  have d2 := den_asg_eq (E := E) (σ := σ1) (x := hmT2) (e := .bin .mul (.r hmT1) (.r hmT1)) (by simp [sf])
    (ev_mul (ev_r' (show σ1.reg hmT1 = n * n by simp [σ1]) (by simpa [sq] using hn2_lt))
      (ev_r' (show σ1.reg hmT1 = n * n by simp [σ1]) (by simpa [sq] using hn2_lt))
      (by convert hn4_lt using 1; ring)) (by convert hn4_lt using 1; ring)
  set σ2 := σ1.set hmT2 (n * n * (n * n))
  have d3 := den_asg_eq (E := E) (σ := σ2) (x := hmT3) (e := .bin .mul (.r hmT2) (.r hmT2)) (by simp [sf])
    (ev_mul (ev_r' (show σ2.reg hmT2 = n * n * (n * n) by simp [σ2]) (by convert hn4_lt using 1; ring))
      (ev_r' (show σ2.reg hmT2 = n * n * (n * n) by simp [σ2]) (by convert hn4_lt using 1; ring))
      (by convert hn8_lt using 1; ring)) (by convert hn8_lt using 1; ring)
  set σ3 := σ2.set hmT3 (n ^ 8)
  have d3' : den E (.asg hmT3 (.bin .mul (.r hmT2) (.r hmT2))) σ2 = (.ok σ3, ecost (.bin .mul (.r hmT2) (.r hmT2)) + 1) := by
    convert d3 using 2; simp only [σ3]; congr 1; ring
  have d4 := den_asg_eq (E := E) (σ := σ3) (x := hmT4) (e := .bin .mul (.r hmT3) (.r hmT3)) (by simp [sf])
    (ev_mul (ev_r' (show σ3.reg hmT3 = n ^ 8 by simp [σ3]) hn8_lt)
      (ev_r' (show σ3.reg hmT3 = n ^ 8 by simp [σ3]) hn8_lt) (by convert hn16_lt using 1; ring))
    (by convert hn16_lt using 1; ring)
  set σ4 := σ3.set hmT4 (n ^ 16)
  have d4' : den E (.asg hmT4 (.bin .mul (.r hmT3) (.r hmT3))) σ3 = (.ok σ4, ecost (.bin .mul (.r hmT3) (.r hmT3)) + 1) := by
    convert d4 using 2; simp only [σ4]; congr 1; ring
  have e_n30 : ev E σ4 (.bin .mul (.bin .mul (.r hmT4) (.r hmT3)) (.bin .mul (.r hmT2) (.r hmT1))) = n ^ 30 := by
    have h24 : n ^ 16 * n ^ 8 < 2 ^ E.w := lt_of_le_of_lt (by rw [← pow_add]; exact Nat.pow_le_pow_right hn (by norm_num)) hn30_lt
    have h6 : n * n * (n * n) * (n * n) < 2 ^ E.w :=
      lt_of_le_of_lt (by rw [show n * n * (n * n) * (n * n) = n ^ 6 by ring]; exact Nat.pow_le_pow_right hn (by norm_num)) hn30_lt
    have hm1 := ev_mul (ev_r' (show σ4.reg hmT4 = n ^ 16 by simp [σ4]) hn16_lt) (ev_r' (show σ4.reg hmT3 = n ^ 8 by simp [σ4, σ3]) hn8_lt) h24
    have hm2 := ev_mul (ev_r' (show σ4.reg hmT2 = n * n * (n * n) by simp [σ4, σ3, σ2]) (by convert hn4_lt using 1; ring))
      (ev_r' (show σ4.reg hmT1 = n * n by simp [σ4, σ3, σ2, σ1]) (by simpa [sq] using hn2_lt)) h6
    have hm3 := ev_mul hm1 hm2 (by convert hn30_lt using 1; ring)
    convert hm3 using 1; ring
  have d5 := den_asg_eq (E := E) (σ := σ4) (x := hmN30) (by simp [sf]) e_n30 hn30_lt
  set σ5 := σ4.set hmN30 (n ^ 30)
  have d6 := den_asg_eq (E := E) (σ := σ5) (x := hmCh) (by simp [sf]) (ev_k h1w) h1w
  set σ6 := σ5.set hmCh 1
  have d7 := den_asg_eq (E := E) (σ := σ6) (x := hmP10) (by simp [sf]) (ev_k h1w) h1w
  set σ7 := σ6.set hmP10 1
  have d8 := den_asg_eq (E := E) (σ := σ7) (x := hmP137) (by simp [sf]) (ev_k h1w) h1w
  set σ8 := σ7.set hmP137 1
  have d9 := den_asg_eq (E := E) (σ := σ8) (x := hmOff) (e := .k 0) (by simp [sf]) (ev_k (by omega)) (by omega)
  set σ9 := σ8.set hmOff 0
  have hSM_le : sMaxR3 n ≤ n := by unfold sMaxR3; omega
  have hSM1_lt : sMaxR3 n + 1 < 2 ^ E.w := by
    have hsm_le_2n : sMaxR3 n + 1 ≤ 2 ^ n := lt_of_le_of_lt hSM_le Nat.lt_two_pow_self
    have h2 : 2 ^ n ≤ 2 ^ n * n ^ 30 * 10000 ^ (sMaxR3 n + 1) :=
      (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by omega))).trans (Nat.le_mul_of_pos_right _ h10000_ge)
    exact lt_of_le_of_lt (hsm_le_2n.trans h2) hTop1
  have d10 := den_asg_eq (E := E) (σ := σ9) (x := hmLim) (e := .bin .add (.r hsSMax) (.k 1)) (by simp [sf])
    (ev_add (ev_r' (show σ9.reg hsSMax = sMaxR3 n by simp [σ9, σ8, σ7, σ6, σ5, σ4, σ3, σ2, σ1, rSM]) (by omega)) (ev_k h1w) hSM1_lt) hSM1_lt
  set σ10 := σ9.set hmLim (sMaxR3 n + 1)
  -- Helper: prefix sum of `RsNat` is `< 2^E.w`
  have hRs_sum_lt : ∀ k ≤ sMaxR3 n + 1, ∑ r ∈ range k, RsNat n r < 2 ^ E.w := by
    intro k hk
    -- Direct exact sum bound using `∑_{r ≤ sMax} n.choose r ≤ 2^n` (works for ALL `n`!):
    have hch_sum : ∑ r ∈ range k, n.choose r ≤ 2 ^ n := by
      have hsub : range k ⊆ range (n + 1) := range_mono (by omega)
      exact (sum_le_sum_of_subset hsub).trans (by rw [Nat.sum_range_choose])
    have h2 : ∑ r ∈ range k, RsNat n r ≤ 2 ^ n * n ^ 30 * 10000 ^ (sMaxR3 n) + (sMaxR3 n + 1) := by
      have hterm : ∀ r ∈ range k, RsNat n r ≤ n.choose r * n ^ 30 * 10000 ^ (sMaxR3 n) + 1 := by
        intro r hr
        unfold RsNat
        have hr_le : r ≤ sMaxR3 n := by have := mem_range.mp hr; omega
        have hp10 : 10000 ^ r ≤ 10000 ^ (sMaxR3 n) := Nat.pow_le_pow_right (by norm_num) hr_le
        have h137 : 1 ≤ 137 ^ r := Nat.one_le_pow _ _ (by norm_num)
        refine Nat.div_le_of_le_mul ?_
        have hm : n.choose r * n ^ 30 * 10000 ^ r ≤ n.choose r * n ^ 30 * 10000 ^ (sMaxR3 n) :=
          Nat.mul_le_mul_left _ hp10
        have hm2 : n.choose r * n ^ 30 * 10000 ^ (sMaxR3 n) ≤ n.choose r * n ^ 30 * 10000 ^ (sMaxR3 n) * 137 ^ r :=
          Nat.le_mul_of_pos_right _ h137
        have heq : 137 ^ r * (n.choose r * n ^ 30 * 10000 ^ (sMaxR3 n) + 1) =
            n.choose r * n ^ 30 * 10000 ^ (sMaxR3 n) * 137 ^ r + 137 ^ r := by ring
        omega
      calc ∑ r ∈ range k, RsNat n r
          ≤ ∑ r ∈ range k, (n.choose r * n ^ 30 * 10000 ^ (sMaxR3 n) + 1) := sum_le_sum hterm
        _ = (∑ r ∈ range k, n.choose r) * (n ^ 30 * 10000 ^ (sMaxR3 n)) + k := by
            rw [sum_add_distrib, sum_const, card_range, smul_eq_mul, mul_one]
            congr 1; rw [sum_mul]; refine sum_congr rfl fun _ _ => by ring
        _ ≤ 2 ^ n * (n ^ 30 * 10000 ^ (sMaxR3 n)) + (sMaxR3 n + 1) :=
            Nat.add_le_add (Nat.mul_le_mul_right _ hch_sum) hk
        _ = 2 ^ n * n ^ 30 * 10000 ^ (sMaxR3 n) + (sMaxR3 n + 1) := by ring
    have hsm_le_2n : sMaxR3 n + 1 ≤ 2 ^ n := lt_of_le_of_lt hSM_le Nat.lt_two_pow_self
    have h10_s : 10000 ^ (sMaxR3 n + 1) = 10000 ^ (sMaxR3 n) * 10000 := pow_succ _ _
    have h10_pos : 1 ≤ 10000 ^ (sMaxR3 n) := Nat.one_le_pow _ _ (by norm_num)
    have hn30_pos : 1 ≤ n ^ 30 := Nat.pow_pos (by omega)
    have h3 : 2 ^ n * n ^ 30 * 10000 ^ (sMaxR3 n) + 2 ^ n ≤ 2 ^ n * n ^ 30 * (10000 ^ (sMaxR3 n) * 10000) := by
      have ha : 2 ^ n ≤ 2 ^ n * n ^ 30 * 10000 ^ (sMaxR3 n) :=
        (Nat.le_mul_of_pos_right _ hn30_pos).trans (Nat.le_mul_of_pos_right _ h10_pos)
      have hb : 2 * (2 ^ n * n ^ 30 * 10000 ^ (sMaxR3 n)) ≤ 10000 * (2 ^ n * n ^ 30 * 10000 ^ (sMaxR3 n)) :=
        Nat.mul_le_mul_right _ (by norm_num)
      linarith
    rw [← h10_s] at h3
    exact lt_of_le_of_lt (h2.trans ((Nat.add_le_add_left hsm_le_2n _).trans h3)) hTop1
  -- Loop over `s = 0 .. sMaxR3 n`
  let bR : Cm :=
    .seq (.asg hmT5 (.bin .div
            (.bin .sub (.bin .add (.bin .mul (.bin .mul (.r hmCh) (.r hmN30)) (.r hmP10)) (.r hmP137)) (.k 1))
            (.r hmP137)))
    (.seq (.sto aHsRs (.r hmI) (.r hmT5))
    (.seq (.sto aHsSkOff (.r hmI) (.r hmOff))
    (.seq (.asg hmOff (.bin .add (.r hmOff) (.r hmT5)))
    (.seq (.asg hmCh (.bin .div (.bin .mul (.r hmCh) (.bin .sub (.r hsN) (.r hmI))) (.bin .add (.r hmI) (.k 1))))
    (.seq (.asg hmP10 (.bin .mul (.r hmP10) (.k 10000)))
          (.asg hmP137 (.bin .mul (.r hmP137) (.k 137))))))))
  let IR : ℕ → St → Prop := fun k τ =>
    τ.reg hmCh = n.choose k ∧ τ.reg hmP10 = 10000 ^ k ∧ τ.reg hmP137 = 137 ^ k ∧
    τ.reg hmOff = ∑ r ∈ range k, RsNat n r ∧
    (∀ s < k, τ.arr aHsRs s = RsNat n s ∧ τ.arr aHsSkOff s = ∑ r ∈ range s, RsNat n r) ∧
    (∀ y, y ≠ hmI → y ≠ hmT5 → y ≠ hmOff → y ≠ hmCh → y ≠ hmP10 → y ≠ hmP137 → τ.reg y = σ10.reg y) ∧
    (∀ a, a ≠ aHsRs → a ≠ aHsSkOff → τ.arr a = σ.arr a) ∧ τ.pos = σ.pos
  have hIR0 : IR 0 σ10 := ⟨by simp [σ10, σ9, σ8, σ7, σ6], by simp [σ10, σ9, σ8, σ7], by simp [σ10, σ9, σ8],
    by simp [σ10, σ9], fun _ h => absurd h (Nat.not_lt_zero _),
    fun _ _ _ _ _ _ _ => rfl, fun _ _ _ => rfl, rfl⟩
  obtain ⟨τ11, c11, d11, hc11, hI11⟩ := rep_inv (E := E) (s := bR) (c := hmI) (n := hmLim) (σ := σ10)
    (by simp [σ10, hSM1_lt]) 140 IR hIR0 (by
      intro k hk τ ⟨hCh, hP10, hP137, hOff, hArr, hFr, hOth, hPos⟩
      simp only [σ10, St.set_reg, if_true] at hk
      set τ0 := τ.set hmI k
      have hk_le : k ≤ sMaxR3 n := by omega
      have hch_le : n.choose k ≤ 2 ^ n := Nat.choose_le_two_pow n k
      have hp10_le : 10000 ^ k ≤ 10000 ^ (sMaxR3 n + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      have hp137_le : 137 ^ k ≤ 137 ^ (sMaxR3 n + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      have hch_n30 : n.choose k * n ^ 30 < 2 ^ E.w := by
        have h1 : n.choose k * n ^ 30 ≤ 2 ^ n * n ^ 30 := Nat.mul_le_mul_right _ hch_le
        have h2 : 2 ^ n * n ^ 30 ≤ 2 ^ n * n ^ 30 * 10000 ^ (sMaxR3 n + 1) := Nat.le_mul_of_pos_right _ h10000_ge
        have h3 := h1.trans h2; omega
      have hmul10 : n.choose k * n ^ 30 * 10000 ^ k < 2 ^ E.w := by
        have : n.choose k * n ^ 30 * 10000 ^ k ≤ 2 ^ n * n ^ 30 * 10000 ^ (sMaxR3 n + 1) :=
          Nat.mul_le_mul (Nat.mul_le_mul_right _ hch_le) hp10_le
        omega
      have hadd137 : n.choose k * n ^ 30 * 10000 ^ k + 137 ^ k < 2 ^ E.w := by
        have h1 : n.choose k * n ^ 30 * 10000 ^ k ≤ 2 ^ n * n ^ 30 * 10000 ^ (sMaxR3 n + 1) :=
          Nat.mul_le_mul (Nat.mul_le_mul_right _ hch_le) hp10_le
        omega
      have h137_pos : 1 ≤ 137 ^ k := Nat.one_le_pow _ _ (by norm_num)
      have hch_lt : n.choose k < 2 ^ E.w := lt_of_le_of_lt (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by omega))) hch_n30
      have hp10_lt : 10000 ^ k < 2 ^ E.w := by
        have h1 : 1 ≤ 2 ^ n * n ^ 30 := Nat.mul_pos (by positivity) (Nat.pow_pos (by omega))
        have h2 : 10000 ^ k ≤ 2 ^ n * n ^ 30 * 10000 ^ (sMaxR3 n + 1) :=
          hp10_le.trans (Nat.le_mul_of_pos_left _ h1)
        omega
      have hp137_lt : 137 ^ k < 2 ^ E.w := by omega
      have rN30_0 : τ0.reg hmN30 = n ^ 30 := by
        simp [τ0, hFr hmN30 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), σ10, σ9, σ8, σ7, σ6, σ5]
      have eRs : ev E τ0 (.bin .div
          (.bin .sub (.bin .add (.bin .mul (.bin .mul (.r hmCh) (.r hmN30)) (.r hmP10)) (.r hmP137)) (.k 1))
          (.r hmP137)) = RsNat n k := by
        unfold RsNat
        exact ev_div (ev_sub (ev_add (ev_mul (ev_mul (ev_r' (by simp [τ0, hCh]) hch_lt)
          (ev_r' rN30_0 hn30_lt) hch_n30) (ev_r' (by simp [τ0, hP10]) hp10_lt) hmul10)
          (ev_r' (by simp [τ0, hP137]) hp137_lt) hadd137) (ev_k h1w) (by omega) hadd137)
          (ev_r' (by simp [τ0, hP137]) hp137_lt)
      have hRs_lt : RsNat n k < 2 ^ E.w := by
        have h1 : RsNat n k ≤ ∑ r ∈ range (k + 1), RsNat n r := by rw [sum_range_succ]; omega
        exact lt_of_le_of_lt h1 (hRs_sum_lt (k + 1) hk)
      have s1 := den_asg_eq (E := E) (σ := τ0) (x := hmT5) (by simp [sf]) eRs hRs_lt
      set τ1 := τ0.set hmT5 (RsNat n k)
      have hAk : E.A * (k + 1) ≤ 2 ^ (E.w - 1) := le_trans (Nat.mul_le_mul_left _ (by omega)) hA
      have s2 := den_sto_eq (E := E) (σ := τ1) (a := aHsRs) (i := .r hmI) (v := .r hmT5)
        rfl rfl (ev_r' (by simp [τ1, τ0]) (by omega)) (ev_r' (by simp [τ1]) hRs_lt) hAk
      set τ2 := τ1.setA aHsRs k (RsNat n k)
      have hOff_lt : ∑ r ∈ range k, RsNat n r < 2 ^ E.w := hRs_sum_lt k (by omega)
      have s3 := den_sto_eq (E := E) (σ := τ2) (a := aHsSkOff) (i := .r hmI) (v := .r hmOff)
        rfl rfl (ev_r' (by simp [τ2, τ1, τ0]) (by omega)) (ev_r' (by simp [τ2, τ1, τ0, hOff]) hOff_lt) hAk
      set τ3 := τ2.setA aHsSkOff k (∑ r ∈ range k, RsNat n r)
      have hOff1_lt : ∑ r ∈ range (k + 1), RsNat n r < 2 ^ E.w := hRs_sum_lt (k + 1) hk
      have s4 := den_asg_eq (E := E) (σ := τ3) (x := hmOff) (e := .bin .add (.r hmOff) (.r hmT5)) (by simp [sf])
        (ev_add (ev_r' (by simp [τ3, τ2, τ1, τ0, hOff]) hOff_lt) (ev_r' (by simp [τ3, τ2, τ1]) hRs_lt)
          (by simpa [sum_range_succ] using hOff1_lt)) (by simpa [sum_range_succ] using hOff1_lt)
      set τ4 := τ3.set hmOff (∑ r ∈ range (k + 1), RsNat n r)
      have s4' : den E (.asg hmOff (.bin .add (.r hmOff) (.r hmT5))) τ3 = (.ok τ4, ecost (.bin .add (.r hmOff) (.r hmT5)) + 1) := by
        simpa [τ4, sum_range_succ] using s4
      -- Binomial step: `n.choose (k + 1) = n.choose k * (n - k) / (k + 1)`
      have hch_step : n.choose k * (n - k) / (k + 1) = n.choose (k + 1) := by
        have hid := Nat.choose_succ_right_eq n k
        rw [← hid, Nat.mul_div_cancel _ (Nat.succ_pos k)]
      have hch_mul_lt : n.choose k * (n - k) < 2 ^ E.w := by
        have h1 : n.choose k * (n - k) ≤ 2 ^ n * n := Nat.mul_le_mul hch_le (Nat.sub_le _ _)
        have h2 : n ≤ n ^ 30 := by simpa using Nat.pow_le_pow_right hn (show 1 ≤ 30 by norm_num)
        have h3 : 2 ^ n * n ≤ 2 ^ n * n ^ 30 * 10000 ^ (sMaxR3 n + 1) :=
          (Nat.mul_le_mul_left _ h2).trans (Nat.le_mul_of_pos_right _ h10000_ge)
        have h4 := h1.trans h3; omega
      have rN4 : τ4.reg hsN = n := by
        simp [τ4, τ3, τ2, τ1, τ0, hFr hsN (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
          σ10, σ9, σ8, σ7, σ6, σ5, σ4, σ3, σ2, σ1, rN]
      have eCh : ev E τ4 (.bin .div (.bin .mul (.r hmCh) (.bin .sub (.r hsN) (.r hmI))) (.bin .add (.r hmI) (.k 1))) =
          n.choose (k + 1) := by
        rw [← hch_step]
        exact ev_div (ev_mul (ev_r' (by simp [τ4, τ3, τ2, τ1, τ0, hCh]) hch_lt)
          (ev_sub (ev_r' rN4 hn_lt) (ev_r' (by simp [τ4, τ3, τ2, τ1, τ0]) (by omega)) (by omega) hn_lt) hch_mul_lt)
          (ev_add (ev_r' (by simp [τ4, τ3, τ2, τ1, τ0]) (by omega)) (ev_k h1w) (by omega))
      have hch1_lt : n.choose (k + 1) < 2 ^ E.w := by
        have h1 := Nat.choose_le_two_pow n (k + 1)
        have h2 : 2 ^ n ≤ 2 ^ n * n ^ 30 * 10000 ^ (sMaxR3 n + 1) :=
          (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by omega))).trans (Nat.le_mul_of_pos_right _ h10000_ge)
        have h3 := h1.trans h2; omega
      have s5 := den_asg_eq (E := E) (σ := τ4) (x := hmCh) (by simp [sf]) eCh hch1_lt
      set τ5 := τ4.set hmCh (n.choose (k + 1))
      have hp10_next : 10000 ^ k * 10000 < 2 ^ E.w := by
        rw [← pow_succ]
        have h1 : 10000 ^ (k + 1) ≤ 10000 ^ (sMaxR3 n + 1) := Nat.pow_le_pow_right (by norm_num) hk
        have h2 : 1 ≤ 2 ^ n * n ^ 30 := Nat.mul_pos (by positivity) (Nat.pow_pos (by omega))
        have h3 := h1.trans (Nat.le_mul_of_pos_left _ h2); omega
      have s6 := den_asg_eq (E := E) (σ := τ5) (x := hmP10) (e := .bin .mul (.r hmP10) (.k 10000)) (by simp [sf])
        (ev_mul (ev_r' (by simp [τ5, τ4, τ3, τ2, τ1, τ0, hP10]) hp10_lt) (ev_k h10kw) hp10_next) hp10_next
      set τ6 := τ5.set hmP10 (10000 ^ (k + 1))
      have s6' : den E (.asg hmP10 (.bin .mul (.r hmP10) (.k 10000))) τ5 = (.ok τ6, ecost (.bin .mul (.r hmP10) (.k 10000)) + 1) := by
        convert s6 using 2; simp only [τ6, pow_succ]
      have hp137_next : 137 ^ k * 137 < 2 ^ E.w := by
        rw [← pow_succ]; have : 137 ^ (k + 1) ≤ 137 ^ (sMaxR3 n + 1) := Nat.pow_le_pow_right (by norm_num) hk
        omega
      have s7 := den_asg_eq (E := E) (σ := τ6) (x := hmP137) (e := .bin .mul (.r hmP137) (.k 137)) (by simp [sf])
        (ev_mul (ev_r' (by simp [τ6, τ5, τ4, τ3, τ2, τ1, τ0, hP137]) hp137_lt) (ev_k (by omega)) hp137_next) hp137_next
      set τ7 := τ6.set hmP137 (137 ^ (k + 1))
      have s7' : den E (.asg hmP137 (.bin .mul (.r hmP137) (.k 137))) τ6 = (.ok τ7, ecost (.bin .mul (.r hmP137) (.k 137)) + 1) := by
        convert s7 using 2; simp only [τ7, pow_succ]
      refine ⟨τ7, _, den_seq s1 (den_seq s2 (den_seq s3 (den_seq s4' (den_seq s5 (den_seq s6' s7'))))), ?_,
        by simp [τ7, τ6, τ5], by simp [τ7, τ6], by simp [τ7], by simp [τ7, τ6, τ5, τ4], ?_, ?_, ?_,
        by simp [τ7, τ6, τ5, τ4, τ3, τ2, τ1, τ0, hPos]⟩
      · have hcc10k : cc 10000 ≤ 30 := le_trans (hsCc_lt_pow 14 10000 (by norm_num)) (by norm_num)
        have hcc137 : cc 137 ≤ 20 := le_trans (hsCc_lt_pow 8 137 (by norm_num)) (by norm_num)
        simp only [ecost_bin, ecost_r, ecost_k, cc_one]; omega
      · intro s hs
        by_cases hsk : s = k
        · subst hsk; simp [τ7, τ6, τ5, τ4, τ3, τ2, St.setA_arr]
        · have hp := hArr s (by omega)
          simp [τ7, τ6, τ5, τ4, τ3, τ2, τ1, τ0, St.setA_arr, hsk, hp]
      · intro y h1 h2 h3 h4 h5 h6
        simp [τ7, τ6, τ5, τ4, τ3, τ2, τ1, τ0, h1, h2, h3, h4, h5, h6, hFr y h1 h2 h3 h4 h5 h6]
      · intro a h1 h2; funext j; simp [τ7, τ6, τ5, τ4, τ3, τ2, τ1, τ0, St.setA_arr, h1, h2, congrFun (hOth a h1 h2) j])
  simp only [σ10, St.set_reg, if_true] at hI11
  set τ12 := τ11.set hmI (sMaxR3 n + 1)
  have hTot_lt : ∑ r ∈ range (sMaxR3 n + 1), RsNat n r < 2 ^ E.w := hRs_sum_lt (sMaxR3 n + 1) le_rfl
  have d12 := den_asg_eq (E := E) (σ := τ12) (x := hsSkTot) (e := .r hmOff) (by simp [sf])
    (ev_r' (by simp [τ12, hI11.2.2.2.1]) hTot_lt) hTot_lt
  set τ13 := τ12.set hsSkTot (∑ r ∈ range (sMaxR3 n + 1), RsNat n r)
  have hd : den E hsRsTabC σ = (.ok τ13, _) :=
    den_seq d1 (den_seq d2 (den_seq d3' (den_seq d4' (den_seq d5 (den_seq d6 (den_seq d7
      (den_seq d8 (den_seq d9 (den_seq d10 (den_seq (by simpa [σ10] using d11) d12))))))))))
  refine ⟨τ13, _, hd, ?_,
    fun s hs => by simpa [τ13, τ12] using hI11.2.2.2.2.1 s (by omega),
    by simp [τ13], fun y hy => den_frame hsRsTabC σ _ (by rw [hd]) y hy,
    fun a h1 h2 => by simpa [τ13, τ12] using hI11.2.2.2.2.2.2.1 a h1 h2,
    by simpa [τ13, τ12] using hI11.2.2.2.2.2.2.2⟩
  · simp only [σ10, St.set_reg, if_true] at hc11
    simp only [ecost_bin, ecost_r, ecost_k, cc_zero, cc_one]; omega

end

/-! ## 5. `hsGeomSumC` (`geomSumF F F P L a`) -/

/-- Compute `(hmR1, hmR2) := zenc E.w (geomSumF F F hmP hmL hmA)` using `expC 9 10` & `sdivC`. -/
def hsGeomSumC : Cm :=
  .ite (.r hmL) (.k 1)
    (.seq (.asg hmR1 (.k 0)) (.asg hmR2 (.k 0)))
    (.seq (.asg hmT1 (.bin .rem (.r hmA) (.r hmP)))
      (.ite (.r hmT1) (.k 1)
        (.seq (.asg hmR1 (.bin .mul (.r hmL) (.r fQ))) (.asg hmR2 (.k 0)))
        (.seq (.asg hmT2 (.bin .mul (.k 2) (.r hmP)))
        (.seq (.asg ey (.bin .div (.bin .mul (.r hmT1) (.r fQ)) (.r hmT2)))
        (.seq (expC 9 10)
        (.seq (.asg hmT3 (.r ez2))
        (.seq (.asg ey (.bin .div (.bin .mul (.bin .rem (.bin .mul (.r hmL) (.r hmT1)) (.r hmT2)) (.r fQ)) (.r hmT2)))
        (.seq (expC 9 10)
        (.seq (.asg hmT4 (.r ez2))
        (.seq (.asg ey (.bin .div (.bin .mul (.bin .rem (.bin .mul (.bin .sub (.r hmL) (.k 1)) (.r hmT1)) (.r hmT2)) (.r fQ)) (.r hmT2)))
        (.seq (expC 9 10)
        (.seq (.asg hmT5 (.r ez1))
        (.seq (.asg hmT6 (.r ez2))
        (.seq (.asg hmT7 (.bin .mul (.r hmT4) (.r fQ)))
        (.seq (sdivC hmT8 hmT7 hmT3 fH)
        (.seq (.asg hmT7 (.bin .mul (.r hmT5) (.r hmT8)))
        (.seq (sdivC hmR1 hmT7 fQ fH)
        (.seq (.asg hmT7 (.bin .mul (.r hmT6) (.r hmT8)))
              (sdivC hmR2 hmT7 fQ fH)))))))))))))))))))

theorem hsGeomSumC_wfB : wfcB 2300 hsGeomSumC = true := by decide +kernel

section
variable (E : Env)

set_option maxHeartbeats 400000 in
theorem hsGeomSumC_den (σ : St) (F P L a : ℕ) (hx : FixH E σ F F) (hT : TabP E 9 10 F F σ)
    (hAF : E.A * (F + 2) ≤ 2 ^ (E.w - 1))
    (rP : σ.reg hmP = P) (rL : σ.reg hmL = L) (rA : σ.reg hmA = a)
    (hP : 0 < P) (h2PF : 2 * P * 2 ^ F < 2 ^ E.w) (hLP : L * P < 2 ^ E.w) (hLFw : L * 2 ^ F < 2 ^ E.w)
    (hAw : a < 2 ^ E.w) (hQ2 : 2 ^ F < 2 ^ (E.w - 2)) (hF2 : 2 ^ (2 * F + 4) < 2 ^ (E.w - 2))
    (hDen : L ≠ 0 → a % P ≠ 0 → 0 < (eeF F F (2 * P) (a % P)).2 ∧
      |((eeF F F (2 * P) ((L * (a % P)) % (2 * P))).2 * (2 ^ F : ℤ)) / (eeF F F (2 * P) (a % P)).2| * 2 ^ (F + 1) <
        2 ^ (E.w - 2)) :
    ∃ τ c, den E hsGeomSumC σ = (.ok τ, c) ∧ c ≤ 320 * F + 200 ∧
      τ.reg hmR1 = zenc E.w (geomSumF F F P L a).1 ∧
      τ.reg hmR2 = zenc E.w (geomSumF F F P L a).2 ∧
      (∀ y, y ∉ wr hsGeomSumC → τ.reg y = σ.reg y) ∧ τ.arr = σ.arr ∧ τ.pos = σ.pos := by
  have hw := hx.hw
  have hF8 := hx.hF
  have h1w : 1 < 2 ^ E.w := Nat.one_lt_two_pow (by omega)
  have h2w : 2 < 2 ^ E.w := lt_of_lt_of_le (by norm_num : 2 < 2 ^ 2) (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hQlt : 2 ^ F < 2 ^ E.w := Nat.pow_lt_pow_right (by norm_num) (by omega)
  have hLw : L < 2 ^ E.w := by nlinarith
  have hPw : P < 2 ^ E.w := by nlinarith [Nat.one_le_two_pow (n := F)]
  have h2Pw : 2 * P < 2 ^ E.w := by nlinarith [Nat.one_le_two_pow (n := F)]
  have hKeep : ∀ v ∈ [fF, fQ, fH, fL, hmP, hmL, hmA, hmT1, hmT2, hmT3, hmT4, hmT5, hmT6],
      v ∉ wr (expC 9 10) := by simp [wr, expC, expB, cmulC, sdivC]
  by_cases hL0 : L = 0
  · subst hL0
    have d1 := den_asg_eq (E := E) (σ := σ) (x := hmR1) (e := .k 0) (by simp [sf]) (ev_k (by omega)) (by omega)
    have d2 := den_asg_eq (E := E) (σ := σ.set hmR1 0) (x := hmR2) (e := .k 0) (by simp [sf]) (ev_k (by omega)) (by omega)
    have hd : den E hsGeomSumC σ = (.ok ((σ.set hmR1 0).set hmR2 0),
        ecost (.r hmL) + ecost (.k 1) + 1 + (ecost (.k 0) + 1 + (ecost (.k 0) + 1))) := by
      rw [hsGeomSumC, den_ite_lt (by simp [sf]) (by simp [sf]) (ev_r' rL hLw) (ev_k h1w) (by omega), den_seq d1 d2]
    refine ⟨_, _, hd, by simp [ecost_r, ecost_k, cc_zero, cc_one],
      by simp [geomSumF, zenc], by simp [geomSumF, zenc],
      fun y hy => den_frame hsGeomSumC σ _ (by rw [hd]) y hy, rfl, rfl⟩
  · have hL1 : ¬ L < 1 := by omega
    set r := a % P
    have hrP : r < P := Nat.mod_lt a hP
    have d1 := den_asg_eq (E := E) (σ := σ) (x := hmT1) (e := .bin .rem (.r hmA) (.r hmP)) (by simp [sf])
      (ev_rem (ev_r' rA hAw) (ev_r' rP hPw)) (by omega)
    set σ1 := σ.set hmT1 r
    by_cases hr0 : r = 0
    · have d2 := den_asg_eq (E := E) (σ := σ1) (x := hmR1) (e := .bin .mul (.r hmL) (.r fQ)) (by simp [sf])
        (ev_mul (ev_r' (by simp [σ1, rL]) hLw) (ev_r' (by simp [σ1, hx.rQ]) hQlt) hLFw) hLFw
      have d3 := den_asg_eq (E := E) (σ := σ1.set hmR1 (L * 2 ^ F)) (x := hmR2) (e := .k 0) (by simp [sf]) (ev_k (by omega)) (by omega)
      have hd : den E hsGeomSumC σ = (.ok ((σ1.set hmR1 (L * 2 ^ F)).set hmR2 0),
          ecost (.r hmL) + ecost (.k 1) + 2 + (ecost (.bin .rem (.r hmA) (.r hmP)) + 1 +
            (ecost (.r hmT1) + ecost (.k 1) + 1 + (ecost (.bin .mul (.r hmL) (.r fQ)) + 1 + (ecost (.k 0) + 1))))) := by
        rw [hsGeomSumC, den_ite_ge (by simp [sf]) (by simp [sf]) (ev_r' rL hLw) (ev_k h1w) hL1,
          den_seq_ok d1, den_ite_lt (by simp [sf]) (by simp [sf]) (ev_r' (show σ1.reg hmT1 = r by simp [σ1]) (by omega)) (ev_k h1w) (by omega),
          den_seq d2 d3]
      refine ⟨_, _, hd, by simp [ecost_bin, ecost_r, ecost_k, cc_zero, cc_one], ?_, ?_,
        fun y hy => den_frame hsGeomSumC σ _ (by rw [hd]) y hy, rfl, rfl⟩
      · simp only [geomSumF, hL0, ↓reduceIte, r, hr0, St.set_reg, show hmR1 ≠ hmR2 from by decide, ite_false]
        have : ((L : ℤ) * 2 ^ F) = (((L * 2 ^ F : ℕ) : ℤ)) := by push_cast; rfl
        rw [this, zenc_natCast E.w _ hLFw]
      · simp [geomSumF, hL0, r, hr0, zenc]
    · -- General case: `L ≠ 0`, `r ≠ 0`
      obtain ⟨hden_pos, hrat_bd⟩ := hDen hL0 hr0
      have d2 := den_asg_eq (E := E) (σ := σ1) (x := hmT2) (e := .bin .mul (.k 2) (.r hmP)) (by simp [sf])
        (ev_mul (ev_k h2w) (ev_r' (by simp [σ1, rP]) hPw) h2Pw) h2Pw
      set σ2 := σ1.set hmT2 (2 * P)
      -- Call 1: `den = (eeF F F (2 * P) r).2`
      have harg1 : r * 2 ^ F < 2 ^ E.w := by
        have : r * 2 ^ F ≤ 2 * P * 2 ^ F := Nat.mul_le_mul_right _ (by omega)
        omega
      have d3 := den_asg_eq (E := E) (σ := σ2) (x := ey) (e := .bin .div (.bin .mul (.r hmT1) (.r fQ)) (.r hmT2)) (by simp [sf])
        (ev_div (ev_mul (ev_r' (by simp [σ2, σ1]) (by omega)) (ev_r' (by simp [σ2, σ1, hx.rQ]) hQlt) harg1)
          (ev_r' (by simp [σ2]) h2Pw)) (lt_of_le_of_lt (Nat.div_le_self _ _) harg1)
      set σ3 := σ2.set ey (r * 2 ^ F / (2 * P))
      have hx3 : FixH E σ3 F F := hx.of (by simp [σ3, σ2, σ1]) (by simp [σ3, σ2, σ1]) (by simp [σ3, σ2, σ1]) (by simp [σ3, σ2, σ1])
      obtain ⟨σ4, c4, d4, hc4, _, h42, hFr4, hArr4, hPos4⟩ :=
        expC_den E σ3 9 10 F F (r * 2 ^ F / (2 * P)) hx3 (hT.of_arr (by simp [σ3, σ2, σ1])) hAF (by simp [σ3]) (lt_of_le_of_lt (Nat.div_le_self _ _) harg1)
      have f4 : ∀ v ∈ [fF, fQ, fH, fL, hmP, hmL, hmA, hmT1, hmT2, hmT3, hmT4, hmT5, hmT6], σ4.reg v = σ3.reg v :=
        fun v hv => hFr4 v (hKeep v hv)
      have hden_bd := (expA_bd F hF8 F (r * 2 ^ F / (2 * P)) hx.hL).2
      have hden_nat : zenc E.w (eeF F F (2 * P) r).2 = (eeF F F (2 * P) r).2.toNat := by
        unfold eeF
        have hlt : (expA F F (r * 2 ^ F / (2 * P))).2 < 2 ^ E.w := by
          have : (2 : ℤ) ^ (F + 1) < (2 : ℤ) ^ E.w := pow_lt_pow_right₀ (by norm_num) (by omega)
          rw [abs_le] at hden_bd; linarith
        have h1 := zenc_of_nonneg E.w (expA F F (r * 2 ^ F / (2 * P))).2 hden_pos.le hlt
        omega
      have d5 := den_asg_eq (E := E) (σ := σ4) (x := hmT3) (e := .r ez2) (by simp [sf]) (ev_zr h42) (zenc_lt _ _)
      set σ5 := σ4.set hmT3 (zenc E.w (eeF F F (2 * P) r).2)
      -- Call 2: `num = (eeF F F (2 * P) ((L * r) % (2 * P))).2`
      have hLr_lt : L * r < 2 ^ E.w := lt_of_le_of_lt (Nat.mul_le_mul_left L hrP.le) hLP
      have harg2 : (L * r) % (2 * P) * 2 ^ F < 2 ^ E.w :=
        lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right (Nat.mod_lt _ (by omega)) (by positivity)) h2PF.le
      have e6 : ev E σ5 (.bin .div (.bin .mul (.bin .rem (.bin .mul (.r hmL) (.r hmT1)) (.r hmT2)) (.r fQ)) (.r hmT2)) =
          (L * r) % (2 * P) * 2 ^ F / (2 * P) := by
        refine ev_div (ev_mul (ev_rem (ev_mul (ev_r' (by simp [σ5, f4 hmL (by simp), σ3, σ2, σ1, rL]) hLw)
          (ev_r' (by simp [σ5, f4 hmT1 (by simp), σ3, σ2, σ1]) (by omega)) hLr_lt)
          (ev_r' (by simp [σ5, f4 hmT2 (by simp), σ3, σ2]) h2Pw))
          (ev_r' (by simp [σ5, f4 fQ (by simp), σ3, σ2, σ1, hx.rQ]) hQlt) harg2)
          (ev_r' (by simp [σ5, f4 hmT2 (by simp), σ3, σ2]) h2Pw)
      have d6 := den_asg_eq (E := E) (σ := σ5) (x := ey) (by simp [sf]) e6 (lt_of_le_of_lt (Nat.div_le_self _ _) harg2)
      set σ6 := σ5.set ey ((L * r) % (2 * P) * 2 ^ F / (2 * P))
      have hx6 : FixH E σ6 F F := hx3.of (by simp [σ6, σ5, f4 fF (by simp)]) (by simp [σ6, σ5, f4 fQ (by simp)])
        (by simp [σ6, σ5, f4 fH (by simp)]) (by simp [σ6, σ5, f4 fL (by simp)])
      obtain ⟨σ7, c7, d7, hc7, _, h72, hFr7, hArr7, hPos7⟩ :=
        expC_den E σ6 9 10 F F ((L * r) % (2 * P) * 2 ^ F / (2 * P)) hx6
          (hT.of_arr (by simp [σ6, σ5, hArr4, σ3, σ2, σ1])) hAF (by simp [σ6]) (lt_of_le_of_lt (Nat.div_le_self _ _) harg2)
      have f7 : ∀ v ∈ [fF, fQ, fH, fL, hmP, hmL, hmA, hmT1, hmT2, hmT3, hmT4, hmT5, hmT6], σ7.reg v = σ6.reg v :=
        fun v hv => hFr7 v (hKeep v hv)
      have d8 := den_asg_eq (E := E) (σ := σ7) (x := hmT4) (e := .r ez2) (by simp [sf]) (ev_zr h72) (zenc_lt _ _)
      set σ8 := σ7.set hmT4 (zenc E.w (eeF F F (2 * P) ((L * r) % (2 * P))).2)
      -- Call 3: `ph = eeF F F (2 * P) (((L - 1) * r) % (2 * P))`
      have hLm1r_lt : (L - 1) * r < 2 ^ E.w := lt_of_le_of_lt (Nat.mul_le_mul_right r (Nat.sub_le L 1)) hLr_lt
      have harg3 : ((L - 1) * r) % (2 * P) * 2 ^ F < 2 ^ E.w :=
        lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right (Nat.mod_lt _ (by omega)) (by positivity)) h2PF.le
      have e9 : ev E σ8 (.bin .div (.bin .mul (.bin .rem (.bin .mul (.bin .sub (.r hmL) (.k 1)) (.r hmT1)) (.r hmT2)) (.r fQ)) (.r hmT2)) =
          ((L - 1) * r) % (2 * P) * 2 ^ F / (2 * P) := by
        refine ev_div (ev_mul (ev_rem (ev_mul (ev_sub (ev_r' (by simp [σ8, f7 hmL (by simp), σ6, σ5, f4 hmL (by simp), σ3, σ2, σ1, rL]) hLw)
          (ev_k h1w) (by omega) hLw)
          (ev_r' (by simp [σ8, f7 hmT1 (by simp), σ6, σ5, f4 hmT1 (by simp), σ3, σ2, σ1]) (by omega)) hLm1r_lt)
          (ev_r' (by simp [σ8, f7 hmT2 (by simp), σ6, σ5, f4 hmT2 (by simp), σ3, σ2]) h2Pw))
          (ev_r' (by simp [σ8, f7 fQ (by simp), σ6, σ5, f4 fQ (by simp), σ3, σ2, σ1, hx.rQ]) hQlt) harg3)
          (ev_r' (by simp [σ8, f7 hmT2 (by simp), σ6, σ5, f4 hmT2 (by simp), σ3, σ2]) h2Pw)
      have d9 := den_asg_eq (E := E) (σ := σ8) (x := ey) (by simp [sf]) e9 (lt_of_le_of_lt (Nat.div_le_self _ _) harg3)
      set σ9 := σ8.set ey (((L - 1) * r) % (2 * P) * 2 ^ F / (2 * P))
      have hx9 : FixH E σ9 F F := hx6.of (by simp [σ9, σ8, f7 fF (by simp)]) (by simp [σ9, σ8, f7 fQ (by simp)])
        (by simp [σ9, σ8, f7 fH (by simp)]) (by simp [σ9, σ8, f7 fL (by simp)])
      obtain ⟨σ10, c10, d10, hc10, h101, h102, hFr10, hArr10, hPos10⟩ :=
        expC_den E σ9 9 10 F F (((L - 1) * r) % (2 * P) * 2 ^ F / (2 * P)) hx9
          (hT.of_arr (by simp [σ9, σ8, hArr7, σ6, σ5, hArr4, σ3, σ2, σ1])) hAF (by simp [σ9]) (lt_of_le_of_lt (Nat.div_le_self _ _) harg3)
      have f10 : ∀ v ∈ [fF, fQ, fH, fL, hmP, hmL, hmA, hmT1, hmT2, hmT3, hmT4, hmT5, hmT6], σ10.reg v = σ9.reg v :=
        fun v hv => hFr10 v (hKeep v hv)
      have d11 := den_asg_eq (E := E) (σ := σ10) (x := hmT5) (e := .r ez1) (by simp [sf]) (ev_zr h101) (zenc_lt _ _)
      set σ11 := σ10.set hmT5 (zenc E.w (eeF F F (2 * P) (((L - 1) * r) % (2 * P))).1)
      have d12 := den_asg_eq (E := E) (σ := σ11) (x := hmT6) (e := .r ez2) (by simp [sf])
        (ev_zr (z := (eeF F F (2 * P) (((L - 1) * r) % (2 * P))).2) (by simp [σ11, h102, eeF])) (zenc_lt _ _)
      set σ12 := σ11.set hmT6 (zenc E.w (eeF F F (2 * P) (((L - 1) * r) % (2 * P))).2)
      -- `rat = (num * 2^F) / den`, `hmR1 = (ph.1 * rat) / 2^F`, `hmR2 = (ph.2 * rat) / 2^F`
      set denZ := (eeF F F (2 * P) r).2
      set numZ := (eeF F F (2 * P) ((L * r) % (2 * P))).2
      set phZ := eeF F F (2 * P) (((L - 1) * r) % (2 * P))
      set ratZ := (numZ * (2 ^ F : ℤ)) / denZ
      have eQ12 : ev E σ12 (.r fQ) = zenc E.w (2 ^ F : ℤ) := by
        rw [ev_r' (by simp [σ12, σ11, f10 fQ (by simp), σ9, σ8, f7 fQ (by simp), σ6, σ5, f4 fQ (by simp), σ3, σ2, σ1, hx.rQ]) hQlt]
        exact_mod_cast (zenc_natCast E.w (2 ^ F) hQlt).symm
      have e13 : ev E σ12 (.bin .mul (.r hmT4) (.r fQ)) = zenc E.w (numZ * 2 ^ F) :=
        ev_zmul (ev_zr (z := numZ) (by simp [σ12, σ11, f10 hmT4 (by simp), σ9, σ8, numZ])) eQ12
      have d13 := den_asg_eq (E := E) (σ := σ12) (x := hmT7) (by simp [sf]) e13 (zenc_lt _ _)
      set σ13 := σ12.set hmT7 (zenc E.w (numZ * 2 ^ F))
      have hnum_bd := (expA_bd F hF8 F ((L * r) % (2 * P) * 2 ^ F / (2 * P)) hx.hL).2
      have hnumF_bd : |numZ * 2 ^ F| < 2 ^ (E.w - 2) := by
        have h1 : |numZ * (2 ^ F : ℤ)| ≤ 2 ^ (F + 1) * 2 ^ F := by
          rw [abs_mul, abs_of_pos (by positivity : (0 : ℤ) < 2 ^ F)]
          exact mul_le_mul_of_nonneg_right hnum_bd (by positivity)
        have h2 : (2 : ℤ) ^ (F + 1) * 2 ^ F ≤ 2 ^ (2 * F + 4) := by
          rw [← pow_add]; exact pow_le_pow_right₀ (by norm_num) (by omega)
        have h3 : (2 : ℤ) ^ (2 * F + 4) < 2 ^ (E.w - 2) := by exact_mod_cast hF2
        linarith
      have hden_cast : ((denZ.toNat : ℕ) : ℤ) = denZ := Int.toNat_of_nonneg hden_pos.le
      have hden_lt_w2 : denZ.toNat < 2 ^ (E.w - 2) := by
        have h1 : denZ ≤ 2 ^ (F + 1) := (abs_le.mp hden_bd).2
        have h2 : (2 : ℤ) ^ (F + 1) < 2 ^ (E.w - 2) := pow_lt_pow_right₀ (by norm_num) (by omega)
        exact_mod_cast (show ((denZ.toNat : ℕ) : ℤ) < (2 : ℤ) ^ (E.w - 2) by linarith)
      obtain ⟨c14, d14, hc14⟩ := sdivC_den E (by omega) hmT8 hmT7 hmT3 fH σ13 (numZ * 2 ^ F) denZ.toNat
        (by simp [σ13]) (by simp [σ13, σ12, σ11, f10 hmT3 (by simp), σ9, σ8, f7 hmT3 (by simp), σ6, σ5, hden_nat, denZ])
        (by omega) hden_lt_w2
        (by simp [σ13, σ12, σ11, f10 fH (by simp), σ9, σ8, f7 fH (by simp), σ6, σ5, f4 fH (by simp), σ3, σ2, σ1, hx.rH])
        (by rw [abs_lt] at hnumF_bd; linarith) (by rw [abs_lt] at hnumF_bd; linarith)
      rw [hden_cast] at d14
      set σ14 := σ13.set hmT8 (zenc E.w ratZ)
      have hph_bd := expA_bd F hF8 F (((L - 1) * r) % (2 * P) * 2 ^ F / (2 * P)) hx.hL
      have hpr1_bd : |phZ.1 * ratZ| < 2 ^ (E.w - 2) := by
        rw [abs_mul]; exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right hph_bd.1 (abs_nonneg _)) (by linarith [hrat_bd])
      have hpr2_bd : |phZ.2 * ratZ| < 2 ^ (E.w - 2) := by
        rw [abs_mul]; exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right hph_bd.2 (abs_nonneg _)) (by linarith [hrat_bd])
      have d15 := den_asg_eq (E := E) (σ := σ14) (x := hmT7) (e := .bin .mul (.r hmT5) (.r hmT8)) (by simp [sf])
        (ev_zmul (ev_zr (z := phZ.1) (by simp [σ14, σ13, σ12, σ11, phZ])) (ev_zr (z := ratZ) (by simp [σ14]))) (zenc_lt _ _)
      set σ15 := σ14.set hmT7 (zenc E.w (phZ.1 * ratZ))
      obtain ⟨c16, d16, hc16⟩ := sdivC_den E (by omega) hmR1 hmT7 fQ fH σ15 (phZ.1 * ratZ) (2 ^ F)
        (by simp [σ15]) (by simp [σ15, σ14, σ13, σ12, σ11, f10 fQ (by simp), σ9, σ8, f7 fQ (by simp), σ6, σ5, f4 fQ (by simp), σ3, σ2, σ1, hx.rQ])
        (by positivity) hQ2 (by simp [σ15, σ14, σ13, σ12, σ11, f10 fH (by simp), σ9, σ8, f7 fH (by simp), σ6, σ5, f4 fH (by simp), σ3, σ2, σ1, hx.rH])
        (by rw [abs_lt] at hpr1_bd; linarith) (by rw [abs_lt] at hpr1_bd; linarith)
      set σ16 := σ15.set hmR1 (zenc E.w ((phZ.1 * ratZ) / (2 ^ F : ℤ)))
      have d17 := den_asg_eq (E := E) (σ := σ16) (x := hmT7) (e := .bin .mul (.r hmT6) (.r hmT8)) (by simp [sf])
        (ev_zmul (ev_zr (z := phZ.2) (by simp [σ16, σ15, σ14, σ13, σ12, phZ])) (ev_zr (z := ratZ) (by simp [σ16, σ15, σ14]))) (zenc_lt _ _)
      set σ17 := σ16.set hmT7 (zenc E.w (phZ.2 * ratZ))
      obtain ⟨c18, d18, hc18⟩ := sdivC_den E (by omega) hmR2 hmT7 fQ fH σ17 (phZ.2 * ratZ) (2 ^ F)
        (by simp [σ17]) (by simp [σ17, σ16, σ15, σ14, σ13, σ12, σ11, f10 fQ (by simp), σ9, σ8, f7 fQ (by simp), σ6, σ5, f4 fQ (by simp), σ3, σ2, σ1, hx.rQ])
        (by positivity) hQ2 (by simp [σ17, σ16, σ15, σ14, σ13, σ12, σ11, f10 fH (by simp), σ9, σ8, f7 fH (by simp), σ6, σ5, f4 fH (by simp), σ3, σ2, σ1, hx.rH])
        (by rw [abs_lt] at hpr2_bd; linarith) (by rw [abs_lt] at hpr2_bd; linarith)
      set σ18 := σ17.set hmR2 (zenc E.w ((phZ.2 * ratZ) / (2 ^ F : ℤ)))
      have hd_tail := den_seq d2 (den_seq d3 (den_seq d4 (den_seq d5 (den_seq d6 (den_seq d7
        (den_seq d8 (den_seq d9 (den_seq d10 (den_seq d11 (den_seq d12 (den_seq d13
          (den_seq d14 (den_seq d15 (den_seq (by simpa [σ16] using d16)
            (den_seq d17 (by simpa [σ18] using d18))))))))))))))))
      let tailC : Cm :=
        .seq (.asg hmT2 (.bin .mul (.k 2) (.r hmP)))
        (.seq (.asg ey (.bin .div (.bin .mul (.r hmT1) (.r fQ)) (.r hmT2)))
        (.seq (expC 9 10)
        (.seq (.asg hmT3 (.r ez2))
        (.seq (.asg ey (.bin .div (.bin .mul (.bin .rem (.bin .mul (.r hmL) (.r hmT1)) (.r hmT2)) (.r fQ)) (.r hmT2)))
        (.seq (expC 9 10)
        (.seq (.asg hmT4 (.r ez2))
        (.seq (.asg ey (.bin .div (.bin .mul (.bin .rem (.bin .mul (.bin .sub (.r hmL) (.k 1)) (.r hmT1)) (.r hmT2)) (.r fQ)) (.r hmT2)))
        (.seq (expC 9 10)
        (.seq (.asg hmT5 (.r ez1))
        (.seq (.asg hmT6 (.r ez2))
        (.seq (.asg hmT7 (.bin .mul (.r hmT4) (.r fQ)))
        (.seq (sdivC hmT8 hmT7 hmT3 fH)
        (.seq (.asg hmT7 (.bin .mul (.r hmT5) (.r hmT8)))
        (.seq (sdivC hmR1 hmT7 fQ fH)
        (.seq (.asg hmT7 (.bin .mul (.r hmT6) (.r hmT8)))
              (sdivC hmR2 hmT7 fQ fH))))))))))))))))
      obtain ⟨cT, hTtail, hcT⟩ : ∃ cT, den E tailC σ1 = (.ok σ18, cT) ∧ cT ≤ 320 * F + 170 :=
        ⟨_, hd_tail, by simp only [ecost_bin, ecost_r, ecost_k, cc_one, cc_two]; nlinarith only [hc4, hc7, hc10, hc14, hc16, hc18]⟩
      have hite2 : den E (.ite (.r hmT1) (.k 1)
          (.seq (.asg hmR1 (.bin .mul (.r hmL) (.r fQ))) (.asg hmR2 (.k 0))) tailC) σ1 =
          (.ok σ18, ecost (.r hmT1) + ecost (.k 1) + 2 + cT) := by
        rw [den_ite_ge (by simp [sf]) (by simp [sf]) (ev_r' (show σ1.reg hmT1 = r by simp [σ1]) (by omega)) (ev_k h1w) (by omega), hTtail]
      have hd_seq := den_seq d1 hite2
      have hd : den E hsGeomSumC σ = (.ok σ18,
          ecost (.r hmL) + ecost (.k 1) + 2 + (ecost (.bin .rem (.r hmA) (.r hmP)) + 1 + (ecost (.r hmT1) + ecost (.k 1) + 2 + cT))) := by
        rw [hsGeomSumC, den_ite_ge (by simp [sf]) (by simp [sf]) (ev_r' rL hLw) (ev_k h1w) hL1, hd_seq]
      refine ⟨σ18, _, hd, ?_, ?_, ?_,
        fun y hy => den_frame hsGeomSumC σ _ (by rw [hd]) y hy,
        by simp only [σ18, σ17, σ16, σ15, σ14, σ13, σ12, σ11, St.set_arr, hArr10, σ9, σ8, hArr7, σ6, σ5, hArr4, σ3, σ2, σ1],
        by simp only [σ18, σ17, σ16, σ15, σ14, σ13, σ12, σ11, St.set_pos, hPos10, σ9, σ8, hPos7, σ6, σ5, hPos4, σ3, σ2, σ1]⟩
      · simp only [ecost_bin, ecost_r, ecost_k, cc_one]; nlinarith only [hcT]
      · simp only [σ18, σ17, σ16, St.set_reg, show hmR1 ≠ hmR2 from by decide, show hmR1 ≠ hmT7 from by decide,
          ite_false, ite_true, ↓reduceIte, geomSumF, hL0, r, hr0, phZ, ratZ, numZ, denZ]
      · simp only [σ18, St.set_reg, ite_true, ↓reduceIte, geomSumF, hL0, r, hr0, phZ, ratZ, numZ, denZ]

end

/-! ## 6. `hsFNormC`, `hsClassIdxC`, and `hsJcQC` -/

/-- Compute `hmOut := zenc E.w (fNormF n F F P wt hmK φ)` using `arr 2` (`wt % P`),
`arr 3` (`aHsPhi`), `aHsWJ`, `expC 9 10`, and `sdivC`. -/
def hsFNormC : Cm :=
  .seq (.asg hmOut (.r fQ))
  (.seq (.asg hmT8 (.bin .add (.r hsEpsD) (.k 1)))
  (.seq (.asg hsTwo (.k 2))
    (.rep hmI hsN
      (.seq (.asg hmT1 (.bin .rem (.bin .mul (.r hmK) (.ld 2 (.r hmI))) (.r hsP)))
      (.seq (.asg hmAng (.bin .add
              (.bin .mul (.bin .rem (.ld aHsPhi (.r hmI)) (.r hsQmod)) (.r hsQShift))
              (.bin .div (.bin .mul (.r hmT1) (.r fQ)) (.r hsP))))
      (.seq (.asg hmS (.k 0))
      (.seq (.rep hmJ hsN
              (.seq (.asg ey (.bin .rem (.bin .mul (.bin .add (.r hmJ) (.k 1)) (.r hmAng)) (.r fQ)))
              (.seq (expC 9 10)
              (.seq (.asg hmT2 (.bin .mul (.ld aHsWJ (.bin .add (.r hmJ) (.k 1))) (.r ez1)))
              (.seq (sdivC hmT3 hmT2 fQ fH)
                    (.ite (.bin .rem (.r hmJ) (.k 2)) (.k 1)
                      (.asg hmS (.bin .add (.r hmS) (.r hmT3)))
                      (.asg hmS (.bin .sub (.r hmS) (.r hmT3)))))))))
      (.seq (.asg hmT4 (.bin .mul (.bin .mul (.k 2) (.r hsEpsD)) (.r hmS)))
      (.seq (sdivC hmT5 hmT4 hmT8 fH)
      (.seq (.asg hmT6 (.bin .add (.r fQ) (.r hmT5)))
      (.seq (sdivC hmT5 hmT6 hsTwo fH)
      (.seq (.asg hmT7 (.bin .mul (.r hmOut) (.r hmT5)))
            (sdivC hmOut hmT7 fQ fH)))))))))))))

theorem hsFNormC_wfB : wfcB 2300 hsFNormC = true := by decide +kernel

/-- Compute `hmCls := classIdx hsDCls hsZpow (hmOut, 0)` in `O(F)` steps. -/
def hsClassIdxC : Cm :=
  .seq (hsZabsC hmT1 hmOut)
  (.seq (.asg hmT2 (.bin .div (.bin .mul (.r hmT1) (.r hmT1)) (.r hsZpow)))
  (.seq (.asg hmLim (.bin .mul (.k 2) (.r hsF)))
  (.seq (hsLog2C hmT2 hmCls hmI hmLim)
        (.ite (.r hsDCls) (.r hmCls) (.asg hmCls (.r hsDCls)) .skip))))

theorem hsClassIdxC_wfB : wfcB 2300 hsClassIdxC = true := by decide +kernel

/-- Compute `(hmR1, hmR2) := zenc E.w (jcQ F F P (Qmod n) t hmK φ wt)` using `arr 2` (`wt % P`),
`arr 3` (`aHsPhi`), `expC 9 10`, `hlfC`, and `cmulC`. -/
def hsJcQC : Cm :=
  .seq (.asg j2 (.k 2))
  (.seq (.asg hmT1 (.bin .rem (.bin .sub (.r hsP) (.bin .rem (.bin .mul (.r hmK) (.r hsTgt)) (.r hsP))) (.r hsP)))
  (.seq (.asg ey (.bin .div (.bin .mul (.r hmT1) (.r fQ)) (.r hsP)))
  (.seq (expC 9 10)
  (.seq (.asg hmR1 (.r ez1))
  (.seq (.asg hmR2 (.r ez2))
    (.rep hmI hsN
      (.seq (.asg hmT2 (.bin .rem (.bin .mul (.r hmK) (.ld 2 (.r hmI))) (.r hsP)))
      (.seq (.asg hmAng (.bin .add
              (.bin .mul (.bin .rem (.ld aHsPhi (.r hmI)) (.r hsQmod)) (.r hsQShift))
              (.bin .div (.bin .mul (.r hmT2) (.r fQ)) (.r hsP))))
      (.seq (.asg ey (.bin .rem (.r hmAng) (.r fQ)))
      (.seq (expC 9 10)
      (.seq hlfC
            (cmulC hmR1 hmR2 ez1 ez2 hmM1 hmM2))))))))))))

theorem hsJcQC_wfB : wfcB 2300 hsJcQC = true := by decide +kernel

section
variable (E : Env)

/-- Helper: `fNormF` fold prefix bound when `|cCoordF / 2^F| ≤ 1 + 1 / (4 * n)` and `8 * n ≤ 2 ^ F`. -/
private lemma fNormF_prefix_bd {n F L P : ℕ} (hn : 1 ≤ n) (h8n : 8 * n ≤ 2 ^ F)
    (w : Fin n → ℕ) (k : ℕ) (φ : Fin n → ZMod (Qmod n))
    (hC : ∀ i : Fin n, |((cCoordF n F L P w k φ i : ℝ) / 2 ^ F)| ≤ 1 + 1 / (4 * (n : ℝ))) :
    ∀ (l : List (Fin n)), l.length ≤ n →
      |(l.foldl (fun acc i => (acc * (((2 ^ F : ℤ) + cCoordF n F L P w k φ i) / 2)) / (2 ^ F : ℤ))
        (2 ^ F : ℤ))| ≤ 2 ^ (F + 2) := by
  let step : ℤ → Fin n → ℤ := fun acc i =>
    (acc * (((2 ^ F : ℤ) + cCoordF n F L P w k φ i) / 2)) / (2 ^ F : ℤ)
  have h2F : (0 : ℝ) < 2 ^ F := by positivity
  have h2Fz : (0 : ℤ) < 2 ^ F := by positivity
  have hnR : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have h8nR : 8 * (n : ℝ) ≤ 2 ^ F := by exact_mod_cast h8n
  have hinv_le : (1 : ℝ) / 2 ^ F ≤ 1 / (8 * (n : ℝ)) :=
    one_div_le_one_div_of_le (by positivity) h8nR
  have hbase_ge1 : (1 : ℝ) ≤ 1 + 1 / (2 * (n : ℝ)) := by
    have : (0 : ℝ) < 1 / (2 * (n : ℝ)) := by positivity
    linarith
  have hgen : ∀ (l : List (Fin n)),
      |((l.foldl step (2 ^ F : ℤ) : ℤ) : ℝ)| / 2 ^ F ≤ (1 + 1 / (2 * (n : ℝ))) ^ l.length := by
    intro l; induction l using List.reverseRecOn with
    | nil => simp [abs_of_pos h2F, div_self h2F.ne']
    | append_singleton l i ih =>
      rw [List.foldl_append, List.foldl_cons, List.foldl_nil, List.length_append, List.length_singleton, pow_succ]
      set acc : ℤ := l.foldl step (2 ^ F : ℤ)
      set fi : ℤ := ((2 ^ F : ℤ) + cCoordF n F L P w k φ i) / 2
      have hfi_le : |(fi : ℝ)| / 2 ^ F ≤ 1 + 1 / (4 * (n : ℝ)) := by
        have herr := floor_div_err ((2 ^ F : ℤ) + cCoordF n F L P w k φ i) 2 (by norm_num)
        have hc := hC i
        rw [abs_div, abs_of_pos h2F, div_le_iff₀ h2F] at hc
        have htri : |(((2 ^ F : ℤ) + cCoordF n F L P w k φ i : ℤ) : ℝ) / 2| ≤ (2 : ℝ) ^ F * (1 + 1 / (8 * (n : ℝ))) := by
          rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2), div_le_iff₀ (by norm_num)]
          have hadd := abs_add_le ((2 : ℝ) ^ F) (cCoordF n F L P w k φ i : ℝ)
          rw [abs_of_pos h2F] at hadd
          have heq : (2 : ℝ) ^ F * (1 + 1 / (8 * (n : ℝ))) * 2 = (2 : ℝ) ^ F + (1 + 1 / (4 * (n : ℝ))) * (2 : ℝ) ^ F := by
            field_simp [hnR.ne']; ring
          push_cast; linarith
        have habs : |(fi : ℝ)| ≤ (2 : ℝ) ^ F * (1 + 1 / (8 * (n : ℝ))) + 1 := by
          have h1 := abs_sub_abs_le_abs_sub (fi : ℝ) ((((2 ^ F : ℤ) + cCoordF n F L P w k φ i : ℤ) : ℝ) / 2)
          dsimp only [fi] at h1 ⊢
          push_cast at herr htri h1 ⊢; linarith
        rw [div_le_iff₀ h2F]
        have h1 : (1 + 1 / (4 * (n : ℝ))) * 2 ^ F =
            (2 : ℝ) ^ F * (1 + 1 / (8 * (n : ℝ))) + 2 ^ F / (8 * (n : ℝ)) := by
          field_simp [hnR.ne']; ring
        have h2 : (1 : ℝ) ≤ 2 ^ F / (8 * (n : ℝ)) := by rw [le_div_iff₀ (by positivity)]; linarith
        linarith
      have hdiv_err := floor_div_err (acc * fi) (2 ^ F : ℤ) h2Fz
      have hstep_abs : |(((acc * fi) / (2 ^ F : ℤ) : ℤ) : ℝ)| ≤ |(acc : ℝ)| * |(fi : ℝ)| / 2 ^ F + 1 := by
        have h1 := abs_sub_abs_le_abs_sub (((acc * fi) / (2 ^ F : ℤ) : ℤ) : ℝ) (((acc * fi : ℤ) : ℝ) / 2 ^ F)
        have h2 : |(((acc * fi : ℤ) : ℝ) / 2 ^ F)| = |(acc : ℝ)| * |(fi : ℝ)| / 2 ^ F := by
          rw [abs_div, abs_of_pos h2F, Int.cast_mul, abs_mul]
        have h3 : |((((acc * fi) / (2 ^ F : ℤ) : ℤ) : ℝ) - ((acc * fi : ℤ) : ℝ) / 2 ^ F)| ≤ 1 := by
          simpa only [Int.cast_pow, Int.cast_ofNat] using hdiv_err
        linarith
      have hpow_ge1 : (1 : ℝ) ≤ (1 + 1 / (2 * (n : ℝ))) ^ l.length := one_le_pow₀ hbase_ge1
      have hmul : |(acc : ℝ)| / 2 ^ F * (|(fi : ℝ)| / 2 ^ F) ≤
          (1 + 1 / (2 * (n : ℝ))) ^ l.length * (1 + 1 / (4 * (n : ℝ))) :=
        mul_le_mul ih hfi_le (by positivity) (by positivity)
      have h1 : |(((acc * fi) / (2 ^ F : ℤ) : ℤ) : ℝ)| / 2 ^ F ≤
          |(acc : ℝ)| / 2 ^ F * (|(fi : ℝ)| / 2 ^ F) + 1 / 2 ^ F := by
        rw [div_le_iff₀ h2F]
        have heq : (|(acc : ℝ)| / 2 ^ F * (|(fi : ℝ)| / 2 ^ F) + 1 / 2 ^ F) * 2 ^ F =
            |(acc : ℝ)| * |(fi : ℝ)| / 2 ^ F + 1 := by field_simp [h2F.ne']
        linarith
      have h2 : (1 : ℝ) / 2 ^ F ≤ (1 + 1 / (2 * (n : ℝ))) ^ l.length * (1 / (4 * (n : ℝ))) := by
        have hle1 : (1 : ℝ) / (8 * (n : ℝ)) ≤ 1 / (4 * (n : ℝ)) :=
          one_div_le_one_div_of_le (by positivity) (by linarith)
        have hpos1 : (0 : ℝ) < 1 / (4 * (n : ℝ)) := by positivity
        nlinarith
      have h3 : (1 + 1 / (2 * (n : ℝ))) ^ l.length * (1 + 1 / (4 * (n : ℝ))) +
          (1 + 1 / (2 * (n : ℝ))) ^ l.length * (1 / (4 * (n : ℝ))) =
          (1 + 1 / (2 * (n : ℝ))) ^ l.length * (1 + 1 / (2 * (n : ℝ))) := by ring
      change |(((acc * fi) / (2 ^ F : ℤ) : ℤ) : ℝ)| / 2 ^ F ≤ _
      linarith
  intro l hl
  have h1 := hgen l
  have h2 : (1 + 1 / (2 * (n : ℝ))) ^ l.length ≤ (1 + 1 / (2 * (n : ℝ))) ^ n :=
    pow_le_pow_right₀ hbase_ge1 hl
  have h3 : (1 + 1 / (2 * (n : ℝ))) ^ n ≤ Real.exp (1 / 2) := by
    have hle := pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp (1 / (2 * (n : ℝ)))) n
    rw [add_comm] at hle
    refine hle.trans_eq ?_
    rw [← Real.exp_nat_mul]; congr 1; field_simp [hnR.ne']
  have h4 : Real.exp (1 / 2 : ℝ) ≤ 4 := by
    have hneg : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) := by linarith [Real.add_one_le_exp (-(1 / 2 : ℝ))]
    have hinv : Real.exp (1 / 2 : ℝ) = (Real.exp (-(1 / 2 : ℝ)))⁻¹ := by rw [Real.exp_neg, inv_inv]
    rw [hinv]
    have hle2 : (Real.exp (-(1 / 2 : ℝ)))⁻¹ ≤ (1 / 2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hneg
    norm_num at hle2; linarith
  have h5 : |((l.foldl step (2 ^ F : ℤ) : ℤ) : ℝ)| ≤ (2 : ℝ) ^ (F + 2) := by
    have h6 : |((l.foldl step (2 ^ F : ℤ) : ℤ) : ℝ)| / 2 ^ F ≤ 4 := by linarith
    rw [div_le_iff₀ h2F] at h6
    have heq : (2 : ℝ) ^ (F + 2) = 4 * 2 ^ F := by rw [pow_add]; norm_num; ring
    linarith
  have h5' : ((|l.foldl step (2 ^ F : ℤ)| : ℤ) : ℝ) ≤ (((2 : ℤ) ^ (F + 2) : ℤ) : ℝ) := by
    simpa [Int.cast_abs] using h5
  exact_mod_cast h5'

set_option maxHeartbeats 400000 in
theorem hsFNormC_den (σ : St) {n : ℕ} (F P k : ℕ) (wt : Fin n → ℕ) (φ : Fin n → ZMod (Qmod n))
    (hn : 1 ≤ n) (hx : FixH E σ F F) (hT : TabP E 9 10 F F σ)
    (hAF : E.A * (F + 2) ≤ 2 ^ (E.w - 1)) (hAn : E.A * (n + 2) ≤ 2 ^ (E.w - 1))
    (hP : 0 < P) (hkP : k < P) (hPP : P * P < 2 ^ E.w) (hPF : P * 2 ^ F < 2 ^ E.w)
    (hQdiv : Qmod n ∣ 2 ^ F) (h8n : 8 * n ≤ 2 ^ F) (hWle : wJ_tot F n ≤ 2 ^ F)
    (hEps_le : epsDen n ≤ 2 * n) (h2nF : 4 * (n + 2) * 2 ^ F < 2 ^ (E.w - 2))
    (hF2 : 2 ^ (2 * F + 5) < 2 ^ (E.w - 2))
    (hC : ∀ i : Fin n, |((cCoordF n F F P wt k φ i : ℝ) / 2 ^ F)| ≤ 1 + 1 / (4 * (n : ℝ)))
    (rN : σ.reg hsN = n) (rP : σ.reg hsP = P) (rK : σ.reg hmK = k)
    (rQmod : σ.reg hsQmod = Qmod n) (rQSh : σ.reg hsQShift = 2 ^ F / Qmod n)
    (rEps : σ.reg hsEpsD = epsDen n)
    (hWt : ∀ i : Fin n, σ.arr 2 i.val = wt i % P)
    (hPhi : ∀ i : Fin n, σ.arr aHsPhi i.val = (φ i).val)
    (hWJ : ∀ j ≤ n, σ.arr aHsWJ j = wJ F j) :
    ∃ τ c, den E hsFNormC σ = (.ok τ, c) ∧ c ≤ (n + 1) * (n * (120 * F + 200) + 200) ∧
      τ.reg hmOut = zenc E.w (fNormF n F F P wt k φ) ∧
      (∀ y, y ∉ wr hsFNormC → τ.reg y = σ.reg y) ∧ τ.arr = σ.arr ∧ τ.pos = σ.pos := by
  have hw := hx.hw
  have hF8 := hx.hF
  have hQlt : 2 ^ F < 2 ^ E.w := Nat.pow_lt_pow_right (by norm_num) (by omega)
  have hQ2 : 2 ^ F < 2 ^ (E.w - 2) := Nat.pow_lt_pow_right (by norm_num) (by omega)
  have h1w : 1 < 2 ^ E.w := Nat.one_lt_two_pow (by omega)
  have h2w : 2 < 2 ^ E.w := lt_of_lt_of_le (by norm_num : 2 < 2 ^ 2) (Nat.pow_le_pow_right (by norm_num) (by omega))
  have h2_w2 : 2 < 2 ^ (E.w - 2) := lt_of_lt_of_le (by norm_num : 2 < 2 ^ 2) (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hPw : P < 2 ^ E.w := lt_of_le_of_lt (Nat.le_mul_of_pos_right P hP) hPP
  have hNw : n < 2 ^ E.w := by
    have : n < 2 ^ F := by omega
    omega
  have hQmod_le : Qmod n ≤ 2 ^ F := Nat.le_of_dvd (by positivity) hQdiv
  have hQmod_w : Qmod n < 2 ^ E.w := lt_of_le_of_lt hQmod_le hQlt
  have hQSh_w : 2 ^ F / Qmod n < 2 ^ E.w := lt_of_le_of_lt (Nat.div_le_self _ _) hQlt
  have hEps1_w2 : epsDen n + 1 < 2 ^ (E.w - 2) := by
    have : 2 ^ F < 2 ^ (E.w - 2) := hQ2
    omega
  have hEps_w : epsDen n < 2 ^ E.w := by
    have : 2 ^ (E.w - 2) < 2 ^ E.w := Nat.pow_lt_pow_right (by norm_num) (by omega)
    omega
  have hKeepE : ∀ v ∈ [fF, fQ, fH, fL, hsN, hsP, hsQmod, hsQShift, hsEpsD, hsTwo, hmK, hmOut, hmT8, hmI, hmJ, hmAng, hmS],
      v ∉ wr (expC 9 10) := by simp [wr, expC, expB, cmulC, sdivC]
  -- Prelude: `hmOut := 2^F`, `hmT8 := epsDen n + 1`, `hsTwo := 2`
  have d0 := den_asg_eq (E := E) (σ := σ) (x := hmOut) (by simp [sf]) (ev_r' hx.rQ hQlt) hQlt
  set σ0 := σ.set hmOut (2 ^ F)
  have d1 := den_asg_eq (E := E) (σ := σ0) (x := hmT8) (e := .bin .add (.r hsEpsD) (.k 1)) (by simp [sf])
    (ev_add (ev_r' (by simp [σ0, rEps]) hEps_w) (ev_k h1w) (by
      have : 2 ^ (E.w - 2) < 2 ^ E.w := Nat.pow_lt_pow_right (by norm_num) (by omega); omega))
    (by have : 2 ^ (E.w - 2) < 2 ^ E.w := Nat.pow_lt_pow_right (by norm_num) (by omega); omega)
  set σ1 := σ0.set hmT8 (epsDen n + 1)
  have d2 := den_asg_eq (E := E) (σ := σ1) (x := hsTwo) (by simp [sf]) (ev_k h2w) h2w
  set σ2 := σ1.set hsTwo 2
  have hx2 : FixH E σ2 F F := hx.of (by simp [σ2, σ1, σ0]) (by simp [σ2, σ1, σ0]) (by simp [σ2, σ1, σ0]) (by simp [σ2, σ1, σ0])
  let stepF : ℤ → Fin n → ℤ := fun acc i => (acc * (((2 ^ F : ℤ) + cCoordF n F F P wt k φ i) / 2)) / (2 ^ F : ℤ)
  let I : ℕ → St → Prop := fun m τ =>
    FixH E τ F F ∧ τ.reg hmOut = zenc E.w (((List.finRange n).take m).foldl stepF (2 ^ F : ℤ)) ∧
    τ.reg hsN = n ∧ τ.reg hsP = P ∧ τ.reg hmK = k ∧ τ.reg hsQmod = Qmod n ∧
    τ.reg hsQShift = 2 ^ F / Qmod n ∧ τ.reg hsEpsD = epsDen n ∧ τ.reg hmT8 = epsDen n + 1 ∧
    τ.reg hsTwo = 2 ∧ τ.arr = σ.arr ∧ τ.pos = σ.pos
  have hI0 : I 0 σ2 := ⟨hx2, by
      simp only [σ2, σ1, σ0, St.set_reg, show hmOut ≠ hsTwo from by decide, show hmOut ≠ hmT8 from by decide,
        if_false, if_true, List.take_zero, List.foldl_nil]
      exact (zenc_natCast E.w (2 ^ F) hQlt).symm,
    by simp [σ2, σ1, σ0, rN], by simp [σ2, σ1, σ0, rP], by simp [σ2, σ1, σ0, rK],
    by simp [σ2, σ1, σ0, rQmod], by simp [σ2, σ1, σ0, rQSh], by simp [σ2, σ1, σ0, rEps],
    by simp [σ2, σ1], by simp [σ2], rfl, rfl⟩
  let bodyI : Cm :=
    .seq (.asg hmT1 (.bin .rem (.bin .mul (.r hmK) (.ld 2 (.r hmI))) (.r hsP)))
    (.seq (.asg hmAng (.bin .add
            (.bin .mul (.bin .rem (.ld aHsPhi (.r hmI)) (.r hsQmod)) (.r hsQShift))
            (.bin .div (.bin .mul (.r hmT1) (.r fQ)) (.r hsP))))
    (.seq (.asg hmS (.k 0))
    (.seq (.rep hmJ hsN
            (.seq (.asg ey (.bin .rem (.bin .mul (.bin .add (.r hmJ) (.k 1)) (.r hmAng)) (.r fQ)))
            (.seq (expC 9 10)
            (.seq (.asg hmT2 (.bin .mul (.ld aHsWJ (.bin .add (.r hmJ) (.k 1))) (.r ez1)))
            (.seq (sdivC hmT3 hmT2 fQ fH)
                  (.ite (.bin .rem (.r hmJ) (.k 2)) (.k 1)
                    (.asg hmS (.bin .add (.r hmS) (.r hmT3)))
                    (.asg hmS (.bin .sub (.r hmS) (.r hmT3)))))))))
    (.seq (.asg hmT4 (.bin .mul (.bin .mul (.k 2) (.r hsEpsD)) (.r hmS)))
    (.seq (sdivC hmT5 hmT4 hmT8 fH)
    (.seq (.asg hmT6 (.bin .add (.r fQ) (.r hmT5)))
    (.seq (sdivC hmT5 hmT6 hsTwo fH)
    (.seq (.asg hmT7 (.bin .mul (.r hmOut) (.r hmT5)))
          (sdivC hmOut hmT7 fQ fH)))))))))
  obtain ⟨τ3, c3, d3, hc3, hI3⟩ := rep_inv (E := E) (s := bodyI) (c := hmI) (n := hsN) (σ := σ2)
    (by simp [σ2, σ1, σ0, rN]; exact hNw) (n * (120 * F + 200) + 180) I hI0 (by
      intro m hm τ ⟨hxτ, hOut, rNτ, rPτ, rKτ, rQmτ, rQsτ, rEpτ, rT8τ, rTwoτ, hArrτ, hPosτ⟩
      simp only [σ2, σ1, σ0, St.set_reg, show hsN ≠ hsTwo from by decide, show hsN ≠ hmT8 from by decide,
        show hsN ≠ hmOut from by decide, if_false, rN] at hm
      set ii : Fin n := ⟨m, hm⟩
      set τ0 := τ.set hmI m
      have hAm : E.A * (m + 1) ≤ 2 ^ (E.w - 1) := le_trans (Nat.mul_le_mul_left _ (by omega)) hAn
      have hm_lt : m < 2 ^ E.w := by omega
      have hwt_m : τ0.arr 2 m = wt ii % P := by rw [show τ0.arr = σ.arr from hArrτ]; exact hWt ii
      have hphi_m : τ0.arr aHsPhi m = (φ ii).val := by rw [show τ0.arr = σ.arr from hArrτ]; exact hPhi ii
      have hkwt : k * (wt ii % P) < 2 ^ E.w := lt_of_le_of_lt (Nat.mul_le_mul hkP.le (Nat.mod_lt _ hP).le) hPP
      have hx_eq : (k * (wt ii % P)) % P = (k * wt ii) % P := by rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
      set x := (k * wt ii) % P
      have hxP : x < P := Nat.mod_lt _ hP
      have eI0 : ev E τ0 (.r hmI) = m := ev_r' (by simp [τ0]) hm_lt
      have eT1 : ev E τ0 (.bin .rem (.bin .mul (.r hmK) (.ld 2 (.r hmI))) (.r hsP)) = x := by
        rw [← hx_eq]
        exact ev_rem (ev_mul (ev_r' (by simp [τ0, rKτ]) (by omega))
          (by rw [ev_ld eI0, hwt_m]) hkwt) (ev_r' (by simp [τ0, rPτ]) hPw)
      have s1 := den_asg_eq (E := E) (σ := τ0) (x := hmT1)
        (by simp [sf, eI0, hAm]) eT1 (by omega)
      set τ1 := τ0.set hmT1 x
      -- Compute `ang`
      set ang := ((φ ii).val % Qmod n) * (2 ^ F / Qmod n) + x * 2 ^ F / P
      have hqpart_le : ((φ ii).val % Qmod n) * (2 ^ F / Qmod n) ≤ 2 ^ F := by
        calc ((φ ii).val % Qmod n) * (2 ^ F / Qmod n)
            ≤ Qmod n * (2 ^ F / Qmod n) := Nat.mul_le_mul_right _ (Nat.mod_lt _ (NeZero.pos _)).le
          _ = 2 ^ F := Nat.mul_div_cancel' hQdiv
      have hxpart_lt : x * 2 ^ F < 2 ^ E.w := lt_of_le_of_lt (Nat.mul_le_mul_right _ hxP.le) hPF
      have hxdiv_le : x * 2 ^ F / P ≤ 2 ^ F := Nat.div_le_of_le_mul (Nat.mul_le_mul_right _ hxP.le)
      have hang_le : ang ≤ 2 * 2 ^ F := by omega
      have hang_w : ang < 2 ^ E.w := by
        have : 2 * 2 ^ F = 2 ^ (F + 1) := by rw [pow_succ']
        have : 2 ^ (F + 1) < 2 ^ E.w := Nat.pow_lt_pow_right (by norm_num) (by omega)
        omega
      have eI1 : ev E τ1 (.r hmI) = m := ev_r' (by simp [τ1, τ0]) hm_lt
      have eAng : ev E τ1 (.bin .add
          (.bin .mul (.bin .rem (.ld aHsPhi (.r hmI)) (.r hsQmod)) (.r hsQShift))
          (.bin .div (.bin .mul (.r hmT1) (.r fQ)) (.r hsP))) = ang := by
        refine ev_add (ev_mul (ev_rem (by rw [ev_ld eI1]; exact hphi_m)
          (ev_r' (by simp [τ1, τ0, rQmτ]) hQmod_w)) (ev_r' (by simp [τ1, τ0, rQsτ]) hQSh_w) (by omega))
          (ev_div (ev_mul (ev_r' (by simp [τ1]) (by omega)) (ev_r' (by simp [τ1, τ0, hxτ.rQ]) hQlt) hxpart_lt)
            (ev_r' (by simp [τ1, τ0, rPτ]) hPw)) hang_w
      have s2 := den_asg_eq (E := E) (σ := τ1) (x := hmAng)
        (by simp [sf, eI1, hAm]) eAng hang_w
      set τ2 := τ1.set hmAng ang
      have s3 := den_asg_eq (E := E) (σ := τ2) (x := hmS) (e := .k 0) (by simp [sf]) (ev_k (by omega)) (by omega)
      set τ3s := τ2.set hmS 0
      -- Inner loop over `j0 = 0 .. n - 1` computing `S_inner`
      let sFold : ℕ → ℤ := fun t => (List.range t).foldl (fun acc j0 =>
        let j := j0 + 1
        let sg : ℤ := if j0 % 2 = 0 then 1 else -1
        let c := (expA F F ((j * ang) % 2 ^ F)).1
        acc + sg * ((wJ F j : ℤ) * c / (2 ^ F : ℤ))) 0
      have hsFold_bd : ∀ t ≤ n, |sFold t| ≤ 2 * (wJPref F t : ℤ) := by
        intro t ht; induction t with
        | zero => simp [sFold, wJPref]
        | succ r ihr =>
          dsimp only [sFold] at ihr ⊢
          rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, wJPref]
          have hc_bd := (expA_bd F hF8 F (((r + 1) * ang) % 2 ^ F) hx.hL).1
          have hterm_bd : |(wJ F (r + 1) : ℤ) * (expA F F (((r + 1) * ang) % 2 ^ F)).1 / (2 ^ F : ℤ)| ≤
              2 * (wJ F (r + 1) : ℤ) := by
            have h1 : |(wJ F (r + 1) : ℤ) * (expA F F (((r + 1) * ang) % 2 ^ F)).1| ≤
                (2 * (wJ F (r + 1) : ℤ)) * (2 ^ F : ℤ) := by
              rw [abs_mul, Nat.abs_cast]
              calc (wJ F (r + 1) : ℤ) * |(expA F F (((r + 1) * ang) % 2 ^ F)).1|
                  ≤ (wJ F (r + 1) : ℤ) * 2 ^ (F + 1) := mul_le_mul_of_nonneg_left hc_bd (Nat.cast_nonneg _)
                _ = (2 * (wJ F (r + 1) : ℤ)) * (2 ^ F : ℤ) := by rw [pow_succ']; ring
            have h2 := Int.ediv_le_of_le_mul (by positivity : (0 : ℤ) < 2 ^ F) (abs_le.mp h1).2
            have h3 : -(2 * (wJ F (r + 1) : ℤ)) ≤
                (wJ F (r + 1) : ℤ) * (expA F F (((r + 1) * ang) % 2 ^ F)).1 / (2 ^ F : ℤ) := by
              have hneg : (-((2 * (wJ F (r + 1) : ℤ)) * (2 ^ F : ℤ))) / (2 ^ F : ℤ) ≤
                  ((wJ F (r + 1) : ℤ) * (expA F F (((r + 1) * ang) % 2 ^ F)).1) / (2 ^ F : ℤ) :=
                Int.ediv_le_ediv (by positivity) (abs_le.mp h1).1
              have hsimp : (-((2 * (wJ F (r + 1) : ℤ)) * (2 ^ F : ℤ))) / (2 ^ F : ℤ) = -(2 * (wJ F (r + 1) : ℤ)) := by
                rw [show -((2 * (wJ F (r + 1) : ℤ)) * (2 ^ F : ℤ)) = (-(2 * (wJ F (r + 1) : ℤ))) * (2 ^ F : ℤ) by ring,
                  Int.mul_ediv_cancel _ (by positivity)]
              linarith
            exact abs_le.mpr ⟨h3, h2⟩
          have hsg_bd : |(if r % 2 = 0 then (1 : ℤ) else -1) *
              ((wJ F (r + 1) : ℤ) * (expA F F (((r + 1) * ang) % 2 ^ F)).1 / (2 ^ F : ℤ))| ≤
              2 * (wJ F (r + 1) : ℤ) := by
            split_ifs <;> simpa using hterm_bd
          have htri := (abs_add_le _ _).trans (add_le_add (ihr (by omega)) hsg_bd)
          push_cast; linarith
      let bJ : Cm :=
        .seq (.asg ey (.bin .rem (.bin .mul (.bin .add (.r hmJ) (.k 1)) (.r hmAng)) (.r fQ)))
        (.seq (expC 9 10)
        (.seq (.asg hmT2 (.bin .mul (.ld aHsWJ (.bin .add (.r hmJ) (.k 1))) (.r ez1)))
        (.seq (sdivC hmT3 hmT2 fQ fH)
              (.ite (.bin .rem (.r hmJ) (.k 2)) (.k 1)
                (.asg hmS (.bin .add (.r hmS) (.r hmT3)))
                (.asg hmS (.bin .sub (.r hmS) (.r hmT3)))))))
      let IJ : ℕ → St → Prop := fun t υ =>
        FixH E υ F F ∧ υ.reg hmS = zenc E.w (sFold t) ∧
        υ.reg hsN = n ∧ υ.reg hsP = P ∧ υ.reg hmK = k ∧ υ.reg hsQmod = Qmod n ∧
        υ.reg hsQShift = 2 ^ F / Qmod n ∧ υ.reg hsEpsD = epsDen n ∧ υ.reg hmT8 = epsDen n + 1 ∧
        υ.reg hsTwo = 2 ∧ υ.reg hmAng = ang ∧ υ.reg hmOut = τ.reg hmOut ∧
        υ.arr = σ.arr ∧ υ.pos = σ.pos
      have rN3 : τ3s.reg hsN = n := by simp [τ3s, τ2, τ1, τ0, rNτ]
      obtain ⟨τ4, c4, s4, hc4, hIJ4⟩ := rep_inv (E := E) (s := bJ) (c := hmJ) (n := hsN) (σ := τ3s)
        (by rw [rN3]; exact hNw) (120 * F + 190) IJ
        ⟨hxτ.of (by simp [τ3s, τ2, τ1, τ0]) (by simp [τ3s, τ2, τ1, τ0]) (by simp [τ3s, τ2, τ1, τ0]) (by simp [τ3s, τ2, τ1, τ0]),
          by simp [τ3s, sFold, zenc], rN3, by simp [τ3s, τ2, τ1, τ0, rPτ], by simp [τ3s, τ2, τ1, τ0, rKτ],
          by simp [τ3s, τ2, τ1, τ0, rQmτ], by simp [τ3s, τ2, τ1, τ0, rQsτ], by simp [τ3s, τ2, τ1, τ0, rEpτ],
          by simp [τ3s, τ2, τ1, τ0, rT8τ], by simp [τ3s, τ2, τ1, τ0, rTwoτ], by simp [τ3s, τ2],
          by simp [τ3s, τ2, τ1, τ0], by simp [τ3s, τ2, τ1, τ0, hArrτ], by simp [τ3s, τ2, τ1, τ0, hPosτ]⟩ (by
          intro j0 hj0 υ ⟨hxυ, hSυ, rNυ, rPυ, rKυ, rQmυ, rQsυ, rEpυ, rT8υ, rTwoυ, rAngυ, rOutυ, hArrυ, hPosυ⟩
          rw [rN3] at hj0
          set υ0 := υ.set hmJ j0
          have hj1_w : j0 + 1 < 2 ^ E.w := by omega
          have hmul_ang : (j0 + 1) * ang < 2 ^ E.w := by
            have h1 : (j0 + 1) * ang ≤ n * (2 * 2 ^ F) := Nat.mul_le_mul hj0 hang_le
            have h2 : n * (2 * 2 ^ F) ≤ 4 * (n + 2) * 2 ^ F := by
              rw [show n * (2 * 2 ^ F) = (2 * n) * 2 ^ F by ring]
              exact Nat.mul_le_mul_right _ (by omega)
            have h3 : 2 ^ (E.w - 2) < 2 ^ E.w := Nat.pow_lt_pow_right (by norm_num) (by omega)
            omega
          have eEy : ev E υ0 (.bin .rem (.bin .mul (.bin .add (.r hmJ) (.k 1)) (.r hmAng)) (.r fQ)) =
              ((j0 + 1) * ang) % 2 ^ F :=
            ev_rem (ev_mul (ev_add (ev_r' (by simp [υ0]) (by omega)) (ev_k h1w) hj1_w)
              (ev_r' (by simp [υ0, rAngυ]) hang_w) hmul_ang) (ev_r' (by simp [υ0, hxυ.rQ]) hQlt)
          have hmod_lt : ((j0 + 1) * ang) % 2 ^ F < 2 ^ E.w := lt_trans (Nat.mod_lt _ (by positivity)) hQlt
          have p1 := den_asg_eq (E := E) (σ := υ0) (x := ey) (by simp [sf]) eEy hmod_lt
          set υ1 := υ0.set ey (((j0 + 1) * ang) % 2 ^ F)
          have hx1 : FixH E υ1 F F := hxυ.of (by simp [υ1, υ0]) (by simp [υ1, υ0]) (by simp [υ1, υ0]) (by simp [υ1, υ0])
          obtain ⟨υ2, c2, p2, hc2, h21, _, hFr2, hArr2, hPos2⟩ :=
            expC_den E υ1 9 10 F F (((j0 + 1) * ang) % 2 ^ F) hx1 (hT.of_arr (by simp [υ1, υ0, hArrυ])) hAF (by simp [υ1]) hmod_lt
          have f2 : ∀ v ∈ [fF, fQ, fH, fL, hsN, hsP, hsQmod, hsQShift, hsEpsD, hsTwo, hmK, hmOut, hmT8, hmI, hmJ, hmAng, hmS],
              υ2.reg v = υ1.reg v := fun v hv => hFr2 v (hKeepE v hv)
          have rJ2 : υ2.reg hmJ = j0 := by rw [f2 hmJ (by simp)]; simp [υ1, υ0]
          have hAj : E.A * (j0 + 1 + 1) ≤ 2 ^ (E.w - 1) := le_trans (Nat.mul_le_mul_left _ (by omega)) hAn
          have ej1 : ev E υ2 (.bin .add (.r hmJ) (.k 1)) = j0 + 1 := ev_add (ev_r' rJ2 (by omega)) (ev_k h1w) hj1_w
          have hwj_ld : υ2.arr aHsWJ (j0 + 1) = wJ F (j0 + 1) := by
            rw [hArr2, show υ1.arr = σ.arr from by simp [υ1, υ0, hArrυ]]; exact hWJ (j0 + 1) hj0
          have hwj_lt : wJ F (j0 + 1) < 2 ^ E.w := lt_of_le_of_lt (wJ_le_two_pow F (j0 + 1)) hQlt
          have eT2 : ev E υ2 (.bin .mul (.ld aHsWJ (.bin .add (.r hmJ) (.k 1))) (.r ez1)) =
              zenc E.w ((wJ F (j0 + 1) : ℤ) * (expA F F (((j0 + 1) * ang) % 2 ^ F)).1) := by
            refine ev_zmul ?_ (ev_zr h21)
            rw [ev_ld ej1, hwj_ld, zenc_natCast E.w _ hwj_lt]
          have p3 := den_asg_eq (E := E) (σ := υ2) (x := hmT2)
            (by simp [sf, ej1, hAj]) eT2 (zenc_lt _ _)
          set υ3 := υ2.set hmT2 (zenc E.w ((wJ F (j0 + 1) : ℤ) * (expA F F (((j0 + 1) * ang) % 2 ^ F)).1))
          have hprod_bd : |(wJ F (j0 + 1) : ℤ) * (expA F F (((j0 + 1) * ang) % 2 ^ F)).1| < 2 ^ (E.w - 2) := by
            have h1 := (expA_bd F hF8 F (((j0 + 1) * ang) % 2 ^ F) hx.hL).1
            have h2 : (wJ F (j0 + 1) : ℤ) ≤ 2 ^ F := by exact_mod_cast wJ_le_two_pow F (j0 + 1)
            have h3 : |(wJ F (j0 + 1) : ℤ) * (expA F F (((j0 + 1) * ang) % 2 ^ F)).1| ≤ 2 ^ (2 * F + 1) := by
              rw [abs_mul, Nat.abs_cast]
              calc (wJ F (j0 + 1) : ℤ) * |(expA F F (((j0 + 1) * ang) % 2 ^ F)).1|
                  ≤ 2 ^ F * 2 ^ (F + 1) := mul_le_mul h2 h1 (abs_nonneg _) (by positivity)
                _ = 2 ^ (2 * F + 1) := by rw [← pow_add]; ring_nf
            have h4 : (2 : ℤ) ^ (2 * F + 1) < 2 ^ (E.w - 2) :=
              lt_of_le_of_lt (pow_le_pow_right₀ (by norm_num) (show 2 * F + 1 ≤ 2 * F + 5 by omega)) (by exact_mod_cast hF2)
            linarith
          obtain ⟨c4p, p4, hc4p⟩ := sdivC_den E (by omega) hmT3 hmT2 fQ fH υ3
            ((wJ F (j0 + 1) : ℤ) * (expA F F (((j0 + 1) * ang) % 2 ^ F)).1) (2 ^ F)
            (by simp [υ3]) (by simp [υ3, f2 fQ (by simp), υ1, υ0, hxυ.rQ]) (by positivity) hQ2
            (by simp [υ3, f2 fH (by simp), υ1, υ0, hxυ.rH])
            (by rw [abs_lt] at hprod_bd; linarith) (by rw [abs_lt] at hprod_bd; linarith)
          set term := ((wJ F (j0 + 1) : ℤ) * (expA F F (((j0 + 1) * ang) % 2 ^ F)).1) / (2 ^ F : ℤ)
          set υ4 := υ3.set hmT3 (zenc E.w term)
          have rS4 : υ4.reg hmS = zenc E.w (sFold j0) := by
            simp [υ4, υ3, f2 hmS (by simp), υ1, υ0, hSυ]
          have rJ4 : υ4.reg hmJ = j0 := by simp [υ4, υ3, rJ2]
          have erem : ev E υ4 (.bin .rem (.r hmJ) (.k 2)) = j0 % 2 :=
            ev_rem (ev_r' rJ4 (by omega)) (ev_k h2w)
          have hstep_fold : sFold (j0 + 1) = sFold j0 + (if j0 % 2 = 0 then (1 : ℤ) else -1) * term := by
            dsimp only [sFold, term]; rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
          have p5_ex : ∃ c5, den E (.ite (.bin .rem (.r hmJ) (.k 2)) (.k 1)
              (.asg hmS (.bin .add (.r hmS) (.r hmT3))) (.asg hmS (.bin .sub (.r hmS) (.r hmT3)))) υ4 =
              (.ok (υ4.set hmS (zenc E.w (sFold (j0 + 1)))), c5) ∧ c5 ≤ 25 := by
            by_cases hpar : j0 % 2 = 0
            · have dadd := den_asg_eq (E := E) (σ := υ4) (x := hmS) (e := .bin .add (.r hmS) (.r hmT3)) (by simp [sf])
                (ev_zadd (ev_zr rS4) (ev_zr (z := term) (by simp [υ4]))) (zenc_lt _ _)
              have heq : sFold (j0 + 1) = sFold j0 + term := by rw [hstep_fold, if_pos hpar, one_mul]
              rw [heq]
              have hite : den E (.ite (.bin .rem (.r hmJ) (.k 2)) (.k 1)
                  (.asg hmS (.bin .add (.r hmS) (.r hmT3))) (.asg hmS (.bin .sub (.r hmS) (.r hmT3)))) υ4 =
                  (.ok (υ4.set hmS (zenc E.w (sFold j0 + term))),
                    ecost (.bin .rem (.r hmJ) (.k 2)) + ecost (.k 1) + 1 + (ecost (.bin .add (.r hmS) (.r hmT3)) + 1)) := by
                rw [den_ite_lt (by simp [sf]) (by simp [sf]) erem (ev_k h1w) (by omega), dadd]
              exact ⟨_, hite, by simp [ecost_bin, ecost_r, ecost_k, cc_one, cc_two]⟩
            · have dsub := den_asg_eq (E := E) (σ := υ4) (x := hmS) (e := .bin .sub (.r hmS) (.r hmT3)) (by simp [sf])
                (ev_zsub (ev_zr rS4) (ev_zr (z := term) (by simp [υ4]))) (zenc_lt _ _)
              have heq : sFold (j0 + 1) = sFold j0 - term := by rw [hstep_fold, if_neg hpar]; ring
              rw [heq]
              have hite : den E (.ite (.bin .rem (.r hmJ) (.k 2)) (.k 1)
                  (.asg hmS (.bin .add (.r hmS) (.r hmT3))) (.asg hmS (.bin .sub (.r hmS) (.r hmT3)))) υ4 =
                  (.ok (υ4.set hmS (zenc E.w (sFold j0 - term))),
                    ecost (.bin .rem (.r hmJ) (.k 2)) + ecost (.k 1) + 2 + (ecost (.bin .sub (.r hmS) (.r hmT3)) + 1)) := by
                rw [den_ite_ge (by simp [sf]) (by simp [sf]) erem (ev_k h1w) (by omega), dsub]
              exact ⟨_, hite, by simp [ecost_bin, ecost_r, ecost_k, cc_one, cc_two]⟩
          obtain ⟨c5, p5, hc5⟩ := p5_ex
          refine ⟨_, _, den_seq p1 (den_seq p2 (den_seq p3 (den_seq p4 p5))), ?_,
            hx1.of (by simp [υ4, υ3, f2 fF (by simp)]) (by simp [υ4, υ3, f2 fQ (by simp)])
              (by simp [υ4, υ3, f2 fH (by simp)]) (by simp [υ4, υ3, f2 fL (by simp)]),
            by simp, by simp [υ4, υ3, f2 hsN (by simp), υ1, υ0, rNυ],
            by simp [υ4, υ3, f2 hsP (by simp), υ1, υ0, rPυ],
            by simp [υ4, υ3, f2 hmK (by simp), υ1, υ0, rKυ],
            by simp [υ4, υ3, f2 hsQmod (by simp), υ1, υ0, rQmυ],
            by simp [υ4, υ3, f2 hsQShift (by simp), υ1, υ0, rQsυ],
            by simp [υ4, υ3, f2 hsEpsD (by simp), υ1, υ0, rEpυ],
            by simp [υ4, υ3, f2 hmT8 (by simp), υ1, υ0, rT8υ],
            by simp [υ4, υ3, f2 hsTwo (by simp), υ1, υ0, rTwoυ],
            by simp [υ4, υ3, f2 hmAng (by simp), υ1, υ0, rAngυ],
            by simp [υ4, υ3, f2 hmOut (by simp), υ1, υ0, rOutυ],
            by simp [υ4, υ3, hArr2, υ1, υ0, hArrυ],
            by simp [υ4, υ3, hPos2, υ1, υ0, hPosυ]⟩
          · simp only [ecost_bin, ecost_ld, ecost_r, ecost_k, cc_one]; omega)
      rw [rN3] at hIJ4
      -- After inner loop: `τ4s := τ4.set hmJ n` has `hmS = zenc (sFold n)`
      set τ4s := τ4.set hmJ n
      have hx4 : FixH E τ4s F F := hIJ4.1.of (by simp [τ4s]) (by simp [τ4s]) (by simp [τ4s]) (by simp [τ4s])
      have hS4_bd : |sFold n| ≤ 2 * (2 ^ F : ℤ) := by
        have h1 := hsFold_bd n le_rfl
        rw [wJPref_eq_wJ_tot] at h1
        have h2 : (wJ_tot F n : ℤ) ≤ 2 ^ F := by exact_mod_cast hWle
        linarith
      -- `hmT4 := (2 * hsEpsD) * hmS`
      have h2eps_lt : 2 * epsDen n < 2 ^ E.w := by
        have : 2 * epsDen n ≤ 4 * n := by omega
        have : 2 ^ (E.w - 2) < 2 ^ E.w := Nat.pow_lt_pow_right (by norm_num) (by omega)
        omega
      have eT4 : ev E τ4s (.bin .mul (.bin .mul (.k 2) (.r hsEpsD)) (.r hmS)) =
          zenc E.w (2 * (epsDen n : ℤ) * sFold n) := by
        have e2e : ev E τ4s (.bin .mul (.k 2) (.r hsEpsD)) = zenc E.w (2 * (epsDen n : ℤ)) := by
          rw [ev_mul (ev_k h2w) (ev_r' (by simp [τ4s, hIJ4.2.2.2.2.2.2.2.1]) hEps_w) h2eps_lt]
          have : (2 * (epsDen n : ℤ)) = (((2 * epsDen n : ℕ) : ℤ)) := by push_cast; rfl
          rw [this, zenc_natCast E.w _ h2eps_lt]
        exact ev_zmul e2e (ev_zr (by simp [τ4s, hIJ4.2.1]))
      have s5 := den_asg_eq (E := E) (σ := τ4s) (x := hmT4) (by simp [sf]) eT4 (zenc_lt _ _)
      set τ5 := τ4s.set hmT4 (zenc E.w (2 * (epsDen n : ℤ) * sFold n))
      have hT4_bd : |2 * (epsDen n : ℤ) * sFold n| < 2 ^ (E.w - 2) := by
        rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℤ) ≤ 2 * (epsDen n : ℤ))]
        have h1 : (2 * (epsDen n : ℤ)) * |sFold n| ≤ (4 * (n : ℤ)) * (2 * (2 ^ F : ℤ)) :=
          mul_le_mul (by omega) hS4_bd (abs_nonneg _) (by positivity)
        have h3 : (8 * (n : ℤ)) * (2 ^ F : ℤ) ≤ (2 ^ F : ℤ) * (2 ^ F : ℤ) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast h8n) (by positivity)
        have h4 : (2 : ℤ) ^ F * 2 ^ F < 2 ^ (E.w - 2) := by
          rw [← pow_add, ← two_mul]
          exact lt_of_le_of_lt (pow_le_pow_right₀ (by norm_num) (show 2 * F ≤ 2 * F + 5 by omega)) (by exact_mod_cast hF2)
        linarith
      obtain ⟨c6, s6, hc6⟩ := sdivC_den E (by omega) hmT5 hmT4 hmT8 fH τ5
        (2 * (epsDen n : ℤ) * sFold n) (epsDen n + 1)
        (by simp [τ5]) (by simp [τ5, τ4s, hIJ4.2.2.2.2.2.2.2.2.1]) (by omega) hEps1_w2
        (by simp [τ5, hx4.rH]) (by rw [abs_lt] at hT4_bd; linarith) (by rw [abs_lt] at hT4_bd; linarith)
      have hcc_eq : (2 * (epsDen n : ℤ) * sFold n) / ((epsDen n + 1 : ℕ) : ℤ) = cCoordF n F F P wt k φ ii := by
        rfl
      rw [hcc_eq] at s6
      set τ6 := τ5.set hmT5 (zenc E.w (cCoordF n F F P wt k φ ii))
      -- `hmT6 := fQ + hmT5`, `hmT5 := hmT6 / 2`
      have eQ6 : ev E τ6 (.r fQ) = zenc E.w (2 ^ F : ℤ) := by
        rw [ev_r' (by simp [τ6, τ5, hx4.rQ]) hQlt]; exact_mod_cast (zenc_natCast E.w (2 ^ F) hQlt).symm
      have s7 := den_asg_eq (E := E) (σ := τ6) (x := hmT6) (e := .bin .add (.r fQ) (.r hmT5)) (by simp [sf])
        (ev_zadd eQ6 (ev_zr (z := cCoordF n F F P wt k φ ii) (by simp [τ6]))) (zenc_lt _ _)
      set τ7 := τ6.set hmT6 (zenc E.w ((2 ^ F : ℤ) + cCoordF n F F P wt k φ ii))
      have hcC_bd : |cCoordF n F F P wt k φ ii| ≤ 2 * (2 ^ F : ℤ) := by
        have h1 := hC ii
        rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ F), div_le_iff₀ (by positivity)] at h1
        have h2 : (1 + 1 / (4 * (n : ℝ))) ≤ 2 := by
          have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
          have hdiv : 1 / (4 * (n : ℝ)) ≤ 1 := by rw [div_le_one (by positivity)]; linarith only [hnR]
          linarith only [hdiv]
        have h3 : (|cCoordF n F F P wt k φ ii| : ℝ) ≤ 2 * (2 : ℝ) ^ F := by
          have hcast : |((cCoordF n F F P wt k φ ii : ℤ) : ℝ)| = (|cCoordF n F F P wt k φ ii| : ℝ) := by exact_mod_cast rfl
          have hm := mul_le_mul_of_nonneg_right h2 (by positivity : (0 : ℝ) ≤ 2 ^ F)
          linarith only [h1, hcast, hm]
        exact_mod_cast h3
      have hT6_bd : |(2 ^ F : ℤ) + cCoordF n F F P wt k φ ii| < 2 ^ (E.w - 2) := by
        have h1 : |(2 ^ F : ℤ) + cCoordF n F F P wt k φ ii| ≤ 3 * (2 ^ F : ℤ) := by
          have hab := abs_add_le (2 ^ F : ℤ) (cCoordF n F F P wt k φ ii)
          rw [abs_of_pos (by positivity : (0 : ℤ) < 2 ^ F)] at hab; linarith only [hab, hcC_bd]
        have h2 : (3 : ℤ) * 2 ^ F < 2 ^ (E.w - 2) := by
          calc (3 : ℤ) * 2 ^ F ≤ 2 ^ 2 * 2 ^ F := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
            _ = 2 ^ (F + 2) := by rw [← pow_add]; ring_nf
            _ < 2 ^ (E.w - 2) := lt_of_le_of_lt (pow_le_pow_right₀ (by norm_num) (show F + 2 ≤ 2 * F + 5 by omega)) (by exact_mod_cast hF2)
        linarith only [h1, h2]
      obtain ⟨c8, s8, hc8⟩ := sdivC_den E (by omega) hmT5 hmT6 hsTwo fH τ7
        ((2 ^ F : ℤ) + cCoordF n F F P wt k φ ii) 2
        (by simp [τ7]) (by simp [τ7, τ6, τ5, τ4s, hIJ4.2.2.2.2.2.2.2.2.2.1]) (by norm_num) h2_w2
        (by simp [τ7, τ6, τ5, hx4.rH]) (by rw [abs_lt] at hT6_bd; linarith) (by rw [abs_lt] at hT6_bd; linarith)
      set fi := ((2 ^ F : ℤ) + cCoordF n F F P wt k φ ii) / 2
      set τ8 := τ7.set hmT5 (zenc E.w fi)
      -- `hmT7 := hmOut * hmT5`, `hmOut := hmT7 / fQ`
      set acc := ((List.finRange n).take m).foldl stepF (2 ^ F : ℤ)
      have hacc_bd : |acc| ≤ 2 ^ (F + 2) :=
        fNormF_prefix_bd hn h8n wt k φ hC ((List.finRange n).take m) (by simp)
      have hfi_bd : |fi| ≤ 2 ^ (F + 1) := by
        dsimp only [fi]
        have h1 : -((2 ^ (F + 1) : ℤ) * 2) ≤ (2 ^ F : ℤ) + cCoordF n F F P wt k φ ii ∧
            (2 ^ F : ℤ) + cCoordF n F F P wt k φ ii ≤ (2 ^ (F + 1) : ℤ) * 2 := by
          rw [pow_succ'] at *
          rw [abs_le] at hcC_bd; constructor <;> linarith
        have hhi : ((2 ^ F : ℤ) + cCoordF n F F P wt k φ ii) / 2 ≤ 2 ^ (F + 1) :=
          Int.ediv_le_of_le_mul (by norm_num : (0 : ℤ) < 2) (by linarith only [h1.2])
        have hlo : -(2 ^ (F + 1) : ℤ) ≤ ((2 ^ F : ℤ) + cCoordF n F F P wt k φ ii) / 2 := by
          have := Int.ediv_le_ediv (by norm_num : (0 : ℤ) < 2) h1.1
          rwa [show -((2 ^ (F + 1) : ℤ) * 2) = (-(2 ^ (F + 1) : ℤ)) * 2 by ring, Int.mul_ediv_cancel _ (by norm_num)] at this
        exact abs_le.mpr ⟨hlo, hhi⟩
      have hT7_bd : |acc * fi| < 2 ^ (E.w - 2) := by
        rw [abs_mul]
        calc |acc| * |fi| ≤ 2 ^ (F + 2) * 2 ^ (F + 1) := mul_le_mul hacc_bd hfi_bd (abs_nonneg _) (by positivity)
          _ = 2 ^ (2 * F + 3) := by rw [← pow_add]; ring_nf
          _ < 2 ^ (E.w - 2) := lt_of_le_of_lt (pow_le_pow_right₀ (by norm_num) (show 2 * F + 3 ≤ 2 * F + 5 by omega)) (by exact_mod_cast hF2)
      have rOut8 : τ8.reg hmOut = zenc E.w acc := by
        simp [τ8, τ7, τ6, τ5, τ4s, hIJ4.2.2.2.2.2.2.2.2.2.2.2.1, hOut]
      have s9 := den_asg_eq (E := E) (σ := τ8) (x := hmT7) (e := .bin .mul (.r hmOut) (.r hmT5)) (by simp [sf])
        (ev_zmul (ev_zr rOut8) (ev_zr (z := fi) (by simp [τ8]))) (zenc_lt _ _)
      set τ9 := τ8.set hmT7 (zenc E.w (acc * fi))
      obtain ⟨c10, s10, hc10⟩ := sdivC_den E (by omega) hmOut hmT7 fQ fH τ9 (acc * fi) (2 ^ F)
        (by simp [τ9]) (by simp [τ9, τ8, τ7, τ6, τ5, hx4.rQ]) (by positivity) hQ2
        (by simp [τ9, τ8, τ7, τ6, τ5, hx4.rH]) (by rw [abs_lt] at hT7_bd; linarith) (by rw [abs_lt] at hT7_bd; linarith)
      have htake_succ : ((List.finRange n).take (m + 1)).foldl stepF (2 ^ F : ℤ) = (acc * fi) / (2 ^ F : ℤ) := by
        have hlen : m < (List.finRange n).length := by simp [hm]
        rw [List.take_succ, List.getElem?_eq_getElem hlen, Option.toList_some, List.foldl_append]
        simp only [List.foldl_cons, List.foldl_nil, List.getElem_finRange]
        rfl
      refine ⟨_, _, den_seq s1 (den_seq s2 (den_seq s3 (den_seq (by simpa [rN3] using s4)
        (den_seq s5 (den_seq s6 (den_seq s7 (den_seq s8 (den_seq s9 s10)))))))), ?_,
        hx4.of (by simp [τ9, τ8, τ7, τ6, τ5]) (by simp [τ9, τ8, τ7, τ6, τ5])
          (by simp [τ9, τ8, τ7, τ6, τ5]) (by simp [τ9, τ8, τ7, τ6, τ5]),
        by simp [htake_succ],
        by simp [τ9, τ8, τ7, τ6, τ5, τ4s, hIJ4.2.2.1],
        by simp [τ9, τ8, τ7, τ6, τ5, τ4s, hIJ4.2.2.2.1],
        by simp [τ9, τ8, τ7, τ6, τ5, τ4s, hIJ4.2.2.2.2.1],
        by simp [τ9, τ8, τ7, τ6, τ5, τ4s, hIJ4.2.2.2.2.2.1],
        by simp [τ9, τ8, τ7, τ6, τ5, τ4s, hIJ4.2.2.2.2.2.2.1],
        by simp [τ9, τ8, τ7, τ6, τ5, τ4s, hIJ4.2.2.2.2.2.2.2.1],
        by simp [τ9, τ8, τ7, τ6, τ5, τ4s, hIJ4.2.2.2.2.2.2.2.2.1],
        by simp [τ9, τ8, τ7, τ6, τ5, τ4s, hIJ4.2.2.2.2.2.2.2.2.2.1],
        by simp [τ9, τ8, τ7, τ6, τ5, τ4s, hIJ4.2.2.2.2.2.2.2.2.2.2.2.2.1],
        by simp [τ9, τ8, τ7, τ6, τ5, τ4s, hIJ4.2.2.2.2.2.2.2.2.2.2.2.2.2]⟩
      · rw [rN3] at hc4
        simp only [ecost_bin, ecost_ld, ecost_r, ecost_k, cc_zero, cc_two]
        nlinarith only [hc4, hc6, hc8, hc10])
  rw [show σ2.reg hsN = n by simp [σ2, σ1, σ0, rN]] at hI3
  set τ4 := τ3.set hmI n
  have htake_all : (List.finRange n).take n = List.finRange n := by
    rw [List.take_of_length_le]; simp
  have hd : den E hsFNormC σ = (.ok τ4, _) :=
    den_seq d0 (den_seq d1 (den_seq d2 (by simpa [σ2, σ1, σ0, rN] using d3)))
  refine ⟨τ4, _, hd, ?_, ?_,
    fun y hy => den_frame hsFNormC σ _ (by rw [hd]) y hy,
    by simpa [τ4] using hI3.2.2.2.2.2.2.2.2.2.2.1,
    by simpa [τ4] using hI3.2.2.2.2.2.2.2.2.2.2.2⟩
  · simp only [σ2, σ1, σ0, St.set_reg, show hsN ≠ hsTwo from by decide, show hsN ≠ hmT8 from by decide,
      show hsN ≠ hmOut from by decide, if_false, rN] at hc3
    simp only [ecost_bin, ecost_r, ecost_k, cc_one, cc_two]
    nlinarith only [hc3]
  · simp only [τ4, St.set_reg, show hmOut ≠ hmI from by decide, if_false, hI3.2.1, htake_all]
    rfl

/-- Prefix magnitude bound for `jcQ` fold (`≤ 2^(F + 1)` in both components). -/
private lemma jcQ_take_bd {n : ℕ} (F P t k : ℕ) (hF8 : 8 ≤ F) (h30F : 30 * F ≤ 2 ^ F)
    (φ : Fin n → ℕ) (w : Fin n → ℕ) (hD : ((n : ℝ) + 1) * (60 * (F : ℝ) + 6) / 2 ^ F ≤ 1) (m : ℕ) :
    let init := eeF F F P ((P - (k * t) % P) % P)
    let step := fun acc (i : Fin n) =>
      let ang := (φ i % Qmod n) * (2 ^ F / Qmod n) + ((k * w i) % P) * 2 ^ F / P
      cmulF F acc (hlfF F (expA F F (ang % 2 ^ F)))
    let z := ((List.finRange n).take m).foldl step init
    |z.1| ≤ 2 ^ (F + 1) ∧ |z.2| ≤ 2 ^ (F + 1) := by
  intro init step
  have h2F : (0 : ℝ) < 2 ^ F := by positivity
  set δ : ℝ := (60 * (F : ℝ) + 6) / 2 ^ F
  have hδ0 : 0 ≤ δ := by positivity
  have hgen : ∀ (l : List (Fin n)), l.length ≤ n →
      ∃ U : ℂ, ‖U‖ ≤ 1 ∧ ‖toC F (l.foldl step init) - U‖ ≤ ((l.length : ℝ) + 1) * δ := by
    intro l; induction l using List.reverseRecOn with
    | nil =>
      intro _
      refine ⟨cis1 ((((P - (k * t) % P) % P * 2 ^ F / P : ℕ) : ℝ) / 2 ^ F), le_of_eq (norm_cis1 _), ?_⟩
      have h1 := expA_err F hF8 F ((P - (k * t) % P) % P * 2 ^ F / P) h30F
      refine h1.trans ?_
      dsimp only [δ]; simp only [List.length_nil, Nat.cast_zero, zero_add, one_mul]
      exact div_le_div_of_nonneg_right (by linarith) h2F.le
    | append_singleton l i ih =>
      intro hlen
      rw [List.length_append, List.length_singleton] at hlen
      obtain ⟨U, hU, herr⟩ := ih (by omega)
      rw [List.foldl_append, List.foldl_cons, List.foldl_nil, List.length_append, List.length_singleton]
      set p := l.foldl step init
      set ang := (φ i % Qmod n) * (2 ^ F / Qmod n) + ((k * w i) % P) * 2 ^ F / P
      set G : ℂ := (1 + cis1 (((ang % 2 ^ F : ℕ) : ℝ) / 2 ^ F)) / 2
      have hG : ‖G‖ ≤ 1 := by
        dsimp only [G]; rw [norm_div, Complex.norm_two]
        have := norm_add_le (1 : ℂ) (cis1 (((ang % 2 ^ F : ℕ) : ℝ) / 2 ^ F))
        rw [norm_one, norm_cis1] at this; linarith
      have he1 : ((l.length : ℝ) + 1) * δ ≤ 1 := by
        have : ((l.length : ℝ) + 1) ≤ (n : ℝ) + 1 := by exact_mod_cast (show l.length + 1 ≤ n + 1 by omega)
        have hD' : ((n : ℝ) + 1) * δ ≤ 1 := by dsimp only [δ]; rwa [← mul_div_assoc]
        exact (mul_le_mul_of_nonneg_right this hδ0).trans hD'
      have hq_err : ‖toC F (hlfF F (expA F F (ang % 2 ^ F))) - G‖ ≤ (30 * (F : ℝ) + 2) / 2 ^ F := by
        have h1 := hlfF_err F (expA F F (ang % 2 ^ F)) (cis1 (((ang % 2 ^ F : ℕ) : ℝ) / 2 ^ F))
        have h2 := expA_err F hF8 F (ang % 2 ^ F) h30F
        have h3 : (30 * (F : ℝ) / 2 ^ F) / 2 + 1 / 2 ^ F ≤ (30 * (F : ℝ) + 2) / 2 ^ F := by
          have heq : (30 * (F : ℝ) / 2 ^ F) / 2 + 1 / 2 ^ F = (15 * (F : ℝ) + 1) / 2 ^ F := by ring
          rw [heq]; exact div_le_div_of_nonneg_right (by linarith) h2F.le
        dsimp only [G]; linarith
      have hcm := cmulF_err F p (hlfF F (expA F F (ang % 2 ^ F)))
      have hp_norm : ‖toC F p‖ ≤ 2 := by
        have := norm_sub_norm_le (toC F p) U; linarith
      refine ⟨U * G, by rw [norm_mul]; exact mul_le_one₀ hU (norm_nonneg _) hG, ?_⟩
      have hsp : toC F (cmulF F p (hlfF F (expA F F (ang % 2 ^ F)))) - U * G =
          (toC F (cmulF F p (hlfF F (expA F F (ang % 2 ^ F)))) - toC F p * toC F (hlfF F (expA F F (ang % 2 ^ F)))) +
          ((toC F p - U) * G + toC F p * (toC F (hlfF F (expA F F (ang % 2 ^ F))) - G)) := by ring
      change ‖toC F (cmulF F p (hlfF F (expA F F (ang % 2 ^ F)))) - U * G‖ ≤ _
      rw [hsp]
      refine (norm_add_le _ _).trans ((add_le_add hcm (norm_add_le _ _)).trans ?_)
      have ht1 : ‖(toC F p - U) * G‖ ≤ ((l.length : ℝ) + 1) * δ := by
        rw [norm_mul]; exact (mul_le_of_le_one_right (norm_nonneg _) hG).trans herr
      have ht2 : ‖toC F p * (toC F (hlfF F (expA F F (ang % 2 ^ F))) - G)‖ ≤ 2 * ((30 * (F : ℝ) + 2) / 2 ^ F) := by
        rw [norm_mul]; exact mul_le_mul hp_norm hq_err (norm_nonneg _) (by norm_num)
      have hsum : 2 / (2 : ℝ) ^ F + 2 * ((30 * (F : ℝ) + 2) / 2 ^ F) = δ := by dsimp only [δ]; ring
      push_cast; linarith
  obtain ⟨U, hU, herr⟩ := hgen ((List.finRange n).take m) (by simp)
  have h1 : ((((List.finRange n).take m).length : ℝ) + 1) * δ ≤ 1 := by
    have : (((List.finRange n).take m).length : ℝ) + 1 ≤ (n : ℝ) + 1 := by
      have : ((List.finRange n).take m).length ≤ n := by simp
      exact_mod_cast (show ((List.finRange n).take m).length + 1 ≤ n + 1 by omega)
    have hD' : ((n : ℝ) + 1) * δ ≤ 1 := by dsimp only [δ]; rwa [← mul_div_assoc]
    exact (mul_le_mul_of_nonneg_right this hδ0).trans hD'
  exact comp_bd F _ U (herr.trans h1) hU

theorem hsJcQC_den (σ : St) {n : ℕ} (F P t k : ℕ) (wt : Fin n → ℕ) (φ : Fin n → ZMod (Qmod n))
    (hx : FixH E σ F F) (hT : TabP E 9 10 F F σ)
    (hAF : E.A * (F + 2) ≤ 2 ^ (E.w - 1)) (hAn : E.A * (n + 2) ≤ 2 ^ (E.w - 1))
    (hP : 0 < P) (hkP : k < P) (htP : t < P) (hPP : P * P < 2 ^ E.w) (hPF : P * 2 ^ F < 2 ^ E.w)
    (hQdiv : Qmod n ∣ 2 ^ F) (hD : ((n : ℝ) + 1) * (60 * (F : ℝ) + 6) / 2 ^ F ≤ 1)
    (rN : σ.reg hsN = n) (rP : σ.reg hsP = P) (rTgt : σ.reg hsTgt = t) (rK : σ.reg hmK = k)
    (rQmod : σ.reg hsQmod = Qmod n) (rQSh : σ.reg hsQShift = 2 ^ F / Qmod n)
    (hWt : ∀ i : Fin n, σ.arr 2 i.val = wt i % P)
    (hPhi : ∀ i : Fin n, σ.arr aHsPhi i.val = (φ i).val) :
    ∃ τ c, den E hsJcQC σ = (.ok τ, c) ∧ c ≤ (n + 1) * (120 * F + 220) ∧
      τ.reg hmR1 = zenc E.w (jcQ F F P (Qmod n) t k (fun i => (φ i).val) wt).1 ∧
      τ.reg hmR2 = zenc E.w (jcQ F F P (Qmod n) t k (fun i => (φ i).val) wt).2 ∧
      (∀ y, y ∉ wr hsJcQC → τ.reg y = σ.reg y) ∧ τ.arr = σ.arr ∧ τ.pos = σ.pos := by
  have hw := hx.hw
  have hF8 := hx.hF
  have h2w : 2 < 2 ^ E.w := lt_of_lt_of_le (by norm_num : 2 < 2 ^ 2) (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hQlt : 2 ^ F < 2 ^ E.w := Nat.pow_lt_pow_right (by norm_num) (by omega)
  have hPw : P < 2 ^ E.w := lt_of_le_of_lt (Nat.le_mul_of_pos_right P hP) hPP
  have hNw : n < 2 ^ E.w := by
    have h1 : (n : ℝ) ≤ (2 : ℝ) ^ F := by
      have : ((n : ℝ) + 1) * 1 ≤ ((n : ℝ) + 1) * (60 * (F : ℝ) + 6) := by nlinarith
      rw [div_le_one (by positivity)] at hD; linarith
    have h2 : n ≤ 2 ^ F := by exact_mod_cast h1
    omega
  have hQmod_le : Qmod n ≤ 2 ^ F := Nat.le_of_dvd (by positivity) hQdiv
  have hQmod_w : Qmod n < 2 ^ E.w := lt_of_le_of_lt hQmod_le hQlt
  have hQSh_w : 2 ^ F / Qmod n < 2 ^ E.w := lt_of_le_of_lt (Nat.div_le_self _ _) hQlt
  have hKeepE : ∀ v ∈ [fF, fQ, fH, fL, j2, hsN, hsP, hsQmod, hsQShift, hmK, hmR1, hmR2, hmI],
      v ∉ wr (expC 9 10) := by simp [wr, expC, expB, cmulC, sdivC]
  -- Prelude: `j2 := 2`, `hmT1 := (P - (k * t) % P) % P`, `ey := hmT1 * 2^F / P`, `expC 9 10`, `hmR1/2 := ez1/2`
  have d0 := den_asg_eq (E := E) (σ := σ) (x := j2) (by simp [sf]) (ev_k h2w) h2w
  set σ0 := σ.set j2 2
  have hkt_lt : k * t < 2 ^ E.w := lt_of_le_of_lt (Nat.mul_le_mul hkP.le htP.le) hPP
  set x0 := (P - (k * t) % P) % P
  have hx0P : x0 < P := Nat.mod_lt _ hP
  have eT1 : ev E σ0 (.bin .rem (.bin .sub (.r hsP) (.bin .rem (.bin .mul (.r hmK) (.r hsTgt)) (.r hsP))) (.r hsP)) = x0 :=
    ev_rem (ev_sub (ev_r' (by simp [σ0, rP]) hPw)
      (ev_rem (ev_mul (ev_r' (by simp [σ0, rK]) (by omega)) (ev_r' (by simp [σ0, rTgt]) (by omega)) hkt_lt)
        (ev_r' (by simp [σ0, rP]) hPw)) (Nat.mod_lt _ hP).le hPw) (ev_r' (by simp [σ0, rP]) hPw)
  have d1 := den_asg_eq (E := E) (σ := σ0) (x := hmT1) (by simp [sf]) eT1 (by omega)
  set σ1 := σ0.set hmT1 x0
  have hx0F : x0 * 2 ^ F < 2 ^ E.w := lt_of_le_of_lt (Nat.mul_le_mul_right _ hx0P.le) hPF
  have d2 := den_asg_eq (E := E) (σ := σ1) (x := ey) (e := .bin .div (.bin .mul (.r hmT1) (.r fQ)) (.r hsP)) (by simp [sf])
    (ev_div (ev_mul (ev_r' (by simp [σ1]) (by omega)) (ev_r' (by simp [σ1, σ0, hx.rQ]) hQlt) hx0F)
      (ev_r' (by simp [σ1, σ0, rP]) hPw)) (lt_of_le_of_lt (Nat.div_le_self _ _) hx0F)
  set σ2 := σ1.set ey (x0 * 2 ^ F / P)
  have hx2 : FixH E σ2 F F := hx.of (by simp [σ2, σ1, σ0]) (by simp [σ2, σ1, σ0]) (by simp [σ2, σ1, σ0]) (by simp [σ2, σ1, σ0])
  obtain ⟨σ3, c3, d3, hc3, h31, h32, hFr3, hArr3, hPos3⟩ :=
    expC_den E σ2 9 10 F F (x0 * 2 ^ F / P) hx2 (hT.of_arr (by simp [σ2, σ1, σ0])) hAF (by simp [σ2]) (lt_of_le_of_lt (Nat.div_le_self _ _) hx0F)
  have f3 : ∀ v ∈ [fF, fQ, fH, fL, j2, hsN, hsP, hsQmod, hsQShift, hmK, hmR1, hmR2, hmI], σ3.reg v = σ2.reg v :=
    fun v hv => hFr3 v (hKeepE v hv)
  have d4 := den_asg_eq (E := E) (σ := σ3) (x := hmR1) (e := .r ez1) (by simp [sf]) (ev_zr h31) (zenc_lt _ _)
  set σ4 := σ3.set hmR1 (zenc E.w (eeF F F P x0).1)
  have d5 := den_asg_eq (E := E) (σ := σ4) (x := hmR2) (e := .r ez2) (by simp [sf])
    (ev_zr (z := (eeF F F P x0).2) (by simp [σ4, h32, eeF])) (zenc_lt _ _)
  set σ5 := σ4.set hmR2 (zenc E.w (eeF F F P x0).2)
  let init := eeF F F P x0
  let step : ℤ × ℤ → Fin n → ℤ × ℤ := fun acc i =>
    let ang := ((φ i).val % Qmod n) * (2 ^ F / Qmod n) + ((k * wt i) % P) * 2 ^ F / P
    cmulF F acc (hlfF F (expA F F (ang % 2 ^ F)))
  let bI : Cm :=
    .seq (.asg hmT2 (.bin .rem (.bin .mul (.r hmK) (.ld 2 (.r hmI))) (.r hsP)))
    (.seq (.asg hmAng (.bin .add
            (.bin .mul (.bin .rem (.ld aHsPhi (.r hmI)) (.r hsQmod)) (.r hsQShift))
            (.bin .div (.bin .mul (.r hmT2) (.r fQ)) (.r hsP))))
    (.seq (.asg ey (.bin .rem (.r hmAng) (.r fQ)))
    (.seq (expC 9 10)
    (.seq hlfC
          (cmulC hmR1 hmR2 ez1 ez2 hmM1 hmM2)))))
  let I : ℕ → St → Prop := fun m τ =>
    FixH E τ F F ∧ τ.reg j2 = 2 ∧ τ.reg hsN = n ∧ τ.reg hsP = P ∧ τ.reg hmK = k ∧
    τ.reg hsQmod = Qmod n ∧ τ.reg hsQShift = 2 ^ F / Qmod n ∧
    τ.reg hmR1 = zenc E.w (((List.finRange n).take m).foldl step init).1 ∧
    τ.reg hmR2 = zenc E.w (((List.finRange n).take m).foldl step init).2 ∧
    τ.arr = σ.arr ∧ τ.pos = σ.pos
  have rN5 : σ5.reg hsN = n := by simp [σ5, σ4, f3 hsN (by simp), σ2, σ1, σ0, rN]
  have hx5 : FixH E σ5 F F := hx2.of (by simp [σ5, σ4, f3 fF (by simp)]) (by simp [σ5, σ4, f3 fQ (by simp)])
    (by simp [σ5, σ4, f3 fH (by simp)]) (by simp [σ5, σ4, f3 fL (by simp)])
  obtain ⟨τ6, c6, d6, hc6, hI6⟩ := rep_inv (E := E) (s := bI) (c := hmI) (n := hsN) (σ := σ5)
    (by rw [rN5]; exact hNw) (120 * F + 210) I
    ⟨hx5, by simp [σ5, σ4, f3 j2 (by simp), σ2, σ1, σ0], rN5,
      by simp [σ5, σ4, f3 hsP (by simp), σ2, σ1, σ0, rP],
      by simp [σ5, σ4, f3 hmK (by simp), σ2, σ1, σ0, rK],
      by simp [σ5, σ4, f3 hsQmod (by simp), σ2, σ1, σ0, rQmod],
      by simp [σ5, σ4, f3 hsQShift (by simp), σ2, σ1, σ0, rQSh],
      by simp [σ5, σ4, init], by simp [σ5, init],
      by simp [σ5, σ4, hArr3, σ2, σ1, σ0], by simp [σ5, σ4, hPos3, σ2, σ1, σ0]⟩ (by
      intro m hm τ ⟨hxτ, r2τ, rNτ, rPτ, rKτ, rQmτ, rQsτ, r1τ, r2rτ, hArrτ, hPosτ⟩
      rw [rN5] at hm
      set ii : Fin n := ⟨m, hm⟩
      set τ0 := τ.set hmI m
      have hAm : E.A * (m + 1) ≤ 2 ^ (E.w - 1) := le_trans (Nat.mul_le_mul_left _ (by omega)) hAn
      have hm_lt : m < 2 ^ E.w := by omega
      have hwt_m : τ0.arr 2 m = wt ii % P := by rw [show τ0.arr = σ.arr from hArrτ]; exact hWt ii
      have hphi_m : τ0.arr aHsPhi m = (φ ii).val := by rw [show τ0.arr = σ.arr from hArrτ]; exact hPhi ii
      have hkwt : k * (wt ii % P) < 2 ^ E.w := lt_of_le_of_lt (Nat.mul_le_mul hkP.le (Nat.mod_lt _ hP).le) hPP
      have hx_eq : (k * (wt ii % P)) % P = (k * wt ii) % P := by rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
      set x := (k * wt ii) % P
      have hxP : x < P := Nat.mod_lt _ hP
      have eI0 : ev E τ0 (.r hmI) = m := ev_r' (by simp [τ0]) hm_lt
      have eT2 : ev E τ0 (.bin .rem (.bin .mul (.r hmK) (.ld 2 (.r hmI))) (.r hsP)) = x := by
        rw [← hx_eq]
        exact ev_rem (ev_mul (ev_r' (by simp [τ0, rKτ]) (by omega))
          (by rw [ev_ld eI0, hwt_m]) hkwt) (ev_r' (by simp [τ0, rPτ]) hPw)
      have s1 := den_asg_eq (E := E) (σ := τ0) (x := hmT2)
        (by simp [sf, eI0, hAm]) eT2 (by omega)
      set τ1 := τ0.set hmT2 x
      set ang := ((φ ii).val % Qmod n) * (2 ^ F / Qmod n) + x * 2 ^ F / P
      have hqpart_le : ((φ ii).val % Qmod n) * (2 ^ F / Qmod n) ≤ 2 ^ F := by
        calc ((φ ii).val % Qmod n) * (2 ^ F / Qmod n)
            ≤ Qmod n * (2 ^ F / Qmod n) := Nat.mul_le_mul_right _ (Nat.mod_lt _ (NeZero.pos _)).le
          _ = 2 ^ F := Nat.mul_div_cancel' hQdiv
      have hxpart_lt : x * 2 ^ F < 2 ^ E.w := lt_of_le_of_lt (Nat.mul_le_mul_right _ hxP.le) hPF
      have hxdiv_le : x * 2 ^ F / P ≤ 2 ^ F := Nat.div_le_of_le_mul (Nat.mul_le_mul_right _ hxP.le)
      have hang_w : ang < 2 ^ E.w := by
        have : 2 * 2 ^ F = 2 ^ (F + 1) := by rw [pow_succ']
        have : 2 ^ (F + 1) < 2 ^ E.w := Nat.pow_lt_pow_right (by norm_num) (by omega)
        omega
      have eI1 : ev E τ1 (.r hmI) = m := ev_r' (by simp [τ1, τ0]) hm_lt
      have eAng : ev E τ1 (.bin .add
          (.bin .mul (.bin .rem (.ld aHsPhi (.r hmI)) (.r hsQmod)) (.r hsQShift))
          (.bin .div (.bin .mul (.r hmT2) (.r fQ)) (.r hsP))) = ang := by
        refine ev_add (ev_mul (ev_rem (by rw [ev_ld eI1]; exact hphi_m)
          (ev_r' (by simp [τ1, τ0, rQmτ]) hQmod_w)) (ev_r' (by simp [τ1, τ0, rQsτ]) hQSh_w) (by omega))
          (ev_div (ev_mul (ev_r' (by simp [τ1]) (by omega)) (ev_r' (by simp [τ1, τ0, hxτ.rQ]) hQlt) hxpart_lt)
            (ev_r' (by simp [τ1, τ0, rPτ]) hPw)) hang_w
      have s2 := den_asg_eq (E := E) (σ := τ1) (x := hmAng)
        (by simp [sf, eI1, hAm]) eAng hang_w
      set τ2 := τ1.set hmAng ang
      have hmod_lt : ang % 2 ^ F < 2 ^ E.w := lt_trans (Nat.mod_lt _ (by positivity)) hQlt
      have s3 := den_asg_eq (E := E) (σ := τ2) (x := ey) (e := .bin .rem (.r hmAng) (.r fQ)) (by simp [sf])
        (ev_rem (ev_r' (by simp [τ2]) hang_w) (ev_r' (by simp [τ2, τ1, τ0, hxτ.rQ]) hQlt)) hmod_lt
      set τ3 := τ2.set ey (ang % 2 ^ F)
      have hx3 : FixH E τ3 F F := hxτ.of (by simp [τ3, τ2, τ1, τ0]) (by simp [τ3, τ2, τ1, τ0]) (by simp [τ3, τ2, τ1, τ0]) (by simp [τ3, τ2, τ1, τ0])
      obtain ⟨τ4, c4, s4, hc4, h41, h42, hFr4, hArr4, hPos4⟩ :=
        expC_den E τ3 9 10 F F (ang % 2 ^ F) hx3 (hT.of_arr (by simp [τ3, τ2, τ1, τ0, hArrτ])) hAF (by simp [τ3]) hmod_lt
      have f4 : ∀ v ∈ [fF, fQ, fH, fL, j2, hsN, hsP, hsQmod, hsQShift, hmK, hmR1, hmR2, hmI], τ4.reg v = τ3.reg v :=
        fun v hv => hFr4 v (hKeepE v hv)
      obtain ⟨gb1, gb2⟩ := expA_bd F hF8 F (ang % 2 ^ F) hx.hL
      obtain ⟨τ5, c5, s5, hc5, h51, h52, hFr5, hArr5, hPos5⟩ :=
        hlfC_den E τ4 F (expA F F (ang % 2 ^ F)) hw
          (by rw [f4 fQ (by simp)]; simp [τ3, τ2, τ1, τ0, hxτ.rQ])
          (by rw [f4 fH (by simp)]; simp [τ3, τ2, τ1, τ0, hxτ.rH])
          (by rw [f4 j2 (by simp)]; simp [τ3, τ2, τ1, τ0, r2τ]) h41 h42 gb1 gb2
      have g5 : ∀ v ∈ [fF, fQ, fH, fL, j2, hsN, hsP, hsQmod, hsQShift, hmK, hmR1, hmR2, hmI], τ5.reg v = τ4.reg v := by
        intro v hv; apply hFr5 <;> (simp at hv; omega)
      obtain ⟨hb1', hb2'⟩ := hlf_bd F _ gb1 gb2
      obtain ⟨pb1, pb2⟩ := jcQ_take_bd F P t k hF8 hx.hL (fun i => (φ i).val) wt hD m
      obtain ⟨c6p, s6, hc6p⟩ := cmulC_den E τ5 hmR1 hmR2 ez1 ez2 hmM1 hmM2 F
        (((List.finRange n).take m).foldl step init) (hlf F (expA F F (ang % 2 ^ F))) hw
        (by rw [g5 fQ (by simp), f4 fQ (by simp)]; simp [τ3, τ2, τ1, τ0, hxτ.rQ])
        (by rw [g5 fH (by simp), f4 fH (by simp)]; simp [τ3, τ2, τ1, τ0, hxτ.rH])
        (by rw [g5 hmR1 (by simp), f4 hmR1 (by simp)]; simp [τ3, τ2, τ1, τ0, r1τ])
        (by rw [g5 hmR2 (by simp), f4 hmR2 (by simp)]; simp [τ3, τ2, τ1, τ0, r2rτ])
        h51 h52 pb1 pb2 hb1' hb2'
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide)
      have htake_succ : ((List.finRange n).take (m + 1)).foldl step init =
          cmulF F (((List.finRange n).take m).foldl step init) (hlf F (expA F F (ang % 2 ^ F))) := by
        have hlen : m < (List.finRange n).length := by simp [hm]
        rw [List.take_succ, List.getElem?_eq_getElem hlen, Option.toList_some, List.foldl_append]
        simp only [List.foldl_cons, List.foldl_nil, List.getElem_finRange]
        rfl
      refine ⟨_, _, den_seq s1 (den_seq s2 (den_seq s3 (den_seq s4 (den_seq s5 s6)))), ?_,
        hx3.of (by simp [g5 fF (by simp), f4 fF (by simp)]) (by simp [g5 fQ (by simp), f4 fQ (by simp)])
          (by simp [g5 fH (by simp), f4 fH (by simp)]) (by simp [g5 fL (by simp), f4 fL (by simp)]),
        by simp [g5 j2 (by simp), f4 j2 (by simp), τ3, τ2, τ1, τ0, r2τ],
        by simp [g5 hsN (by simp), f4 hsN (by simp), τ3, τ2, τ1, τ0, rNτ],
        by simp [g5 hsP (by simp), f4 hsP (by simp), τ3, τ2, τ1, τ0, rPτ],
        by simp [g5 hmK (by simp), f4 hmK (by simp), τ3, τ2, τ1, τ0, rKτ],
        by simp [g5 hsQmod (by simp), f4 hsQmod (by simp), τ3, τ2, τ1, τ0, rQmτ],
        by simp [g5 hsQShift (by simp), f4 hsQShift (by simp), τ3, τ2, τ1, τ0, rQsτ],
        by simp [htake_succ], by simp [htake_succ],
        by simp [hArr5, hArr4, τ3, τ2, τ1, τ0, hArrτ],
        by simp [hPos5, hPos4, τ3, τ2, τ1, τ0, hPosτ]⟩
      · simp only [ecost_bin, ecost_ld, ecost_r]; omega)
  set τ7 := τ6.set hmI n
  rw [rN5] at hI6
  have htake_all : (List.finRange n).take n = List.finRange n := by
    rw [List.take_of_length_le]; simp
  have hd : den E hsJcQC σ = (.ok τ7, _) :=
    den_seq d0 (den_seq d1 (den_seq d2 (den_seq d3 (den_seq d4 (den_seq d5 (by simpa [rN5] using d6))))))
  refine ⟨τ7, _, hd, ?_, ?_, ?_,
    fun y hy => den_frame hsJcQC σ _ (by rw [hd]) y hy,
    by simpa [τ7] using hI6.2.2.2.2.2.2.2.2.2.1,
    by simpa [τ7] using hI6.2.2.2.2.2.2.2.2.2.2⟩
  · rw [rN5] at hc6
    simp only [ecost_bin, ecost_r, ecost_k, cc_two]
    nlinarith only [hc6, hc3]
  · simp only [τ7, St.set_reg, show hmR1 ≠ hmI from by decide, if_false, hI6.2.2.2.2.2.2.2.1, htake_all]
    rfl
  · simp only [τ7, St.set_reg, show hmR2 ≠ hmI from by decide, if_false, hI6.2.2.2.2.2.2.2.2.1, htake_all]
    rfl

theorem hsClassIdxC_den (σ : St) (F D Zpow : ℕ) (z1 : ℤ) (hF : 1 ≤ F) (hw : 2 * F + 6 ≤ E.w)
    (rF : σ.reg hsF = F) (rD : σ.reg hsDCls = D) (rZp : σ.reg hsZpow = Zpow)
    (rH : σ.reg fH = 2 ^ (E.w - 1)) (rOut : σ.reg hmOut = zenc E.w z1)
    (hZpow_pos : 0 < Zpow) (hZpow_w : Zpow < 2 ^ E.w) (hDw : D < 2 ^ E.w)
    (hz_bd : |z1| ≤ 2 ^ (F + 2)) (hLog : Nat.log2 (z1.natAbs ^ 2 / Zpow) ≤ 2 * F) :
    ∃ τ c, den E hsClassIdxC σ = (.ok τ, c) ∧ c ≤ 40 * F + 60 ∧
      τ.reg hmCls = classIdx D Zpow (z1, 0) ∧
      (∀ y, y ∉ wr hsClassIdxC → τ.reg y = σ.reg y) ∧ τ.arr = σ.arr ∧ τ.pos = σ.pos := by
  have h2F_lt : 2 ^ (F + 2) < 2 ^ (E.w - 1) := Nat.pow_lt_pow_right (by norm_num) (by omega)
  have h1z : -2 ^ (E.w - 1) < z1 := by
    have : (2 : ℤ) ^ (F + 2) < 2 ^ (E.w - 1) := by exact_mod_cast h2F_lt
    rw [abs_le] at hz_bd; linarith
  have h2z : z1 < 2 ^ (E.w - 1) := by
    have : (2 : ℤ) ^ (F + 2) < 2 ^ (E.w - 1) := by exact_mod_cast h2F_lt
    rw [abs_le] at hz_bd; linarith
  obtain ⟨c1, d1, hc1⟩ := hsZabsC_den E σ hmT1 hmOut z1 (by omega) rOut rH h1z h2z
  set σ1 := σ.set hmT1 z1.natAbs
  have hna_le : z1.natAbs ≤ 2 ^ (F + 2) := by
    have : (z1.natAbs : ℤ) = |z1| := Int.natCast_natAbs z1
    exact_mod_cast (this ▸ hz_bd)
  have hsq_lt : z1.natAbs * z1.natAbs < 2 ^ E.w := by
    calc z1.natAbs * z1.natAbs ≤ 2 ^ (F + 2) * 2 ^ (F + 2) := Nat.mul_le_mul hna_le hna_le
      _ = 2 ^ (2 * F + 4) := by rw [← pow_add]; ring_nf
      _ < 2 ^ E.w := Nat.pow_lt_pow_right (by norm_num) (by omega)
  have hq_lt : z1.natAbs * z1.natAbs / Zpow < 2 ^ E.w := lt_of_le_of_lt (Nat.div_le_self _ _) hsq_lt
  have hna_lt : z1.natAbs < 2 ^ E.w := lt_of_le_of_lt hna_le (Nat.pow_lt_pow_right (by norm_num) (by omega))
  have d2 := den_asg_eq (E := E) (σ := σ1) (x := hmT2) (e := .bin .div (.bin .mul (.r hmT1) (.r hmT1)) (.r hsZpow)) (by simp [sf])
    (ev_div (ev_mul (ev_r' (by simp [σ1]) hna_lt) (ev_r' (by simp [σ1]) hna_lt) hsq_lt)
      (ev_r' (by simp [σ1, rZp]) hZpow_w)) hq_lt
  set σ2 := σ1.set hmT2 (z1.natAbs * z1.natAbs / Zpow)
  have h2Fw : 2 * F + 1 < 2 ^ E.w := by
    have h1 : F < 2 ^ F := Nat.lt_two_pow_self
    have h2 : 2 ^ (F + 2) = 4 * 2 ^ F := by rw [pow_add]; ring
    have h3 : 2 ^ (F + 2) < 2 ^ E.w := Nat.pow_lt_pow_right (by norm_num) (by omega)
    omega
  have d3 := den_asg_eq (E := E) (σ := σ2) (x := hmLim) (e := .bin .mul (.k 2) (.r hsF)) (by simp [sf])
    (ev_mul (ev_k (by omega)) (ev_r' (show σ2.reg hsF = F by simp [σ2, σ1, rF]) (by omega)) (by omega)) (by omega)
  set σ3 := σ2.set hmLim (2 * F)
  obtain ⟨σ4, c4, d4, hc4, hlg4, hFr4, hArr4, hPos4⟩ :=
    hsLog2C_den E σ3 hmT2 hmCls hmI hmLim (z1.natAbs ^ 2 / Zpow) (2 * F)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by omega)
      (by simp [σ3, σ2, sq]) (by simp [σ3]) (by simpa [sq] using hq_lt) h2Fw hLog
  have rD4 : σ4.reg hsDCls = D := by rw [hFr4 hsDCls (by decide) (by decide)]; simp [σ3, σ2, σ1, rD]
  have hlg_lt : Nat.log2 (z1.natAbs ^ 2 / Zpow) < 2 ^ E.w := by omega
  by_cases hlt : D < Nat.log2 (z1.natAbs ^ 2 / Zpow)
  · have d5 := den_asg_eq (E := E) (σ := σ4) (x := hmCls) (by simp [sf]) (ev_r' rD4 hDw) hDw
    have hd : den E hsClassIdxC σ = (.ok (σ4.set hmCls D), _) :=
      den_seq d1 (den_seq d2 (den_seq d3 (den_seq d4
        (by rw [den_ite_lt (by simp [sf]) (by simp [sf]) (ev_r' rD4 hDw) (ev_r' hlg4 hlg_lt) hlt, d5]))))
    refine ⟨_, _, hd, by simp [ecost_bin, ecost_r, ecost_k, cc_two]; omega,
      by simp [classIdx, Nat.min_eq_left hlt.le],
      fun y hy => den_frame hsClassIdxC σ _ (by rw [hd]) y hy,
      by simp [hArr4, σ3, σ2, σ1], by simp [hPos4, σ3, σ2, σ1]⟩
  · have hd : den E hsClassIdxC σ = (.ok σ4, _) :=
      den_seq d1 (den_seq d2 (den_seq d3 (den_seq d4
        (by rw [den_ite_ge (by simp [sf]) (by simp [sf]) (ev_r' rD4 hDw) (ev_r' hlg4 hlg_lt) hlt]; rfl))))
    refine ⟨_, _, hd, by simp [den, ecost_bin, ecost_r, ecost_k, cc_two]; omega,
      by simp [classIdx, hlg4, Nat.min_eq_right (Nat.le_of_not_lt hlt)],
      fun y hy => den_frame hsClassIdxC σ _ (by rw [hd]) y hy,
      by simp [hArr4, σ3, σ2, σ1], by simp [hPos4, σ3, σ2, σ1]⟩

end

end SS.Fast.Impl.HL

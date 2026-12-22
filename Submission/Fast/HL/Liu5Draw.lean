import Submission.Fast.HL.AlPick
import Submission.Fast.Liu5.DrawTrial
import Submission.Fast.HL.WfB

/-!
# Liu §5 Word-RAM Register/Array Map & Per-Trial Draw (`HL/Liu5Draw.lean`)

1. Defines the conflict-free register map (`1400..1499`, `1600..1650`) and array map (`100..125`)
   for all Liu §5 Word-RAM routines (`Liu5Dict`, `Liu5Draw`, `Liu5Signed`, `Liu5Side`, `Liu5Join`,
   `Liu5Stage`, `Liu5Dec`).
2. Implements `l5DrawC`: runs `pickC aL5Pick` (reusing `HL/AlPick.lean`) for an `m₁`-subset of
   `range m`, followed by two `unifC` calls (reusing `HL/Samp.lean` + `p2C`) for `a0 ∈ range (P-1)`
   and `s0 ∈ range P`.
3. Proves `l5DrawC_den`: exact bit-for-bit and random-tape-position equivalence with
   `runP (l5DrawTrial P m m₁ Ka) ρw σ.pos`.
-/

open Finset SS.Prob SS.Prob.Prog SS.Fast SS.Fast.Liu5

namespace SS.Fast.Impl.HL

/-! ## 1. Conflict-Free Register & Array Map for Liu §5 -/

-- Persistent Liu §5 registers (1400..1425)
scoped notation "l5N"      => (1400 : ℕ)
scoped notation "l5m"      => (1401 : ℕ)
scoped notation "l5f"      => (1402 : ℕ)
scoped notation "l5P"      => (1403 : ℕ)
scoped notation "l5Ka"     => (1404 : ℕ)
scoped notation "l5LcP"    => (1405 : ℕ)
scoped notation "l5Cap"    => (1406 : ℕ)
scoped notation "l5Wtot"   => (1407 : ℕ)
scoped notation "l5RM"     => (1408 : ℕ)
scoped notation "l5RA"     => (1409 : ℕ)
scoped notation "l5RB"     => (1410 : ℕ)
scoped notation "l5NM"     => (1411 : ℕ)
scoped notation "l5NA"     => (1412 : ℕ)
scoped notation "l5NB"     => (1413 : ℕ)
scoped notation "l5PowM"   => (1414 : ℕ)
scoped notation "l5PowF"   => (1415 : ℕ)
scoped notation "l5Tgt"    => (1416 : ℕ)
scoped notation "l5Tot"    => (1417 : ℕ)
scoped notation "l5Fnd"    => (1418 : ℕ)
scoped notation "l5LogCap" => (1419 : ℕ)
scoped notation "l5LogM"   => (1420 : ℕ)
scoped notation "l5LogExt" => (1421 : ℕ)

-- Per-trial draw outputs (1440..1443)
scoped notation "l5M1"     => (1440 : ℕ)
scoped notation "l5A0"     => (1441 : ℕ)
scoped notation "l5S0"     => (1442 : ℕ)
scoped notation "l5DrOK"   => (1443 : ℕ)

-- Per-layer parameters (1444..1458)
scoped notation "l5K"      => (1444 : ℕ)
scoped notation "l5m1"     => (1445 : ℕ)
scoped notation "l5m2"     => (1446 : ℕ)
scoped notation "l5j1"     => (1447 : ℕ)
scoped notation "l5j2"     => (1448 : ℕ)
scoped notation "l5e1"     => (1449 : ℕ)
scoped notation "l5e2"     => (1450 : ℕ)
scoped notation "l5LayK"   => (1451 : ℕ)
scoped notation "l5Len"    => (1452 : ℕ)
scoped notation "l5Rk"     => (1453 : ℕ)
scoped notation "l5Tr"     => (1454 : ℕ)
scoped notation "l5A"      => (1455 : ℕ)
scoped notation "l5S"      => (1456 : ℕ)
scoped notation "l5Ssh"    => (1457 : ℕ)

-- Working scratch registers (1460..1499)
scoped notation "l5I"      => (1460 : ℕ)
scoped notation "l5J"      => (1461 : ℕ)
scoped notation "l5U"      => (1462 : ℕ)
scoped notation "l5V"      => (1463 : ℕ)
scoped notation "l5X"      => (1464 : ℕ)
scoped notation "l5Y"      => (1465 : ℕ)
scoped notation "l5Z"      => (1466 : ℕ)
scoped notation "l5C"      => (1467 : ℕ)
scoped notation "l5D"      => (1468 : ℕ)
scoped notation "l5E"      => (1469 : ℕ)
scoped notation "l5G"      => (1470 : ℕ)
scoped notation "l5H"      => (1471 : ℕ)
scoped notation "l5Q"      => (1472 : ℕ)
scoped notation "l5R"      => (1473 : ℕ)
scoped notation "l5T0"     => (1474 : ℕ)
scoped notation "l5T1"     => (1475 : ℕ)
scoped notation "l5T2"     => (1476 : ℕ)
scoped notation "l5T3"     => (1477 : ℕ)
scoped notation "l5T4"     => (1478 : ℕ)
scoped notation "l5T5"     => (1479 : ℕ)
scoped notation "l5N0"     => (1480 : ℕ)
scoped notation "l5N1"     => (1481 : ℕ)
scoped notation "l5N2"     => (1482 : ℕ)
scoped notation "l5Base"   => (1483 : ℕ)
scoped notation "l5Lo1"    => (1484 : ℕ)
scoped notation "l5Hi1"    => (1485 : ℕ)
scoped notation "l5Lo2"    => (1486 : ℕ)
scoped notation "l5Hi2"    => (1487 : ℕ)
scoped notation "l5LenL"   => (1488 : ℕ)
scoped notation "l5LenR"   => (1489 : ℕ)
scoped notation "l5ExtN"   => (1490 : ℕ)
scoped notation "l5ExtCap" => (1491 : ℕ)
scoped notation "l5PowE"   => (1492 : ℕ)
scoped notation "l5SigN"   => (1493 : ℕ)
scoped notation "l5SigNxt" => (1494 : ℕ)
scoped notation "l5SigPos" => (1495 : ℕ)
scoped notation "l5SigMax" => (1496 : ℕ)
scoped notation "l5PowM1"  => (1497 : ℕ)
scoped notation "l5PowM2"  => (1498 : ℕ)
scoped notation "l5SideF"  => (1499 : ℕ)

-- Join & Dec working registers (1600..1635)
scoped notation "l5J0"     => (1600 : ℕ)
scoped notation "l5J1"     => (1601 : ℕ)
scoped notation "l5J2"     => (1602 : ℕ)
scoped notation "l5J3"     => (1603 : ℕ)
scoped notation "l5J4"     => (1604 : ℕ)
scoped notation "l5J5"     => (1605 : ℕ)
scoped notation "l5J6"     => (1606 : ℕ)
scoped notation "l5J7"     => (1607 : ℕ)
scoped notation "l5J8"     => (1608 : ℕ)
scoped notation "l5J9"     => (1609 : ℕ)
scoped notation "l5J10"    => (1610 : ℕ)
scoped notation "l5J11"    => (1611 : ℕ)
scoped notation "l5J12"    => (1612 : ℕ)
scoped notation "l5J13"    => (1613 : ℕ)
scoped notation "l5J14"    => (1614 : ℕ)
scoped notation "l5J15"    => (1615 : ℕ)
scoped notation "l5J16"    => (1616 : ℕ)
scoped notation "l5J17"    => (1617 : ℕ)
scoped notation "l5J18"    => (1618 : ℕ)
scoped notation "l5J19"    => (1619 : ℕ)
scoped notation "l5J20"    => (1620 : ℕ)

-- Conflict-free Liu §5 arrays (100..125)
scoped notation "aL5W"      => (100 : ℕ)
scoped notation "aL5B0"     => (101 : ℕ)
scoped notation "aL5B1"     => (102 : ℕ)
scoped notation "aL5B2"     => (103 : ℕ)
scoped notation "aL5SumA"   => (104 : ℕ)
scoped notation "aL5SumB"   => (105 : ℕ)
scoped notation "aL5Bin"    => (106 : ℕ)
scoped notation "aL5Tmp"    => (107 : ℕ)
scoped notation "aL5Pick"   => (108 : ℕ)
scoped notation "aL5M1"     => (109 : ℕ)
scoped notation "aL5M2"     => (110 : ℕ)
scoped notation "aL5ExtVal" => (111 : ℕ)
scoped notation "aL5ExtKey" => (112 : ℕ)
scoped notation "aL5Sig0"   => (113 : ℕ)
scoped notation "aL5Sig1"   => (114 : ℕ)
scoped notation "aL5RLKey"  => (115 : ℕ)
scoped notation "aL5RLDat"  => (116 : ℕ)
scoped notation "aL5RRKey"  => (117 : ℕ)
scoped notation "aL5RRDat"  => (118 : ℕ)
scoped notation "aL5JKey"   => (119 : ℕ)
scoped notation "aL5Fnd"    => (120 : ℕ)
scoped notation "aL5FndDD"  => (121 : ℕ)
scoped notation "aL5PhiARe" => (122 : ℕ)
scoped notation "aL5PhiAIm" => (123 : ℕ)
scoped notation "aL5PhiBRe" => (124 : ℕ)
scoped notation "aL5PhiBIm" => (125 : ℕ)

/-! ## 2. Per-Trial Draw `l5DrawC` Matching `l5DrawTrial` -/

/-- Draw `s0 ∈ range P` via `p2C` + `unifC`, setting `l5S0 := sV` and `l5DrOK := sF`. -/
def l5DrawS0 : Cm :=
  .seq (.asg dM (.r l5P))
  (.seq (.asg dLc (.r l5LcP))
  (.seq p2C
  (.seq (.asg sP (.r dT))
  (.seq (.asg sM (.r l5P))
  (.seq (.asg sK (.r l5Ka))
  (.seq unifC
  (.seq (.asg l5DrOK (.r sF))
        (.asg l5S0 (.r sV)))))))))

/-- Draw `a0 ∈ range (P - 1)` via `p2C` + `unifC`; if successful, draw `s0 ∈ range P`. -/
def l5DrawA0S0 : Cm :=
  .seq (.asg dM (.bin .sub (.r l5P) (.k 1)))
  (.seq (.asg dLc (.r l5LcP))
  (.seq p2C
  (.seq (.asg sP (.r dT))
  (.seq (.asg sM (.bin .sub (.r l5P) (.k 1)))
  (.seq (.asg sK (.r l5Ka))
  (.seq unifC
  (.seq (.asg l5DrOK (.r sF))
  (.seq (.asg l5A0 (.r sV))
        (.ite (.k 0) (.r l5DrOK) l5DrawS0 .skip)))))))))

/-- Full Liu §5 per-trial draw matching `l5DrawTrial P m m₁ Ka` bit-for-bit and tape-for-tape.
Reads `l5m, l5m1, l5Ka, l5P, l5LcP`; writes `l5DrOK, l5M1, l5A0, l5S0` (plus `AlPick`/`Samp`/`Draw` scratch). -/
def l5DrawC : Cm :=
  .seq (.asg apN (.r l5m))
  (.seq (.asg apm (.r l5m1))
  (.seq (.asg apK (.r l5Ka))
  (.seq (pickC aL5Pick)
  (.seq (.asg l5DrOK (.r apOK))
  (.seq (.asg l5M1 (.r apM))
        (.ite (.k 0) (.r l5DrOK) l5DrawA0S0 .skip))))))

theorem l5DrawC_wfB : wfcB 2300 l5DrawC = true := by decide +kernel

theorem l5DrawC_wr_disj :
    (wr l5DrawC).all (fun y => decide (y < 1400 ∨ (1440 ≤ y ∧ y ≤ 1443))) = true := by
  decide +kernel

theorem sum_two_pow_lt (m : ℕ) : ∑ x ∈ range m, 2 ^ x < 2 ^ m := by
  induction m with
  | zero => simp
  | succ k ih => rw [sum_range_succ, pow_succ]; omega

theorem l5_shr_and_one (mask j : ℕ) : ((mask >>> j) &&& 1) = if mask.testBit j then 1 else 0 := by
  rw [Nat.and_one_is_mod, Nat.shiftRight_eq_div_pow, Nat.testBit]
  simp only [Nat.shiftRight_eq_div_pow, bne_iff_ne, ne_eq]
  rcases Nat.mod_two_eq_zero_or_one (mask / 2 ^ j) with h | h <;> simp [h]

theorem l5_setA_arr_ne (σ : St) {a a' : ℕ} (p v : ℕ) (h : a' ≠ a) :
    (σ.setA a p v).arr a' = σ.arr a' := by
  funext k; simp [h]

theorem l5_testBit_sum_two_pow (s : Finset ℕ) (j : ℕ) :
    (∑ i ∈ s, 2 ^ i).testBit j = decide (j ∈ s) := by
  induction s using Finset.induction_on_max generalizing j with
  | empty => simp
  | insert a s hlt ih =>
    have ha : a ∉ s := fun h => lt_irrefl a (hlt a h)
    rw [sum_insert ha]
    have hsl : ∑ i ∈ s, 2 ^ i < 2 ^ a :=
      lt_of_le_of_lt (sum_le_sum_of_subset fun i hi => mem_range.mpr (hlt i hi)) (sum_two_pow_lt a)
    rcases lt_trichotomy j a with hj | rfl | hj
    · rw [Nat.testBit_two_pow_add_gt hj, ih]; simp [mem_insert, hj.ne]
    · rw [Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow hsl]; simp
    · have : 2 ^ a + ∑ i ∈ s, 2 ^ i < 2 ^ j := by
        have : 2 ^ (a + 1) ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) hj
        rw [pow_succ] at this; omega
      rw [Nat.testBit_lt_two_pow this]
      have hnot : j ∉ insert a s := by
        simp only [mem_insert, not_or]; exact ⟨hj.ne', fun h => absurd (hlt j h) (not_lt.mpr hj.le)⟩
      simp [hnot]

theorem l5_runP_unifCapped_lt {w : ℕ} (ρ : ℕ → BitVec w) (m L : ℕ) :
    ∀ K p v, (runP (unifCapped (w := w) m L K) ρ p).1 = some v → v < m
  | 0, _, _, h => by simp [unifCapped] at h
  | K + 1, p, v, h => by
    unfold unifCapped lowBits at h
    simp only [runP_bind, runP_ret] at h
    split_ifs at h with hlt
    · simp only [runP_ret, Option.some.injEq] at h; omega
    · exact l5_runP_unifCapped_lt ρ m L K (p + 1) v h

theorem l5_runP_pickSub_subset {w : ℕ} (ρ : ℕ → BitVec w) :
    ∀ (m₁ : ℕ) (G : Finset ℕ) (K p : ℕ) (S : Finset ℕ),
      (runP (pickSub (w := w) G m₁ K) ρ p).1 = some S → S ⊆ G
  | 0, G, _, _, S, h => by simp [pickSub] at h; subst h; exact empty_subset G
  | m₁ + 1, G, K, p, S, h => by
    rw [runP_pickSub_succ'] at h
    rcases hd : runP (unifCapped (w := w) G.card (bitsFor G.card) K) ρ p with ⟨_ | d, q⟩
    · rw [hd] at h; simp at h
    · rw [hd] at h; dsimp only at h
      have hd_lt : d < G.card := l5_runP_unifCapped_lt ρ G.card (bitsFor G.card) K p d (by rw [hd])
      rcases hs : runP (pickSub (w := w) (G.erase (nth G d)) m₁ K) ρ q with ⟨_ | T, q2⟩
      · rw [hs] at h; simp at h
      · rw [hs] at h; simp only [Option.map_some, Option.some.injEq] at h; subst h
        have hT := l5_runP_pickSub_subset ρ m₁ (G.erase (nth G d)) K q T (by rw [hs])
        have hmem : nth G d ∈ G := by
          rw [← mem_elems, nth]
          have hlen : d < (elems G).length := by rw [length_elems]; exact hd_lt
          rw [List.getD_eq_getElem _ _ hlen]
          exact List.getElem_mem hlen
        exact insert_subset hmem (hT.trans (erase_subset _ _))

theorem l5_den_ite_t {E : Env} {e1 e2 : Ex} {s1 s2 : Cm} {σ : St} {r : R} {c : ℕ}
    (hsf1 : sf E σ e1 = true) (hsf2 : sf E σ e2 = true)
    (hlt : ev E σ e1 < ev E σ e2) (hd : den E s1 σ = (r, c)) :
    den E (.ite e1 e2 s1 s2) σ = (r, ecost e1 + ecost e2 + 1 + c) := by
  simp only [den, hsf1, hsf2, Bool.and_self, hlt, ↓reduceIte, hd]

theorem l5_den_ite_f {E : Env} {e1 e2 : Ex} {s1 s2 : Cm} {σ : St} {r : R} {c : ℕ}
    (hsf1 : sf E σ e1 = true) (hsf2 : sf E σ e2 = true)
    (hge : ¬ (ev E σ e1 < ev E σ e2)) (hd : den E s2 σ = (r, c)) :
    den E (.ite e1 e2 s1 s2) σ = (r, ecost e1 + ecost e2 + 2 + c) := by
  simp only [den, hsf1, hsf2, Bool.and_self, hge, ↓reduceIte, hd]

section DrawProof
variable {E : Env} (ρw : ℕ → BitVec E.w) (hρ : ∀ r, (ρw r).toNat = E.ρ r)

private theorem runP_l5DrawTrial_eq (P m m₁ Ka p : ℕ) :
    runP (l5DrawTrial (w := E.w) P m m₁ Ka) ρw p =
      match runP (pickSub (w := E.w) (range m) m₁ Ka) ρw p with
      | (none, q1) => (none, q1)
      | (some S, q1) =>
        match runP (unifCapped (w := E.w) (P - 1) (bitsFor (P - 1)) Ka) ρw q1 with
        | (none, q2) => (none, q2)
        | (some a0, q2) =>
          match runP (unifCapped (w := E.w) P (bitsFor P) Ka) ρw q2 with
          | (none, q3) => (none, q3)
          | (some s0, q3) => (some (S, a0, s0), q3) := by
  unfold l5DrawTrial
  rw [runP_bind]
  rcases runP (pickSub (w := E.w) (range m) m₁ Ka) ρw p with ⟨_ | S, q1⟩
  · simp [runP]
  · simp only [runP_bind]
    rcases runP (unifCapped (w := E.w) (P - 1) (bitsFor (P - 1)) Ka) ρw q1 with ⟨_ | a0, q2⟩
    · simp [runP]
    · simp only [runP_bind]
      rcases runP (unifCapped (w := E.w) P (bitsFor P) Ka) ρw q2 with ⟨_ | s0, q3⟩
      · simp [runP]
      · simp [runP]

include hρ in
private theorem l5DrawS0_den (P Ka LcP : ℕ) (σ : St)
    (hw : 1 ≤ E.w) (hPw : P < 2 ^ E.w) (hKaw : Ka < 2 ^ E.w) (hLcw : LcP < 2 ^ E.w)
    (hbL : bitsFor P ≤ LcP + 1) (hbw : bitsFor P < E.w) (hρw : ∀ p, E.ρ p < 2 ^ E.w)
    (rP : σ.reg l5P = P) (rKa : σ.reg l5Ka = Ka) (rLc : σ.reg l5LcP = LcP) :
    ∃ τ c, den E l5DrawS0 σ = (.ok τ, c) ∧
      c ≤ 15 * LcP + 23 * Ka + 40 ∧
      τ.pos = (runP (unifCapped (w := E.w) P (bitsFor P) Ka) ρw σ.pos).2 ∧
      τ.reg l5DrOK = (if (runP (unifCapped (w := E.w) P (bitsFor P) Ka) ρw σ.pos).1.isSome then 1 else 0) ∧
      (∀ s0, (runP (unifCapped (w := E.w) P (bitsFor P) Ka) ρw σ.pos).1 = some s0 → τ.reg l5S0 = s0) ∧
      (∀ y, y ∉ wr l5DrawS0 → τ.reg y = σ.reg y) ∧ τ.arr = σ.arr := by
  have h1w : 1 < 2 ^ E.w := lt_of_lt_of_le (by norm_num) (Nat.pow_le_pow_right (by norm_num) hw)
  have h2b : 2 ^ bitsFor P < 2 ^ E.w := Nat.pow_lt_pow_right (by norm_num) hbw
  set σ1 := σ.set dM P
  have e1 : den E (.asg dM (.r l5P)) σ = (.ok σ1, 2) :=
    al_asg rfl (by rw [al_evr σ l5P (by rw [rP]; exact hPw), rP, Nat.mod_eq_of_lt hPw])
  set σ2 := σ1.set dLc LcP
  have e2 : den E (.asg dLc (.r l5LcP)) σ1 = (.ok σ2, 2) :=
    al_asg rfl (by
      have h : σ1.reg l5LcP = LcP := by simp [σ1, rLc]
      rw [al_evr σ1 l5LcP (by rw [h]; exact hLcw), h, Nat.mod_eq_of_lt hLcw])
  obtain ⟨σ3, c3, e3, hc3, hdT3, hfr3, ha3, hp3⟩ := p2C_run (E := E) σ2 P LcP
    (by simp [σ2, σ1]) (by simp [σ2]) hPw hLcw hbL hbw
  set σ4 := σ3.set sP (2 ^ bitsFor P)
  have e4 : den E (.asg sP (.r dT)) σ3 = (.ok σ4, 2) :=
    al_asg rfl (by rw [al_evr σ3 dT (by rw [hdT3]; exact h2b), hdT3, Nat.mod_eq_of_lt h2b])
  have rP4 : σ4.reg l5P = P := by simp [σ4, hfr3 l5P (by decide) (by decide), σ2, σ1, rP]
  set σ5 := σ4.set sM P
  have e5 : den E (.asg sM (.r l5P)) σ4 = (.ok σ5, 2) :=
    al_asg rfl (by rw [al_evr σ4 l5P (by rw [rP4]; exact hPw), rP4, Nat.mod_eq_of_lt hPw])
  have rKa5 : σ5.reg l5Ka = Ka := by simp [σ5, σ4, hfr3 l5Ka (by decide) (by decide), σ2, σ1, rKa]
  set σ6 := σ5.set sK Ka
  have e6 : den E (.asg sK (.r l5Ka)) σ5 = (.ok σ6, 2) :=
    al_asg rfl (by rw [al_evr σ5 l5Ka (by rw [rKa5]; exact hKaw), rKa5, Nat.mod_eq_of_lt hKaw])
  obtain ⟨σ7, c7, e7, hc7, hp7, hf7, hv7⟩ := unifC_den (E := E) ρw hρ σ6 P (bitsFor P) Ka
    (by simp [σ6, σ5, σ4]) hbw (by simp [σ6, σ5]) hPw (by simp [σ6]) hKaw hρw
  have hp6 : σ6.pos = σ.pos := by simp [σ6, σ5, σ4, hp3, σ2, σ1]
  rw [hp6] at hp7 hf7 hv7
  have hsf7 : σ7.reg sF < 2 ^ E.w := by rw [hf7]; split_ifs <;> omega
  set σ8 := σ7.set l5DrOK (σ7.reg sF)
  have e8 : den E (.asg l5DrOK (.r sF)) σ7 = (.ok σ8, 2) :=
    al_asg rfl (by rw [al_evr σ7 sF hsf7, Nat.mod_eq_of_lt hsf7])
  set σ9 := σ8.set l5S0 (σ8.reg sV % 2 ^ E.w)
  have e9 : den E (.asg l5S0 (.r sV)) σ8 = (.ok σ9, 2) :=
    al_asg rfl (by simp [ev])
  have hall : den E l5DrawS0 σ = (.ok σ9, 2 + (2 + (c3 + (2 + (2 + (2 + (c7 + (2 + 2)))))))) := by
    unfold l5DrawS0
    rw [den_seq_ok e1, den_seq_ok e2, den_seq_ok e3, den_seq_ok e4, den_seq_ok e5,
        den_seq_ok e6, den_seq_ok e7, den_seq_ok e8, e9]
  refine ⟨σ9, _, hall, by omega, ?_, ?_, ?_, ?_, ?_⟩
  · simp [σ9, σ8, hp7]
  · simp [σ9, σ8, hf7]
  · intro s0 hs0
    have hs0_lt : s0 < P := l5_runP_unifCapped_lt ρw P (bitsFor P) Ka σ.pos s0 hs0
    have h8v : σ8.reg sV = s0 := by simp [σ8, hv7 s0 hs0]
    simp [σ9, h8v, Nat.mod_eq_of_lt (lt_trans hs0_lt hPw)]
  · intro y hy; exact den_frame (E := E) l5DrawS0 σ σ9 (by rw [hall]) y hy
  · exact den_arr (E := E) l5DrawS0 σ σ9 (by simp [l5DrawS0, p2C, unifC, unifB, noSto]) (by rw [hall])

include hρ in
private theorem l5DrawA0S0_den (P Ka LcP : ℕ) (σ : St)
    (hw : 1 ≤ E.w) (hP2 : 2 ≤ P) (hPw : P < 2 ^ E.w) (hKaw : Ka < 2 ^ E.w) (hLcw : LcP < 2 ^ E.w)
    (hbL : bitsFor P ≤ LcP + 1) (hbw : bitsFor P < E.w) (hρw : ∀ p, E.ρ p < 2 ^ E.w)
    (rP : σ.reg l5P = P) (rKa : σ.reg l5Ka = Ka) (rLc : σ.reg l5LcP = LcP) :
    let res :=
      match runP (unifCapped (w := E.w) (P - 1) (bitsFor (P - 1)) Ka) ρw σ.pos with
      | (none, q2) => (none, q2)
      | (some a0, q2) =>
        match runP (unifCapped (w := E.w) P (bitsFor P) Ka) ρw q2 with
        | (none, q3) => (none, q3)
        | (some s0, q3) => (some (a0, s0), q3)
    ∃ τ c, den E l5DrawA0S0 σ = (.ok τ, c) ∧
      c ≤ 30 * LcP + 46 * Ka + 100 ∧
      τ.pos = res.2 ∧
      τ.reg l5DrOK = (if res.1.isSome then 1 else 0) ∧
      (∀ a0 s0, res.1 = some (a0, s0) → τ.reg l5A0 = a0 ∧ τ.reg l5S0 = s0) ∧
      (∀ y, y ∉ wr l5DrawA0S0 → τ.reg y = σ.reg y) ∧ τ.arr = σ.arr := by
  intro res
  have h1w : 1 < 2 ^ E.w := lt_of_lt_of_le (by norm_num) (Nat.pow_le_pow_right (by norm_num) hw)
  have hP1w : P - 1 < 2 ^ E.w := by omega
  have hbP1 : bitsFor (P - 1) ≤ bitsFor P := by
    unfold bitsFor; refine Nat.succ_le_succ ?_
    rw [Nat.log2_eq_log_two, Nat.log2_eq_log_two]; exact Nat.log_mono_right (by omega)
  have hbL1 : bitsFor (P - 1) ≤ LcP + 1 := hbP1.trans hbL
  have hbw1 : bitsFor (P - 1) < E.w := lt_of_le_of_lt hbP1 hbw
  have h2b1 : 2 ^ bitsFor (P - 1) < 2 ^ E.w := Nat.pow_lt_pow_right (by norm_num) hbw1
  have hsubP : ev E σ (.bin .sub (.r l5P) (.k 1)) = P - 1 := by
    simp only [ev, rP, Nat.mod_eq_of_lt hPw, Nat.mod_eq_of_lt h1w]; exact opv_sub' E.w P 1 (by omega) hPw
  set τ1 := σ.set dM (P - 1)
  have d1 : den E (.asg dM (.bin .sub (.r l5P) (.k 1))) σ = (.ok τ1, 6) := by
    simpa [ecost, cc] using al_asg (E := E) (σ := σ) (x := dM) (e := .bin .sub (.r l5P) (.k 1))
      (v := P - 1) rfl (by rw [hsubP, Nat.mod_eq_of_lt hP1w])
  set τ2 := τ1.set dLc LcP
  have d2 : den E (.asg dLc (.r l5LcP)) τ1 = (.ok τ2, 2) :=
    al_asg rfl (by
      have h : τ1.reg l5LcP = LcP := by simp [τ1, rLc]
      rw [al_evr τ1 l5LcP (by rw [h]; exact hLcw), h, Nat.mod_eq_of_lt hLcw])
  obtain ⟨τ3, c3, d3, hc3, hdT3, hfr3, ha3, hp3'⟩ := p2C_run (E := E) τ2 (P - 1) LcP
    (by simp [τ2, τ1]) (by simp [τ2]) hP1w hLcw hbL1 hbw1
  set τ4 := τ3.set sP (2 ^ bitsFor (P - 1))
  have d4 : den E (.asg sP (.r dT)) τ3 = (.ok τ4, 2) :=
    al_asg rfl (by rw [al_evr τ3 dT (by rw [hdT3]; exact h2b1), hdT3, Nat.mod_eq_of_lt h2b1])
  have rP4 : τ4.reg l5P = P := by simp [τ4, hfr3 l5P (by decide) (by decide), τ2, τ1, rP]
  have hsub4 : ev E τ4 (.bin .sub (.r l5P) (.k 1)) = P - 1 := by
    simp only [ev, rP4, Nat.mod_eq_of_lt hPw, Nat.mod_eq_of_lt h1w]; exact opv_sub' E.w P 1 (by omega) hPw
  set τ5 := τ4.set sM (P - 1)
  have d5 : den E (.asg sM (.bin .sub (.r l5P) (.k 1))) τ4 = (.ok τ5, 6) := by
    simpa [ecost, cc] using al_asg (E := E) (σ := τ4) (x := sM) (e := .bin .sub (.r l5P) (.k 1))
      (v := P - 1) rfl (by rw [hsub4, Nat.mod_eq_of_lt hP1w])
  have rKa5 : τ5.reg l5Ka = Ka := by simp [τ5, τ4, hfr3 l5Ka (by decide) (by decide), τ2, τ1, rKa]
  set τ6 := τ5.set sK Ka
  have d6 : den E (.asg sK (.r l5Ka)) τ5 = (.ok τ6, 2) :=
    al_asg rfl (by rw [al_evr τ5 l5Ka (by rw [rKa5]; exact hKaw), rKa5, Nat.mod_eq_of_lt hKaw])
  obtain ⟨τ7, c7, d7, hc7, hp7, hf7, hv7⟩ := unifC_den (E := E) ρw hρ τ6 (P - 1) (bitsFor (P - 1)) Ka
    (by simp [τ6, τ5, τ4]) hbw1 (by simp [τ6, τ5]) hP1w (by simp [τ6]) hKaw hρw
  have hp6' : τ6.pos = σ.pos := by simp [τ6, τ5, τ4, hp3', τ2, τ1]
  rw [hp6'] at hp7 hf7 hv7
  have hsf7 : τ7.reg sF < 2 ^ E.w := by rw [hf7]; split_ifs <;> omega
  set τ8 := τ7.set l5DrOK (τ7.reg sF)
  have d8 : den E (.asg l5DrOK (.r sF)) τ7 = (.ok τ8, 2) :=
    al_asg rfl (by rw [al_evr τ7 sF hsf7, Nat.mod_eq_of_lt hsf7])
  set τ9 := τ8.set l5A0 (τ8.reg sV % 2 ^ E.w)
  have d9 : den E (.asg l5A0 (.r sV)) τ8 = (.ok τ9, 2) := al_asg rfl (by simp [ev])
  have ha9 : τ9.arr = σ.arr := by
    change τ7.arr = σ.arr
    rw [den_arr (E := E) unifC τ6 τ7 (by simp [unifC, unifB, noSto]) (by rw [d7])]; simp [τ6, τ5, τ4, ha3, τ2, τ1]
  have h_τ9_eq : ∀ y, (y = l5P ∨ y = l5Ka ∨ y = l5LcP) → τ9.reg y = σ.reg y := by
    intro y hy
    have hnotU : y ∉ wr unifC := by
      have hall : (wr unifC).all (fun r => decide (r ≠ l5P ∧ r ≠ l5Ka ∧ r ≠ l5LcP)) = true := by decide +kernel
      intro hmem; have := List.all_eq_true.mp hall y hmem
      simp only [decide_eq_true_eq] at this; rcases hy with rfl | rfl | rfl <;> tauto
    have h7 := den_frame (E := E) unifC τ6 τ7 (by rw [d7]) y hnotU
    rcases hy with rfl | rfl | rfl
    · simp [τ9, τ8, h7, τ6, τ5, τ4, hfr3 l5P (by decide) (by decide), τ2, τ1]
    · simp [τ9, τ8, h7, τ6, τ5, τ4, hfr3 l5Ka (by decide) (by decide), τ2, τ1]
    · simp [τ9, τ8, h7, τ6, τ5, τ4, hfr3 l5LcP (by decide) (by decide), τ2, τ1]
  rcases ha0 : runP (unifCapped (w := E.w) (P - 1) (bitsFor (P - 1)) Ka) ρw σ.pos with ⟨_ | a0, q2⟩
  · rw [ha0] at hp7 hf7
    have d10 : den E (.ite (.k 0) (.r l5DrOK) l5DrawS0 .skip) τ9 = (.ok τ9, 4) := by
      have h0 : ev E τ9 (.k 0) = 0 := by simp [ev]
      have hok : ev E τ9 (.r l5DrOK) = 0 := by simp [ev, τ9, τ8, hf7]
      simp [den, sf, h0, hok, ecost]
    have hall : den E l5DrawA0S0 σ = (.ok τ9, 6 + (2 + (c3 + (2 + (6 + (2 + (c7 + (2 + (2 + 4))))))))) := by
      unfold l5DrawA0S0
      rw [den_seq_ok d1, den_seq_ok d2, den_seq_ok d3, den_seq_ok d4, den_seq_ok d5,
          den_seq_ok d6, den_seq_ok d7, den_seq_ok d8, den_seq_ok d9, d10]
    refine ⟨τ9, _, hall, by omega, by simp [res, ha0, τ9, τ8, hp7], by simp [res, ha0, τ9, τ8, hf7],
      fun _ _ h => by simp [res, ha0] at h,
      fun y hy => den_frame (E := E) l5DrawA0S0 σ τ9 (by rw [hall]) y hy, ha9⟩
  · rw [ha0] at hp7 hf7 hv7
    have ha0_eq : τ9.reg l5A0 = a0 := by
      have ha0_lt : a0 < P - 1 := l5_runP_unifCapped_lt ρw (P - 1) (bitsFor (P - 1)) Ka σ.pos a0 (by rw [ha0])
      have h8v : τ8.reg sV = a0 := by simp [τ8, hv7 a0 rfl]
      simp [τ9, h8v, Nat.mod_eq_of_lt (lt_trans ha0_lt hP1w)]
    obtain ⟨τ10, c10, d10, hc10, hp10, hf10, hv10, hfr10, ha10⟩ := l5DrawS0_den ρw hρ P Ka LcP τ9
      hw hPw hKaw hLcw hbL hbw hρw
      ((h_τ9_eq l5P (Or.inl rfl)).trans rP)
      ((h_τ9_eq l5Ka (Or.inr (Or.inl rfl))).trans rKa)
      ((h_τ9_eq l5LcP (Or.inr (Or.inr rfl))).trans rLc)
    have hp9 : τ9.pos = q2 := by simp [τ9, τ8, hp7]
    rw [hp9] at hp10 hf10 hv10
    have dite2 : den E (.ite (.k 0) (.r l5DrOK) l5DrawS0 .skip) τ9 = (.ok τ10, 3 + c10) := by
      have h0 : ev E τ9 (.k 0) = 0 := by simp [ev]
      have hok : ev E τ9 (.r l5DrOK) = 1 := by simp [ev, τ9, τ8, hf7, Nat.mod_eq_of_lt h1w]
      simp only [den, sf, h0, hok, Bool.and_self, show (0 : ℕ) < 1 by norm_num, ↓reduceIte, d10, ecost, cc]
    have hall : den E l5DrawA0S0 σ = (.ok τ10, 6 + (2 + (c3 + (2 + (6 + (2 + (c7 + (2 + (2 + (3 + c10)))))))))) := by
      unfold l5DrawA0S0
      rw [den_seq_ok d1, den_seq_ok d2, den_seq_ok d3, den_seq_ok d4, den_seq_ok d5,
          den_seq_ok d6, den_seq_ok d7, den_seq_ok d8, den_seq_ok d9, dite2]
    have hA10 : τ10.reg l5A0 = a0 := by rw [hfr10 l5A0 (by decide +kernel), ha0_eq]
    refine ⟨τ10, _, hall, by omega, ?_, ?_, ?_,
      fun y hy => den_frame (E := E) l5DrawA0S0 σ τ10 (by rw [hall]) y hy, ha10.trans ha9⟩
    · simp only [res, ha0]
      rcases hs0 : runP (unifCapped (w := E.w) P (bitsFor P) Ka) ρw q2 with ⟨_ | s0, q3⟩ <;>
        simp [hs0] at hp10 ⊢ <;> exact hp10
    · simp only [res, ha0]
      rcases hs0 : runP (unifCapped (w := E.w) P (bitsFor P) Ka) ρw q2 with ⟨_ | s0, q3⟩ <;>
        simp [hs0] at hf10 ⊢ <;> exact hf10
    · intro a0' s0' hsome
      simp only [res, ha0] at hsome
      rcases hs0 : runP (unifCapped (w := E.w) P (bitsFor P) Ka) ρw q2 with ⟨_ | s0, q3⟩
      · simp [hs0] at hsome
      · simp only [hs0, Option.some.injEq, Prod.mk.injEq] at hsome
        obtain ⟨rfl, rfl⟩ := hsome
        exact ⟨hA10, hv10 s0 (by rw [hs0])⟩

include hρ in
theorem l5DrawC_den (P m m₁ Ka LcP : ℕ) (σ : St)
    (hw : 1 ≤ E.w) (hP2 : 2 ≤ P) (hmw : m < E.w) (hm1 : m₁ ≤ m)
    (hPw : P < 2 ^ E.w) (hKaw : Ka < 2 ^ E.w) (hLcw : LcP < 2 ^ E.w)
    (hbL : bitsFor P ≤ LcP + 1) (hbw : bitsFor P < E.w)
    (hAm : E.A * (m + 1) ≤ 2 ^ (E.w - 1)) (hρw : ∀ p, E.ρ p < 2 ^ E.w)
    (rm : σ.reg l5m = m) (rm1 : σ.reg l5m1 = m₁) (rKa : σ.reg l5Ka = Ka)
    (rP : σ.reg l5P = P) (rLc : σ.reg l5LcP = LcP) :
    ∃ τ c, den E l5DrawC σ = (.ok τ, c) ∧
      c ≤ m₁ * (50 * m + 23 * Ka + 203) + 10 * m + 30 * LcP + 46 * Ka + 220 ∧
      τ.pos = (runP (l5DrawTrial (w := E.w) P m m₁ Ka) ρw σ.pos).2 ∧
      τ.reg l5DrOK = (if (runP (l5DrawTrial (w := E.w) P m m₁ Ka) ρw σ.pos).1.isSome then 1 else 0) ∧
      (∀ S a0 s0, (runP (l5DrawTrial (w := E.w) P m m₁ Ka) ρw σ.pos).1 = some (S, a0, s0) →
        τ.reg l5M1 = ∑ x ∈ S, 2 ^ x ∧ τ.reg l5A0 = a0 ∧ τ.reg l5S0 = s0) ∧
      (∀ y, y ∉ wr l5DrawC → τ.reg y = σ.reg y) ∧
      (∀ a, a ≠ aL5Pick → τ.arr a = σ.arr a) := by
  have h1w : 1 < 2 ^ E.w := lt_of_lt_of_le (by norm_num) (Nat.pow_le_pow_right (by norm_num) hw)
  have hm_lt : m < 2 ^ E.w := lt_trans hmw Nat.lt_two_pow_self
  have hm1_lt : m₁ < 2 ^ E.w := lt_of_le_of_lt hm1 hm_lt
  set σ1 := σ.set apN m
  have e1 : den E (.asg apN (.r l5m)) σ = (.ok σ1, 2) :=
    al_asg rfl (by rw [al_evr σ l5m (by rw [rm]; exact hm_lt), rm, Nat.mod_eq_of_lt hm_lt])
  set σ2 := σ1.set apm m₁
  have e2 : den E (.asg apm (.r l5m1)) σ1 = (.ok σ2, 2) :=
    al_asg rfl (by
      have h : σ1.reg l5m1 = m₁ := by simp [σ1, rm1]
      rw [al_evr σ1 l5m1 (by rw [h]; exact hm1_lt), h, Nat.mod_eq_of_lt hm1_lt])
  set σ3 := σ2.set apK Ka
  have e3 : den E (.asg apK (.r l5Ka)) σ2 = (.ok σ3, 2) :=
    al_asg rfl (by
      have h : σ2.reg l5Ka = Ka := by simp [σ2, σ1, rKa]
      rw [al_evr σ2 l5Ka (by rw [h]; exact hKaw), h, Nat.mod_eq_of_lt hKaw])
  obtain ⟨σ4, c4, e4, hc4, hp4, hok4, hM4, hfr4, ha4⟩ := pickC_den (E := E) ρw hρ aL5Pick m m₁ Ka σ3
    hw hmw hm1 hKaw hAm hρw (by simp [σ3, σ2, σ1]) (by simp [σ3]) (by simp [σ3, σ2])
  have hp3 : σ3.pos = σ.pos := by simp [σ3, σ2, σ1]
  rw [hp3] at hp4 hok4 hM4
  have hok4_lt : σ4.reg apOK < 2 ^ E.w := by rw [hok4]; split_ifs <;> omega
  set σ5 := σ4.set l5DrOK (σ4.reg apOK)
  have e5 : den E (.asg l5DrOK (.r apOK)) σ4 = (.ok σ5, 2) :=
    al_asg rfl (by rw [al_evr σ4 apOK hok4_lt, Nat.mod_eq_of_lt hok4_lt])
  set σ6 := σ5.set l5M1 (σ5.reg apM % 2 ^ E.w)
  have e6 : den E (.asg l5M1 (.r apM)) σ5 = (.ok σ6, 2) := al_asg rfl (by simp [ev])
  have h_l5_eq : ∀ y, (y = l5P ∨ y = l5Ka ∨ y = l5LcP) → σ6.reg y = σ.reg y := by
    intro y hy
    have hnot : y ∉ wr (pickC aL5Pick) := by
      have hall : (wr (pickC aL5Pick)).all (fun r => decide (r ≠ l5P ∧ r ≠ l5Ka ∧ r ≠ l5LcP)) = true := by
        decide +kernel
      intro hmem; have := List.all_eq_true.mp hall y hmem
      simp only [decide_eq_true_eq] at this; rcases hy with rfl | rfl | rfl <;> tauto
    rcases hy with rfl | rfl | rfl <;> simp [σ6, σ5, hfr4 _ hnot, σ3, σ2, σ1]
  rw [runP_l5DrawTrial_eq]
  rcases hpk : runP (pickSub (w := E.w) (range m) m₁ Ka) ρw σ.pos with ⟨_ | S, q1⟩
  · rw [hpk] at hp4 hok4
    have eite : den E (.ite (.k 0) (.r l5DrOK) l5DrawA0S0 .skip) σ6 = (.ok σ6, 4) := by
      have h0 : ev E σ6 (.k 0) = 0 := by simp [ev]
      have hok : ev E σ6 (.r l5DrOK) = 0 := by simp [ev, σ6, σ5, hok4]
      simp [den, sf, h0, hok, ecost]
    have hall : den E l5DrawC σ = (.ok σ6, 2 + (2 + (2 + (c4 + (2 + (2 + 4)))))) := by
      unfold l5DrawC
      rw [den_seq_ok e1, den_seq_ok e2, den_seq_ok e3, den_seq_ok e4, den_seq_ok e5, den_seq_ok e6, eite]
    refine ⟨σ6, _, hall, by omega, by simp [σ6, σ5, hp4], by simp [σ6, σ5, hok4],
      fun _ _ _ h => by simp at h,
      fun y hy => den_frame (E := E) l5DrawC σ σ6 (by rw [hall]) y hy,
      fun a ha => by rw [show σ6.arr a = σ4.arr a from rfl, ha4 a ha]; rfl⟩
  · rw [hpk] at hp4 hok4 hM4
    have hM6 : σ6.reg l5M1 = ∑ x ∈ S, 2 ^ x := by
      have hS_lt : ∑ x ∈ S, 2 ^ x < 2 ^ E.w := by
        have hS_sub : S ⊆ range m := l5_runP_pickSub_subset ρw m₁ (range m) Ka σ.pos S (by rw [hpk])
        have hsum_le : ∑ x ∈ S, 2 ^ x < 2 ^ m :=
          lt_of_le_of_lt (sum_le_sum_of_subset hS_sub) (sum_two_pow_lt m)
        exact lt_trans hsum_le (Nat.pow_lt_pow_right (by norm_num) hmw)
      simp [σ6, σ5, hM4 S rfl, Nat.mod_eq_of_lt hS_lt]
    obtain ⟨τ, cA, dA, hcA, hpA, hfA, hvA, hfrA, haA⟩ := l5DrawA0S0_den ρw hρ P Ka LcP σ6
      hw hP2 hPw hKaw hLcw hbL hbw hρw
      ((h_l5_eq l5P (Or.inl rfl)).trans rP)
      ((h_l5_eq l5Ka (Or.inr (Or.inl rfl))).trans rKa)
      ((h_l5_eq l5LcP (Or.inr (Or.inr rfl))).trans rLc)
    have hp6 : σ6.pos = q1 := by simp [σ6, σ5, hp4]
    rw [hp6] at hpA hfA hvA
    have eite : den E (.ite (.k 0) (.r l5DrOK) l5DrawA0S0 .skip) σ6 = (.ok τ, 3 + cA) := by
      have h0 : ev E σ6 (.k 0) = 0 := by simp [ev]
      have hok : ev E σ6 (.r l5DrOK) = 1 := by simp [ev, σ6, σ5, hok4, Nat.mod_eq_of_lt h1w]
      simp only [den, sf, h0, hok, Bool.and_self, show (0 : ℕ) < 1 by norm_num, ↓reduceIte, dA, ecost, cc]
    have hall : den E l5DrawC σ = (.ok τ, 2 + (2 + (2 + (c4 + (2 + (2 + (3 + cA))))))) := by
      unfold l5DrawC
      rw [den_seq_ok e1, den_seq_ok e2, den_seq_ok e3, den_seq_ok e4, den_seq_ok e5, den_seq_ok e6, eite]
    have hM_fin : τ.reg l5M1 = ∑ x ∈ S, 2 ^ x := by rw [hfrA l5M1 (by decide +kernel), hM6]
    refine ⟨τ, _, hall, by omega, ?_, ?_, ?_,
      fun y hy => den_frame (E := E) l5DrawC σ τ (by rw [hall]) y hy,
      fun a ha => by rw [congrFun haA a, show σ6.arr a = σ4.arr a from rfl, ha4 a ha]; rfl⟩
    · dsimp only
      rcases ha0 : runP (unifCapped (w := E.w) (P - 1) (bitsFor (P - 1)) Ka) ρw q1 with ⟨_ | a0, q2⟩
      · simp [ha0] at hpA ⊢; exact hpA
      · rcases hs0 : runP (unifCapped (w := E.w) P (bitsFor P) Ka) ρw q2 with ⟨_ | s0, q3⟩ <;>
          simp [ha0, hs0] at hpA ⊢ <;> exact hpA
    · rw [hfA]; congr 1
      dsimp only
      rcases ha0 : runP (unifCapped (w := E.w) (P - 1) (bitsFor (P - 1)) Ka) ρw q1 with ⟨_ | a0, q2⟩
      · simp
      · rcases hs0 : runP (unifCapped (w := E.w) P (bitsFor P) Ka) ρw q2 with ⟨_ | s0, q3⟩ <;> simp [hs0]
    · intro S' a0' s0' hsome
      dsimp only at hsome
      rcases ha0 : runP (unifCapped (w := E.w) (P - 1) (bitsFor (P - 1)) Ka) ρw q1 with ⟨_ | a0, q2⟩
      · simp [ha0] at hsome
      · rcases hs0 : runP (unifCapped (w := E.w) P (bitsFor P) Ka) ρw q2 with ⟨_ | s0, q3⟩
        · simp [ha0, hs0] at hsome
        · simp only [ha0, hs0, Option.some.injEq, Prod.mk.injEq] at hsome
          obtain ⟨rfl, rfl, rfl⟩ := hsome
          have hpair := hvA a0 s0 (by simp [ha0, hs0])
          exact ⟨hM_fin, hpair.1, hpair.2⟩

end DrawProof

end SS.Fast.Impl.HL

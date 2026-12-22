import Submission.Fast.HL.R3Top
import Submission.Fast.Assembly.Top

/-!
# Error Bound for the LM08-R3 (`0.48238`) Algorithm (`Assembly/R3Err.lean`)

Proves `r3_er_main`: for all large `n`, every `b ≤ 2^(n/2^23)`, and every input `(aN, t)` with
`aN i, t < 2^b`, the concrete probabilistic program `r3FullRun` (which `r3MainS` executes bit-for-bit)
errs with probability at most `1/3`:
- Case 1 (`l5HighDef aZ`): deterministic exact block-MITM, error = `0 ≤ 1/3`.
- Case 2 (`¬ l5HighDef aZ`): every tie vector `u` satisfies `l5CapMitm n < |sumSet (cOf aZ u) bp.M|`,
  combining `drawVec` isolation, `primeDraw` success, `hsEstProg_err` (`≤ U_hs n`),
  `l5Stage_err_R3` (`≤ UES_R3 n`), `l5DecR_spec` (at separate phase modulus `Qmod n`),
  and `r3_low_total` (`≤ 1/3`).
-/

open Filter Finset BigOSpeedrun.SubsetSum SS.Prob SS.Prob.Prog
open SS.Fast SS.Fast.Det SS.Fast.Harmonic SS.Fast.Liu5 SS.Fast.Numbers SS.Fast.Impl.HL

namespace SS.Fast.Numbers

private theorem vcQ_mod_tgt {n P Q : ℕ} [NeZero P] [NeZero Q] (c : Fin n → ℤ) (Tgt : ℕ)
    (φ : Fin n → ZMod Q) :
    VcQ P Q c ((Tgt % P : ℕ) : ℤ) φ = VcQ P Q c (Tgt : ℤ) φ := by
  unfold VcQ
  congr 1; ext I
  simp only [mem_filter, mem_univ, true_and]
  rw [Int.natCast_mod, Int.emod_emod]

open Classical in
/-- Per-tie-vector prime-averaged error bound for `r3Trun` under `¬ IsoBad` and `¬ l5HighDef`. -/
theorem r3_body_err {n b : ℕ} (hn : 2 ^ 100 ≤ n) (hb : b ≤ 2 ^ (n / 2 ^ 23))
    (hHsErr : ∀ (w P t : ℕ) [NeZero P], P.Prime → 2 ^ Harmonic.L0R3 n < P →
      P ≤ 2 ^ (Harmonic.L0R3 n + k0R3 n) → 4 * n ≤ w → ∀ (wt : Fin n → ℕ),
      E (hsEstProg (w := w) P t wt)
        (fun o => o.elim (1 : ℝ) (fun r =>
          if ‖r.2 - VcQ P (Qmod n) (fun i => (wt i : ℤ)) (t : ℤ) r.1‖ < 1 / 4 then 0 else 1)) ≤ U_hs n)
    (aN : ℕ → ℕ) (t : ℕ) (ha : ∀ i : Fin n, aN i < 2 ^ b) (ht : t < 2 ^ b)
    (hLo : ¬ l5HighDef (fun i : Fin n => (aN i.val : ℤ)))
    (u : Fin n → Fin (r3Nv n + 1)) (hiso : ¬ IsoBad (fun i : Fin n => (aN i.val : ℤ)) (t : ℤ) u) :
    let w := wordLength n b
    let aZ : Fin n → ℤ := fun i => (aN i.val : ℤ)
    avg (primeSet (r3L0 n) (r3k0 n)) (fun P =>
      E (if hP : P = 0 then ret false else
          haveI : NeZero P := ⟨hP⟩
          allRun (r3Nv n) n (r3Trun (w := w) aN t u P)) (wrongInd aZ (t : ℤ))) ≤
      ((n * r3Nv n + 1 : ℕ) : ℝ) * (U_hs n + UES_R3 n) := by
  intro w aZ
  have hn20 : 2 ^ 20 ≤ n := le_trans (by norm_num) hn
  have hn100k : 100000 ≤ n := le_trans (by norm_num) hn
  have hwl : 4 * n + 4 * b + 7 ≤ w := r3_wl n b (by omega)
  have hw4n : 4 * n ≤ w := by omega
  have hL0_ge : 2 ≤ r3L0 n := by unfold r3L0 Liu5.L0R3; omega
  have hk0 := r3_hk0 n hn20
  have hne := primeSet_nonempty (r3L0 n) (r3k0 n) hL0_ge hk0
  have hiso' : (univ.filter fun I : Finset (Fin n) => ∑ i ∈ I, aZ i = (t : ℤ)).Nonempty →
      ∃ I ∈ univ.filter (fun I : Finset (Fin n) => ∑ i ∈ I, aZ i = (t : ℤ)),
        ∀ J ∈ univ.filter (fun I : Finset (Fin n) => ∑ i ∈ I, aZ i = (t : ℤ)), tw u J ≤ tw u I → J = I := by
    intro hF; by_contra hno; exact hiso ⟨hF, hno⟩
  set cNat := r3cN aN u
  set cZ : Fin n → ℤ := fun i => (cNat i.val : ℤ)
  set wt : Fin n → ℕ := fun i => cNat i.val
  have hcEq : cZ = cOf (r3Nv n) aZ u := r3cN_eq_cOf aN u
  set m := mBlock cfgR3 n
  set bp := bpOf n m cZ
  set blkM := bpMIdx n m cZ
  set W := ∑ k ∈ range n, cNat k
  set LA := r3LA n cNat
  set LB := r3LB n cNat
  have hNM : 2 ^ (m - 18 * n / 1000) < (sumSet cZ bp.M).card := by
    have h := not_l5HighDef_imp_hNM aZ u hLo
    simpa only [Impl.HL.l5CapMitm, bp, m, ← hcEq] using h
  obtain ⟨hLA_lt, hLA_mem, _, hLA_le⟩ := r3LA_props n cNat
  obtain ⟨hLB_lt, hLB_mem, _, hLB_le⟩ := r3LB_props n cNat
  -- Per-target stage error function `eSt P j`
  let eSt : ℕ → ℕ → ℝ := fun P j =>
    let Tgt := (n * r3Nv n + 1) * t + j
    if hP : P = 0 then 0
    else
      haveI : NeZero P := ⟨hP⟩
      E (l5StageProg (w := w) P m (n ^ 2) (l5ScheduleR3 n (sumSet cZ bp.M).card)
          (l5EvalR3 n blkM W Tgt P (capR3 n) cNat LA LB))
        (fun S => if S = aliasClasses cZ P (Tgt : ℤ) bp then (0 : ℝ) else 1)
  -- Per-prime error bound via `allRun_err`, `l5TargetRun_err`, and `hsEstProg_err`
  have hPrime : ∀ P ∈ primeSet (r3L0 n) (r3k0 n),
      E (if hP : P = 0 then ret false else
          haveI : NeZero P := ⟨hP⟩
          allRun (r3Nv n) n (r3Trun (w := w) aN t u P)) (wrongInd aZ (t : ℤ)) ≤
      ((List.range (n * r3Nv n + 1)).map fun j => U_hs n + eSt P j).sum := by
    intro P hPm
    have hPpr : P.Prime := (mem_primeSet hPm).1
    have hPne : P ≠ 0 := hPpr.ne_zero
    have : NeZero P := ⟨hPne⟩
    simp only [hPne, ↓reduceDIte]
    refine allRun_err (w := w) (N := r3Nv n) aZ u (t : ℤ) (r3Trun (w := w) aN t u P) hiso'
      (fun j => U_hs n + eSt P j) fun j hj => ?_
    set Tgt := (n * r3Nv n + 1) * t + j
    have hTgt_eq : (Tgt : ℤ) = tOf n (r3Nv n) (t : ℤ) j := r3Tgt_eq_tOf n t j
    rw [← hcEq, ← hTgt_eq]
    have hEC_j : E (hsEstProg (w := w) P (Tgt % P) wt)
        (fun o => o.elim (1 : ℝ) (fun r =>
          if ‖r.2 - VcQ P (Qmod n) cZ (Tgt : ℤ) r.1‖ < 1 / 4 then 0 else 1)) ≤ U_hs n := by
      have h1 := hHsErr w P (Tgt % P) hPpr (mem_primeSet hPm).2.1 (mem_primeSet hPm).2.2 hw4n wt
      refine le_of_eq ?_ |>.trans h1
      congr 1; funext o; cases o with
      | none => rfl
      | some r => simp only [Option.elim_some]; rw [vcQ_mod_tgt cZ Tgt r.1]
    have hES_j : E (l5StageProg (w := w) P m (n ^ 2) (l5ScheduleR3 n (sumSet cZ bp.M).card)
          (l5EvalR3 n blkM W Tgt P (capR3 n) cNat LA LB))
        (fun S => if S = aliasClasses cZ P (Tgt : ℤ) bp then (0 : ℝ) else 1) ≤ eSt P j := by
      simp only [eSt, hPne, ↓reduceDIte]; exact le_rfl
    exact l5TargetRun_err (P := P) (Q := Qmod n) cZ (Tgt : ℤ) bp (l5DecR n (Qmod n) cZ bp)
      (l5DecR_spec n (Qmod n) cZ bp) _ _ id (U_hs n) hEC_j (eSt P j) hES_j
  -- Per-target prime-averaged stage bound via `l5Stage_err_R3`
  have hErB := r3_erB_spec hn hb aN t ha ht
  have hStage : ∀ j ≤ n * r3Nv n, avg (primeSet (r3L0 n) (r3k0 n)) (fun P => eSt P j) ≤ UES_R3 n := by
    intro j hj
    set Tgt := (n * r3Nv n + 1) * t + j
    have hBt : 2 * (∑ i : Fin n, |cZ i|) + |(Tgt : ℤ)| < (2 : ℤ) ^ r3ErB n b := by
      rw [hcEq, r3Tgt_eq_tOf]; exact hErB.2 u j hj
    let evalP : ℕ → List (ℕ × Option (Finset ℕ × ℕ × ℕ)) → Finset (AliasCl n) := fun P L =>
      if hP : P = 0 then ∅
      else
        have : NeZero P := ⟨hP⟩
        l5EvalR3 n blkM W Tgt P (capR3 n) cNat LA LB L
    have hEq : avg (primeSet (r3L0 n) (r3k0 n)) (fun P => eSt P j) =
        avg (primeSet (Liu5.L0R3 n) (r3k0 n)) (fun P =>
          E (l5StageProg (w := w) P m (n ^ 2) (l5ScheduleR3 n (sumSet cZ bp.M).card) (evalP P))
            (fun S => if S = aliasClasses cZ P (Tgt : ℤ) bp then (0 : ℝ) else 1)) := by
      unfold avg r3L0; refine congrArg (· / _) (sum_congr rfl fun P hPm => ?_)
      have hPne : P ≠ 0 := (mem_primeSet hPm).1.ne_zero
      simp only [eSt, evalP, hPne, ↓reduceDIte, Tgt]
    rw [hEq]
    exact l5Stage_err_R3 (w := w) hn100k (r3k0 n) (r3ErB n b) hk0 hErB.1
      (fun c hc => r3_hwn n (by omega) w hw4n c (le_trans hc (by unfold mBlock cfgR3; dsimp only; omega)))
      (r3_hwP n hn20 w hw4n) cZ (Tgt : ℤ) hBt hNM evalP
      (fun P hP hPm => by
        have hPne : P ≠ 0 := hP.out
        have hEqE : evalP P = l5EvalR3 n blkM W Tgt P (capR3 n) cNat LA LB := by
          funext L; simp only [evalP, hPne, ↓reduceDIte]
        rw [hEqE]
        exact l5EvalR3_spec hn100k (mem_primeSet hPm).2.1.le cNat LA LB le_rfl
          hLA_lt.nodup hLB_lt.nodup hLA_le hLB_le hLA_mem hLB_mem)
  -- Combine via `avg_list_sum` + `list_sum_le_const`
  calc avg (primeSet (r3L0 n) (r3k0 n)) (fun P =>
        E (if hP : P = 0 then ret false else
            haveI : NeZero P := ⟨hP⟩
            allRun (r3Nv n) n (r3Trun (w := w) aN t u P)) (wrongInd aZ (t : ℤ)))
      ≤ avg (primeSet (r3L0 n) (r3k0 n)) (fun P =>
          ((List.range (n * r3Nv n + 1)).map fun j => U_hs n + eSt P j).sum) :=
        avg_le_avg' _ _ _ hPrime
    _ = ((List.range (n * r3Nv n + 1)).map fun j =>
          U_hs n + avg (primeSet (r3L0 n) (r3k0 n)) (fun P => eSt P j)).sum := by
        rw [avg_list_sum]; congr 1; refine List.map_congr_left fun j _ => ?_
        rw [avg_add', avg_const' _ hne]
    _ ≤ ((List.range (n * r3Nv n + 1)).length : ℝ) * (U_hs n + UES_R3 n) :=
        list_sum_le_const _ _ _ fun j hj => by
          have hj' : j ≤ n * r3Nv n := by rw [List.mem_range] at hj; omega
          linarith [hStage j hj']
    _ = ((n * r3Nv n + 1 : ℕ) : ℝ) * (U_hs n + UES_R3 n) := by simp

open Classical in
/-- **Master Error Theorem for `LM08-R3` (`0.48238`)**:
Eventually for all `n ≥ N1`, every `b ≤ 2^(n/2^23)`, and every input `(aN, t)` with `aN i, t < 2^b`,
`r3FullRun` errs with probability at most `1/3`. -/
theorem r3_er_main :
    ∃ N1, ∀ n ≥ N1, ∀ {b : ℕ}, b ≤ 2 ^ (n / 2 ^ 23) →
      ∀ (aN : ℕ → ℕ) (t : ℕ), (∀ i : Fin n, aN i < 2 ^ b) → t < 2 ^ b →
        E (r3FullRun (w := BigOSpeedrun.SubsetSum.wordLength n b) (n := n) aN t)
          (wrongInd (fun i : Fin n => (aN i.val : ℤ)) (t : ℤ)) ≤ 1 / 3 := by
  obtain ⟨N1, hN1⟩ := eventually_atTop.1
    ((r3_low_total.and hsEstProg_err).and (eventually_ge_atTop (2 ^ 100)))
  refine ⟨N1, fun n hn b hb aN t ha ht => ?_⟩
  obtain ⟨⟨htot, hHsErr⟩, hn100⟩ := hN1 n hn
  have hn20 : 2 ^ 20 ≤ n := le_trans (by norm_num) hn100
  set w := BigOSpeedrun.SubsetSum.wordLength n b
  set aZ : Fin n → ℤ := fun i => (aN i.val : ℤ)
  have hwl : 4 * n + 4 * b + 7 ≤ w := r3_wl n b (by omega)
  have hw4n : 4 * n ≤ w := by omega
  by_cases hHi : l5HighDef (fun i : Fin n => (aN i.val : ℤ))
  · -- Case 1: High deficiency -> deterministic exact MITM, error = 0!
    have hiff : (∃ S : Finset (Fin n), ∑ i ∈ S, aN i.val = t) ↔
        (∃ S : Finset (Fin n), ∑ i ∈ S, aZ i = (t : ℤ)) := by
      constructor
      · rintro ⟨S, hS⟩; exact ⟨S, by simp only [aZ, ← Nat.cast_sum, hS]⟩
      · rintro ⟨S, hS⟩; refine ⟨S, ?_⟩
        have : ((∑ i ∈ S, aN i.val : ℕ) : ℤ) = (t : ℤ) := by rw [Nat.cast_sum]; exact hS
        exact_mod_cast this
    simp [r3FullRun, hHi, E_ret, wrongInd, hiff]
  · -- Case 2: Low deficiency -> combine `drawVec` isolation + `primeDraw` + `r3_body_err`!
    simp only [r3FullRun, hHi, ↓reduceIte]
    set R := ((n * r3Nv n + 1 : ℕ) : ℝ) * (U_hs n + UES_R3 n)
    have hR0 : 0 ≤ R := mul_nonneg (Nat.cast_nonneg _) (add_nonneg (by unfold U_hs; positivity) (by
      unfold UES_R3 U_badP_R3 U_miss_R3 U_ret_R3 U_pair_R3 BmaxR3; positivity))
    set qP := ((2 ^ (r3L0 n + r3k0 n) - (primeSet (r3L0 n) (r3k0 n)).card : ℝ) / 2 ^ (r3L0 n + r3k0 n)) ^ r3K0 n
    have hqP0 : 0 ≤ qP := by
      have hsub : primeSet (r3L0 n) (r3k0 n) ⊆ Finset.Ioc (2 ^ r3L0 n) (2 ^ (r3L0 n + r3k0 n)) := fun p hp =>
        mem_Ioc.mpr ⟨(mem_primeSet hp).2.1, (mem_primeSet hp).2.2⟩
      have h1 : (primeSet (r3L0 n) (r3k0 n)).card ≤ 2 ^ (r3L0 n + r3k0 n) :=
        (card_le_card hsub).trans (by rw [Nat.card_Ioc]; exact Nat.sub_le _ _)
      have h2 : ((primeSet (r3L0 n) (r3k0 n)).card : ℝ) ≤ 2 ^ (r3L0 n + r3k0 n) := by exact_mod_cast h1
      exact pow_nonneg (div_nonneg (by linarith) (by positivity)) _
    have hL0_ge : 2 ≤ r3L0 n := by unfold r3L0 Liu5.L0R3; omega
    have hk0 := r3_hk0 n hn20
    have hw0 := r3_hw0 n hn20 w hw4n
    have hNL := r3_hNL n
    have hL2 := r3_hL2 n (by omega)
    have hLw := r3_hLw n hn20 w hw4n
    set B : Option (Fin n → Fin (r3Nv n + 1)) → ℝ := fun o => match o with
      | none => (1 : ℝ)
      | some u => if IsoBad aZ (t : ℤ) u then 1 else 0
    have step2 : E (Prog.bind (drawVec (w := w) (r3Nv n) (r3Lv n) (r3Kv n) n) fun ou =>
          ou.elim (ret false) fun u =>
            Prog.bind (primeDraw (w := w) (r3L0 n) (r3k0 n) (r3K0 n)) fun optP =>
              optP.elim (ret false) fun P =>
                if hP : P = 0 then ret false else
                  haveI : NeZero P := ⟨hP⟩
                  allRun (r3Nv n) n (r3Trun (w := w) aN t u P)) (wrongInd aZ (t : ℤ)) ≤
        E (drawVec (w := w) (r3Nv n) (r3Lv n) (r3Kv n) n) (fun o => B o + (R + qP)) := by
      rw [E_bind]
      refine E_mono _ fun ou => ?_
      cases ou with
      | none =>
        simp only [Option.elim_none, E_ret, B]
        have := wrongInd_le_one aZ (t : ℤ) false
        linarith
      | some u =>
        simp only [Option.elim_some, B]
        by_cases hu : IsoBad aZ (t : ℤ) u
        · simp only [hu, ↓reduceIte]
          have := E_wrong_le_one aZ (t : ℤ) (primeDraw (w := w) (r3L0 n) (r3k0 n) (r3K0 n))
            (fun optP => optP.elim (ret false) fun P =>
              if hP : P = 0 then ret false else
                haveI : NeZero P := ⟨hP⟩
                allRun (r3Nv n) n (r3Trun (w := w) aN t u P))
          linarith
        · simp only [hu, ↓reduceIte, zero_add]
          rw [E_bind]
          have hg : ∀ optP : Option ℕ, 0 ≤ E (optP.elim (ret false) fun P =>
              if hP : P = 0 then ret false else
                haveI : NeZero P := ⟨hP⟩
                allRun (r3Nv n) n (r3Trun (w := w) aN t u P)) (wrongInd aZ (t : ℤ)) :=
            fun _ => E_wrong_nonneg aZ (t : ℤ) _
          have h1 := E_primeDraw_le (w := w) (r3L0 n) (r3k0 n) (r3K0 n) hw0 hL0_ge hk0 _ hg
          simp only [Option.elim_none, Option.elim_some, E_ret] at h1
          have h2 := r3_body_err hn100 hb hHsErr aN t ha ht hHi u hu
          have h3 : qP * wrongInd aZ (t : ℤ) false ≤ qP := by
            have := wrongInd_le_one aZ (t : ℤ) false; nlinarith
          linarith
    have step3 : E (drawVec (w := w) (r3Nv n) (r3Lv n) (r3Kv n) n) B ≤
        (1 - (1 - (1 / 2 : ℝ) ^ r3Kv n) ^ n) + n / ((r3Nv n : ℝ) + 1) := by
      by_cases hF : (univ.filter fun I : Finset (Fin n) => ∑ i ∈ I, aZ i = (t : ℤ)).Nonempty
      · refine le_trans (le_of_eq ?_) (drawVec_isolation (w := w) (r3Nv n) (r3Lv n) (r3Kv n) hNL hL2 hLw n _ hF)
        congr 1; funext o
        cases o with
        | none => rfl
        | some u => simp only [B, IsoBad, hF, true_and]
      · have h := drawVec_bad_le (w := w) (r3Nv n) (r3Lv n) (r3Kv n) hNL hL2 hLw n (fun _ => False) 0 (by simp)
        refine le_trans (le_of_eq ?_) (h.trans ?_)
        · congr 1; funext o
          cases o with
          | none => rfl
          | some u => simp only [B, IsoBad, hF, false_and, ↓reduceIte]
        · have : (0 : ℝ) ≤ n / ((r3Nv n : ℝ) + 1) := by positivity
          linarith
    calc _ ≤ E (drawVec (w := w) (r3Nv n) (r3Lv n) (r3Kv n) n) (fun o => B o + (R + qP)) := step2
      _ = E (drawVec (w := w) (r3Nv n) (r3Lv n) (r3Kv n) n) B + (R + qP) := by rw [E_add, E_const]
      _ ≤ (1 - (1 - (1 / 2 : ℝ) ^ r3Kv n) ^ n) + n / ((r3Nv n : ℝ) + 1) + qP + R := by linarith
      _ ≤ 1 / 3 := htot

end SS.Fast.Numbers

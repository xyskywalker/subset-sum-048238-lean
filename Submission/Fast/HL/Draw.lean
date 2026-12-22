import Submission.Fast.HL.DrawFold
import Submission.Fast.HL.Samp
import Submission.Fast.HL.PatPass
import Submission.Fast.Checksum.Samplers

/-!
# The phase and label draws of the checksum stage on the machine

`phiC aPhi`: `n` (in `dN`) draws `unifZ P (bitsFor P) K`, the values stored in `aPhi` at the machine indices;
`omC`: the labels, pattern by pattern. Both stop drawing at the first failure, so they read exactly the words
`drawFun` reads (`runP_drawFun_fold`).
-/

open Finset SS.Prob SS.Prob.Prog SS.Fast.Checksum

namespace SS.Fast.Impl.HL

scoped notation "dI" => (900 : ℕ)
scoped notation "dN" => (901 : ℕ)
scoped notation "dF" => (902 : ℕ)
scoped notation "dB" => (903 : ℕ)
scoped notation "dLc" => (904 : ℕ)
scoped notation "dT" => (905 : ℕ)
scoped notation "dAP" => (906 : ℕ)
scoped notation "dP" => (907 : ℕ)
scoped notation "dK" => (908 : ℕ)
scoped notation "dW" => (909 : ℕ)
scoped notation "dM" => (910 : ℕ)

/-! ## `2 ^ bitsFor m` -/

theorem pow_lt_iff_bitsFor (m a : ℕ) (ha : 1 ≤ a) : 2 ^ a < m ↔ a < bitsFor m := by
  unfold bitsFor
  by_cases hm : m - 1 = 0
  · rw [hm, Nat.log2_zero]
    have : 2 ≤ 2 ^ a := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ a := Nat.pow_le_pow_right (by norm_num) ha
    constructor <;> intro h <;> omega
  · have := Nat.le_log2 (k := a) hm
    constructor
    · intro h; have := this.2 (by omega); omega
    · intro h; have := this.1 (by omega); omega

theorem one_le_bitsFor (m : ℕ) : 1 ≤ bitsFor m := by unfold bitsFor; omega

def p2C : Cm :=
  .seq (.asg dT (.k 2)) (.rep dW dLc (.ite (.r dT) (.r dM) (.asg dT (.bin .mul (.r dT) (.k 2))) .skip))

section
variable {E : Env}

theorem p2C_run (σ : St) (m Lc : ℕ) (hM : σ.reg dM = m) (hL : σ.reg dLc = Lc) (hmw : m < 2 ^ E.w)
    (hLcw : Lc < 2 ^ E.w) (hbL : bitsFor m ≤ Lc + 1) (hbw : bitsFor m < E.w) :
    Runs E p2C σ fun τ c => c ≤ 15 * Lc + 10 ∧ τ.reg dT = 2 ^ bitsFor m ∧
      (∀ y, y ≠ dT → y ≠ dW → τ.reg y = σ.reg y) ∧ τ.arr = σ.arr ∧ τ.pos = σ.pos := by
  have hb1 := one_le_bitsFor m
  have h2w : (2 : ℕ) < 2 ^ E.w := by
    calc 2 = 2 ^ 1 := by norm_num
      _ < 2 ^ E.w := Nat.pow_lt_pow_right (by norm_num) (by omega)
  unfold p2C
  refine runs_asg_seq (by okt []; omega) ?_
  simp only [evn_k]
  have hσ1 : (σ.set dT 2).reg dLc = Lc := by simp [hL]
  refine runs_rep (by rw [hσ1]; exact hLcw) 12
    (fun j τ => τ.reg dT = 2 ^ min (j + 1) (bitsFor m) ∧ (∀ y, y ≠ dT → y ≠ dW → τ.reg y = σ.reg y) ∧
      τ.arr = σ.arr ∧ τ.pos = σ.pos) ?_ ?_ ?_
  · refine ⟨?_, fun y h1 _ => by simp [h1], rfl, rfl⟩
    simp only [St.set_reg, if_true]
    rw [Nat.min_eq_left (by omega)]; norm_num
  · intro j _ τ ⟨hT, hfr, ha, hp⟩
    have hTw : 2 ^ min (j + 1) (bitsFor m) < 2 ^ E.w := Nat.pow_lt_pow_right (by norm_num) (by omega)
    have hMτ : τ.reg dM = m := by rw [hfr _ (by decide) (by decide), hM]
    refine runs_ite (by okt [hT]; exact hTw) (by okt [hMτ]; omega) (fun hlt => ?_) (fun hlt => ?_)
    · simp only [evn_r, St.set_reg, show dT ≠ dW from by decide, show dM ≠ dW from by decide, if_false,
        hT, hMτ] at hlt
      have hlt' := (pow_lt_iff_bitsFor m _ (by omega)).1 hlt
      refine runs_asg (by okt [hT]; exact ⟨hTw, by
        rw [← pow_succ]; exact ⟨h2w, Nat.pow_lt_pow_right (by norm_num : 1 < 2)
          (show min (j + 1) (bitsFor m) + 1 < E.w by omega)⟩⟩) ?_
      simp only [ecost_r, ecost_k, ecost_bin, cc_two, evn_mul, evn_r, evn_k, St.set_reg, if_true,
        show dT ≠ dW from by decide, if_false, hT]
      refine ⟨by omega, ?_, fun y h1 h2 => by simp [h1, h2, hfr y h1 h2], ha, hp⟩
      rw [← pow_succ]; congr 1; omega
    · simp only [evn_r, St.set_reg, show dT ≠ dW from by decide, show dM ≠ dW from by decide, if_false,
        hT, hMτ] at hlt
      have hlt' : ¬ min (j + 1) (bitsFor m) < bitsFor m := fun h => hlt ((pow_lt_iff_bitsFor m _ (by omega)).2 h)
      refine runs_skip ?_
      simp only [ecost_r, St.set_reg, show dT ≠ dW from by decide, if_false, hT]
      refine ⟨by omega, ?_, fun y h1 h2 => by simp [h2, hfr y h1 h2], ha, hp⟩
      congr 1; omega
  · intro τ c hc ⟨hT, hfr, ha, hp⟩
    simp only [St.set_reg, show (904 : ℕ) ≠ 905 from by decide, if_false, hL] at hc hT ⊢
    refine ⟨by simp only [ecost_k, cc_two]; omega, ?_, fun y h1 h2 => by simp [h2, hfr y h1 h2], ha, hp⟩
    simp only [St.set_reg, show dT ≠ dW from by decide, if_false, hT]
    congr 1; omega

end

/-! ## Sampler facts on the tape -/

section
variable (E : Env) (ρw : ℕ → BitVec E.w)

theorem runP_unifCapped_lt (m L : ℕ) : ∀ (K p v : ℕ),
    (runP (unifCapped (w := E.w) m L K) ρw p).1 = some v → v < m
  | 0, p, v, h => by simp [unifCapped] at h
  | K + 1, p, v, h => by
    rw [runP_unifCapped E ρw m L K p] at h
    split_ifs at h with hlt
    · simp only [Option.some.injEq] at h; omega
    · exact runP_unifCapped_lt m L K (p + 1) v h

theorem runP_unifZ {P : ℕ} [NeZero P] (L K p : ℕ) :
    runP (unifZ (w := E.w) P L K) ρw p =
      ((runP (unifCapped (w := E.w) P L K) ρw p).1.map (fun v => (v : ZMod P)),
        (runP (unifCapped (w := E.w) P L K) ρw p).2) := by
  unfold unifZ; rw [runP_obind]
  rcases runP (unifCapped (w := E.w) P L K) ρw p with ⟨_ | v, r⟩ <;> rfl

theorem runP_labSamp {P : ℕ} [NeZero P] (a b L K p : ℕ) :
    runP (labSamp (w := E.w) P a b L K) ρw p =
      ((runP (unifCapped (w := E.w) (b * P) L K) ρw p).1.map
          (fun v => if v < a * P then some (v : ZMod P) else none),
        (runP (unifCapped (w := E.w) (b * P) L K) ρw p).2) := by
  unfold labSamp; rw [runP_obind]
  rcases runP (unifCapped (w := E.w) (b * P) L K) ρw p with ⟨_ | v, r⟩ <;> rfl

end

/-! ## The phases -/

def phiB (aPhi : ℕ) : Cm :=
  .ite (.k 0) (.r dF) (.seq unifC (.ite (.r sF) (.k 1) (.asg dF (.k 0)) (.sto aPhi (.r dI) (.r sV)))) .skip

def phiC (aPhi : ℕ) : Cm :=
  .seq (.asg dM (.r dP)) (.seq p2C (.seq (.asg sP (.r dT)) (.seq (.asg sM (.r dP)) (.seq (.asg sK (.r dK))
    (.seq (.asg dF (.k 1)) (.rep dI dN (phiB aPhi)))))))

theorem noSto_unifC : noSto unifC := by simp [noSto, unifC, unifB]

section
variable (E : Env) (ρw : ℕ → BitVec E.w) (hρ : ∀ r, (ρw r).toNat = E.ρ r)

/-- The loop invariant of the draws: position, flag and the values drawn so far. -/
def DInv {Ω : Type} (g : ℕ → Prog (BitVec E.w) (Option Ω)) (enc : Ω → ℕ) (a p0 k : ℕ) (τ : St) : Prop :=
  τ.pos = (dfold ρw g k (some [], p0)).2 ∧
    τ.reg dF = (if (dfold ρw g k (some [], p0)).1.isSome then 1 else 0) ∧
    ∀ l, (dfold ρw g k (some [], p0)).1 = some l → ∀ i (h : i < l.length), τ.arr a i = enc l[i]

theorem hρw_of (hρ : ∀ r, (ρw r).toNat = E.ρ r) (p : ℕ) : E.ρ p < 2 ^ E.w := by
  rw [← hρ]; exact (ρw p).isLt

include hρ in
theorem phiB_step {P : ℕ} [NeZero P] (aPhi K p0 k : ℕ) (τ : St)
    (hI : DInv E ρw (fun _ => unifZ (w := E.w) P (bitsFor P) K) ZMod.val aPhi p0 k τ)
    (hP : τ.reg sP = 2 ^ bitsFor P) (hL : bitsFor P < E.w) (hM : τ.reg sM = P) (hMw : P < 2 ^ E.w)
    (hK : τ.reg sK = K) (hKw : K < 2 ^ E.w) (hdI : τ.reg dI = k) (hkw : k < 2 ^ E.w) (hkA : E.A * (k + 1) ≤ 2 ^ (E.w - 1)) :
    Runs E (phiB aPhi) τ fun τ' c => c ≤ 23 * K + 40 ∧
      DInv E ρw (fun _ => unifZ (w := E.w) P (bitsFor P) K) ZMod.val aPhi p0 (k + 1) τ' ∧
      (∀ b, b ≠ aPhi → τ'.arr b = τ.arr b) := by
  obtain ⟨hpos, hF, harr⟩ := hI
  have hρw := hρw_of E ρw hρ
  have hw1 : 1 ≤ E.w := by omega
  have h1w : (1 : ℕ) < 2 ^ E.w := Nat.one_lt_two_pow (by omega)
  set D := dfold ρw (fun _ => unifZ (w := E.w) P (bitsFor P) K) k (some [], p0) with hD
  have hD1 : dfold ρw (fun _ => unifZ (w := E.w) P (bitsFor P) K) (k + 1) (some [], p0) =
      dstep ρw (fun _ => unifZ (w := E.w) P (bitsFor P) K) D k := dfold_succ _ _ _ _
  rcases hDo : D.1 with _ | l
  · -- already failed: skip
    rw [hDo] at hF
    simp only [Option.isSome_none, Bool.false_eq_true, if_false] at hF
    refine runs_ite (by okt []; omega) (by okt [hF]; omega) (fun h => by simp [hF] at h) (fun _ => ?_)
    refine runs_skip ⟨by simp, ?_, fun _ _ => rfl⟩
    have hs : dstep ρw (fun _ => unifZ (w := E.w) P (bitsFor P) K) D k = D := by
      unfold dstep; rw [hDo]
    unfold DInv; rw [hD1, hs]
    exact ⟨hpos, by rw [hDo]; simpa using hF, fun l' hl' => by rw [hDo] at hl'; cases hl'⟩
  · rw [hDo] at hF
    simp only [Option.isSome_some, if_true] at hF
    have hlen : l.length = k := dfold_length ρw _ k p0 l (by rw [← hD, hDo])
    refine runs_ite (by okt []; omega) (by okt [hF]; omega) (fun _ => ?_) (fun h => by simp [hF] at h)
    obtain ⟨τ1, c1, hd1, hc1, hp1, hF1, hV1⟩ :=
      unifC_den E ρw hρ τ P (bitsFor P) K hP hL hM hMw hK hKw hρw
    have hfr1 := den_frame unifC τ τ1 (by rw [hd1])
    have har1 := den_arr unifC τ τ1 noSto_unifC (by rw [hd1])
    have hdF1 : τ1.reg dF = 1 := by rw [hfr1 dF (by decide), hF]
    have hdI1 : τ1.reg dI = k := by rw [hfr1 dI (by decide), hdI]
    refine runs_seq ⟨τ1, c1, hd1, ?_⟩
    have hstep : dstep ρw (fun _ => unifZ (w := E.w) P (bitsFor P) K) D k =
        ((runP (unifCapped (w := E.w) P (bitsFor P) K) ρw D.2).1.map (fun v => l ++ [(v : ZMod P)]),
          (runP (unifCapped (w := E.w) P (bitsFor P) K) ρw D.2).2) := by
      unfold dstep; rw [hDo]; simp only; rw [runP_unifZ]; simp [Option.map_map, Function.comp_def]
    rw [← hpos] at hstep
    rcases hu : (runP (unifCapped (w := E.w) P (bitsFor P) K) ρw τ.pos) with ⟨_ | v, r'⟩
    · rw [hu] at hF1 hp1
      simp only [Option.isSome_none, Bool.false_eq_true, if_false] at hF1
      refine runs_ite (by okt [hF1]; omega) (by okt []; omega) (fun _ => ?_) (fun h => by simp [hF1] at h)
      refine runs_asg (by okt []; omega) ⟨by simp; omega, ?_, fun b _ => by simp [har1]⟩
      unfold DInv; rw [hD1, hstep, hu]
      refine ⟨by simpa using hp1, by simp, fun l' hl' => by simp at hl'⟩
    · rw [hu] at hF1 hp1
      simp only [Option.isSome_some, if_true] at hF1
      have hV : τ1.reg sV = v := hV1 v (by rw [hu])
      have hvP : v < P := runP_unifCapped_lt E ρw P (bitsFor P) K τ.pos v (by rw [hu])
      refine runs_ite (by okt [hF1]; omega) (by okt []; omega) (fun h => by simp [hF1] at h) (fun _ => ?_)
      refine runs_sto (by okt [hdI1]; omega) (by okt [hV]; omega) (by simp only [evn_r, hdI1]; exact hkA) ?_
      simp only [evn_r, hdI1, hV]
      refine ⟨by simp; omega, ?_, fun b hb => by funext j; simp [St.setA_arr, hb, har1]⟩
      unfold DInv; rw [hD1, hstep, hu]
      refine ⟨by simpa using hp1, by simpa using hdF1, ?_⟩
      intro l' hl' i hi
      simp at hl'
      subst hl'
      simp only [St.setA_arr, true_and]
      rw [List.length_append, List.length_singleton] at hi
      by_cases hik : i < l.length
      · rw [if_neg (by omega), List.getElem_append_left hik, har1]
        exact harr l hDo i hik
      · have hik' : i = k := by omega
        subst hik'
        rw [if_pos rfl]
        simp only [← hlen, List.getElem_append_right (le_refl _), Nat.sub_self, List.getElem_singleton]
        rw [ZMod.val_cast_of_lt hvP]


theorem runs_asg_seq' {x : ℕ} {e : Ex} {t : Cm} {σ : St} {Q : St → ℕ → Prop} (v : ℕ) (he : okE E σ e)
    (hv : evn σ e = v)
    (h : ∀ σ' : St, σ'.reg x = v → (∀ y, y ≠ x → σ'.reg y = σ.reg y) → σ'.arr = σ.arr → σ'.pos = σ.pos →
      Runs E t σ' fun τ c => Q τ (ecost e + 1 + c)) : Runs E (.seq (.asg x e) t) σ Q :=
  runs_asg_seq he (hv ▸ h _ (by simp) (fun y hy => by simp [hy]) (by simp) (by simp))

theorem DInv_set {Ω : Type} (g : ℕ → Prog (BitVec E.w) (Option Ω)) (enc : Ω → ℕ) (a p0 k : ℕ) (τ : St)
    (x v : ℕ) (hx : x ≠ dF) (h : DInv E ρw g enc a p0 k τ) : DInv E ρw g enc a p0 k (τ.set x v) := by
  obtain ⟨h1, h2, h3⟩ := h
  exact ⟨by simpa using h1, by simp [Ne.symm hx, h2], by simpa using h3⟩

include hρ in
/-- **The phase draws.** `phiC aPhi` reads exactly the words of `drawFun eC (fun _ => unifZ P (bitsFor P) K)`,
raises `dF` iff that draw succeeds, and then stores `(φ x).val` at `aPhi[(eC x).val]`. -/
theorem phiC_runs {P : ℕ} [NeZero P] {ι : Type} {n : ℕ} (eC : ι ≃ Fin n) (aPhi K Lc : ℕ) (σ : St)
    (hN : σ.reg dN = n) (hPr : σ.reg dP = P) (hKr : σ.reg dK = K) (hLr : σ.reg dLc = Lc)
    (hbL : bitsFor P ≤ Lc + 1) (hbw : bitsFor P < E.w) (hPw : P < 2 ^ E.w) (hKw : K < 2 ^ E.w)
    (hLcw : Lc < 2 ^ E.w) (hnw : n < 2 ^ E.w) (hnA : E.A * (n + 1) ≤ 2 ^ (E.w - 1)) :
    Runs E (phiC aPhi) σ fun τ c => c ≤ n * (23 * K + 43) + 15 * Lc + 40 ∧
      τ.pos = (runP (Fast.drawFun eC (fun _ => unifZ (w := E.w) P (bitsFor P) K)) ρw σ.pos).2 ∧
      (τ.reg dF = 1 ↔ (runP (Fast.drawFun eC (fun _ => unifZ (w := E.w) P (bitsFor P) K)) ρw σ.pos).1.isSome) ∧
      (∀ f, (runP (Fast.drawFun eC (fun _ => unifZ (w := E.w) P (bitsFor P) K)) ρw σ.pos).1 = some f →
        ∀ x, τ.arr aPhi (eC x).val = (f x).val) ∧
      (∀ b, b ≠ aPhi → τ.arr b = σ.arr b) := by
  have hb1 := one_le_bitsFor P
  have hTw : 2 ^ bitsFor P < 2 ^ E.w := Nat.pow_lt_pow_right (by norm_num) hbw
  have h1w : 1 < 2 ^ E.w := Nat.one_lt_two_pow (by omega)
  obtain ⟨hrun, hall, hget⟩ := runP_drawFun_fold ρw eC (fun _ => unifZ (w := E.w) P (bitsFor P) K)
    (fun _ => unifZ (w := E.w) P (bitsFor P) K) (fun _ => rfl) σ.pos
  refine runs_asg_seq' E P (by okt [hPr]; omega) (by simp [hPr]) fun σ1 h1M h1f h1a h1p => ?_
  refine runs_seq ?_
  obtain ⟨τ2, c2, hd2, hc2, hT2, hfr2, har2, hp2⟩ :=
    p2C_run σ1 P Lc h1M (by rw [h1f _ (by decide), hLr]) hPw hLcw hbL hbw
  refine ⟨τ2, c2, hd2, ?_⟩
  have h2 : ∀ y, y ≠ dT → y ≠ dW → y ≠ dM → τ2.reg y = σ.reg y := fun y a b c => by
    rw [hfr2 y a b, h1f y c]
  refine runs_asg_seq' E (2 ^ bitsFor P) (by okt [hT2]; omega) (by simp [hT2]) fun σ3 h3P h3f h3a h3p => ?_
  have h2P : τ2.reg dP = P := by rw [h2 _ (by decide) (by decide) (by decide), hPr]
  have h2K : τ2.reg dK = K := by rw [h2 _ (by decide) (by decide) (by decide), hKr]
  have h3dP : σ3.reg dP = P := by rw [h3f _ (by decide), h2P]
  refine runs_asg_seq' E P (by okt [h3dP]; omega) (by simp [h3dP]) fun σ4 h4M h4f h4a h4p => ?_
  have h4dK : σ4.reg dK = K := by rw [h4f _ (by decide), h3f _ (by decide), h2K]
  refine runs_asg_seq' E K (by okt [h4dK]; omega) (by simp [h4dK]) fun σ5 h5K h5f h5a h5p => ?_
  refine runs_asg_seq' E 1 (by okt []; omega) (by simp) fun σ6 h6F h6f h6a h6p => ?_
  have h6N : σ6.reg dN = n := by
    rw [h6f _ (by decide), h5f _ (by decide), h4f _ (by decide), h3f _ (by decide),
      h2 _ (by decide) (by decide) (by decide), hN]
  have h6P : σ6.reg sP = 2 ^ bitsFor P := by
    rw [h6f _ (by decide), h5f _ (by decide), h4f _ (by decide), h3P]
  have h6M : σ6.reg sM = P := by rw [h6f _ (by decide), h5f _ (by decide), h4M]
  have h6K : σ6.reg sK = K := by rw [h6f _ (by decide), h5K]
  have h6arr : σ6.arr = σ.arr := by rw [h6a, h5a, h4a, h3a, har2, h1a]
  have h6pos : σ6.pos = σ.pos := by rw [h6p, h5p, h4p, h3p, hp2, h1p]
  let g : ℕ → Prog (BitVec E.w) (Option (ZMod P)) := fun _ => unifZ (w := E.w) P (bitsFor P) K
  refine runs_rep (by rw [h6N]; exact hnw) (23 * K + 40)
    (fun k τ => DInv E ρw g ZMod.val aPhi σ.pos k τ ∧
      (∀ y, y ∉ wr (phiB aPhi) → y ≠ dI → τ.reg y = σ6.reg y) ∧ (∀ b, b ≠ aPhi → τ.arr b = σ6.arr b))
    ⟨⟨by simp [dfold, h6pos], by simp [dfold, h6F], fun l hl i hi => by
        simp [dfold] at hl; subst hl; simp at hi⟩,
      fun _ _ _ => rfl, fun _ _ => rfl⟩ ?_ ?_
  · intro k hk τ ⟨hD, hfr, har⟩
    rw [h6N] at hk
    have hr : ∀ y, y ∉ wr (phiB aPhi) → y ≠ dI → (τ.set dI k).reg y = σ6.reg y := fun y hy hyI => by
      simp only [St.set_reg, if_neg hyI]; exact hfr y hy hyI
    have hnot : ∀ y, y ∈ [sP, sM, sK] → y ∉ wr (phiB aPhi) := by
      intro y hy; simp at hy; rcases hy with rfl | rfl | rfl <;> simp [wr, phiB, unifC, unifB]
    refine ((phiB_step E ρw hρ aPhi K σ.pos k (τ.set dI k) (DInv_set E ρw _ _ _ _ _ τ _ _ (by decide) hD)
      (by rw [hr _ (hnot _ (by simp)) (by decide), h6P]) hbw
      (by rw [hr _ (hnot _ (by simp)) (by decide), h6M]) hPw
      (by rw [hr _ (hnot _ (by simp)) (by decide), h6K]) hKw (by simp) (by omega)
      (le_trans (Nat.mul_le_mul_left _ (by omega)) hnA)).frame).mono ?_
    rintro τ' c ⟨⟨hc, hD', har'⟩, hfr'⟩
    refine ⟨hc, hD', fun y hy hyI => by rw [hfr' y hy]; exact hr y hy hyI, fun b hb => by
      rw [har' b hb]; simp only [St.set_arr]; exact har b hb⟩
  · intro τ c' hc' ⟨⟨hpos, hF, harr⟩, _, har⟩
    simp only [h6N] at hc' hpos hF harr ⊢
    have e1 : n * (23 * K + 40 + 3) = n * (23 * K + 43) := by ring
    refine ⟨by simp only [ecost, cc_one]; omega, by simp only [St.set_pos]; rw [hpos, hrun], ?_, ?_, ?_⟩
    · simp only [St.set_reg, show dF ≠ dI from by decide, if_false, hF, hall]
      rw [← hall]; split_ifs with h <;> simp [h]
    · intro f hf x
      obtain ⟨l, hl⟩ := Option.isSome_iff_exists.mp (by rw [← hall, hf]; rfl :
        (dfold ρw g n (some [], σ.pos)).1.isSome)
      have hx := hget f l hf hl x
      rw [List.getElem?_eq_some_iff] at hx
      obtain ⟨hlt, hx⟩ := hx
      simp only [St.set_arr]; rw [harr l hl _ hlt, hx]
    · intro b hb; simp only [St.set_arr]; rw [har b hb, h6arr]

include hρ in
/-- `phiC_runs` as a statement about `den`, with the registers it leaves alone. -/
theorem phiC_den {P : ℕ} [NeZero P] {ι : Type} {n : ℕ} (eC : ι ≃ Fin n) (aPhi K Lc : ℕ) (σ : St)
    (hN : σ.reg dN = n) (hPr : σ.reg dP = P) (hKr : σ.reg dK = K) (hLr : σ.reg dLc = Lc)
    (hbL : bitsFor P ≤ Lc + 1) (hbw : bitsFor P < E.w) (hPw : P < 2 ^ E.w) (hKw : K < 2 ^ E.w)
    (hLcw : Lc < 2 ^ E.w) (hnw : n < 2 ^ E.w) (hnA : E.A * (n + 1) ≤ 2 ^ (E.w - 1)) :
    ∃ τ c, den E (phiC aPhi) σ = (.ok τ, c) ∧ c ≤ n * (23 * K + 43) + 15 * Lc + 40 ∧
      τ.pos = (runP (Fast.drawFun eC (fun _ => unifZ (w := E.w) P (bitsFor P) K)) ρw σ.pos).2 ∧
      (τ.reg dF = 1 ↔ (runP (Fast.drawFun eC (fun _ => unifZ (w := E.w) P (bitsFor P) K)) ρw σ.pos).1.isSome) ∧
      (∀ f, (runP (Fast.drawFun eC (fun _ => unifZ (w := E.w) P (bitsFor P) K)) ρw σ.pos).1 = some f →
        ∀ x, τ.arr aPhi (eC x).val = (f x).val) ∧
      (∀ b, b ≠ aPhi → τ.arr b = σ.arr b) ∧
      (∀ y, y < 400 ∨ (406 < y ∧ y < 900) ∨ 910 < y ∨ y = dN ∨ y = dB ∨ y = dLc ∨ y = dAP ∨ y = dP ∨
        y = dK → τ.reg y = σ.reg y) := by
  obtain ⟨τ, c, hd, ⟨h1, h2, h3, h4, h5⟩, hfr⟩ :=
    (phiC_runs E ρw hρ eC aPhi K Lc σ hN hPr hKr hLr hbL hbw hPw hKw hLcw hnw hnA).frame
  refine ⟨τ, c, hd, h1, h2, h3, h4, h5, fun y hy => hfr y ?_⟩
  simp [wr, phiC, p2C, phiB, unifC, unifB]
  omega

end

end SS.Fast.Impl.HL

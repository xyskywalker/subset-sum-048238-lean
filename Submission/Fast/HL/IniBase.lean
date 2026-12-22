import Submission.Fast.HL.Sqrt
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Init routine, part 1: straight-line blocks and three counted loops

* `iniAsgL l`: a list of assignments whose expressions are pure (registers, constants, machine operations) and read
  no register the block writes. `iniAsgL_den`: the block's meaning, every target gets the value of its expression
  in the starting state (`iniSetL`), cost `iniCostL l`.
* `iniLogC x lg i`: `lg := log₂ (reg x)`; `iniPowC b e p i`: `p := (reg b) ^ (reg e)`;
  `iniSumC a nr s i`: `s := Σ_{j < reg nr} arr a j`.
-/

namespace SS.Fast.Impl.HL

/-- Pure expressions: no array or read-only loads. -/
def iniPure : Ex → Bool
  | .r _ => true
  | .k _ => true
  | .bin _ a b => iniPure a && iniPure b
  | _ => false

/-- The registers an expression reads. -/
def iniRd : Ex → List ℕ
  | .r i => [i]
  | .k _ => []
  | .bin _ a b => iniRd a ++ iniRd b
  | .ld _ e => iniRd e
  | .ro e => iniRd e

def iniAsgL : List (ℕ × Ex) → Cm
  | [] => .skip
  | (x, e) :: l => .seq (.asg x e) (iniAsgL l)

def iniCostL : List (ℕ × Ex) → ℕ
  | [] => 0
  | (_, e) :: l => ecost e + 1 + iniCostL l

/-- The check that a block is pure and reads none of the registers in `T`. -/
def iniOkL (T : List ℕ) (l : List (ℕ × Ex)) : Bool :=
  l.all fun p => iniPure p.2 && (iniRd p.2).all fun i => !(T.contains i)

section
variable {E : Env}

theorem ini_ev_shr {σ : St} {a b : Ex} {x y : ℕ} (ha : ev E σ a = x) (hb : ev E σ b = y) :
    ev E σ (.bin .shr a b) = x >>> y := by simp only [ev, ha, hb]; rfl

theorem ini_sf_pure (σ : St) : ∀ e : Ex, iniPure e = true → sf E σ e = true
  | .r _, _ => rfl
  | .k _, _ => rfl
  | .bin _ a b, h => by
    simp only [iniPure, Bool.and_eq_true] at h
    simp only [sf, ini_sf_pure σ a h.1, ini_sf_pure σ b h.2, Bool.and_self]
  | .ld _ _, h => by simp [iniPure] at h
  | .ro _, h => by simp [iniPure] at h

theorem ini_ev_frame {σ σ' : St} : ∀ e : Ex, iniPure e = true → (∀ i ∈ iniRd e, σ'.reg i = σ.reg i) →
    ev E σ' e = ev E σ e
  | .r i, _, h => by simp only [ev]; rw [h i (by simp [iniRd])]
  | .k _, _, _ => rfl
  | .bin _ a b, hp, h => by
    simp only [iniPure, Bool.and_eq_true] at hp
    simp only [ev]
    rw [ini_ev_frame a hp.1 (fun i hi => h i (by simp [iniRd, hi])),
      ini_ev_frame b hp.2 (fun i hi => h i (by simp [iniRd, hi]))]
  | .ld _ _, hp, _ => by simp [iniPure] at hp
  | .ro _, hp, _ => by simp [iniPure] at hp

/-- The state after the block: each target set to its expression's value in `σ0`. -/
def iniSetL (E : Env) (σ0 : St) : St → List (ℕ × Ex) → St
  | σ, [] => σ
  | σ, (x, e) :: l => iniSetL E σ0 (σ.set x (ev E σ0 e % 2 ^ E.w)) l

theorem iniOkL_mem {T : List ℕ} {l : List (ℕ × Ex)} (h : iniOkL T l = true) :
    ∀ p ∈ l, iniPure p.2 = true ∧ ∀ i ∈ iniRd p.2, i ∉ T := by
  intro p hp
  simp only [iniOkL, List.all_eq_true, Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_any_beq,
    List.any_eq_false, beq_iff_eq] at h
  obtain ⟨h1, h2⟩ := h p hp
  exact ⟨h1, fun i hi hT => h2 i hi i hT rfl⟩

theorem iniAsgL_den (σ0 : St) (T : List ℕ) : ∀ (l : List (ℕ × Ex)) (σ : St),
    (∀ p ∈ l, iniPure p.2 = true ∧ ∀ i ∈ iniRd p.2, i ∉ T) → (∀ i, i ∉ T → σ.reg i = σ0.reg i) →
    (∀ p ∈ l, p.1 ∈ T) → den E (iniAsgL l) σ = (.ok (iniSetL E σ0 σ l), iniCostL l)
  | [], σ, _, _, _ => rfl
  | (x, e) :: l, σ, hp, hr, hT => by
    have hpe := hp (x, e) (by simp)
    have hev : ev E σ e = ev E σ0 e := ini_ev_frame e hpe.1 (fun i hi => hr i (hpe.2 i hi))
    have h1 : den E (.asg x e) σ = (.ok (σ.set x (ev E σ0 e % 2 ^ E.w)), ecost e + 1) := by
      simp only [den, ini_sf_pure σ e hpe.1, if_true, hev]
    have hxT : x ∈ T := hT (x, e) (by simp)
    have ih := iniAsgL_den σ0 T l (σ.set x (ev E σ0 e % 2 ^ E.w)) (fun p hq => hp p (by simp [hq]))
      (fun i hi => by
        simp only [St.set_reg]
        rw [if_neg (by rintro rfl; exact hi hxT)]; exact hr i hi)
      (fun p hq => hT p (by simp [hq]))
    simp only [iniAsgL, iniCostL]
    rw [den_seq h1 ih]; rfl

theorem iniSetL_arr (σ0 : St) : ∀ (l : List (ℕ × Ex)) (σ : St), (iniSetL E σ0 σ l).arr = σ.arr
  | [], _ => rfl
  | (_, _) :: l, σ => by simp only [iniSetL]; rw [iniSetL_arr σ0 l]; rfl

theorem iniSetL_pos (σ0 : St) : ∀ (l : List (ℕ × Ex)) (σ : St), (iniSetL E σ0 σ l).pos = σ.pos
  | [], _ => rfl
  | (_, _) :: l, σ => by simp only [iniSetL]; rw [iniSetL_pos σ0 l]; rfl

theorem iniSetL_out (σ0 : St) (y : ℕ) : ∀ (l : List (ℕ × Ex)) (σ : St), y ∉ l.map Prod.fst →
    (iniSetL E σ0 σ l).reg y = σ.reg y
  | [], _, _ => rfl
  | (x, e) :: l, σ, h => by
    simp only [List.map_cons, List.mem_cons, not_or] at h
    simp only [iniSetL]; rw [iniSetL_out σ0 y l _ h.2]; simp [h.1]

theorem iniSetL_lookup (σ0 : St) (y : ℕ) (v : Ex) : ∀ (l : List (ℕ × Ex)) (σ : St), (l.map Prod.fst).Nodup →
    l.lookup y = some v → (iniSetL E σ0 σ l).reg y = ev E σ0 v % 2 ^ E.w
  | [], _, _, h => by simp at h
  | (x, e) :: l, σ, hn, h => by
    simp only [List.map_cons, List.nodup_cons] at hn
    simp only [iniSetL]
    by_cases hyx : y = x
    · subst hyx
      simp only [List.lookup, beq_self_eq_true, Option.some.injEq] at h
      subst h
      rw [iniSetL_out σ0 y l _ hn.1]; simp
    · have h' : l.lookup y = some v := by
        simpa [List.lookup, show (y == x) = false from by simpa using hyx] using h
      exact iniSetL_lookup σ0 y v l _ hn.2 h'

/-! ## `lg := log₂ x` -/

def iniLogC (x lg i : ℕ) : Cm :=
  .seq (.asg lg (.k 0)) (.rep i x (.ite (.k 0) (.bin .shr (.r x) (.bin .add (.r i) (.k 1)))
    (.asg lg (.bin .add (.r i) (.k 1))) .skip))

theorem ini_log_step (X k : ℕ) (hk : k < X) : 0 < X >>> (k + 1) ↔ k + 1 ≤ Nat.log2 X := by
  rw [Nat.shiftRight_eq_div_pow, Nat.div_pos_iff, Nat.le_log2 (by omega)]
  exact ⟨fun h => h.2, fun h => ⟨by positivity, h⟩⟩

theorem iniLogC_den (σ : St) (x lg i X : ℕ) (hlx : lg ≠ x) (hix : i ≠ x) (hil : i ≠ lg) (hw : 1 ≤ E.w)
    (hX : σ.reg x = X) (hXw : X < 2 ^ E.w) :
    ∃ τ c, den E (iniLogC x lg i) σ = (.ok τ, c) ∧ c ≤ 18 * X + 5 ∧ τ.reg lg = Nat.log2 X ∧
      (∀ y, y ≠ lg → y ≠ i → τ.reg y = σ.reg y) ∧ τ.arr = σ.arr ∧ τ.pos = σ.pos := by
  have hp0 : (0 : ℕ) < 2 ^ E.w := by positivity
  have h1 : den E (.asg lg (.k 0)) σ = (.ok (σ.set lg 0), cc 0 + 1) :=
    den_asg_eq rfl (ev_k hp0) hp0
  set σ1 := σ.set lg 0
  have hN : σ1.reg x = X := by simp [σ1, St.set_reg, Ne.symm hlx, hX]
  let I : ℕ → St → Prop := fun k τ => τ.reg lg = min k (Nat.log2 X) ∧
    (∀ y, y ≠ lg → y ≠ i → τ.reg y = σ.reg y) ∧ τ.arr = σ.arr ∧ τ.pos = σ.pos
  have hI0 : I 0 σ1 := ⟨by simp [σ1], fun y h1 _ => by simp [σ1, h1], rfl, rfl⟩
  obtain ⟨τ, c', hd, hc, hI⟩ := rep_inv (s := .ite (.k 0) (.bin .shr (.r x) (.bin .add (.r i) (.k 1)))
      (.asg lg (.bin .add (.r i) (.k 1))) .skip) (c := i) (by rw [hN]; exact hXw) 15 I hI0 (by
    intro k hk τ ⟨hl, hr, ha, hpo⟩
    rw [hN] at hk
    have hxk : (τ.set i k).reg x = X := by simp [St.set_reg, Ne.symm hix, hr x (Ne.symm hlx) (Ne.symm hix), hX]
    have hik : (τ.set i k).reg i = k := by simp
    have e1 : ev E (τ.set i k) (.bin .add (.r i) (.k 1)) = k + 1 :=
      ev_add (ev_r' hik (by omega)) (ev_k (by omega)) (by omega)
    have e2 : ev E (τ.set i k) (.bin .shr (.r x) (.bin .add (.r i) (.k 1))) = X >>> (k + 1) :=
      ini_ev_shr (ev_r' hxk hXw) e1
    by_cases hc : k + 1 ≤ Nat.log2 X
    · rw [den_ite_lt rfl rfl (ev_k hp0) e2 ((ini_log_step X k hk).2 hc),
        den_asg_eq rfl e1 (by omega)]
      refine ⟨_, _, rfl, by simp, ?_, fun y h1 h2 => ?_, ha, hpo⟩
      · simp only [St.set_reg, if_true]; omega
      · simp [St.set_reg, h1, h2, hr y h1 h2]
    · rw [den_ite_ge rfl rfl (ev_k hp0) e2 (fun h => hc ((ini_log_step X k hk).1 h))]
      refine ⟨_, _, rfl, by simp [den], ?_, fun y h1 h2 => ?_, ha, hpo⟩
      · simp only [St.set_reg, if_neg (Ne.symm hil)]; rw [hl]; omega
      · simp [St.set_reg, h2, hr y h1 h2])
  refine ⟨τ.set i (σ1.reg x), _, den_seq h1 hd, ?_, ?_, ?_, hI.2.2.1, hI.2.2.2⟩
  · rw [hN] at hc; simp at hc ⊢; omega
  · simp only [St.set_reg, if_neg (Ne.symm hil)]; rw [hI.1, hN]
    exact min_eq_right (Nat.log2_le_self X)
  · intro y h1 h2; simp only [St.set_reg, if_neg h2]; exact hI.2.1 y h1 h2

/-! ## `p := b ^ e` -/

def iniPowC (b e p i : ℕ) : Cm :=
  .seq (.asg p (.k 1)) (.rep i e (.asg p (.bin .mul (.r p) (.r b))))

theorem iniPowC_den (σ : St) (b e p i B N : ℕ) (hpb : p ≠ b) (hpe : p ≠ e) (hip : i ≠ p) (hib : i ≠ b)
    (hie : i ≠ e) (hw : 1 ≤ E.w) (hB : σ.reg b = B) (hNe : σ.reg e = N) (hB1 : 1 ≤ B) (hBw : B ^ N < 2 ^ E.w)
    (hNw : N < 2 ^ E.w) :
    ∃ τ c, den E (iniPowC b e p i) σ = (.ok τ, c) ∧ c ≤ 7 * N + 7 ∧ τ.reg p = B ^ N ∧
      (∀ y, y ≠ p → y ≠ i → τ.reg y = σ.reg y) ∧ τ.arr = σ.arr ∧ τ.pos = σ.pos := by
  have h2 : (2 : ℕ) ≤ 2 ^ E.w := by
    calc (2 : ℕ) = 2 ^ 1 := rfl
      _ ≤ 2 ^ E.w := Nat.pow_le_pow_right (by norm_num) hw
  have h1 : den E (.asg p (.k 1)) σ = (.ok (σ.set p 1), cc 1 + 1) := den_asg_eq rfl (ev_k (by omega)) (by omega)
  set σ1 := σ.set p 1
  have hN : σ1.reg e = N := by simp [σ1, St.set_reg, Ne.symm hpe, hNe]
  have hBk : ∀ k ≤ N, B ^ k < 2 ^ E.w := fun k hk =>
    lt_of_le_of_lt (Nat.pow_le_pow_right hB1 hk) hBw
  let I : ℕ → St → Prop := fun k τ => τ.reg p = B ^ k ∧
    (∀ y, y ≠ p → y ≠ i → τ.reg y = σ.reg y) ∧ τ.arr = σ.arr ∧ τ.pos = σ.pos
  have hI0 : I 0 σ1 := ⟨by simp [σ1], fun y h1 _ => by simp [σ1, h1], rfl, rfl⟩
  obtain ⟨τ, c', hd, hc, hI⟩ := rep_inv (s := .asg p (.bin .mul (.r p) (.r b))) (c := i)
      (by rw [hN]; exact hNw) 4 I hI0 (by
    intro k hk τ ⟨hl, hr, ha, hpo⟩
    rw [hN] at hk
    have hbk : (τ.set i k).reg b = B := by simp [St.set_reg, Ne.symm hib, hr b (Ne.symm hpb) (Ne.symm hib), hB]
    have hpk : (τ.set i k).reg p = B ^ k := by simp [St.set_reg, Ne.symm hip, hl]
    have hmul : B ^ k * B < 2 ^ E.w := by rw [← pow_succ]; exact hBk (k + 1) (by omega)
    have e1 : ev E (τ.set i k) (.bin .mul (.r p) (.r b)) = B ^ k * B :=
      ev_mul (ev_r' hpk (hBk k (by omega))) (ev_r' hbk (lt_of_le_of_lt (by
        calc B = B ^ 1 := (pow_one B).symm
          _ ≤ B ^ N := Nat.pow_le_pow_right hB1 (by omega)) hBw)) hmul
    rw [den_asg_eq rfl e1 hmul]
    refine ⟨_, _, rfl, by simp, by simp [pow_succ], fun y h1 h2 => ?_, ha, hpo⟩
    simp [St.set_reg, h1, h2, hr y h1 h2])
  refine ⟨τ.set i (σ1.reg e), _, den_seq h1 hd, ?_, ?_, ?_, hI.2.2.1, hI.2.2.2⟩
  · rw [hN] at hc; simp at hc ⊢; omega
  · simp only [St.set_reg, if_neg (Ne.symm hip)]; rw [hI.1, hN]
  · intro y h1 h2; simp only [St.set_reg, if_neg h2]; exact hI.2.1 y h1 h2

/-! ## `s := Σ_{j < n} arr a j` -/

def iniSumC (a nr s i : ℕ) : Cm :=
  .seq (.asg s (.k 0)) (.rep i nr (.asg s (.bin .add (.r s) (.ld a (.r i)))))

theorem iniSumC_den (σ : St) (a nr s i n : ℕ) (f : ℕ → ℕ) (hsn : s ≠ nr) (his : i ≠ s) (hin : i ≠ nr)
    (hn : σ.reg nr = n) (hnw : n < 2 ^ E.w) (hf : ∀ j < n, σ.arr a j = f j)
    (hS : ∑ j ∈ Finset.range n, f j < 2 ^ E.w) (hA : E.A * (n + 1) ≤ 2 ^ (E.w - 1)) :
    ∃ τ c, den E (iniSumC a nr s i) σ = (.ok τ, c) ∧ c ≤ 10 * n + 5 ∧ τ.reg s = ∑ j ∈ Finset.range n, f j ∧
      (∀ y, y ≠ s → y ≠ i → τ.reg y = σ.reg y) ∧ τ.arr = σ.arr ∧ τ.pos = σ.pos := by
  have hp0 : (0 : ℕ) < 2 ^ E.w := by positivity
  have h1 : den E (.asg s (.k 0)) σ = (.ok (σ.set s 0), cc 0 + 1) := den_asg_eq rfl (ev_k hp0) hp0
  set σ1 := σ.set s 0
  have hN : σ1.reg nr = n := by simp [σ1, St.set_reg, Ne.symm hsn, hn]
  have hmono : ∀ k ≤ n, ∑ j ∈ Finset.range k, f j ≤ ∑ j ∈ Finset.range n, f j := fun k hk =>
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hk) (fun _ _ _ => Nat.zero_le _)
  let I : ℕ → St → Prop := fun k τ => τ.reg s = ∑ j ∈ Finset.range k, f j ∧
    (∀ y, y ≠ s → y ≠ i → τ.reg y = σ.reg y) ∧ τ.arr = σ.arr ∧ τ.pos = σ.pos
  have hI0 : I 0 σ1 := ⟨by simp [σ1], fun y h1 _ => by simp [σ1, h1], rfl, rfl⟩
  obtain ⟨τ, c', hd, hc, hI⟩ := rep_inv (s := .asg s (.bin .add (.r s) (.ld a (.r i)))) (c := i)
      (by rw [hN]; exact hnw) 7 I hI0 (by
    intro k hk τ ⟨hl, hr, ha, hpo⟩
    rw [hN] at hk
    have hsk : (τ.set i k).reg s = ∑ j ∈ Finset.range k, f j := by simp [St.set_reg, Ne.symm his, hl]
    have hik : (τ.set i k).reg i = k := by simp
    have hsum : ∑ j ∈ Finset.range k, f j + f k < 2 ^ E.w := by
      rw [← Finset.sum_range_succ]; exact lt_of_le_of_lt (hmono (k + 1) hk) hS
    have eI : ev E (τ.set i k) (.r i) = k := ev_r' hik (by omega)
    have e1 : ev E (τ.set i k) (.bin .add (.r s) (.ld a (.r i))) = ∑ j ∈ Finset.range k, f j + f k := by
      rw [ev_add (ev_r' hsk (by omega)) (ev_ld eI) (by simp only [St.set_arr, ha, hf k hk]; exact hsum)]
      simp only [St.set_arr, ha, hf k hk]
    have hsf : sf E (τ.set i k) (.bin .add (.r s) (.ld a (.r i))) = true := by
      simp only [sf, eI, Bool.true_and, decide_eq_true_eq]
      calc E.A * (k + 1) ≤ E.A * (n + 1) := Nat.mul_le_mul_left _ (by omega)
        _ ≤ _ := hA
    rw [den_asg_eq hsf e1 hsum]
    refine ⟨_, _, rfl, by simp, by simp [Finset.sum_range_succ], fun y h1 h2 => ?_, ha, hpo⟩
    simp [St.set_reg, h1, h2, hr y h1 h2])
  refine ⟨τ.set i (σ1.reg nr), _, den_seq h1 hd, ?_, ?_, ?_, hI.2.2.1, hI.2.2.2⟩
  · rw [hN] at hc; simp at hc ⊢; omega
  · simp only [St.set_reg, if_neg his.symm]; rw [hI.1, hN]
  · intro y h1 h2; simp only [St.set_reg, if_neg h2]; exact hI.2.1 y h1 h2

end

end SS.Fast.Impl.HL

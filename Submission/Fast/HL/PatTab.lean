import Submission.Fast.HL.Fix
import Submission.Fast.Det.Enum
import Submission.Fast.Det.PatPar

/-!
# Tables, index formulas and helper rules for the pattern stage

* `stoList a i0 l`: store the list `l` into array `a` from index `i0`; `stoList_den`.
* The arc tables as natural lists (`Dtnn`, `Atnn`, `Etnn`, `kFn`, `kGn`, each of length 512, the integer tables
  being these minus `2^24`).
* `eLI_val`, `ePat_digit`: the label and pattern numberings.
* `zcast_val`: residues as casts of naturals.
* `den_asgZ`, `den_asgN`: assignments of two's complement and natural values.
-/

open SS.Fast.Checksum SS.Fast.Score SS.Fast.Filter

namespace SS.Fast.Impl.HL

/-! ## Storing a list -/

def stoList (a : ℕ) : ℕ → List ℕ → Cm
  | _, [] => .skip
  | i0, v :: l => .seq (.sto a (.k i0) (.k v)) (stoList a (i0 + 1) l)

def stoCost : ℕ → List ℕ → ℕ
  | _, [] => 0
  | i0, v :: l => cc i0 + cc v + 3 + stoCost (i0 + 1) l

theorem stoList_den (E : Env) (a : ℕ) : ∀ (l : List ℕ) (i0 : ℕ) (σ : St),
    E.A * (i0 + l.length) ≤ 2 ^ (E.w - 1) → (∀ v ∈ l, v < 2 ^ E.w) → i0 + l.length < 2 ^ E.w →
    ∃ τ, den E (stoList a i0 l) σ = (.ok τ, stoCost i0 l) ∧ (∀ i (h : i < l.length), τ.arr a (i0 + i) = l[i]) ∧
      (∀ b k, (b ≠ a ∨ k < i0 ∨ i0 + l.length ≤ k) → τ.arr b k = σ.arr b k) ∧ τ.reg = σ.reg ∧ τ.pos = σ.pos
  | [], i0, σ, _, _, _ => ⟨σ, by simp [stoList, stoCost, den], fun i h => by simp at h, fun _ _ _ => rfl, rfl, rfl⟩
  | v :: l, i0, σ, hA, hv, hi => by
    simp only [List.length_cons] at hA hi
    have hv0 : v < 2 ^ E.w := hv v (by simp)
    have h1 : den E (.sto a (.k i0) (.k v)) σ = (.ok (σ.setA a i0 v), cc i0 + cc v + 3) := by
      have := den_sto_eq (E := E) (σ := σ) (a := a) (i := .k i0) (v := .k v) (x := i0) (y := v) rfl rfl
        (ev_k (by omega)) (ev_k hv0) (by nlinarith)
      simpa using this
    obtain ⟨τ, hd, hτ, hfr, hr, hp⟩ := stoList_den E a l (i0 + 1) (σ.setA a i0 v)
      (by rw [show i0 + 1 + l.length = i0 + (l.length + 1) by ring]; exact hA)
      (fun x hx => hv x (by simp [hx])) (by omega)
    refine ⟨τ, ?_, ?_, ?_, ?_, ?_⟩
    · rw [stoList, den_seq h1 hd, stoCost]
    · intro i hi'
      rcases i with _ | i
      · rw [Nat.add_zero, hfr a i0 (Or.inr (Or.inl (by omega)))]; simp
      · have := hτ i (by simpa using hi'); rw [show i0 + (i + 1) = i0 + 1 + i by ring, this]; simp
    · intro b k hk
      simp only [List.length_cons] at hk
      have hk' : b ≠ a ∨ k < i0 + 1 ∨ i0 + 1 + l.length ≤ k := by
        rcases hk with hk | hk | hk
        · exact Or.inl hk
        · exact Or.inr (Or.inl (by omega))
        · exact Or.inr (Or.inr (by omega))
      rw [hfr b k hk']
      simp only [St.setA_arr]
      rw [if_neg]
      rintro ⟨rfl, rfl⟩
      rcases hk with hk | hk | hk
      · exact hk rfl
      · omega
      · omega
    · rw [hr]; rfl
    · rw [hp]; rfl

theorem stoCost_le : ∀ (l : List ℕ) (i0 M : ℕ), (∀ v ∈ l, v ≤ M) →
    stoCost i0 l ≤ l.length * (2 * (i0 + l.length) + 2 * M + 5)
  | [], _, _, _ => by simp [stoCost]
  | v :: l, i0, M, h => by
    have ih := stoCost_le l (i0 + 1) M (fun x hx => h x (by simp [hx]))
    have h1 := cc_le i0
    have h2 := cc_le v
    have h3 := h v (by simp)
    simp only [stoCost, List.length_cons]
    nlinarith

/-! ## The natural tables -/

set_option maxRecDepth 100000 in
theorem Dtnn_len : Dtnn.length = 2048 := by decide +kernel
set_option maxRecDepth 100000 in
theorem Atnn_len : Atnn.length = 2048 := by decide +kernel
set_option maxRecDepth 100000 in
theorem Etnn_len : Etnn.length = 2048 := by decide +kernel
set_option maxRecDepth 100000 in
theorem kFn_len : kFn.length = 512 := by decide +kernel
set_option maxRecDepth 100000 in
theorem kGn_len : kGn.length = 512 := by decide +kernel

set_option maxRecDepth 100000 in
theorem Dtnn_all : Dtnn.all (fun v => decide (v < 2 ^ 26)) = true := by decide +kernel
theorem Dtnn_bd : ∀ v ∈ Dtnn, v < 2 ^ 26 := by
  have := Dtnn_all; rw [List.all_eq_true] at this; exact fun v hv => by simpa using this v hv

set_option maxRecDepth 100000 in
theorem Atnn_all : Atnn.all (fun v => decide (v < 2 ^ 26)) = true := by decide +kernel
theorem Atnn_bd : ∀ v ∈ Atnn, v < 2 ^ 26 := by
  have := Atnn_all; rw [List.all_eq_true] at this; exact fun v hv => by simpa using this v hv

set_option maxRecDepth 100000 in
theorem Etnn_all : Etnn.all (fun v => decide (v < 2 ^ 26)) = true := by decide +kernel
theorem Etnn_bd : ∀ v ∈ Etnn, v < 2 ^ 26 := by
  have := Etnn_all; rw [List.all_eq_true] at this; exact fun v hv => by simpa using this v hv

set_option maxRecDepth 100000 in
theorem kFn_all : kFn.all (fun v => decide (v < 2 ^ 26)) = true := by decide +kernel
theorem kFn_bd : ∀ v ∈ kFn, v < 2 ^ 26 := by
  have := kFn_all; rw [List.all_eq_true] at this; exact fun v hv => by simpa using this v hv

set_option maxRecDepth 100000 in
theorem kGn_all : kGn.all (fun v => decide (v < 2 ^ 26)) = true := by decide +kernel
theorem kGn_bd : ∀ v ∈ kGn, v < 2 ^ 26 := by
  have := kGn_all; rw [List.all_eq_true] at this; exact fun v hv => by simpa using this v hv

theorem fm_eq (l : List ℕ) : l.flatMap (fun a : ℕ => [(a : ℤ)]) = l.map (fun a : ℕ => (a : ℤ)) := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [List.flatMap_cons, ih]

theorem tab_eq (l : List ℕ) (a : ℕ) (h : a < l.length) :
    (List.map (fun n : ℤ => n - 2 ^ 24) (l.flatMap (fun a : ℕ => [(a : ℤ)]))).getD a 0 = (l[a] : ℤ) - 2 ^ 24 := by
  rw [fm_eq, List.map_map, List.getD_eq_getElem _ _ (by simpa using h), List.getElem_map]; rfl

theorem Dz_eq (a : ℕ) (h : a < 2048) : Dz a = (Dtnn[a]'(by rw [Dtnn_len]; exact h) : ℤ) - 2 ^ 24 :=
  tab_eq Dtnn a (by rw [Dtnn_len]; exact h)

theorem Az_eq (a : ℕ) (h : a < 2048) : Az a = (Atnn[a]'(by rw [Atnn_len]; exact h) : ℤ) - 2 ^ 24 :=
  tab_eq Atnn a (by rw [Atnn_len]; exact h)

theorem Ez_eq (a : ℕ) (h : a < 2048) : Ez a = (Etnn[a]'(by rw [Etnn_len]; exact h) : ℤ) - 2 ^ 24 :=
  tab_eq Etnn a (by rw [Etnn_len]; exact h)

theorem kF_eq (a : ℕ) (h : a < 512) : kF.getD a 0 = (kFn[a]'(by rw [kFn_len]; exact h) : ℤ) - 2 ^ 24 :=
  tab_eq kFn a (by rw [kFn_len]; exact h)

theorem kG_eq (a : ℕ) (h : a < 512) : kG.getD a 0 = (kGn[a]'(by rw [kGn_len]; exact h) : ℤ) - 2 ^ 24 :=
  tab_eq kGn a (by rw [kGn_len]; exact h)

/-- The five tables in five arrays. -/
structure Tabs (aD aA aE aF aG : ℕ) (σ : St) : Prop where
  d : ArrL aD Dtnn σ
  a : ArrL aA Atnn σ
  e : ArrL aE Etnn σ
  f : ArrL aF kFn σ
  g : ArrL aG kGn σ

theorem Tabs.of_arr {aD aA aE aF aG : ℕ} {σ τ : St} (h : Tabs aD aA aE aF aG σ) (he : τ.arr = σ.arr) :
    Tabs aD aA aE aF aG τ :=
  ⟨h.d.congr he, h.a.congr he, h.e.congr he, h.f.congr he, h.g.congr he⟩

def tabsC (aD aA aE aF aG : ℕ) : Cm :=
  .seq (stoList aD 0 Dtnn) (.seq (stoList aA 0 Atnn) (.seq (stoList aE 0 Etnn)
    (.seq (stoList aF 0 kFn) (stoList aG 0 kGn))))

/-- The cost of the table setup (a constant). -/
def tabsCost : ℕ := stoCost 0 Dtnn + stoCost 0 Atnn + stoCost 0 Etnn + stoCost 0 kFn + stoCost 0 kGn

theorem tabsCost_le : tabsCost ≤ 5 * (2048 * (2 * 2048 + 2 * 2 ^ 26 + 5)) := by
  have h1 := stoCost_le Dtnn 0 (2 ^ 26) (fun v hv => (Dtnn_bd v hv).le)
  have h2 := stoCost_le Atnn 0 (2 ^ 26) (fun v hv => (Atnn_bd v hv).le)
  have h3 := stoCost_le Etnn 0 (2 ^ 26) (fun v hv => (Etnn_bd v hv).le)
  have h4 := stoCost_le kFn 0 (2 ^ 26) (fun v hv => (kFn_bd v hv).le)
  have h5 := stoCost_le kGn 0 (2 ^ 26) (fun v hv => (kGn_bd v hv).le)
  rw [Dtnn_len] at h1; rw [Atnn_len] at h2; rw [Etnn_len] at h3; rw [kFn_len] at h4; rw [kGn_len] at h5
  unfold tabsCost; omega

theorem ArrL.of_sto {a : ℕ} {l : List ℕ} {σ τ : St}
    (h : ∀ i (hi : i < l.length), τ.arr a (0 + i) = l[i]) : ArrL a l τ := fun i hi => by
  simpa using h i hi

theorem tabsC_den (E : Env) (aD aA aE aF aG : ℕ) (h12 : aD ≠ aA) (h13 : aD ≠ aE) (h14 : aD ≠ aF)
    (h15 : aD ≠ aG) (h23 : aA ≠ aE) (h24 : aA ≠ aF) (h25 : aA ≠ aG) (h34 : aE ≠ aF) (h35 : aE ≠ aG)
    (h45 : aF ≠ aG) (σ : St)
    (hA : E.A * 2048 ≤ 2 ^ (E.w - 1)) (hw : 26 ≤ E.w) :
    ∃ τ, den E (tabsC aD aA aE aF aG) σ = (.ok τ, tabsCost) ∧ Tabs aD aA aE aF aG τ ∧
      (∀ b k, b ∉ [aD, aA, aE, aF, aG] → τ.arr b k = σ.arr b k) ∧ τ.reg = σ.reg ∧ τ.pos = σ.pos := by
  have hp : (2 : ℕ) ^ 26 ≤ 2 ^ E.w := Nat.pow_le_pow_right (by norm_num) hw
  have hl : (2048 : ℕ) < 2 ^ E.w := lt_of_lt_of_le (by norm_num) hp
  have hA5 : E.A * 512 ≤ 2 ^ (E.w - 1) := le_trans (Nat.mul_le_mul_left _ (by norm_num)) hA
  obtain ⟨τ1, d1, a1, f1, r1, p1⟩ := stoList_den E aD Dtnn 0 σ (by rw [Dtnn_len]; simpa using hA)
    (fun v hv => lt_of_lt_of_le (Dtnn_bd v hv) hp) (by rw [Dtnn_len]; simpa using hl)
  obtain ⟨τ2, d2, a2, f2, r2, p2⟩ := stoList_den E aA Atnn 0 τ1 (by rw [Atnn_len]; simpa using hA)
    (fun v hv => lt_of_lt_of_le (Atnn_bd v hv) hp) (by rw [Atnn_len]; simpa using hl)
  obtain ⟨τ3, d3, a3, f3, r3, p3⟩ := stoList_den E aE Etnn 0 τ2 (by rw [Etnn_len]; simpa using hA)
    (fun v hv => lt_of_lt_of_le (Etnn_bd v hv) hp) (by rw [Etnn_len]; simpa using hl)
  obtain ⟨τ4, d4, a4, f4, r4, p4⟩ := stoList_den E aF kFn 0 τ3 (by rw [kFn_len]; simpa using hA5)
    (fun v hv => lt_of_lt_of_le (kFn_bd v hv) hp) (by rw [kFn_len]; omega)
  obtain ⟨τ5, d5, a5, f5, r5, p5⟩ := stoList_den E aG kGn 0 τ4 (by rw [kGn_len]; simpa using hA5)
    (fun v hv => lt_of_lt_of_le (kGn_bd v hv) hp) (by rw [kGn_len]; omega)
  refine ⟨τ5, ?_, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · simp only [tabsC]
    rw [den_seq d1 (den_seq d2 (den_seq d3 (den_seq d4 d5)))]
    unfold tabsCost; simp only [Prod.mk.injEq, true_and]; ring
  · intro i hi
    rw [f5 _ _ (Or.inl h15), f4 _ _ (Or.inl h14), f3 _ _ (Or.inl h13), f2 _ _ (Or.inl h12)]
    simpa using a1 i hi
  · intro i hi
    rw [f5 _ _ (Or.inl h25), f4 _ _ (Or.inl h24), f3 _ _ (Or.inl h23)]
    simpa using a2 i hi
  · intro i hi
    rw [f5 _ _ (Or.inl h35), f4 _ _ (Or.inl h34)]
    simpa using a3 i hi
  · intro i hi
    rw [f5 _ _ (Or.inl h45)]
    simpa using a4 i hi
  · intro i hi
    simpa using a5 i hi
  · intro b k hb
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hb
    rw [f5 _ _ (Or.inl hb.2.2.2.2), f4 _ _ (Or.inl hb.2.2.2.1), f3 _ _ (Or.inl hb.2.2.1),
      f2 _ _ (Or.inl hb.2.1), f1 _ _ (Or.inl hb.1)]
  · rw [r5, r4, r3, r2, r1]
  · rw [p5, p4, p3, p2, p1]

/-! ## Numberings -/

theorem eLI_val (q d : ℕ) (pt : Pat q d) (r : Fin (Rmax d)) (j : Fin q) (i : Fin d) :
    (Det.eLI q d (pt, r, j, i)).val = (j.val * d + i.val) + (q * d) * r.val + (Rmax d * (q * d)) * (Det.ePat q d pt).val := by
  have : (Det.eLI q d (pt, r, j, i)).val = (finProdFinEquiv (Det.ePat q d pt, finProdFinEquiv (r,
      finProdFinEquiv (j, i))) : Fin (Det.nPat q d * (Rmax d * (q * d)))).val := rfl
  rw [this, finProdFinEquiv_apply_val, finProdFinEquiv_apply_val, finProdFinEquiv_apply_val]
  ring

/-- The base of the pattern digits. -/
def M3 (d : ℕ) : ℕ := Cc d * (Cc d * Cc d)

theorem tripE_val (d : ℕ) (x : Fin (Cc d) × Fin (Cc d) × Fin (Cc d)) :
    (Det.tripE d x).val = x.2.2.val + Cc d * x.2.1.val + Cc d * Cc d * x.1.val := by
  have : (Det.tripE d x).val = (finProdFinEquiv (x.1, finProdFinEquiv x.2) : Fin (Cc d * (Cc d * Cc d))).val := rfl
  rw [this, finProdFinEquiv_apply_val, finProdFinEquiv_apply_val]

theorem ePat_digit (q d : ℕ) (pt : Pat q d) (j : Fin q) :
    (Det.tripE d (pt j)).val = (Det.ePat q d pt).val / M3 d ^ j.val % M3 d := by
  have h1 : Det.tripE d (pt j) = (finFunctionFinEquiv.symm (finFunctionFinEquiv (fun j => Det.tripE d (pt j)))) j := by
    rw [Equiv.symm_apply_apply]
  have h2 : (Det.ePat q d pt).val = (finFunctionFinEquiv (fun j => Det.tripE d (pt j))).val := rfl
  rw [h1, finFunctionFinEquiv_symm_apply_val, h2]; rfl

theorem Cc_pos (d : ℕ) : 0 < Cc d := by unfold Cc; omega

theorem digit_D (d : ℕ) (x : Fin (Cc d) × Fin (Cc d) × Fin (Cc d)) :
    (Det.tripE d x).val / (Cc d * Cc d) = x.1.val := by
  rw [tripE_val]
  have h1 := x.2.2.isLt; have h2 := x.2.1.isLt
  have hc := Cc_pos d
  have : x.2.2.val + Cc d * x.2.1.val < Cc d * Cc d := by nlinarith
  rw [show x.2.2.val + Cc d * x.2.1.val + Cc d * Cc d * x.1.val =
    (x.2.2.val + Cc d * x.2.1.val) + (Cc d * Cc d) * x.1.val by ring, Nat.add_mul_div_left _ _ (by positivity),
    Nat.div_eq_of_lt this, zero_add]

theorem digit_A (d : ℕ) (x : Fin (Cc d) × Fin (Cc d) × Fin (Cc d)) :
    (Det.tripE d x).val / Cc d % Cc d = x.2.1.val := by
  rw [tripE_val]
  have h1 := x.2.2.isLt; have h2 := x.2.1.isLt
  have hc := Cc_pos d
  rw [show x.2.2.val + Cc d * x.2.1.val + Cc d * Cc d * x.1.val =
    x.2.2.val + Cc d * (x.2.1.val + Cc d * x.1.val) by ring, Nat.add_mul_div_left _ _ hc,
    Nat.div_eq_of_lt h1, zero_add, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h2]

theorem digit_E (d : ℕ) (x : Fin (Cc d) × Fin (Cc d) × Fin (Cc d)) :
    (Det.tripE d x).val % Cc d = x.2.2.val := by
  rw [tripE_val]
  have h1 := x.2.2.isLt
  rw [show x.2.2.val + Cc d * x.2.1.val + Cc d * Cc d * x.1.val =
    x.2.2.val + Cc d * (x.2.1.val + Cc d * x.1.val) by ring, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h1]

/-! ## Residues -/

section
variable {P : ℕ} [NeZero P]

theorem zmod_eq_cast (x : ZMod P) : x = ((x.val : ℕ) : ZMod P) := (ZMod.natCast_zmod_val x).symm

/-- `y - θ` as a residue of a natural. -/
theorem zsub_val (N : ℕ) (θ : ZMod P) : ((N : ZMod P) - θ).val = (N + (P - θ.val)) % P := by
  have hθ := θ.val_lt
  have : ((N : ZMod P) - θ) = ((N + (P - θ.val) : ℕ) : ZMod P) := by
    push_cast [Nat.cast_sub hθ.le]
    rw [ZMod.natCast_self, ZMod.natCast_zmod_val]; ring
  rw [this, ZMod.val_natCast]

theorem hiArg (φ b : ZMod P) (m : ℕ) :
    φ + (m : ZMod P) * b = ((φ.val + m % P * b.val : ℕ) : ZMod P) := by
  push_cast
  rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, ZMod.natCast_mod]

theorem loArg (b : ZMod P) (l : ℕ) :
    -((l : ℕ) : ZMod P) * b = (((P - l % P) * b.val : ℕ) : ZMod P) := by
  have hl : l % P ≤ P := (Nat.mod_lt _ (Nat.pos_of_ne_zero (NeZero.ne P))).le
  push_cast [Nat.cast_sub hl]
  rw [ZMod.natCast_self, ZMod.natCast_zmod_val, ZMod.natCast_mod]; ring

omit [NeZero P] in
theorem cast_val (N : ℕ) : ((N : ℕ) : ZMod P).val = N % P := ZMod.val_natCast _ _

end

/-! ## Sign tests and assignments -/

section
variable {E : Env}

theorem den_asgZ {σ : St} {x : ℕ} {e : Ex} {z : ℤ} (hs : sf E σ e = true) (hv : ev E σ e = zenc E.w z) :
    den E (.asg x e) σ = (.ok (σ.set x (zenc E.w z)), ecost e + 1) :=
  den_asg_eq hs hv (zenc_lt _ _)

/-- Branch on the sign of a two's complement word; register `h` holds `2^(w-1)`. -/
theorem den_ite_sgn {t h : ℕ} {s u : Cm} {σ : St} {z : ℤ} (hw : 1 ≤ E.w) (ht : σ.reg t = zenc E.w z)
    (hh : σ.reg h = 2 ^ (E.w - 1)) (hz1 : -2 ^ (E.w - 1) ≤ z) (hz2 : z < 2 ^ (E.w - 1)) :
    den E (.ite (.r t) (.r h) s u) σ =
      if 0 ≤ z then ((den E s σ).1, 3 + (den E s σ).2) else ((den E u σ).1, 4 + (den E u σ).2) := by
  have hhw : 2 ^ (E.w - 1) < 2 ^ E.w := Nat.pow_lt_pow_right (by norm_num) (by omega)
  have e1 := ev_zr (E := E) ht
  have e2 : ev E σ (.r h) = 2 ^ (E.w - 1) := ev_r' hh hhw
  have hsg := zenc_nonneg_iff E.w hw z hz1 hz2
  split_ifs with hz
  · rw [den_ite_lt rfl rfl e1 e2 (hsg.2 hz)]; simp
  · rw [den_ite_ge rfl rfl e1 e2 (fun h' => hz (hsg.1 h'))]; simp

end

end SS.Fast.Impl.HL

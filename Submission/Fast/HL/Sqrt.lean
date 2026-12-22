import Submission.Fast.HL.Int

/-!
# Evaluation lemmas and the integer square root

Compositional evaluation of expressions (`ev_*`, natural and two's complement), one-step rules for `den`
(`den_asg_eq`, `den_ite_lt`, `den_ite_ge`, `den_seq`), positions without random words (`den_pos`), and the
bit-by-bit square root `sqrtC` (registers 500–505): `sqrtC_den` leaves `Nat.sqrt x` in `qR`.
-/

namespace SS.Fast.Impl.HL

section
variable {E : Env}

theorem ev_r {σ : St} {i : ℕ} (h : σ.reg i < 2 ^ E.w) : ev E σ (.r i) = σ.reg i := Nat.mod_eq_of_lt h
theorem ev_r' {σ : St} {i v : ℕ} (hv : σ.reg i = v) (h : v < 2 ^ E.w) : ev E σ (.r i) = v := by
  rw [ev_r (hv ▸ h), hv]
theorem ev_k {σ : St} {v : ℕ} (h : v < 2 ^ E.w) : ev E σ (.k v) = v := Nat.mod_eq_of_lt h
theorem ev_add {σ : St} {a b : Ex} {x y : ℕ} (ha : ev E σ a = x) (hb : ev E σ b = y) (h : x + y < 2 ^ E.w) :
    ev E σ (.bin .add a b) = x + y := by simp only [ev, ha, hb]; exact opv_add h
theorem ev_sub {σ : St} {a b : Ex} {x y : ℕ} (ha : ev E σ a = x) (hb : ev E σ b = y) (hy : y ≤ x)
    (h : x < 2 ^ E.w) : ev E σ (.bin .sub a b) = x - y := by simp only [ev, ha, hb]; exact opv_sub hy h
theorem ev_mul {σ : St} {a b : Ex} {x y : ℕ} (ha : ev E σ a = x) (hb : ev E σ b = y) (h : x * y < 2 ^ E.w) :
    ev E σ (.bin .mul a b) = x * y := by simp only [ev, ha, hb]; exact opv_mul h
theorem ev_div {σ : St} {a b : Ex} {x y : ℕ} (ha : ev E σ a = x) (hb : ev E σ b = y) :
    ev E σ (.bin .div a b) = x / y := by simp only [ev, ha, hb]; rfl
theorem ev_rem {σ : St} {a b : Ex} {x y : ℕ} (ha : ev E σ a = x) (hb : ev E σ b = y) :
    ev E σ (.bin .rem a b) = x % y := by simp only [ev, ha, hb]; rfl
theorem ev_shl {σ : St} {a b : Ex} {x y : ℕ} (ha : ev E σ a = x) (hb : ev E σ b = y) (h : x * 2 ^ y < 2 ^ E.w) :
    ev E σ (.bin .shl a b) = x * 2 ^ y := by simp only [ev, ha, hb]; exact opv_shl h
theorem ev_ld {σ : St} {a : ℕ} {e : Ex} {x : ℕ} (he : ev E σ e = x) : ev E σ (.ld a e) = σ.arr a x := by
  simp only [ev, he]

theorem ev_zadd {σ : St} {a b : Ex} {x y : ℤ} (ha : ev E σ a = zenc E.w x) (hb : ev E σ b = zenc E.w y) :
    ev E σ (.bin .add a b) = zenc E.w (x + y) := by simp only [ev, ha, hb]; exact zenc_add _ _ _
theorem ev_zsub {σ : St} {a b : Ex} {x y : ℤ} (ha : ev E σ a = zenc E.w x) (hb : ev E σ b = zenc E.w y) :
    ev E σ (.bin .sub a b) = zenc E.w (x - y) := by simp only [ev, ha, hb]; exact zenc_sub _ _ _
theorem ev_zmul {σ : St} {a b : Ex} {x y : ℤ} (ha : ev E σ a = zenc E.w x) (hb : ev E σ b = zenc E.w y) :
    ev E σ (.bin .mul a b) = zenc E.w (x * y) := by simp only [ev, ha, hb]; exact zenc_mul _ _ _
theorem ev_zr {σ : St} {i : ℕ} {z : ℤ} (h : σ.reg i = zenc E.w z) : ev E σ (.r i) = zenc E.w z :=
  ev_r' h (zenc_lt _ _)
theorem ev_zk {σ : St} {v : ℕ} (h : v < 2 ^ E.w) : ev E σ (.k v) = zenc E.w v := by
  rw [ev_k h, zenc_natCast _ _ h]
theorem ev_zof {σ : St} {e : Ex} {v : ℕ} (he : ev E σ e = v) (h : v < 2 ^ E.w) : ev E σ e = zenc E.w v := by
  rw [he, zenc_natCast _ _ h]

theorem den_asg_eq {σ : St} {x : ℕ} {e : Ex} {v : ℕ} (hs : sf E σ e = true) (hv : ev E σ e = v)
    (hw : v < 2 ^ E.w) : den E (.asg x e) σ = (.ok (σ.set x v), ecost e + 1) := by
  simp only [den, hs, if_true, hv, Nat.mod_eq_of_lt hw]

theorem den_seq {s t : Cm} {σ σ1 σ2 : St} {c1 c2 : ℕ} (h1 : den E s σ = (.ok σ1, c1))
    (h2 : den E t σ1 = (.ok σ2, c2)) : den E (.seq s t) σ = (.ok σ2, c1 + c2) := by
  rw [den_seq_ok h1, h2]

theorem den_ite_lt {a b : Ex} {s t : Cm} {σ : St} {x y : ℕ} (ha : sf E σ a = true) (hb : sf E σ b = true)
    (hx : ev E σ a = x) (hy : ev E σ b = y) (h : x < y) :
    den E (.ite a b s t) σ = ((den E s σ).1, ecost a + ecost b + 1 + (den E s σ).2) := by
  simp only [den, ha, hb, Bool.and_self, if_true, hx, hy, if_pos h]

theorem den_ite_ge {a b : Ex} {s t : Cm} {σ : St} {x y : ℕ} (ha : sf E σ a = true) (hb : sf E σ b = true)
    (hx : ev E σ a = x) (hy : ev E σ b = y) (h : ¬ x < y) :
    den E (.ite a b s t) σ = ((den E t σ).1, ecost a + ecost b + 2 + (den E t σ).2) := by
  simp only [den, ha, hb, Bool.and_self, if_true, hx, hy, if_neg h]

/-- Statements without random words. -/
def noRnd : Cm → Prop
  | .rnd _ => False
  | .seq s t => noRnd s ∧ noRnd t
  | .ite _ _ s t => noRnd s ∧ noRnd t
  | .rep _ _ s => noRnd s
  | _ => True

theorem repD_pos (f : St → R × ℕ) (c : ℕ) (hf : ∀ σ σ', (f σ).1 = .ok σ' → σ'.pos = σ.pos) :
    ∀ r k σ σ', (repD f c r k σ).1 = .ok σ' → σ'.pos = σ.pos
  | 0, k, σ, σ', h => by simp only [repD, R.ok.injEq] at h; rw [← h]; rfl
  | r + 1, k, σ, σ', h => by
    simp only [repD] at h
    split at h
    · rename_i σ1 c1 hfe
      rw [repD_pos f c hf r (k + 1) σ1 σ' h, hf _ _ (by rw [hfe])]; rfl
    · simp at h
    · simp at h

theorem den_pos : ∀ (s : Cm) (σ σ' : St), noRnd s → (den E s σ).1 = .ok σ' → σ'.pos = σ.pos
  | .asg x e, σ, σ', _, h => by
    simp only [den] at h; split_ifs at h; simp only [R.ok.injEq] at h; subst h; rfl
  | .sto .., σ, σ', _, h => by
    simp only [den] at h; split_ifs at h; simp only [R.ok.injEq] at h; subst h; rfl
  | .rnd x, _, _, h, _ => h.elim
  | .seq s t, σ, σ', hn, h => by
    simp only [den] at h
    split at h
    · rename_i σ1 c1 hs
      rw [den_pos t σ1 σ' hn.2 h, den_pos s σ σ1 hn.1 (by rw [hs])]
    · rename_i r hr; exact (hr σ' (den E s σ).2 (Prod.ext h rfl)).elim
  | .ite a b s t, σ, σ', hn, h => by
    simp only [den] at h; split_ifs at h
    · exact den_pos s σ σ' hn.1 h
    · exact den_pos t σ σ' hn.2 h
  | .rep c n s, σ, σ', hn, h => by
    simp only [den] at h; split_ifs at h
    exact repD_pos (den E s) c (fun σ σ' h' => den_pos s σ σ' hn h') _ _ _ _ h
  | .halt _, σ, σ', _, h => by simp [den] at h
  | .skip, σ, σ', _, h => by simp only [den, R.ok.injEq] at h; rw [h]

end

/-! ## Integer square root -/

scoped notation "qX" => (500 : ℕ)
scoped notation "qK" => (501 : ℕ)
scoped notation "qR" => (502 : ℕ)
scoped notation "qI" => (503 : ℕ)
scoped notation "qT" => (504 : ℕ)
scoped notation "qB" => (505 : ℕ)

def sqrtB : Cm :=
  .seq (.asg qB (.bin .shl (.k 1) (.bin .sub (.bin .sub (.r qK) (.k 1)) (.r qI))))
    (.seq (.asg qT (.bin .add (.r qR) (.r qB)))
      (.ite (.bin .mul (.r qT) (.r qT)) (.bin .add (.r qX) (.k 1)) (.asg qR (.r qT)) .skip))

/-- `qR := Nat.sqrt qX`, scanning `qK` bits from the top. -/
def sqrtC : Cm := .seq (.asg qR (.k 0)) (.rep qI qK sqrtB)

theorem sqrt_step (s i : ℕ) :
    2 ^ i * (s / 2 ^ i) = if 2 ^ (i + 1) * (s / 2 ^ (i + 1)) + 2 ^ i ≤ s then
      2 ^ (i + 1) * (s / 2 ^ (i + 1)) + 2 ^ i else 2 ^ (i + 1) * (s / 2 ^ (i + 1)) := by
  set p := 2 ^ i with hp
  have hp0 : 0 < p := by positivity
  have e1 : 2 ^ (i + 1) = 2 * p := by rw [pow_succ]; ring
  have e2 : s / 2 ^ (i + 1) = s / p / 2 := by rw [pow_succ, Nat.div_div_eq_div_mul]
  rw [e2, e1]
  set u := s / p
  have hs : s = p * u + s % p := (Nat.div_add_mod s p).symm
  have hm := Nat.mod_lt s hp0
  have hu : u = 2 * (u / 2) + u % 2 := (Nat.div_add_mod u 2).symm
  set a := u / 2
  set m := s % p
  have e3 : 2 * p * a = 2 * (p * a) := by ring
  rw [e3]
  rcases (show u % 2 = 0 ∨ u % 2 = 1 by omega) with h | h
  · have hpu : p * u = 2 * (p * a) := by rw [hu, h]; ring
    rw [if_neg (by omega)]; exact hpu
  · have hpu : p * u = 2 * (p * a) + p := by rw [hu, h]; ring
    rw [if_pos (by omega)]; exact hpu

section
variable (E : Env)

theorem sqrtC_den (σ : St) (x K : ℕ) (hx : σ.reg qX = x) (hK : σ.reg qK = K) (hxK : x < 2 ^ (2 * K))
    (hw : 2 * K + 2 ≤ E.w) :
    ∃ τ c, den E sqrtC σ = (.ok τ, c) ∧ c ≤ K * 33 + 5 ∧ τ.reg qR = Nat.sqrt x ∧
      (∀ y, y ∉ wr sqrtC → τ.reg y = σ.reg y) ∧ τ.arr = σ.arr ∧ τ.pos = σ.pos := by
  have hKw : 2 ^ (2 * K) ≤ 2 ^ (E.w - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hw1 : 2 ^ (E.w - 1) < 2 ^ E.w := Nat.pow_lt_pow_right (by norm_num) (by omega)
  have hKlt : K < 2 ^ E.w := lt_of_lt_of_le (Nat.lt_two_pow_self) (Nat.pow_le_pow_right (by norm_num) (by omega))
  set s := Nat.sqrt x with hsd
  have hsK : s < 2 ^ K := by
    rw [hsd, Nat.sqrt_lt]; rw [← pow_add, show K + K = 2 * K by ring]; exact hxK
  have ha : den E (.asg qR (.k 0)) σ = (.ok (σ.set qR 0), 2) := by
    rw [den_asg_eq (by simp [sf]) (ev_k (by positivity)) (by positivity)]; simp
  let I : ℕ → St → Prop := fun k τ => τ.reg qX = x ∧ τ.reg qK = K ∧ τ.reg qR = 2 ^ (K - k) * (s / 2 ^ (K - k))
  have hN : (σ.set qR 0).reg qK < 2 ^ E.w := by simp [hK, hKlt]
  have hNK : (σ.set qR 0).reg qK = K := by simp [hK]
  obtain ⟨τ, c', hr, hc, hI⟩ := rep_inv (s := sqrtB) (c := qI) (n := qK) hN 30 I
    (by
      refine ⟨by simp [hx], by simp [hK], ?_⟩
      simp only [St.set_reg, if_true, hK, Nat.sub_zero]
      rw [Nat.div_eq_of_lt hsK]; simp)
    (by
      intro k hk τ ⟨hτx, hτK, hτR⟩
      rw [hNK] at hk
      set τ0 := τ.set qI k
      have h0x : τ0.reg qX = x := by simp [τ0, hτx]
      have h0K : τ0.reg qK = K := by simp [τ0, hτK]
      have h0I : τ0.reg qI = k := by simp [τ0]
      have h0R : τ0.reg qR = 2 ^ (K - k) * (s / 2 ^ (K - k)) := by simp [τ0, hτR]
      set i := K - 1 - k with hi
      have hKk : K - k = i + 1 := by omega
      rw [hKk] at h0R
      have hil : 2 ^ i < 2 ^ E.w := Nat.pow_lt_pow_right (by norm_num) (by omega)
      have hiK : 2 ^ i ≤ 2 ^ K := Nat.pow_le_pow_right (by norm_num) (by omega)
      have hr1 : 2 ^ (i + 1) * (s / 2 ^ (i + 1)) ≤ s := Nat.mul_div_le s _
      have e1 : ev E τ0 (.bin .shl (.k 1) (.bin .sub (.bin .sub (.r qK) (.k 1)) (.r qI))) = 2 ^ i := by
        have := ev_shl (σ := τ0) (ev_k (E := E) (v := 1) (by omega))
          (ev_sub (ev_sub (ev_r' h0K hKlt) (ev_k (E := E) (v := 1) (by omega)) (by omega) hKlt)
            (ev_r' h0I (by omega)) (by omega) (by omega)) (by rw [one_mul]; exact hil)
        rw [this, one_mul]
      have hb1 := den_asg_eq (x := qB) (by simp [sf]) e1 hil
      set τ1 := τ0.set qB (2 ^ i)
      set t := 2 ^ (i + 1) * (s / 2 ^ (i + 1)) + 2 ^ i with ht
      have htK : t < 2 ^ (K + 1) := by rw [pow_succ]; omega
      have htw : t < 2 ^ E.w := lt_of_lt_of_le htK (Nat.pow_le_pow_right (by norm_num) (by omega))
      have htt : t * t < 2 ^ E.w := by
        calc t * t < 2 ^ (K + 1) * 2 ^ (K + 1) := Nat.mul_lt_mul'' htK htK
          _ = 2 ^ (2 * K + 2) := by rw [← pow_add]; ring_nf
          _ ≤ 2 ^ E.w := Nat.pow_le_pow_right (by norm_num) hw
      have hxw : x + 1 < 2 ^ E.w := by omega
      have e2 : ev E τ1 (.bin .add (.r qR) (.r qB)) = t := by
        have h1R : τ1.reg qR = 2 ^ (i + 1) * (s / 2 ^ (i + 1)) := by simp [τ1, h0R]
        have h1B : τ1.reg qB = 2 ^ i := by simp [τ1]
        have hsw : s + 2 ^ i < 2 ^ E.w := by
          have : 2 ^ (K + 1) ≤ 2 ^ E.w := Nat.pow_le_pow_right (by norm_num) (by omega)
          rw [pow_succ] at this; omega
        exact ev_add (ev_r' h1R (by omega)) (ev_r' h1B hil) (by omega)
      have hb2 := den_asg_eq (x := qT) (by simp [sf]) e2 htw
      set τ2 := τ1.set qT t
      have h2T : τ2.reg qT = t := by simp [τ2]
      have h2X : τ2.reg qX = x := by simp [τ2, τ1, h0x]
      have e3 : ev E τ2 (.bin .mul (.r qT) (.r qT)) = t * t := ev_mul (ev_r' h2T htw) (ev_r' h2T htw) htt
      have e4 : ev E τ2 (.bin .add (.r qX) (.k 1)) = x + 1 :=
        ev_add (ev_r' h2X (by omega)) (ev_k (by omega)) hxw
      have hle : t ≤ s ↔ t * t < x + 1 := by rw [hsd, Nat.le_sqrt]; omega
      have hstep := sqrt_step s i
      have hKk1 : K - (k + 1) = i := by omega
      by_cases hc : t * t < x + 1
      · have hb3 := den_ite_lt (s := .asg qR (.r qT)) (t := .skip) (by simp [sf]) (by simp [sf]) e3 e4 hc
        rw [den_asg_eq (σ := τ2) (by simp [sf]) (ev_r' h2T htw) htw] at hb3
        refine ⟨τ2.set qR t, _, den_seq hb1 (den_seq hb2 hb3), by simp, by simp [τ2, τ1, h0x], by simp [τ2, τ1, h0K], ?_⟩
        simp only [St.set_reg, if_true, hKk1]
        rw [hstep, if_pos (hle.2 hc)]
      · have hb3 := den_ite_ge (s := .asg qR (.r qT)) (t := .skip) (by simp [sf]) (by simp [sf]) e3 e4 hc
        simp only [den] at hb3
        refine ⟨τ2, _, den_seq hb1 (den_seq hb2 hb3), by simp, by simp [τ2, τ1, h0x], by simp [τ2, τ1, h0K], ?_⟩
        simp only [τ2, τ1, St.set_reg, show (502 : ℕ) ≠ 504 from by decide, show (502 : ℕ) ≠ 505 from by decide,
          if_false, h0R, hKk1]
        rw [hstep, if_neg (fun h => hc (hle.1 h))])
  refine ⟨τ.set qI K, 2 + c', ?_, by omega, ?_, ?_, ?_, ?_⟩
  · rw [sqrtC, den_seq_ok ha, hr, hNK]
  · obtain ⟨_, _, hR⟩ := hI
    rw [hNK] at hR
    simp only [St.set_reg, show (502 : ℕ) ≠ 503 from by decide, if_false, hR, Nat.sub_self, pow_zero,
      Nat.div_one, one_mul]
  · intro y hy
    have hd : den E sqrtC σ = (.ok (τ.set qI K), 2 + c') := by rw [sqrtC, den_seq_ok ha, hr, hNK]
    exact den_frame sqrtC σ _ (by rw [hd]) y hy
  · have hd : den E sqrtC σ = (.ok (τ.set qI K), 2 + c') := by rw [sqrtC, den_seq_ok ha, hr, hNK]
    exact den_arr sqrtC σ _ (by simp [sqrtC, sqrtB, noSto]) (by rw [hd])
  · have hd : den E sqrtC σ = (.ok (τ.set qI K), 2 + c') := by rw [sqrtC, den_seq_ok ha, hr, hNK]
    exact den_pos sqrtC σ _ (by simp [sqrtC, sqrtB, noRnd]) (by rw [hd])

end

end SS.Fast.Impl.HL

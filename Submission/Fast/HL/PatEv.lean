import Submission.Fast.HL.Fix

/-!
# Unwrapped evaluation and a Hoare-style runner

`evn σ e` evaluates an expression over ℕ without wrap-around; `okE E σ e` says no intermediate value
overflows, no subtraction underflows and every load is in range. Then `ev = evn`. `Runs E s σ C Q`: `s` runs
from `σ` to an `ok` state satisfying `Q` at cost at most `C`, with combinators for each statement.
-/

namespace SS.Fast.Impl.HL

section
variable (E : Env)

def evn (σ : St) : Ex → ℕ
  | .r i => σ.reg i
  | .k v => v
  | .bin .add a b => evn σ a + evn σ b
  | .bin .sub a b => evn σ a - evn σ b
  | .bin .mul a b => evn σ a * evn σ b
  | .bin .div a b => evn σ a / evn σ b
  | .bin .rem a b => evn σ a % evn σ b
  | .bin .shl a b => evn σ a * 2 ^ evn σ b
  | .bin _ _ _ => 0
  | .ld a e => σ.arr a (evn σ e)
  | .ro _ => 0

def okE (σ : St) : Ex → Prop
  | .r i => σ.reg i < 2 ^ E.w
  | .k v => v < 2 ^ E.w
  | .bin .add a b => okE σ a ∧ okE σ b ∧ evn σ a + evn σ b < 2 ^ E.w
  | .bin .sub a b => okE σ a ∧ okE σ b ∧ evn σ b ≤ evn σ a
  | .bin .mul a b => okE σ a ∧ okE σ b ∧ evn σ a * evn σ b < 2 ^ E.w
  | .bin .div a b => okE σ a ∧ okE σ b
  | .bin .rem a b => okE σ a ∧ okE σ b
  | .bin .shl a b => okE σ a ∧ okE σ b ∧ evn σ a * 2 ^ evn σ b < 2 ^ E.w
  | .bin _ _ _ => False
  | .ld a e => okE σ e ∧ E.A * (evn σ e + 1) ≤ 2 ^ (E.w - 1) ∧ σ.arr a (evn σ e) < 2 ^ E.w
  | .ro _ => False

end

section
variable {E : Env}

@[simp] theorem evn_r (σ : St) (i : ℕ) : evn σ (.r i) = σ.reg i := rfl
@[simp] theorem evn_k (σ : St) (v : ℕ) : evn σ (.k v) = v := rfl
@[simp] theorem evn_add (σ : St) (a b : Ex) : evn σ (.bin .add a b) = evn σ a + evn σ b := rfl
@[simp] theorem evn_sub (σ : St) (a b : Ex) : evn σ (.bin .sub a b) = evn σ a - evn σ b := rfl
@[simp] theorem evn_mul (σ : St) (a b : Ex) : evn σ (.bin .mul a b) = evn σ a * evn σ b := rfl
@[simp] theorem evn_div (σ : St) (a b : Ex) : evn σ (.bin .div a b) = evn σ a / evn σ b := rfl
@[simp] theorem evn_rem (σ : St) (a b : Ex) : evn σ (.bin .rem a b) = evn σ a % evn σ b := rfl
@[simp] theorem evn_shl (σ : St) (a b : Ex) : evn σ (.bin .shl a b) = evn σ a * 2 ^ evn σ b := rfl
@[simp] theorem evn_ld (σ : St) (a : ℕ) (e : Ex) : evn σ (.ld a e) = σ.arr a (evn σ e) := rfl

@[simp] theorem okE_r (σ : St) (i : ℕ) : okE E σ (.r i) ↔ σ.reg i < 2 ^ E.w := Iff.rfl
@[simp] theorem okE_k (σ : St) (v : ℕ) : okE E σ (.k v) ↔ v < 2 ^ E.w := Iff.rfl
@[simp] theorem okE_add (σ : St) (a b : Ex) :
    okE E σ (.bin .add a b) ↔ okE E σ a ∧ okE E σ b ∧ evn σ a + evn σ b < 2 ^ E.w := Iff.rfl
@[simp] theorem okE_sub (σ : St) (a b : Ex) :
    okE E σ (.bin .sub a b) ↔ okE E σ a ∧ okE E σ b ∧ evn σ b ≤ evn σ a := Iff.rfl
@[simp] theorem okE_mul (σ : St) (a b : Ex) :
    okE E σ (.bin .mul a b) ↔ okE E σ a ∧ okE E σ b ∧ evn σ a * evn σ b < 2 ^ E.w := Iff.rfl
@[simp] theorem okE_div (σ : St) (a b : Ex) : okE E σ (.bin .div a b) ↔ okE E σ a ∧ okE E σ b := Iff.rfl
@[simp] theorem okE_rem (σ : St) (a b : Ex) : okE E σ (.bin .rem a b) ↔ okE E σ a ∧ okE E σ b := Iff.rfl
@[simp] theorem okE_shl (σ : St) (a b : Ex) :
    okE E σ (.bin .shl a b) ↔ okE E σ a ∧ okE E σ b ∧ evn σ a * 2 ^ evn σ b < 2 ^ E.w := Iff.rfl
@[simp] theorem okE_ld (σ : St) (a : ℕ) (e : Ex) :
    okE E σ (.ld a e) ↔ okE E σ e ∧ E.A * (evn σ e + 1) ≤ 2 ^ (E.w - 1) ∧ σ.arr a (evn σ e) < 2 ^ E.w := Iff.rfl

theorem okE_spec : ∀ (σ : St) (e : Ex), okE E σ e → sf E σ e = true ∧ ev E σ e = evn σ e ∧ evn σ e < 2 ^ E.w
  | σ, .r i, h => ⟨rfl, ev_r h, h⟩
  | σ, .k v, h => ⟨rfl, ev_k h, h⟩
  | σ, .bin o a b, h => by
    cases o <;> simp only [okE] at h
    · obtain ⟨h1, h2, h3⟩ := h
      obtain ⟨s1, e1, _⟩ := okE_spec σ a h1; obtain ⟨s2, e2, _⟩ := okE_spec σ b h2
      exact ⟨by simp [sf, s1, s2], ev_add e1 e2 h3, h3⟩
    · obtain ⟨h1, h2, h3⟩ := h
      obtain ⟨s1, e1, l1⟩ := okE_spec σ a h1; obtain ⟨s2, e2, _⟩ := okE_spec σ b h2
      exact ⟨by simp [sf, s1, s2], ev_sub e1 e2 h3 l1, lt_of_le_of_lt (Nat.sub_le _ _) l1⟩
    · obtain ⟨h1, h2, h3⟩ := h
      obtain ⟨s1, e1, _⟩ := okE_spec σ a h1; obtain ⟨s2, e2, _⟩ := okE_spec σ b h2
      exact ⟨by simp [sf, s1, s2], ev_mul e1 e2 h3, h3⟩
    · obtain ⟨h1, h2⟩ := h
      obtain ⟨s1, e1, l1⟩ := okE_spec σ a h1; obtain ⟨s2, e2, _⟩ := okE_spec σ b h2
      exact ⟨by simp [sf, s1, s2], ev_div e1 e2, lt_of_le_of_lt (Nat.div_le_self _ _) l1⟩
    · obtain ⟨h1, h2⟩ := h
      obtain ⟨s1, e1, l1⟩ := okE_spec σ a h1; obtain ⟨s2, e2, _⟩ := okE_spec σ b h2
      exact ⟨by simp [sf, s1, s2], ev_rem e1 e2, lt_of_le_of_lt (Nat.mod_le _ _) l1⟩
    · obtain ⟨h1, h2, h3⟩ := h
      obtain ⟨s1, e1, _⟩ := okE_spec σ a h1; obtain ⟨s2, e2, _⟩ := okE_spec σ b h2
      exact ⟨by simp [sf, s1, s2], ev_shl e1 e2 h3, h3⟩
  | σ, .ld a e, h => by
    obtain ⟨h1, h2, h3⟩ := h
    obtain ⟨s1, e1, _⟩ := okE_spec σ e h1
    exact ⟨by simp [sf, s1, e1, h2], ev_ld e1, h3⟩
  | σ, .ro _, h => h.elim

/-- `s` runs from `σ` to an `ok` state `τ` at cost `c` with `Q τ c`. -/
def Runs (E : Env) (s : Cm) (σ : St) (Q : St → ℕ → Prop) : Prop :=
  ∃ τ c, den E s σ = (.ok τ, c) ∧ Q τ c

theorem Runs.mono {s : Cm} {σ : St} {Q Q' : St → ℕ → Prop} (h : Runs E s σ Q) (hQ : ∀ τ c, Q τ c → Q' τ c) :
    Runs E s σ Q' := by
  obtain ⟨τ, c, h1, h3⟩ := h; exact ⟨τ, c, h1, hQ τ c h3⟩

theorem runs_skip {σ : St} {Q : St → ℕ → Prop} (h : Q σ 0) : Runs E .skip σ Q := ⟨σ, 0, rfl, h⟩

theorem runs_asg {x : ℕ} {e : Ex} {σ : St} {Q : St → ℕ → Prop} (he : okE E σ e)
    (h : Q (σ.set x (evn σ e)) (ecost e + 1)) : Runs E (.asg x e) σ Q := by
  obtain ⟨s1, e1, l1⟩ := okE_spec σ e he
  exact ⟨_, _, by simp only [den, s1, if_true, e1, Nat.mod_eq_of_lt l1], h⟩

theorem runs_sto {a : ℕ} {i v : Ex} {σ : St} {Q : St → ℕ → Prop} (hi : okE E σ i) (hv : okE E σ v)
    (hA : E.A * (evn σ i + 1) ≤ 2 ^ (E.w - 1)) (h : Q (σ.setA a (evn σ i) (evn σ v)) (ecost i + ecost v + 3)) :
    Runs E (.sto a i v) σ Q := by
  obtain ⟨s1, e1, _⟩ := okE_spec σ i hi
  obtain ⟨s2, e2, _⟩ := okE_spec σ v hv
  exact ⟨_, _, by rw [den_sto_eq s1 s2 e1 e2 (e1 ▸ hA)], h⟩

theorem runs_seq {s t : Cm} {σ : St} {Q : St → ℕ → Prop}
    (h : Runs E s σ fun τ c => Runs E t τ fun τ' c' => Q τ' (c + c')) : Runs E (.seq s t) σ Q := by
  obtain ⟨τ, c, h1, τ', c', h3, h5⟩ := h
  exact ⟨τ', c + c', by rw [den_seq h1 h3], h5⟩

theorem runs_asg_seq {x : ℕ} {e : Ex} {t : Cm} {σ : St} {Q : St → ℕ → Prop} (he : okE E σ e)
    (h : Runs E t (σ.set x (evn σ e)) fun τ c => Q τ (ecost e + 1 + c)) : Runs E (.seq (.asg x e) t) σ Q :=
  runs_seq (runs_asg he h)

theorem runs_sto_seq {a : ℕ} {i v : Ex} {t : Cm} {σ : St} {Q : St → ℕ → Prop} (hi : okE E σ i)
    (hv : okE E σ v) (hA : E.A * (evn σ i + 1) ≤ 2 ^ (E.w - 1))
    (h : Runs E t (σ.setA a (evn σ i) (evn σ v)) fun τ c => Q τ (ecost i + ecost v + 3 + c)) :
    Runs E (.seq (.sto a i v) t) σ Q :=
  runs_seq (runs_sto hi hv hA h)

theorem runs_ite {a b : Ex} {s t : Cm} {σ : St} {Q : St → ℕ → Prop} (ha : okE E σ a) (hb : okE E σ b)
    (h1 : evn σ a < evn σ b → Runs E s σ fun τ c => Q τ (ecost a + ecost b + 1 + c))
    (h2 : ¬ evn σ a < evn σ b → Runs E t σ fun τ c => Q τ (ecost a + ecost b + 2 + c)) :
    Runs E (.ite a b s t) σ Q := by
  obtain ⟨s1, e1, _⟩ := okE_spec σ a ha
  obtain ⟨s2, e2, _⟩ := okE_spec σ b hb
  by_cases hab : evn σ a < evn σ b
  · obtain ⟨τ, c, h3, h5⟩ := h1 hab
    exact ⟨τ, _, by rw [den_ite_lt s1 s2 e1 e2 hab, h3], h5⟩
  · obtain ⟨τ, c, h3, h5⟩ := h2 hab
    exact ⟨τ, _, by rw [den_ite_ge s1 s2 e1 e2 hab, h3], h5⟩

theorem set_self_eq (τ : St) (x : ℕ) : τ.set x (τ.reg x) = τ := by
  cases τ; simp only [St.set, St.mk.injEq, and_true]; funext y; split_ifs with h <;> simp [h]

/-- A conditional assignment; the cost of the statement is any `c0 ≤ K`. -/
theorem runs_iteA_seq {a b e : Ex} {x : ℕ} {t : Cm} {σ : St} {Q : St → ℕ → Prop} (ha : okE E σ a)
    (hb : okE E σ b) (he : evn σ a < evn σ b → okE E σ e)
    (h : Runs E t (σ.set x (if evn σ a < evn σ b then evn σ e else σ.reg x)) fun τ c =>
      ∀ c0 ≤ ecost a + ecost b + 2 + (ecost e + 1), Q τ (c0 + c)) :
    Runs E (.seq (.ite a b (.asg x e) .skip) t) σ Q := by
  refine runs_seq (runs_ite ha hb (fun hab => runs_asg (he hab) ?_) (fun hab => runs_skip ?_))
  · rw [if_pos hab] at h; exact h.mono fun τ c hq => hq _ (by omega)
  · rw [if_neg hab, set_self_eq] at h; exact h.mono fun τ c hq => hq _ (by omega)

/-- A two-way assignment. -/
theorem runs_ite2A_seq {a b e f : Ex} {x : ℕ} {t : Cm} {σ : St} {Q : St → ℕ → Prop} (ha : okE E σ a)
    (hb : okE E σ b) (he : evn σ a < evn σ b → okE E σ e) (hf : ¬ evn σ a < evn σ b → okE E σ f)
    (h : Runs E t (σ.set x (if evn σ a < evn σ b then evn σ e else evn σ f)) fun τ c =>
      ∀ c0 ≤ ecost a + ecost b + 2 + (ecost e + 1 + (ecost f + 1)), Q τ (c0 + c)) :
    Runs E (.seq (.ite a b (.asg x e) (.asg x f)) t) σ Q := by
  refine runs_seq (runs_ite ha hb (fun hab => runs_asg (he hab) ?_) (fun hab => runs_asg (hf hab) ?_))
  · rw [if_pos hab] at h; exact h.mono fun τ c hq => hq _ (by omega)
  · rw [if_neg hab] at h; exact h.mono fun τ c hq => hq _ (by omega)

/-- A counted loop by invariant, each pass costing at most `C`. -/
theorem runs_rep {s : Cm} {c n : ℕ} {σ : St} {Q : St → ℕ → Prop} (hN : σ.reg n < 2 ^ E.w) (C : ℕ)
    (I : ℕ → St → Prop) (hI0 : I 0 σ)
    (hstep : ∀ k < σ.reg n, ∀ τ, I k τ → Runs E s (τ.set c k) fun τ' c1 => c1 ≤ C ∧ I (k + 1) τ')
    (hQ : ∀ τ c', c' ≤ σ.reg n * (C + 3) + 3 → I (σ.reg n) τ → Q (τ.set c (σ.reg n)) c') :
    Runs E (.rep c n s) σ Q := by
  obtain ⟨τ, c', h1, h2, h3⟩ := rep_inv (s := s) (c := c) (n := n) hN C I hI0
    (fun k hk τ hI => by obtain ⟨τ', c1, h1, h2, h3⟩ := hstep k hk τ hI; exact ⟨τ', c1, h1, h2, h3⟩)
  exact ⟨_, c', h1, hQ τ c' h2 h3⟩

theorem runs_rep_seq {s t : Cm} {c n : ℕ} {σ : St} {Q : St → ℕ → Prop} (hN : σ.reg n < 2 ^ E.w) (C : ℕ)
    (I : ℕ → St → Prop) (hI0 : I 0 σ)
    (hstep : ∀ k < σ.reg n, ∀ τ, I k τ → Runs E s (τ.set c k) fun τ' c1 => c1 ≤ C ∧ I (k + 1) τ')
    (hQ : ∀ τ, I (σ.reg n) τ → Runs E t (τ.set c (σ.reg n)) fun τ' c2 =>
      ∀ c' ≤ σ.reg n * (C + 3) + 3, Q τ' (c' + c2)) :
    Runs E (.seq (.rep c n s) t) σ Q :=
  runs_seq (runs_rep hN C I hI0 hstep fun τ c' hc hI => (hQ τ hI).mono fun τ' c2 h => h c' hc)

/-- Frame, arrays and position from a run. -/
theorem Runs.frame {s : Cm} {σ : St} {Q : St → ℕ → Prop} (h : Runs E s σ Q) :
    Runs E s σ fun τ c => Q τ c ∧ ∀ y, y ∉ wr s → τ.reg y = σ.reg y := by
  obtain ⟨τ, c, h1, h3⟩ := h
  exact ⟨τ, c, h1, h3, den_frame s σ τ (by rw [h1])⟩

theorem Runs.arr {s : Cm} {σ : St} {Q : St → ℕ → Prop} (h : Runs E s σ Q) (hs : noSto s) :
    Runs E s σ fun τ c => Q τ c ∧ τ.arr = σ.arr := by
  obtain ⟨τ, c, h1, h3⟩ := h
  exact ⟨τ, c, h1, h3, den_arr s σ τ hs (by rw [h1])⟩

theorem Runs.pos {s : Cm} {σ : St} {Q : St → ℕ → Prop} (h : Runs E s σ Q) (hs : noRnd s) :
    Runs E s σ fun τ c => Q τ c ∧ τ.pos = σ.pos := by
  obtain ⟨τ, c, h1, h3⟩ := h
  exact ⟨τ, c, h1, h3, den_pos s σ τ hs (by rw [h1])⟩

theorem cc_lt_pow : ∀ (k v : ℕ), v < 2 ^ k → cc v ≤ 2 * k + 1
  | 0, v, h => by rw [show v = 0 by simpa using h]; simp
  | k + 1, 0, _ => by simp
  | k + 1, v + 1, h => by
    have := cc_lt_pow k ((v + 1) / 2) (by rw [pow_succ] at h; omega)
    rw [cc]; split_ifs <;> omega

end

end SS.Fast.Impl.HL

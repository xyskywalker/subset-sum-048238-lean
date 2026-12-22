import Submission.Fast.Impl.Logic

/-!
# A higher-level language over the structured language

Expressions `Ex` (registers, constants, machine operations, array loads, read-only loads) are compiled into
temporaries `tR 0, tR 1, …`; statements `Cm` (assignment, array store, random word, sequence, conditional,
counted loop, halt). `den` is the meaning of a statement as a Lean function on states (temporaries are not part of
the meaning). `den_ok`: the compiled code does exactly what `den` says, up to the temporaries, with exactly the
step count `den` gives.
-/

namespace SS.Fast.Impl
namespace HL

def tB : ℕ := 3000
def nT : ℕ := 64
def tR (d : ℕ) : ℕ := tB + d
def isT (y : ℕ) : Prop := tB ≤ y ∧ y < tB + nT

instance (y : ℕ) : Decidable (isT y) := by unfold isT; infer_instance

inductive Ex where
  | r (i : ℕ)
  | k (v : ℕ)
  | bin (o : Op) (a b : Ex)
  | ld (a : ℕ) (e : Ex)
  | ro (e : Ex)

/-- Build the constant `v` in register `t` by doubling. -/
def cst (t : ℕ) : ℕ → Stmt
  | 0 => .op .add t 0 0
  | v + 1 =>
    if (v + 1) % 2 = 0 then .seq (cst t ((v + 1) / 2)) (.op .add t t t)
    else .seq (cst t ((v + 1) / 2)) (.seq (.op .add t t t) (.op .add t t 1))
decreasing_by all_goals omega

def cc : ℕ → ℕ
  | 0 => 1
  | v + 1 => cc ((v + 1) / 2) + (if (v + 1) % 2 = 0 then 1 else 2)
decreasing_by all_goals omega

def cE : Ex → ℕ → Stmt
  | .r i, d => .op .add (tR d) i 0
  | .k v, d => cst (tR d) v
  | .bin o a b, d => .seq (cE a d) (.seq (cE b (d + 1)) (.op o (tR d) (tR d) (tR (d + 1))))
  | .ld a e, d => .seq (cE e d) (.ld (tR d) a (tR d))
  | .ro e, d => .seq (cE e d) (.ldro (tR d) (tR d))

def ecost : Ex → ℕ
  | .r _ => 1
  | .k v => cc v
  | .bin _ a b => ecost a + (ecost b + 1)
  | .ld _ e => ecost e + 3
  | .ro e => ecost e + 1

def need : Ex → ℕ
  | .r _ => 1
  | .k _ => 1
  | .bin _ a b => max (need a) (need b + 1)
  | .ld _ e => need e
  | .ro e => need e

section
variable (E : Env)

def ev (σ : St) : Ex → ℕ
  | .r i => σ.reg i % 2 ^ E.w
  | .k v => v % 2 ^ E.w
  | .bin o a b => opv E.w o (ev σ a) (ev σ b)
  | .ld a e => σ.arr a (ev σ e)
  | .ro e => E.ro (ev σ e)

def sf (σ : St) : Ex → Bool
  | .r _ => true
  | .k _ => true
  | .bin _ a b => sf σ a && sf σ b
  | .ld _ e => sf σ e && decide (E.A * (ev E σ e + 1) ≤ 2 ^ (E.w - 1))
  | .ro e => sf σ e && decide (E.S ≤ ev E σ e) && decide (ev E σ e < 2 ^ (E.w - 1))

def WFe : Ex → Prop
  | .r i => RegR E i ∧ ¬ isT i
  | .k _ => True
  | .bin _ a b => WFe a ∧ WFe b
  | .ld a e => a < E.A ∧ WFe e
  | .ro e => WFe e

end

inductive Cm where
  | asg (x : ℕ) (e : Ex)
  | sto (a : ℕ) (i v : Ex)
  | rnd (x : ℕ)
  | seq (s t : Cm)
  | ite (a b : Ex) (s t : Cm)
  | rep (c n : ℕ) (s : Cm)
  | halt (b : Bool)
  | skip

def comp : Cm → Stmt
  | .asg x e => .seq (cE e 0) (.op .add x (tR 0) 0)
  | .sto a i v => .seq (cE i 0) (.seq (cE v 1) (.st a (tR 0) (tR 1)))
  | .rnd x => .rand x
  | .seq s t => .seq (comp s) (comp t)
  | .ite a b s t => .seq (cE a 0) (.seq (cE b 1) (.ite (tR 0) (tR 1) (comp s) (comp t)))
  | .rep c n s => .seq (.op .add c 0 0) (.loop c n (.seq (comp s) (.op .add c c 1)))
  | .halt b => .halt b
  | .skip => .skip

/-- Registers a statement may write. -/
def wr : Cm → List ℕ
  | .asg x _ => [x]
  | .rnd x => [x]
  | .seq s t => wr s ++ wr t
  | .ite _ _ s t => wr s ++ wr t
  | .rep c _ s => c :: wr s
  | _ => []

section
variable (E : Env)

def WFc : Cm → Prop
  | .asg x e => RegW E x ∧ ¬ isT x ∧ WFe E e ∧ need e ≤ nT
  | .sto a i v => a < E.A ∧ WFe E i ∧ WFe E v ∧ need i ≤ nT ∧ 1 + need v ≤ nT
  | .rnd x => RegW E x ∧ ¬ isT x
  | .seq s t => WFc s ∧ WFc t
  | .ite a b s t => WFe E a ∧ WFe E b ∧ need a ≤ nT ∧ 1 + need b ≤ nT ∧ WFc s ∧ WFc t
  | .rep c n s => RegW E c ∧ ¬ isT c ∧ RegR E n ∧ ¬ isT n ∧ c ≠ n ∧ c ∉ wr s ∧ n ∉ wr s ∧ WFc s
  | .halt _ => True
  | .skip => True

inductive R where
  | ok (σ : St)
  | halt (b : Bool)
  | err

/-- `m` remaining passes of a counted loop on counter `c`, the next pass being number `k`. -/
def repD (f : St → R × ℕ) (c : ℕ) : ℕ → ℕ → St → R × ℕ
  | 0, k, σ => (.ok (σ.set c k), 2)
  | m + 1, k, σ =>
    match f (σ.set c k) with
    | (.ok σ', c1) => ((repD f c m (k + 1) σ').1, c1 + 3 + (repD f c m (k + 1) σ').2)
    | (.halt b, c1) => (.halt b, c1 + 1)
    | (.err, c1) => (.err, c1)

def den : Cm → St → R × ℕ
  | .asg x e, σ => if sf E σ e then (.ok (σ.set x (ev E σ e % 2 ^ E.w)), ecost e + 1) else (.err, 0)
  | .sto a i v, σ =>
    if sf E σ i && sf E σ v && decide (E.A * (ev E σ i + 1) ≤ 2 ^ (E.w - 1)) then
      (.ok (σ.setA a (ev E σ i) (ev E σ v)), ecost i + ecost v + 3) else (.err, 0)
  | .rnd x, σ => (.ok (σ.set x (E.ρ σ.pos)).adv, 1)
  | .seq s t, σ =>
    match den s σ with
    | (.ok σ', c1) => ((den t σ').1, c1 + (den t σ').2)
    | r => r
  | .ite a b s t, σ =>
    if sf E σ a && sf E σ b then
      if ev E σ a < ev E σ b then ((den s σ).1, ecost a + ecost b + 1 + (den s σ).2)
      else ((den t σ).1, ecost a + ecost b + 2 + (den t σ).2)
    else (.err, 0)
  | .rep c n s, σ =>
    if σ.reg n < 2 ^ E.w then ((repD (den s) c (σ.reg n) 0 σ).1, 1 + (repD (den s) c (σ.reg n) 0 σ).2)
    else (.err, 0)
  | .halt b, _ => (.halt b, 1)
  | .skip, σ => (.ok σ, 0)

end

def Agree (m σ : St) : Prop := m.arr = σ.arr ∧ m.pos = σ.pos ∧ ∀ y, ¬ isT y → m.reg y = σ.reg y

def AgR : Out → R → Prop
  | .ok m, .ok σ => Agree m σ
  | .halt b, .halt b' => b = b'
  | _, _ => False

theorem Agree.refl (σ : St) : Agree σ σ := ⟨rfl, rfl, fun _ _ => rfl⟩

theorem St.set_set (σ : St) (i a b : ℕ) : (σ.set i a).set i b = σ.set i b := by
  cases σ; simp only [St.set]; congr 1; funext x; split_ifs <;> rfl

section
variable {E : Env}

theorem ev_congr {m σ : St} (hr : ∀ y, ¬ isT y → m.reg y = σ.reg y) (ha : m.arr = σ.arr) :
    ∀ e : Ex, WFe E e → ev E m e = ev E σ e
  | .r i, h => by simp only [ev]; rw [hr i h.2]
  | .k _, _ => rfl
  | .bin _ a b, h => by simp only [ev]; rw [ev_congr hr ha a h.1, ev_congr hr ha b h.2]
  | .ld a e, h => by simp only [ev]; rw [ev_congr hr ha e h.2, ha]
  | .ro e, h => by simp only [ev]; rw [ev_congr hr ha e h]

theorem sf_congr {m σ : St} (hr : ∀ y, ¬ isT y → m.reg y = σ.reg y) (ha : m.arr = σ.arr) :
    ∀ e : Ex, WFe E e → sf E m e = sf E σ e
  | .r _, _ => rfl
  | .k _, _ => rfl
  | .bin _ a b, h => by simp only [sf]; rw [sf_congr hr ha a h.1, sf_congr hr ha b h.2]
  | .ld a e, h => by simp only [sf]; rw [sf_congr hr ha e h.2, ev_congr hr ha e h.2]
  | .ro e, h => by simp only [sf]; rw [sf_congr hr ha e h, ev_congr hr ha e h]

theorem cst_ok (t : ℕ) (ht0 : t ≠ 0) (ht1 : t ≠ 1) (σ : St) (h0 : σ.reg 0 = 0) (h1 : σ.reg 1 = 1) :
    ∀ v, BS E (cst t v) σ (.ok (σ.set t (v % 2 ^ E.w))) (cc v)
  | 0 => by
    rw [cst, cc]
    have := BS.op (E := E) .add t 0 0 σ
    simpa [h0, opv] using this
  | v + 1 => by
    have ih := cst_ok t ht0 ht1 σ h0 h1 ((v + 1) / 2)
    set x := ((v + 1) / 2) % 2 ^ E.w with hx
    have hd : BS E (.op .add t t t) (σ.set t x) (.ok (σ.set t ((x + x) % 2 ^ E.w))) 1 := by
      have := BS.op (E := E) .add t t t (σ.set t x)
      simpa [opv, St.set_set] using this
    have e2 : (x + x) % 2 ^ E.w = (2 * ((v + 1) / 2)) % 2 ^ E.w := by
      rw [hx, ← Nat.add_mod, two_mul]
    rw [cst, cc]
    split_ifs with hp
    · have : 2 * ((v + 1) / 2) = v + 1 := by omega
      rw [this] at e2; rw [e2] at hd
      exact BS.seqOk _ _ _ _ _ _ _ ih hd
    · have hd2 : BS E (.op .add t t 1) (σ.set t ((x + x) % 2 ^ E.w))
          (.ok (σ.set t ((v + 1) % 2 ^ E.w))) 1 := by
        have := BS.op (E := E) .add t t 1 (σ.set t ((x + x) % 2 ^ E.w))
        convert this using 2
        rw [St.set_set]; congr 1
        simp only [St.set_reg, if_true, if_neg (Ne.symm ht1), h1, opv]
        rw [Nat.mod_add_mod, Nat.add_mod (x + x) 1, e2, ← Nat.add_mod]; congr 1; omega
      exact BS.seqOk _ _ _ _ _ _ _ ih (BS.seqOk _ _ _ _ _ _ _ hd hd2)

theorem need_pos : ∀ e : Ex, 1 ≤ need e
  | .r _ => le_rfl
  | .k _ => le_rfl
  | .bin _ a _ => le_trans (need_pos a) (le_max_left _ _)
  | .ld _ e => need_pos e
  | .ro e => need_pos e

/-- Temporaries lie above the array bases and below the register bound. -/
structure TLay (E : Env) : Prop where
  lo : 4 ≤ tB
  hi : tB + nT ≤ E.S

theorem cE_ok (hT : TLay E) : ∀ (e : Ex) (d : ℕ) (σ : St), WFe E e → d + need e ≤ nT →
    σ.reg 0 = 0 → σ.reg 1 = 1 → sf E σ e = true →
    ∃ σ', BS E (cE e d) σ (.ok σ') (ecost e) ∧ σ'.reg (tR d) = ev E σ e ∧
      (∀ y, (y < tR d ∨ tB + nT ≤ y) → σ'.reg y = σ.reg y) ∧ σ'.arr = σ.arr ∧ σ'.pos = σ.pos
  | .r i, d, σ, hw, hd, h0, h1, _ => by
    simp only [need] at hd
    refine ⟨_, BS.op .add (tR d) i 0 σ, by simp [ev, opv, h0], fun y hy => ?_, rfl, rfl⟩
    simp only [St.set_reg]; rw [if_neg (by unfold tR at *; omega)]
  | .k v, d, σ, _, hd, h0, h1, _ => by
    simp only [need] at hd
    have := cst_ok (E := E) (tR d) (by unfold tR tB; omega) (by unfold tR tB; omega) σ h0 h1 v
    refine ⟨_, this, by simp [ev], fun y hy => ?_, rfl, rfl⟩
    simp only [St.set_reg]; rw [if_neg (by unfold tR at *; omega)]
  | .bin o a b, d, σ, hw, hd, h0, h1, hs => by
    simp only [sf, Bool.and_eq_true] at hs
    simp only [need] at hd
    obtain ⟨σ1, b1, v1, f1, a1, p1⟩ := cE_ok hT a d σ hw.1 (by omega) h0 h1 hs.1
    have h01 : σ1.reg 0 = 0 := by rw [f1 0 (by unfold tR tB; omega), h0]
    have h11 : σ1.reg 1 = 1 := by rw [f1 1 (by unfold tR tB; omega), h1]
    have nt1 : ∀ y, ¬ isT y → σ1.reg y = σ.reg y := fun y hy => f1 y (by unfold isT tR at *; omega)
    have hs2 : sf E σ1 b = true := by rw [sf_congr nt1 a1 b hw.2]; exact hs.2
    obtain ⟨σ2, b2, v2, f2, a2, p2⟩ := cE_ok hT b (d + 1) σ1 hw.2 (by omega) h01 h11 hs2
    have ev2 : ev E σ1 b = ev E σ b := ev_congr nt1 a1 b hw.2
    refine ⟨_, BS.seqOk _ _ _ _ _ _ _ b1 (BS.seqOk _ _ _ _ _ _ _ b2 (BS.op o (tR d) (tR d) (tR (d + 1)) σ2)),
      ?_, fun y hy => ?_, by simp [a2, a1], by simp [p2, p1]⟩
    · simp only [St.set_reg, if_true, ev]
      rw [f2 (tR d) (by unfold tR; omega), v1, v2, ev2]
    · simp only [St.set_reg]; rw [if_neg (by unfold tR at *; omega), f2 y (by unfold tR at *; omega),
        f1 y hy]
  | .ld a e, d, σ, hw, hd, h0, h1, hs => by
    simp only [sf, Bool.and_eq_true, decide_eq_true_eq] at hs
    simp only [need] at hd
    obtain ⟨σ1, b1, v1, f1, a1, p1⟩ := cE_ok hT e d σ hw.2 hd h0 h1 hs.1
    have := need_pos e
    have hb : E.A * (σ1.reg (tR d) + 1) ≤ 2 ^ (E.w - 1) := by rw [v1]; exact hs.2
    refine ⟨_, BS.seqOk _ _ _ _ _ _ _ b1 (BS.ld (tR d) a (tR d) σ1 hb), ?_, fun y hy => ?_, by simp [a1],
      by simp [p1]⟩
    · simp [ev, v1, a1]
    · simp only [St.set_reg]; rw [if_neg (by unfold tR at *; omega), f1 y hy]
  | .ro e, d, σ, hw, hd, h0, h1, hs => by
    simp only [sf, Bool.and_eq_true, decide_eq_true_eq] at hs
    simp only [need] at hd
    obtain ⟨σ1, b1, v1, f1, a1, p1⟩ := cE_ok hT e d σ hw hd h0 h1 hs.1.1
    have := need_pos e
    refine ⟨_, BS.seqOk _ _ _ _ _ _ _ b1 (BS.ldro (tR d) (tR d) σ1 (by rw [v1]; exact hs.1.2)
      (by rw [v1]; exact hs.2)), ?_, fun y hy => ?_, by simp [a1], by simp [p1]⟩
    · simp [ev, v1]
    · simp only [St.set_reg]; rw [if_neg (by unfold tR at *; omega), f1 y hy]

/-- Expression code run from a state agreeing with `σ`. -/
theorem cE_agree (hT : TLay E) (e : Ex) (d : ℕ) {m σ : St} (hA : Agree m σ) (hw : WFe E e) (hd : d + need e ≤ nT)
    (h0 : σ.reg 0 = 0) (h1 : σ.reg 1 = 1) (hs : sf E σ e = true) :
    ∃ m', BS E (cE e d) m (.ok m') (ecost e) ∧ m'.reg (tR d) = ev E σ e ∧
      (∀ y, y < tR d → m'.reg y = m.reg y) ∧ Agree m' σ := by
  have nt : ∀ y, ¬ isT y → m.reg y = σ.reg y := hA.2.2
  have h0' : m.reg 0 = 0 := by rw [nt 0 (by unfold isT tB; omega), h0]
  have h1' : m.reg 1 = 1 := by rw [nt 1 (by unfold isT tB; omega), h1]
  have hs' : sf E m e = true := by rw [sf_congr nt hA.1 e hw]; exact hs
  obtain ⟨m', b, v, f, a, p⟩ := cE_ok hT e d m hw hd h0' h1' hs'
  refine ⟨m', b, by rw [v, ev_congr nt hA.1 e hw], fun y hy => f y (Or.inl hy),
    ⟨by rw [a, hA.1], by rw [p, hA.2.1], fun y hy => ?_⟩⟩
  rw [f y (by unfold isT tR at *; omega), nt y hy]


theorem wr_ok : ∀ s : Cm, WFc E s → ∀ y ∈ wr s, RegW E y ∧ ¬ isT y
  | .asg x e, h, y, hy => by simp only [wr, List.mem_singleton] at hy; subst hy; exact ⟨h.1, h.2.1⟩
  | .rnd x, h, y, hy => by simp only [wr, List.mem_singleton] at hy; subst hy; exact h
  | .seq s t, h, y, hy => by
    simp only [wr, List.mem_append] at hy
    rcases hy with hy | hy
    exacts [wr_ok s h.1 y hy, wr_ok t h.2 y hy]
  | .ite _ _ s t, h, y, hy => by
    simp only [wr, List.mem_append] at hy
    rcases hy with hy | hy
    exacts [wr_ok s h.2.2.2.2.1 y hy, wr_ok t h.2.2.2.2.2 y hy]
  | .rep c n s, h, y, hy => by
    simp only [wr, List.mem_cons] at hy
    rcases hy with rfl | hy
    exacts [⟨h.1, h.2.1⟩, wr_ok s h.2.2.2.2.2.2.2 y hy]
  | .sto .., _, y, hy => by simp [wr] at hy
  | .halt _, _, y, hy => by simp [wr] at hy
  | .skip, _, y, hy => by simp [wr] at hy

theorem repD_frame (f : St → R × ℕ) (c y : ℕ) (hyc : y ≠ c)
    (hf : ∀ σ σ', (f σ).1 = .ok σ' → σ'.reg y = σ.reg y) :
    ∀ r k σ σ', (repD f c r k σ).1 = .ok σ' → σ'.reg y = σ.reg y
  | 0, k, σ, σ', h => by
    simp only [repD, R.ok.injEq] at h; rw [← h]; simp [hyc]
  | r + 1, k, σ, σ', h => by
    simp only [repD] at h
    split at h
    · rename_i σ1 c1 hfe
      rw [repD_frame f c y hyc hf r (k + 1) σ1 σ' h, hf _ _ (by rw [hfe])]; simp [hyc]
    · simp at h
    · simp at h

theorem den_frame : ∀ (s : Cm) (σ σ' : St), (den E s σ).1 = .ok σ' → ∀ y, y ∉ wr s → σ'.reg y = σ.reg y
  | .asg x e, σ, σ', h, y, hy => by
    simp only [den] at h; split_ifs at h
    · simp only [R.ok.injEq] at h; subst h; simp only [wr, List.mem_singleton] at hy; simp [hy]
  | .sto a i v, σ, σ', h, y, hy => by
    simp only [den] at h; split_ifs at h
    · simp only [R.ok.injEq] at h; subst h; rfl
  | .rnd x, σ, σ', h, y, hy => by
    simp only [den, R.ok.injEq] at h; subst h; simp only [wr, List.mem_singleton] at hy; simp [hy]
  | .seq s t, σ, σ', h, y, hy => by
    simp only [wr, List.mem_append, not_or] at hy
    simp only [den] at h
    split at h
    · rename_i σ1 c1 hs
      rw [den_frame t σ1 σ' h y hy.2, den_frame s σ σ1 (by rw [hs]) y hy.1]
    · rename_i r hr; exact (hr σ' (den E s σ).2 (Prod.ext h rfl)).elim
  | .ite a b s t, σ, σ', h, y, hy => by
    simp only [wr, List.mem_append, not_or] at hy
    simp only [den] at h; split_ifs at h
    · exact den_frame s σ σ' h y hy.1
    · exact den_frame t σ σ' h y hy.2
  | .rep c n s, σ, σ', h, y, hy => by
    simp only [wr, List.mem_cons, not_or] at hy
    simp only [den] at h; split_ifs at h
    · exact repD_frame (den E s) c y hy.1 (fun σ σ' h' => den_frame s σ σ' h' y hy.2) _ _ _ _ h
  | .halt _, σ, σ', h, y, hy => by simp [den] at h
  | .skip, σ, σ', h, y, hy => by simp only [den, R.ok.injEq] at h; rw [h]

theorem den_r01 (s : Cm) (hw : WFc E s) {σ σ' : St} (h : (den E s σ).1 = .ok σ') (h0 : σ.reg 0 = 0)
    (h1 : σ.reg 1 = 1) : σ'.reg 0 = 0 ∧ σ'.reg 1 = 1 := by
  have n0 : (0 : ℕ) ∉ wr s := fun hm => by have := (wr_ok s hw 0 hm).1.1; omega
  have n1 : (1 : ℕ) ∉ wr s := fun hm => by have := (wr_ok s hw 1 hm).1.1; omega
  exact ⟨by rw [den_frame s σ σ' h 0 n0, h0], by rw [den_frame s σ σ' h 1 n1, h1]⟩


theorem BS.cost {s : Stmt} {σ : St} {o : Out} {c c' : ℕ} (h : BS E s σ o c) (e : c = c') : BS E s σ o c' := e ▸ h

theorem agree_set {m σ : St} (h : Agree m σ) (x v : ℕ) : Agree (m.set x v) (σ.set x v) :=
  ⟨h.1, h.2.1, fun y hy => by simp only [St.set_reg]; split_ifs <;> [rfl; exact h.2.2 y hy]⟩

theorem den_ok (hT : TLay E) : ∀ (s : Cm) (σ m : St), WFc E s → Agree m σ → σ.reg 0 = 0 → σ.reg 1 = 1 →
    (den E s σ).1 ≠ .err → ∃ o, BS E (comp s) m o (den E s σ).2 ∧ AgR o (den E s σ).1
  | .asg x e, σ, m, hw, hA, h0, h1, hne => by
    simp only [den] at hne ⊢
    split_ifs at hne ⊢ with hs
    · obtain ⟨m1, b1, v1, f1, A1⟩ := cE_agree hT e 0 hA hw.2.2.1 (by have := hw.2.2.2; omega) h0 h1 hs
      have h0m : m1.reg 0 = 0 := by rw [A1.2.2 0 (by unfold isT tB; omega), h0]
      refine ⟨_, BS.seqOk _ _ _ _ _ _ _ b1 (BS.op .add x (tR 0) 0 m1), ?_⟩
      refine ⟨A1.1, A1.2.1, fun y hy => ?_⟩
      simp only [St.set_reg]; split_ifs
      · simp [opv, v1, h0m]
      · exact A1.2.2 y hy
    · simp at hne
  | .sto a i v, σ, m, hw, hA, h0, h1, hne => by
    obtain ⟨ha, wi, wv, ni, nv⟩ := hw
    simp only [den] at hne ⊢
    split_ifs at hne ⊢ with hs
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at hs
      obtain ⟨⟨hsi, hsv⟩, hb⟩ := hs
      obtain ⟨m1, b1, v1, f1, A1⟩ := cE_agree hT i 0 hA wi (by omega) h0 h1 hsi
      obtain ⟨m2, b2, v2, f2, A2⟩ := cE_agree hT v 1 A1 wv (by omega) h0 h1 hsv
      have e0 : m2.reg (tR 0) = ev E σ i := by rw [f2 _ (by unfold tR; omega), v1]
      refine ⟨_, BS.cost (BS.seqOk _ _ _ _ _ _ _ b1 (BS.seqOk _ _ _ _ _ _ _ b2
        (BS.st a (tR 0) (tR 1) m2 (by rw [e0]; exact hb)))) (by omega), ?_⟩
      refine ⟨?_, A2.2.1, A2.2.2⟩
      funext b k; simp [St.setA, e0, v2, A2.1]
    · simp at hne
  | .rnd x, σ, m, hw, hA, h0, h1, hne => by
    simp only [den]
    refine ⟨_, BS.rand x m, ?_⟩
    refine ⟨hA.1, by simp [hA.2.1], fun y hy => ?_⟩
    simp only [St.adv_reg, St.set_reg, hA.2.1]; split_ifs <;> [rfl; exact hA.2.2 y hy]
  | .seq s t, σ, m, hw, hA, h0, h1, hne => by
    have ihs := den_ok hT s σ m hw.1 hA h0 h1
    rcases hs : den E s σ with ⟨r1, c1⟩
    rw [hs] at ihs
    cases r1 with
    | ok σ1 =>
      obtain ⟨o1, b1, a1⟩ := ihs (by simp)
      cases o1 with
      | ok m1 =>
        have hA1 : Agree m1 σ1 := a1
        obtain ⟨h01, h11⟩ := den_r01 s hw.1 (by rw [hs]) h0 h1
        have hne' : (den E t σ1).1 ≠ .err := by simp only [den, hs] at hne; exact hne
        obtain ⟨o2, b2, a2⟩ := den_ok hT t σ1 m1 hw.2 hA1 h01 h11 hne'
        refine ⟨o2, ?_, ?_⟩
        · simp only [den, hs]; exact BS.seqOk _ _ _ _ _ _ _ b1 b2
        · simp only [den, hs]; exact a2
      | halt b => exact a1.elim
    | halt b =>
      obtain ⟨o1, b1, a1⟩ := ihs (by simp)
      cases o1 with
      | ok m1 => exact a1.elim
      | halt b' =>
        have : b' = b := a1
        subst this
        refine ⟨.halt b', ?_, ?_⟩
        · simp only [den, hs]; exact BS.seqHalt _ _ _ _ _ b1
        · simp only [den, hs]; rfl
    | err => simp [den, hs] at hne
  | .ite a b s t, σ, m, hw, hA, h0, h1, hne => by
    obtain ⟨wa, wb, na, nb, ws, wt⟩ := hw
    simp only [den] at hne ⊢
    by_cases hs : (sf E σ a && sf E σ b) = true
    · rw [if_pos hs] at hne ⊢
      simp only [Bool.and_eq_true] at hs
      obtain ⟨m1, b1, v1, f1, A1⟩ := cE_agree hT a 0 hA wa (by omega) h0 h1 hs.1
      obtain ⟨m2, b2, v2, f2, A2⟩ := cE_agree hT b 1 A1 wb (by omega) h0 h1 hs.2
      have e0 : m2.reg (tR 0) = ev E σ a := by rw [f2 _ (by unfold tR; omega), v1]
      by_cases hlt : ev E σ a < ev E σ b
      · rw [if_pos hlt] at hne ⊢
        obtain ⟨o, bo, ao⟩ := den_ok hT s σ m2 ws A2 h0 h1 hne
        exact ⟨o, BS.cost (BS.seqOk _ _ _ _ _ _ _ b1 (BS.seqOk _ _ _ _ _ _ _ b2
          (BS.iteT _ _ _ _ _ _ _ (by rw [e0, v2]; exact hlt) bo))) (by omega), ao⟩
      · rw [if_neg hlt] at hne ⊢
        obtain ⟨o, bo, ao⟩ := den_ok hT t σ m2 wt A2 h0 h1 hne
        exact ⟨o, BS.cost (BS.seqOk _ _ _ _ _ _ _ b1 (BS.seqOk _ _ _ _ _ _ _ b2
          (BS.iteF _ _ _ _ _ _ _ (by rw [e0, v2]; exact hlt) bo))) (by omega), ao⟩
    · rw [if_neg hs] at hne; simp at hne
  | .rep c n s, σ, m, hw, hA, h0, h1, hne => by
    obtain ⟨wc, tc, wn, tn, hcn, cs, ns, ws⟩ := hw
    simp only [den] at hne ⊢
    by_cases hN : σ.reg n < 2 ^ E.w
    · rw [if_pos hN] at hne ⊢
      have c0 : c ≠ 0 := by have := wc.1; omega
      have c1' : c ≠ 1 := by have := wc.1; omega
      have hm0 : m.reg 0 = 0 := by rw [hA.2.2 0 (by unfold isT tB; omega), h0]
      have b0 : BS E (.op .add c 0 0) m (.ok (m.set c 0)) 1 := by
        have := BS.op (E := E) .add c 0 0 m; simpa [opv, hm0] using this
      have key : ∀ r k τ mm, k + r = σ.reg n → τ.reg n = σ.reg n → τ.reg 0 = 0 → τ.reg 1 = 1 →
          Agree mm (τ.set c k) → (repD (den E s) c r k τ).1 ≠ .err →
          ∃ o, BS E (.loop c n (.seq (comp s) (.op .add c c 1))) mm o (repD (den E s) c r k τ).2 ∧
            AgR o (repD (den E s) c r k τ).1 := by
        intro r
        induction r with
        | zero =>
          intro k τ mm hk hn _ _ hA' _
          have e1 : mm.reg c = k := by rw [hA'.2.2 c tc]; simp
          have e2 : mm.reg n = σ.reg n := by rw [hA'.2.2 n tn]; simp [Ne.symm hcn, hn]
          refine ⟨.ok mm, ?_, hA'⟩
          simp only [repD]; exact BS.loopF _ _ _ _ (by omega)
        | succ r ih =>
          intro k τ mm hk hn h0' h1' hA' hne'
          have hτ0 : (τ.set c k).reg 0 = 0 := by simp [Ne.symm c0, h0']
          have hτ1 : (τ.set c k).reg 1 = 1 := by simp [Ne.symm c1', h1']
          have hlt : mm.reg c < mm.reg n := by
            rw [hA'.2.2 c tc, hA'.2.2 n tn]; simp [Ne.symm hcn, hn]; omega
          have ihs := den_ok hT s (τ.set c k) mm ws hA' hτ0 hτ1
          simp only [repD] at hne' ⊢
          rcases hs : den E s (τ.set c k) with ⟨r1, c2⟩
          rw [hs] at ihs
          simp only [hs] at hne' ⊢
          cases r1 with
          | ok σ1 =>
            dsimp only at hne' ⊢
            obtain ⟨o1, b1, a1⟩ := ihs (by simp)
            cases o1 with
            | halt => exact a1.elim
            | ok m1 =>
              have hA1 : Agree m1 σ1 := a1
              have fr := den_frame s (τ.set c k) σ1 (by rw [hs])
              have hc1 : σ1.reg c = k := by rw [fr c cs]; simp
              have hn1 : σ1.reg n = σ.reg n := by rw [fr n ns]; simp [Ne.symm hcn, hn]
              obtain ⟨h01, h11⟩ := den_r01 s ws (by rw [hs]) hτ0 hτ1
              have hm1c : m1.reg c = k := by rw [hA1.2.2 c tc, hc1]
              have hm11 : m1.reg 1 = 1 := by rw [hA1.2.2 1 (by unfold isT tB; omega), h11]
              have hk1 : k + 1 < 2 ^ E.w := by omega
              have binc : BS E (.op .add c c 1) m1 (.ok (m1.set c (k + 1))) 1 := by
                have := BS.op (E := E) .add c c 1 m1
                simpa [opv, hm1c, hm11, Nat.mod_eq_of_lt hk1] using this
              obtain ⟨o2, b2, a2⟩ := ih (k + 1) σ1 (m1.set c (k + 1)) (by omega) hn1 h01 h11
                (agree_set hA1 c (k + 1)) hne'
              exact ⟨o2, BS.cost (BS.loopT _ _ _ _ _ _ _ _ hlt (BS.seqOk _ _ _ _ _ _ _ b1 binc) b2) (by omega), a2⟩
          | halt b =>
            dsimp only at hne' ⊢
            obtain ⟨o1, b1, a1⟩ := ihs (by simp)
            cases o1 with
            | ok => exact a1.elim
            | halt b' =>
              have : b' = b := a1
              subst this
              exact ⟨.halt b', BS.loopH _ _ _ _ _ _ hlt (BS.seqHalt _ _ _ _ _ b1), rfl⟩
          | err => simp at hne'
      obtain ⟨o, bo, ao⟩ := key (σ.reg n) 0 σ (m.set c 0) (by omega) rfl h0 h1 (agree_set hA c 0) hne
      exact ⟨o, BS.seqOk _ _ _ _ _ _ _ b0 bo, ao⟩
    · rw [if_neg hN] at hne; simp at hne
  | .halt b, σ, m, hw, hA, h0, h1, hne => ⟨.halt b, BS.halt b m, rfl⟩
  | .skip, σ, m, hw, hA, h0, h1, hne => ⟨.ok m, BS.skip m, hA⟩


/-! ## Well-formedness of the compiled code -/

theorem cst_wf (t : ℕ) (ht : RegW E t) (hS : 4 ≤ E.S) : ∀ v, WF E (cst t v)
  | 0 => by
    rw [cst]; exact ⟨ht, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩
  | v + 1 => by
    have ih := cst_wf t ht hS ((v + 1) / 2)
    have hr : RegR E t := ⟨ht.2.2, by have := ht.1; omega⟩
    rw [cst]; split_ifs
    · exact ⟨ih, ht, hr, hr⟩
    · exact ⟨ih, ⟨ht, hr, hr⟩, ht, hr, ⟨by omega, by omega⟩⟩

theorem cE_wf (hT : TLay E) : ∀ (e : Ex) (d : ℕ), WFe E e → d + need e ≤ nT → WF E (cE e d)
  | .r i, d, hw, hd => by
    simp only [need] at hd
    exact ⟨⟨by have := hT.lo; unfold tR; omega, by have := hT.hi; unfold tR tB nT bB at *; omega, by have := hT.hi; unfold tR nT at *; omega⟩, hw.1,
      ⟨by have := hT.lo; have := hT.hi; unfold tB nT at *; omega, by omega⟩⟩
  | .k v, d, _, hd => by
    simp only [need] at hd
    exact cst_wf _ ⟨by have := hT.lo; unfold tR; omega, by have := hT.hi; unfold tR tB nT bB at *; omega, by have := hT.hi; unfold tR nT at *; omega⟩
      (by have := hT.lo; have := hT.hi; unfold tB nT at *; omega) v
  | .bin o a b, d, hw, hd => by
    simp only [need] at hd
    have rw0 : RegW E (tR d) := ⟨by have := hT.lo; unfold tR; omega, by have := hT.hi; unfold tR tB nT bB at *; omega, by have := hT.hi; unfold tR nT at *; omega⟩
    have rr0 : RegR E (tR d) := ⟨rw0.2.2, by unfold tR tB; omega⟩
    have rr1 : RegR E (tR (d + 1)) := ⟨by have := hT.hi; have := need_pos b; unfold tR; omega, by unfold tR tB; omega⟩
    exact ⟨cE_wf hT a d hw.1 (by omega), cE_wf hT b (d + 1) hw.2 (by omega), rw0, rr0, rr1⟩
  | .ld a e, d, hw, hd => by
    simp only [need] at hd
    have := need_pos e
    have rw0 : RegW E (tR d) := ⟨by have := hT.lo; unfold tR; omega, by have := hT.hi; unfold tR tB nT bB at *; omega, by have := hT.hi; unfold tR nT at *; omega⟩
    exact ⟨cE_wf hT e d hw.2 hd, rw0, hw.1, ⟨rw0.2.2, by unfold tR tB; omega⟩⟩
  | .ro e, d, hw, hd => by
    simp only [need] at hd
    have := need_pos e
    have rw0 : RegW E (tR d) := ⟨by have := hT.lo; unfold tR; omega, by have := hT.hi; unfold tR tB nT bB at *; omega, by have := hT.hi; unfold tR nT at *; omega⟩
    exact ⟨cE_wf hT e d hw hd, rw0, ⟨rw0.2.2, by unfold tR tB; omega⟩⟩

theorem comp_wf (hT : TLay E) : ∀ s : Cm, WFc E s → WF E (comp s)
  | .asg x e, hw => by
    have := need_pos e
    exact ⟨cE_wf hT e 0 hw.2.2.1 (by have := hw.2.2.2; omega), hw.1,
      ⟨by have := hT.hi; unfold tR nT at *; omega, by unfold tR tB; omega⟩,
      ⟨by have := hT.lo; have := hT.hi; unfold tB nT at *; omega, by omega⟩⟩
  | .sto a i v, hw => by
    obtain ⟨ha, wi, wv, ni, nv⟩ := hw
    have := need_pos v
    exact ⟨cE_wf hT i 0 wi (by omega), cE_wf hT v 1 wv (by omega), ha,
      ⟨by have := hT.hi; unfold tR nT at *; omega, by unfold tR tB; omega⟩,
      ⟨by have := hT.hi; unfold tR nT at *; omega, by unfold tR tB; omega⟩⟩
  | .rnd x, hw => hw.1
  | .seq s t, hw => ⟨comp_wf hT s hw.1, comp_wf hT t hw.2⟩
  | .ite a b s t, hw => by
    obtain ⟨wa, wb, na, nb, ws, wt⟩ := hw
    have := need_pos b
    exact ⟨cE_wf hT a 0 wa (by omega), cE_wf hT b 1 wb (by omega),
      ⟨by have := hT.hi; unfold tR nT at *; omega, by unfold tR tB; omega⟩,
      ⟨by have := hT.hi; unfold tR nT at *; omega, by unfold tR tB; omega⟩, comp_wf hT s ws, comp_wf hT t wt⟩
  | .rep c n s, hw => by
    obtain ⟨wc, tc, wn, tn, hcn, cs, ns, ws⟩ := hw
    have rc : RegR E c := ⟨wc.2.2, by have := wc.1; omega⟩
    exact ⟨⟨wc, ⟨by have := hT.lo; have := hT.hi; unfold tB nT at *; omega, by omega⟩,
      ⟨by have := hT.lo; have := hT.hi; unfold tB nT at *; omega, by omega⟩⟩, rc, wn, comp_wf hT s ws, wc, rc,
      ⟨by have := hT.lo; have := hT.hi; unfold tB nT at *; omega, by omega⟩⟩
  | .halt _, _ => trivial
  | .skip, _ => trivial

/-! ## Reading off `Ok` and `Hl` -/

theorem den_Ok (hT : TLay E) {s : Cm} (hw : WFc E s) {σ σ' : St} {c : ℕ} (h0 : σ.reg 0 = 0) (h1 : σ.reg 1 = 1)
    (h : den E s σ = (.ok σ', c)) : ∃ m', Ok E (comp s) σ m' c ∧ Agree m' σ' := by
  obtain ⟨o, b, a⟩ := den_ok hT s σ σ hw (Agree.refl σ) h0 h1 (by rw [h]; simp)
  rw [h] at b a
  cases o with
  | ok m' => exact ⟨m', ⟨c, le_rfl, b⟩, a⟩
  | halt => exact a.elim

theorem den_Hl (hT : TLay E) {s : Cm} (hw : WFc E s) {σ : St} {b : Bool} {c : ℕ} (h0 : σ.reg 0 = 0)
    (h1 : σ.reg 1 = 1) (h : den E s σ = (.halt b, c)) : Hl E (comp s) σ b c := by
  obtain ⟨o, bs, a⟩ := den_ok hT s σ σ hw (Agree.refl σ) h0 h1 (by rw [h]; simp)
  rw [h] at bs a
  cases o with
  | ok => exact a.elim
  | halt b' =>
    have : b' = b := a
    subst this; exact ⟨c, le_rfl, bs⟩

/-! ## Reasoning about `den` -/

theorem den_seq_ok {s t : Cm} {σ σ1 : St} {c1 : ℕ} (h : den E s σ = (.ok σ1, c1)) :
    den E (.seq s t) σ = ((den E t σ1).1, c1 + (den E t σ1).2) := by
  simp only [den, h]

theorem den_seq_halt {s t : Cm} {σ : St} {b : Bool} {c1 : ℕ} (h : den E s σ = (.halt b, c1)) :
    den E (.seq s t) σ = (.halt b, c1) := by
  simp only [den, h]

/-- A counted loop through invariant states. -/
theorem repD_inv (f : St → R × ℕ) (c N C : ℕ) (I : ℕ → St → Prop)
    (hstep : ∀ k < N, ∀ τ, I k τ → ∃ τ' c1, f (τ.set c k) = (.ok τ', c1) ∧ c1 ≤ C ∧ I (k + 1) τ') :
    ∀ r k τ, k + r = N → I k τ → ∃ τ' c', repD f c r k τ = (.ok (τ'.set c N), c') ∧ c' ≤ r * (C + 3) + 2 ∧ I N τ'
  | 0, k, τ, hk, hI => ⟨τ, 2, by simp only [repD]; rw [show k = N by omega], by omega, by rw [← show k = N by omega]; exact hI⟩
  | r + 1, k, τ, hk, hI => by
    obtain ⟨τ1, c1, hf, hc1, hI1⟩ := hstep k (by omega) τ hI
    obtain ⟨τ', c', hr, hc', hI'⟩ := repD_inv f c N C I hstep r (k + 1) τ1 (by omega) hI1
    refine ⟨τ', c1 + 3 + c', ?_, ?_, hI'⟩
    · simp only [repD, hf, hr]
    · have : (r + 1) * (C + 3) = r * (C + 3) + (C + 3) := by ring
      omega

theorem rep_inv {s : Cm} {c n : ℕ} {σ : St} (hN : σ.reg n < 2 ^ E.w) (C : ℕ) (I : ℕ → St → Prop) (hI0 : I 0 σ)
    (hstep : ∀ k < σ.reg n, ∀ τ, I k τ → ∃ τ' c1, den E s (τ.set c k) = (.ok τ', c1) ∧ c1 ≤ C ∧ I (k + 1) τ') :
    ∃ τ c', den E (.rep c n s) σ = (.ok (τ.set c (σ.reg n)), c') ∧ c' ≤ σ.reg n * (C + 3) + 3 ∧ I (σ.reg n) τ := by
  obtain ⟨τ, c', hr, hc, hI⟩ := repD_inv (den E s) c (σ.reg n) C I hstep (σ.reg n) 0 σ (by omega) hI0
  refine ⟨τ, 1 + c', ?_, by omega, hI⟩
  simp only [den, if_pos hN, hr]


/-- Statements without array stores. -/
def noSto : Cm → Prop
  | .sto .. => False
  | .seq s t => noSto s ∧ noSto t
  | .ite _ _ s t => noSto s ∧ noSto t
  | .rep _ _ s => noSto s
  | _ => True

theorem repD_arr (f : St → R × ℕ) (c : ℕ) (hf : ∀ σ σ', (f σ).1 = .ok σ' → σ'.arr = σ.arr) :
    ∀ r k σ σ', (repD f c r k σ).1 = .ok σ' → σ'.arr = σ.arr
  | 0, k, σ, σ', h => by simp only [repD, R.ok.injEq] at h; rw [← h]; rfl
  | r + 1, k, σ, σ', h => by
    simp only [repD] at h
    split at h
    · rename_i σ1 c1 hfe
      rw [repD_arr f c hf r (k + 1) σ1 σ' h, hf _ _ (by rw [hfe])]; rfl
    · simp at h
    · simp at h

theorem den_arr : ∀ (s : Cm) (σ σ' : St), noSto s → (den E s σ).1 = .ok σ' → σ'.arr = σ.arr
  | .asg x e, σ, σ', _, h => by
    simp only [den] at h; split_ifs at h; simp only [R.ok.injEq] at h; subst h; rfl
  | .sto .., _, _, h, _ => h.elim
  | .rnd x, σ, σ', _, h => by simp only [den, R.ok.injEq] at h; subst h; rfl
  | .seq s t, σ, σ', hn, h => by
    simp only [den] at h
    split at h
    · rename_i σ1 c1 hs
      rw [den_arr t σ1 σ' hn.2 h, den_arr s σ σ1 hn.1 (by rw [hs])]
    · rename_i r hr; exact (hr σ' (den E s σ).2 (Prod.ext h rfl)).elim
  | .ite a b s t, σ, σ', hn, h => by
    simp only [den] at h; split_ifs at h
    · exact den_arr s σ σ' hn.1 h
    · exact den_arr t σ σ' hn.2 h
  | .rep c n s, σ, σ', hn, h => by
    simp only [den] at h; split_ifs at h
    exact repD_arr (den E s) c (fun σ σ' h' => den_arr s σ σ' hn h') _ _ _ _ h
  | .halt _, σ, σ', _, h => by simp [den] at h
  | .skip, σ, σ', _, h => by simp only [den, R.ok.injEq] at h; rw [h]


@[simp] theorem cc_zero : cc 0 = 1 := by rw [cc]
@[simp] theorem cc_one : cc 1 = 3 := by rw [cc, cc]; rfl

theorem cc_le : ∀ v, cc v ≤ 2 * v + 1
  | 0 => by simp
  | v + 1 => by
    have := cc_le ((v + 1) / 2)
    rw [cc]; split_ifs <;> omega

@[simp] theorem ecost_r (i : ℕ) : ecost (.r i) = 1 := rfl
@[simp] theorem ecost_k (v : ℕ) : ecost (.k v) = cc v := rfl
@[simp] theorem ecost_bin (o : Op) (a b : Ex) : ecost (.bin o a b) = ecost a + (ecost b + 1) := rfl
@[simp] theorem ecost_ld (a : ℕ) (e : Ex) : ecost (.ld a e) = ecost e + 3 := rfl
@[simp] theorem ecost_ro (e : Ex) : ecost (.ro e) = ecost e + 1 := rfl

end

end HL
end SS.Fast.Impl

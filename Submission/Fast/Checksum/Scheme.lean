import Submission.Fast.Checksum.Cover
import Submission.Fast.Checksum.Fourier
import Submission.Fast.Checksum.Sample

/-!
# The checksum scheme (sub-0.49 retune: `τ = 48778/100000`, `η = 5160/10000`, `M = 2048`)
-/

open Finset Real SS.Fast.Filter SS.Fast.Score

namespace SS.Fast.Checksum

/-! ## Constants -/

def τq : ℚ := 48778 / 100000
def ηq : ℚ := 5160 / 10000
def Δq : ℚ := 2822 / 100000
def Γq : ℚ := 45956 / 100000
def εq : ℚ := 1 / 2 ^ 20

theorem Δq_eq : Δq = ηq - τq := by norm_num [Δq, ηq, τq]
theorem Γq_eq : Γq = 2 * τq - ηq := by norm_num [Γq, ηq, τq]

/-! ## Integer tables -/

def Dz (a : ℕ) : ℤ := Dtn.getD a 0
def Az (a : ℕ) : ℤ := Atn.getD a 0
def Ez (a : ℕ) : ℤ := Etn.getD a 0

theorem Dt_eq (a : ℕ) : Dt a = (Dz a : ℝ) / 2 ^ 20 := rfl
theorem At_eq (a : ℕ) : At a = (Az a : ℝ) / 2 ^ 20 := rfl
theorem Et_eq (a : ℕ) : Et a = (Ez a : ℝ) / 2 ^ 20 := rfl

def tabOk : Bool :=
  Dtnn.all (fun n => decide (2 ^ 24 ≤ n ∧ n ≤ 2 ^ 24 + 2 ^ 20)) &&
  Atnn.all (fun n => decide (n ≤ 2 ^ 25)) &&
  Etnn.all (fun n => decide (n ≤ 2 ^ 25))

set_option maxRecDepth 100000 in
theorem tabOk_true : tabOk = true := by decide +kernel

private theorem and3_t {a b c : Bool} (h : (a && b && c) = true) :
    a = true ∧ b = true ∧ c = true := by cases a <;> cases b <;> cases c <;> simp_all

private theorem map_sub24_eq (l : List ℕ) :
    ((l.flatMap fun (a : ℕ) => [(a : ℤ)]).map fun n : ℤ => n - 2 ^ 24) =
      l.map (fun (n : ℕ) => (n : ℤ) - 2 ^ 24) := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.flatMap_cons, List.singleton_append, List.map_cons] at ih ⊢
    rw [ih]

private theorem getD_all_sub24 {l : List ℕ} {p : ℤ → Prop}
    (h : ∀ n ∈ l, p ((n : ℤ) - 2 ^ 24)) (h0 : p 0) (a : ℕ) :
    p (((l.flatMap fun (a : ℕ) => [(a : ℤ)]).map fun n : ℤ => n - 2 ^ 24).getD a 0) := by
  rw [map_sub24_eq, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases hl : l[a]? with
  | none => simpa using h0
  | some n => exact h n (List.mem_of_getElem? hl)

theorem Dz_bd (a : ℕ) : 0 ≤ Dz a ∧ Dz a ≤ 2 ^ 20 := by
  have h := (and3_t tabOk_true).1
  rw [List.all_eq_true] at h
  exact getD_all_sub24 (p := fun z => 0 ≤ z ∧ z ≤ 2 ^ 20)
    (fun n hn => by have := of_decide_eq_true (h n hn); omega) (by norm_num) a

theorem Az_bd (a : ℕ) : -2 ^ 24 ≤ Az a ∧ Az a ≤ 2 ^ 24 := by
  have h := (and3_t tabOk_true).2.1
  rw [List.all_eq_true] at h
  exact getD_all_sub24 (p := fun z => -2 ^ 24 ≤ z ∧ z ≤ 2 ^ 24)
    (fun n hn => by have := of_decide_eq_true (h n hn); omega) (by norm_num) a

theorem Ez_bd (a : ℕ) : -2 ^ 24 ≤ Ez a ∧ Ez a ≤ 2 ^ 24 := by
  have h := (and3_t tabOk_true).2.2
  rw [List.all_eq_true] at h
  exact getD_all_sub24 (p := fun z => -2 ^ 24 ≤ z ∧ z ≤ 2 ^ 24)
    (fun n hn => by have := of_decide_eq_true (h n hn); omega) (by norm_num) a

theorem AD_le (a : ℕ) (ha : a < 2048) : Az a ≤ Dz a := by
  have := (O_bound a ha).2.1
  rw [At_eq, Dt_eq, div_le_div_iff_of_pos_right (by norm_num)] at this
  exact_mod_cast this

theorem ED_le (a : ℕ) (ha : a < 2048) : Ez a ≤ Dz a := by
  have := (O_bound a ha).2.2
  rw [Et_eq, Dt_eq, div_le_div_iff_of_pos_right (by norm_num)] at this
  exact_mod_cast this

/-! ## Coordinates, block sums and pattern codes -/

abbrev Co (q d s : ℕ) := (Fin q × Fin d) ⊕ Fin s

variable {P : ℕ} [NeZero P]

/-- Sum of an integer sub-arc table over a block of phases (`M = 2048`). -/
def bsum {d : ℕ} (f : ℕ → ℤ) (x : Fin d → ZMod P) : ℤ := ∑ i, f (arc 2048 (x i))

def Cc (d : ℕ) : ℕ := 2 ^ 26 * d + 1
def off (d : ℕ) : ℤ := 2 ^ 25 * d

def enc (d : ℕ) (z : ℤ) : Fin (Cc d) := ⟨(z + off d).toNat % Cc d, Nat.mod_lt _ (by unfold Cc; omega)⟩
def dec (d : ℕ) (c : Fin (Cc d)) : ℤ := c.val - off d

theorem dec_enc {d : ℕ} {z : ℤ} (h1 : -(2 ^ 25 * d : ℤ) ≤ z) (h2 : z ≤ 2 ^ 25 * d) : dec d (enc d z) = z := by
  unfold dec enc off Cc
  simp only
  have hz : 0 ≤ z + 2 ^ 25 * d := by linarith
  have hlt : (z + 2 ^ 25 * d).toNat < 2 ^ 26 * d + 1 := by omega
  rw [Nat.mod_eq_of_lt hlt]
  omega

theorem bsum_bd {d : ℕ} (f : ℕ → ℤ) (hf : ∀ a, -2 ^ 24 ≤ f a ∧ f a ≤ 2 ^ 24) (x : Fin d → ZMod P) :
    -(2 ^ 25 * d : ℤ) ≤ bsum f x ∧ bsum f x ≤ 2 ^ 25 * d := by
  unfold bsum
  constructor
  · have : ∑ _i : Fin d, (-2 ^ 24 : ℤ) ≤ ∑ i, f (arc 2048 (x i)) := sum_le_sum fun i _ => (hf _).1
    simp at this; push_cast at this ⊢; nlinarith
  · have : ∑ i, f (arc 2048 (x i)) ≤ ∑ _i : Fin d, (2 ^ 24 : ℤ) := sum_le_sum fun i _ => (hf _).2
    simp at this; push_cast at this ⊢; nlinarith

abbrev Pat (q d : ℕ) := Fin q → Fin (Cc d) × Fin (Cc d) × Fin (Cc d)

/-- The block of phases `j`. -/
def blk {q d s : ℕ} (x : Co q d s → ZMod P) (j : Fin q) : Fin d → ZMod P := fun i => x (.inl (j, i))

/-- The pattern code of phases `x`. -/
def patOf {q d s : ℕ} (x : Co q d s → ZMod P) : Pat q d := fun j =>
  (enc d (bsum Dz (blk x j)), enc d (bsum Az (blk x j)), enc d (bsum Ez (blk x j)))

/-! ## Per-pattern parameters -/

section Params

variable {q d : ℕ} (s : ℕ)

def SD (pt : Pat q d) (j : Fin q) : ℤ := dec d (pt j).1
def SA (pt : Pat q d) (j : Fin q) : ℤ := dec d (pt j).2.1
def SE (pt : Pat q d) (j : Fin q) : ℤ := dec d (pt j).2.2

def TD (pt : Pat q d) : ℤ := ∑ j, SD pt j
def TA (pt : Pat q d) : ℤ := ∑ j, SA pt j
def TE (pt : Pat q d) : ℤ := ∑ j, SE pt j

/-- Number of coordinates. -/
def nn : ℕ := q * d + s

/-- `W n 2^20 = 2 TD - TA - TE`, `U n 2^20 = TA + TE - TD`. -/
def Wz (pt : Pat q d) : ℤ := 2 * TD pt - TA pt - TE pt
def Uz (pt : Pat q d) : ℤ := TA pt + TE pt - TD pt

/-- The label probability. -/
def αq (pt : Pat q d) : ℚ :=
  if (Wz pt : ℚ) ≤ Γq * 2 ^ 20 * nn (q := q) (d := d) s then 1 else Γq * 2 ^ 20 * nn (q := q) (d := d) s / Wz pt

def eB (pt : Pat q d) : ℕ := ⌈(ηq - τq) * nn (q := q) (d := d) s + αq s pt * (TD pt - TA pt) / 2 ^ 20⌉.toNat
def Bz (pt : Pat q d) : ℕ := 2 ^ eB s pt

def eR (pt : Pat q d) (j : Fin q) : ℕ := min (⌈αq s pt * SD pt j / 2 ^ 20 + 2 * εq * d⌉.toNat) (2 * d)
def Rz (pt : Pat q d) (j : Fin q) : ℕ := 2 ^ eR s pt j

def hiT (pt : Pat q d) (j : Fin q) : ℚ := αq s pt * SA pt j / 2 ^ 20 - εq * d
def loT (pt : Pat q d) (j : Fin q) : ℚ := αq s pt * SE pt j / 2 ^ 20 - εq * d

/-- Patterns that can occur. -/
def Valid (pt : Pat q d) : Prop :=
  ∀ j, SA pt j ≤ SD pt j ∧ SE pt j ≤ SD pt j ∧ 0 ≤ SD pt j ∧ SD pt j ≤ 2 ^ 20 * d

end Params

/-- The number of high digits. -/
def Hc (P B : ℕ) : ℕ := (P + B - 1) / B

/-! ## Labels and passes -/

def Rmax (d : ℕ) : ℕ := 2 ^ (2 * d)

/-- Label index: pattern, table, block, coordinate. -/
abbrev LI (q d : ℕ) := Pat q d × Fin (Rmax d) × Fin q × Fin d

/-- The label law of one coordinate. -/
noncomputable def lawOf (α : ℝ) : Option (ZMod P) → ℝ
  | none => 1 - α
  | some _ => α / P

noncomputable def labLaw {q d : ℕ} (s : ℕ) : LI q d → Option (ZMod P) → ℝ :=
  fun l => lawOf (P := P) (αq s l.1)

section Pass

variable {q d s : ℕ}

/-- Block `j` of table `r` of pattern `pt` passes the high test at digit `h`. -/
def hiPass (b φ : Co q d s → ZMod P) (ω : LI q d → Option (ZMod P)) (pt : Pat q d) (j : Fin q)
    (r : Fin (Rmax d)) (h : ℕ) : Prop :=
  ((hiT s pt j : ℚ) : ℝ) ≤ ∑ i : Fin d,
    hiS (fun i => φ (.inl (j, i)) + ((h * Bz s pt : ℕ) : ZMod P) * b (.inl (j, i))) i (ω (pt, r, j, i))

/-- Block `j` of table `r` of pattern `pt` passes the low test at digit `ℓ`. -/
def loPass (b : Co q d s → ZMod P) (ω : LI q d → Option (ZMod P)) (pt : Pat q d) (j : Fin q)
    (r : Fin (Rmax d)) (l : ℕ) : Prop :=
  ((loT s pt j : ℚ) : ℝ) ≤ ∑ i : Fin d, loS (fun i => -((l : ℕ) : ZMod P) * b (.inl (j, i))) i (ω (pt, r, j, i))

open Classical in
noncomputable def cntHi (b φ : Co q d s → ZMod P) (ω : LI q d → Option (ZMod P)) (pt : Pat q d) (j : Fin q)
    (h : ℕ) : ℕ :=
  (univ.filter fun r : Fin (Rmax d) => r.val < Rz s pt j ∧ hiPass b φ ω pt j r h).card

open Classical in
noncomputable def cntLo (b : Co q d s → ZMod P) (ω : LI q d → Option (ZMod P)) (pt : Pat q d) (j : Fin q)
    (l : ℕ) : ℕ :=
  (univ.filter fun r : Fin (Rmax d) => r.val < Rz s pt j ∧ loPass b ω pt j r l).card

open Classical in
noncomputable def cntM (b φ : Co q d s → ZMod P) (ω : LI q d → Option (ZMod P)) (pt : Pat q d) (j : Fin q)
    (h l : ℕ) : ℕ :=
  (univ.filter fun r : Fin (Rmax d) => r.val < Rz s pt j ∧ hiPass b φ ω pt j r h ∧ loPass b ω pt j r l).card

/-- Multiplicity of the digit pair `(h, ℓ)`: the number of whole tables in which both pass. -/
noncomputable def mu (b φ : Co q d s → ZMod P) (ω : LI q d → Option (ZMod P)) (pt : Pat q d) (h l : ℕ) : ℕ :=
  ∏ j, cntM b φ ω pt j h l

/-- Numbers of high entries, low entries and matches. -/
noncomputable def nHi (b φ : Co q d s → ZMod P) (ω : LI q d → Option (ZMod P)) (pt : Pat q d) : ℕ :=
  ∑ h ∈ range (Hc P (Bz s pt)), ∏ j, cntHi b φ ω pt j h

noncomputable def nLo (b : Co q d s → ZMod P) (ω : LI q d → Option (ZMod P)) (pt : Pat q d) : ℕ :=
  ∑ l ∈ range (Bz s pt), ∏ j, cntLo b ω pt j l

noncomputable def nM (b φ : Co q d s → ZMod P) (ω : LI q d → Option (ZMod P)) (pt : Pat q d) : ℕ :=
  ∑ h ∈ range (Hc P (Bz s pt)), ∑ l ∈ range (Bz s pt), mu b φ ω pt h l

/-- The phases at frequency `k`. -/
def xk (b φ : Co q d s → ZMod P) (k : ZMod P) : Co q d s → ZMod P := fun i => φ i + k * b i

/-- `k` is covered in its own pattern. -/
def Cov (b φ : Co q d s → ZMod P) (ω : LI q d → Option (ZMod P)) (k : ZMod P) : Prop :=
  mu b φ ω (patOf (xk b φ k)) (k.val / Bz s (patOf (xk b φ k))) (k.val % Bz s (patOf (xk b φ k))) ≠ 0

end Pass

end SS.Fast.Checksum

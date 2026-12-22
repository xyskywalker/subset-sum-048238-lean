import Submission.Fast.Filter.Basic

/-!
# Arcs of the finite circle

`arc y = ⌊y·M/P⌋ ∈ [0, M)`. The arc of a sum is the sum of the arcs or one more (mod `M`), and every arc
holds between `P/M - 1` and `P/M + 1` residues.
-/

open Finset

namespace SS.Fast.Filter

variable {P : ℕ} [NeZero P] (M : ℕ)

def arc (y : ZMod P) : ℕ := y.val * M / P

theorem P_pos : 0 < P := Nat.pos_of_ne_zero (NeZero.ne P)

theorem arc_lt (hM : 0 < M) (y : ZMod P) : arc M y < M := by
  unfold arc
  rw [Nat.div_lt_iff_lt_mul P_pos]
  have := ZMod.val_lt y
  exact Nat.mul_lt_mul_of_lt_of_le this (le_refl M) hM |>.trans_eq (Nat.mul_comm _ _)

/-- Bounds on `v*M/P` for a sum `v = x + w`. -/
theorem div_add_bounds (x w : ℕ) :
    x * M / P + w * M / P ≤ (x + w) * M / P ∧ (x + w) * M / P ≤ x * M / P + w * M / P + 1 := by
  have hP := (P_pos (P := P))
  have h1 := Nat.div_mul_le_self (x * M) P
  have h2 := Nat.div_mul_le_self (w * M) P
  have h3 := Nat.lt_mul_div_succ (x * M) hP
  have h4 := Nat.lt_mul_div_succ (w * M) hP
  set a := x * M / P; set b := w * M / P
  constructor
  · rw [Nat.le_div_iff_mul_le hP, Nat.add_mul, Nat.add_mul]; omega
  · have : (x + w) * M / P < a + b + 2 := by
      rw [Nat.div_lt_iff_lt_mul hP, Nat.add_mul]
      have e1 : P * (a + 1) = a * P + P := by ring
      have e2 : P * (b + 1) = b * P + P := by ring
      have e3 : (a + b + 2) * P = a * P + b * P + P + P := by ring
      omega
    omega

theorem nat_arc_add (hM : 0 < M) (X W : ℕ) (hX : X < P) (hW : W < P) :
    (X + W) % P * M / P = (X * M / P + W * M / P) % M ∨
      (X + W) % P * M / P = (X * M / P + W * M / P + 1) % M := by
  have hP := (P_pos (P := P))
  have hlt : (X + W) % P * M / P < M := by
    rw [Nat.div_lt_iff_lt_mul hP]
    have := Nat.mod_lt (X + W) hP
    calc (X + W) % P * M < P * M := Nat.mul_lt_mul_of_pos_right this hM
      _ = M * P := Nat.mul_comm _ _
  obtain ⟨b1, b2⟩ := div_add_bounds (P := P) M X W
  by_cases hv : X + W < P
  · rw [Nat.mod_eq_of_lt hv] at hlt ⊢
    rcases Nat.eq_or_lt_of_le b1 with h | h
    · left; rw [← h] at hlt ⊢; rw [Nat.mod_eq_of_lt hlt]
    · right; have e : (X + W) * M / P = X * M / P + W * M / P + 1 := by omega
      rw [e] at hlt ⊢; rw [Nat.mod_eq_of_lt hlt]
  · push_neg at hv
    obtain ⟨V, hV⟩ : ∃ V, X + W = V + P := ⟨X + W - P, by omega⟩
    have hmod : (X + W) % P = V := by
      rw [hV, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [hmod] at hlt ⊢
    have e : (X + W) * M / P = V * M / P + M := by
      rw [hV, Nat.add_mul, Nat.mul_comm P M, Nat.add_mul_div_right _ _ hP]
    rw [e] at b1 b2
    rcases Nat.eq_or_lt_of_le b1 with h | h
    · left; rw [h, Nat.add_mod_right, Nat.mod_eq_of_lt hlt]
    · right
      have e2 : V * M / P + M = X * M / P + W * M / P + 1 := by omega
      rw [← e2, Nat.add_mod_right, Nat.mod_eq_of_lt hlt]

theorem arc_add (hM : 0 < M) (x w : ZMod P) :
    arc M (x + w) = (arc M x + arc M w) % M ∨ arc M (x + w) = (arc M x + arc M w + 1) % M := by
  unfold arc; rw [ZMod.val_add]
  exact nat_arc_add M hM _ _ (ZMod.val_lt x) (ZMod.val_lt w)

/-- Number of residues in arc `b`. -/
def cnt (b : ℕ) : ℕ := (univ.filter fun y : ZMod P => arc M y = b).card

theorem cnt_eq (b : ℕ) : cnt (P := P) M b = ((range P).filter fun v => v * M / P = b).card := by
  unfold cnt arc
  refine card_bij (fun y _ => y.val) ?_ ?_ ?_
  · intro y hy; simp only [mem_filter, mem_univ, true_and] at hy
    simp only [mem_filter, mem_range]; exact ⟨ZMod.val_lt y, hy⟩
  · intro a _ b _ h; exact ZMod.val_injective P h
  · intro v hv; simp only [mem_filter, mem_range] at hv
    refine ⟨(v : ZMod P), ?_, ?_⟩
    · simp only [mem_filter, mem_univ, true_and]; rw [ZMod.val_natCast, Nat.mod_eq_of_lt hv.1]; exact hv.2
    · rw [ZMod.val_natCast, Nat.mod_eq_of_lt hv.1]

theorem filter_arc_eq (hM : 0 < M) (b : ℕ) (hb : b < M) :
    ((range P).filter fun v => v * M / P = b) =
      Ico ((b * P + M - 1) / M) (((b + 1) * P + M - 1) / M) := by
  have hP := (P_pos (P := P))
  ext v
  simp only [mem_filter, mem_range, mem_Ico]
  have k1 : v * M / P = b ↔ b * P ≤ v * M ∧ v * M < (b + 1) * P := by
    constructor
    · rintro rfl
      refine ⟨Nat.div_mul_le_self _ _, ?_⟩
      have := Nat.lt_mul_div_succ (v * M) hP
      calc v * M < P * (v * M / P + 1) := this
        _ = (v * M / P + 1) * P := Nat.mul_comm _ _
    · rintro ⟨h1, h2⟩
      apply le_antisymm
      · have := (Nat.div_lt_iff_lt_mul hP).mpr h2; omega
      · exact (Nat.le_div_iff_mul_le hP).mpr h1
  have k2 : (b * P + M - 1) / M ≤ v ↔ b * P ≤ v * M := by
    rw [Nat.div_le_iff_le_mul_add_pred hM, Nat.mul_comm M v]
    generalize b * P = B; generalize v * M = VM; omega
  have k3 : v < ((b + 1) * P + M - 1) / M ↔ v * M < (b + 1) * P := by
    rw [← not_le, Nat.div_le_iff_le_mul_add_pred hM, Nat.mul_comm M v]
    generalize (b + 1) * P = B; generalize v * M = VM; omega
  rw [k1, k2, k3]
  constructor
  · rintro ⟨_, h1, h2⟩; exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩
    refine ⟨?_, h1, h2⟩
    have : (b + 1) * P ≤ M * P := Nat.mul_le_mul_right _ hb
    have : v * M < M * P := lt_of_lt_of_le h2 this
    rw [Nat.mul_comm M P] at this
    exact Nat.lt_of_mul_lt_mul_right this

theorem cnt_bounds (hM : 0 < M) (b : ℕ) (hb : b < M) :
    P ≤ cnt (P := P) M b * M + M ∧ cnt (P := P) M b * M ≤ P + M := by
  rw [cnt_eq, filter_arc_eq M hM b hb, Nat.card_Ico]
  have l1 := Nat.div_mul_le_self (b * P + M - 1) M
  have l2 := Nat.lt_mul_div_succ (b * P + M - 1) hM
  have h1 := Nat.div_mul_le_self ((b + 1) * P + M - 1) M
  have h2 := Nat.lt_mul_div_succ ((b + 1) * P + M - 1) hM
  have hlohi : (b * P + M - 1) / M ≤ ((b + 1) * P + M - 1) / M :=
    Nat.div_le_div_right (by rw [Nat.add_mul]; omega)
  rw [Nat.mul_add, Nat.mul_one] at l2 h2
  rw [Nat.sub_mul]
  generalize (b * P + M - 1) / M = lo at *
  generalize ((b + 1) * P + M - 1) / M = hi at *
  rw [Nat.add_mul, Nat.one_mul] at h1 h2
  rw [Nat.mul_comm M lo] at l2; rw [Nat.mul_comm M hi] at h2
  have : lo * M ≤ hi * M := Nat.mul_le_mul_right _ hlohi
  generalize b * P = B at *; generalize lo * M = L at *; generalize hi * M = H at *
  constructor <;> omega

end SS.Fast.Filter

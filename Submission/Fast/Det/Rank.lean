import Submission.Fast.Checksum.Total
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Ranking matches

A finite type with an injective key `κ : α → ℕ` is ranked by `rk a = #{b | κ b < κ a}`; `rankEquiv` is the
resulting bijection with `Fin (card α)`. For the matches of a pattern the key is
`ordM (r, h, ℓ) = (h R^q + code r) B + ℓ`, so the rank is the number of matches that come before in the order
(high digit, whole table, low digit) — the order in which the machine lists them.
-/

open Finset SS.Fast.Checksum

namespace SS.Fast.Det

section
variable {α : Type*} [Fintype α] (κ : α → ℕ) (hκ : Function.Injective κ)

open Classical in
/-- The rank of `a`: the number of elements with a smaller key. -/
noncomputable def rk (a : α) : ℕ := (univ.filter fun b => κ b < κ a).card

include hκ in
theorem rk_lt (a : α) : rk κ a < Fintype.card α := by
  unfold rk
  apply Finset.card_lt_card
  refine ⟨filter_subset _ _, fun h => ?_⟩
  have := h (mem_univ a)
  simp at this

include hκ in
theorem rk_inj : Function.Injective (rk κ) := by
  classical
  intro a b hab
  by_contra hne
  have hk : κ a ≠ κ b := fun h => hne (hκ h)
  rcases lt_or_gt_of_ne hk with h | h
  · have : rk κ a < rk κ b := by
      unfold rk
      apply Finset.card_lt_card
      refine ⟨fun x hx => ?_, fun hsub => ?_⟩
      · simp only [mem_filter, mem_univ, true_and] at hx ⊢; omega
      · have := hsub (by simp [h] : a ∈ univ.filter fun x => κ x < κ b)
        simp at this
    omega
  · have : rk κ b < rk κ a := by
      unfold rk
      apply Finset.card_lt_card
      refine ⟨fun x hx => ?_, fun hsub => ?_⟩
      · simp only [mem_filter, mem_univ, true_and] at hx ⊢; omega
      · have := hsub (by simp [h] : b ∈ univ.filter fun x => κ x < κ a)
        simp at this
    omega

/-- Ranking as a bijection. -/
noncomputable def rankEquiv : α ≃ Fin (Fintype.card α) :=
  Equiv.ofBijective (fun a => ⟨rk κ a, rk_lt κ hκ a⟩) (by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨fun a b h => rk_inj κ hκ (by simpa using h), by simp⟩)

theorem rankEquiv_val (a : α) : (rankEquiv κ hκ a).val = rk κ a := rfl

end

/-! ## The key of a match -/

variable {P : ℕ} [NeZero P] {q d s : ℕ}

/-- The code of a whole table: `Σ_j r_j R^j`. -/
def rcode (r : Fin q → Fin (Rmax d)) : ℕ := (finFunctionFinEquiv r : ℕ)

theorem rcode_lt (r : Fin q → Fin (Rmax d)) : rcode r < Rmax d ^ q := (finFunctionFinEquiv r).2

theorem rcode_inj : Function.Injective (rcode (q := q) (d := d)) := by
  intro a b h; exact finFunctionFinEquiv.injective (Fin.ext h)

theorem rcode_eq (r : Fin q → Fin (Rmax d)) : rcode r = ∑ j, (r j : ℕ) * Rmax d ^ (j : ℕ) := by
  unfold rcode; rw [finFunctionFinEquiv_apply]

/-- The key of a candidate match. -/
def ordM (pt : Pat q d) (m : MC (P := P) (s := s) pt) : ℕ :=
  (m.2.1.val * Rmax d ^ q + rcode m.1) * Bz s pt + m.2.2.val

theorem ordM_inj (pt : Pat q d) : Function.Injective (ordM (P := P) (s := s) pt) := by
  intro a b h
  have hB := Bz_pos (s := s) pt
  have hR : ∀ r : Fin q → Fin (Rmax d), rcode r < Rmax d ^ q := rcode_lt
  unfold ordM at h
  have h1 := a.2.2.isLt
  have h2 := b.2.2.isLt
  have hl : a.2.2.val = b.2.2.val := by
    have := congrArg (· % Bz s pt) h
    rwa [Nat.add_comm _ a.2.2.val, Nat.add_comm _ b.2.2.val, Nat.add_mul_mod_self_right,
      Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at this
  have hk : a.2.1.val * Rmax d ^ q + rcode a.1 = b.2.1.val * Rmax d ^ q + rcode b.1 := by
    have := congrArg (· / Bz s pt) h
    rwa [Nat.add_comm _ a.2.2.val, Nat.add_comm _ b.2.2.val, Nat.add_mul_div_right _ _ hB,
      Nat.add_mul_div_right _ _ hB, Nat.div_eq_of_lt h1, Nat.div_eq_of_lt h2, zero_add, zero_add] at this
  have hRpos : 0 < Rmax d ^ q := by unfold Rmax; positivity
  have hr : rcode a.1 = rcode b.1 := by
    have := congrArg (· % Rmax d ^ q) hk
    rwa [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.add_comm (b.2.1.val * _),
      Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (hR _), Nat.mod_eq_of_lt (hR _)] at this
  have hh : a.2.1.val = b.2.1.val := by
    rw [hr] at hk
    have := Nat.add_right_cancel hk
    exact Nat.eq_of_mul_eq_mul_right hRpos this
  obtain ⟨ar, ah, al⟩ := a
  obtain ⟨br, bh, bl⟩ := b
  simp only at hl hh hr
  rw [rcode_inj hr, Fin.ext hh, Fin.ext hl]

/-- The enumeration of the matches of a pattern used by the machine. -/
noncomputable def enM (b φ : Co q d s → ZMod P) (ω : LI q d → Option (ZMod P)) (pt : Pat q d) :
    Mt b φ ω pt ≃ Fin (Mc b φ ω pt) := by
  classical
  exact rankEquiv (fun m : Mt b φ ω pt => ordM pt m.1) (fun a b h => Subtype.ext (ordM_inj pt h))

end SS.Fast.Det

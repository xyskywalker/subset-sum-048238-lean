import Submission.Fast.Prob.Subset

/-!
# Uniform subsets, uniform levels, and moving index sets to `Fin n`

* `flipSub n`: one bit per index of `range n`; its law is the uniform average over `(range n).powerset`.
* `E_unifCapped_ge`: lower bound for the capped uniform sampler on `[0, m)` with `m ≤ 2^L ≤ 2m`.
* `toFin n`: a set of naturals below `n` as a set of `Fin n`; averages over powersets / `m`-subsets of
  `range n` and of `Fin n` agree.
-/

open Finset SS.Prob SS.Prob.Prog

namespace SS.Fast

variable {w : ℕ}

/-- A uniform subset of `range n`, one random bit per index. -/
def flipSub : ℕ → Prog (BitVec w) (Finset ℕ)
  | 0 => ret ∅
  | i + 1 => Prog.bind (lowBits 1) fun b => Prog.bind (flipSub i) fun S => ret (if b = 1 then insert i S else S)

theorem E_flipSub (hw : 1 ≤ w) : ∀ (n : ℕ) (g : Finset ℕ → ℝ),
    E (flipSub (w := w) n) g = avg (range n).powerset g := by
  intro n
  induction n with
  | zero => intro g; simp [flipSub, avg]
  | succ n ih =>
    intro g
    simp only [flipSub, E_bind]
    rw [E_lowBits 1 hw]
    simp only [E_ret]
    rw [range_add_one, powerset_insert]
    have hn : n ∉ range n := by simp
    have hdisj : Disjoint (range n).powerset ((range n).powerset.image (insert n)) := by
      rw [disjoint_left]; intro S hS hS'
      rw [mem_image] at hS'
      obtain ⟨T, _, rfl⟩ := hS'
      rw [mem_powerset] at hS
      exact hn (hS (mem_insert_self _ _))
    have hinj : Set.InjOn (insert n) ((range n).powerset : Set (Finset ℕ)) := by
      intro S hS T hT h
      have hS' : n ∉ S := fun hm => hn (mem_powerset.mp hS hm)
      have hT' : n ∉ T := fun hm => hn (mem_powerset.mp hT hm)
      rw [← erase_insert hS', ← erase_insert hT', h]
    unfold avg
    rw [sum_union hdisj, card_union_of_disjoint hdisj, card_image_of_injOn hinj, sum_image hinj, card_powerset]
    simp only [sum_range_succ, sum_range_zero, show (2 : ℕ) ^ 1 = 2 by norm_num]
    rw [ih, ih]
    unfold avg
    simp only [card_powerset, card_range]
    simp
    push_cast
    ring

/-- Lower bound for the capped sampler. -/
theorem E_unifCapped_ge (m L : ℕ) (hm : 0 < m) (hmL : m ≤ 2 ^ L) (hL2 : 2 ^ L ≤ 2 * m) (hL : L ≤ w)
    (g : Option ℕ → ℝ) (hg : ∀ o, 0 ≤ g o) (K : ℕ) :
    (1 - (1 / 2 : ℝ) ^ K) * avg (range m) (fun i => g (some i)) ≤ E (unifCapped (w := w) m L K) g := by
  rw [E_unifCapped m L hm hmL hL g K]
  have hq : ((2 ^ L - m : ℝ) / 2 ^ L) ^ K ≤ (1 / 2) ^ K := by
    apply pow_le_pow_left₀
    · apply div_nonneg _ (by positivity)
      have : (m : ℝ) ≤ 2 ^ L := by exact_mod_cast hmL
      linarith
    · rw [div_le_iff₀ (by positivity)]
      have : (2 : ℝ) ^ L ≤ 2 * m := by exact_mod_cast hL2
      linarith
  have hq0 : 0 ≤ ((2 ^ L - m : ℝ) / 2 ^ L) ^ K := by
    apply pow_nonneg; apply div_nonneg _ (by positivity)
    have : (m : ℝ) ≤ 2 ^ L := by exact_mod_cast hmL
    linarith
  have hA : 0 ≤ avg (range m) (fun i => g (some i)) := by
    unfold avg; exact div_nonneg (sum_nonneg fun _ _ => hg _) (Nat.cast_nonneg _)
  have hn := hg none
  unfold avg at hA ⊢
  rw [card_range] at hA ⊢
  have h1 := mul_le_mul_of_nonneg_right hq hA
  have h2 := mul_nonneg hq0 hn
  simp only at hA h1 ⊢
  linarith

/-- A set of naturals as a set of `Fin n`. -/
def toFin (n : ℕ) (S : Finset ℕ) : Finset (Fin n) := univ.filter fun i => i.val ∈ S

theorem toFin_injOn (n : ℕ) : Set.InjOn (toFin n) {S | S ⊆ range n} := by
  intro S hS T hT h
  ext x
  constructor
  · intro hx
    have hxn : x < n := mem_range.mp (hS hx)
    have : (⟨x, hxn⟩ : Fin n) ∈ toFin n S := by simp [toFin, hx]
    rw [h] at this; simpa [toFin] using this
  · intro hx
    have hxn : x < n := mem_range.mp (hT hx)
    have : (⟨x, hxn⟩ : Fin n) ∈ toFin n T := by simp [toFin, hx]
    rw [← h] at this; simpa [toFin] using this

theorem card_toFin (n : ℕ) (S : Finset ℕ) (hS : S ⊆ range n) : (toFin n S).card = S.card := by
  have : toFin n S = S.attach.image (fun x => (⟨x.1, mem_range.mp (hS x.2)⟩ : Fin n)) := by
    ext i; simp only [toFin, mem_filter, mem_univ, true_and, mem_image, mem_attach]
    constructor
    · intro h; exact ⟨⟨i.val, h⟩, rfl⟩
    · rintro ⟨x, _, rfl⟩; exact x.2
  rw [this, card_image_of_injective _ (fun a b h => by
    apply Subtype.ext; simpa using congrArg Fin.val h), card_attach]

theorem image_toFin_powerset (n : ℕ) : (range n).powerset.image (toFin n) = (univ : Finset (Fin n)).powerset := by
  ext T
  simp only [mem_image, mem_powerset, subset_univ, iff_true]
  refine ⟨T.image Fin.val, fun x hx => ?_, ?_⟩
  · obtain ⟨i, _, rfl⟩ := mem_image.mp hx; exact mem_range.mpr i.2
  · ext i; simp [toFin, Fin.val_injective.eq_iff]

theorem image_toFin_powersetCard (n m : ℕ) :
    ((range n).powersetCard m).image (toFin n) = (univ : Finset (Fin n)).powersetCard m := by
  ext T
  simp only [mem_image, mem_powersetCard, subset_univ, true_and]
  constructor
  · rintro ⟨S, ⟨hS, hc⟩, rfl⟩; rw [card_toFin n S hS, hc]
  · intro hT
    refine ⟨T.image Fin.val, ⟨fun x hx => ?_, ?_⟩, ?_⟩
    · obtain ⟨i, _, rfl⟩ := mem_image.mp hx; exact mem_range.mpr i.2
    · rw [card_image_of_injective _ Fin.val_injective, hT]
    · ext i; simp [toFin, Fin.val_injective.eq_iff]

theorem avg_toFin (n : ℕ) (s : Finset (Finset ℕ)) (hs : ∀ S ∈ s, S ⊆ range n) (g : Finset (Fin n) → ℝ) :
    avg s (fun S => g (toFin n S)) = avg (s.image (toFin n)) g := by
  have hinj : Set.InjOn (toFin n) (s : Set (Finset ℕ)) := fun S hS T hT h => toFin_injOn n (hs S hS) (hs T hT) h
  unfold avg
  rw [sum_image hinj, card_image_of_injOn hinj]

theorem avg_toFin_powerset (n : ℕ) (g : Finset (Fin n) → ℝ) :
    avg (range n).powerset (fun S => g (toFin n S)) = avg (univ : Finset (Fin n)).powerset g := by
  rw [avg_toFin n _ (fun S hS => mem_powerset.mp hS), image_toFin_powerset]

theorem avg_toFin_powersetCard (n m : ℕ) (g : Finset (Fin n) → ℝ) :
    avg ((range n).powersetCard m) (fun S => g (toFin n S)) = avg ((univ : Finset (Fin n)).powersetCard m) g := by
  rw [avg_toFin n _ (fun S hS => (mem_powersetCard.mp hS).1), image_toFin_powersetCard]

end SS.Fast

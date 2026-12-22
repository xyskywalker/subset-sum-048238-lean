import Submission.Fast.Prob.Sample
import Submission.Fast.Restriction

/-!
# Drawing a uniform `m`-subset

`pickSub G m K` draws, `m` times, a uniform index `d` into the sorted list of the remaining elements of `G`
(capped rejection, `K` tries, `L = clog₂ |G|` bits), and moves that element to the output.
`E_pickSub_ge`: for a nonnegative test function, its expectation is at least `(1 - 2^{-K})^m` times the
uniform average over `m`-subsets of `G`.
-/

open Finset SS.Prob SS.Prob.Prog

namespace SS.Fast

variable {w : ℕ}

/-- The elements of `G` in increasing order. -/
def elems (G : Finset ℕ) : List ℕ := (List.range (G.sup id + 1)).filter fun x => decide (x ∈ G)

theorem mem_elems (G : Finset ℕ) (x : ℕ) : x ∈ elems G ↔ x ∈ G := by
  unfold elems
  simp only [List.mem_filter, List.mem_range, decide_eq_true_eq]
  constructor
  · exact fun h => h.2
  · intro h; exact ⟨Nat.lt_succ_of_le (le_sup (f := id) h), h⟩

theorem elems_nodup (G : Finset ℕ) : (elems G).Nodup := List.Nodup.filter _ List.nodup_range

theorem elems_toFinset (G : Finset ℕ) : (elems G).toFinset = G := by
  ext x; rw [List.mem_toFinset, mem_elems]

theorem length_elems (G : Finset ℕ) : (elems G).length = G.card := by
  rw [← List.toFinset_card_of_nodup (elems_nodup G), elems_toFinset]

/-- The `d`-th element of `G` in increasing order. -/
def nth (G : Finset ℕ) (d : ℕ) : ℕ := (elems G).getD d 0

/-- Bits for a uniform index below `c`: `c ≤ 2^L ≤ 2c` when `c ≥ 1`. -/
def bitsFor (c : ℕ) : ℕ := (c - 1).log2 + 1

theorem bitsFor_le (c : ℕ) : c ≤ 2 ^ bitsFor c := by
  unfold bitsFor
  have := Nat.lt_log2_self (n := c - 1)
  omega

theorem bitsFor_ge (c : ℕ) (hc : 1 ≤ c) : 2 ^ bitsFor c ≤ 2 * c := by
  unfold bitsFor
  by_cases h : c = 1
  · subst h; simp
  · have := Nat.log2_self_le (n := c - 1) (by omega)
    rw [pow_succ]; omega

def pickSub : Finset ℕ → ℕ → ℕ → Prog (BitVec w) (Option (Finset ℕ))
  | _, 0, _ => ret (some ∅)
  | G, m + 1, K => Prog.bind (unifCapped G.card (bitsFor G.card) K) fun o =>
      match o with
      | none => ret none
      | some d => Prog.bind (pickSub (G.erase (nth G d)) m K) fun r => ret (r.map (insert (nth G d)))

theorem sum_range_getD (l : List ℕ) (f : ℕ → ℝ) : ∑ d ∈ range l.length, f (l.getD d 0) = (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.length_cons, sum_range_succ']
    simp only [List.getD_cons_succ, List.getD_cons_zero, List.map_cons, List.sum_cons]
    rw [ih]; ring

theorem sum_nth (G : Finset ℕ) (f : ℕ → ℝ) : ∑ d ∈ range G.card, f (nth G d) = ∑ x ∈ G, f x := by
  unfold nth
  rw [← length_elems, sum_range_getD, ← List.sum_toFinset _ (elems_nodup G), elems_toFinset]

/-- Double counting `(x, T)` with `x ∉ T` against `(m+1)`-sets. -/
theorem sum_insert_count (G : Finset ℕ) (m : ℕ) (g : Finset ℕ → ℝ) :
    ∑ x ∈ G, ∑ T ∈ (G.erase x).powersetCard m, g (insert x T) =
      (m + 1) * ∑ S ∈ G.powersetCard (m + 1), g S := by
  rw [sum_sigma', mul_sum]
  rw [show ∑ S ∈ G.powersetCard (m + 1), ((m : ℝ) + 1) * g S = ∑ S ∈ G.powersetCard (m + 1), ∑ x ∈ S, g S by
    refine sum_congr rfl fun S hS => ?_
    rw [sum_const, (mem_powersetCard.mp hS).2, nsmul_eq_mul]; push_cast; ring]
  rw [sum_sigma']
  refine sum_nbij' (fun p => ⟨insert p.1 p.2, p.1⟩) (fun q => ⟨q.2, q.1.erase q.2⟩) ?_ ?_ ?_ ?_ ?_
  · intro p hp
    simp only [mem_coe, mem_sigma, mem_powersetCard, mem_erase] at hp ⊢
    obtain ⟨hx, hT, hc⟩ := hp
    have hxT : p.1 ∉ p.2 := fun h => (mem_erase.mp (hT h)).1 rfl
    refine ⟨⟨insert_subset hx (hT.trans (erase_subset _ _)), by rw [card_insert_of_notMem hxT, hc]⟩,
      mem_insert_self _ _⟩
  · intro q hq
    simp only [mem_coe, mem_sigma, mem_powersetCard] at hq ⊢
    obtain ⟨⟨hS, hc⟩, hx⟩ := hq
    exact ⟨hS hx, erase_subset_erase _ hS, by rw [card_erase_of_mem hx, hc]; rfl⟩
  · intro p hp
    simp only [mem_coe, mem_sigma, mem_powersetCard] at hp
    have hxT : p.1 ∉ p.2 := fun h => (mem_erase.mp (hp.2.1 h)).1 rfl
    simp [erase_insert hxT]
  · intro q hq
    simp only [mem_coe, mem_sigma, mem_powersetCard] at hq
    simp [insert_erase hq.2]
  · intro p _; rfl

theorem E_pickSub_ge (K N : ℕ) (hK : ∀ c, c ≤ N → bitsFor c ≤ w) :
    ∀ (m : ℕ) (G : Finset ℕ) (g : Option (Finset ℕ) → ℝ), (∀ o, 0 ≤ g o) → m ≤ G.card → G.card ≤ N →
      (1 - (1 / 2 : ℝ) ^ K) ^ m * avg (G.powersetCard m) (fun S => g (some S)) ≤ E (pickSub (w := w) G m K) g := by
  intro m
  induction m with
  | zero =>
    intro G g hg _ _
    simp [pickSub, avg]
  | succ m ih =>
    intro G g hg hm hN
    have hG : 0 < G.card := by omega
    set L := bitsFor G.card
    have hL : G.card ≤ 2 ^ L := bitsFor_le _
    have hL2 : 2 ^ L ≤ 2 * G.card := bitsFor_ge _ hG
    -- one step
    unfold pickSub
    rw [E_bind]
    set inner : Option ℕ → ℝ := fun o => E (match o with
      | none => ret none
      | some d => Prog.bind (pickSub (G.erase (nth G d)) m K) fun r => ret (r.map (insert (nth G d)))) g
    have hinner : ∀ o, 0 ≤ inner o := fun o => E_nonneg _ fun a => hg a
    have step := E_unifCapped_le (w := w) G.card L hG hL (hK _ hN) inner hinner K
    rw [E_unifCapped G.card L hG hL (hK _ hN) inner K]
    have hq : ((2 ^ L - G.card : ℝ) / 2 ^ L) ^ K ≤ (1 / 2) ^ K := by
      apply pow_le_pow_left₀
      · apply div_nonneg _ (by positivity)
        have : (G.card : ℝ) ≤ 2 ^ L := by exact_mod_cast hL
        linarith
      · rw [div_le_iff₀ (by positivity)]
        have : (2 : ℝ) ^ L ≤ 2 * G.card := by exact_mod_cast hL2
        linarith
    have hq0 : 0 ≤ ((2 ^ L - G.card : ℝ) / 2 ^ L) ^ K := by
      apply pow_nonneg; apply div_nonneg _ (by positivity)
      have : (G.card : ℝ) ≤ 2 ^ L := by exact_mod_cast hL
      linarith
    -- each successful index
    have hd : ∀ d ∈ range G.card, (1 - (1 / 2 : ℝ) ^ K) ^ m *
        avg ((G.erase (nth G d)).powersetCard m) (fun T => g (some (insert (nth G d) T))) ≤ inner (some d) := by
      intro d hd
      simp only [inner, E_bind, E_ret]
      have hmem : nth G d ∈ G := by
        have := sum_nth G (fun x => if x ∈ G then (0 : ℝ) else 1)
        by_contra hc
        have h1 : (1 : ℝ) ≤ ∑ d ∈ range G.card, (if nth G d ∈ G then (0 : ℝ) else 1) :=
          (le_of_eq (by simp [hc])).trans (single_le_sum (f := fun d => if nth G d ∈ G then (0 : ℝ) else 1)
            (fun i _ => by split_ifs <;> norm_num) hd)
        rw [this, sum_congr rfl fun x hx => if_pos hx, sum_const_zero] at h1
        linarith
      have := ih (G.erase (nth G d)) (fun r => g (r.map (insert (nth G d)))) (fun o => hg _)
        (by rw [card_erase_of_mem hmem]; omega) (by rw [card_erase_of_mem hmem]; omega)
      simpa using this
    have hS : (1 - (1 / 2 : ℝ) ^ K) ^ m * avg (G.powersetCard (m + 1)) (fun S => g (some S)) ≤
        (∑ i ∈ range G.card, inner (some i)) / G.card := by
      have e1 : avg (G.powersetCard (m + 1)) (fun S => g (some S)) =
          (∑ d ∈ range G.card, avg ((G.erase (nth G d)).powersetCard m)
            (fun T => g (some (insert (nth G d) T)))) / G.card := by
        rw [sum_nth G (fun x => avg ((G.erase x).powersetCard m) (fun T => g (some (insert x T))))]
        unfold avg
        have hc : ∀ x ∈ G, ((G.erase x).powersetCard m).card = (G.card - 1).choose m := by
          intro x hx; rw [card_powersetCard, card_erase_of_mem hx]
        have e2 : ∑ x ∈ G, (∑ T ∈ (G.erase x).powersetCard m, g (some (insert x T))) /
              (((G.erase x).powersetCard m).card : ℝ) =
            (∑ x ∈ G, ∑ T ∈ (G.erase x).powersetCard m, g (some (insert x T))) / ((G.card - 1).choose m : ℕ) := by
          rw [sum_div]; exact sum_congr rfl fun x hx => by rw [hc x hx]
        rw [e2, sum_insert_count G m (fun S => g (some S)), card_powersetCard]
        have hid := Nat.add_one_mul_choose_eq (G.card - 1) m
        rw [show G.card - 1 + 1 = G.card by omega] at hid
        have hidR : (G.card : ℝ) * ((G.card - 1).choose m : ℕ) = ((G.card.choose (m + 1) : ℕ) : ℝ) * (m + 1) := by
          exact_mod_cast hid
        have hcpos : (0 : ℝ) < ((G.card - 1).choose m : ℕ) := by exact_mod_cast Nat.choose_pos (by omega)
        have hGpos : (0 : ℝ) < G.card := by exact_mod_cast hG
        have hCpos : (0 : ℝ) < ((G.card.choose (m + 1) : ℕ) : ℝ) := by
          exact_mod_cast Nat.choose_pos (by omega)
        field_simp
        rw [mul_assoc, mul_comm (((G.card - 1).choose m : ℕ) : ℝ), hidR]
        field_simp
      rw [e1, mul_div_assoc', mul_sum]
      apply div_le_div_of_nonneg_right (sum_le_sum hd) (Nat.cast_nonneg _)
    have hpos : 0 ≤ (∑ i ∈ range G.card, inner (some i)) / G.card :=
      div_nonneg (sum_nonneg fun i _ => hinner (some i)) (Nat.cast_nonneg _)
    have hA : 0 ≤ avg (G.powersetCard (m + 1)) (fun S => g (some S)) := by
      unfold avg; exact div_nonneg (sum_nonneg fun _ _ => hg _) (Nat.cast_nonneg _)
    have hK1 : 0 ≤ 1 - (1 / 2 : ℝ) ^ K := by
      have : (1 / 2 : ℝ) ^ K ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      linarith
    calc (1 - (1 / 2 : ℝ) ^ K) ^ (m + 1) * avg (G.powersetCard (m + 1)) (fun S => g (some S))
        = (1 - (1 / 2 : ℝ) ^ K) * ((1 - (1 / 2 : ℝ) ^ K) ^ m * avg (G.powersetCard (m + 1)) (fun S => g (some S))) := by
          ring
      _ ≤ (1 - ((2 ^ L - G.card : ℝ) / 2 ^ L) ^ K) * ((∑ i ∈ range G.card, inner (some i)) / G.card) :=
          mul_le_mul (by linarith) hS (mul_nonneg (pow_nonneg hK1 _) hA) (by linarith)
      _ ≤ _ := by have := mul_nonneg hq0 (hinner none); linarith

end SS.Fast

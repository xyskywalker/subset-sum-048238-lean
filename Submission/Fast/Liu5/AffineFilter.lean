import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic

/-!
# Affine cyclic interval filter on `ZMod P` (Liu §5.3)

For a prime `P`, modulus parameter `1 ≤ K ≤ P`, interval length `L = ⌈P / K⌉ = (P + K - 1) / K`,
uniform `a ∈ (ZMod P) \ {0}`, and uniform `s ∈ ZMod P`, define the cyclic interval hit predicate
`affHit a s L x ↔ (a * x - s).val < L`.

We prove:
1. Exact first moment: for every `x : ZMod P`, `avg_{(a,s)} 1_{affHit a s L x} = L / P`.
2. Exact pairwise negative correlation: for distinct `x ≠ y : ZMod P`,
   `avg_{(a,s)} 1_{affHit a s L x ∧ affHit a s L y} = L (L - 1) / (P (P - 1)) ≤ (L / P)²`.
3. Second-moment (Paley–Zygmund) coverage lower bound: for any `S : Finset (ZMod P)` with
   `S.card ≤ K`, the fraction of `(a, s)` hitting at least one element of `S` is at least
   `(S.card : ℝ) / (2 * K)`.
-/

open Finset

namespace SS.Fast.Liu5

/-- Uniform domain of affine filter parameters `(a, s) ∈ (ZMod P \ {0}) × ZMod P`. -/
def affDom (P : ℕ) [NeZero P] : Finset (ZMod P × ZMod P) :=
  (univ.erase (0 : ZMod P)) ×ˢ (univ : Finset (ZMod P))

/-- Cyclic interval hit predicate `(a * x - s).val < L`. -/
def affHit {P : ℕ} [NeZero P] (a s : ZMod P) (L : ℕ) (x : ZMod P) : Prop :=
  (a * x - s).val < L

instance {P : ℕ} [NeZero P] (a s : ZMod P) (L : ℕ) (x : ZMod P) :
    Decidable (affHit a s L x) :=
  inferInstanceAs (Decidable ((a * x - s).val < L))

/-- Ceiling interval length `⌈P / K⌉`. -/
def intervalLen (P K : ℕ) : ℕ := (P + K - 1) / K

theorem intervalLen_bounds {P K : ℕ} (hK : 1 ≤ K) (hKP : K ≤ P) :
    1 ≤ intervalLen P K ∧ intervalLen P K ≤ P ∧
    P ≤ intervalLen P K * K ∧ intervalLen P K * K < P + K := by
  unfold intervalLen
  have hK0 : 0 < K := by omega
  have h1 : 1 ≤ (P + K - 1) / K := (Nat.le_div_iff_mul_le hK0).2 (by omega)
  have h2 : (P + K - 1) / K ≤ P := by
    rw [Nat.div_le_iff_le_mul_add_pred hK0]
    have : 1 * P ≤ K * P := Nat.mul_le_mul_right P hK
    omega
  have hdiv := Nat.div_add_mod' (P + K - 1) K
  have hmod := Nat.mod_lt (P + K - 1) hK0
  refine ⟨h1, h2, ?_, ?_⟩
  · omega
  · omega

theorem card_affDom {P : ℕ} [NeZero P] :
    (affDom P).card = (P - 1) * P := by
  rw [affDom, card_product, card_erase_of_mem (mem_univ _), card_univ, ZMod.card]

theorem card_val_lt {P : ℕ} [NeZero P] {L : ℕ} (hL : L ≤ P) :
    (univ.filter fun u : ZMod P => u.val < L).card = L := by
  trans (range L).card
  · apply card_bij (fun (u : ZMod P) _ => u.val)
    · intro u hu; exact mem_range.mpr (mem_filter.mp hu).2
    · intro u _ v _ h; exact ZMod.val_injective P h
    · intro r hr
      have hrL : r < L := mem_range.mp hr
      have hrP : r < P := lt_of_lt_of_le hrL hL
      refine ⟨(r : ZMod P), mem_filter.mpr ⟨mem_univ _, ?_⟩, ?_⟩
      · rw [ZMod.val_natCast_of_lt hrP]; exact hrL
      · exact ZMod.val_natCast_of_lt hrP
  · exact card_range L

/-- For any fixed `a` and `x`, exactly `L` choices of `s ∈ ZMod P` hit `x`. -/
theorem card_hit_s {P : ℕ} [NeZero P] (a x : ZMod P) {L : ℕ} (hL : L ≤ P) :
    (univ.filter fun s : ZMod P => affHit a s L x).card = L := by
  trans (univ.filter fun u : ZMod P => u.val < L).card
  · apply card_bij (fun (s : ZMod P) _ => a * x - s)
    · intro s hs; exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hs).2⟩
    · intro s1 _ s2 _ h
      have : s1 = s2 := by linear_combination -h
      exact this
    · intro u hu
      refine ⟨a * x - u, mem_filter.mpr ⟨mem_univ _, ?_⟩, by ring⟩
      unfold affHit
      have : a * x - (a * x - u) = u := by ring
      rw [this]; exact (mem_filter.mp hu).2
  · exact card_val_lt (P := P) hL

/-- Exact single-element hit count over `affDom P`: `(P - 1) * L`. -/
theorem sum_hit_one {P : ℕ} [NeZero P] {L : ℕ} (hL : L ≤ P) (x : ZMod P) :
    ∑ p ∈ affDom P, (if affHit p.1 p.2 L x then (1 : ℕ) else 0) = (P - 1) * L := by
  rw [affDom, sum_product]
  have hinner : ∀ a ∈ (univ.erase (0 : ZMod P)),
      ∑ s : ZMod P, (if affHit a s L x then (1 : ℕ) else 0) = L := by
    intro a _
    rw [← card_filter]
    exact card_hit_s a x hL
  rw [sum_congr rfl hinner, sum_const, smul_eq_mul, card_erase_of_mem (mem_univ _), card_univ, ZMod.card]

/-- Exact pairwise hit count over `affDom P` for distinct `x ≠ y` (prime `P`): `L * (L - 1)`. -/
theorem sum_hit_pair {P : ℕ} [Fact P.Prime] {L : ℕ} (hL : L ≤ P) {x y : ZMod P} (hxy : x ≠ y) :
    ∑ p ∈ affDom P, (if affHit p.1 p.2 L x ∧ affHit p.1 p.2 L y then (1 : ℕ) else 0) = L * (L - 1) := by
  rw [← card_filter]
  set U := univ.filter (fun u : ZMod P => u.val < L) with hU
  have hUcard : U.card = L := card_val_lt hL
  have htarget : (U.offDiag).card = L * (L - 1) := by
    rw [Finset.offDiag_card, hUcard, Nat.mul_sub_left_distrib, mul_one]
  trans (U.offDiag).card
  · have hd : x - y ≠ 0 := sub_ne_zero.mpr hxy
    apply card_bij (fun (p : ZMod P × ZMod P) _ => (p.1 * x - p.2, p.1 * y - p.2))
    · intro p hp
      simp only [mem_filter, affDom, mem_product, mem_erase, mem_univ, and_true] at hp
      rw [mem_offDiag]
      refine ⟨mem_filter.mpr ⟨mem_univ _, hp.2.1⟩, mem_filter.mpr ⟨mem_univ _, hp.2.2⟩, ?_⟩
      intro heq
      have hmul : p.1 * (x - y) = 0 := by linear_combination heq
      rcases mul_eq_zero.mp hmul with ha | hxy0
      · exact hp.1 ha
      · exact hd hxy0
    · intro p1 hp1 p2 hp2 heq
      simp only [Prod.mk.injEq] at heq
      have hdiff : (p1.1 - p2.1) * (x - y) = 0 := by linear_combination heq.1 - heq.2
      have ha : p1.1 = p2.1 := sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_right hd)
      have hs : p1.2 = p2.2 := by linear_combination -(heq.1) + congrArg (· * x) ha
      exact Prod.ext ha hs
    · intro uv huv
      rw [mem_offDiag] at huv
      obtain ⟨hu, hv, hne⟩ := huv
      set a : ZMod P := (uv.1 - uv.2) * (x - y)⁻¹ with ha_def
      set s : ZMod P := a * x - uv.1 with hs_def
      have ha0 : a ≠ 0 := mul_ne_zero (sub_ne_zero.mpr hne) (inv_ne_zero hd)
      have hax : a * x - s = uv.1 := by simp only [hs_def]; ring
      have hay : a * y - s = uv.2 := by
        have h1 : a * (x - y) = uv.1 - uv.2 := by
          simp only [ha_def, mul_assoc, inv_mul_cancel₀ hd, mul_one]
        simp only [hs_def]; linear_combination -h1
      refine ⟨(a, s), ?_, Prod.ext hax hay⟩
      simp only [mem_filter, affDom, mem_product, mem_erase, mem_univ, and_true]
      exact ⟨ha0, by rw [affHit, hax]; exact (mem_filter.mp hu).2,
                  by rw [affHit, hay]; exact (mem_filter.mp hv).2⟩
  · exact htarget

/-- Hit count of `S` for a given affine filter `(a, s)`. -/
def hitCount {P : ℕ} [NeZero P] (S : Finset (ZMod P)) (L : ℕ) (p : ZMod P × ZMod P) : ℕ :=
  (S.filter fun x => affHit p.1 p.2 L x).card

theorem sum_hitCount {P : ℕ} [NeZero P] (S : Finset (ZMod P)) {L : ℕ} (hL : L ≤ P) :
    ∑ p ∈ affDom P, hitCount S L p = S.card * ((P - 1) * L) := by
  have h1 : ∀ p ∈ affDom P, hitCount S L p = ∑ x ∈ S, (if affHit p.1 p.2 L x then 1 else 0) := by
    intro p _; rw [hitCount, card_filter]
  rw [sum_congr rfl h1, sum_comm]
  simp_rw [sum_hit_one hL]
  rw [sum_const, smul_eq_mul]

theorem sum_hitCount_sq {P : ℕ} [Fact P.Prime] (S : Finset (ZMod P)) {L : ℕ} (hL : L ≤ P) :
    ∑ p ∈ affDom P, (hitCount S L p) ^ 2 =
      S.card * ((P - 1) * L) + S.card * (S.card - 1) * (L * (L - 1)) := by
  have hsq : ∀ p ∈ affDom P, (hitCount S L p) ^ 2 =
      (∑ x ∈ S, if affHit p.1 p.2 L x then (1 : ℕ) else 0) +
      ∑ xy ∈ S.offDiag, if affHit p.1 p.2 L xy.1 ∧ affHit p.1 p.2 L xy.2 then (1 : ℕ) else 0 := by
    intro p _
    rw [hitCount, card_filter, sq, sum_mul_sum, ← sum_product', ← Finset.diag_union_offDiag,
        sum_union (Finset.disjoint_diag_offDiag S)]
    congr 1
    · rw [diag, sum_map]
      refine sum_congr rfl fun x _ => ?_
      dsimp only [Function.Embedding.coeFn_mk, Function.diag]
      by_cases h : affHit p.1 p.2 L x <;> simp [h]
    · refine sum_congr rfl fun xy _ => ?_
      split_ifs <;> simp_all
  rw [sum_congr rfl hsq, sum_add_distrib]
  congr 1
  · rw [sum_comm]
    simp_rw [sum_hit_one hL]
    rw [sum_const, smul_eq_mul]
  · rw [sum_comm]
    have hpair : ∀ xy ∈ S.offDiag,
        ∑ p ∈ affDom P, (if affHit p.1 p.2 L xy.1 ∧ affHit p.1 p.2 L xy.2 then (1 : ℕ) else 0) =
          L * (L - 1) := by
      intro xy hxy
      exact sum_hit_pair hL (mem_offDiag.mp hxy).2.2
    rw [sum_congr rfl hpair, sum_const, smul_eq_mul, Finset.offDiag_card]
    simp only [Nat.mul_sub_left_distrib, mul_one]

/-- Exact second-moment coverage lower bound (Liu §5.3):
for prime `P`, `1 ≤ K ≤ P`, `L = ⌈P / K⌉`, and any `S : Finset (ZMod P)` with `S.card ≤ K`,
the probability over uniform `(a, s) ∈ affDom P` that `∃ x ∈ S, affHit a s L x` is at least
`S.card / (2 * K)`. -/
theorem affine_cover_prob {P K : ℕ} [Fact P.Prime] (hK : 1 ≤ K) (hKP : K ≤ P)
    (S : Finset (ZMod P)) (hSK : S.card ≤ K) :
    (S.card : ℝ) / (2 * (K : ℝ)) ≤
      (((affDom P).filter fun p => ∃ x ∈ S, affHit p.1 p.2 (intervalLen P K) x).card : ℝ) /
        ((affDom P).card : ℝ) := by
  set L := intervalLen P K with hL_def
  obtain ⟨hL1, hLP, hPK, _⟩ := intervalLen_bounds hK hKP
  have hP2 : 2 ≤ P := (Fact.out : P.Prime).two_le
  have hDomPos : (0 : ℝ) < (affDom P).card := by
    rw [card_affDom]
    have h1 : 0 < P - 1 := by omega
    have h2 : 0 < P := by omega
    have : 0 < (P - 1) * P := Nat.mul_pos h1 h2
    exact_mod_cast this
  by_cases hJ0 : S.card = 0
  · simp only [hJ0, Nat.cast_zero, zero_div]
    exact div_nonneg (Nat.cast_nonneg _) hDomPos.le
  set J : ℕ := S.card
  have hJ1 : 1 ≤ J := Nat.pos_of_ne_zero hJ0
  set H := (affDom P).filter (fun p => ∃ x ∈ S, affHit p.1 p.2 L x) with hH_def
  -- On `p ∉ H`, `hitCount S L p = 0`, so both sums restrict to `H`.
  have hzero : ∀ p ∈ affDom P, p ∉ H → hitCount S L p = 0 := by
    intro p hp hpH
    rw [hitCount, card_eq_zero, filter_eq_empty_iff]
    intro x hx hhit
    exact hpH (mem_filter.mpr ⟨hp, ⟨x, hx, hhit⟩⟩)
  have hsum1 : ∑ p ∈ H, (hitCount S L p : ℝ) = (J : ℝ) * ((P - 1 : ℕ) * L : ℕ) := by
    have heq : ∑ p ∈ H, hitCount S L p = ∑ p ∈ affDom P, hitCount S L p := by
      refine sum_subset (filter_subset _ _) fun p hp hpH => hzero p hp hpH
    exact_mod_cast heq.trans (sum_hitCount S hLP)
  have hsum2 : ∑ p ∈ H, (hitCount S L p : ℝ) ^ 2 =
      (J : ℝ) * ((P - 1 : ℕ) * L : ℕ) + (J * (J - 1) : ℕ) * (L * (L - 1) : ℕ) := by
    have heq : ∑ p ∈ H, (hitCount S L p) ^ 2 = ∑ p ∈ affDom P, (hitCount S L p) ^ 2 := by
      refine sum_subset (filter_subset _ _) fun p hp hpH => by rw [hzero p hp hpH]; ring
    exact_mod_cast heq.trans (sum_hitCount_sq S hLP)
  -- Cauchy–Schwarz on `H`: `(∑_{p ∈ H} X_p)² ≤ H.card * ∑_{p ∈ H} X_p²` (direct via `∑ (X_p - X_q)² ≥ 0`).
  have hcs : (∑ p ∈ H, (hitCount S L p : ℝ)) ^ 2 ≤ (H.card : ℝ) * ∑ p ∈ H, (hitCount S L p : ℝ) ^ 2 := by
    have hnn : (0 : ℝ) ≤ ∑ p ∈ H, ∑ q ∈ H, ((hitCount S L p : ℝ) - (hitCount S L q : ℝ)) ^ 2 :=
      sum_nonneg fun p _ => sum_nonneg fun q _ => sq_nonneg _
    have hexp : ∑ p ∈ H, ∑ q ∈ H, ((hitCount S L p : ℝ) - (hitCount S L q : ℝ)) ^ 2 =
        2 * ((H.card : ℝ) * ∑ p ∈ H, (hitCount S L p : ℝ) ^ 2 - (∑ p ∈ H, (hitCount S L p : ℝ)) ^ 2) := by
      have hsub : ∀ p ∈ H, ∑ q ∈ H, ((hitCount S L p : ℝ) - (hitCount S L q : ℝ)) ^ 2 =
          (H.card : ℝ) * (hitCount S L p : ℝ) ^ 2 -
            2 * (hitCount S L p : ℝ) * (∑ q ∈ H, (hitCount S L q : ℝ)) +
            ∑ q ∈ H, (hitCount S L q : ℝ) ^ 2 := by
        intro p _
        have h1 : ∀ q ∈ H, ((hitCount S L p : ℝ) - (hitCount S L q : ℝ)) ^ 2 =
            (hitCount S L p : ℝ) ^ 2 - 2 * (hitCount S L p : ℝ) * (hitCount S L q : ℝ) +
              (hitCount S L q : ℝ) ^ 2 := fun q _ => by ring
        rw [sum_congr rfl h1, sum_add_distrib, sum_sub_distrib, sum_const, nsmul_eq_mul, ← mul_sum]
      rw [sum_congr rfl hsub, sum_add_distrib, sum_sub_distrib, ← mul_sum, ← sum_mul, ← mul_sum, sum_const,
          nsmul_eq_mul, sq]
      ring
    linarith
  -- Upper bound `∑ X_p²` via `L(L-1) ≤ L²(P-1)/P` and `J - 1 ≤ J ≤ K` and `P ≤ L * K`:
  have hL_le : (L : ℝ) * ((L - 1 : ℕ) : ℝ) * (P : ℝ) ≤ (L : ℝ) ^ 2 * ((P - 1 : ℕ) : ℝ) := by
    have hL1' : (1 : ℕ) ≤ L := hL1
    have hP1' : (1 : ℕ) ≤ P := by omega
    have hsubL : ((L - 1 : ℕ) : ℝ) = (L : ℝ) - 1 := by rw [Nat.cast_sub hL1']; norm_num
    have hsubP : ((P - 1 : ℕ) : ℝ) = (P : ℝ) - 1 := by rw [Nat.cast_sub hP1']; norm_num
    have hLPr : (L : ℝ) ≤ (P : ℝ) := by exact_mod_cast hLP
    have hL0r : (0 : ℝ) ≤ (L : ℝ) := Nat.cast_nonneg _
    rw [hsubL, hsubP]
    nlinarith
  have hP0 : (0 : ℝ) < P := by exact_mod_cast (show 0 < P by omega)
  have hPm0 : (0 : ℝ) < (P - 1 : ℕ) := by exact_mod_cast (show 0 < P - 1 by omega)
  have hK0 : (0 : ℝ) < K := by exact_mod_cast (show 0 < K by omega)
  have hL0 : (0 : ℝ) < L := by exact_mod_cast (show 0 < L by omega)
  have hJ0r : (0 : ℝ) < J := by exact_mod_cast (show 0 < J by omega)
  have hJKr : (J : ℝ) ≤ K := by exact_mod_cast hSK
  have hPKr : (P : ℝ) ≤ (L : ℝ) * K := by exact_mod_cast hPK
  have hJsub : (J : ℝ) * ((J - 1 : ℕ) : ℝ) ≤ (J : ℝ) ^ 2 := by
    have hnat : J * (J - 1) ≤ J * J := Nat.mul_le_mul_left J (Nat.sub_le J 1)
    have hR : ((J * (J - 1) : ℕ) : ℝ) ≤ ((J * J : ℕ) : ℝ) := by exact_mod_cast hnat
    push_cast at hR
    linarith
  have hsum2_le : (∑ p ∈ H, (hitCount S L p : ℝ) ^ 2) * (P : ℝ) ≤
      (J : ℝ) * ((P - 1 : ℕ) : ℝ) * (L : ℝ) * ((P : ℝ) + (J : ℝ) * (L : ℝ)) := by
    rw [hsum2, add_mul]
    push_cast
    have h1 : (J : ℝ) * ((J - 1 : ℕ) : ℝ) * ((L : ℝ) * ((L - 1 : ℕ) : ℝ) * (P : ℝ)) ≤
        (J : ℝ) ^ 2 * ((L : ℝ) ^ 2 * ((P - 1 : ℕ) : ℝ)) :=
      mul_le_mul hJsub hL_le (by positivity) (by positivity)
    linarith [show (J : ℝ) * ((P - 1 : ℕ) : ℝ) * (L : ℝ) * ((P : ℝ) + (J : ℝ) * (L : ℝ)) =
        (J : ℝ) * (((P - 1 : ℕ) : ℝ) * (L : ℝ)) * (P : ℝ) +
          (J : ℝ) ^ 2 * ((L : ℝ) ^ 2 * ((P - 1 : ℕ) : ℝ)) by ring,
      show (J : ℝ) * ((J - 1 : ℕ) : ℝ) * ((L : ℝ) * ((L - 1 : ℕ) : ℝ)) * (P : ℝ) =
        (J : ℝ) * ((J - 1 : ℕ) : ℝ) * ((L : ℝ) * ((L - 1 : ℕ) : ℝ) * (P : ℝ)) by ring]
  -- Chain Cauchy–Schwarz explicitly without nonlinear solver overhead:
  have hpos_fac : (0 : ℝ) < (J : ℝ) * ((P - 1 : ℕ) : ℝ) * (L : ℝ) := by positivity
  have hstep1 : ((J : ℝ) * ((P - 1 : ℕ) : ℝ) * (L : ℝ)) *
      ((J : ℝ) * ((P - 1 : ℕ) : ℝ) * (L : ℝ) * (P : ℝ)) ≤
      ((J : ℝ) * ((P - 1 : ℕ) : ℝ) * (L : ℝ)) *
        ((H.card : ℝ) * ((P : ℝ) + (J : ℝ) * (L : ℝ))) := by
    have hcs' := mul_le_mul_of_nonneg_right hcs hP0.le
    rw [hsum1] at hcs'
    push_cast at hcs'
    have hmul := mul_le_mul_of_nonneg_left hsum2_le (Nat.cast_nonneg H.card)
    have hcomb : ((J : ℝ) * (((P - 1 : ℕ) : ℝ) * (L : ℝ))) ^ 2 * (P : ℝ) ≤
        (H.card : ℝ) * ((J : ℝ) * ((P - 1 : ℕ) : ℝ) * (L : ℝ) * ((P : ℝ) + (J : ℝ) * (L : ℝ))) :=
      hcs'.trans (by rw [mul_assoc] at hcs' ⊢; exact hmul)
    linarith [show ((J : ℝ) * ((P - 1 : ℕ) : ℝ) * (L : ℝ)) *
        ((J : ℝ) * ((P - 1 : ℕ) : ℝ) * (L : ℝ) * (P : ℝ)) =
        ((J : ℝ) * (((P - 1 : ℕ) : ℝ) * (L : ℝ))) ^ 2 * (P : ℝ) by ring,
      show ((J : ℝ) * ((P - 1 : ℕ) : ℝ) * (L : ℝ)) *
        ((H.card : ℝ) * ((P : ℝ) + (J : ℝ) * (L : ℝ))) =
        (H.card : ℝ) * ((J : ℝ) * ((P - 1 : ℕ) : ℝ) * (L : ℝ) * ((P : ℝ) + (J : ℝ) * (L : ℝ))) by ring]
  have hstep2 : (J : ℝ) * ((P - 1 : ℕ) : ℝ) * (L : ℝ) * (P : ℝ) ≤
      (H.card : ℝ) * ((P : ℝ) + (J : ℝ) * (L : ℝ)) :=
    le_of_mul_le_mul_left hstep1 hpos_fac
  have hJL : (J : ℝ) * (L : ℝ) ≤ (K : ℝ) * (L : ℝ) := mul_le_mul_of_nonneg_right hJKr hL0.le
  have hPJL : (P : ℝ) + (J : ℝ) * (L : ℝ) ≤ 2 * (K : ℝ) * (L : ℝ) := by linarith
  have hstep3 : ((J : ℝ) * (((P - 1 : ℕ) : ℝ) * (P : ℝ))) * (L : ℝ) ≤
      ((H.card : ℝ) * (2 * (K : ℝ))) * (L : ℝ) := by
    have hH := mul_le_mul_of_nonneg_left hPJL (Nat.cast_nonneg H.card)
    linarith [show ((J : ℝ) * (((P - 1 : ℕ) : ℝ) * (P : ℝ))) * (L : ℝ) =
        (J : ℝ) * ((P - 1 : ℕ) : ℝ) * (L : ℝ) * (P : ℝ) by ring,
      show ((H.card : ℝ) * (2 * (K : ℝ))) * (L : ℝ) = (H.card : ℝ) * (2 * (K : ℝ) * (L : ℝ)) by ring]
  have hstep4 : (J : ℝ) * (((P - 1 : ℕ) : ℝ) * (P : ℝ)) ≤ (H.card : ℝ) * (2 * (K : ℝ)) :=
    le_of_mul_le_mul_right hstep3 hL0
  rw [div_le_div_iff₀ (by positivity) hDomPos, card_affDom]
  push_cast
  linarith

end SS.Fast.Liu5

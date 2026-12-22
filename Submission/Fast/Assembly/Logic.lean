import Submission.Fast.Assembly.Seq
import Submission.Fast.Alias.Final
import Submission.Fast.DeficiencyLip
import Submission.Fast.Isolation
import Submission.Fast.Checksum.Fourier
import Submission.Statement

/-!
# Why the answer is right when every stage is right

With tie weights `u_i ≤ N`, the isolated weights are `c_i = C a_i + u_i` (`C = n N + 1`) and the targets are
`t_j = C s + j` for `j ≤ n N`. A set reaches `t_j` exactly iff it solves the instance and has tie weight `j`.

Per target: the checksum `Vc` of the residues splits into the aliases (sets with the right residue but the wrong
sum) and the exact solutions. If the alias stages return exactly the aliases (or report a solution) and the
checksum estimate is within `1/4`, a decision rule with thresholds `1/4, 3/4` says yes only if a solution reaches
`t_j`, and says yes when exactly one does. Over all targets this gives the right verdict as soon as the minimum tie
weight solution is unique.
-/

open Finset SS.Prob SS.Prob.Prog SS.Fast.Checksum

namespace SS.Fast

/-! ## Isolated weights -/

section Iso
variable {n : ℕ} (N : ℕ)

def Cw (n N : ℕ) : ℤ := n * N + 1

def cOf (a : Fin n → ℤ) (u : Fin n → Fin (N + 1)) (i : Fin n) : ℤ := Cw n N * a i + (u i : ℕ)

def tOf (n N : ℕ) (s : ℤ) (j : ℕ) : ℤ := Cw n N * s + j

theorem tw_le (u : Fin n → Fin (N + 1)) (I : Finset (Fin n)) : tw u I ≤ n * N := by
  unfold tw
  calc ∑ i ∈ I, (u i : ℕ) ≤ ∑ _i ∈ I, N := sum_le_sum fun i _ => Nat.lt_succ_iff.mp (u i).2
    _ = I.card * N := by rw [sum_const, smul_eq_mul]
    _ ≤ n * N := Nat.mul_le_mul_right _ (by simpa using card_le_univ I)

theorem sum_cOf (a : Fin n → ℤ) (u : Fin n → Fin (N + 1)) (I : Finset (Fin n)) :
    ∑ i ∈ I, cOf N a u i = Cw n N * ∑ i ∈ I, a i + (tw u I : ℤ) := by
  unfold cOf tw; rw [sum_add_distrib, ← mul_sum]; push_cast; rfl

theorem exact_iff (a : Fin n → ℤ) (u : Fin n → Fin (N + 1)) (s : ℤ) (j : ℕ) (hj : j ≤ n * N)
    (I : Finset (Fin n)) :
    ∑ i ∈ I, cOf N a u i = tOf n N s j ↔ ∑ i ∈ I, a i = s ∧ tw u I = j := by
  rw [sum_cOf, tOf]
  have h1 := tw_le N u I
  have hC : (0 : ℤ) < Cw n N := by unfold Cw; positivity
  constructor
  · intro h
    have e : Cw n N * (∑ i ∈ I, a i - s) = (j : ℤ) - tw u I := by linarith
    have hlt : |(j : ℤ) - tw u I| < Cw n N := by
      unfold Cw; rw [abs_lt]; constructor <;> push_cast <;> omega
    have hz : ∑ i ∈ I, a i - s = 0 := by
      by_contra hne
      have : Cw n N ≤ |Cw n N * (∑ i ∈ I, a i - s)| := by
        rw [abs_mul, abs_of_pos hC]
        have : (1 : ℤ) ≤ |∑ i ∈ I, a i - s| := Int.one_le_abs hne
        nlinarith
      rw [e] at this; linarith
    refine ⟨by linarith, ?_⟩
    have : (j : ℤ) - tw u I = 0 := by rw [← e, hz, mul_zero]
    omega
  · rintro ⟨h1, h2⟩; rw [h1, h2]

end Iso

/-! ## Residues, aliases and the checksum split -/

section Split
variable {n : ℕ}

theorem carry_iff (hn : 0 < n) (c : Fin n → ℤ) (P : ℤ) (hP : 0 < P) (t : ℤ)
    (I : Finset (Fin n)) :
    (∃ r < n, ∑ i ∈ I, bred c P i = t % P + r * P) ↔ (∑ i ∈ I, c i) % P = t % P := by
  have hb : ∀ i, 0 ≤ bred c P i ∧ bred c P i < P := fun i =>
    ⟨Int.emod_nonneg _ hP.ne', Int.emod_lt_of_pos _ hP⟩
  have hmod : (∑ i ∈ I, bred c P i) % P = (∑ i ∈ I, c i) % P := by
    unfold bred; rw [Finset.sum_int_mod]; conv_rhs => rw [Finset.sum_int_mod]
    congr 1; refine sum_congr rfl fun i _ => Int.emod_emod_of_dvd _ (dvd_refl _)
  constructor
  · rintro ⟨r, _, h⟩
    rw [← hmod, h, Int.add_mul_emod_self_right, Int.emod_emod_of_dvd _ (dvd_refl _)]
  · intro h
    set S := ∑ i ∈ I, bred c P i
    have hS0 : 0 ≤ S := sum_nonneg fun i _ => (hb i).1
    have hSlt : S < n * P := by
      calc S ≤ ∑ _i ∈ I, (P - 1) := sum_le_sum fun i _ => by linarith [(hb i).2]
        _ = I.card * (P - 1) := by rw [sum_const, nsmul_eq_mul]
        _ ≤ n * (P - 1) := by
          have : (I.card : ℤ) ≤ n := by exact_mod_cast (by simpa using card_le_univ I)
          nlinarith
        _ < n * P := by have : (0 : ℤ) < n := by exact_mod_cast hn
                        nlinarith
    have hSmod : S % P = t % P := by rw [hmod, h]
    have htm0 : 0 ≤ t % P := Int.emod_nonneg _ hP.ne'
    have htmlt : t % P < P := Int.emod_lt_of_pos _ hP
    have hdvd : P ∣ S - t % P := by
      rw [Int.dvd_iff_emod_eq_zero, Int.sub_emod, hSmod, Int.emod_emod_of_dvd _ (dvd_refl _), sub_self,
        Int.zero_emod]
    obtain ⟨r, hr⟩ := hdvd
    have hr0 : 0 ≤ r := by
      by_contra hneg; push_neg at hneg
      have : P * r ≤ -P := by nlinarith
      linarith
    have hrn : r < n := by
      by_contra hge; push_neg at hge
      have : P * (n : ℤ) ≤ P * r := mul_le_mul_of_nonneg_left hge hP.le
      linarith
    refine ⟨r.toNat, by omega, ?_⟩
    rw [Int.toNat_of_nonneg hr0]; linarith

end Split

/-! ## The checksum split and one target's verdict -/

section Target
variable {n : ℕ}

theorem ee_norm {P : ℕ} [NeZero P] (x : ZMod P) : ‖ee x‖ = 1 := by
  simp [ee, ZMod.stdAddChar_apply]

theorem Vc_equiv {P : ℕ} [NeZero P] {ι ι' : Type*} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι']
    (e : ι' ≃ ι) (b φ : ι → ZMod P) (ρ : ZMod P) : Vc (b ∘ e) (φ ∘ e) ρ = Vc b φ ρ := by
  unfold Vc
  refine Fintype.sum_equiv (Equiv.finsetCongr e) _ _ fun I => ?_
  simp only [Equiv.finsetCongr_apply, Finset.sum_map, Equiv.coe_toEmbedding, Function.comp]

def TOut.isYes : TOut n → Bool
  | .yes => true
  | _ => false

def TOut.sets : TOut n → Finset (Finset (Fin n))
  | .found S => S
  | _ => ∅

/-- The aliases reported by the carry stages. -/
def foundU (rs : List (ℕ × TOut n)) : Finset (Finset (Fin n)) := rs.foldr (fun r acc => r.2.sets ∪ acc) ∅

theorem mem_foundU (I : Finset (Fin n)) : ∀ rs : List (ℕ × TOut n), I ∈ foundU rs ↔ ∃ r ∈ rs, I ∈ r.2.sets
  | [] => by simp [foundU]
  | r :: rs => by
    have ih := mem_foundU I rs
    simp only [foundU, List.foldr_cons, mem_union, List.mem_cons] at ih ⊢
    rw [ih]
    constructor
    · rintro (h | ⟨r', hr', h⟩)
      · exact ⟨r, Or.inl rfl, h⟩
      · exact ⟨r', Or.inr hr', h⟩
    · rintro ⟨r', (rfl | hr'), h⟩
      · exact Or.inl h
      · exact Or.inr ⟨r', hr', h⟩

/-- A decision rule with thresholds `1/4` and `3/4` on the corrected checksum. -/
def DecSpec {P : ℕ} [NeZero P] (dec : (Fin n → ZMod P) → ℂ → Finset (Finset (Fin n)) → Bool) : Prop :=
  ∀ φ z A, (3 / 4 ≤ ‖z - ∑ I ∈ A, ee (∑ i ∈ I, φ i)‖ → dec φ z A = true) ∧
    (‖z - ∑ I ∈ A, ee (∑ i ∈ I, φ i)‖ ≤ 1 / 4 → dec φ z A = false)

/-- One target's verdict. -/
def tVerdict {P : ℕ} [NeZero P] (dec : (Fin n → ZMod P) → ℂ → Finset (Finset (Fin n)) → Bool)
    (rs : List (ℕ × TOut n)) (φ : Fin n → ZMod P) (z : ℂ) : Bool :=
  rs.any (fun r => r.2.isYes) || dec φ z (foundU rs)

/-- A carry stage that answered right. -/
def StageOK (c : Fin n → ℤ) (P : ℕ) (t : ℤ) (r : ℕ) (o : TOut n) : Prop :=
  ¬ stageWrong c (P : ℤ) t (t % P + r * P) o ∧ o ≠ .fail

theorem sumb_iff {P : ℕ} [NeZero P] (c : Fin n → ℤ) (t : ℤ) (I : Finset (Fin n)) :
    ∑ i ∈ I, ((c i : ℤ) : ZMod P) = ((t : ℤ) : ZMod P) ↔ (∑ i ∈ I, c i) % P = t % P := by
  rw [← Int.cast_sum, ZMod.intCast_eq_intCast_iff']

theorem foundU_eq (hn : 0 < n) {P : ℕ} [NeZero P] (c : Fin n → ℤ) (t : ℤ) (rs : List (ℕ × TOut n))
    (hrs : rs.map Prod.fst = List.range n) (hok : ∀ r ∈ rs, StageOK c P t r.1 r.2)
    (hny : rs.any (fun r => r.2.isYes) = false) :
    foundU rs = univ.filter (fun I : Finset (Fin n) => (∑ i ∈ I, c i) % P = t % P ∧ ∑ i ∈ I, c i ≠ t) := by
  have hP : (0 : ℤ) < P := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne P)
  have hfound : ∀ r ∈ rs, ∀ I, I ∈ r.2.sets ↔ IsAlias c (P : ℤ) t (t % P + r.1 * P) I := by
    intro r hr I
    have hy : r.2.isYes = false := by
      have := List.any_eq_false.mp hny r hr; simpa using this
    obtain ⟨hw, hnf⟩ := hok r hr
    unfold stageWrong at hw; push_neg at hw
    cases ho : r.2 with
    | fail => exact absurd ho hnf
    | yes => rw [ho] at hy; simp [TOut.isYes] at hy
    | found S => simp only [TOut.sets]; exact hw.2 S ho I
  ext I
  rw [mem_foundU, mem_filter]
  simp only [mem_univ, true_and]
  constructor
  · rintro ⟨r, hr, hI⟩
    have hA := (hfound r hr I).1 hI
    have hrn : r.1 < n := by
      have : r.1 ∈ rs.map Prod.fst := List.mem_map.2 ⟨r, hr, rfl⟩
      rw [hrs, List.mem_range] at this; exact this
    exact ⟨(carry_iff hn c _ hP t I |>.1 ⟨r.1, hrn, hA.1⟩) |> fun h => h, hA.2⟩
  · rintro ⟨hm, hne⟩
    obtain ⟨r, hrn, hr⟩ := (carry_iff hn c _ hP t I).2 hm
    have : r ∈ rs.map Prod.fst := by rw [hrs, List.mem_range]; exact hrn
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 this
    exact ⟨x, hx, (hfound x hx I).2 ⟨hr, hne⟩⟩

/-- The checksum splits into the aliases and the exact solutions. -/
theorem Vc_split {P : ℕ} [NeZero P] (c : Fin n → ℤ) (t : ℤ) (φ : Fin n → ZMod P) :
    Vc (fun i => ((c i : ℤ) : ZMod P)) φ ((t : ℤ) : ZMod P) =
      ∑ I ∈ univ.filter (fun I : Finset (Fin n) => (∑ i ∈ I, c i) % P = t % P ∧ ∑ i ∈ I, c i ≠ t),
          ee (∑ i ∈ I, φ i) +
      ∑ I ∈ univ.filter (fun I : Finset (Fin n) => ∑ i ∈ I, c i = t), ee (∑ i ∈ I, φ i) := by
  unfold Vc
  rw [sum_filter, sum_filter, ← sum_add_distrib]
  refine sum_congr rfl fun I _ => ?_
  have key := sumb_iff (P := P) c t I
  by_cases he : ∑ i ∈ I, c i = t
  · have hm : (∑ i ∈ I, c i) % P = t % P := by rw [he]
    simp [key, he, hm]
  · by_cases hm : (∑ i ∈ I, c i) % P = t % P
    · simp [key, he, hm]
    · simp [key, he, hm]

theorem tVerdict_sound (hn : 0 < n) {P : ℕ} [NeZero P] (c : Fin n → ℤ) (t : ℤ)
    (dec : (Fin n → ZMod P) → ℂ → Finset (Finset (Fin n)) → Bool) (hdec : DecSpec dec)
    (rs : List (ℕ × TOut n)) (hrs : rs.map Prod.fst = List.range n) (hok : ∀ r ∈ rs, StageOK c P t r.1 r.2)
    (φ : Fin n → ZMod P) (z : ℂ) (hz : ‖z - Vc (fun i => ((c i : ℤ) : ZMod P)) φ ((t : ℤ) : ZMod P)‖ < 1 / 4) :
    (tVerdict dec rs φ z = true → ∃ I : Finset (Fin n), ∑ i ∈ I, c i = t) ∧
    ((∃! I : Finset (Fin n), ∑ i ∈ I, c i = t) → tVerdict dec rs φ z = true) := by
  by_cases hy : rs.any (fun r => r.2.isYes) = true
  · refine ⟨fun _ => ?_, fun _ => by simp [tVerdict, hy]⟩
    obtain ⟨r, hr, hry⟩ := List.any_eq_true.mp hy
    have hw := (hok r hr).1
    unfold stageWrong at hw; push_neg at hw
    have : r.2 = .yes := by
      cases ho : r.2 <;> simp_all [TOut.isYes]
    exact hw.1 this
  have hy' : rs.any (fun r => r.2.isYes) = false := by simpa using hy
  have hfu := foundU_eq hn c t rs hrs hok hy'
  set Ex := univ.filter (fun I : Finset (Fin n) => ∑ i ∈ I, c i = t)
  have hW : z - ∑ I ∈ foundU rs, ee (∑ i ∈ I, φ i) - ∑ I ∈ Ex, ee (∑ i ∈ I, φ i) =
      z - Vc (fun i => ((c i : ℤ) : ZMod P)) φ ((t : ℤ) : ZMod P) := by
    rw [Vc_split, hfu]; ring
  have hv : tVerdict dec rs φ z = dec φ z (foundU rs) := by simp [tVerdict, hy']
  rw [hv]
  set W := z - ∑ I ∈ foundU rs, ee (∑ i ∈ I, φ i)
  constructor
  · intro hd
    by_contra hno
    push_neg at hno
    have hE : Ex = ∅ := by
      ext I; simp only [Ex, mem_filter, mem_univ, true_and]; simp [hno I]
    rw [hE, sum_empty, sub_zero] at hW
    have : ‖W‖ ≤ 1 / 4 := by rw [hW]; exact hz.le
    rw [(hdec φ z (foundU rs)).2 this] at hd; exact absurd hd (by simp)
  · rintro ⟨I0, hI0, huniq⟩
    have hE : Ex = {I0} := by
      ext I; simp only [Ex, mem_filter, mem_univ, true_and, mem_singleton]
      exact ⟨huniq I, fun h => h ▸ hI0⟩
    rw [hE, sum_singleton] at hW
    apply (hdec φ z (foundU rs)).1
    have h1 : ‖W‖ ≥ ‖ee (∑ i ∈ I0, φ i)‖ - ‖W - ee (∑ i ∈ I0, φ i)‖ := by
      have := norm_sub_norm_le (ee (∑ i ∈ I0, φ i)) (ee (∑ i ∈ I0, φ i) - W)
      have e2 : ee (∑ i ∈ I0, φ i) - (ee (∑ i ∈ I0, φ i) - W) = W := by ring
      rw [e2, norm_sub_rev] at this; linarith
    rw [ee_norm, hW] at h1
    linarith

end Target

/-! ## All targets together, and the deficiency of the isolated weights -/

section All
variable {n : ℕ} (N : ℕ)

/-- With the right verdict at every target and a unique lightest solution, the answer is right. -/
theorem all_targets (a : Fin n → ℤ) (u : Fin n → Fin (N + 1)) (s : ℤ) (v : ℕ → Bool)
    (hsound : ∀ j ≤ n * N, v j = true → ∃ I : Finset (Fin n), ∑ i ∈ I, cOf N a u i = tOf n N s j)
    (hcomp : ∀ j ≤ n * N, (∃! I : Finset (Fin n), ∑ i ∈ I, cOf N a u i = tOf n N s j) → v j = true)
    (hiso : (univ.filter fun I : Finset (Fin n) => ∑ i ∈ I, a i = s).Nonempty →
      ∃ I ∈ univ.filter (fun I : Finset (Fin n) => ∑ i ∈ I, a i = s),
        ∀ J ∈ univ.filter (fun I : Finset (Fin n) => ∑ i ∈ I, a i = s), tw u J ≤ tw u I → J = I) :
    (List.range (n * N + 1)).any v = true ↔ ∃ I : Finset (Fin n), ∑ i ∈ I, a i = s := by
  constructor
  · intro h
    obtain ⟨j, hj, hvj⟩ := List.any_eq_true.mp h
    rw [List.mem_range] at hj
    obtain ⟨I, hI⟩ := hsound j (by omega) hvj
    exact ⟨I, ((exact_iff N a u s j (by omega) I).1 hI).1⟩
  · rintro ⟨I0, hI0⟩
    obtain ⟨I, hIF, hmin⟩ := hiso ⟨I0, by simp [hI0]⟩
    rw [mem_filter] at hIF
    have hj := tw_le N u I
    refine List.any_eq_true.mpr ⟨tw u I, List.mem_range.2 (by omega), hcomp _ hj ⟨I, ?_, ?_⟩⟩
    · exact (exact_iff N a u s _ hj I).2 ⟨hIF.2, rfl⟩
    · intro J hJ
      have := (exact_iff N a u s _ hj J).1 hJ
      exact hmin J (by simp [this.1]) this.2.le

theorem card_supp_cOf (a : Fin n → ℤ) (u : Fin n → Fin (N + 1)) (V : Finset (Fin n)) :
    (supp a V).card ≤ (supp (cOf N a u) V).card := by
  have hC : (0 : ℤ) < Cw n N := by unfold Cw; positivity
  have : supp a V = (supp (cOf N a u) V).image (fun x => x / Cw n N) := by
    unfold supp
    rw [image_image]
    refine image_congr fun I _ => ?_
    simp only [Function.comp, sum_cOf]
    have h1 := tw_le N u I
    have h2 : (tw u I : ℤ) < Cw n N := by unfold Cw; push_cast; omega
    rw [mul_comm, add_comm, Int.add_mul_ediv_right _ _ hC.ne', Int.ediv_eq_zero_of_lt (by positivity) h2, zero_add]
  rw [this]; exact card_image_le

theorem defi_cOf_le (a : Fin n → ℤ) (u : Fin n → Fin (N + 1)) (V : Finset (Fin n)) :
    defi (cOf N a u) V ≤ defi a V := by
  unfold defi
  have h1 : 1 ≤ (supp a V).card := by
    unfold supp; exact card_pos.2 ⟨_, mem_image_of_mem _ (empty_mem_powerset V)⟩
  have h2 := card_supp_cOf N a u V
  have : Real.logb 2 (supp a V).card ≤ Real.logb 2 (supp (cOf N a u) V).card :=
    Real.logb_le_logb_of_le (by norm_num) (by exact_mod_cast h1) (by exact_mod_cast h2)
  linarith

end All

end SS.Fast

import Submission.Fast.HL.Core

/-!
# A Boolean well-formedness checker

`wfcB A0 c = true` implies `WFc E c` whenever `A0 ≤ E.A` and `bB ≤ E.S`; `wfsB A0 s = true` implies `WF E s`.
All registers are checked to lie below `bB`, arrays below `A0`. The checkers evaluate in the kernel
(`decide +kernel`) on concrete programs.
-/

namespace SS.Fast.Impl.HL

def wfRd (j : ℕ) : Bool := decide (j < bB) && decide (j ≠ 2)
def wfWr (x : ℕ) : Bool := decide (4 ≤ x) && decide (x < bB)

def wfeB (A0 : ℕ) : Ex → Bool
  | .r i => wfRd i && !decide (isT i)
  | .k _ => true
  | .bin _ a b => wfeB A0 a && wfeB A0 b
  | .ld a e => decide (a < A0) && wfeB A0 e
  | .ro e => wfeB A0 e

def wfcB (A0 : ℕ) : Cm → Bool
  | .asg x e => wfWr x && !decide (isT x) && wfeB A0 e && decide (need e ≤ nT)
  | .sto a i v => decide (a < A0) && wfeB A0 i && wfeB A0 v && decide (need i ≤ nT) && decide (1 + need v ≤ nT)
  | .rnd x => wfWr x && !decide (isT x)
  | .seq s t => wfcB A0 s && wfcB A0 t
  | .ite a b s t => wfeB A0 a && wfeB A0 b && decide (need a ≤ nT) && decide (1 + need b ≤ nT) &&
      wfcB A0 s && wfcB A0 t
  | .rep c n s => wfWr c && !decide (isT c) && wfRd n && !decide (isT n) && decide (c ≠ n) &&
      !decide (c ∈ wr s) && !decide (n ∈ wr s) && wfcB A0 s
  | .halt _ => true
  | .skip => true

def wfsB (A0 : ℕ) : Stmt → Bool
  | .op _ i j k => wfWr i && wfRd j && wfRd k
  | .one i => wfWr i
  | .ld i a j => wfWr i && decide (a < A0) && wfRd j
  | .st a j i => decide (a < A0) && wfRd j && wfRd i
  | .ldro i j => wfWr i && wfRd j
  | .rand i => wfWr i
  | .seq s t => wfsB A0 s && wfsB A0 t
  | .ite i j s t => wfRd i && wfRd j && wfsB A0 s && wfsB A0 t
  | .loop i j s => wfRd i && wfRd j && wfsB A0 s
  | .halt _ => true
  | .skip => true

section
variable {E : Env} {A0 : ℕ} (hA : A0 ≤ E.A) (hS : bB ≤ E.S)
include hA hS

theorem wfRd_ok {j : ℕ} (h : wfRd j = true) : RegR E j := by
  simp only [wfRd, Bool.and_eq_true, decide_eq_true_eq] at h; exact ⟨by omega, h.2⟩

theorem wfWr_ok {x : ℕ} (h : wfWr x = true) : RegW E x := by
  simp only [wfWr, Bool.and_eq_true, decide_eq_true_eq] at h; exact ⟨h.1, h.2, by omega⟩

theorem wfeB_ok : ∀ e : Ex, wfeB A0 e = true → WFe E e
  | .r i, h => by
    simp only [wfeB, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at h
    exact ⟨wfRd_ok hA hS h.1, h.2⟩
  | .k _, _ => trivial
  | .bin _ a b, h => by
    simp only [wfeB, Bool.and_eq_true] at h; exact ⟨wfeB_ok a h.1, wfeB_ok b h.2⟩
  | .ld a e, h => by
    simp only [wfeB, Bool.and_eq_true, decide_eq_true_eq] at h; exact ⟨by omega, wfeB_ok e h.2⟩
  | .ro e, h => by simp only [wfeB] at h; exact wfeB_ok e h

theorem wfcB_ok : ∀ c : Cm, wfcB A0 c = true → WFc E c
  | .asg x e, h => by
    simp only [wfcB, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq] at h
    exact ⟨wfWr_ok hA hS h.1.1.1, h.1.1.2, wfeB_ok hA hS e h.1.2, h.2⟩
  | .sto a i v, h => by
    simp only [wfcB, Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨by omega, wfeB_ok hA hS i h.1.1.1.2, wfeB_ok hA hS v h.1.1.2, h.1.2, h.2⟩
  | .rnd x, h => by
    simp only [wfcB, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at h
    exact ⟨wfWr_ok hA hS h.1, h.2⟩
  | .seq s t, h => by
    simp only [wfcB, Bool.and_eq_true] at h; exact ⟨wfcB_ok s h.1, wfcB_ok t h.2⟩
  | .ite a b s t, h => by
    simp only [wfcB, Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨wfeB_ok hA hS a h.1.1.1.1.1, wfeB_ok hA hS b h.1.1.1.1.2, h.1.1.1.2, h.1.1.2, wfcB_ok s h.1.2,
      wfcB_ok t h.2⟩
  | .rep c n s, h => by
    simp only [wfcB, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩ := h
    exact ⟨wfWr_ok hA hS h1, h2, wfRd_ok hA hS h3, h4, h5, h6, h7, wfcB_ok s h8⟩
  | .halt _, _ => trivial
  | .skip, _ => trivial

theorem wfsB_ok : ∀ s : Stmt, wfsB A0 s = true → WF E s
  | .op _ i j k, h => by
    simp only [wfsB, Bool.and_eq_true] at h
    exact ⟨wfWr_ok hA hS h.1.1, wfRd_ok hA hS h.1.2, wfRd_ok hA hS h.2⟩
  | .one i, h => by simp only [wfsB] at h; exact wfWr_ok hA hS h
  | .ld i a j, h => by
    simp only [wfsB, Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨wfWr_ok hA hS h.1.1, by omega, wfRd_ok hA hS h.2⟩
  | .st a j i, h => by
    simp only [wfsB, Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨by omega, wfRd_ok hA hS h.1.2, wfRd_ok hA hS h.2⟩
  | .ldro i j, h => by
    simp only [wfsB, Bool.and_eq_true] at h; exact ⟨wfWr_ok hA hS h.1, wfRd_ok hA hS h.2⟩
  | .rand i, h => by simp only [wfsB] at h; exact wfWr_ok hA hS h
  | .seq s t, h => by
    simp only [wfsB, Bool.and_eq_true] at h; exact ⟨wfsB_ok s h.1, wfsB_ok t h.2⟩
  | .ite i j s t, h => by
    simp only [wfsB, Bool.and_eq_true] at h
    exact ⟨wfRd_ok hA hS h.1.1.1, wfRd_ok hA hS h.1.1.2, wfsB_ok s h.1.2, wfsB_ok t h.2⟩
  | .loop i j s, h => by
    simp only [wfsB, Bool.and_eq_true] at h
    exact ⟨wfRd_ok hA hS h.1.1, wfRd_ok hA hS h.1.2, wfsB_ok s h.2⟩
  | .halt _, _ => trivial
  | .skip, _ => trivial

end

end SS.Fast.Impl.HL

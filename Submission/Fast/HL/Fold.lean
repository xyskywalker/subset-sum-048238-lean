import Submission.Fast.HL.Core

/-!
# Loops as folds

`rep_fold`: a counted loop whose body maps an encoded accumulator `a` to the encoding of `f k a` computes the
encoding of the left fold of `f` over `range N`. `ArrL a l σ`: array `a` holds the list `l` from index 0.
-/

namespace SS.Fast.Impl.HL

section
variable {E : Env}

theorem rep_fold {α : Type*} {s : Cm} {c n : ℕ} {σ : St} (hN : σ.reg n < 2 ^ E.w) (C : ℕ)
    (enc : α → St → Prop) (f : ℕ → α → α) (a0 : α) (h0 : enc a0 σ)
    (hstep : ∀ k < σ.reg n, ∀ τ a, enc a τ → ∃ τ' c1, den E s (τ.set c k) = (.ok τ', c1) ∧ c1 ≤ C ∧ enc (f k a) τ') :
    ∃ τ c', den E (.rep c n s) σ = (.ok (τ.set c (σ.reg n)), c') ∧ c' ≤ σ.reg n * (C + 3) + 3 ∧
      enc ((List.range (σ.reg n)).foldl (fun a k => f k a) a0) τ := by
  obtain ⟨τ, c', h1, h2, h3⟩ := rep_inv (s := s) (c := c) (n := n) hN C
    (fun k τ => enc ((List.range k).foldl (fun a k => f k a) a0) τ) (by simpa using h0)
    (by
      intro k hk τ hI
      obtain ⟨τ', c1, hd, hc, he⟩ := hstep k hk τ _ hI
      exact ⟨τ', c1, hd, hc, by rw [List.range_succ, List.foldl_append]; simpa using he⟩)
  exact ⟨τ, c', h1, h2, h3⟩

/-- An array holds a list from index 0. -/
def ArrL (a : ℕ) (l : List ℕ) (σ : St) : Prop := ∀ i (h : i < l.length), σ.arr a i = l[i]

theorem ArrL.set {a : ℕ} {l : List ℕ} {σ : St} (h : ArrL a l σ) (x v : ℕ) : ArrL a l (σ.set x v) := h

theorem ArrL.adv {a : ℕ} {l : List ℕ} {σ : St} (h : ArrL a l σ) : ArrL a l σ.adv := h

theorem ArrL.push {a : ℕ} {l : List ℕ} {σ : St} (h : ArrL a l σ) (v : ℕ) :
    ArrL a (l ++ [v]) (σ.setA a l.length v) := by
  intro i hi
  simp only [St.setA_arr, true_and]
  rw [List.length_append, List.length_singleton] at hi
  by_cases hil : i < l.length
  · rw [if_neg (by omega), List.getElem_append_left hil]; exact h i hil
  · have : i = l.length := by omega
    subst this; simp

theorem ArrL.other {a b : ℕ} {l : List ℕ} {σ : St} (h : ArrL a l σ) (hab : a ≠ b) (i v : ℕ) :
    ArrL a l (σ.setA b i v) := by
  intro j hj; simp only [St.setA_arr, hab, false_and, if_false]; exact h j hj

theorem ArrL.congr {a : ℕ} {l : List ℕ} {σ τ : St} (h : ArrL a l σ) (he : τ.arr = σ.arr) : ArrL a l τ := by
  intro i hi; rw [he]; exact h i hi

end

end SS.Fast.Impl.HL

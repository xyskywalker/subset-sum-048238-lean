import Submission.Fast.Prob.Sample
import Submission.Fast.Alias.Prime

/-!
# Drawing a uniform prime of the window `(2^L, 2^(L+k)]`

`primeDraw L k K` proposes `2^L + 1 + x` for uniform `(L+k)`-bit `x`, keeping it when `x < 2^(L+k) - 2^L`
and the candidate is prime; at most `K` proposals.  Its law is the uniform law on `primeSet L k`, except
for a failure (`none`) of probability `q^K`.
-/

open Finset SS.Prob SS.Prob.Prog

namespace SS.Fast

variable {w : ℕ}

def primeAcc (L k : ℕ) (x : ℕ) : Bool := decide (x < 2 ^ (L + k) - 2 ^ L ∧ (2 ^ L + 1 + x).Prime)

def primeDraw (L k K : ℕ) : Prog (BitVec w) (Option ℕ) :=
  Prog.bind (unifSet (primeAcc L k) (L + k) K) fun o => ret (o.map fun x => 2 ^ L + 1 + x)

theorem accSet_prime (L k : ℕ) :
    (accSet (primeAcc L k) (L + k)).image (fun x => 2 ^ L + 1 + x) =
      primeSet L k := by
  ext p
  simp only [mem_image, accSet, mem_filter, mem_range, primeAcc, decide_eq_true_eq,
    primeSet, primesIn, Nat.mem_primesLE]
  have hle : 2 ^ L ≤ 2 ^ (L + k) := Nat.pow_le_pow_right (by norm_num) (by omega)
  generalize 2 ^ L = A at *
  generalize 2 ^ (L + k) = B at *
  constructor
  · rintro ⟨x, ⟨_, hx, hp⟩, rfl⟩
    exact ⟨⟨by omega, hp⟩, by omega⟩
  · rintro ⟨⟨hp1, hp2⟩, hp3⟩
    refine ⟨p - (A + 1), ⟨by omega, by omega, ?_⟩, by omega⟩
    rwa [show A + 1 + (p - (A + 1)) = p by omega]

theorem card_accSet_prime (L k : ℕ) : (accSet (primeAcc L k) (L + k)).card = (primeSet L k).card := by
  rw [← accSet_prime L k, card_image_of_injective _ (fun a b h => by simpa using h)]

theorem sum_accSet_prime (L k : ℕ) (f : ℕ → ℝ) :
    ∑ x ∈ accSet (primeAcc L k) (L + k), f (2 ^ L + 1 + x) = ∑ p ∈ primeSet L k, f p := by
  rw [← accSet_prime L k, sum_image (fun a _ b _ h => by simpa using h)]

/-- Lower bound: a nonnegative test function of the prime. -/
theorem E_primeDraw_ge (L k K : ℕ) (hw : L + k ≤ w) (hL : 2 ≤ L) (hk : 2 * (L + k) ≤ 2 ^ k)
    (g : Option ℕ → ℝ) (hg : ∀ o, 0 ≤ g o) :
    (1 - ((2 ^ (L + k) - (primeSet L k).card : ℝ) / 2 ^ (L + k)) ^ K) * avg (primeSet L k) (fun p => g (some p)) ≤
      E (primeDraw (w := w) L k K) g := by
  have hne := primeSet_nonempty L k hL hk
  have ha : 0 < (accSet (primeAcc L k) (L + k)).card := by rw [card_accSet_prime]; exact hne.card_pos
  unfold primeDraw
  rw [E_bind]
  simp only [E_ret]
  have := E_unifSet_ge (w := w) (primeAcc L k) (L + k) hw ha (fun o : Option ℕ => g (o.map fun x => 2 ^ L + 1 + x))
    (fun o => hg _) K
  simp only [Option.map_some] at this
  rw [card_accSet_prime, sum_accSet_prime L k (fun p => g (some p))] at this
  unfold avg
  convert this using 2

theorem E_primeDraw_le (L k K : ℕ) (hw : L + k ≤ w) (hL : 2 ≤ L) (hk : 2 * (L + k) ≤ 2 ^ k)
    (g : Option ℕ → ℝ) (hg : ∀ o, 0 ≤ g o) :
    E (primeDraw (w := w) L k K) g ≤
      avg (primeSet L k) (fun p => g (some p)) +
        ((2 ^ (L + k) - (primeSet L k).card : ℝ) / 2 ^ (L + k)) ^ K * g none := by
  have hne := primeSet_nonempty L k hL hk
  have ha : 0 < (accSet (primeAcc L k) (L + k)).card := by rw [card_accSet_prime]; exact hne.card_pos
  unfold primeDraw
  rw [E_bind]
  simp only [E_ret]
  have := E_unifSet_le (w := w) (primeAcc L k) (L + k) hw ha (fun o : Option ℕ => g (o.map fun x => 2 ^ L + 1 + x))
    (fun o => hg _) K
  simp only [Option.map_some, Option.map_none] at this
  rw [card_accSet_prime, sum_accSet_prime L k (fun p => g (some p))] at this
  unfold avg
  exact this

end SS.Fast

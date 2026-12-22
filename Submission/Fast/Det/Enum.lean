import Submission.Fast.Checksum.Scheme
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Explicit enumerations of patterns, label indices and sample indices

The machine stores labels and sample indices in arrays, so the order in which the checksum stage draws them must
be explicit: patterns are numbered digit by digit (block `j` is digit `j` in base `Cc³`, the triple `(D, A, E)`
being `E + Cc (A + Cc D)`... as `finProdFinEquiv` lays it out), label indices pattern-major, sample indices
pattern-major.
-/

namespace SS.Fast.Det

open SS.Fast.Checksum

def tripE (d : ℕ) : Fin (Cc d) × Fin (Cc d) × Fin (Cc d) ≃ Fin (Cc d * (Cc d * Cc d)) :=
  (Equiv.prodCongr (Equiv.refl _) finProdFinEquiv).trans finProdFinEquiv

def nPat (q d : ℕ) : ℕ := (Cc d * (Cc d * Cc d)) ^ q

def ePat (q d : ℕ) : Pat q d ≃ Fin (nPat q d) :=
  (Equiv.piCongrRight fun _ => tripE d).trans finFunctionFinEquiv

def nLI (q d : ℕ) : ℕ := nPat q d * (Rmax d * (q * d))

def eLI (q d : ℕ) : LI q d ≃ Fin (nLI q d) :=
  (Equiv.prodCongr (ePat q d) ((Equiv.prodCongr (Equiv.refl _) finProdFinEquiv).trans finProdFinEquiv)).trans
    finProdFinEquiv

def eIdx (q d N : ℕ) : Pat q d × Fin N ≃ Fin (nPat q d * N) :=
  (Equiv.prodCongr (ePat q d) (Equiv.refl _)).trans finProdFinEquiv

theorem card_Pat_eq (q d : ℕ) : Fintype.card (Pat q d) = nPat q d := by
  rw [Fintype.card_congr (ePat q d), Fintype.card_fin]

theorem card_LI_eq (q d : ℕ) : Fintype.card (LI q d) = nLI q d := by
  rw [Fintype.card_congr (eLI q d), Fintype.card_fin]

theorem card_Idx_eq (q d N : ℕ) : Fintype.card (Pat q d × Fin N) = nPat q d * N := by
  rw [Fintype.card_congr (eIdx q d N), Fintype.card_fin]

end SS.Fast.Det

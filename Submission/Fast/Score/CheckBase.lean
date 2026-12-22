import Submission.Fast.Score.Data

/-! Shared definitions for low-RAM parallel kernel checks of the sub-0.49 score certificate.
Zero Mathlib imports (`Init` only) to stay well within the verifier's 14 GiB cgroup limit. -/

namespace SS.Fast.Score

def rowAt (r : Nat) : Bool :=
  rowOk r ((Dtnn.getD r 0 : Int) - 2 ^ 24) ((Atnn.getD r 0 : Int) - 2 ^ 24)
    ((Etnn.getD r 0 : Int) - 2 ^ 24) ((ljn.getD r 0 : Int) - 2 ^ 24) (hiL.getD r 0)
    ((R1n.getD r 0 : Int) - 2 ^ 24) ((R2n.getD r 0 : Int) - 2 ^ 24)

def rowsListOk (r : Nat) :
    List Nat → List Nat → List Nat → List Nat → List Nat → List Nat → List Nat → Bool
  | d :: ds, a :: as, e :: es, l :: ls, h :: hs, r1 :: r1s, r2 :: r2s =>
    rowOk r ((d : Int) - 2 ^ 24) ((a : Int) - 2 ^ 24) ((e : Int) - 2 ^ 24)
      ((l : Int) - 2 ^ 24) h ((r1 : Int) - 2 ^ 24) ((r2 : Int) - 2 ^ 24) &&
    rowsListOk (r + 1) ds as es ls hs r1s r2s
  | [], [], [], [], [], [], [] => true
  | _, _, _, _, _, _, _ => false

def rowChunk8 (i : Nat) : Bool :=
  let r0 := 8 * i
  rowsListOk r0 ((Dtnn.drop r0).take 8) ((Atnn.drop r0).take 8) ((Etnn.drop r0).take 8)
    ((ljn.drop r0).take 8) ((hiL.drop r0).take 8) ((R1n.drop r0).take 8) ((R2n.drop r0).take 8)

def pow512At (i : Nat) : Bool :=
  powOk (16 * ((kFn.getD i 0 : Int) - 2 ^ 24)) (loF.getD i 0) &&
  powOk (16 * ((kGn.getD i 0 : Int) - 2 ^ 24)) (loG.getD i 0) &&
  powOk ((wF0n.getD i 0 : Int) - 2 ^ 24) (loWF0.getD i 0) &&
  powOk ((wF1n.getD i 0 : Int) - 2 ^ 24) (loWF1.getD i 0) &&
  powOk ((wF2n.getD i 0 : Int) - 2 ^ 24) (loWF2.getD i 0) &&
  powOk ((wF3n.getD i 0 : Int) - 2 ^ 24) (loWF3.getD i 0) &&
  powOk ((wGn.getD i 0 : Int) - 2 ^ 24) (loWG.getD i 0)

def pow2048At (r : Nat) : Bool :=
  powHi ((R1n.getD r 0 : Int) - 2 ^ 24) (h1.getD r 0) &&
  powHi ((R2n.getD r 0 : Int) - 2 ^ 24) (h2.getD r 0)

theorem rowsListOk_getD :
    ∀ (ds as es ls hs r1s r2s : List Nat) (r0 k : Nat),
      rowsListOk r0 ds as es ls hs r1s r2s = true → k < ds.length →
      rowOk (r0 + k) ((ds.getD k 0 : Int) - 2 ^ 24) ((as.getD k 0 : Int) - 2 ^ 24)
        ((es.getD k 0 : Int) - 2 ^ 24) ((ls.getD k 0 : Int) - 2 ^ 24) (hs.getD k 0)
        ((r1s.getD k 0 : Int) - 2 ^ 24) ((r2s.getD k 0 : Int) - 2 ^ 24) = true := by
  intro ds
  induction ds with
  | nil => intro _ _ _ _ _ _ _ _ _ hk; simp at hk
  | cons d ds ih =>
    intro as es ls hs r1s r2s r0 k h hk
    cases as with
    | nil => simp [rowsListOk] at h
    | cons a as =>
      cases es with
      | nil => simp [rowsListOk] at h
      | cons e es =>
        cases ls with
        | nil => simp [rowsListOk] at h
        | cons l ls =>
          cases hs with
          | nil => simp [rowsListOk] at h
          | cons hd hs =>
            cases r1s with
            | nil => simp [rowsListOk] at h
            | cons r1 r1s =>
              cases r2s with
              | nil => simp [rowsListOk] at h
              | cons r2 r2s =>
                simp only [rowsListOk, Bool.and_eq_true] at h
                cases k with
                | zero => simpa using h.1
                | succ k =>
                  have hk' : k < ds.length := by simpa using hk
                  have hrec := ih as es ls hs r1s r2s (r0 + 1) k h.2 hk'
                  have heq : r0 + 1 + k = r0 + (k + 1) := by omega
                  rw [heq] at hrec
                  simpa using hrec

theorem drop_take_getD (l : List Nat) (r0 len k : Nat) (hk : k < len) :
    ((l.drop r0).take len).getD k 0 = l.getD (r0 + k) 0 := by
  simp [List.getD, List.getElem?_drop, hk]

end SS.Fast.Score

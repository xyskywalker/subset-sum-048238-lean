import Submission.Fast.Score.Data
import Mathlib.Data.List.Rotate
import Mathlib.Data.List.GetD
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! Reading the rows of the score certificate as finite sums over 512-arcs,
and proving equivalence with the fast single-pass raw-`ℕ` accumulator `rowSums`. -/

open Finset

namespace SS.Fast.Score

/-- Entry `b` of row `r` (`j = r / 4`, `t = r % 4`), read off the tables directly. -/
def entry (r b : ℕ) : RowE :=
  let j := r / 4
  let t := r % 4
  ((wFt t).getD ((b + j) % 512) 0, (loWFt t).getD ((b + j) % 512) 0,
    kF.getD ((b + j) % 512) 0, kF.getD ((b + (j + 1)) % 512) 0,
    wG.getD b 0, loWG.getD b 0, kG.getD b 0)

theorem map_range_sum {β : Type*} [AddCommMonoid β] (f : ℕ → β) :
    ∀ n, ((List.range n).map f).sum = ∑ b ∈ range n, f b
  | 0 => by simp
  | n + 1 => by rw [List.range_succ, List.map_append, List.sum_append, map_range_sum f n, sum_range_succ]; simp

theorem getElem_rot {α : Type*} (l : List α) (j b : ℕ) (hb : b < (l.rotate j).length) :
    (l.rotate j)[b] = l[(b + j) % l.length]'(Nat.mod_lt _ (by
      simp only [List.length_rotate] at hb; omega)) := List.getElem_rotate ..

theorem getD_eq {α : Type*} (l : List α) (d : α) (i : ℕ) (h : i < l.length) : l.getD i d = l[i] := by
  rw [List.getD_eq_getElem]

theorem rot512_eq_rotate {α : Type} (l : List α) (hl : l.length = 512) (j : ℕ) :
    rot512 l j = l.rotate j := by
  unfold rot512
  apply List.ext_getElem
  · simp [hl]; omega
  · intro b hb1 hb2
    have hb : b < 512 := by simp [hl] at hb2; exact hb2
    have hm : j % 512 < 512 := Nat.mod_lt j (by omega)
    rw [List.getElem_rotate]
    simp only [hl]
    rw [List.getElem_append]
    have hmod : (b + j) % 512 = (b + j % 512) % 512 := by simp [Nat.add_mod]
    split_ifs with hlt
    · rw [List.getElem_drop]
      simp only [List.length_drop, hl] at hlt
      congr 1; omega
    · rw [List.getElem_take]
      simp only [List.length_drop, hl] at hlt ⊢
      congr 1; omega

theorem row_eq (hw : ∀ t, (wFt t).length = 512) (hlw : ∀ t, (loWFt t).length = 512)
    (hk : kF.length = 512) (hwg : wG.length = 512) (hlwg : loWG.length = 512)
    (hkg : kG.length = 512) (r : ℕ) : row r = (List.range 512).map (entry r) := by
  have hwt := hw (r % 4)
  have hlwt := hlw (r % 4)
  have hrow : row r =
      List.zipWith (fun a b => (a, b)) ((wFt (r % 4)).rotate (r / 4))
        (List.zipWith (fun a b => (a, b)) ((loWFt (r % 4)).rotate (r / 4))
          (List.zipWith (fun a b => (a, b)) (kF.rotate (r / 4))
            (List.zipWith (fun a b => (a, b)) (kF.rotate (r / 4 + 1))
              (List.zipWith (fun a b => (a, b)) wG (List.zip loWG kG))))) := by
    unfold row; dsimp only
    rw [rot512_eq_rotate _ hwt, rot512_eq_rotate _ hlwt, rot512_eq_rotate _ hk, rot512_eq_rotate _ hk]
  rw [hrow]
  apply List.ext_getElem
  · simp [hwt, hlwt, hk, hwg, hlwg, hkg]
  · intro b h1 h2
    have hb : b < 512 := by simpa using h2
    simp only [List.getElem_zipWith, List.getElem_zip, List.getElem_map, List.getElem_range,
      getElem_rot, entry]
    rw [getD_eq (wFt (r % 4)) _ _ (by rw [hwt]; exact Nat.mod_lt _ (by omega)),
      getD_eq (loWFt (r % 4)) _ _ (by rw [hlwt]; exact Nat.mod_lt _ (by omega)),
      getD_eq kF _ _ (by rw [hk]; exact Nat.mod_lt _ (by omega)),
      getD_eq kF _ _ (by rw [hk]; exact Nat.mod_lt _ (by omega)),
      getD_eq wG _ _ (by rw [hwg]; exact hb),
      getD_eq loWG _ _ (by rw [hlwg]; exact hb),
      getD_eq kG _ _ (by rw [hkg]; exact hb)]
    simp only [hwt, hlwt, hk]

theorem nsum_row (hw : ∀ t, (wFt t).length = 512) (hlw : ∀ t, (loWFt t).length = 512)
    (hk : kF.length = 512) (hwg : wG.length = 512) (hlwg : loWG.length = 512)
    (hkg : kG.length = 512) (r : ℕ) (g : RowE → ℕ) :
    nsum (row r) g = ∑ b ∈ range 512, g (entry r b) := by
  rw [nsum, row_eq hw hlw hk hwg hlwg hkg, List.map_map, map_range_sum]; rfl

/-! Equivalence between `goRowK` / `rowOk` and `nsum (row r)`. -/

private def mapSub24 (l : List ℕ) : List ℤ := l.map fun (n : ℕ) => (n : ℤ) - 2 ^ 24

private theorem mapSub24_eq_flatMap (l : List ℕ) :
    mapSub24 l = (l.flatMap fun (a : ℕ) => [(a : ℤ)]).map fun n : ℤ => n - 2 ^ 24 := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [List.flatMap_cons, List.singleton_append, List.map_cons, mapSub24] at ih ⊢
    rw [ih]

private theorem mapSub24_rot512 (l : List ℕ) (j : ℕ) :
    mapSub24 (rot512 l j) = rot512 (mapSub24 l) j := by
  unfold mapSub24 rot512; rw [List.map_append, List.map_drop, List.map_take]

private def mkRowL (wfs lwfs kf0s kf1s wgs lwgs kgs : List ℕ) : List RowE :=
  List.zipWith (fun a b => (a, b)) (mapSub24 wfs)
    (List.zipWith (fun a b => (a, b)) lwfs
      (List.zipWith (fun a b => (a, b)) (mapSub24 kf0s)
        (List.zipWith (fun a b => (a, b)) (mapSub24 kf1s)
          (List.zipWith (fun a b => (a, b)) (mapSub24 wgs)
            (List.zip lwgs (mapSub24 kgs))))))

private theorem toNat_sub24 (n : ℕ) :
    ((n : ℤ) - 2 ^ 24).toNat = if 16777216 ≤ n then n - 16777216 else 0 := by
  split_ifs <;> omega

private theorem toNat_neg_sub24 (n : ℕ) :
    (-((n : ℤ) - 2 ^ 24)).toNat = if n < 16777216 then 16777216 - n else 0 := by
  split_ifs <;> omega

private theorem toNat_sub25 (a b : ℕ) :
    (((a : ℤ) - 2 ^ 24) + ((b : ℤ) - 2 ^ 24)).toNat = if 33554432 ≤ a + b then a + b - 33554432 else 0 := by
  split_ifs <;> omega

private theorem toNat_neg_sub25 (a b : ℕ) :
    (-(((a : ℤ) - 2 ^ 24) + ((b : ℤ) - 2 ^ 24))).toNat = if a + b < 33554432 then 33554432 - (a + b) else 0 := by
  split_ifs <;> omega

private theorem goRowK_eq {α : Type} (k : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → α) :
    ∀ (wfs lwfs kf0s kf1s wgs lwgs kgs : List ℕ)
    (sl sh ph nl a0l a0h a1l a1h el eh : ℕ),
    goRowK k wfs lwfs kf0s kf1s wgs lwgs kgs sl sh ph nl a0l a0h a1l a1h el eh =
      k (sl + nsum (mkRowL wfs lwfs kf0s kf1s wgs lwgs kgs) wlo)
        (sh + nsum (mkRowL wfs lwfs kf0s kf1s wgs lwgs kgs) whi)
        (ph + nsum (mkRowL wfs lwfs kf0s kf1s wgs lwgs kgs) (fun e => whi e * (tau e).toNat))
        (nl + nsum (mkRowL wfs lwfs kf0s kf1s wgs lwgs kgs) (fun e => wlo e * (-tau e).toNat))
        (a0l + nsum (mkRowL wfs lwfs kf0s kf1s wgs lwgs kgs) (fun e => wlo e * (eKF0 e).toNat))
        (a0h + nsum (mkRowL wfs lwfs kf0s kf1s wgs lwgs kgs) (fun e => whi e * (-eKF0 e).toNat))
        (a1l + nsum (mkRowL wfs lwfs kf0s kf1s wgs lwgs kgs) (fun e => wlo e * (eKF1 e).toNat))
        (a1h + nsum (mkRowL wfs lwfs kf0s kf1s wgs lwgs kgs) (fun e => whi e * (-eKF1 e).toNat))
        (el + nsum (mkRowL wfs lwfs kf0s kf1s wgs lwgs kgs) (fun e => wlo e * (eKG e).toNat))
        (eh + nsum (mkRowL wfs lwfs kf0s kf1s wgs lwgs kgs) (fun e => whi e * (-eKG e).toNat))
  | wf :: wfs, lwf :: lwfs, kf0 :: kf0s, kf1 :: kf1s, wg :: wgs, lwg :: lwgs, kg :: kgs,
    sl, sh, ph, nl, a0l, a0h, a1l, a1h, el, eh => by
    simp only [goRowK]
    rw [goRowK_eq k wfs lwfs kf0s kf1s wgs lwgs kgs]
    have hcons : mkRowL (wf :: wfs) (lwf :: lwfs) (kf0 :: kf0s) (kf1 :: kf1s) (wg :: wgs) (lwg :: lwgs) (kg :: kgs) =
        (((wf : ℤ) - 2 ^ 24), lwf, ((kf0 : ℤ) - 2 ^ 24), ((kf1 : ℤ) - 2 ^ 24),
          ((wg : ℤ) - 2 ^ 24), lwg, ((kg : ℤ) - 2 ^ 24)) :: mkRowL wfs lwfs kf0s kf1s wgs lwgs kgs := rfl
    rw [hcons]
    simp only [nsum, List.map_cons, List.sum_cons, wlo, whi, tau, eKF0, eKF1, eKG,
      toNat_sub25, toNat_neg_sub25, toNat_sub24, toNat_neg_sub24]
    congr 1 <;> first | omega | (split_ifs <;> omega)
  | [], _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => by simp [goRowK, mkRowL, mapSub24, nsum]
  | _ :: _, [], _, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => by simp [goRowK, mkRowL, mapSub24, nsum]
  | _ :: _, _ :: _, [], _, _, _, _, _, _, _, _, _, _, _, _, _, _ => by simp [goRowK, mkRowL, mapSub24, nsum]
  | _ :: _, _ :: _, _ :: _, [], _, _, _, _, _, _, _, _, _, _, _, _, _ => by simp [goRowK, mkRowL, mapSub24, nsum]
  | _ :: _, _ :: _, _ :: _, _ :: _, [], _, _, _, _, _, _, _, _, _, _, _, _ => by simp [goRowK, mkRowL, mapSub24, nsum]
  | _ :: _, _ :: _, _ :: _, _ :: _, _ :: _, [], _, _, _, _, _, _, _, _, _, _, _ => by simp [goRowK, mkRowL, mapSub24, nsum]
  | _ :: _, _ :: _, _ :: _, _ :: _, _ :: _, _ :: _, [], _, _, _, _, _, _, _, _, _, _ => by simp [goRowK, mkRowL, mapSub24, nsum]

theorem wFt_eq_map (t : ℕ) :
    wFt t = ((wFnt t).flatMap fun (a : ℕ) => [(a : ℤ)]).map fun n : ℤ => n - 2 ^ 24 := by
  match t with
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl
  | _ + 3 => rfl

theorem rowOk_eq (r : ℕ) (Dn An En l : ℤ) (hL : ℕ) (r1 r2 : ℤ) :
    rowOk r Dn An En l hL r1 r2 =
      checkRowZ (r % 4) Dn An En l hL r1 r2
        (nsum (row r) wlo) (nsum (row r) whi)
        (nsum (row r) fun e => whi e * (tau e).toNat) (nsum (row r) fun e => wlo e * (-tau e).toNat)
        (nsum (row r) fun e => wlo e * (eKF0 e).toNat) (nsum (row r) fun e => whi e * (-eKF0 e).toNat)
        (nsum (row r) fun e => wlo e * (eKF1 e).toNat) (nsum (row r) fun e => whi e * (-eKF1 e).toNat)
        (nsum (row r) fun e => wlo e * (eKG e).toNat) (nsum (row r) fun e => whi e * (-eKG e).toNat) := by
  unfold rowOk
  rw [goRowK_eq]
  have hmk : mkRowL (rot512 (wFnt (r % 4)) (r / 4)) (rot512 (loWFt (r % 4)) (r / 4))
      (rot512 kFn (r / 4)) (rot512 kFn (r / 4 + 1)) wGn loWG kGn = row r := by
    simp only [mkRowL, row, wFt_eq_map, kF, wG, kG, ← mapSub24_eq_flatMap, mapSub24_rot512]
  simp only [hmk, zero_add]

end SS.Fast.Score

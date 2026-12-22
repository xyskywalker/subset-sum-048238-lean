import Submission.Fast.Score.CheckBase

/-! Parallel kernel row checks (part 0/4: rows 0..511, zero Mathlib). -/

namespace SS.Fast.Score

set_option maxRecDepth 200000

theorem rowChunk8_0 : rowChunk8 0 = true := by decide +kernel
theorem rowChunk8_1 : rowChunk8 1 = true := by decide +kernel
theorem rowChunk8_2 : rowChunk8 2 = true := by decide +kernel
theorem rowChunk8_3 : rowChunk8 3 = true := by decide +kernel
theorem rowChunk8_4 : rowChunk8 4 = true := by decide +kernel
theorem rowChunk8_5 : rowChunk8 5 = true := by decide +kernel
theorem rowChunk8_6 : rowChunk8 6 = true := by decide +kernel
theorem rowChunk8_7 : rowChunk8 7 = true := by decide +kernel
theorem rowChunk8_8 : rowChunk8 8 = true := by decide +kernel
theorem rowChunk8_9 : rowChunk8 9 = true := by decide +kernel
theorem rowChunk8_10 : rowChunk8 10 = true := by decide +kernel
theorem rowChunk8_11 : rowChunk8 11 = true := by decide +kernel
theorem rowChunk8_12 : rowChunk8 12 = true := by decide +kernel
theorem rowChunk8_13 : rowChunk8 13 = true := by decide +kernel
theorem rowChunk8_14 : rowChunk8 14 = true := by decide +kernel
theorem rowChunk8_15 : rowChunk8 15 = true := by decide +kernel
theorem rowChunk8_16 : rowChunk8 16 = true := by decide +kernel
theorem rowChunk8_17 : rowChunk8 17 = true := by decide +kernel
theorem rowChunk8_18 : rowChunk8 18 = true := by decide +kernel
theorem rowChunk8_19 : rowChunk8 19 = true := by decide +kernel
theorem rowChunk8_20 : rowChunk8 20 = true := by decide +kernel
theorem rowChunk8_21 : rowChunk8 21 = true := by decide +kernel
theorem rowChunk8_22 : rowChunk8 22 = true := by decide +kernel
theorem rowChunk8_23 : rowChunk8 23 = true := by decide +kernel
theorem rowChunk8_24 : rowChunk8 24 = true := by decide +kernel
theorem rowChunk8_25 : rowChunk8 25 = true := by decide +kernel
theorem rowChunk8_26 : rowChunk8 26 = true := by decide +kernel
theorem rowChunk8_27 : rowChunk8 27 = true := by decide +kernel
theorem rowChunk8_28 : rowChunk8 28 = true := by decide +kernel
theorem rowChunk8_29 : rowChunk8 29 = true := by decide +kernel
theorem rowChunk8_30 : rowChunk8 30 = true := by decide +kernel
theorem rowChunk8_31 : rowChunk8 31 = true := by decide +kernel
theorem rowChunk8_32 : rowChunk8 32 = true := by decide +kernel
theorem rowChunk8_33 : rowChunk8 33 = true := by decide +kernel
theorem rowChunk8_34 : rowChunk8 34 = true := by decide +kernel
theorem rowChunk8_35 : rowChunk8 35 = true := by decide +kernel
theorem rowChunk8_36 : rowChunk8 36 = true := by decide +kernel
theorem rowChunk8_37 : rowChunk8 37 = true := by decide +kernel
theorem rowChunk8_38 : rowChunk8 38 = true := by decide +kernel
theorem rowChunk8_39 : rowChunk8 39 = true := by decide +kernel
theorem rowChunk8_40 : rowChunk8 40 = true := by decide +kernel
theorem rowChunk8_41 : rowChunk8 41 = true := by decide +kernel
theorem rowChunk8_42 : rowChunk8 42 = true := by decide +kernel
theorem rowChunk8_43 : rowChunk8 43 = true := by decide +kernel
theorem rowChunk8_44 : rowChunk8 44 = true := by decide +kernel
theorem rowChunk8_45 : rowChunk8 45 = true := by decide +kernel
theorem rowChunk8_46 : rowChunk8 46 = true := by decide +kernel
theorem rowChunk8_47 : rowChunk8 47 = true := by decide +kernel
theorem rowChunk8_48 : rowChunk8 48 = true := by decide +kernel
theorem rowChunk8_49 : rowChunk8 49 = true := by decide +kernel
theorem rowChunk8_50 : rowChunk8 50 = true := by decide +kernel
theorem rowChunk8_51 : rowChunk8 51 = true := by decide +kernel
theorem rowChunk8_52 : rowChunk8 52 = true := by decide +kernel
theorem rowChunk8_53 : rowChunk8 53 = true := by decide +kernel
theorem rowChunk8_54 : rowChunk8 54 = true := by decide +kernel
theorem rowChunk8_55 : rowChunk8 55 = true := by decide +kernel
theorem rowChunk8_56 : rowChunk8 56 = true := by decide +kernel
theorem rowChunk8_57 : rowChunk8 57 = true := by decide +kernel
theorem rowChunk8_58 : rowChunk8 58 = true := by decide +kernel
theorem rowChunk8_59 : rowChunk8 59 = true := by decide +kernel
theorem rowChunk8_60 : rowChunk8 60 = true := by decide +kernel
theorem rowChunk8_61 : rowChunk8 61 = true := by decide +kernel
theorem rowChunk8_62 : rowChunk8 62 = true := by decide +kernel
theorem rowChunk8_63 : rowChunk8 63 = true := by decide +kernel

theorem rowChunk8_part_0 (j : Nat) (hj : j < 64) : rowChunk8 j = true := by
  match j with
  | 0 => exact rowChunk8_0
  | 1 => exact rowChunk8_1
  | 2 => exact rowChunk8_2
  | 3 => exact rowChunk8_3
  | 4 => exact rowChunk8_4
  | 5 => exact rowChunk8_5
  | 6 => exact rowChunk8_6
  | 7 => exact rowChunk8_7
  | 8 => exact rowChunk8_8
  | 9 => exact rowChunk8_9
  | 10 => exact rowChunk8_10
  | 11 => exact rowChunk8_11
  | 12 => exact rowChunk8_12
  | 13 => exact rowChunk8_13
  | 14 => exact rowChunk8_14
  | 15 => exact rowChunk8_15
  | 16 => exact rowChunk8_16
  | 17 => exact rowChunk8_17
  | 18 => exact rowChunk8_18
  | 19 => exact rowChunk8_19
  | 20 => exact rowChunk8_20
  | 21 => exact rowChunk8_21
  | 22 => exact rowChunk8_22
  | 23 => exact rowChunk8_23
  | 24 => exact rowChunk8_24
  | 25 => exact rowChunk8_25
  | 26 => exact rowChunk8_26
  | 27 => exact rowChunk8_27
  | 28 => exact rowChunk8_28
  | 29 => exact rowChunk8_29
  | 30 => exact rowChunk8_30
  | 31 => exact rowChunk8_31
  | 32 => exact rowChunk8_32
  | 33 => exact rowChunk8_33
  | 34 => exact rowChunk8_34
  | 35 => exact rowChunk8_35
  | 36 => exact rowChunk8_36
  | 37 => exact rowChunk8_37
  | 38 => exact rowChunk8_38
  | 39 => exact rowChunk8_39
  | 40 => exact rowChunk8_40
  | 41 => exact rowChunk8_41
  | 42 => exact rowChunk8_42
  | 43 => exact rowChunk8_43
  | 44 => exact rowChunk8_44
  | 45 => exact rowChunk8_45
  | 46 => exact rowChunk8_46
  | 47 => exact rowChunk8_47
  | 48 => exact rowChunk8_48
  | 49 => exact rowChunk8_49
  | 50 => exact rowChunk8_50
  | 51 => exact rowChunk8_51
  | 52 => exact rowChunk8_52
  | 53 => exact rowChunk8_53
  | 54 => exact rowChunk8_54
  | 55 => exact rowChunk8_55
  | 56 => exact rowChunk8_56
  | 57 => exact rowChunk8_57
  | 58 => exact rowChunk8_58
  | 59 => exact rowChunk8_59
  | 60 => exact rowChunk8_60
  | 61 => exact rowChunk8_61
  | 62 => exact rowChunk8_62
  | 63 => exact rowChunk8_63
  | _ + 64 => omega

end SS.Fast.Score

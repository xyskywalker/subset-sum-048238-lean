import Submission.Fast.Score.CheckBase

/-! Parallel kernel row checks (part 1/4: rows 512..1023, zero Mathlib). -/

namespace SS.Fast.Score

set_option maxRecDepth 200000

theorem rowChunk8_64 : rowChunk8 64 = true := by decide +kernel
theorem rowChunk8_65 : rowChunk8 65 = true := by decide +kernel
theorem rowChunk8_66 : rowChunk8 66 = true := by decide +kernel
theorem rowChunk8_67 : rowChunk8 67 = true := by decide +kernel
theorem rowChunk8_68 : rowChunk8 68 = true := by decide +kernel
theorem rowChunk8_69 : rowChunk8 69 = true := by decide +kernel
theorem rowChunk8_70 : rowChunk8 70 = true := by decide +kernel
theorem rowChunk8_71 : rowChunk8 71 = true := by decide +kernel
theorem rowChunk8_72 : rowChunk8 72 = true := by decide +kernel
theorem rowChunk8_73 : rowChunk8 73 = true := by decide +kernel
theorem rowChunk8_74 : rowChunk8 74 = true := by decide +kernel
theorem rowChunk8_75 : rowChunk8 75 = true := by decide +kernel
theorem rowChunk8_76 : rowChunk8 76 = true := by decide +kernel
theorem rowChunk8_77 : rowChunk8 77 = true := by decide +kernel
theorem rowChunk8_78 : rowChunk8 78 = true := by decide +kernel
theorem rowChunk8_79 : rowChunk8 79 = true := by decide +kernel
theorem rowChunk8_80 : rowChunk8 80 = true := by decide +kernel
theorem rowChunk8_81 : rowChunk8 81 = true := by decide +kernel
theorem rowChunk8_82 : rowChunk8 82 = true := by decide +kernel
theorem rowChunk8_83 : rowChunk8 83 = true := by decide +kernel
theorem rowChunk8_84 : rowChunk8 84 = true := by decide +kernel
theorem rowChunk8_85 : rowChunk8 85 = true := by decide +kernel
theorem rowChunk8_86 : rowChunk8 86 = true := by decide +kernel
theorem rowChunk8_87 : rowChunk8 87 = true := by decide +kernel
theorem rowChunk8_88 : rowChunk8 88 = true := by decide +kernel
theorem rowChunk8_89 : rowChunk8 89 = true := by decide +kernel
theorem rowChunk8_90 : rowChunk8 90 = true := by decide +kernel
theorem rowChunk8_91 : rowChunk8 91 = true := by decide +kernel
theorem rowChunk8_92 : rowChunk8 92 = true := by decide +kernel
theorem rowChunk8_93 : rowChunk8 93 = true := by decide +kernel
theorem rowChunk8_94 : rowChunk8 94 = true := by decide +kernel
theorem rowChunk8_95 : rowChunk8 95 = true := by decide +kernel
theorem rowChunk8_96 : rowChunk8 96 = true := by decide +kernel
theorem rowChunk8_97 : rowChunk8 97 = true := by decide +kernel
theorem rowChunk8_98 : rowChunk8 98 = true := by decide +kernel
theorem rowChunk8_99 : rowChunk8 99 = true := by decide +kernel
theorem rowChunk8_100 : rowChunk8 100 = true := by decide +kernel
theorem rowChunk8_101 : rowChunk8 101 = true := by decide +kernel
theorem rowChunk8_102 : rowChunk8 102 = true := by decide +kernel
theorem rowChunk8_103 : rowChunk8 103 = true := by decide +kernel
theorem rowChunk8_104 : rowChunk8 104 = true := by decide +kernel
theorem rowChunk8_105 : rowChunk8 105 = true := by decide +kernel
theorem rowChunk8_106 : rowChunk8 106 = true := by decide +kernel
theorem rowChunk8_107 : rowChunk8 107 = true := by decide +kernel
theorem rowChunk8_108 : rowChunk8 108 = true := by decide +kernel
theorem rowChunk8_109 : rowChunk8 109 = true := by decide +kernel
theorem rowChunk8_110 : rowChunk8 110 = true := by decide +kernel
theorem rowChunk8_111 : rowChunk8 111 = true := by decide +kernel
theorem rowChunk8_112 : rowChunk8 112 = true := by decide +kernel
theorem rowChunk8_113 : rowChunk8 113 = true := by decide +kernel
theorem rowChunk8_114 : rowChunk8 114 = true := by decide +kernel
theorem rowChunk8_115 : rowChunk8 115 = true := by decide +kernel
theorem rowChunk8_116 : rowChunk8 116 = true := by decide +kernel
theorem rowChunk8_117 : rowChunk8 117 = true := by decide +kernel
theorem rowChunk8_118 : rowChunk8 118 = true := by decide +kernel
theorem rowChunk8_119 : rowChunk8 119 = true := by decide +kernel
theorem rowChunk8_120 : rowChunk8 120 = true := by decide +kernel
theorem rowChunk8_121 : rowChunk8 121 = true := by decide +kernel
theorem rowChunk8_122 : rowChunk8 122 = true := by decide +kernel
theorem rowChunk8_123 : rowChunk8 123 = true := by decide +kernel
theorem rowChunk8_124 : rowChunk8 124 = true := by decide +kernel
theorem rowChunk8_125 : rowChunk8 125 = true := by decide +kernel
theorem rowChunk8_126 : rowChunk8 126 = true := by decide +kernel
theorem rowChunk8_127 : rowChunk8 127 = true := by decide +kernel

theorem rowChunk8_part_1 (j : Nat) (hj : j < 64) : rowChunk8 (64 * 1 + j) = true := by
  match j with
  | 0 => exact rowChunk8_64
  | 1 => exact rowChunk8_65
  | 2 => exact rowChunk8_66
  | 3 => exact rowChunk8_67
  | 4 => exact rowChunk8_68
  | 5 => exact rowChunk8_69
  | 6 => exact rowChunk8_70
  | 7 => exact rowChunk8_71
  | 8 => exact rowChunk8_72
  | 9 => exact rowChunk8_73
  | 10 => exact rowChunk8_74
  | 11 => exact rowChunk8_75
  | 12 => exact rowChunk8_76
  | 13 => exact rowChunk8_77
  | 14 => exact rowChunk8_78
  | 15 => exact rowChunk8_79
  | 16 => exact rowChunk8_80
  | 17 => exact rowChunk8_81
  | 18 => exact rowChunk8_82
  | 19 => exact rowChunk8_83
  | 20 => exact rowChunk8_84
  | 21 => exact rowChunk8_85
  | 22 => exact rowChunk8_86
  | 23 => exact rowChunk8_87
  | 24 => exact rowChunk8_88
  | 25 => exact rowChunk8_89
  | 26 => exact rowChunk8_90
  | 27 => exact rowChunk8_91
  | 28 => exact rowChunk8_92
  | 29 => exact rowChunk8_93
  | 30 => exact rowChunk8_94
  | 31 => exact rowChunk8_95
  | 32 => exact rowChunk8_96
  | 33 => exact rowChunk8_97
  | 34 => exact rowChunk8_98
  | 35 => exact rowChunk8_99
  | 36 => exact rowChunk8_100
  | 37 => exact rowChunk8_101
  | 38 => exact rowChunk8_102
  | 39 => exact rowChunk8_103
  | 40 => exact rowChunk8_104
  | 41 => exact rowChunk8_105
  | 42 => exact rowChunk8_106
  | 43 => exact rowChunk8_107
  | 44 => exact rowChunk8_108
  | 45 => exact rowChunk8_109
  | 46 => exact rowChunk8_110
  | 47 => exact rowChunk8_111
  | 48 => exact rowChunk8_112
  | 49 => exact rowChunk8_113
  | 50 => exact rowChunk8_114
  | 51 => exact rowChunk8_115
  | 52 => exact rowChunk8_116
  | 53 => exact rowChunk8_117
  | 54 => exact rowChunk8_118
  | 55 => exact rowChunk8_119
  | 56 => exact rowChunk8_120
  | 57 => exact rowChunk8_121
  | 58 => exact rowChunk8_122
  | 59 => exact rowChunk8_123
  | 60 => exact rowChunk8_124
  | 61 => exact rowChunk8_125
  | 62 => exact rowChunk8_126
  | 63 => exact rowChunk8_127
  | _ + 64 => omega

end SS.Fast.Score

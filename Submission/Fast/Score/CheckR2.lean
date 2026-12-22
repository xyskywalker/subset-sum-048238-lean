import Submission.Fast.Score.CheckBase

/-! Parallel kernel row checks (part 2/4: rows 1024..1535, zero Mathlib). -/

namespace SS.Fast.Score

set_option maxRecDepth 200000

theorem rowChunk8_128 : rowChunk8 128 = true := by decide +kernel
theorem rowChunk8_129 : rowChunk8 129 = true := by decide +kernel
theorem rowChunk8_130 : rowChunk8 130 = true := by decide +kernel
theorem rowChunk8_131 : rowChunk8 131 = true := by decide +kernel
theorem rowChunk8_132 : rowChunk8 132 = true := by decide +kernel
theorem rowChunk8_133 : rowChunk8 133 = true := by decide +kernel
theorem rowChunk8_134 : rowChunk8 134 = true := by decide +kernel
theorem rowChunk8_135 : rowChunk8 135 = true := by decide +kernel
theorem rowChunk8_136 : rowChunk8 136 = true := by decide +kernel
theorem rowChunk8_137 : rowChunk8 137 = true := by decide +kernel
theorem rowChunk8_138 : rowChunk8 138 = true := by decide +kernel
theorem rowChunk8_139 : rowChunk8 139 = true := by decide +kernel
theorem rowChunk8_140 : rowChunk8 140 = true := by decide +kernel
theorem rowChunk8_141 : rowChunk8 141 = true := by decide +kernel
theorem rowChunk8_142 : rowChunk8 142 = true := by decide +kernel
theorem rowChunk8_143 : rowChunk8 143 = true := by decide +kernel
theorem rowChunk8_144 : rowChunk8 144 = true := by decide +kernel
theorem rowChunk8_145 : rowChunk8 145 = true := by decide +kernel
theorem rowChunk8_146 : rowChunk8 146 = true := by decide +kernel
theorem rowChunk8_147 : rowChunk8 147 = true := by decide +kernel
theorem rowChunk8_148 : rowChunk8 148 = true := by decide +kernel
theorem rowChunk8_149 : rowChunk8 149 = true := by decide +kernel
theorem rowChunk8_150 : rowChunk8 150 = true := by decide +kernel
theorem rowChunk8_151 : rowChunk8 151 = true := by decide +kernel
theorem rowChunk8_152 : rowChunk8 152 = true := by decide +kernel
theorem rowChunk8_153 : rowChunk8 153 = true := by decide +kernel
theorem rowChunk8_154 : rowChunk8 154 = true := by decide +kernel
theorem rowChunk8_155 : rowChunk8 155 = true := by decide +kernel
theorem rowChunk8_156 : rowChunk8 156 = true := by decide +kernel
theorem rowChunk8_157 : rowChunk8 157 = true := by decide +kernel
theorem rowChunk8_158 : rowChunk8 158 = true := by decide +kernel
theorem rowChunk8_159 : rowChunk8 159 = true := by decide +kernel
theorem rowChunk8_160 : rowChunk8 160 = true := by decide +kernel
theorem rowChunk8_161 : rowChunk8 161 = true := by decide +kernel
theorem rowChunk8_162 : rowChunk8 162 = true := by decide +kernel
theorem rowChunk8_163 : rowChunk8 163 = true := by decide +kernel
theorem rowChunk8_164 : rowChunk8 164 = true := by decide +kernel
theorem rowChunk8_165 : rowChunk8 165 = true := by decide +kernel
theorem rowChunk8_166 : rowChunk8 166 = true := by decide +kernel
theorem rowChunk8_167 : rowChunk8 167 = true := by decide +kernel
theorem rowChunk8_168 : rowChunk8 168 = true := by decide +kernel
theorem rowChunk8_169 : rowChunk8 169 = true := by decide +kernel
theorem rowChunk8_170 : rowChunk8 170 = true := by decide +kernel
theorem rowChunk8_171 : rowChunk8 171 = true := by decide +kernel
theorem rowChunk8_172 : rowChunk8 172 = true := by decide +kernel
theorem rowChunk8_173 : rowChunk8 173 = true := by decide +kernel
theorem rowChunk8_174 : rowChunk8 174 = true := by decide +kernel
theorem rowChunk8_175 : rowChunk8 175 = true := by decide +kernel
theorem rowChunk8_176 : rowChunk8 176 = true := by decide +kernel
theorem rowChunk8_177 : rowChunk8 177 = true := by decide +kernel
theorem rowChunk8_178 : rowChunk8 178 = true := by decide +kernel
theorem rowChunk8_179 : rowChunk8 179 = true := by decide +kernel
theorem rowChunk8_180 : rowChunk8 180 = true := by decide +kernel
theorem rowChunk8_181 : rowChunk8 181 = true := by decide +kernel
theorem rowChunk8_182 : rowChunk8 182 = true := by decide +kernel
theorem rowChunk8_183 : rowChunk8 183 = true := by decide +kernel
theorem rowChunk8_184 : rowChunk8 184 = true := by decide +kernel
theorem rowChunk8_185 : rowChunk8 185 = true := by decide +kernel
theorem rowChunk8_186 : rowChunk8 186 = true := by decide +kernel
theorem rowChunk8_187 : rowChunk8 187 = true := by decide +kernel
theorem rowChunk8_188 : rowChunk8 188 = true := by decide +kernel
theorem rowChunk8_189 : rowChunk8 189 = true := by decide +kernel
theorem rowChunk8_190 : rowChunk8 190 = true := by decide +kernel
theorem rowChunk8_191 : rowChunk8 191 = true := by decide +kernel

theorem rowChunk8_part_2 (j : Nat) (hj : j < 64) : rowChunk8 (64 * 2 + j) = true := by
  match j with
  | 0 => exact rowChunk8_128
  | 1 => exact rowChunk8_129
  | 2 => exact rowChunk8_130
  | 3 => exact rowChunk8_131
  | 4 => exact rowChunk8_132
  | 5 => exact rowChunk8_133
  | 6 => exact rowChunk8_134
  | 7 => exact rowChunk8_135
  | 8 => exact rowChunk8_136
  | 9 => exact rowChunk8_137
  | 10 => exact rowChunk8_138
  | 11 => exact rowChunk8_139
  | 12 => exact rowChunk8_140
  | 13 => exact rowChunk8_141
  | 14 => exact rowChunk8_142
  | 15 => exact rowChunk8_143
  | 16 => exact rowChunk8_144
  | 17 => exact rowChunk8_145
  | 18 => exact rowChunk8_146
  | 19 => exact rowChunk8_147
  | 20 => exact rowChunk8_148
  | 21 => exact rowChunk8_149
  | 22 => exact rowChunk8_150
  | 23 => exact rowChunk8_151
  | 24 => exact rowChunk8_152
  | 25 => exact rowChunk8_153
  | 26 => exact rowChunk8_154
  | 27 => exact rowChunk8_155
  | 28 => exact rowChunk8_156
  | 29 => exact rowChunk8_157
  | 30 => exact rowChunk8_158
  | 31 => exact rowChunk8_159
  | 32 => exact rowChunk8_160
  | 33 => exact rowChunk8_161
  | 34 => exact rowChunk8_162
  | 35 => exact rowChunk8_163
  | 36 => exact rowChunk8_164
  | 37 => exact rowChunk8_165
  | 38 => exact rowChunk8_166
  | 39 => exact rowChunk8_167
  | 40 => exact rowChunk8_168
  | 41 => exact rowChunk8_169
  | 42 => exact rowChunk8_170
  | 43 => exact rowChunk8_171
  | 44 => exact rowChunk8_172
  | 45 => exact rowChunk8_173
  | 46 => exact rowChunk8_174
  | 47 => exact rowChunk8_175
  | 48 => exact rowChunk8_176
  | 49 => exact rowChunk8_177
  | 50 => exact rowChunk8_178
  | 51 => exact rowChunk8_179
  | 52 => exact rowChunk8_180
  | 53 => exact rowChunk8_181
  | 54 => exact rowChunk8_182
  | 55 => exact rowChunk8_183
  | 56 => exact rowChunk8_184
  | 57 => exact rowChunk8_185
  | 58 => exact rowChunk8_186
  | 59 => exact rowChunk8_187
  | 60 => exact rowChunk8_188
  | 61 => exact rowChunk8_189
  | 62 => exact rowChunk8_190
  | 63 => exact rowChunk8_191
  | _ + 64 => omega

end SS.Fast.Score

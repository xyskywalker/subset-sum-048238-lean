import Submission.Fast.Score.CheckBase

/-! Parallel kernel row checks (part 3/4: rows 1536..2047, zero Mathlib). -/

namespace SS.Fast.Score

set_option maxRecDepth 200000

theorem rowChunk8_192 : rowChunk8 192 = true := by decide +kernel
theorem rowChunk8_193 : rowChunk8 193 = true := by decide +kernel
theorem rowChunk8_194 : rowChunk8 194 = true := by decide +kernel
theorem rowChunk8_195 : rowChunk8 195 = true := by decide +kernel
theorem rowChunk8_196 : rowChunk8 196 = true := by decide +kernel
theorem rowChunk8_197 : rowChunk8 197 = true := by decide +kernel
theorem rowChunk8_198 : rowChunk8 198 = true := by decide +kernel
theorem rowChunk8_199 : rowChunk8 199 = true := by decide +kernel
theorem rowChunk8_200 : rowChunk8 200 = true := by decide +kernel
theorem rowChunk8_201 : rowChunk8 201 = true := by decide +kernel
theorem rowChunk8_202 : rowChunk8 202 = true := by decide +kernel
theorem rowChunk8_203 : rowChunk8 203 = true := by decide +kernel
theorem rowChunk8_204 : rowChunk8 204 = true := by decide +kernel
theorem rowChunk8_205 : rowChunk8 205 = true := by decide +kernel
theorem rowChunk8_206 : rowChunk8 206 = true := by decide +kernel
theorem rowChunk8_207 : rowChunk8 207 = true := by decide +kernel
theorem rowChunk8_208 : rowChunk8 208 = true := by decide +kernel
theorem rowChunk8_209 : rowChunk8 209 = true := by decide +kernel
theorem rowChunk8_210 : rowChunk8 210 = true := by decide +kernel
theorem rowChunk8_211 : rowChunk8 211 = true := by decide +kernel
theorem rowChunk8_212 : rowChunk8 212 = true := by decide +kernel
theorem rowChunk8_213 : rowChunk8 213 = true := by decide +kernel
theorem rowChunk8_214 : rowChunk8 214 = true := by decide +kernel
theorem rowChunk8_215 : rowChunk8 215 = true := by decide +kernel
theorem rowChunk8_216 : rowChunk8 216 = true := by decide +kernel
theorem rowChunk8_217 : rowChunk8 217 = true := by decide +kernel
theorem rowChunk8_218 : rowChunk8 218 = true := by decide +kernel
theorem rowChunk8_219 : rowChunk8 219 = true := by decide +kernel
theorem rowChunk8_220 : rowChunk8 220 = true := by decide +kernel
theorem rowChunk8_221 : rowChunk8 221 = true := by decide +kernel
theorem rowChunk8_222 : rowChunk8 222 = true := by decide +kernel
theorem rowChunk8_223 : rowChunk8 223 = true := by decide +kernel
theorem rowChunk8_224 : rowChunk8 224 = true := by decide +kernel
theorem rowChunk8_225 : rowChunk8 225 = true := by decide +kernel
theorem rowChunk8_226 : rowChunk8 226 = true := by decide +kernel
theorem rowChunk8_227 : rowChunk8 227 = true := by decide +kernel
theorem rowChunk8_228 : rowChunk8 228 = true := by decide +kernel
theorem rowChunk8_229 : rowChunk8 229 = true := by decide +kernel
theorem rowChunk8_230 : rowChunk8 230 = true := by decide +kernel
theorem rowChunk8_231 : rowChunk8 231 = true := by decide +kernel
theorem rowChunk8_232 : rowChunk8 232 = true := by decide +kernel
theorem rowChunk8_233 : rowChunk8 233 = true := by decide +kernel
theorem rowChunk8_234 : rowChunk8 234 = true := by decide +kernel
theorem rowChunk8_235 : rowChunk8 235 = true := by decide +kernel
theorem rowChunk8_236 : rowChunk8 236 = true := by decide +kernel
theorem rowChunk8_237 : rowChunk8 237 = true := by decide +kernel
theorem rowChunk8_238 : rowChunk8 238 = true := by decide +kernel
theorem rowChunk8_239 : rowChunk8 239 = true := by decide +kernel
theorem rowChunk8_240 : rowChunk8 240 = true := by decide +kernel
theorem rowChunk8_241 : rowChunk8 241 = true := by decide +kernel
theorem rowChunk8_242 : rowChunk8 242 = true := by decide +kernel
theorem rowChunk8_243 : rowChunk8 243 = true := by decide +kernel
theorem rowChunk8_244 : rowChunk8 244 = true := by decide +kernel
theorem rowChunk8_245 : rowChunk8 245 = true := by decide +kernel
theorem rowChunk8_246 : rowChunk8 246 = true := by decide +kernel
theorem rowChunk8_247 : rowChunk8 247 = true := by decide +kernel
theorem rowChunk8_248 : rowChunk8 248 = true := by decide +kernel
theorem rowChunk8_249 : rowChunk8 249 = true := by decide +kernel
theorem rowChunk8_250 : rowChunk8 250 = true := by decide +kernel
theorem rowChunk8_251 : rowChunk8 251 = true := by decide +kernel
theorem rowChunk8_252 : rowChunk8 252 = true := by decide +kernel
theorem rowChunk8_253 : rowChunk8 253 = true := by decide +kernel
theorem rowChunk8_254 : rowChunk8 254 = true := by decide +kernel
theorem rowChunk8_255 : rowChunk8 255 = true := by decide +kernel

theorem rowChunk8_part_3 (j : Nat) (hj : j < 64) : rowChunk8 (64 * 3 + j) = true := by
  match j with
  | 0 => exact rowChunk8_192
  | 1 => exact rowChunk8_193
  | 2 => exact rowChunk8_194
  | 3 => exact rowChunk8_195
  | 4 => exact rowChunk8_196
  | 5 => exact rowChunk8_197
  | 6 => exact rowChunk8_198
  | 7 => exact rowChunk8_199
  | 8 => exact rowChunk8_200
  | 9 => exact rowChunk8_201
  | 10 => exact rowChunk8_202
  | 11 => exact rowChunk8_203
  | 12 => exact rowChunk8_204
  | 13 => exact rowChunk8_205
  | 14 => exact rowChunk8_206
  | 15 => exact rowChunk8_207
  | 16 => exact rowChunk8_208
  | 17 => exact rowChunk8_209
  | 18 => exact rowChunk8_210
  | 19 => exact rowChunk8_211
  | 20 => exact rowChunk8_212
  | 21 => exact rowChunk8_213
  | 22 => exact rowChunk8_214
  | 23 => exact rowChunk8_215
  | 24 => exact rowChunk8_216
  | 25 => exact rowChunk8_217
  | 26 => exact rowChunk8_218
  | 27 => exact rowChunk8_219
  | 28 => exact rowChunk8_220
  | 29 => exact rowChunk8_221
  | 30 => exact rowChunk8_222
  | 31 => exact rowChunk8_223
  | 32 => exact rowChunk8_224
  | 33 => exact rowChunk8_225
  | 34 => exact rowChunk8_226
  | 35 => exact rowChunk8_227
  | 36 => exact rowChunk8_228
  | 37 => exact rowChunk8_229
  | 38 => exact rowChunk8_230
  | 39 => exact rowChunk8_231
  | 40 => exact rowChunk8_232
  | 41 => exact rowChunk8_233
  | 42 => exact rowChunk8_234
  | 43 => exact rowChunk8_235
  | 44 => exact rowChunk8_236
  | 45 => exact rowChunk8_237
  | 46 => exact rowChunk8_238
  | 47 => exact rowChunk8_239
  | 48 => exact rowChunk8_240
  | 49 => exact rowChunk8_241
  | 50 => exact rowChunk8_242
  | 51 => exact rowChunk8_243
  | 52 => exact rowChunk8_244
  | 53 => exact rowChunk8_245
  | 54 => exact rowChunk8_246
  | 55 => exact rowChunk8_247
  | 56 => exact rowChunk8_248
  | 57 => exact rowChunk8_249
  | 58 => exact rowChunk8_250
  | 59 => exact rowChunk8_251
  | 60 => exact rowChunk8_252
  | 61 => exact rowChunk8_253
  | 62 => exact rowChunk8_254
  | 63 => exact rowChunk8_255
  | _ + 64 => omega

end SS.Fast.Score

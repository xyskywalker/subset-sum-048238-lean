import Submission.Statement
import Submission.Fast.Main

/-!
Subset Sum in time `O(2^((24119/50000) n)) = O(2^(0.48238 n))` on the bigospeedrun.com
word-RAM model, formalizing the complete two-pillar algorithm of Yilin Liu (Dec 2026):
Harmonic Sketch Estimator (§§2–4) paired with Oriented-Join Alias Enumeration (§5).

# Mathematical & Formalization Architecture
Building on «Subset Sum in Time O(2^0.49n)» (OpenAI, 4 October 2026), Yilin Liu
(icekylinx), «Exact Subset Sum Counting» (17 December 2026, §§2–5), and the Lean 4
word-RAM formalization lineage (`0.49995` by 4latte and Chiikabu Labs, assisted by
Claude Duet by Anthropic; `0.49990477` by emre9690; and `0.4941` at
`pompompur-in/subset-sum-lean` commit `392d1a0`):

1. **Pillar A — Harmonic Sketch Estimator (`Harmonic/*`, `HL/HsMath`, `HL/HsRec`,
   `HL/HsSketch`, `HL/HsFft`, `HL/HsTop`)**: replaces the fixed-filter Fourier checksum
   with the degree-truncated harmonic sketch over dyadic magnitude classes, Taylor-windowed
   1D radix-2 Cooley-Tukey NUFFT bucket evaluation, and multi-shift phase recovery on
   random arithmetic progressions, operating at separate phase modulus `Q = 2^(4(⌊log₂ n⌋+1))`
   with formal rational certificate (`Harmonic.Cert`) and worst-case step count
   `poly(n) · 2^(0.4823796 n)`.
2. **Pillar B — Liu §5 Oriented-Join Alias Finder (`Liu5/*`, `HL/Liu5*`)**: `3`-block +
   free-tail (`m = ⌊0.31909 n⌋`, `f = n - 3 m`) oriented-join sieve over affine prime filters
   with `L₀ = ⌊0.52325745 n⌋ + 1`, deterministic high-deficiency block-MITM fallback
   (`HL/Liu5Mitm`), and exact factored checksum verdict (`HL/Liu5Dec`) at phase modulus `Q`.
3. **Self-contained word-RAM assembly (`Numbers/R3Par`, `HL/R3Ini`, `HL/R3Top`,
   `Assembly/R3Err`, `Assembly/R3Final`, `HL/DpC`, `HL/Dp2`)**: proves bit-exact compilation
   of `r3MainS` to `r3FullRun`, total error `≤ 1/3`, and worst-case step count
   `O(2^((24119/50000) n))` using only standard Lean axioms
   `[propext, Classical.choice, Quot.sound]`.

# Upstream Attribution
- Trusted statement `Submission/Statement.lean`: copied unchanged from
  `bigospeedrun/verifier` (`challenges/subset-sum/Statement.lean`,
  Copyright (c) 2026 fringewidth, Apache-2.0).
- Word-RAM formalization base: derived from `pompompur-in/subset-sum-lean`
  (commit `392d1a0`, by 4latte and Chiikabu Labs, with emre9690's time analysis).
-/

theorem Race.bound : BigOSpeedrun.SubsetSum.SolvedInTime ((24119 : Rat) / 50000) :=
  solved

#print axioms Race.bound

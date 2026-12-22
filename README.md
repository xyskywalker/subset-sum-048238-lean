# Subset Sum in time O(2^(0.48238 n)), in Lean

A Lean 4 proof of

```lean
theorem Race.bound : BigOSpeedrun.SubsetSum.SolvedInTime ((24119 : Rat) / 50000)
```

for the Subset Sum board of [bigospeedrun.com](https://bigospeedrun.com/subset-sum):
a randomized word-RAM program that runs in time `O(2^((24119/50000) n)) = O(2^(0.48238 n))`
on every random outcome and answers correctly with probability at least `2/3`.

- `Submission/Statement.lean` is the trusted statement, copied unchanged from
  `challenges/subset-sum/Statement.lean` of `bigospeedrun/verifier`
  (`SHA-256: 80bc6d282676fc056a220968a727ab983b8c5a280cb0d9f24561bb3c90867517`).
- `#print axioms Race.bound` reports only `[propext, Classical.choice, Quot.sound]`,
  with zero `sorry`, zero `admit`, and zero `native_decide`.
- Lean `leanprover/lean4:v4.34.1`, Mathlib `d13f23b`. Check with `lake build Submission`
  (`173` Lean modules; cold build `~11m 28s` with `LEAN_NUM_THREADS=4`, peak RSS `~8.54 GiB`).

## Mathematical & Formalization Architecture

This submission formalizes the complete two-pillar `O(2^(0.48238 n))` algorithm of
Yilin Liu (icekylinx), «Exact Subset Sum Counting» (17 December 2026, §§2–5), on the
bigospeedrun.com word-RAM model:

1. **Pillar A — Harmonic Sketch Estimator (`Harmonic/*` + `HL/Hs*`)**: replaces the
   fixed-filter Fourier checksum with the degree-truncated harmonic sketch over dyadic
   magnitude classes (`F_hs n = ⌊11n/5⌋`, `Lm = ⌊0.4823796 n⌋`, `TRec = 3n`), Taylor-windowed
   1D radix-2 Cooley-Tukey NUFFT bucket evaluation (`HL/HsFft`), and multi-shift phase recovery
   (`HL/HsRec`, `HL/HsTop`) on random arithmetic progressions, operating at separate power-of-2
   phase modulus `Q = 2^(4(⌊log₂ n⌋ + 1))` with pure-rational certificate (`Harmonic.Cert`)
   and worst-case step count `poly(n) · 2^(0.4823796 n)`.
2. **Pillar B — Oriented-Join Alias Enumeration (`Liu5/*` + `HL/Liu5*`)**: `3`-block +
   free-tail (`m = ⌊0.31909 n⌋`, `f = n - 3m`) oriented-join sieve over affine prime filters
   (`L₀ = ⌊0.52325745 n⌋ + 1`, `capR3 n = 2^(⌊0.4823794 n⌋ + 1)`), deterministic high-deficiency
   block-MITM fallback (`HL/Liu5Mitm`, rate `0.48201 < 0.48238`), and exact factored checksum
   verdict (`HL/Liu5Dec`) bridged to Pillar A at phase modulus `Q`.
3. **Self-contained word-RAM assembly (`Numbers/R3Par`, `HL/R3Ini`, `HL/R3Top`,
   `Assembly/R3Err`, `Assembly/R3Final`, `HL/DpC`, `HL/Dp2`)**: splits inputs at
   `12 n ≤ 25 · x.bits` (exact 0/1-knapsack DP at `0.48 n < 0.48238 n` for small inputs;
   word length `w ≥ 5.92 n + 7` for the main branch), proves bit-exact compilation of
   `r3MainS` to `r3FullRun`, total error `≤ 1/3`, and worst-case step count
   `O(2^((24119/50000) n))`.

## Credit

Derived from the `0.4941` Lean 4 formalization at `pompompur-in/subset-sum-lean`
(commit `392d1a0`) by 4latte and Chiikabu Labs, assisted by Claude Duet by Anthropic,
building on the `0.49995` formalization (4latte and Chiikabu Labs) and emre9690's
sharper time analysis (`0.49990477`).

The algorithm formalizes Yilin Liu (icekylinx), «Exact Subset Sum Counting»
(17 December 2026, §§2–5), building on «Subset Sum in Time O(2^0.49n)»
(OpenAI, 4 October 2026).

`Submission/Statement.lean` is Copyright (c) 2026 fringewidth, released under Apache-2.0
as part of `bigospeedrun/verifier`.

## Layout

- `Submission.lean`: exports `Race.bound`.
- `Submission/Statement.lean`: unchanged trusted statement.
- `Submission/Fast/Main.lean`: main theorem `solved`.
- `Submission/Fast/Harmonic/*` and `Submission/Fast/HL/Hs*.lean`:
  pure-math and word-RAM formalization of the Harmonic Sketch Estimator, rational certificate,
  Taylor NUFFT, and multi-shift phase recovery.
- `Submission/Fast/Liu5/*` and `Submission/Fast/HL/Liu5*.lean`:
  pure-math and word-RAM formalization of Liu §5 oriented-join alias enumeration,
  deterministic high-deficiency block-MITM, and factored checksum verdict.
- `Submission/Fast/Numbers/R3Par.lean`, `Submission/Fast/HL/{R3Ini,R3Top,DpC,Dp2}.lean`,
  and `Submission/Fast/Assembly/{R3Err,R3Final}.lean`:
  asymptotic rates, total error bound `≤ 1/3`, and final dispatcher assembly.

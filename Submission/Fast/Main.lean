import Submission.Fast.Assembly.R3Final

/-! # `SolvedInTime (24119 / 50000)` (`= 0.48238`)

Top-level wiring of the Route 3 (`LM08-R3`) Subset Sum solver:
- Large inputs (`12 * n ≤ 25 * x.bits`): Liu (Dec 2026) Harmonic Sketch Estimator
  (`Harmonic/*`, `HL/Hs*`) paired with Liu §5 Oriented Join (`Liu5/*`, `HL/Liu5*`), plus
  deterministic exact high-deficiency block-MITM (`HL/Liu5Mitm`).
- Small inputs (`25 * x.bits < 12 * n`): exact 0/1-knapsack dynamic programming (`HL/DkC`). -/

theorem solved : BigOSpeedrun.SubsetSum.SolvedInTime ((24119 : Rat) / 50000) :=
  SS.Fast.Impl.HL.r3_solved

#print axioms solved

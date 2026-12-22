import Submission.Fast.Checksum.Prod
open Finset
namespace SS.Fast.Checksum
theorem PE_push {ι Ω Ω' : Type*} [Fintype ι] [DecidableEq ι] [Fintype Ω] [DecidableEq Ω] [Fintype Ω']
    (e : Ω' → Ω) (μ' : ι → Ω' → ℝ) (μ : ι → Ω → ℝ)
    (h : ∀ i x, μ i x = ∑ y ∈ univ.filter (fun y => e y = x), μ' i y) (G : (ι → Ω) → ℝ) :
    PE μ G = PE μ' (fun f => G (fun i => e (f i))) := by
  classical
  unfold PE pw
  simp_rw [h]
  have step : ∀ f : ι → Ω, (∏ i, ∑ y ∈ univ.filter (fun y => e y = f i), μ' i y) * G f =
      ∑ f' ∈ univ.filter (fun f' : ι → Ω' => (fun i => e (f' i)) = f), (∏ i, μ' i (f' i)) * G (fun i => e (f' i)) := by
    intro f
    rw [prod_univ_sum, sum_mul]
    have hset : Fintype.piFinset (fun i => univ.filter (fun y => e y = f i)) =
        univ.filter (fun f' : ι → Ω' => (fun i => e (f' i)) = f) := by
      ext f'; simp [Fintype.mem_piFinset, funext_iff]
    rw [hset]
    refine sum_congr rfl fun f' hf' => ?_
    rw [(mem_filter.mp hf').2]
  simp_rw [step]
  exact sum_fiberwise univ (fun f' : ι → Ω' => fun i => e (f' i)) _
end SS.Fast.Checksum

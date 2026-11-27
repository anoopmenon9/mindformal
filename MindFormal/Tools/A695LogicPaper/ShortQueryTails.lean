import MindFormal.Tools.A617Judgment.EpisodeQueryKernels
import Mathlib.Analysis.Calculus.LHopital

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.A695LogicPaper.ShortQuery
noncomputable section
open Set Filter A617Judgment.Episodes
open scoped Topology

theorem second_derivative (t : ℝ) :
    HasDerivAt (secondTail 1) (t*Real.exp (-t)) t := by
  have he : HasDerivAt (fun x : ℝ ↦ Real.exp (-x)) (-Real.exp (-t)) t := by
    simpa using (hasDerivAt_id t).neg.exp
  convert (hasDerivAt_const t (1:ℝ)).sub
    (he.mul ((hasDerivAt_id t).const_add 1)) using 1
  · funext x
    dsimp [secondTail]
    ring
  · dsimp
    ring

theorem third_derivative (t : ℝ) :
    HasDerivAt (thirdTail 1) (t^2/2*Real.exp (-t)) t := by
  have he : HasDerivAt (fun x : ℝ ↦ Real.exp (-x)) (-Real.exp (-t)) t := by
    simpa using (hasDerivAt_id t).neg.exp
  convert (hasDerivAt_const t (1:ℝ)).sub
    (he.mul (((hasDerivAt_id t).const_add 1).add
      (((hasDerivAt_id t).pow 2).div_const 2))) using 1
  · funext x
    dsimp [thirdTail]
    ring
  · dsimp
    ring

theorem second_quadratic :
    Tendsto (fun t : ℝ ↦ secondTail 1 t/t^2) (𝓝[>] 0) (𝓝 (1/2)) := by
  have hf : Tendsto (secondTail 1) (𝓝[>] 0) (𝓝 0) := by
    have hc : ContinuousAt (secondTail 1) 0 := by unfold secondTail; fun_prop
    simpa [secondTail] using hc.tendsto.mono_left nhdsWithin_le_nhds
  have hg : Tendsto (fun t : ℝ ↦ t^2) (𝓝[>] 0) (𝓝 0) := by
    have hc : ContinuousAt (fun t : ℝ ↦ t^2) 0 := by fun_prop
    simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
  apply HasDerivAt.lhopital_zero_nhdsGT
    (Filter.Eventually.of_forall second_derivative)
    (Filter.Eventually.of_forall fun t ↦ (hasDerivAt_id t).pow 2)
    ?_ hf hg ?_
  · filter_upwards [show ∀ᶠ t : ℝ in 𝓝[>] 0,0 < t from self_mem_nhdsWithin] with t ht
    simpa using ne_of_gt (mul_pos (by norm_num : (0:ℝ) < 2) ht)
  · have hc : ContinuousAt (fun t : ℝ ↦ Real.exp (-t)/2) 0 := by fun_prop
    have hh : Tendsto (fun t : ℝ ↦ Real.exp (-t)/2) (𝓝[>] 0) (𝓝 (1/2)) := by
      simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
    apply hh.congr'
    filter_upwards [show ∀ᶠ t : ℝ in 𝓝[>] 0,0 < t from self_mem_nhdsWithin] with t ht
    dsimp
    field_simp

theorem third_quadratic :
    Tendsto (fun t : ℝ ↦ thirdTail 1 t/t^2) (𝓝[>] 0) (𝓝 0) := by
  have hf : Tendsto (thirdTail 1) (𝓝[>] 0) (𝓝 0) := by
    have hc : ContinuousAt (thirdTail 1) 0 := by unfold thirdTail; fun_prop
    simpa [thirdTail] using hc.tendsto.mono_left nhdsWithin_le_nhds
  have hg : Tendsto (fun t : ℝ ↦ t^2) (𝓝[>] 0) (𝓝 0) := by
    have hc : ContinuousAt (fun t : ℝ ↦ t^2) 0 := by fun_prop
    simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
  apply HasDerivAt.lhopital_zero_nhdsGT
    (Filter.Eventually.of_forall third_derivative)
    (Filter.Eventually.of_forall fun t ↦ (hasDerivAt_id t).pow 2)
    ?_ hf hg ?_
  · filter_upwards [show ∀ᶠ t : ℝ in 𝓝[>] 0,0 < t from self_mem_nhdsWithin] with t ht
    simpa using ne_of_gt (mul_pos (by norm_num : (0:ℝ) < 2) ht)
  · have hc : ContinuousAt (fun t : ℝ ↦ t*Real.exp (-t)/4) 0 := by fun_prop
    have hh : Tendsto (fun t : ℝ ↦ t*Real.exp (-t)/4) (𝓝[>] 0) (𝓝 0) := by
      simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
    apply hh.congr'
    filter_upwards [show ∀ᶠ t : ℝ in 𝓝[>] 0,0 < t from self_mem_nhdsWithin] with t ht
    dsimp
    field_simp
    ring

end
end MindFormal.A695LogicPaper.ShortQuery

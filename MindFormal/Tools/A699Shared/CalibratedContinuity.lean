import MindFormal.Tools.A699Shared.CalibratedEndpoints
import MindFormal.Tools.A699Shared.MixedCosineContinuity
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A699Shared
noncomputable section
open Set Filter Topology BrownianAbsorption

theorem continuous_calibratedTransform_target {ν χ : ℝ}
    (hν : 0 < ν) (hχ : 0 < χ) (x : ℝ) :
    Continuous (fun T ↦ calibratedTransform ν χ T x) := by
  have hR : Continuous (calibratedRadius ν χ) := by
    unfold calibratedRadius
    fun_prop
  have hn (T : ℝ) : calibratedRadius ν χ T ≠ 0 := (calibrated_radius_pos hν hχ T).ne'
  unfold calibratedTransform
  exact ((Real.continuous_arcsin.comp ((continuous_const.sub continuous_id).div hR hn)).add
    (Real.continuous_arcsin.comp (continuous_id.div hR hn))).div_const _

/-- At each nonnegative complete target the evaluated first-passage read
is continuous in that target and in every positive deadline. Consumers
may therefore substitute limits of retained writes, traces and competition
into the same formula, at the original fixed calibration and threshold. -/
theorem calibrated_passage_continuous_target {ν χ α T H x₀ : ℝ}
    (hν : 0 < ν) (hα : 0 < α) (hχ : Real.sqrt (2 * ν) * α < χ)
    (hT : 0 ≤ T) (hH : 0 < H) :
    ContinuousAt (fun S ↦ calibratedPassage ν χ S α x₀ H) T := by
  have hχp := (calibrated_margin hν.le hα.le hχ).1
  have hl := calibrated_length_pos hν hα hχ hT
  have hLc : Continuous (fun S ↦ calibratedLength ν χ S α) :=
    continuous_calibratedTransform_target hν hχp α
  have hzc := continuous_calibratedTransform_target hν hχp x₀
  have he : ContinuousAt (fun S ↦ ell H (calibratedLength ν χ S α)) T := by
    unfold ell
    exact continuousAt_const.div (continuousAt_const.mul (hLc.continuousAt.pow 2))
      (by positivity)
  have hz : ContinuousAt (fun S ↦ Real.pi / (2 * calibratedLength ν χ S α) *
      calibratedTransform ν χ S x₀) T :=
    (continuousAt_const.div (continuousAt_const.mul hLc.continuousAt)
      (show (2 : ℝ) * calibratedLength ν χ T α ≠ 0 from by positivity)).mul hzc.continuousAt
  have hs := continuousAt_mixedCosineSeries
    (θ := Real.pi / (2 * calibratedLength ν χ T α) * calibratedTransform ν χ T x₀)
    (ell_pos hH hl)
  exact continuousAt_const.sub (hs.comp
    (f := fun S ↦ (ell H (calibratedLength ν χ S α),
      Real.pi / (2 * calibratedLength ν χ S α) * calibratedTransform ν χ S x₀))
    (he.prodMk hz))

theorem calibrated_passage_continuous_deadline {ν χ α T H x₀ : ℝ}
    (hν : 0 < ν) (hα : 0 < α) (hχ : Real.sqrt (2 * ν) * α < χ)
    (hT : 0 ≤ T) (hH : 0 < H) :
    ContinuousAt (fun S ↦ calibratedPassage ν χ T α x₀ S) H := by
  have hl := calibrated_length_pos hν hα hχ hT
  have he : Continuous (fun S ↦ ell S (calibratedLength ν χ T α)) := by
    unfold ell
    fun_prop
  have hs := continuousAt_mixedCosineSeries
    (θ := Real.pi / (2 * calibratedLength ν χ T α) * calibratedTransform ν χ T x₀)
    (ell_pos hH hl)
  exact continuousAt_const.sub (hs.comp
    (f := fun S ↦ (ell S (calibratedLength ν χ T α),
      Real.pi / (2 * calibratedLength ν χ T α) * calibratedTransform ν χ T x₀))
    (he.continuousAt.prodMk continuousAt_const))

/-- Limit substitution for all the history-dependent target curves. The
target may approach the clipping boundary zero, and the entering position
need not be zero. The limiting value is the evaluated probability formula. -/
theorem calibrated_passage_target_limit {ι : Type*} {f : Filter ι} {T : ι → ℝ}
    {ν χ α Tlim H x₀ : ℝ} (hν : 0 < ν) (hα : 0 < α)
    (hχ : Real.sqrt (2 * ν) * α < χ) (hT : 0 ≤ Tlim) (hH : 0 < H)
    (hlim : Tendsto T f (𝓝 Tlim)) :
    Tendsto (fun k ↦ calibratedPassage ν χ (T k) α x₀ H) f
      (𝓝 (calibratedPassage ν χ Tlim α x₀ H)) :=
  (calibrated_passage_continuous_target hν hα hχ hT hH).tendsto.comp hlim

end
end MindFormal.A699Shared

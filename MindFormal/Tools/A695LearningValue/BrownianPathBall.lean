import MindFormal.Tools.DeterministicBrownianShift.TubePrice

set_option linter.style.header false

namespace MindFormal.A695LearningValue
noncomputable section
open Set MeasureTheory ProbabilityTheory
open DeterministicBrownianShift.Joint
open scoped NNReal

variable {Ω J : Type*} [MeasurableSpace Ω] [Countable J]
    {μ : Measure Ω}
    {ℱ : Filtration ℝ≥0 ‹MeasurableSpace Ω›} {B : J → ℝ≥0 → Ω → ℝ}

/-- Every open compact-path ball centered at a continuous path starting
at zero has positive mass for an original Brownian source. -/
theorem brownian_path_ball_pos (hB : BrownianFiltration μ ℱ B) (H : ℝ≥0) (j : J)
    (w : C(Icc (0 : ℝ≥0) H, ℝ)) (hw0 : w ⟨0, bot_le, bot_le⟩ = 0)
    {r : ℝ} (hr : 0 < r) :
    0 < μ {ω | sourcePaths hB H ω j ∈ Metric.ball w r} := by
  let y := w.IccExtend (show (0 : ℝ≥0) ≤ H from bot_le)
  have hy0 : y 0=0 := by
    change w.IccExtend _ 0=0
    rw [show w.IccExtend _ 0=w ⟨0,bot_le,bot_le⟩ from
      Set.IccExtend_val (show (0 : ℝ≥0) ≤ H from bot_le) w ⟨0,bot_le,bot_le⟩]
    exact hw0
  have hp := BrownianTube.brownian_translatedTube (hB.brownian j) y y.continuous hy0 H hr
  apply hp.trans_le (measure_mono_ae ?_)
  filter_upwards [common_source_version hB] with ω hv hω
  rw [Metric.mem_ball,dist_eq_norm]
  apply (ContinuousMap.norm_lt_iff _ hr).mpr
  intro t
  change |continuousSource hB j t ω-w t| < r
  rw [hv j t]
  have hh := hω (t : ℝ≥0) t.property.2
  have he : y (t : ℝ≥0)=w t := Set.IccExtend_val _ w t
  rwa [he] at hh

end
end MindFormal.A695LearningValue

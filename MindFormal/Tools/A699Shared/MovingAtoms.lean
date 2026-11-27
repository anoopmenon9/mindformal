import MindFormal.Tools.A699Shared.MovingEndpointStrict
import MindFormal.Tools.A699Shared.BrownianPathLaw
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A699Shared
noncomputable section
open Set MeasureTheory ProbabilityTheory
open DeterministicBrownianShift.Joint
open scoped NNReal ENNReal

variable {Ω : Type*} [mΩ : MeasurableSpace Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : Unit → ℝ≥0 → Ω → ℝ}

/-- Every positive-time endpoint of the moving-target reflected scalar
comparison has no atom at a positive threshold. The target is any fixed
interval-integrable curve, and the start is any nonnegative value. The
proof translates only the Brownian source, so it requires no smoothness
or Cameron--Martin energy of the target itself. -/
theorem moving_endpoint_atom (hB : BrownianFiltration μ ℱ B)
    {ν : ℝ≥0} (hν : 0 < ν) {G : ℝ} (hG : 0 < G)
    (H : ℝ≥0) (T : ℝ → ℝ) (hT : IntervalIntegrable T volume 0 H)
    {start : ℝ} (hs : 0 ≤ start) {a : ℝ} (ha : 0 < a)
    (t : HorizonTime (H : ℝ)) (ht : 0 < (t : ℝ)) :
    μ {ω | movingScalar H.coe_nonneg ν T hT start
      (loadedCompactPath G H (sourcePaths hB H ω ())) t = a} = 0 := by
  let Φ : C(Icc (0 : ℝ≥0) H, ℝ) → ℝ := fun w ↦
    movingScalar H.coe_nonneg ν T hT start (loadedCompactPath G H w) t
  have hm : Measurable Φ := (ContinuousMap.measurable_eval t).comp
    ((movingScalar_measurable H.coe_nonneg ν T hT start).comp
      (loadedCompactPath_measurable G H))
  apply source_functional_atom_null hB H Φ hm a
  intro w r s hrs hr
  have hh := moving_endpoint_linear_strict hν hG H T hT hs w hrs t ht
    (show 0 < Φ (w + compactLinearPath H r) by rw [hr]; exact ha)
  change Φ (w + compactLinearPath H r) < Φ (w + compactLinearPath H s) at hh
  rw [hr] at hh
  exact hh.ne'

theorem moving_endpoint_atom_version {W : ℝ≥0 → Ω → ℝ} (hW : IsBrownianReal W μ)
    (hm : ∀ u, Measurable (W u)) (hc : ∀ ω, Continuous fun u ↦ W u ω)
    {ν : ℝ≥0} (hν : 0 < ν) {G : ℝ} (hG : 0 < G)
    (H : ℝ≥0) (T : ℝ → ℝ) (hT : IntervalIntegrable T volume 0 H)
    {start : ℝ} (hs : 0 ≤ start) {a : ℝ} (ha : 0 < a)
    (t : HorizonTime (H : ℝ)) (ht : 0 < (t : ℝ)) :
    μ {ω | movingScalar H.coe_nonneg ν T hT start
      (ReflectedOU.loadedPath G hc H ω) t = a} = 0 := by
  let hF := BrownianFiltration.singleton_natural hW hm
  have hv := (hF.brownian ()).toIsPreBrownianReal.isBrownianReal_mk
  have hl := (loaded_brownian_path_law hW hv hm (continuousSource_measurable hF ())
    hc (continuousSource_continuous hF ()) G H).comp
      ((ContinuousMap.measurable_eval t).comp (movingScalar_measurable H.coe_nonneg ν T hT start))
  have he := hl.measure_mem_eq (measurableSet_singleton a)
  exact he.trans (moving_endpoint_atom hF hν hG H T hT hs ha t ht)

end
end MindFormal.A699Shared

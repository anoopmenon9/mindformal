import MindFormal.Tools.GroupsWorld.ProjectedMoment
import MindFormal.Tools.GroupsWorld.HilbertCutoff
import MindFormal.Tools.GroupsWorld.ExitControl
set_option linter.style.header false

/-! Uniform activity/trace-type bounds survive every full-state cutoff. -/

namespace MindFormal.GroupsWorld
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal Topology
open ItoFiltration

variable {I K : Type*} [Fintype I] [Fintype K]

omit [Fintype I] [Fintype K] in
theorem stateSelect_clampBox (e : K → I) (R : ℝ≥0) (x : I → ℝ) :
    stateSelect e (clampBox R x) = clampBox R (stateSelect e x) := rfl

omit [Fintype I] in
theorem stateSelect_clampBox_norm_le (e : K → I) (R : ℝ≥0) (x : I → ℝ) :
    ‖stateSelect e (clampBox R x)‖ ≤ ‖stateSelect e x‖ :=
  norm_clampBox_le R (stateSelect e x)

variable {Ω J : Type*} [mΩ : MeasurableSpace Ω] [Countable J]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ}

namespace HSLocalCoeff

theorem truncated_projected_moment (c : HSLocalCoeff ℱ I J)
    (hB : BrownianFiltration μ ℱ B) (e : K → I)
    {mask : I → Bool} {T S : ℝ≥0} {x₀ : Ω → I → ℝ}
    (hx₀ : StronglyMeasurable[ℱ 0] x₀) (hx₀2 : MemLp x₀ 2 μ) {K₀ : ℝ≥0}
    (hb : ∀ z x, ‖stateSelect e (c.drift z x)‖ ≤ K₀ * (1 + ‖stateSelect e x‖))
    (ha : ∀ z x, ‖loadingSelect e (c.amp z x)‖ ≤ K₀ * (1 + ‖stateSelect e x‖))
    {Z : ℝ≥0 → Ω → I → ℝ}
    (hZ : (c.truncate S).IsSolution (T := T) hB (.floor mask) x₀ Z) :
    ∫⁻ ω, (⨆ t ≤ T, ‖stateSelect e (Z t ω)‖ₑ) ^ 2 ∂μ ≤
      floorMomentBound μ T K₀ (fun ω ↦ stateSelect e (x₀ ω)) := by
  apply (c.truncate S).projected_moment_bound hB e hx₀ hx₀2 _ _ hZ
  · intro z x
    exact (hb z (clampBox S x)).trans (by gcongr; exact stateSelect_clampBox_norm_le e S x)
  · intro z x
    exact (ha z (clampBox S x)).trans (by gcongr; exact stateSelect_clampBox_norm_le e S x)

theorem truncated_projected_exit (c : HSLocalCoeff ℱ I J)
    (hB : BrownianFiltration μ ℱ B) (e : K → I)
    {mask : I → Bool} {T S : ℝ≥0} {x₀ : Ω → I → ℝ}
    (hx₀ : StronglyMeasurable[ℱ 0] x₀) (hx₀2 : MemLp x₀ 2 μ) {K₀ : ℝ≥0}
    (hb : ∀ z x, ‖stateSelect e (c.drift z x)‖ ≤ K₀ * (1 + ‖stateSelect e x‖))
    (ha : ∀ z x, ‖loadingSelect e (c.amp z x)‖ ≤ K₀ * (1 + ‖stateSelect e x‖))
    {Z : ℝ≥0 → Ω → I → ℝ}
    (hZ : (c.truncate S).IsSolution (T := T) hB (.floor mask) x₀ Z) (R : ℝ≥0) :
    (R : ℝ≥0∞) ^ 2 * μ {ω | exitTime (fun t ω ↦ stateSelect e (Z t ω)) R ω ≤ T} ≤
      floorMomentBound μ T K₀ (fun ω ↦ stateSelect e (x₀ ω)) :=
  (exitTime_sq_measure_le
    (fun t ↦ (stateSelect e).continuous.comp_stronglyMeasurable (hZ.2.1 t))
    (fun ω ↦ (stateSelect e).continuous.comp (hZ.1 ω)) T R).trans
      (c.truncated_projected_moment hB e hx₀ hx₀2 hb ha hZ)

end HSLocalCoeff
end
end MindFormal.GroupsWorld

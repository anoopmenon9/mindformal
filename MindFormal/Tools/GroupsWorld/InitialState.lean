import MindFormal.Tools.GroupsWorld.HilbertFiniteVariation
import MindFormal.Tools.GroupsWorld.LocalProperties
set_option linter.style.header false
set_option maxSynthPendingDepth 5

/-! The reflected original-row solution retains its admitted initial state.
The floor condition is required only for reflected coordinates. -/

namespace MindFormal.GroupsWorld
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal Topology
open ItoFiltration

variable {Ω I J : Type*} [mΩ : MeasurableSpace Ω] [Fintype I] [Countable J]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  {T : ℝ≥0} {mask : I → Bool} {x₀ : Ω → I → ℝ}

namespace HSLipschitzCoeff

theorem freePath_zero (c : HSLipschitzCoeff ℱ I J)
    (X : Lp (I → ℝ) 2 (predMeasure ℱ μ T)) (ω : Ω) :
    c.freePath hB x₀ X 0 ω = x₀ ω := by
  funext i
  simp [freePath, driftPath, rowVector, rowCont_zero]

theorem IsSolution.initial {c : HSLipschitzCoeff ℱ I J} {Z : ℝ≥0 → Ω → I → ℝ}
    (hZ : c.IsSolution (T := T) hB (.floor mask) x₀ Z)
    (hstart : ∀ᵐ ω ∂μ, ∀ i, mask i = true → 0 ≤ x₀ ω i) :
    ∀ᵐ ω ∂μ, Z 0 ω = x₀ ω := by
  obtain ⟨_, _, hm, he⟩ := hZ
  let X := hm.toLp (fun z : ℝ≥0 × Ω ↦ Z z.1 z.2)
  filter_upwards [he, c.continuous_freePath hB x₀ X, hstart] with ω heω hc hs
  rw [heω 0]
  change reflectPath (.floor mask) T (fun s ↦ c.freePath hB x₀ X s ω) 0 = _
  rw [reflectPath_of_continuous _ T hc]
  change productReflection mask (toHorizon T _ hc) (horizonPoint T 0) = _
  have hpoint : horizonPoint T 0 = ⟨0, le_rfl, T.coe_nonneg⟩ := by
    apply Subtype.ext
    simp [horizonPoint]
  rw [hpoint, productReflection_initial T.coe_nonneg mask _]
  · change c.freePath hB x₀ X (Real.toNNReal 0) ω = x₀ ω
    simpa only [Real.toNNReal_zero] using c.freePath_zero (hB := hB) X ω
  · intro i hi
    change 0 ≤ c.freePath hB x₀ X (Real.toNNReal 0) ω i
    simpa only [Real.toNNReal_zero, c.freePath_zero X ω] using hs i hi

end HSLipschitzCoeff

theorem HSLocalCoeff.Realization.initial {c : HSLocalCoeff ℱ I J}
    (r : c.Realization hB T (.floor mask) x₀)
    (hstart : ∀ᵐ ω ∂μ, ∀ i, mask i = true → 0 ≤ x₀ ω i) :
    ∀ᵐ ω ∂μ, r.path 0 ω = x₀ ω := by
  filter_upwards [r.stable, ae_all_iff.mpr fun k ↦ (r.solves k).initial hstart]
    with ω hs hi
  obtain ⟨k, hk⟩ := hs.exists
  exact (hk 0).trans (hi k)

end
end MindFormal.GroupsWorld

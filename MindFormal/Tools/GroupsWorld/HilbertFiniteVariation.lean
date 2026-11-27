import MindFormal.Tools.GroupsWorld.HilbertPush
import MindFormal.Tools.GroupsWorld.TimeVariation
set_option linter.style.header false
set_option maxSynthPendingDepth 5

/-! The reflected Picard path has its genuine continuous-FV plus original
row-integral decomposition. Exceptional sections are patched using the
completed common filtration. -/

namespace MindFormal.GroupsWorld
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology
open ItoFiltration
open MathFin.ItoIntegralL2 (timeMeasure)

variable {Ω I J : Type*} [mΩ : MeasurableSpace Ω] [Fintype I] [Countable J]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ}

namespace HSLipschitzCoeff
variable (c : HSLipschitzCoeff ℱ I J) (hB : BrownianFiltration μ ℱ B)
  {T : ℝ≥0} {x₀ : Ω → I → ℝ}

theorem freePath_min (x₀ : Ω → I → ℝ)
    (X : Lp (I → ℝ) 2 (predMeasure ℱ μ T)) (t : ℝ≥0) (ω : Ω) :
    c.freePath hB x₀ X (min t T) ω = c.freePath hB x₀ X t ω := by
  funext i
  simp only [freePath, Pi.add_apply, driftPath, min_assoc, min_self, rowVector,
    rowCont_min hB T (c.ampRows X i) t]

omit [Countable J] in
theorem continuous_drift (X : Lp (I → ℝ) 2 (predMeasure ℱ μ T)) :
    ∀ᵐ ω ∂μ, Continuous fun t ↦ driftPath (fun z ↦ c.drift z (X z)) T t ω := by
  filter_upwards [ae_integrableOn_section ((c.memLp_drift X).integrable one_le_two)]
    with ω hω
  exact continuous_driftPath T hω

def finiteVariation (mask : I → Bool) (x₀ : Ω → I → ℝ)
    (X : Lp (I → ℝ) 2 (predMeasure ℱ μ T)) (i : I) (t : ℝ≥0) (ω : Ω) : ℝ :=
  continuousPatch (driftPath (fun z ↦ c.drift z (X z)) T) t ω i + c.push hB mask x₀ X t ω i

theorem finiteVariation_continuous (mask : I → Bool) (x₀ : Ω → I → ℝ)
    (X : Lp (I → ℝ) 2 (predMeasure ℱ μ T)) (i : I) (ω : Ω) :
    Continuous fun t ↦ c.finiteVariation hB mask x₀ X i t ω :=
  ((continuous_apply i).comp (continuousPatch_continuous _ ω)).add
    ((continuous_apply i).comp (c.push_continuous hB mask x₀ X ω))

theorem finiteVariation_adapted (mask : I → Bool)
    (hnull : ∀ s : Set Ω, μ s = 0 → MeasurableSet[ℱ 0] s)
    (hx₀ : StronglyMeasurable[ℱ 0] x₀) (X : Lp (I → ℝ) 2 (predMeasure ℱ μ T)) (i : I) :
    StronglyAdapted ℱ (c.finiteVariation hB mask x₀ X i) := by
  have had := continuousPatch_adapted hnull (stronglyAdapted_driftPath
    (c.stronglyMeasurable_drift (Lp.stronglyMeasurable X).measurable) T) (c.continuous_drift X)
  intro t
  exact ((continuous_apply i).comp_stronglyMeasurable (had t)).add
    ((continuous_apply i).comp_stronglyMeasurable (c.push_adapted hB mask hnull hx₀ X t))

theorem finiteVariation_boundedVariation (mask : I → Bool) (x₀ : Ω → I → ℝ)
    (X : Lp (I → ℝ) 2 (predMeasure ℱ μ T)) (i : I) :
    ∀ᵐ ω ∂μ, BoundedVariationOn (fun t ↦ c.finiteVariation hB mask x₀ X i t ω) (Icc 0 T) := by
  filter_upwards [ae_integrableOn_section ((c.memLp_drift X).integrable one_le_two),
    continuousPatch_ae (c.continuous_drift X)] with ω hβ hp
  have hc : IntegrableOn (fun s ↦ c.drift (s, ω) (X (s, ω)) i) (Ioc 0 T) timeMeasure :=
    (ContinuousLinearMap.proj i : (I → ℝ) →L[ℝ] ℝ).integrable_comp hβ
  have hd : BoundedVariationOn (fun t ↦
      continuousPatch (driftPath (fun z ↦ c.drift z (X z)) T) t ω i) (Icc 0 T) := by
    have he : EqOn (fun t ↦
        continuousPatch (driftPath (fun z ↦ c.drift z (X z)) T) t ω i)
        (timePrimitive T (fun s ↦ c.drift (s, ω) (X (s, ω)) i)) (Icc 0 T) := by
      intro t _
      change continuousPatch (driftPath (fun z ↦ c.drift z (X z)) T) t ω i = _
      rw [hp t]
      exact ((ContinuousLinearMap.proj i : (I → ℝ) →L[ℝ] ℝ).integral_comp_comm
        (hβ.mono_set (Ioc_subset_Ioc_right (min_le_right t T)))).symm
    unfold BoundedVariationOn
    rw [eVariationOn.congr he]
    exact timePrimitive_boundedVariation T _ hc
  exact boundedVariationOn_add_real hd (c.push_boundedVariation hB mask x₀ X ω i T)

theorem solPath_decomposition (mask : I → Bool) (x₀ : Ω → I → ℝ)
    (X : Lp (I → ℝ) 2 (predMeasure ℱ μ T)) :
    ∀ᵐ ω ∂μ, ∀ t i, c.solPath hB (.floor mask) x₀ X t ω i =
      x₀ ω i + c.finiteVariation hB mask x₀ X i t ω + rowCont hB T (c.ampRows X i) t ω := by
  filter_upwards [c.continuous_freePath hB x₀ X,
    continuousPatch_ae (c.continuous_drift X)] with ω hc hp t i
  change reflectPath (.floor mask) T (fun s ↦ c.freePath hB x₀ X s ω) t i = _
  rw [reflectPath_floor_eq T mask hc t i]
  change c.freePath hB x₀ X (min t T) ω i + c.push hB mask x₀ X t ω i = _
  rw [c.freePath_min hB x₀ X t ω]
  simp only [freePath, Pi.add_apply, rowVector, finiteVariation, hp t]
  ring

end HSLipschitzCoeff
end
end MindFormal.GroupsWorld

import MindFormal.Tools.GroupsWorld.HilbertGlobal
import MindFormal.Tools.GroupsWorld.FloorPaths
import MindFormal.Tools.GroupsWorld.ContinuousPatch
set_option linter.style.header false
set_option maxSynthPendingDepth 5

/-! The floor push is computed from the free path of the original-source
Picard equation. Its adaptation and finite variation are conclusions. -/

namespace MindFormal.GroupsWorld
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology
open ItoFiltration

variable {Ω I J : Type*} [mΩ : MeasurableSpace Ω] [Fintype I] [Countable J]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ}

namespace HSLipschitzCoeff
variable (c : HSLipschitzCoeff ℱ I J) (hB : BrownianFiltration μ ℱ B)
  {T : ℝ≥0} {x₀ : Ω → I → ℝ}

def push (mask : I → Bool) (x₀ : Ω → I → ℝ)
    (X : Lp (I → ℝ) 2 (predMeasure ℱ μ T)) (t : ℝ≥0) (ω : Ω) : I → ℝ :=
  floorPush T mask (fun s ↦ c.freePath hB x₀ X s ω) t

theorem push_continuous (mask : I → Bool) (x₀ : Ω → I → ℝ)
    (X : Lp (I → ℝ) 2 (predMeasure ℱ μ T)) (ω : Ω) :
    Continuous fun t ↦ c.push hB mask x₀ X t ω :=
  continuous_pi fun i ↦ floorPush_continuous T mask _ i

theorem push_boundedVariation (mask : I → Bool) (x₀ : Ω → I → ℝ)
    (X : Lp (I → ℝ) 2 (predMeasure ℱ μ T)) (ω : Ω) (i : I) (H : ℝ≥0) :
    BoundedVariationOn (fun t ↦ c.push hB mask x₀ X t ω i) (Icc 0 H) :=
  floorPush_boundedVariation T H mask _ i

theorem push_eq_sub (mask : I → Bool) (x₀ : Ω → I → ℝ)
    (X : Lp (I → ℝ) 2 (predMeasure ℱ μ T)) (t : ℝ≥0) (ω : Ω) :
    c.push hB mask x₀ X t ω = c.solPath hB (.floor mask) x₀ X t ω -
      continuousPatch (c.freePath hB x₀ X) (min t T) ω := by
  classical
  funext i
  by_cases hp : Continuous fun s ↦ c.freePath hB x₀ X s ω
  · have he := reflectPath_floor_eq T mask hp t i
    change _ = reflectPath (.floor mask) T (fun s ↦ c.freePath hB x₀ X s ω) t i - _
    rw [he]
    simp only [continuousPatch, ite_eq_left hp, push]
    ring
  · simp only [push, floorPush, dite_eq_right hp, solPath, reflectPath,
      continuousPatch, ite_eq_right hp, Pi.sub_apply, Pi.zero_apply, sub_self]

theorem push_adapted (mask : I → Bool)
    (hnull : ∀ s : Set Ω, μ s = 0 → MeasurableSet[ℱ 0] s)
    (hx₀ : StronglyMeasurable[ℱ 0] x₀) (X : Lp (I → ℝ) 2 (predMeasure ℱ μ T)) :
    StronglyAdapted ℱ (c.push hB mask x₀ X) := by
  have hpatch := continuousPatch_adapted hnull (c.stronglyAdapted_freePath hB hx₀ X)
    (c.continuous_freePath hB x₀ X)
  intro t
  have he : c.push hB mask x₀ X t = fun ω ↦ c.solPath hB (.floor mask) x₀ X t ω -
      continuousPatch (c.freePath hB x₀ X) (min t T) ω :=
    funext fun ω ↦ c.push_eq_sub hB mask x₀ X t ω
  rw [he]
  exact (c.stronglyAdapted_solPath hB (.floor mask) hnull hx₀ X t).sub
    ((hpatch (min t T)).mono (ℱ.mono (min_le_left t T)))

theorem push_energy_zero (mask : I → Bool) (x₀ : Ω → I → ℝ)
    (X : Lp (I → ℝ) 2 (predMeasure ℱ μ T)) {i : I} (hi : mask i = true) :
    ∀ᵐ ω ∂μ, StieltjesParts.localIntegral T (fun s ↦ c.push hB mask x₀ X s ω i)
      (fun s ↦ c.solPath hB (.floor mask) x₀ X s ω i) = 0 := by
  filter_upwards [c.continuous_freePath hB x₀ X] with ω hω
  exact floorPush_energy_zero T mask hω hi

end HSLipschitzCoeff
end
end MindFormal.GroupsWorld

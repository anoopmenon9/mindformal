import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
set_option linter.style.header false

namespace MindFormal.A699Shared
noncomputable section
open Set MeasureTheory

/-- A coordinate-measurable process with almost surely continuous paths
has a measurable continuous-path realization. The construction only changes
a measurable null set; it asserts no distributional or independence law. -/
theorem continuous_path_version {Ω T : Type*} [MeasurableSpace Ω]
    [TopologicalSpace T] [SecondCountableTopology T] [LocallyCompactSpace T]
    {μ : Measure Ω} (X : T → Ω → ℝ) (hm : ∀ t, Measurable (X t))
    (hc : ∀ᵐ ω ∂μ, Continuous fun t ↦ X t ω) :
    ∃ w : Ω → C(T, ℝ), Measurable w ∧ ∀ᵐ ω ∂μ, ∀ t, w ω t = X t ω := by
  classical
  obtain ⟨s, hsub, hs, hnull⟩ := exists_measurable_superset_of_null (ae_iff.mp hc)
  have hcont (ω) (hω : ω ∉ s) : Continuous fun t ↦ X t ω := by
    by_contra hn
    exact hω (hsub hn)
  let w (ω) : C(T, ℝ) := if hω : ω ∈ s then ContinuousMap.const T 0
    else ⟨fun t ↦ X t ω, hcont ω hω⟩
  refine ⟨w, ContinuousMap.measurable_iff_eval.mpr ?_, ?_⟩
  · intro t
    have he : (fun ω ↦ w ω t) = fun ω ↦ if ω ∈ s then 0 else X t ω := by
      funext ω
      by_cases hω : ω ∈ s <;> simp [w, hω]
    rw [he]
    exact Measurable.ite hs measurable_const (hm t)
  · have hae : ∀ᵐ ω ∂μ, ω ∉ s := ae_iff.mpr (by simpa using hnull)
    filter_upwards [hae] with ω hω t
    simp only [w, dite_eq_right hω, ContinuousMap.coe_mk]

end
end MindFormal.A699Shared

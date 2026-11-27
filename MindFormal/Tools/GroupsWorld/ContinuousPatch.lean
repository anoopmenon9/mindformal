import MindFormal.Tools.ReflectedPaths
set_option linter.style.header false

/-! Completeness patches one exceptional set for all times. The patch
is adapted, continuous on every sample, and indistinguishable from the
original process. -/

namespace MindFormal.GroupsWorld
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal Topology

variable {Ω E : Type*} [mΩ : MeasurableSpace Ω] [NormedAddCommGroup E]
  {μ : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}

def continuousPatch (U : ℝ≥0 → Ω → E) (t : ℝ≥0) (ω : Ω) : E := by
  classical
  exact if Continuous (fun s ↦ U s ω) then U t ω else 0

omit mΩ in
theorem continuousPatch_continuous (U : ℝ≥0 → Ω → E) (ω : Ω) :
    Continuous fun t ↦ continuousPatch U t ω := by
  classical
  by_cases hc : Continuous fun s ↦ U s ω
  · simpa only [continuousPatch, ite_eq_left hc] using hc
  · simpa only [continuousPatch, ite_eq_right hc] using
      (continuous_const : Continuous fun _ : ℝ≥0 ↦ (0 : E))

theorem continuousPatch_ae {U : ℝ≥0 → Ω → E}
    (hc : ∀ᵐ ω ∂μ, Continuous fun s ↦ U s ω) :
    ∀ᵐ ω ∂μ, ∀ t, continuousPatch U t ω = U t ω := by
  filter_upwards [hc] with ω hω t
  exact ite_eq_left hω

theorem continuousPatch_adapted
    (hnull : ∀ s : Set Ω, μ s = 0 → MeasurableSet[ℱ 0] s)
    {U : ℝ≥0 → Ω → E} (ha : StronglyAdapted ℱ U)
    (hc : ∀ᵐ ω ∂μ, Continuous fun s ↦ U s ω) :
    StronglyAdapted ℱ (continuousPatch U) := by
  classical
  intro t
  have hbad : MeasurableSet[ℱ 0] {ω | ¬ Continuous fun s ↦ U s ω} :=
    hnull _ (ae_iff.mp hc)
  have hG : MeasurableSet[ℱ t] {ω | Continuous fun s ↦ U s ω} :=
    ℱ.mono bot_le _ hbad.of_compl
  exact (ha t).piecewise hG stronglyMeasurable_const

end
end MindFormal.GroupsWorld

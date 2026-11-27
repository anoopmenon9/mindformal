import MindFormal.Tools.BinaryInformation
import MindFormal.Tools.A641Awareness.Population

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.A641Awareness
noncomputable section
open MeasureTheory Set

/-- A coupling of discrete decisions, rather than a distance between their
continuous timestamps, controls total variation. -/
theorem coupled_labels_tv {Ω R : Type*} [MeasurableSpace Ω] [MeasurableSpace R]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (S : Set Ω) (hS : MeasurableSet S)
    (a r : Ω → R) (ha : Measurable a) (hr : Measurable r) {π : ℝ}
    (hp : 1-π ≤ μ.real S) (same : ∀ ω ∈ S,a ω=r ω) :
    Page.totalVariation (μ.map a) (μ.map r) ≤ π := by
  let : IsProbabilityMeasure (μ.map a) := inferInstance
  let : IsProbabilityMeasure (μ.map r) := inferInstance
  let D := Page.densityDecision (μ.map a) (μ.map r)
  have hD : MeasurableSet D := Page.densityDecision_measurable _ _
  have hcomp : μ.real Sᶜ ≤ π := by
    have h := probReal_add_probReal_compl (μ:=μ) hS
    linarith
  have inclusion : ∀ f g : Ω → R,(∀ ω ∈ S,f ω=g ω) →
      f ⁻¹' D ⊆ g ⁻¹' D ∪ Sᶜ := by
    intro f g hh ω hω
    by_cases hs : ω ∈ S
    · exact Or.inl (by simpa only [mem_preimage,← hh ω hs] using hω)
    · exact Or.inr hs
  have h₁ := (measureReal_mono (μ:=μ) (inclusion a r same)).trans
    (measureReal_union_le _ _)
  have h₂ := (measureReal_mono (μ:=μ) (inclusion r a (fun ω hω ↦ (same ω hω).symm))).trans
    (measureReal_union_le _ _)
  rw [(Page.totalVariation_attained (μ.map a) (μ.map r)).1]
  change (μ.map r).real D-(μ.map a).real D ≤ π
  simp only [Measure.real]
  rw [Measure.map_apply_of_aemeasurable hr.aemeasurable hD,
    Measure.map_apply_of_aemeasurable ha.aemeasurable hD]
  simp only [Measure.real] at h₁ h₂ hcomp
  linarith

theorem increment_error {X : Type*} [NormedAddCommGroup X]
    {a₁ a₀ r₁ r₀ : X} {e : ℝ}
    (h₁ : ‖a₁-r₁‖ ≤ e) (h₀ : ‖a₀-r₀‖ ≤ e) :
    ‖(a₁-a₀)-(r₁-r₀)‖ ≤ 2*e := by
  have h := (norm_sub_le (a₁-r₁) (a₀-r₀)).trans (add_le_add h₁ h₀)
  rw [show (a₁-a₀)-(r₁-r₀)=(a₁-r₁)-(a₀-r₀) by abel]
  simpa only [two_mul] using h

end
end MindFormal.A641Awareness

import MindFormal.Example.CompanionNativeSupport.OwnRelease
import MindTag
set_option linter.style.header false

namespace MindFormal.CompanionNativeSupport
noncomputable section
open Set MeasureTheory ReleaseDeadline

/-- 08.20.5. In the original shared-start C-cued experiments, both native
races in each copy have their second event at their own inclusive first
release. Thus the own-release reads agree on a common measurable good event
with the original 108-innovation escape bill. No event or margin is supplied. -/
@[clause "08.20" 5]
theorem result_08_20_5 {Ω : Type*} [MeasurableSpace Ω]
    (B₀ B₁ : EquationGround Ω ReleaseDeadline.Coord)
    (h₀ : CompletedEquationGround B₀) (h₁ : CompletedEquationGround B₁)
    (hμ : B₁.μ = B₀.μ) :
    ∃ E : Set Ω, MeasurableSet E ∧ B₀.μ.real Eᶜ ≤ 567 / 10 ^ 6 ∧
      ∀ ω ∈ E, ∀ c : Bool,
        ownReleaseQuery ((experiment B₀ h₀).supportHistory ω) c ∧
        ownReleaseQuery ((experiment B₁ h₁).supportHistory ω) c ∧
        (ownReleaseQuery ((experiment B₀ h₀).supportHistory ω) c ↔
          ownReleaseQuery ((experiment B₁ h₁).supportHistory ω) c) := by
  obtain ⟨E,hm,hp,he⟩ := native_pair_own_release B₀ B₁ h₀ h₁ hμ
  refine ⟨E,hm,hp,fun ω hω c ↦ ?_⟩
  have hh := he ω hω c
  exact ⟨hh.1,hh.2,fun _ ↦ hh.2,fun _ ↦ hh.1⟩

end
end MindFormal.CompanionNativeSupport

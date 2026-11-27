import MindFormal.Example.ChoicePreparations.AwarenessSmallNoise
import MindFormal.Example.ChoicePreparations.AwarenessEscape
import MindFormal.Example.ChoicePreparations.AwarenessZero

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.ChoicePreparations.Awareness
noncomputable section
open Set MeasureTheory
open scoped NNReal
variable {Ω : Type*} [MeasurableSpace Ω]

/-- 16.9's counterexample includes admission of its exact source member.
The primitive functions in `mind`, `world`, and `experiment` keep the
nonconstant gain, both full writers, primary deliveries, native focus,
strict-past action returns, ordinary reflection and every required source.
Only the activity amplitude is chosen; no successful path is supplied. -/
theorem admitted_awareness_unnecessary (G : EquationGround Ω Coord)
    (hG : CompletedEquationGround G) {H : ℝ≥0} (hH : 0 < H) :
    ∃ ε : ℝ, ∃ hε : 0 < ε, InstanceAdmission (mind ε) ∧
      0 < G.μ.real
        ({z | ∃ t, (experiment ε hε G hG H).supportRecord H false 0 z = (t, Sum.inl 0)} \
          awarenessEvent (experiment ε hε G hG H) H) := by
  obtain ⟨ε,hε,hp⟩ := awareness_unnecessary G hG hH
  exact ⟨ε,hε,admitted hε,hp⟩

/-- Finite retained native records are the records of the same uncapped
member, using the existing physical finite-horizon constructor. -/
theorem finite_eternal_records (ε : ℝ) (hε : 0 < ε) (G : EquationGround Ω Coord)
    (hG : CompletedEquationGround G) (H : ℝ≥0) :
    ∀ᵐ z ∂G.μ,
      let D := (eternal ε hε G hG).data.toPhysicalBrownianData.globalData z
      ∀ c k,
      (experiment ε hε G hG H).supportRecord H c k z =
        ((D.toFinite H).coupledHistory c).val.val k := by
  filter_upwards [finite_eternal_eq ε hε G hG H] with z hz
  dsimp only
  intro c k
  unfold StateExperiment.supportRecord
  rw [hz]

end
end MindFormal.ChoicePreparations.Awareness

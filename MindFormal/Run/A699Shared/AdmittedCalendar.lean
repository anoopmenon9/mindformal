import MindFormal.Run.A699Shared.CalendarTube
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A699Shared
noncomputable section
open MeasureTheory AccessibleOutcome

variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ : Type*}
  [Fintype T] [Fintype Λ]

/-- AB1.11 on the admitted original mind itself. The solver, its full
state and both native clocks are constructed by admittedConstantData from
the primitive equation instance, completed original ground, causal world
and measurable physical start. All remaining arguments are exactly the
controlled-path, positive independent scalar loading, full coefficient
enclosure and strict native-event conditions of native_calendar_tube_price.
In particular no acquired bank, probability or successful calendar is a
solver input. A random entering state may have the printed E0 allowance.
The expanded statement gives the explicit product/energy bill and the
actual full-state/history event of this same constructed mind. -/
theorem admitted_calendar_tube_price
    (I : EquationInstance N n T Λ (Noisy N n T)) (A : InstanceAdmission I)
    (Q : ConstantInstanceNoise I) (G : EquationGround Ω (Noisy N n T))
    (hG : CompletedEquationGround G) (W : ConstructedWorld I G)
    (X : EquationStart G N n T Λ) :
    letI : IsProbabilityMeasure
      (admittedConstantData I A Q G hG W X).toPhysicalNoiseData.μ := G.probability
    type_of% (native_calendar_tube_price
      (admittedConstantData I A Q G hG W X).toPhysicalNoiseData (groundFiltration G)) := by
  let : IsProbabilityMeasure
    (admittedConstantData I A Q G hG W X).toPhysicalNoiseData.μ := G.probability
  exact native_calendar_tube_price
    (admittedConstantData I A Q G hG W X).toPhysicalNoiseData (groundFiltration G)

end
end MindFormal.A699Shared

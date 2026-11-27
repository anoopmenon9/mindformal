import MindFormal.Chapters.Ch16.A695LogicPaper.SecurityImplementation
import MindFormal.Tools.A695LogicPaper.UnitSampler

set_option linter.style.header false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A695LogicPaper.PrivateSecurity
noncomputable section
open Set MeasureTheory A595Paper PrivatePaper RandomInput BooleanArithmetic
open IntegerProgram IntegerProgram.StrategyInput
open scoped NNReal
attribute [local instance] Classical.propDecidable Classical.decEq

variable {m n : ℕ} (estimate : Fin (m+1) → Fin (n+1) → ℚ) (Q attempts : ℕ)
  {Ω : Type*} [mΩ : MeasurableSpace Ω]
  (P : EnvelopeParameters (viewCount Symbol)) (σs : ℝ) (hs : P.parameters.σ≤σs)
  (ground : EquationGround Ω (PageFamily.Coord (viewCount Symbol+4)))
  (complete : CompletedEquationGround ground)
  (v : Fin (viewCount Symbol+4) → PageFamily.Values)

/-- The same interpreter covers the pure grid as well as every mixed grid.
For Q=1 its zero-width candidate is accepted without a single Draw. -/
theorem native_sampler_law_all (hQ : 1≤Q) (hr : 0<attempts)
    (information : {info : MeasurableSpace Ω // info ≤ (letI := mΩ; ground.filtration 0)})
    {B : Set Ω} (hB : MeasurableSet[information.val] B) :
    ground.μ.real (B ∩ {ω | plannedAcceptance estimate Q (SecurityProgram.bitCount Q) attempts
      P σs hs ground complete v ω=none})=
        SecurityProgram.rejectionPrice Q attempts*ground.μ.real B ∧
    ∀ x,x<Q → ground.μ.real (B ∩ {ω | plannedAcceptance estimate Q
      (SecurityProgram.bitCount Q) attempts P σs hs ground complete v ω=some x})=
        ((1-SecurityProgram.rejectionPrice Q attempts)/(Q : ℝ))*ground.μ.real B := by
  rcases eq_or_lt_of_le hQ with hQ|hQ
  · subst Q
    have hp (ω : Ω) : plannedAcceptance estimate 1 (SecurityProgram.bitCount 1) attempts
        P σs hs ground complete v ω=some 0 := by
      rw [plannedAcceptance_trials,SecurityProgram.unit_grid_no_draw]
      exact SecurityProgram.unit_firstAccepted _ hr
    have hz := (SecurityProgram.pure_grid_no_draws attempts hr).2.2
    constructor
    · simp [hp,hz]
    · intro x hx
      have he : x=0 := by omega
      subst x
      simp [hp,hz]
  · exact native_sampler_law estimate Q attempts P σs hs ground complete v hQ information hB

end
end MindFormal.A695LogicPaper.PrivateSecurity

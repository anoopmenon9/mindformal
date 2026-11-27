import MindFormal.Example.CompanionNativeSupport.SingularProbability
import MindTag
set_option linter.style.header false

namespace MindFormal.CompanionNativeSupport
noncomputable section
open Set MeasureTheory SingularBoundary

/-- 06.13.4. The admitted native one-content cubic-plateau example has
positive activity, relation and both value component amplitudes, but the two
unit value rows coincide. At the original start x=W=v=0,r=3, all proper sum
inputs are natively silent through one, while input three acts at the exact
logarithmic first time with endpoint margin greater than .316. Thus the
finite-record probabilities give the exact three-source unit cube, despite
retaining full II/III/D4, zero-only activity reflection and moving native focus.
No output pattern or zero contrast innovation is an added premise. -/
@[clause "06.13" 4]
theorem result_06_13_4 {Ω : Type*} [MeasurableSpace Ω]
    (G : EquationGround Ω SingularBoundary.Coord) (hG : CompletedEquationGround G) :
    InstanceAdmission mind ∧
    (∀ z, 0 < mind.amplitude z (.inr (.inl 0)) (.inr (.inl 0)) ∧
      0 < mind.amplitude z (.inl (0,0)) (.inl (0,0)) ∧
      ∀ b : Fin 2, 0 < mind.amplitude z (.inr (.inr (.inl (0,b,()))))
        (.inr (.inr (.inl (0,0,()))))) ∧
    (∀ z j, mind.amplitude z (.inr (.inr (.inl (0,0,())))) j -
      mind.amplitude z (.inr (.inr (.inl (0,1,())))) j = 0) ∧
    0 < hitTime ∧ hitTime < 1 ∧
    316/1000 < (1-Real.exp (-1))/2 ∧
    (∀ m : Fin 4, G.μ {ω | firstAction G hG (m : ℝ) (by positivity) ω ≠ none} =
      if m = 3 then 1 else 0) ∧
    (∀ᵐ ω ∂G.μ, firstAction G hG 3 (by norm_num) ω = some (hitTime,0)) :=
  ⟨admitted,component_noise_positive,contrast_noise_zero,
    hitTime_bounds.1,hitTime_bounds.2,endpoint_margin.1,
    native_sum_probability G hG,full_first_action G hG⟩

end
end MindFormal.CompanionNativeSupport

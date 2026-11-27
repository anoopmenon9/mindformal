import MindFormal.Example.A640Settings.GainFinite
import MindTag

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.A640Settings.Native
noncomputable section
variable {Ω : Type*} [MeasurableSpace Ω] (B : EquationGround Ω Coord)
  (hB : CompletedEquationGround B)

/-- Faster learning of the positive element produces a larger native value
and a smaller positive co-present link at a finite horizon, jointly with
arbitrarily high prescribed finite confidence. The common first focus and
action, the ensuing input change, the other value element and both full
writers are part of the constructed original-noise experiments. -/
@[clause "19.64" 1]
theorem result_19_64_1_L646 : ∀ p>0,GainExperimentClaim B hB p :=
  fun _ hp ↦ finite_gain_comparison B hB hp

/-- MS1.4's full moving native family: Q=-3/8, the initial bracket is
5/32, the value gap has derivative 1/4, and the II drift gap has derivative
-3/320 (hence the relation's negative quadratic coefficient). The shared
gain itself changes at -3/20 and -21/100. The final conjunct gives the
finite positive-original-noise version with actual focus/action/return
records. These are local finite comparisons, without a long-term recall
or stationary-distribution conclusion. -/
@[clause "19.64" 5]
theorem result_19_64_5_L646 :
    forecastGrowth gainData (initial 0).val= -3/8 ∧
    A641Practice.fullRelationBracket gainData (after 0) (focus 0) (initial 0).val 0 1=5/32 ∧
    HasDerivAt (fun t ↦ mindValue (gainExt true t) 0 0 ()-
      mindValue (gainExt false t) 0 0 ()) (1/4) 0 ∧
    (∀ high : Bool,HasDerivAt (fun t ↦ gainData.gain
      (fun a b ↦ |assembledResidual gainData (after 0) (gainExt high t) a b|))
        (if high then -21/100 else -3/20) 0) ∧
    HasDerivAt (fun t ↦
      assembledDrift (gainRef true).data (after 0) (focus 0) (gainExt true t) (.inl (0,1))-
      assembledDrift gainData (after 0) (focus 0) (gainExt false t) (.inl (0,1))) (-3/320) 0 ∧
    ∀ p>0,GainExperimentClaim B hB p :=
  ⟨gain_Q,gain_bracket_initial,gain_value_tangent,gain_derivative,
    gain_writer_tangent,result_19_64_1_L646 B hB⟩

end
end MindFormal.A640Settings.Native

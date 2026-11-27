import MindFormal.Tools.BrownianReflectionPrinciple
set_option linter.style.header false

namespace MindFormal.A699Shared
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped NNReal
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {B : ℝ≥0 → Ω → ℝ}

/-- Measurable, everywhere continuous, exactly zero-origin realization of
the same original scalar Brownian path. It needs no completion hypothesis
and agrees with the original process simultaneously at all times almost
surely. Path-law arguments may use its natural filtration internally. -/
def zeroBrownian (hB : IsBrownianReal B μ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  hB.toIsPreBrownianReal.mk B t ω - hB.toIsPreBrownianReal.mk B 0 ω

theorem zeroBrownian_continuous (hB : IsBrownianReal B μ) (ω : Ω) :
    Continuous fun t ↦ zeroBrownian hB t ω :=
  (hB.toIsPreBrownianReal.continuous_mk ω).sub continuous_const

theorem zeroBrownian_measurable (hB : IsBrownianReal B μ) (t : ℝ≥0) :
    Measurable (zeroBrownian hB t) :=
  (hB.toIsPreBrownianReal.measurable_mk t).sub (hB.toIsPreBrownianReal.measurable_mk 0)

theorem zeroBrownian_zero (hB : IsBrownianReal B μ) (ω : Ω) :
    zeroBrownian hB 0 ω = 0 := sub_self _

theorem zeroBrownian_original (hB : IsBrownianReal B μ) :
    ∀ᵐ ω ∂μ, ∀ t, zeroBrownian hB t ω = B t ω := by
  filter_upwards [hB.mk_ae_forall_eq, hB.eval_zero_ae_eq_zero] with ω he hz t
  simp only [zeroBrownian, he, hz, sub_zero]

theorem zeroBrownian_law (hB : IsBrownianReal B μ) :
    IsBrownianReal (zeroBrownian hB) μ := by
  refine ⟨hB.toIsPreBrownianReal.congr ?_, .of_forall (zeroBrownian_continuous hB)⟩
  intro t
  exact (zeroBrownian_original hB).mono fun ω h ↦ (h t).symm

end
end MindFormal.A699Shared

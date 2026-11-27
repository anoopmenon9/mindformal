import MindFormal.Example.A695LogicPaper.TC7PlanWorld
import MindFormal.Run.RestartedExcursion

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.A695LogicPaper.TC7
noncomputable section
open Set MeasureTheory MindFormal.OmissionTests
open scoped NNReal

def smallConstant {ν lam : ℚ} (hν : 0<ν) (hlam : 0<lam)
    (ε : ℝ) (hε : 0<ε) (noise : ℝ) :
    ConstantInstanceNoise (smallInstance hν hlam ε hε noise) where
  matrix := fun c _ ↦ match c with
    | .inr (.inr (.inr _)) => 0
    | _ => noise
  constant := by
    intro z
    funext c k
    rcases c with c | (c | (c | c)) <;>
      simp [smallInstance,smallData,omissionData,RationalMind.toInstance]

theorem plan_input_common {ε : ℝ} (P : FiniteReadPlan ε) {t : ℝ} (ht : 1<t) :
    planInput P false t=planInput P true t := by
  funext i
  have ht0 : ¬t ≤ 0 := by linarith
  simp [planInput,protocolInput,ht0,not_le.mpr ht]

/-- The actual stop and continue drivers are the same loading of the
same original Brownian source. This covers every relation, activity,
value and trace coordinate and makes no independent redraw. -/
theorem plan_drivers_same {Ω : Type*} [MeasurableSpace Ω] {ε noise : ℝ}
    (hε : ε∈Ioc (0 : ℝ) (1/10000000000)) (P : FiniteReadPlan ε) (hn : 0<noise)
    (ground : EquationGround Ω Unit) (complete : CompletedEquationGround ground) :
    let stop := planExperiment hε P noise hn ground complete false
    let cont := planExperiment hε P noise hn ground complete true
    ∀ᵐ ω ∂ground.μ,∀ t ≤ planHorizon P,∀ c,
      (stop.supportHistory ω).driver t c=(cont.supportHistory ω).driver t c := by
  intro stop cont
  let C := smallConstant P.hν P.hlam ε hε.1 noise
  filter_upwards [physicalBrownian_good_ae stop.own.data.toPhysicalNoiseData,
    physicalBrownian_good_ae cont.own.data.toPhysicalNoiseData,
    stop.ownPath_constant C,cont.ownPath_constant C] with ω hs hc hsp hcp t ht c
  rw [stop.own_driver_eq hs,cont.own_driver_eq hc,hsp t ht,hcp t ht]
  rfl

end
end MindFormal.A695LogicPaper.TC7

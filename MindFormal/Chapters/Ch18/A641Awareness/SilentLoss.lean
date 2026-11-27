import MindTag
import MindFormal.Chapters.Ch19.SilentTwin
import MindFormal.Chapters.Ch19.SilentExample

set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A641Awareness
noncomputable section
open Set MeasureTheory ProjectedHistory ProjectedWriter SilentTwin SilentExample
open scoped NNReal BigOperators
variable {N n : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ]

/-- PV20.1.7 at its additive matched-noise hold. The second full path is
constructed by the decaying row translation and identified by coupled
uniqueness. The resulting Agreement retains x/v/r, complete native records,
actual strict-past returns, focus pulses and the physical regulator. -/
@[clause "23.10" 40]
theorem result_23_10_40_general_L645 {Ω J : Type*} [MeasurableSpace Ω] [Fintype J]
    (E E' : StateExperiment Ω N n T Λ J)
    (hm : E'.mind = E.mind) (hg : E'.ground = E.ground)
    (hH : E'.horizon = E.horizon) (hworld : E'.world.world = E.world.world)
    (w : Ω → Fin N → Fin N → ℝ)
    (hs : ∀ ω, (E'.start.state ω).val = shift (E.start.state ω).val (w ω))
    (S : Submodule ℝ (EuclideanSpace ℝ (Fin N)))
    (hw : ∀ ω i, WithLp.toLp 2 (w ω i) ∈ Sᗮ)
    (f : CoordinateIndex (Fin N) n T Λ → J →
      Lp ℝ 2 (volume.restrict (Ioc (0 : ℝ) (E.horizon : ℝ))))
    (h0 : ∀ c j, ∀ᵐ ω ∂E.ground.μ,
      ∀ᵐ (s : ℝ≥0) ∂MathFin.ItoIntegralCLM.timeMeasure_T E.horizon,
        E.ownLoading ω s c j = f c j (s : ℝ))
    (h1 : ∀ c j, ∀ᵐ ω ∂E.ground.μ,
      ∀ᵐ (s : ℝ≥0) ∂MathFin.ItoIntegralCLM.timeMeasure_T E.horizon,
        E'.ownLoading ω s c j = f c j (s : ℝ)) :
    ∀ᵐ ω ∂E.ground.μ, ∀ H : ℝ≥0,
      (∀ t ∈ Icc (0 : ℝ) H, WithLp.toLp 2 ((E.supportHistory ω).x t) ∈ S) →
        Agreement (E.supportHistory ω) (E'.supportHistory ω) H (w ω) := by
  exact SilentTwin.silent_twin_own E E' hm hg hH hworld w hs S hw f h0 h1

variable {Ω : Type*} [MeasurableSpace Ω]

/-- A nonvacuous actual family for PV20.1.7: all nontrace original
amplitudes are nonzero, gain is nonconstant, actual focus and action fire,
and actual acts change subsequent returns. The symmetric subspace and
strict loss of the nonzero prepared contrast are derived internally. -/
@[clause "23.10" 40]
theorem result_23_10_40_instance_L645 (c : ℝ) (hc : c ≠ 0)
    (G : EquationGround Ω Unit) (hG : CompletedEquationGround G) :
    ∀ᵐ ω ∂G.μ,
      (∀ t, 0 ≤ t →
        WithLp.toLp 2 (((experiment 0 G hG).supportHistory ω).x t) ∈ senderSpace ∧
        WithLp.toLp 2 (((experiment 0 G hG).supportHistory ω).p t) ∈ senderSpace) ∧
      (∀ H : ℝ≥0, SilentTwin.Agreement ((experiment 0 G hG).supportHistory ω)
        ((experiment c G hG).supportHistory ω) H (preparation c)) ∧
      ∀ t, 0 ≤ t →
        let R := (experiment 0 G hG).supportHistory ω
        let R' := (experiment c G hG).supportHistory ω
        let contrast := mindRelation (R'.state t) 0 1 - mindRelation (R'.state t) 0 2
        contrast = 2*c*Real.exp (-∫ s in (0:ℝ)..t, ProjectedHistory.loss R 0 s) ∧
        (0 < t → |contrast| < |2*c|) := by
  exact SilentExample.prepared_silent_loss c hc G hG

end
end MindFormal.A641Awareness

import MindFormal.Chapters.Ch19.SilentExample
import MindTag

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.A641Practice
noncomputable section
open Set MeasureTheory
open scoped NNReal

/-- The earlier PV20.1.7 contract applies to actual own-noise experiments.
Matching additive loading derives the common innovations; the native
focus, action, pulse, input and floor records are consequences of the
coupled uniqueness proof. Only the printed subspace hold is supplied. -/
theorem silent_records_under_subspace {Ω J : Type*} [MeasurableSpace Ω] [Fintype J]
    {N n : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ]
    (E E' : StateExperiment Ω N n T Λ J) (K : ConstantInstanceNoise E.mind)
    (hm : E'.mind=E.mind) (hg : E'.ground=E.ground)
    (hH : E'.horizon=E.horizon) (hworld : E'.world.world=E.world.world)
    (w : Ω → Fin N → Fin N → ℝ)
    (hs : ∀ ω,(E'.start.state ω).val=ProjectedWriter.shift (E.start.state ω).val (w ω))
    (S : Submodule ℝ (EuclideanSpace ℝ (Fin N)))
    (hw : ∀ ω i,WithLp.toLp 2 (w ω i) ∈ Sᗮ) :
    ∀ᵐ ω ∂E.ground.μ,∀ H : ℝ≥0,
      (∀ t ∈ Icc (0:ℝ) H,WithLp.toLp 2 ((E.supportHistory ω).x t) ∈ S) →
      SilentTwin.Agreement (E.supportHistory ω) (E'.supportHistory ω) H (w ω) :=
  SilentTwin.silent_twin_own_constant E E' K hm hg hH hworld w hs S hw

/-- RD2's stronger silent-storage family is nonempty on the original
equations. The admitted experiments have nonzero common additive noise,
moving gain, both value elements, both writers, native releases and
act-responsive returns. Symmetry derives both subspace holds and every
complete nonrelation record equality. Positive receiver dose, derived
from the entering state, gives strict loss at every positive time.
This is the prepared family asserted in RD2, not a teaching assertion. -/
@[clause "24.6" 4]
theorem result_24_6_4_L646 {Ω : Type*} [MeasurableSpace Ω]
    (c : ℝ) (hc : c≠0) (G : EquationGround Ω Unit) (hG : CompletedEquationGround G) :
    ∀ᵐ ω ∂G.μ,
      (∀ t,0≤t →
        WithLp.toLp 2 (((SilentExample.experiment 0 G hG).supportHistory ω).x t) ∈
          SilentExample.senderSpace ∧
        WithLp.toLp 2 (((SilentExample.experiment 0 G hG).supportHistory ω).p t) ∈
          SilentExample.senderSpace) ∧
      (∀ H : ℝ≥0,SilentTwin.Agreement
        ((SilentExample.experiment 0 G hG).supportHistory ω)
        ((SilentExample.experiment c G hG).supportHistory ω) H (SilentExample.preparation c)) ∧
      ∀ t,0≤t →
        let R := (SilentExample.experiment 0 G hG).supportHistory ω
        let R' := (SilentExample.experiment c G hG).supportHistory ω
        let contrast := mindRelation (R'.state t) 0 1-mindRelation (R'.state t) 0 2
        contrast=2*c*Real.exp (-∫ s in (0:ℝ)..t,ProjectedHistory.loss R 0 s) ∧
        (0<t → |contrast| < |2*c|) :=
  SilentExample.prepared_silent_loss c hc G hG

end
end MindFormal.A641Practice

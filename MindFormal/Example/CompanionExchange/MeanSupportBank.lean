import MindFormal.Example.CompanionExchange.MeanSupportIndependent
import MindFormal.Tools.CompanionExchange.CodedBank

set_option linter.style.header false

namespace MindFormal.CompanionExchange.MeanSupport
noncomputable section
open Set MeasureTheory ProbabilityTheory DeterministicBrownianShift.Joint
open scoped NNReal

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 mΩ} {B : Coord → ℝ≥0 → Ω → ℝ}

theorem valuesGround (hB : BrownianFiltration μ ℱ B) :
    BrownianFiltration μ ℱ (fun d : Fin 2 ↦ B (valueIndex d)) :=
  CompanionNativeSupport.subsource_ground hB valueIndex valueIndex_injective

theorem valuesBank_original (hB : BrownianFiltration μ ℱ B) :
    sourceBank (valuesGround hB) =ᵐ[μ] originalValues hB := by
  have h0 : ∀ᵐ ω ∂μ, ∀ d t, continuousSource hB (valueIndex d) t ω = B (valueIndex d) t ω :=
    ae_all_iff.mpr fun d ↦ (hB.brownian (valueIndex d)).mk_ae_forall_eq
  have h1 : ∀ᵐ ω ∂μ, ∀ d t,
      continuousSource (valuesGround hB) d t ω = B (valueIndex d) t ω :=
    ae_all_iff.mpr fun d ↦ ((valuesGround hB).brownian d).mk_ae_forall_eq
  filter_upwards [h0, h1] with ω h0 h1
  funext d
  ext t
  exact (h1 d t).trans (h0 d t).symm

theorem presence_bank_independent (hB : BrownianFiltration μ ℱ B) (H : ℝ≥0) :
    IndepFun (fun ω ↦ closedPresence H (originalSubsystem hB ω))
      (sourceBank (valuesGround hB)) μ := by
  have hi := (subsystem_values_independent hB).comp (closedPresence_measurable H) measurable_id
  exact hi.congr (.of_forall fun _ ↦ rfl) (valuesBank_original hB).symm

end
end MindFormal.CompanionExchange.MeanSupport

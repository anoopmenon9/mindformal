import MindFormal.Tools.CompanionExchange.IndependentPresence
import MindFormal.Tools.CompanionExchange.SourceCode

set_option linter.style.header false

namespace MindFormal.CompanionExchange
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped NNReal

abbrev SourceBank (J : Type*) := J → C(ℝ≥0, ℝ)

def codedBank {J : Type*} (η τ : ℝ) (H : ℝ≥0) (p : PresenceCode)
    (w : SourceBank J) : J → ℝ := fun j ↦ codedValue η τ H p (w j)

theorem codedBank_measurable {J : Type*} (η τ : ℝ) (H : ℝ≥0) :
    Measurable (fun z : C1Presence H × SourceBank J ↦ codedBank η τ H z.1.val z.2) := by
  apply Measurable.of_eval
  intro j
  exact (codedValue_continuous η τ H).measurable.comp
    (f := fun z : C1Presence H × SourceBank J ↦ (z.1.val,z.2 j))
    ((measurable_subtype_coe.comp measurable_fst).prodMk
      ((measurable_pi_apply j).comp measurable_snd))

variable {Ω J : Type*} [mΩ : MeasurableSpace Ω] [Finite J]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ}

def sourceBank (hB : BrownianFiltration μ ℱ B) (ω : Ω) : SourceBank J :=
  fun j ↦ sourceCode hB j ω

omit [Finite J] [IsProbabilityMeasure μ] in
theorem sourceBank_measurable (hB : BrownianFiltration μ ℱ B) : Measurable (sourceBank hB) :=
  Measurable.of_eval (sourceCode_measurable hB)

theorem source_coded_law (hB : BrownianFiltration μ ℱ B)
    {η τ : ℝ} (hη : 0 < η) (hτ : 0 < τ) (H : ℝ≥0) (p : C1Presence H) (j : J) :
    HasLaw (fun ω ↦ codedBank η τ H p.val (sourceBank hB ω) j)
      (gaussianReal 0 (varianceClock η τ p.val.1 H).toNNReal) μ := by
  have hr := pathValue_hasLaw (CompanionNativeSupport.one_source_ground hB j)
    hη hτ H p.val.1 p.val.2 p.val.1.continuous p.val.2.continuous
    p.property.1 p.property.2
  apply hr.congr
  filter_upwards [(hB.brownian j).mk_ae_forall_eq] with ω hω
  exact congrArg (pathValue η τ p.val.1 p.val.2 H) (funext hω)

theorem codedBank_coordinate_law (hB : BrownianFiltration μ ℱ B)
    {η τ : ℝ} (hη : 0 < η) (hτ : 0 < τ) (H : ℝ≥0) (p : C1Presence H) (j : J) :
    HasLaw (fun w : SourceBank J ↦ codedBank η τ H p.val w j)
      (gaussianReal 0 (varianceClock η τ p.val.1 H).toNNReal) (μ.map (sourceBank hB)) := by
  have hm : Measurable (fun w : SourceBank J ↦ codedBank η τ H p.val w j) :=
    (codedValue_continuous η τ H).measurable.comp
      (f := fun w : SourceBank J ↦ (p.val,w j))
      (measurable_const.prodMk (measurable_pi_apply j))
  exact HasLaw.comp_of_hasLaw_comp hm.aemeasurable
    (f := fun w : SourceBank J ↦ codedBank η τ H p.val w j)
    (X := sourceBank hB) (Y := id)
    (hasLaw_map (sourceBank_measurable hB).aemeasurable) HasLaw.id
    (source_coded_law hB hη hτ H p j)

theorem codedBank_law [Fintype J] (hB : BrownianFiltration μ ℱ B)
    {η τ : ℝ} (hη : 0 < η) (hτ : 0 < τ) (H : ℝ≥0) (p : C1Presence H) :
    HasLaw (codedBank (J := J) η τ H p.val)
      (Measure.pi (fun _ : J ↦ gaussianReal 0 (varianceClock η τ p.val.1 H).toNNReal))
      (μ.map (sourceBank hB)) := by
  have hc : Measurable (codedValue η τ H p.val) :=
    (codedValue_continuous η τ H).measurable.comp
      (f := fun w : C(ℝ≥0, ℝ) ↦ (p.val,w)) (measurable_const.prodMk measurable_id)
  have hi := (sourceCode_iIndep hB).comp (fun _ ↦ codedValue η τ H p.val) (fun _ ↦ hc)
  have hl := hi.hasLaw_pi (source_coded_law hB hη hτ H p)
  have hm : Measurable (codedBank (J := J) η τ H p.val) :=
    Measurable.of_eval fun j ↦ hc.comp (measurable_pi_apply j)
  exact HasLaw.comp_of_hasLaw_comp hm.aemeasurable
    (f := codedBank (J := J) η τ H p.val) (X := sourceBank hB) (Y := id)
    (hasLaw_map (sourceBank_measurable hB).aemeasurable) HasLaw.id hl

end
end MindFormal.CompanionExchange

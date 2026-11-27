import MindFormal.Tools.A695LogicPaper.ConditionalPayment

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.A695LogicPaper.SecurityProgram
noncomputable section
open Set MeasureTheory
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]

/-- A uniform law on every permitted information event identifies the
actual conditional atom probability. No regular conditional kernel or
standard-Borel restriction on the original ground is needed. -/
theorem conditional_atom_constant (info : MeasurableSpace Ω) (hinfo : info≤(mΩ))
    (S : Set Ω) (hS : @MeasurableSet Ω mΩ S) (c : ℝ)
    (huniform : ∀ B : Set Ω,MeasurableSet[info] B → μ.real (B ∩ S)=c*μ.real B) :
    μ[S.indicator (fun _ ↦ (1 : ℝ))|info]=ᵐ[μ] (fun _ ↦ c) := by
  have hi : Integrable (S.indicator (fun _ : Ω ↦ (1 : ℝ))) μ := (integrable_const 1).indicator hS
  apply Filter.EventuallyEq.symm
  apply ae_eq_condExp_of_forall_setIntegral_eq hinfo hi
    (fun _ _ _ ↦ (integrable_const c).integrableOn) ?_ stronglyMeasurable_const.aestronglyMeasurable
  intro B hB _
  simpa only [setIntegral_indicator hS,setIntegral_const,smul_eq_mul,mul_one,one_mul,mul_comm] using
    (huniform B hB).symm

/-- Conditional independence is the source privacy convention. It is
supplied as the usual product of conditional indicator expectations, while
the uniform sampler law is proved from the original private innovations.
Together they give the needed joint-choice law on every information event. -/
theorem conditional_private_atom (info : MeasurableSpace Ω) (hinfo : info≤(mΩ))
    (S T : Set Ω) (hS : @MeasurableSet Ω mΩ S) (hT : @MeasurableSet Ω mΩ T) (c : ℝ)
    (huniform : ∀ B : Set Ω,MeasurableSet[info] B → μ.real (B ∩ S)=c*μ.real B)
    (hprivate : μ[(S ∩ T).indicator (fun _ ↦ (1 : ℝ))|info]=ᵐ[μ]
      (fun ω ↦ μ[S.indicator (fun _ ↦ (1 : ℝ))|info] ω*
        μ[T.indicator (fun _ ↦ (1 : ℝ))|info] ω))
    {B : Set Ω} (hB : MeasurableSet[info] B) :
    μ.real (B ∩ (S ∩ T))=c*μ.real (B ∩ T) := by
  have hconst := @conditional_atom_constant Ω mΩ μ _ info hinfo S hS c huniform
  have hiS : Integrable ((S ∩ T).indicator (fun _ : Ω ↦ (1 : ℝ))) μ :=
    (integrable_const 1).indicator (hS.inter hT)
  have hiT : Integrable (T.indicator (fun _ : Ω ↦ (1 : ℝ))) μ :=
    (integrable_const 1).indicator hT
  have he : μ[(S ∩ T).indicator (fun _ ↦ (1 : ℝ))|info]=ᵐ[μ]
      (fun ω ↦ c*μ[T.indicator (fun _ ↦ (1 : ℝ))|info] ω) := by
    filter_upwards [hprivate,hconst] with ω hp hc
    rw [hp,hc]
  calc
    μ.real (B ∩ (S ∩ T))=∫ ω in B,μ[(S ∩ T).indicator (fun _ ↦ (1 : ℝ))|info] ω ∂μ := by
      rw [setIntegral_condExp hinfo hiS hB,setIntegral_indicator (hS.inter hT),
        setIntegral_const,smul_eq_mul,mul_one]
    _ = ∫ ω in B,c*μ[T.indicator (fun _ ↦ (1 : ℝ))|info] ω ∂μ :=
      integral_congr_ae (ae_restrict_of_ae he)
    _ = c*μ.real (B ∩ T) := by
      rw [integral_const_mul,setIntegral_condExp hinfo hiT hB,setIntegral_indicator hT,
        setIntegral_const,smul_eq_mul,mul_one]

end
end MindFormal.A695LogicPaper.SecurityProgram

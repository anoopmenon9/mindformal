import MindFormal.Chapters.Ch16.A695LogicPaper.DrawProgramCoefficients
import MindFormal.Run.A695LogicPaper.PrimaryBill
import MindFormal.Tools.A695LogicPaper.ConditionalCost
import MindFormal.Chapters.Ch16.A695LogicPaper.PaperCost

set_option linter.style.header false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A695LogicPaper.PrivatePaper
noncomputable section
open Set MeasureTheory A595Paper Logic.L82.Paper
open scoped NNReal
variable {Γ Ω : Type*} [Fintype Γ] [mΩ : MeasurableSpace Ω]
  (P : EnvelopeParameters (viewCount Γ)) (σs : ℝ)
  (E : StateExperiment Ω (viewCount Γ+4) 2 Unit Unit (PageFamily.Coord (viewCount Γ+4)))
  (initial : Tape Γ) (draw : View Γ) (bit : Bool → Γ)
  (start : Command Γ) (table : View Γ → Command Γ)
  (C : ProgramCoefficients P σs E initial draw bit start table)

def generalProcessingRate (ω : Ω) (t : ℝ) : ℝ :=
  P.parameters.κ ((E.supportHistory ω).input t) 1-
    P.parameters.κ ((E.supportHistory ω).input t) 0

include C in
/-- The bound includes every erroneous command branch and its actual
sensory pattern. It keeps both payment channels and the signed primary flow. -/
theorem general_processing_rate (hκ : P.parameters.κ=paperDelivery (viewCount Γ))
    (ω : Ω) (hg : E.own.data.toPhysicalNoiseData.Good ω) (t : ℝ) (ht : t∈Icc 0 (E.horizon : ℝ)) :
    |generalProcessingRate P E ω t|≤9/4 := by
  obtain ⟨fg,_,hfg,he⟩ := program_input_code P σs E initial
    draw bit start table C ω hg t ht
  simpa only [generalProcessingRate,hκ,he] using paper_processing_rate (viewCount Γ) fg hfg

include C in
/-- Integration is on the original native run, including failed prefixes.
Fixed-history input measurability and finite-horizon identification establish
integrability before the explicit 9H/4 processing bound is used. -/
theorem general_processing_bill (hκ : P.parameters.κ=paperDelivery (viewCount Γ))
    (ω : Ω) (hg : E.own.data.toPhysicalNoiseData.Good ω) :
    IntegrableOn (fun t ↦ |generalProcessingRate P E ω t|) (Icc (0 : ℝ) E.horizon) ∧
    0≤primaryMagnitude E P.parameters.κ ω ∧
    primaryMagnitude E P.parameters.κ ω≤9*(E.horizon : ℝ)/4 := by
  let G := E.supportHistory ω
  let D := G.toFinite E.horizon
  have hfinite : Measurable (D.world.input (D.coupledHistory false).val) :=
    D.world.measurable _ (D.coupledHistory false).property
  have he : G.input=ᵐ[volume.restrict (Icc (0 : ℝ) E.horizon)]
      D.world.input (D.coupledHistory false).val := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    exact physicalGlobal_input_eq G E.horizon t ht
  have hu := hfinite.aestronglyMeasurable.restrict.congr he.symm
  have hk := P.parameters.κ.continuous_of_finiteDimensional
  have hv := hk.comp_aestronglyMeasurable hu
  have hr := ((continuous_apply (1 : Fin 2)).comp_aestronglyMeasurable hv).sub
    ((continuous_apply (0 : Fin 2)).comp_aestronglyMeasurable hv)
  have hb : ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) E.horizon),
      ‖|generalProcessingRate P E ω t|‖≤9/4 := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    simpa only [Real.norm_eq_abs,abs_abs] using
      general_processing_rate P σs E initial draw bit start table C hκ ω hg t ht
  have hi : IntegrableOn (fun t ↦ |generalProcessingRate P E ω t|)
      (Icc (0 : ℝ) E.horizon) :=
    ⟨continuous_abs.comp_aestronglyMeasurable hr,HasFiniteIntegral.of_bounded hb⟩
  refine ⟨hi,integral_nonneg (fun _ ↦ abs_nonneg _),?_⟩
  have h := integral_mono_ae hi (integrable_const (9/4 : ℝ))
    (hb.mono (fun _ h ↦ by simpa only [Real.norm_eq_abs,abs_abs] using h))
  have h' : primaryMagnitude E P.parameters.κ ω≤
      (E.horizon : ℝ)*(9/4) := by
    simpa only [primaryMagnitude,generalProcessingRate,integral_const,
      measureReal_restrict_apply_univ,
      Real.volume_real_Icc_of_le E.horizon.coe_nonneg,sub_zero,smul_eq_mul] using h
  exact h'.trans_eq (by ring)

include C in
/-- The original-ground bill is integrable across outcomes, including all
failed executions. The physical good set has full measure; no successful
computation event is imposed to obtain this cost bound. -/
theorem general_processing_integrable (hκ : P.parameters.κ=paperDelivery (viewCount Γ)) :
    Integrable (primaryMagnitude E P.parameters.κ) E.ground.μ := by
  let := E.ground.probability
  refine ⟨(primaryMagnitude_measurable E P.parameters.κ
    P.parameters.κ.continuous_of_finiteDimensional).aestronglyMeasurable,?_⟩
  apply HasFiniteIntegral.of_bounded (C := 9*(E.horizon : ℝ)/4)
  filter_upwards [physicalBrownian_good_ae E.own.data.toPhysicalNoiseData] with ω hg
  have hb := general_processing_bill P σs E initial draw bit start table C hκ ω hg
  simpa only [Real.norm_eq_abs,abs_of_nonneg hb.2.1] using hb.2.2

include C in
/-- Every declared smaller information field receives the same explicit
conditional processing cap. Additional calibrated fees and later baseline
costs are charged separately by the total-payment theorem. -/
theorem general_conditional_processing (hκ : P.parameters.κ=paperDelivery (viewCount Γ))
    (information : {info : MeasurableSpace Ω // info≤(mΩ)}) :
    E.ground.μ[primaryMagnitude E P.parameters.κ|information.val]≤ᵐ[E.ground.μ]
      (fun _ ↦ 9*(E.horizon : ℝ)/4) := by
  let := E.ground.probability
  apply SecurityProgram.conditional_processing_cap E.ground.μ information.val information.property
    (primaryMagnitude E P.parameters.κ)
    (general_processing_integrable P σs E initial draw bit start table C hκ)
  filter_upwards [physicalBrownian_good_ae E.own.data.toPhysicalNoiseData] with ω hg
  exact (general_processing_bill P σs E initial draw bit start table C hκ ω hg).2.2

end
end MindFormal.A695LogicPaper.PrivatePaper

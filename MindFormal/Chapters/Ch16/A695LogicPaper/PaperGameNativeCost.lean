import MindFormal.Chapters.Ch16.A695LogicPaper.PaperPaymentExperiment
import MindFormal.Run.A695LogicPaper.PrimaryBill

set_option linter.style.header false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A695LogicPaper.PaperGames
noncomputable section
open Set MeasureTheory A595Paper PrivatePaper Logic.L82.Paper
open scoped NNReal
variable {Γ Ω : Type*} [Fintype Γ] [MeasurableSpace Ω]
  (P : EnvelopeParameters (viewCount Γ)) (σs : ℝ)
  (E : StateExperiment Ω (viewCount Γ+4) 2 Unit Unit (PageFamily.Coord (viewCount Γ+4)))
  (initial : Tape Γ) (draw : View Γ) (bit : Bool → Γ)
  (start : Command Γ) (table : View Γ → Command Γ)
  (C : ProgramCoefficients P σs E initial draw bit start table)

def actualGameLoss (ω : Ω) : ℝ :=
  ∫ t in Icc (0 : ℝ) E.horizon,
    P.parameters.κ ((E.supportHistory ω).input t) 1-
      P.parameters.κ ((E.supportHistory ω).input t) 0

include C in
/-- The signed primary loss is nonnegative and bounded on every branch,
including erroneous foregrounds and late or failed computations. -/
theorem game_program_rate (hκ : P.parameters.κ=gameDelivery (viewCount Γ))
    (ω : Ω) (hg : E.own.data.toPhysicalNoiseData.Good ω) (t : ℝ)
    (ht : t∈Icc 0 (E.horizon : ℝ)) :
    0 ≤ P.parameters.κ ((E.supportHistory ω).input t) 1-
      P.parameters.κ ((E.supportHistory ω).input t) 0 ∧
    P.parameters.κ ((E.supportHistory ω).input t) 1-
      P.parameters.κ ((E.supportHistory ω).input t) 0 ≤ 9/4 := by
  rw [hκ,input_native_history _ E.horizon t ht,C.read ω hg t ht,draw_observation_code]
  exact game_code_rate _ _

include C in
/-- Integrate the actual primary deliveries on the same full physical run.
The reserved ports have equal background throughout this interval. -/
theorem game_program_cost (hκ : P.parameters.κ=gameDelivery (viewCount Γ))
    (ω : Ω) (hg : E.own.data.toPhysicalNoiseData.Good ω) :
    actualGameLoss P E ω=primaryMagnitude E P.parameters.κ ω ∧
    0 ≤ actualGameLoss P E ω ∧ actualGameLoss P E ω ≤ 9*(E.horizon : ℝ)/4 := by
  let G:=E.supportHistory ω
  let D:=G.toFinite E.horizon
  let rate:=fun t ↦ P.parameters.κ (G.input t) 1-P.parameters.κ (G.input t) 0
  have hfinite : Measurable (D.world.input (D.coupledHistory false).val):=
    D.world.measurable _ (D.coupledHistory false).property
  have he : G.input=ᵐ[volume.restrict (Icc (0 : ℝ) E.horizon)]
      D.world.input (D.coupledHistory false).val := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    exact physicalGlobal_input_eq G E.horizon t ht
  have hu:=hfinite.aestronglyMeasurable.restrict.congr he.symm
  have hk:=P.parameters.κ.continuous_of_finiteDimensional.comp_aestronglyMeasurable hu
  have hr : AEStronglyMeasurable rate (volume.restrict (Icc (0 : ℝ) E.horizon)):=
    ((continuous_apply (1 : Fin 2)).comp_aestronglyMeasurable hk).sub
      ((continuous_apply (0 : Fin 2)).comp_aestronglyMeasurable hk)
  have hb : ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) E.horizon),0 ≤ rate t ∧ rate t ≤ 9/4 := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    exact game_program_rate P σs E initial draw bit start table C hκ ω hg t ht
  have hi : Integrable rate (volume.restrict (Icc (0 : ℝ) E.horizon)):=
    ⟨hr,HasFiniteIntegral.of_bounded (hb.mono fun _ h ↦ by
      simpa only [Real.norm_eq_abs,abs_of_nonneg h.1] using h.2)⟩
  have hnonneg : 0 ≤ actualGameLoss P E ω:=integral_nonneg_of_ae (hb.mono fun _ h ↦ h.1)
  have hupper:=integral_mono_ae hi (integrable_const (9/4 : ℝ)) (hb.mono fun _ h ↦ h.2)
  have hup : actualGameLoss P E ω ≤ (E.horizon : ℝ)*(9/4) := by
    simpa only [actualGameLoss,rate,G,integral_const,measureReal_restrict_apply_univ,
      Real.volume_real_Icc_of_le E.horizon.coe_nonneg,sub_zero,smul_eq_mul] using hupper
  refine ⟨?_,hnonneg,hup.trans_eq (by ring)⟩
  apply integral_congr_ae
  filter_upwards [hb] with t ht
  exact (abs_of_nonneg ht.1).symm

include C in
/-- The processing term is integrable across the original noise outcomes.
Its expectation is charged once, including failures. -/
theorem game_program_cost_integrable (hκ : P.parameters.κ=gameDelivery (viewCount Γ)) :
    Integrable (actualGameLoss P E) E.ground.μ := by
  let := E.ground.probability
  have hb : ∀ᵐ ω ∂E.ground.μ,actualGameLoss P E ω=primaryMagnitude E P.parameters.κ ω ∧
      0 ≤ actualGameLoss P E ω ∧ actualGameLoss P E ω ≤ 9*(E.horizon : ℝ)/4 := by
    filter_upwards [physicalBrownian_good_ae E.own.data.toPhysicalNoiseData] with ω hg
    exact game_program_cost P σs E initial draw bit start table C hκ ω hg
  refine ⟨(primaryMagnitude_measurable E P.parameters.κ
    P.parameters.κ.continuous_of_finiteDimensional).aestronglyMeasurable.congr
      (hb.mono fun _ h ↦ h.1.symm),?_⟩
  exact HasFiniteIntegral.of_bounded (hb.mono fun _ h ↦ by
    simpa only [Real.norm_eq_abs,abs_of_nonneg h.2.1] using h.2.2)

end
end MindFormal.A695LogicPaper.PaperGames

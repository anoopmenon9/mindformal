import MindFormal.Chapters.Ch12.LeadConfidence.Calibration
import MindFormal.Chapters.Ch12.LeadConfidence.Intervals
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false
namespace MindFormal.LeadConfidence
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory

/-- The report residual's mean on the completed law is exactly the
conditional confidence minus conditional correct-first probability. -/
theorem completed_residual_mean {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (D C : Set Ω)
    (hC : MeasurableSet C)
    (Q : Ω → ℝ) (hi : IntegrableOn Q D μ) :
    (∫ ω,Q ω-C.indicator (fun _ ↦ (1:ℝ)) ω ∂μ[|D])=
      (∫ ω in D,Q ω ∂μ)/μ.real D-μ.real (D ∩ C)/μ.real D := by
  have hci : Integrable (C.indicator (fun _ ↦ (1:ℝ))) (μ.restrict D) :=
    (integrable_const _).indicator hC
  rw [ProbabilityTheory.cond,integral_smul_measure,integral_sub hi hci,integral_indicator hC,
    Measure.restrict_restrict hC,setIntegral_const]
  simp only [ENNReal.toReal_inv,smul_eq_mul,mul_one,Measure.real,inter_comm]
  ring

/-- Both item overestimation and excess concentration on the chosen binary
answer are the same completed-report statistic, including its denominator. -/
theorem completed_binary_readings {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (D C : Set Ω)
    (hD : MeasurableSet D) (hC : MeasurableSet C)
    (Q : Ω → ℝ) (hi : IntegrableOn Q D μ) :
    ((∫ ω in D,Q ω ∂μ)/μ.real D-μ.real (D ∩ C)/μ.real D)=
      μ.real (D ∩ Cᶜ)/μ.real D-(∫ ω in D,1-Q ω ∂μ)/μ.real D := by
  have hpart : μ.real (D ∩ C)+μ.real (D ∩ Cᶜ)=μ.real D := by
    rw [← measureReal_union (disjoint_left.mpr (by intro a ha hb; exact hb.2 ha.2)) (hD.inter hC.compl)]
    congr 1
    ext x
    simp only [mem_union,mem_inter_iff,mem_compl_iff]
    tauto
  rw [integral_sub (integrable_const 1) hi,setIntegral_const,smul_eq_mul,mul_one]
  rw [← sub_div,← sub_div]
  congr 1
  linarith

/-- On the original completion law, calibration is exactly OC1.11. The
registered sampling rule supplies the law, but cannot supply this equality. -/
theorem completed_calibration {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (D : Set Ω) (hpos : μ D≠0)
    (Q : Ω → ℝ) (hQ : Measurable Q) (hi : Integrable Q μ[|D])
    (C : Set Ω) (hC : MeasurableSet C) :
    (μ[|D])[C.indicator (fun _ ↦ (1:ℝ)) | MeasurableSpace.comap Q inferInstance] =ᵐ[μ[|D]] Q ↔
      ∀ I, MeasurableSet[MeasurableSpace.comap Q inferInstance] I → 0<(μ[|D]).real I →
        (∫ ω in I,Q ω ∂μ[|D])/(μ[|D]).real I-(μ[|D]).real (I ∩ C)/(μ[|D]).real I=0 := by
  have := cond_isProbabilityMeasure hpos
  exact calibration_iff_bins μ[|D] Q hQ hi C hC

end
end MindFormal.LeadConfidence

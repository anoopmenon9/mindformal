import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import Mathlib.Probability.ConditionalProbability
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false
namespace MindFormal.LeadConfidence
noncomputable section
open Set MeasureTheory ProbabilityTheory

/-- OC1.11 on the normalized completed-report law: calibration is equivalent
to zero gap in every positive-mass category measurable from the report.
No assumption about representative question sampling appears in either side. -/
theorem calibration_iff_bins {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Q : Ω → ℝ) (hQ : Measurable Q) (hiQ : Integrable Q μ)
    (C : Set Ω) (hC : MeasurableSet C) :
    μ[C.indicator (fun _ ↦ (1:ℝ)) | MeasurableSpace.comap Q inferInstance] =ᵐ[μ] Q ↔
      ∀ s, MeasurableSet[MeasurableSpace.comap Q inferInstance] s → 0 < μ.real s →
        (∫ ω in s,Q ω ∂μ)/μ.real s-μ.real (s ∩ C)/μ.real s=0 := by
  classical
  let m := MeasurableSpace.comap Q inferInstance
  have hm : m ≤ mΩ := hQ.comap_le
  have hiC : Integrable (C.indicator (fun _ ↦ (1:ℝ))) μ :=
    (integrable_const _).indicator hC
  have hmeas : StronglyMeasurable[m] Q := (measurable_iff_comap_le.mpr le_rfl).stronglyMeasurable
  have integrals (s : Set Ω) :
      (∫ ω in s,C.indicator (fun _ ↦ (1:ℝ)) ω ∂μ)=μ.real (s ∩ C) := by
    rw [integral_indicator hC,Measure.restrict_restrict hC,setIntegral_const]
    simp only [smul_eq_mul,mul_one,Measure.real,inter_comm]
  constructor
  · intro hc s hs hp
    have heq := setIntegral_congr_ae (hm _ hs) (hc.mono fun _ h _ ↦ h)
    rw [setIntegral_condExp hm hiC hs,integrals] at heq
    rw [← heq,sub_self]
  · intro bins
    apply Filter.EventuallyEq.symm
    apply ae_eq_condExp_of_forall_setIntegral_eq hm hiC (fun _ _ _ ↦ hiQ.integrableOn)
    · intro s hs _
      rw [integrals]
      by_cases hp : 0 < μ.real s
      · have h := sub_eq_zero.mp (bins s hs hp)
        exact (div_left_inj' hp.ne').mp h
      · have hz : μ.real s=0 := le_antisymm (not_lt.mp hp) measureReal_nonneg
        have hmz : μ s=0 := (measureReal_eq_zero_iff (measure_ne_top μ s)).mp hz
        have hc0 : μ.real (s ∩ C)=0 := by
          exact le_antisymm ((measureReal_mono inter_subset_left).trans hz.le) measureReal_nonneg
        rw [hc0,Measure.restrict_eq_zero.mpr hmz,integral_zero_measure]
    · exact hmeas.aestronglyMeasurable

/-- Conditioning on the whole lead is sufficient; the tower passes to the
registered report even when the scale identifies distinct leads. -/
theorem lead_calibration_sufficient {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (F : ℝ → ℝ) (lead : Ω → ℝ) (hlead : Measurable lead)
    (hF : Measurable F) (C : Set Ω)
    (cal : μ[C.indicator (fun _ ↦ (1:ℝ)) | MeasurableSpace.comap lead inferInstance]
      =ᵐ[μ] fun ω ↦ F (lead ω)) :
    μ[C.indicator (fun _ ↦ (1:ℝ)) | MeasurableSpace.comap (F ∘ lead) inferInstance]
      =ᵐ[μ] fun ω ↦ F (lead ω) := by
  classical
  let m := MeasurableSpace.comap lead inferInstance
  let r := MeasurableSpace.comap (F ∘ lead) inferInstance
  have hrm : r ≤ m := by
    dsimp [r,m]
    rw [← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono hF.comap_le
  have hm := hlead.comap_le
  have hQi : Integrable (fun ω ↦ F (lead ω)) μ := integrable_condExp.congr cal
  have hQm : StronglyMeasurable[r] (fun ω ↦ F (lead ω)) :=
    (measurable_iff_comap_le.mpr le_rfl).stronglyMeasurable
  calc
    _ =ᵐ[μ] μ[μ[C.indicator (fun _ ↦ (1:ℝ)) | m] | r] :=
      (condExp_condExp_of_le hrm hm).symm
    _ =ᵐ[μ] μ[(fun ω ↦ F (lead ω)) | r] := condExp_congr_ae cal
    _ =ᵐ[μ] fun ω ↦ F (lead ω) := Filter.EventuallyEq.of_eq
      (condExp_of_stronglyMeasurable (hrm.trans hm) hQm hQi)

end
end MindFormal.LeadConfidence

import Mathlib.Probability.Distributions.Exponential
set_option linter.style.header false

/-! The unit-rate exponential observation is absolutely continuous and
positive. It is an independent analysis measure, with no state reset. -/
namespace MindFormal.A617Settling
noncomputable section
open Set MeasureTheory ProbabilityTheory

instance unitExp_probability : IsProbabilityMeasure (expMeasure 1) :=
  isProbabilityMeasure_expMeasure zero_lt_one

theorem unitExp_ac : expMeasure 1 ≪ (volume : Measure ℝ) :=
  withDensity_absolutelyContinuous volume _

theorem unitExp_positive : ∀ᵐ t ∂expMeasure 1, 0 < t := by
  have hz : expMeasure 1 (Iio (0 : ℝ)) = 0 := by
    change (volume.withDensity (exponentialPDF 1)) (Iio (0 : ℝ)) = 0
    rw [withDensity_apply _ measurableSet_Iio]
    exact lintegral_exponentialPDF_of_nonpos le_rfl
  have hp : ∀ᵐ t ∂expMeasure 1, t ∉ Iio (0 : ℝ) :=
    measure_eq_zero_iff_ae_notMem.mp hz
  filter_upwards [hp, unitExp_ac.ae_le (volume.ae_ne (0 : ℝ))] with t ht hn
  exact lt_of_le_of_ne (not_lt.mp ht) (Ne.symm hn)

theorem unitExp_ae_of_positive {p : ℝ → Prop}
    (h : ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)), p t) : ∀ᵐ t ∂expMeasure 1, p t := by
  have ha : ∀ᵐ t ∂volume, 0 < t → p t :=
    (ae_restrict_iff' measurableSet_Ioi).mp h
  filter_upwards [unitExp_ac.ae_le ha, unitExp_positive] with t ht hp
  exact ht hp

end
end MindFormal.A617Settling

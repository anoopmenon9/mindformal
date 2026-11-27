import Mathlib

set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false

namespace MindFormal.A641Awareness
noncomputable section
open MeasureTheory

variable {Ω V : Type*} [MeasurableSpace Ω] [NormedAddCommGroup V]
  [NormedSpace ℝ V] [CompleteSpace V]

def centeredCovariance (μ : Measure Ω) (f : Ω → ℝ) (g : Ω → V) : V :=
  ∫ ω,(f ω-(∫ z,f z ∂μ)) • (g ω-(∫ z,g z ∂μ)) ∂μ

def standardDeviation (μ : Measure Ω) (f : Ω → V) : ℝ :=
  Real.sqrt (∫ ω,‖f ω-(∫ z,f z ∂μ)‖^2 ∂μ)

omit [CompleteSpace V] in
theorem centeredCovariance_bound (μ : Measure Ω) (f : Ω → ℝ) (g : Ω → V)
    (hf : MemLp (fun ω ↦ f ω-(∫ z,f z ∂μ)) 2 μ)
    (hg : MemLp (fun ω ↦ g ω-(∫ z,g z ∂μ)) 2 μ) :
    ‖centeredCovariance μ f g‖ ≤ standardDeviation μ f*standardDeviation μ g := by
  have hc := integral_mul_le_Lp_mul_Lq_of_nonneg (μ:=μ) Real.HolderConjugate.two_two
    (f:=fun ω ↦ ‖f ω-(∫ z,f z ∂μ)‖) (g:=fun ω ↦ ‖g ω-(∫ z,g z ∂μ)‖)
    (.of_forall fun _ ↦ norm_nonneg _) (.of_forall fun _ ↦ norm_nonneg _)
    (by simpa using hf.norm) (by simpa using hg.norm)
  simp only [Real.rpow_two] at hc
  rw [← Real.sqrt_eq_rpow,← Real.sqrt_eq_rpow] at hc
  exact (norm_integral_le_integral_norm _).trans (by simpa only
    [norm_smul,standardDeviation] using hc)

omit [CompleteSpace V] in
theorem remainder_norm_bound (μ : Measure Ω) (f γ : Ω → ℝ) (c w : Ω → V)
    (Δw Δn : V) {H γmean : ℝ} (hH : 0 < H) (hγ : 0 < γmean)
    (hf : MemLp (fun ω ↦ f ω-(∫ z,f z ∂μ)) 2 μ)
    (hc : MemLp (fun ω ↦ c ω-(∫ z,c z ∂μ)) 2 μ)
    (hγm : MemLp (fun ω ↦ γ ω-(∫ z,γ z ∂μ)) 2 μ)
    (hw : MemLp (fun ω ↦ w ω-(∫ z,w z ∂μ)) 2 μ) :
    ‖γmean⁻¹ • (centeredCovariance μ f c-centeredCovariance μ γ w-
      H⁻¹ • Δw+H⁻¹ • Δn)‖ ≤
      (standardDeviation μ f*standardDeviation μ c+
        standardDeviation μ γ*standardDeviation μ w+‖Δw‖/H+‖Δn‖/H)/γmean := by
  have hnorm : ‖centeredCovariance μ f c-centeredCovariance μ γ w-
      H⁻¹ • Δw+H⁻¹ • Δn‖ ≤
      standardDeviation μ f*standardDeviation μ c+
        standardDeviation μ γ*standardDeviation μ w+‖Δw‖/H+‖Δn‖/H := by
    calc
      _ ≤ ‖centeredCovariance μ f c-centeredCovariance μ γ w-H⁻¹ • Δw‖+‖H⁻¹ • Δn‖ := norm_add_le _ _
      _ ≤ (‖centeredCovariance μ f c-centeredCovariance μ γ w‖+‖H⁻¹ • Δw‖)+‖H⁻¹ • Δn‖ :=
        by linarith only [norm_sub_le (centeredCovariance μ f c-centeredCovariance μ γ w) (H⁻¹ • Δw)]
      _ ≤ (‖centeredCovariance μ f c‖+‖centeredCovariance μ γ w‖+‖H⁻¹ • Δw‖)+‖H⁻¹ • Δn‖ := by
        linarith only [norm_sub_le (centeredCovariance μ f c) (centeredCovariance μ γ w)]
      _ ≤ _ := by
        simp only [norm_smul,Real.norm_eq_abs,abs_inv,abs_of_pos hH,← div_eq_inv_mul]
        linarith only [centeredCovariance_bound μ f c hf hc,centeredCovariance_bound μ γ w hγm hw]
  rw [norm_smul,Real.norm_eq_abs,abs_inv,abs_of_pos hγ,div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left hnorm (inv_nonneg.mpr hγ.le)

end
end MindFormal.A641Awareness

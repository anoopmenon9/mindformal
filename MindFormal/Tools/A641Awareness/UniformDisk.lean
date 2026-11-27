import MindFormal.Tools.A641Awareness.RestrictedReports
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Probability.ConditionalProbability
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false

namespace MindFormal.A641Awareness.UniformDisk
noncomputable section
open Set MeasureTheory ProbabilityTheory Metric
open scoped RealInnerProductSpace

def disk : Set Plane := ball 0 2
def measure : Measure Plane := ProbabilityTheory.cond volume disk

theorem disk_volume : volume disk = ENNReal.ofReal (4*Real.pi) := by
  simp only [disk,EuclideanSpace.volume_ball_fin_two]
  rw [← ENNReal.ofReal_pow (by norm_num),← ENNReal.ofReal_mul (by norm_num)]
  norm_num

instance : IsProbabilityMeasure measure := by
  apply cond_isProbabilityMeasure_of_finite
  · rw [disk_volume]
    exact (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  · rw [disk_volume]
    exact ENNReal.ofReal_ne_top

theorem mem_ae : ∀ᵐ z ∂measure,‖z‖ ≤ 2 := by
  filter_upwards [ae_cond_mem (μ:=volume) (s:=disk) isOpen_ball.measurableSet] with z hz
  exact (by simpa only [disk,mem_ball,dist_zero_right] using hz : ‖z‖ < 2).le

/-- Every orthogonal symmetry preserves the actual normalized Lebesgue
disk, including reflections used to compare arbitrary scored estimators. -/
theorem isometry_preserving (e : Plane ≃ₗᵢ[ℝ] Plane) :
    MeasurePreserving e measure measure := by
  have hpre : e ⁻¹' disk=disk := by
    ext z
    simp only [Set.mem_preimage,disk,mem_ball,dist_zero_right,e.norm_map]
  have h := e.measurePreserving.restrict_preimage
    (show MeasurableSet disk from isOpen_ball.measurableSet)
  rw [hpre] at h
  exact h.smul_measure ((volume disk)⁻¹)

theorem square_integrable : Integrable (fun z : Plane ↦ ‖z‖^2) measure := by
  apply Integrable.of_bound (by fun_prop) 4
  filter_upwards [mem_ae] with z hz
  rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
  nlinarith only [hz,norm_nonneg z]

theorem radial_square : (∫ z : Plane,‖z‖^2 ∂measure)=2 := by
  let f : ℝ → ℝ := (Iio (2:ℝ)).indicator (fun r ↦ r^2)
  have hi : (∫ z : Plane in disk,‖z‖^2) = ∫ z : Plane,f ‖z‖ := by
    rw [← integral_indicator (show MeasurableSet disk from isOpen_ball.measurableSet)]
    apply integral_congr_ae
    exact .of_forall fun z ↦ by
      by_cases hz : ‖z‖ < 2 <;> simp [f,disk,mem_ball,dist_zero_right,hz]
  have hrad := integral_fun_norm_addHaar (μ:=(volume : Measure Plane)) f
  have hf : (fun r : ℝ ↦ r^(Module.finrank ℝ Plane-1) • f r)=
      (Iio (2:ℝ)).indicator (fun r ↦ r^3) := by
    funext r
    by_cases hr : r < 2
    all_goals simp [f,hr,smul_eq_mul,Plane]
    all_goals ring
  rw [hf,integral_indicator measurableSet_Iio,Measure.restrict_restrict measurableSet_Iio] at hrad
  have hinter : Iio (2:ℝ) ∩ Ioi 0 = Ioo 0 2 := by ext r; simp [and_comm]
  rw [hinter] at hrad
  have hp : (∫ r : ℝ in Ioo 0 2,r^3)=4 := by
    rw [← integral_Ioc_eq_integral_Ioo,← intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 2)]
    norm_num [integral_pow]
  rw [hp] at hrad
  have hv : (volume : Measure Plane).real (ball 0 1)=Real.pi := by
    simp [measureReal_def,EuclideanSpace.volume_ball_fin_two,Real.pi_nonneg]
  have hd : Module.finrank ℝ Plane=2 := by simp [Plane]
  rw [hd,hv] at hrad
  unfold measure ProbabilityTheory.cond
  rw [integral_smul_measure,disk_volume,ENNReal.toReal_inv,ENNReal.toReal_ofReal
    (by positivity : 0 ≤ 4*Real.pi),hi,hrad]
  simp only [smul_eq_mul,nsmul_eq_mul]
  field_simp
  ring

end
end MindFormal.A641Awareness.UniformDisk

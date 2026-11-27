import MindFormal.Tools.JointDeterministicGaussian
import Mathlib.Probability.CDF
set_option linter.style.header false

namespace MindFormal.Transactions
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

def normalCDF : ℝ → ℝ := cdf (gaussianReal 0 1)

/-- Every nonempty interval has positive standard normal mass. -/
theorem normalCDF_strictMono : StrictMono normalCDF := by
  intro x y hxy
  have hn : gaussianReal 0 1 (Ioc x y) ≠ 0 := by
    intro hz
    have h := gaussianReal_absolutelyContinuous' 0 (by norm_num : (1 : ℝ≥0) ≠ 0) hz
    rw [Real.volume_Ioc] at h
    exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr hxy)).ne' h
  have h := (cdf (gaussianReal 0 1)).measure_Ioc x y
  rw [measure_cdf] at h
  have hp : 0 < ENNReal.ofReal (normalCDF y - normalCDF x) :=
    h ▸ (pos_iff_ne_zero.mpr hn)
  exact sub_pos.mp (ENNReal.ofReal_pos.mp hp)

/-- The sign probability of an identified Gaussian read, proved by standardizing
its reflected variable; the source's probability is not an extra premise. -/
theorem gaussian_positive_chance {Ω : Type*} [MeasurableSpace Ω] {mu : Measure Ω}
    {X : Ω → ℝ} {m : ℝ} {v : ℝ≥0} (hX : HasLaw X (gaussianReal m v) mu)
    (hv : v ≠ 0) :
    mu.real {z | 0 < X z} = normalCDF (m / Real.sqrt v) := by
  have hs : 0 < Real.sqrt v := Real.sqrt_pos.mpr (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv))
  have hsq : NNReal.mk (Real.sqrt v ^ 2) (sq_nonneg _) = v := by
    apply NNReal.eq
    exact Real.sq_sqrt v.coe_nonneg
  have hY := gaussianReal_div_const (gaussianReal_const_sub hX m) (Real.sqrt v)
  simp only [sub_self, zero_div, hsq, div_self hv] at hY
  have he : {z | 0 < X z} = {z | (m - X z) / Real.sqrt v < m / Real.sqrt v} := by
    ext z
    rw [mem_ofPred_eq, mem_ofPred_eq, div_lt_div_iff_of_pos_right hs]
    constructor <;> intro h <;> linarith
  rw [he, hY.measureReal_eq measurableSet_Iio]
  change (gaussianReal 0 1).real (Iio (m / Real.sqrt v)) = _
  have : NullSingletonClass (gaussianReal 0 1) :=
    nullSingletonClass_gaussianReal (by norm_num)
  rw [measureReal_def, measure_congr Iio_ae_eq_Iic, ← measureReal_def]
  exact (cdf_eq_real (gaussianReal 0 1) _).symm

theorem normalCDF_zero : normalCDF 0 = 1 / 2 := by
  have hp := gaussian_positive_chance
    (HasLaw.id (μ := gaussianReal 0 1)) (by norm_num : (1 : ℝ≥0) ≠ 0)
  simp only [zero_div] at hp
  have hsum := measureReal_add_measureReal_compl (μ := gaussianReal 0 1)
    (measurableSet_Ioi : MeasurableSet (Ioi (0 : ℝ)))
  rw [compl_Ioi, show (gaussianReal 0 1).real (Iic 0) = normalCDF 0 from
    (cdf_eq_real (gaussianReal 0 1) 0).symm] at hsum
  change (gaussianReal 0 1).real (Ioi 0) = normalCDF 0 at hp
  rw [hp] at hsum
  norm_num [measureReal_def] at hsum
  linarith

theorem gaussian_half_iff_mean_zero {Ω : Type*} [MeasurableSpace Ω] {mu : Measure Ω}
    {X : Ω → ℝ} {m : ℝ} {v : ℝ≥0} (hX : HasLaw X (gaussianReal m v) mu)
    (hv : v ≠ 0) : mu.real {z | 0 < X z} = 1 / 2 ↔ m = 0 := by
  rw [gaussian_positive_chance hX hv, ← normalCDF_zero,
    normalCDF_strictMono.injective.eq_iff]
  have hs : Real.sqrt (v : ℝ) ≠ 0 :=
    (Real.sqrt_pos.mpr (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv))).ne'
  simp [div_eq_zero_iff, hs]

/-- IX4.4's two-arm Gaussian read at fixed baseline and spread. -/
def exchangeRead (baseline spread premium : ℝ) : ℝ :=
  normalCDF ((baseline + premium) / spread) - normalCDF ((baseline - premium) / spread)

theorem exchange_read_strictMono (baseline : ℝ) {spread : ℝ} (hs : 0 < spread) :
    StrictMono (exchangeRead baseline spread) := by
  intro a b hab
  have h1 := normalCDF_strictMono ((div_lt_div_iff_of_pos_right hs).mpr
    (show baseline + a < baseline + b by linarith))
  have h2 := normalCDF_strictMono ((div_lt_div_iff_of_pos_right hs).mpr
    (show baseline - b < baseline - a by linarith))
  unfold exchangeRead
  linarith

/-- Finite error bills from all four histories preserve a strict predicted attenuation. -/
theorem exchange_attenuation_error {baseline spread oldPremium newPremium oldActual newActual
    oldError newError : ℝ} (hs : 0 < spread) (hp : newPremium < oldPremium)
    (ho : |oldActual - exchangeRead baseline spread oldPremium| ≤ oldError)
    (hn : |newActual - exchangeRead baseline spread newPremium| ≤ newError)
    (hmargin : oldError + newError <
      exchangeRead baseline spread oldPremium - exchangeRead baseline spread newPremium) :
    newActual < oldActual ∧
      exchangeRead baseline spread newPremium < exchangeRead baseline spread oldPremium := by
  have hm := exchange_read_strictMono baseline hs hp
  constructor
  · have h1 := (abs_le.mp ho).1
    have h2 := (abs_le.mp hn).2
    linarith
  · exact hm

end
end MindFormal.Transactions

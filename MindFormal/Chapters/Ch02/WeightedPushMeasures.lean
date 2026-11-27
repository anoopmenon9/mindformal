import Mathlib.MeasureTheory.Measure.WithDensityFinite
import Mathlib.MeasureTheory.Measure.Stieltjes
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

set_option linter.style.header false
set_option linter.style.whitespace false

/-! The measure-uniqueness step in RP3. Positive and negative Jordan
parts are kept separately. Equality at every time determines the restricted
signed discrepancy; equality at one endpoint would not do so. Native push
expectations and their convolution identification are separate applications. -/
namespace MindFormal
noncomputable section
open Set MeasureTheory Filter
open scoped ENNReal Topology

/-- The exponential density used after multiplying RP3 by exp(nu*t). -/
def meanPushWeight (nu : ℝ) (t : ℝ) : ℝ≥0∞ := ENNReal.ofReal (Real.exp (nu*t))

theorem meanPushWeight_measurable (nu : ℝ) : Measurable (meanPushWeight nu) := by
  unfold meanPushWeight
  fun_prop

theorem weightedPush_recover (mu : Measure ℝ) (nu : ℝ) :
    (mu.withDensity (meanPushWeight nu)).withDensity
      (fun t ↦ (meanPushWeight nu t)⁻¹) = mu := by
  apply withDensity_inv_same (meanPushWeight_measurable nu)
  · exact Eventually.of_forall fun _ ↦ by
      exact ENNReal.ofReal_ne_zero_iff.mpr (Real.exp_pos _)
  · exact Eventually.of_forall fun _ ↦ ENNReal.ofReal_ne_top

/-- Strictly positive finite exponential weights lose no signed-measure
information. This recovers either Jordan part after its weighting. -/
theorem weightedPush_injective (mu rho : Measure ℝ) (nu : ℝ)
    (he : mu.withDensity (meanPushWeight nu) = rho.withDensity (meanPushWeight nu)) :
    mu = rho := by
  rw [← weightedPush_recover mu nu,he,weightedPush_recover rho nu]

/-- The weighted restriction evaluated on an initial closed interval. -/
theorem weightedPush_cumulative (mu : Measure ℝ) (nu H t : ℝ)
    (hi : IntegrableOn (fun s ↦ Real.exp (nu*s)) (Icc 0 H) mu)
    (ht : t ∈ Icc (0:ℝ) H) :
    ((mu.restrict (Icc 0 H)).withDensity (meanPushWeight nu)) (Iic t) =
      ENNReal.ofReal (∫ s in Icc (0:ℝ) t,Real.exp (nu*s) ∂mu) := by
  rw [withDensity_apply _ measurableSet_Iic,
    Measure.restrict_restrict measurableSet_Iic]
  have he : Iic t ∩ Icc (0:ℝ) H = Icc (0:ℝ) t := by
    ext s
    simp only [mem_inter_iff,mem_Iic,mem_Icc]
    constructor
    · rintro ⟨h1,h2⟩
      exact ⟨h2.1,h1⟩
    · rintro ⟨h1,h2⟩
      exact ⟨h2,h1,h2.trans ht.2⟩
  rw [he]
  exact (ofReal_integral_eq_lintegral_ofReal
    (hi.mono_set (Icc_subset_Icc_right ht.2))
    (Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)).symm

/-- Cumulatives on the whole observation interval determine the
restricted weighted measure, including its atom at zero. -/
theorem weightedPush_whole_interval {H : ℝ} (hH : 0 ≤ H) (nu : ℝ)
    (mu rho : Measure ℝ)
    (hm : IntegrableOn (fun s ↦ Real.exp (nu*s)) (Icc 0 H) mu)
    (hr : IntegrableOn (fun s ↦ Real.exp (nu*s)) (Icc 0 H) rho)
    (he : ∀ t ∈ Icc (0:ℝ) H,
      (∫ s in Icc (0:ℝ) t,Real.exp (nu*s) ∂mu) =
        ∫ s in Icc (0:ℝ) t,Real.exp (nu*s) ∂rho) :
    mu.restrict (Icc 0 H) = rho.restrict (Icc 0 H) := by
  let mp := (mu.restrict (Icc 0 H)).withDensity (meanPushWeight nu)
  let rp := (rho.restrict (Icc 0 H)).withDensity (meanPushWeight nu)
  have hmfin : IsFiniteMeasure mp :=
    isFiniteMeasure_withDensity (by
      change (∫⁻ s in Icc (0:ℝ) H,ENNReal.ofReal (Real.exp (nu*s)) ∂mu) ≠ ∞
      rw [← ofReal_integral_eq_lintegral_ofReal hm
        (Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)]
      exact ENNReal.ofReal_ne_top)
  have hew : mp = rp := by
    apply Measure.ext_of_Iic
    intro t
    by_cases ht : 0 ≤ t
    · have hcut (m : Measure ℝ) :
          ((m.restrict (Icc 0 H)).withDensity (meanPushWeight nu)) (Iic t) =
          ((m.restrict (Icc 0 H)).withDensity (meanPushWeight nu)) (Iic (min t H)) := by
        simp only [withDensity_apply _ measurableSet_Iic,
          Measure.restrict_restrict measurableSet_Iic]
        have hs : Iic t ∩ Icc (0:ℝ) H = Iic (min t H) ∩ Icc (0:ℝ) H := by
          ext s
          simp only [mem_inter_iff,mem_Iic,mem_Icc,le_min_iff]
          tauto
        rw [hs]
      rw [hcut mu,hcut rho,
        weightedPush_cumulative mu nu H (min t H) hm ⟨le_min ht hH,min_le_right _ _⟩,
        weightedPush_cumulative rho nu H (min t H) hr ⟨le_min ht hH,min_le_right _ _⟩,
        he (min t H) ⟨le_min ht hH,min_le_right _ _⟩]
    · have hempty : Iic t ∩ Icc (0:ℝ) H = ∅ := by
        ext s
        simp only [mem_inter_iff,mem_Iic,mem_Icc,mem_empty_iff_false,iff_false,not_and]
        intro hs hs0 _
        exact ht (hs0.trans hs)
      simp [mp,rp,withDensity_apply _ measurableSet_Iic,
        Measure.restrict_restrict measurableSet_Iic,hempty]
  exact weightedPush_injective _ _ nu hew

end
end MindFormal

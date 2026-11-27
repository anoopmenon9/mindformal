import MindFormal.Tools.ScalarExit.StoppedPath
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false
namespace MindFormal.ScalarExit
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal

/-- The ordinary integral occurring in the integration-by-parts solution. -/
def ouPrimitive {Ω : Type*} (ν : ℝ) (B : ℝ≥0 → Ω → ℝ) (t : ℝ) (ω : Ω) : ℝ :=
  ∫ s in (0:ℝ)..t, Real.exp (ν*s)*B s.toNNReal ω

/-- The differentiable part of the scalar OU solution. -/
def ouPart {Ω : Type*} (ν d x₀ σ : ℝ) (B : ℝ≥0 → Ω → ℝ) (t : ℝ) (ω : Ω) : ℝ :=
  d+(x₀-d)*Real.exp (-ν*t)-σ*ν*Real.exp (-ν*t)*ouPrimitive ν B t ω

/-- A path functional of the original Brownian source, not an additional run
or experiment. The OU integral equation is derived below. -/
def ouPath {Ω : Type*} (ν d x₀ σ : ℝ) (B : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  ouPart ν d x₀ σ B t ω+σ*B t ω

/-- Differentiating only the finite-variation part avoids differentiating B. -/
theorem ouPart_derivative {Ω : Type*} (ν d x₀ σ : ℝ) (B : ℝ≥0 → Ω → ℝ)
    (hc : ∀ ω, Continuous fun t ↦ B t ω) (t : ℝ) (ω : Ω) :
    HasDerivAt (fun t ↦ ouPart ν d x₀ σ B t ω)
      (ν*(d-(ouPart ν d x₀ σ B t ω+σ*B t.toNNReal ω))) t := by
  have hu : Continuous (fun s : ℝ ↦ Real.exp (ν*s)*B s.toNNReal ω) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
      ((hc ω).comp continuous_real_toNNReal)
  have hd : HasDerivAt (fun t ↦ ouPrimitive ν B t ω)
      (Real.exp (ν*t)*B t.toNNReal ω) t :=
    intervalIntegral.integral_hasDerivAt_right (hu.intervalIntegrable 0 t)
      (hu.stronglyMeasurableAtFilter volume (𝓝 t)) hu.continuousAt
  have he := ((hasDerivAt_id t).const_mul (-ν)).exp
  have hp := ((he.const_mul (x₀-d)).const_add d).sub ((he.const_mul (σ*ν)).mul hd)
  have hexp : Real.exp (-ν*t)*Real.exp (ν*t) = 1 := by rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
  convert hp using 1
  · rfl
  · dsimp [ouPart]
    linear_combination (σ*ν*B t.toNNReal ω)*hexp

/-- Every constructed scalar OU path is continuous. -/
theorem ouPath_continuous {Ω : Type*} (ν d x₀ σ : ℝ) (B : ℝ≥0 → Ω → ℝ)
    (hc : ∀ ω, Continuous fun t ↦ B t ω) (ω : Ω) :
    Continuous fun t ↦ ouPath ν d x₀ σ B t ω :=
  ((Differentiable.continuous (fun t ↦ (ouPart_derivative ν d x₀ σ B hc t ω).differentiableAt)).comp
    continuous_subtype_val).add ((hc ω).const_mul σ)

/-- Initial condition of the constructed scalar reference. -/
theorem ouPath_zero {Ω : Type*} (ν d x₀ σ : ℝ) (B : ℝ≥0 → Ω → ℝ)
    (h0 : ∀ ω, B 0 ω = 0) (ω : Ω) : ouPath ν d x₀ σ B 0 ω = x₀ := by
  simp [ouPath,ouPart,ouPrimitive,h0 ω]

/-- The integral equation, derived by integrating the ordinary derivative. -/
theorem ouPath_equation {Ω : Type*} (ν d x₀ σ : ℝ) (B : ℝ≥0 → Ω → ℝ)
    (hc : ∀ ω, Continuous fun t ↦ B t ω) (t : ℝ≥0) (ω : Ω) :
    ouPath ν d x₀ σ B t ω = x₀+
      MathFin.AdaptedDrift.driftPath (fun t ω ↦ ν*(d-ouPath ν d x₀ σ B t ω)) t ω+σ*B t ω := by
  have hp : Continuous (fun t : ℝ ↦ ouPart ν d x₀ σ B t ω) :=
    Differentiable.continuous fun t ↦ (ouPart_derivative ν d x₀ σ B hc t ω).differentiableAt
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s _ ↦ ouPart_derivative ν d x₀ σ B hc s ω)
    (((continuous_const.sub (hp.add (((hc ω).comp continuous_real_toNNReal).const_mul σ))).const_mul ν).intervalIntegrable 0 t)
  have he : (∫ s in (0:ℝ)..(t:ℝ), ν*(d-(ouPart ν d x₀ σ B s ω+σ*B s.toNNReal ω))) =
      ∫ s in (0:ℝ)..(t:ℝ), ν*(d-ouPath ν d x₀ σ B s.toNNReal ω) := by
    apply intervalIntegral.integral_congr
    intro s hs
    rw [uIcc_of_le t.coe_nonneg] at hs
    simp only [ouPath,Real.coe_toNNReal s hs.1]
  rw [he] at hi
  simp only [ouPart,ouPrimitive,intervalIntegral.integral_same,mul_zero,Real.exp_zero,mul_one,sub_zero,add_sub_cancel] at hi
  rw [ouPath,MathFin.AdaptedDrift.driftPath,setIntegral_Ioc_timeMeasure]
  dsimp only [ouPart,ouPrimitive]
  linarith

/-- Adaptation is inherited from the same source through its ordinary
integral. No extra Brownian motion or independent trial is introduced. -/
theorem ouPath_adapted {Ω : Type*} [mΩ : MeasurableSpace Ω] {ℱ : Filtration ℝ≥0 mΩ}
    (ν d x₀ σ : ℝ) (B : ℝ≥0 → Ω → ℝ) (ha : StronglyAdapted ℱ B)
    (hc : ∀ ω, Continuous fun t ↦ B t ω) : StronglyAdapted ℱ (ouPath ν d x₀ σ B) := by
  let w := fun (t : ℝ≥0) ω ↦ Real.exp (ν*t)*B t ω
  have hwa : StronglyAdapted ℱ w := fun t ↦ (ha t).const_mul _
  have hwc (ω) : Continuous fun t ↦ w t ω :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_subtype_val)).mul (hc ω)
  have hprog : Progressive ℱ w := hwa.isStronglyProgressive_of_continuous hwc
  have hA := stronglyAdapted_runInt hprog
  intro t
  have hu : StronglyMeasurable[ℱ t] (fun ω ↦ ouPrimitive ν B t ω) := by
    convert hA t using 1
    funext ω
    rw [runInt,setIntegral_Ioc_timeMeasure]
    apply intervalIntegral.integral_congr
    intro s hs
    rw [uIcc_of_le t.coe_nonneg] at hs
    simp only [w,Real.coe_toNNReal s hs.1]
  exact ((stronglyMeasurable_const.sub (hu.const_mul (σ*ν*Real.exp (-ν*t)))).add ((ha t).const_mul σ))

end
end MindFormal.ScalarExit

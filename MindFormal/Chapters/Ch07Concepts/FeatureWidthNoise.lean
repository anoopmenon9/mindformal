import MindFormal.Tools.ReflectedOU.IntegralIdentification
import MindFormal.Tools.ReflectedOU.IntegratingFactor
import MindFormal.Tools.JointDeterministicGaussian
import MindFormal.Tools.ItoExponential
import MindFormal.Run.ScalarOUDeviation
set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false

namespace MindFormal.FeatureWidth
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal InnerProductSpace
open ItoFiltration ReflectedOU

/-- CC2.3's weighted variance; the source's growing weight is retained. -/
def variance (ν χ H : ℝ) : ℝ := χ^2 * (Real.exp (2*ν*H)-1)/(2*ν)

theorem weighted_energy {ν : ℝ} (hν : 0 < ν) (χ : ℝ) (H : ℝ≥0) :
    (∫ s in Ioc (0 : ℝ) H, (χ*Real.exp (ν*s))^2) = variance ν χ H :=
  exp_energy hν χ H

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : Unit → ℝ≥0 → Ω → ℝ}

/-- The actual finite-horizon predictable L² integrand is chi exp(nu s). -/
theorem weighted_loading {ν : ℝ} (hν : 0 ≤ ν) (χ : ℝ) (H : ℝ≥0) :
    ⇑(weightedUnit (ℱ := ℱ) (μ := μ) hν χ H) =ᵐ[predMeasure ℱ μ H]
      fun z ↦ χ*Real.exp (ν*z.1) := weightedUnit_coe hν χ H

/-- Exact weighted-integral identity on one event for every time. This uses
the original Brownian source, with its entering value centered. -/
theorem weighted_integral_all (hB : BrownianFiltration μ ℱ B)
    {ν : ℝ} (hν : 0 ≤ ν) (χ : ℝ) (H : ℝ≥0) :
    ∀ᵐ ω ∂μ, ∀ t ≤ H,
      itoVecCont B H (fun _ ↦ weightedUnit (ℱ := ℱ) (μ := μ) hν χ H) t ω =
        integralProcess ν χ (B ()) t ω := by
  have hd (s : ℝ) : HasDerivAt (fun r : ℝ ↦ χ*Real.exp (ν*r))
      (χ*ν*Real.exp (ν*s)) s := by
    have hd := ((((hasDerivAt_id s).const_mul ν).exp).const_mul χ)
    change HasDerivAt (fun r : ℝ ↦ χ*Real.exp (ν*r)) _ s at hd
    apply hd.congr_deriv
    dsimp
    ring
  have hp := itoVecCont_mulWeightOn_parts_all hB H
    (fun s _ ↦ χ*Real.exp (ν*s)) (fun s _ ↦ χ*ν*Real.exp (ν*s))
    (expPredictable ν χ) (expBound hν χ H)
    (ae_of_all _ fun _ ↦ by fun_prop)
    (ae_of_all _ fun _ s _ ↦ hd s) (fun _ ↦ ScalarExit.unitClass H)
  filter_upwards [hp,unit_integral_all hB H] with ω hp hu
  change ∀ t ≤ H, itoVecCont B H (fun _ ↦ weightedUnit hν χ H) t ω =
    χ*Real.exp (ν*t)*itoVecCont B H (fun _ ↦ ScalarExit.unitClass H) t ω -
      ∫ x in (0 : ℝ)..(t : ℝ), itoVecCont B H (fun _ ↦ ScalarExit.unitClass H)
        x.toNNReal ω*(χ*ν*Real.exp (ν*x)) at hp
  intro t ht
  rw [hp t ht]
  rw [hu t ht]
  unfold integralProcess
  congr 1
  · ring
  · apply intervalIntegral.integral_congr
    intro s hs
    rw [uIcc_of_le t.coe_nonneg] at hs
    have hsH : s.toNNReal ≤ H := Real.toNNReal_le_iff_le_coe.mpr (hs.2.trans ht)
    dsimp only
    rw [hu s.toNNReal hsH]
    ring

/-- Exact L² energy, before any tail estimate. No raw chi²H substitution. -/
theorem weighted_norm_sq {ν : ℝ} (hν : 0 < ν) (χ : ℝ) (H : ℝ≥0) :
    ‖weightedUnit (ℱ := ℱ) (μ := μ) hν.le χ H‖^2 = variance ν χ H := by
  let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
  rw [← real_inner_self_eq_norm_sq,L2.inner_def]
  simp only [real_inner_self_eq_norm_sq,Real.norm_eq_abs,sq_abs]
  have hi : Integrable (fun s : ℝ ↦ (χ*Real.exp (ν*s))^2)
      (volume.restrict (Ioc (0 : ℝ) H)) :=
    ((by fun_prop : Continuous (fun s : ℝ ↦ (χ*Real.exp (ν*s))^2)).intervalIntegrable
      (μ := volume) 0 H).1
  calc
    _ = ∫ z, (χ*Real.exp (ν*(z.1 : ℝ)))^2 ∂predMeasure ℱ μ H := by
      apply integral_congr_ae
      exact (weighted_loading (ℱ := ℱ) (μ := μ) hν.le χ H).mono fun _ h ↦ congrArg (·^2) h
    _ = ∫ s, (χ*Real.exp (ν*s))^2 ∂Measure.map (fun z : ℝ≥0 × Ω ↦ (z.1 : ℝ))
        (predMeasure ℱ μ H) := by
      have hp := time_projection_preserving (ℱ := ℱ) (μ := μ) H
      exact (integral_map hp.measurable.aemeasurable
        (by rw [hp.map_eq]; exact hi.aestronglyMeasurable)).symm
    _ = ∫ s in Ioc (0 : ℝ) H, (χ*Real.exp (ν*s))^2 := by
      rw [(time_projection_preserving (ℱ := ℱ) (μ := μ) H).map_eq]
    _ = _ := weighted_energy hν χ H

theorem weighted_variance (hB : BrownianFiltration μ ℱ B)
    {ν : ℝ} (hν : 0 < ν) (χ : ℝ) (H : ℝ≥0) :
    Var[itoVec hB H (fun _ ↦ weightedUnit hν.le χ H); μ] = variance ν χ H := by
  rw [variance_itoVec]
  simpa only [Fintype.sum_unique] using weighted_norm_sq (ℱ := ℱ) (μ := μ) hν χ H

/-- Original constructed reflected scalar equation, with arbitrary nonnegative
start and target and the original continuous driver. This deterministic
comparison is the checkpoint prerequisite; passage/weighted transfer follows. -/
theorem original_reflected_comparison {H start target b : ℝ} (hH : 0 ≤ H)
    (ν : ℝ≥0) (hs : 0 ≤ start) (hT : 0 ≤ target)
    (w : C(HorizonTime H,ℝ)) (t : HorizonTime H) (hb : 0 ≤ b)
    (hw : ∀ s, s ≤ t → |w s-w ⟨0,le_rfl,hH⟩| ≤ b) :
    |scalarOU hH ν target start w t-referenceActivity ν target start t| ≤ 2*b :=
  scalarOU_reference_deviation hH ν hT hs w t hb hw

end
end MindFormal.FeatureWidth

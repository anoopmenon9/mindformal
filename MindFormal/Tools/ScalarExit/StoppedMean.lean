import MindFormal.Tools.ScalarExit.ConstantProcess
import MindFormal.Tools.ScalarExit.ScaleGenerator
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.ScalarExit
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal
open ItoFiltration
variable {Ω J : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ} {B : J → ℝ≥0 → Ω → ℝ}

/-- The scale function of the stopped OU path has its initial mean. The
localized drift and smooth extension make every application of Itô bounded;
the localization is proved to agree with the original path up to its exit. -/
theorem stopped_scale_mean (hB : BrownianFiltration μ ℱ B) (j : J)
    (hBc : ∀ ω, Continuous fun t ↦ B j t ω) (hB0 : ∀ ω, B j 0 ω = 0)
    (X : ℝ≥0 → Ω → ℝ) (hXa : StronglyAdapted ℱ X)
    (hXc : ∀ ω, Continuous fun t ↦ X t ω)
    {ν υ d L x₀ : ℝ} (hν : 0 ≤ ν) (hυ : υ ≠ 0) (hx₀ : |x₀| ≤ L)
    (h0 : ∀ ω, X 0 ω = x₀)
    (eqn : ∀ t ω, X t ω = x₀+MathFin.AdaptedDrift.driftPath (fun t ω ↦ ν*(d-X t ω)) t ω+(2*υ)*B j t ω)
    (T : ℝ≥0) :
    ∫ ω, probability (ν/(4*υ^2)) d (-L) L
      (X (cappedLevelHit (fun t ω ↦ |X t ω|) L T ω) ω) ∂μ =
      probability (ν/(4*υ^2)) d (-L) L x₀ := by
  let τ := levelHit (fun t ω ↦ |X t ω|) L
  have hτ : IsStoppingTime ℱ τ := isStoppingTime_levelHit
    (fun t ↦ continuous_abs.comp_stronglyMeasurable (hXa t)) (fun ω ↦ (hXc ω).abs) L
  let b := fun t ω ↦ ν*(d-stoppedProcess X τ t ω)
  have hba : StronglyAdapted ℱ b := fun t ↦
    (stronglyMeasurable_const.sub (hXa.stoppedProcess hXc hτ t)).const_mul ν
  have hbc (ω) : Continuous fun t ↦ b t ω :=
    (continuous_const.sub ((hXc ω).comp (continuous_untopA_min (τ ω)))).const_mul ν
  have hbb (t) (ω) : |b t ω| ≤ ν*(|d|+L) :=
    stopped_drift_bound X hXc hν (fun ω ↦ by rw [h0 ω]; exact hx₀) t ω
  let Y := fun t ω ↦ x₀+MathFin.AdaptedDrift.driftPath b t ω+(2*υ)*B j t ω
  have hYa : StronglyAdapted ℱ Y := fun t ↦
    (stronglyMeasurable_const.add (drift_adapted ℱ b hba hbc hbb t)).add ((hB.adapted j t).const_mul _)
  have hYc (ω) : Continuous fun t ↦ Y t ω :=
    (continuous_const.add (MathFin.AdaptedDrift.continuous_driftPath hbc hbb ω)).add ((hBc ω).const_mul _)
  have hY0 (ω) : Y 0 ω = x₀ := by simp [Y,MathFin.AdaptedDrift.driftPath,hB0 ω]
  have hYX (t : ℝ≥0) (ω) (ht : (t:WithTop ℝ≥0) ≤ τ ω) : Y t ω = X t ω :=
    localized_path_agrees B j X ν d L x₀ (2*υ) eqn t ω ht
  obtain ⟨f,hf,he,hgen,C₀,C₁,C₂,hf₀,hf₁,hf₂⟩ := bounded_scale_test ν υ d L hυ
  have hfd := (contDiff_infty_iff_deriv.mp hf).1
  have hfd' := (contDiff_infty_iff_deriv.mp (contDiff_infty_iff_deriv.mp hf).2).1
  have hfc : Continuous f := hf.continuous
  obtain ⟨M,_,hM,hIto⟩ := constant_ito_process hB j b Y hba hbc hbb hYa hYc x₀ (2*υ)
    (fun _ _ ↦ rfl) f (deriv f) (deriv (deriv f))
    (fun z ↦ (hfd z).hasDerivAt) (fun z ↦ (hfd' z).hasDerivAt)
    (contDiff_infty_iff_deriv.mp (contDiff_infty_iff_deriv.mp hf).2).2.continuous hf₁ hf₂ T
  have hcap (ω) : (cappedLevelHit (fun t ω ↦ |X t ω|) L T ω : WithTop ℝ≥0) ≤ τ ω := by
    rw [coe_cappedLevelHit]
    exact min_le_left _ _
  have habs (t : ℝ≥0) (ω) (ht : (t:WithTop ℝ≥0) ≤ τ ω) : |X t ω| ≤ L := by
    have h := stopped_abs_bound X hXc (L := L) (fun ω ↦ by rw [h0 ω]; exact hx₀) t ω
    rwa [capped_eq_before (fun t ω ↦ |X t ω|) L t ω ht] at h
  have hz (ω) : (∫ s in Ioc 0 (cappedLevelHit (fun t ω ↦ |X t ω|) L T ω),
      (deriv f (Y s ω)*b s ω+(1/2:ℝ)*deriv (deriv f) (Y s ω)*(2*υ)^2)
        ∂MathFin.ItoIntegralL2.timeMeasure) = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    have hsτ := (WithTop.coe_le_coe.mpr hs.2).trans (hcap ω)
    rw [hYX s ω hsτ]
    change deriv f (X s ω)*(ν*(d-stoppedProcess X τ s ω))+_ = 0
    rw [stoppedProcess_eq_of_le hsτ]
    exact hgen _ (habs s ω hsτ)
  have hidentity : (fun ω ↦ f (X (cappedLevelHit (fun t ω ↦ |X t ω|) L T ω) ω)-f x₀) =ᵐ[μ]
      stoppedProcess M τ T := by
    filter_upwards [hIto] with ω hω
    have h := hω _ (cappedLevelHit_le (fun t ω ↦ |X t ω|) L T ω)
    rw [hYX _ ω (hcap ω),hY0 ω,hz ω,add_zero] at h
    refine h.trans ?_
    change M ((min (τ ω) (T:WithTop ℝ≥0)).untopD 0) ω = M (min (T:WithTop ℝ≥0) (τ ω)).untopA ω
    induction τ ω using WithTop.recTopCoe with
    | top => rw [min_top_left,min_top_right]; rfl
    | coe r => rw [← WithTop.coe_min,← WithTop.coe_min]; change M (min r T) ω = M (min T r) ω; rw [min_comm]
  have hmean : (∫ ω, f (X (cappedLevelHit (fun t ω ↦ |X t ω|) L T ω) ω)-f x₀ ∂μ) = 0 := by
    rw [integral_congr_ae hidentity]
    exact hM τ hτ T
  have hfm : Measurable (fun ω ↦ f (X (cappedLevelHit (fun t ω ↦ |X t ω|) L T ω) ω)) := by
    have h := hfc.measurable.comp ((hXa.stoppedProcess hXc hτ T).measurable.mono (ℱ.le T) le_rfl)
    change Measurable (fun ω ↦ f (stoppedProcess X τ T ω)) at h
    simpa only [τ,stopped_eq_cap] using h
  have hfi := Integrable.of_bound (μ := μ) hfm.aestronglyMeasurable C₀ (.of_forall fun ω ↦ hf₀ _)
  rw [integral_sub hfi (integrable_const (f x₀)),integral_const,probReal_univ,one_smul] at hmean
  have hfmean : (∫ ω, f (X (cappedLevelHit (fun t ω ↦ |X t ω|) L T ω) ω) ∂μ) = f x₀ := sub_eq_zero.mp hmean
  rw [he x₀ hx₀] at hfmean
  exact (integral_congr_ae (.of_forall fun ω ↦ he _ (habs _ ω (hcap ω)))).symm.trans hfmean

end
end MindFormal.ScalarExit

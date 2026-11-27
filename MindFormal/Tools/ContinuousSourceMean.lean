import MindFormal.Tools.ContinuousSources
import MindFormal.Tools.OptionalStoppingContinuous
import MindFormal.Tools.MartingaleMaximal
set_option linter.style.header false

namespace MindFormal
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

/-- Restrict a continuous source to a finite time interval, whose
continuous-map norm is its path maximum on that interval. -/
def sourceWindow (H : ℝ≥0) (w : C(ℝ≥0, ℝ)) : C(Icc (0 : ℝ≥0) H, ℝ) :=
  w.comp ⟨Subtype.val, continuous_subtype_val⟩

/-- Restriction to the declared finite interval is measurable. -/
theorem sourceWindow_measurable (H : ℝ≥0) : Measurable (sourceWindow H) :=
  ContinuousMap.measurable_iff_eval.mpr fun t ↦ ContinuousMap.measurable_eval t.val

/-- Every value before the declared deadline is bounded by that path's
maximum, with no probability or moment assumption. -/
theorem sourceWindow_bound (H : ℝ≥0) (w : C(ℝ≥0, ℝ)) {t : ℝ≥0} (ht : t ≤ H) :
    ‖w t‖ ≤ ‖sourceWindow H w‖ :=
  (sourceWindow H w).norm_coe_le_norm ⟨t, bot_le, ht⟩

namespace BrownianFiltration
variable {Ω J : Type*} [mΩ : MeasurableSpace Ω] [Countable J]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {F : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ}
  (hB : BrownianFiltration μ F B)
  (complete : ∀ s : Set Ω, μ s = 0 → MeasurableSet[F 0] s)

include hB complete

/-- The continuous versions of the ground's own sources are martingales
of its completed filtration. -/
theorem continuousSources_martingale (j : J) :
    Martingale (fun t ω ↦ continuousSources B ω j t) F μ := by
  have he (t) : (fun ω ↦ continuousSources B ω j t) =ᵐ[μ] B j t :=
    hB.continuousSources_eq.mono fun _ h ↦ h j t
  have hi (t) : Integrable (fun ω ↦ continuousSources B ω j t) μ :=
    ((hB.brownian j).integrable_eval t).congr (he t).symm
  refine ⟨fun t ↦ (hB.continuousSources_adapted complete j t).stronglyMeasurable, ?_⟩
  intro s t hst
  symm
  refine ae_eq_condExp_of_forall_setIntegral_eq (F.le s) (hi t)
    (fun _ _ _ ↦ (hi s).integrableOn) (fun U hU _ ↦ ?_)
    (hB.continuousSources_adapted complete j s).stronglyMeasurable.aestronglyMeasurable
  rw [integral_congr_ae (ae_restrict_of_ae (he s)),
    integral_congr_ae (ae_restrict_of_ae (he t)), ← sub_eq_zero,
    ← integral_sub ((hB.brownian j).integrable_eval s).integrableOn
      ((hB.brownian j).integrable_eval t).integrableOn]
  have hz := hB.integral_mul_increment j hst
    ((measurable_const (a := (1 : ℝ))).indicator hU)
  have hm : MeasurableSet U := F.le s U hU
  have heq : (fun ω ↦ U.indicator (fun _ ↦ (1 : ℝ)) ω * (B j t ω - B j s ω)) =
      U.indicator (fun ω ↦ B j t ω - B j s ω) := by
    funext ω
    by_cases h : ω ∈ U <;> simp [h]
  rw [heq, integral_indicator hm] at hz
  have hn := congrArg Neg.neg hz
  simpa only [← integral_neg, neg_sub, neg_zero] using hn

/-- The maximum of an own source on a bounded interval is integrable.
Doob's inequality supplies this bound without a current-state moment. -/
theorem continuousSources_window_integrable (j : J) (H : ℝ≥0) :
    Integrable (fun ω ↦ ‖sourceWindow H (continuousSources B ω j)‖) μ := by
  have hm : Measurable (fun ω ↦ ‖sourceWindow H (continuousSources B ω j)‖) :=
    ((sourceWindow_measurable H).comp
      ((measurable_pi_apply j).comp (hB.continuousSources_measurable complete))).norm
  have h2 : MemLp (fun ω ↦ continuousSources B ω j H) 2 μ :=
    (memLp_congr_ae (hB.continuousSources_eq.mono fun _ h ↦ h j H)).mpr
      ((hB.brownian j).isGaussianProcess.hasGaussianLaw_eval H).memLp_two
  have hfin : (∫⁻ ω, ‖continuousSources B ω j H‖ₑ ^ 2 ∂μ) < ∞ := by
    simpa using lintegral_rpow_enorm_lt_top_of_eLpNorm_lt_top
      (p := 2) (by norm_num) (by norm_num) h2
  have hb (ω) : ‖‖sourceWindow H (continuousSources B ω j)‖‖ₑ ≤
      ⨆ t ≤ H, ‖continuousSources B ω j t‖ₑ := by
    rw [enorm_norm, ContinuousMap.enorm_eq_iSup_enorm]
    exact iSup_le fun t ↦ le_iSup₂_of_le t.val t.property.2 le_rfl
  have hmax : (∫⁻ ω, ‖‖sourceWindow H (continuousSources B ω j)‖‖ₑ ^ 2 ∂μ) < ∞ :=
    lt_of_le_of_lt ((lintegral_mono fun ω ↦ pow_le_pow_left₀ zero_le (hb ω) 2).trans
      (martingale_sup_sq (hB.continuousSources_martingale complete j)
        (ae_of_all μ fun ω ↦ (continuousSources B ω j).continuous) H))
      (ENNReal.mul_lt_top (by norm_num) hfin)
  have hmem : MemLp (fun ω ↦ ‖sourceWindow H (continuousSources B ω j)‖) 2 μ := by
    rw [memLp_iff, eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top
      (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by norm_num) hm.aestronglyMeasurable]
    simpa using hmax
  exact hmem.integrable (by norm_num)

/-- Every bounded stopping time centers each own source, and the stopped
value is integrable; no state distribution or state moment is assumed. -/
theorem continuousSources_stopped_mean (j : J) {τ : Ω → ℝ≥0}
    (hτ : IsStoppingTime F (fun ω ↦ (τ ω : WithTop ℝ≥0))) (H : ℝ≥0)
    (bound : ∀ ω, τ ω ≤ H) :
    Integrable (fun ω ↦ continuousSources B ω j (τ ω)) μ ∧
      (∫ ω, continuousSources B ω j (τ ω) ∂μ) = 0 := by
  have hM := hB.continuousSources_martingale complete j
  have hc := fun ω ↦ (continuousSources B ω j).continuous
  have hm := measurable_stoppedValue (hM.stronglyAdapted.isStronglyProgressive_of_continuous hc) hτ
  have hi := (hB.continuousSources_window_integrable complete j H).mono'
    (hm.mono hτ.measurableSpace_le le_rfl).aestronglyMeasurable
    (ae_of_all μ fun ω ↦ sourceWindow_bound H _ (bound ω))
  refine ⟨hi, ?_⟩
  have hs := setIntegral_optional_stopping hM (ae_of_all μ hc) hτ bound
    (hB.continuousSources_window_integrable complete j (H+1))
    (ae_of_all μ fun ω t ht ↦ sourceWindow_bound (H+1) _ ht) (A := univ) MeasurableSet.univ
  simp only [Measure.restrict_univ] at hs
  rw [hs, integral_congr_ae (hB.continuousSources_eq.mono fun _ h ↦ h j H)]
  exact (hB.brownian j).integral_eval H

end BrownianFiltration
end
end MindFormal

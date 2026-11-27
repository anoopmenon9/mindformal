import MindFormal.Tools.GroupsWorld.PathCode
import Mathlib.Probability.Process.Stopping
set_option linter.style.header false

/-! Point samples and continuous path prefixes at finite stopping times
are measurable for the information at that time. No time quotient of
the sampled progressive stream is taken. -/

namespace MindFormal.GroupsWorld
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped NNReal

variable {Ω E : Type*} [mΩ : MeasurableSpace Ω]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
  {ℱ : Filtration ℝ≥0 mΩ}

omit [NormedSpace ℝ E] [CompleteSpace E] [SecondCountableTopology E] in
theorem measurable_progressive_sample {u : ℝ≥0 → Ω → E} (hu : Progressive ℱ u)
    {τ : Ω → ℝ≥0} (hτ : IsStoppingTime ℱ fun ω ↦ (τ ω : WithTop ℝ≥0)) :
    Measurable[hτ.measurableSpace] (fun ω ↦ u (τ ω) ω) := by
  have h := measurable_stoppedValue hu hτ
  have he : stoppedValue u (fun ω ↦ (τ ω : WithTop ℝ≥0)) =
      fun ω ↦ u (τ ω) ω := by
    funext ω
    change u ((τ ω : WithTop ℝ≥0).untopA) ω = u (τ ω) ω
    rw [WithTop.untopA_eq_untop WithTop.coe_ne_top, WithTop.untop_coe]
  exact he ▸ h

def stoppedPathCode (u : ℝ≥0 → Ω → E) (hc : ∀ ω, Continuous fun t ↦ u t ω)
    (τ : Ω → ℝ≥0) (ω : Ω) : C(ℝ≥0, E) :=
  ⟨fun t ↦ u (min t (τ ω)) ω, (hc ω).comp (continuous_id.min continuous_const)⟩

omit [NormedSpace ℝ E] [CompleteSpace E] in
theorem measurable_stoppedPathCode {u : ℝ≥0 → Ω → E}
    (ha : StronglyAdapted ℱ u) (hc : ∀ ω, Continuous fun t ↦ u t ω)
    {τ : Ω → ℝ≥0} (hτ : IsStoppingTime ℱ fun ω ↦ (τ ω : WithTop ℝ≥0)) :
    Measurable[hτ.measurableSpace] (stoppedPathCode u hc τ) := by
  have hm : ∀ t, Measurable[hτ.measurableSpace] fun ω ↦ u (min t (τ ω)) ω := by
    intro t
    have hs : IsStoppingTime ℱ fun ω ↦ ((min t (τ ω) : ℝ≥0) : WithTop ℝ≥0) := by
      simpa only [WithTop.coe_min] using (isStoppingTime_const ℱ t).min hτ
    exact (measurable_progressive_sample
      (ha.isStronglyProgressive_of_continuous hc) hs).mono
        (hs.measurableSpace_mono hτ fun ω ↦ WithTop.coe_le_coe.mpr (min_le_right t (τ ω)))
        le_rfl
  let : MeasurableSpace Ω := hτ.measurableSpace
  exact ContinuousMap.measurable_iff_eval.mpr hm

omit [CompleteSpace E] in
theorem measurable_runningIntegral_sample {u : ℝ≥0 → Ω → E}
    (hu : Progressive ℱ u) {C : ℝ} (hC : ∀ s ω, ‖u s ω‖ ≤ C)
    (hm : ∀ ω, Measurable fun s ↦ u s ω)
    {τ : Ω → ℝ≥0} (hτ : IsStoppingTime ℱ fun ω ↦ (τ ω : WithTop ℝ≥0)) :
    Measurable[hτ.measurableSpace] (fun ω ↦ runInt u (τ ω) ω) := by
  exact measurable_progressive_sample
    ((stronglyAdapted_runInt hu).isStronglyProgressive_of_continuous
      (continuous_runInt hC hm)) hτ

end
end MindFormal.GroupsWorld

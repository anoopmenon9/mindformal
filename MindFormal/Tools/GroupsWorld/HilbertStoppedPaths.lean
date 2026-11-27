import MindFormal.Tools.GroupsWorld.HilbertGlobal
import MindFormal.Tools.GroupsWorld.HilbertStoppedEnergy
import MindFormal.Tools.ReflectedLocality
set_option linter.style.header false
set_option maxSynthPendingDepth 5

/-! Stopped free-path differences on the original Brownian ground. -/

namespace MindFormal.GroupsWorld
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology
open ItoFiltration
open MathFin.ItoIntegralL2 (timeMeasure)

variable {Ω I J : Type*} [mΩ : MeasurableSpace Ω] [Fintype I] [Countable J]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ}

omit [Fintype I] in
theorem rowVector_stopTime_sub [Countable I] (hB : BrownianFiltration μ ℱ B) (T : ℝ≥0)
    (f g : I → OriginalRow ℱ μ T J) {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime ℱ τ) :
    ∀ᵐ ω ∂μ, ∀ r,
      rowVector hB T f (stopTime (τ ω) r) ω - rowVector hB T g (stopTime (τ ω) r) ω =
        rowVector hB T (fun i ↦ restrictRow T (stopSet τ) (measurableSet_stopSet hτ)
          (f i - g i)) r ω := by
  filter_upwards [ae_all_iff.mpr fun i ↦ rowCont_sub hB T (f i) (g i),
    ae_all_iff.mpr fun i ↦ rowCont_stopSet hB T (f i - g i) hτ] with ω h1 h2 r
  exact funext fun i ↦ (h1 i (stopTime (τ ω) r)).trans (h2 i r).symm

namespace HSLipschitzCoeff
variable (hB : BrownianFiltration μ ℱ B) {T : ℝ≥0} {τ : Ω → WithTop ℝ≥0}

def rateDiff (c c' : HSLipschitzCoeff ℱ I J)
    (X Y : Lp (I → ℝ) 2 (predMeasure ℱ μ T)) (z : ℝ≥0 × Ω) : I → ℝ :=
  c.drift z (X z) - c'.drift z (Y z)

def stopDiff (hS : MeasurableSet[ℱ.predictable] (stopSet τ))
    (c c' : HSLipschitzCoeff ℱ I J) (X Y : Lp (I → ℝ) 2 (predMeasure ℱ μ T))
    (r : ℝ≥0) (ω : Ω) : I → ℝ :=
  driftPath ((stopSet τ).indicator (rateDiff c c' X Y)) T r ω +
    rowVector hB T (fun i ↦ restrictRow T (stopSet τ) hS (c.ampRows X i - c'.ampRows Y i)) r ω

theorem freePath_stopTime_sub (hτ : IsStoppingTime ℱ τ) (c c' : HSLipschitzCoeff ℱ I J)
    (x₀ : Ω → I → ℝ) (X Y : Lp (I → ℝ) 2 (predMeasure ℱ μ T)) :
    ∀ᵐ ω ∂μ, ∀ r,
      c.freePath hB x₀ X (stopTime (τ ω) r) ω
        - c'.freePath hB x₀ Y (stopTime (τ ω) r) ω =
          stopDiff hB (measurableSet_stopSet hτ) c c' X Y r ω := by
  filter_upwards [ae_integrableOn_section ((c.memLp_drift X).integrable one_le_two),
    ae_integrableOn_section ((c'.memLp_drift Y).integrable one_le_two),
    rowVector_stopTime_sub hB T (c.ampRows X) (c'.ampRows Y) hτ] with ω h1 h2 h3 r
  have hsub : Ioc 0 (min (stopTime (τ ω) r) T) ⊆ Ioc 0 T :=
    Ioc_subset_Ioc_right (min_le_right _ _)
  have hd : driftPath (fun z ↦ c.drift z (X z)) T (stopTime (τ ω) r) ω
      - driftPath (fun z ↦ c'.drift z (Y z)) T (stopTime (τ ω) r) ω =
        driftPath (rateDiff c c' X Y) T (stopTime (τ ω) r) ω :=
    (integral_sub (h1.mono_set hsub) (h2.mono_set hsub)).symm
  have hd' := hd.trans (driftPath_stopTime (rateDiff c c' X Y) T τ r ω)
  dsimp only [freePath, stopDiff]
  calc
    _ = (driftPath (fun z ↦ c.drift z (X z)) T (stopTime (τ ω) r) ω
        - driftPath (fun z ↦ c'.drift z (Y z)) T (stopTime (τ ω) r) ω)
      + (rowVector hB T (c.ampRows X) (stopTime (τ ω) r) ω
        - rowVector hB T (c'.ampRows Y) (stopTime (τ ω) r) ω) := by abel
    _ = _ := by rw [hd', h3 r]

theorem stopDiff_regular (hS : MeasurableSet[ℱ.predictable] (stopSet τ))
    (c c' : HSLipschitzCoeff ℱ I J) (X Y : Lp (I → ℝ) 2 (predMeasure ℱ μ T)) :
    (∀ r, Measurable fun ω ↦ ‖stopDiff hB hS c c' X Y r ω‖ₑ) ∧
      ∀ᵐ ω ∂μ, Continuous fun r ↦ stopDiff hB hS c c' X Y r ω := by
  let β := (stopSet τ).indicator (rateDiff c c' X Y)
  let f := fun i ↦ restrictRow T (stopSet τ) hS (c.ampRows X i - c'.ampRows Y i)
  have hp : StronglyMeasurable[ℱ.predictable] β :=
    ((c.stronglyMeasurable_drift (Lp.stronglyMeasurable X).measurable).sub
      (c'.stronglyMeasurable_drift (Lp.stronglyMeasurable Y).measurable)).indicator hS
  have hi : Integrable β (predMeasure ℱ μ T) :=
    (((c.memLp_drift X).sub (c'.memLp_drift Y)).integrable one_le_two).indicator hS
  refine ⟨fun r ↦ ?_, ?_⟩
  · exact (((stronglyAdapted_driftPath hp T r).add (rowVector_adapted hB T f r)).mono
      (ℱ.le r)).measurable.enorm
  · filter_upwards [ae_integrableOn_section hi, rowVector_continuous hB T f] with ω h1 h2
    exact (continuous_driftPath T h1).add h2

theorem lintegral_iSup_stopDiff_sq (hS : MeasurableSet[ℱ.predictable] (stopSet τ))
    (c c' : HSLipschitzCoeff ℱ I J) (X Y : Lp (I → ℝ) 2 (predMeasure ℱ μ T)) (u : ℝ≥0) :
    (∫⁻ ω, (⨆ r ≤ u, ‖stopDiff hB hS c c' X Y r ω‖ₑ) ^ 2 ∂μ)
      ≤ 2 * (timeMeasure (Ioc 0 (min u T))
          * ∫⁻ z in cutSet u, ‖(stopSet τ).indicator (rateDiff c c' X Y) z‖ₑ ^ 2
            ∂(predMeasure ℱ μ T)
        + 4 * ∑ i, ∑' j, ∫⁻ z in cutSet u,
          ‖restrictRow T (stopSet τ) hS (c.ampRows X i - c'.ampRows Y i) j z‖ₑ ^ 2
            ∂(predMeasure ℱ μ T)) := by
  let β := (stopSet τ).indicator (rateDiff c c' X Y)
  let f := fun i ↦ restrictRow T (stopSet τ) hS (c.ampRows X i - c'.ampRows Y i)
  let D := driftPath β T
  let M := rowVector hB T f
  have hp : StronglyMeasurable[ℱ.predictable] β :=
    ((c.stronglyMeasurable_drift (Lp.stronglyMeasurable X).measurable).sub
      (c'.stronglyMeasurable_drift (Lp.stronglyMeasurable Y).measurable)).indicator hS
  have hi : Integrable β (predMeasure ℱ μ T) :=
    (((c.memLp_drift X).sub (c'.memLp_drift Y)).integrable one_le_two).indicator hS
  have hm : ∀ r, Measurable fun ω ↦ ‖D r ω‖ₑ := fun r ↦
    ((stronglyAdapted_driftPath hp T r).mono (ℱ.le r)).measurable.enorm
  have hc : ∀ᵐ ω ∂μ, Continuous fun r ↦ D r ω := by
    filter_upwards [ae_integrableOn_section hi] with ω hω
    exact continuous_driftPath T hω
  have hpt : ∀ ω, (⨆ r ≤ u, ‖stopDiff hB hS c c' X Y r ω‖ₑ) ^ 2
      ≤ 2 * ((⨆ r ≤ u, ‖D r ω‖ₑ) ^ 2 + (⨆ r ≤ u, ‖M r ω‖ₑ) ^ 2) := by
    intro ω
    refine le_trans (pow_le_pow_left₀ bot_le (iSup₂_le fun r hr ↦ ?_) 2)
      (add_sq_le_two _ _)
    exact (enorm_add_le _ _).trans (add_le_add
      (le_iSup₂ (f := fun r (_ : r ≤ u) ↦ ‖D r ω‖ₑ) r hr)
      (le_iSup₂ (f := fun r (_ : r ≤ u) ↦ ‖M r ω‖ₑ) r hr))
  have ha : AEMeasurable (fun ω ↦ (⨆ r ≤ u, ‖D r ω‖ₑ) ^ 2) μ :=
    (aemeasurable_iSup_le hm hc u).pow_const 2
  calc
    _ ≤ ∫⁻ ω, 2 * ((⨆ r ≤ u, ‖D r ω‖ₑ) ^ 2 + (⨆ r ≤ u, ‖M r ω‖ₑ) ^ 2) ∂μ :=
      lintegral_mono hpt
    _ = 2 * (∫⁻ ω, (⨆ r ≤ u, ‖D r ω‖ₑ) ^ 2 ∂μ
        + ∫⁻ ω, (⨆ r ≤ u, ‖M r ω‖ₑ) ^ 2 ∂μ) := by
      rw [lintegral_const_mul' _ _ (by norm_num), lintegral_add_left' ha]
    _ ≤ _ := by
      gcongr
      · exact lintegral_iSup_driftPath_sq hp.measurable u
      · exact rowVector_maximal hB T u f

end HSLipschitzCoeff
end
end MindFormal.GroupsWorld

import MindFormal.Tools.GroupsWorld.HilbertPicard
set_option linter.style.header false
set_option maxSynthPendingDepth 5

/-! The time-resolved reflected Picard estimate uses the complete
Hilbert–Schmidt difference. Its constant has no source-cardinality term. -/

namespace MindFormal.GroupsWorld
noncomputable section
open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Topology
open ItoFiltration
open MathFin.ItoIntegralL2 (timeMeasure)

variable {Ω I J : Type*} [mΩ : MeasurableSpace Ω] [Fintype I] [Countable J]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ}

namespace HSLipschitzCoeff
variable (c : HSLipschitzCoeff ℱ I J) (hB : BrownianFiltration μ ℱ B)
  (reflect : PathReflection I) {T : ℝ≥0} {x₀ : Ω → I → ℝ}

theorem lintegral_iSup_freePath_sub_sq (x₀ : Ω → I → ℝ)
    (X Y : Lp (I → ℝ) 2 (predMeasure ℱ μ T)) (s : ℝ≥0) :
    (∫⁻ ω, (⨆ r ≤ s, ‖c.freePath hB x₀ X r ω - c.freePath hB x₀ Y r ω‖ₑ) ^ 2 ∂μ)
      ≤ 2 * (c.L : ℝ≥0∞) ^ 2 * (timeMeasure (Set.Ioc 0 (min s T)) + 4)
        * ∫⁻ z in cutSet s, ‖X z - Y z‖ₑ ^ 2 ∂(predMeasure ℱ μ T) := by
  set β : ℝ≥0 × Ω → I → ℝ := fun z ↦ c.drift z (X z) - c.drift z (Y z)
  set f : I → OriginalRow ℱ μ T J := fun i ↦ c.ampRows X i - c.ampRows Y i
  set D := driftPath β T
  set M := rowVector hB T f
  have hβ : StronglyMeasurable[ℱ.predictable] β := by
    let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
    exact (c.stronglyMeasurable_drift (Lp.stronglyMeasurable X).measurable).sub
      (c.stronglyMeasurable_drift (Lp.stronglyMeasurable Y).measurable)
  have hβi : Integrable β (predMeasure ℱ μ T) :=
    ((c.memLp_drift X).sub (c.memLp_drift Y)).integrable one_le_two
  have hdiff : ∀ᵐ ω ∂μ, ∀ r,
      c.freePath hB x₀ X r ω - c.freePath hB x₀ Y r ω = D r ω + M r ω := by
    filter_upwards [ae_integrableOn_section ((c.memLp_drift X).integrable one_le_two),
      ae_integrableOn_section ((c.memLp_drift Y).integrable one_le_two),
      ae_all_iff.mpr fun i ↦ rowCont_sub hB T (c.ampRows X i) (c.ampRows Y i)]
      with ω hX hY hM r
    have hsub : Set.Ioc 0 (min r T) ⊆ Set.Ioc 0 T :=
      Set.Ioc_subset_Ioc_right (min_le_right r T)
    have hd : driftPath (fun z ↦ c.drift z (X z)) T r ω
        - driftPath (fun z ↦ c.drift z (Y z)) T r ω = D r ω :=
      (integral_sub (hX.mono_set hsub) (hY.mono_set hsub)).symm
    have hm : rowVector hB T (c.ampRows X) r ω
        - rowVector hB T (c.ampRows Y) r ω = M r ω := funext fun i ↦ hM i r
    dsimp only [freePath]
    calc
      _ = (driftPath (fun z ↦ c.drift z (X z)) T r ω
          - driftPath (fun z ↦ c.drift z (Y z)) T r ω)
        + (rowVector hB T (c.ampRows X) r ω - rowVector hB T (c.ampRows Y) r ω) := by
          abel
      _ = _ := by rw [hd, hm]
  have hDm : ∀ t, Measurable fun ω ↦ ‖D t ω‖ₑ := fun t ↦
    ((stronglyAdapted_driftPath hβ T t).mono (ℱ.le t)).measurable.enorm
  have hDc : ∀ᵐ ω ∂μ, Continuous fun t ↦ D t ω := by
    filter_upwards [ae_integrableOn_section hβi] with ω h
    exact continuous_driftPath T h
  have hpt : ∀ᵐ ω ∂μ,
      (⨆ r ≤ s, ‖c.freePath hB x₀ X r ω - c.freePath hB x₀ Y r ω‖ₑ) ^ 2
        ≤ 2 * ((⨆ r ≤ s, ‖D r ω‖ₑ) ^ 2 + (⨆ r ≤ s, ‖M r ω‖ₑ) ^ 2) := by
    filter_upwards [hdiff] with ω hω
    refine le_trans (pow_le_pow_left₀ bot_le (iSup₂_le fun r hr ↦ ?_) 2)
      (add_sq_le_two _ _)
    rw [hω r]
    exact (enorm_add_le _ _).trans (add_le_add
      (le_iSup₂ (f := fun r (_ : r ≤ s) ↦ ‖D r ω‖ₑ) r hr)
      (le_iSup₂ (f := fun r (_ : r ≤ s) ↦ ‖M r ω‖ₑ) r hr))
  have ha : AEMeasurable (fun ω ↦ (⨆ r ≤ s, ‖D r ω‖ₑ) ^ 2) μ :=
    (aemeasurable_iSup_le hDm hDc s).pow_const 2
  calc
    _ ≤ ∫⁻ ω, 2 * ((⨆ r ≤ s, ‖D r ω‖ₑ) ^ 2 + (⨆ r ≤ s, ‖M r ω‖ₑ) ^ 2) ∂μ :=
      lintegral_mono_ae hpt
    _ = 2 * (∫⁻ ω, (⨆ r ≤ s, ‖D r ω‖ₑ) ^ 2 ∂μ
        + ∫⁻ ω, (⨆ r ≤ s, ‖M r ω‖ₑ) ^ 2 ∂μ) := by
      rw [lintegral_const_mul' _ _ (by norm_num), lintegral_add_left' ha]
    _ ≤ 2 * (timeMeasure (Set.Ioc 0 (min s T))
        * ∫⁻ z in cutSet s, ‖β z‖ₑ ^ 2 ∂(predMeasure ℱ μ T)
        + 4 * ∑ i, ∑' j, ∫⁻ z in cutSet s, ‖f i j z‖ₑ ^ 2 ∂(predMeasure ℱ μ T)) := by
      gcongr
      · exact lintegral_iSup_driftPath_sq hβ.measurable s
      · exact rowVector_maximal hB T s f
    _ ≤ 2 * (timeMeasure (Set.Ioc 0 (min s T))
        * ((c.L : ℝ≥0∞) ^ 2 * ∫⁻ z in cutSet s, ‖X z - Y z‖ₑ ^ 2 ∂(predMeasure ℱ μ T))
        + 4 * ((c.L : ℝ≥0∞) ^ 2
          * ∫⁻ z in cutSet s, ‖X z - Y z‖ₑ ^ 2 ∂(predMeasure ℱ μ T))) := by
      gcongr
      · exact c.cut_drift_sub_le X Y s
      · exact c.cut_amp_sub_le X Y s
    _ = _ := by ring

theorem lintegral_solPath_sub_sq (x₀ : Ω → I → ℝ)
    (X Y : Lp (I → ℝ) 2 (predMeasure ℱ μ T)) (u : ℝ≥0) :
    (∫⁻ ω, ‖c.solPath hB reflect x₀ X u ω - c.solPath hB reflect x₀ Y u ω‖ₑ ^ 2 ∂μ)
      ≤ 2 * (reflect.lip : ℝ≥0∞) ^ 2 * (c.L : ℝ≥0∞) ^ 2 * (T + 4)
        * ∫⁻ z in cutSet u, ‖X z - Y z‖ₑ ^ 2 ∂(predMeasure ℱ μ T) := by
  have hpt : ∀ᵐ ω ∂μ,
      ‖c.solPath hB reflect x₀ X u ω - c.solPath hB reflect x₀ Y u ω‖ₑ ^ 2
        ≤ (reflect.lip : ℝ≥0∞) ^ 2
          * (⨆ r ≤ u, ‖c.freePath hB x₀ X r ω - c.freePath hB x₀ Y r ω‖ₑ) ^ 2 := by
    filter_upwards [c.continuous_freePath hB x₀ X, c.continuous_freePath hB x₀ Y]
      with ω hX hY
    calc
      _ ≤ (reflect.lip * ⨆ r ≤ u,
          ‖c.freePath hB x₀ X r ω - c.freePath hB x₀ Y r ω‖ₑ) ^ 2 :=
        pow_le_pow_left₀ bot_le (enorm_reflectPath_sub_le reflect T hX hY u) 2
      _ = _ := by ring
  have htm : timeMeasure (Set.Ioc 0 (min u T)) ≤ T := by
    rw [timeMeasure_Ioc_zero]
    exact_mod_cast min_le_right u T
  calc
    _ ≤ ∫⁻ ω, (reflect.lip : ℝ≥0∞) ^ 2
        * (⨆ r ≤ u, ‖c.freePath hB x₀ X r ω - c.freePath hB x₀ Y r ω‖ₑ) ^ 2 ∂μ :=
      lintegral_mono_ae hpt
    _ = (reflect.lip : ℝ≥0∞) ^ 2 * ∫⁻ ω,
        (⨆ r ≤ u, ‖c.freePath hB x₀ X r ω - c.freePath hB x₀ Y r ω‖ₑ) ^ 2 ∂μ :=
      lintegral_const_mul' _ _ (by simp)
    _ ≤ (reflect.lip : ℝ≥0∞) ^ 2 * (2 * (c.L : ℝ≥0∞) ^ 2
        * (timeMeasure (Set.Ioc 0 (min u T)) + 4)
          * ∫⁻ z in cutSet u, ‖X z - Y z‖ₑ ^ 2 ∂(predMeasure ℱ μ T)) := by
      gcongr
      exact c.lintegral_iSup_freePath_sub_sq hB x₀ X Y u
    _ ≤ (reflect.lip : ℝ≥0∞) ^ 2 * (2 * (c.L : ℝ≥0∞) ^ 2 * (T + 4)
        * ∫⁻ z in cutSet u, ‖X z - Y z‖ₑ ^ 2 ∂(predMeasure ℱ μ T)) := by gcongr
    _ = _ := by ring

end HSLipschitzCoeff
end
end MindFormal.GroupsWorld

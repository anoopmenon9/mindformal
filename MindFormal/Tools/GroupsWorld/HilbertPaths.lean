import MindFormal.Tools.GroupsWorld.HilbertCoefficients
import MindFormal.Tools.GroupsWorld.RowVectorBounds
set_option linter.style.header false
set_option maxSynthPendingDepth 5

/-! Adapted Picard paths built from the original countable-source rows
and the minimal product reflection. No solution path is supplied. -/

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

def freePath (x₀ : Ω → I → ℝ) (X : Lp (I → ℝ) 2 (predMeasure ℱ μ T))
    (t : ℝ≥0) (ω : Ω) : I → ℝ :=
  x₀ ω + driftPath (fun z ↦ c.drift z (X z)) T t ω + rowVector hB T (c.ampRows X) t ω

def solPath (x₀ : Ω → I → ℝ) (X : Lp (I → ℝ) 2 (predMeasure ℱ μ T))
    (t : ℝ≥0) (ω : Ω) : I → ℝ :=
  reflectPath reflect T (fun s ↦ c.freePath hB x₀ X s ω) t

theorem stronglyAdapted_freePath (hx₀ : StronglyMeasurable[ℱ 0] x₀)
    (X : Lp (I → ℝ) 2 (predMeasure ℱ μ T)) :
    StronglyAdapted ℱ (c.freePath hB x₀ X) := by
  intro t
  exact ((hx₀.mono (ℱ.mono zero_le)).add (stronglyAdapted_driftPath
    (c.stronglyMeasurable_drift (Lp.stronglyMeasurable X).measurable) T t)).add
      (rowVector_adapted hB T (c.ampRows X) t)

theorem continuous_freePath (x₀ : Ω → I → ℝ)
    (X : Lp (I → ℝ) 2 (predMeasure ℱ μ T)) :
    ∀ᵐ ω ∂μ, Continuous fun t ↦ c.freePath hB x₀ X t ω := by
  filter_upwards [ae_integrableOn_section ((c.memLp_drift X).integrable one_le_two),
    rowVector_continuous hB T (c.ampRows X)] with ω h1 h2
  exact (continuous_const.add (continuous_driftPath T h1)).add h2

theorem stronglyAdapted_solPath (hnull : ∀ s : Set Ω, μ s = 0 → MeasurableSet[ℱ 0] s)
    (hx₀ : StronglyMeasurable[ℱ 0] x₀) (X : Lp (I → ℝ) 2 (predMeasure ℱ μ T)) :
    StronglyAdapted ℱ (c.solPath hB reflect x₀ X) :=
  stronglyAdapted_reflectPath hnull reflect T (c.stronglyAdapted_freePath hB hx₀ X)
    (c.continuous_freePath hB x₀ X)

theorem continuous_solPath (x₀ : Ω → I → ℝ)
    (X : Lp (I → ℝ) 2 (predMeasure ℱ μ T)) (ω : Ω) :
    Continuous fun t ↦ c.solPath hB reflect x₀ X t ω :=
  continuous_reflectPath reflect T _

theorem stronglyMeasurable_solPath
    (hnull : ∀ s : Set Ω, μ s = 0 → MeasurableSet[ℱ 0] s)
    (hx₀ : StronglyMeasurable[ℱ 0] x₀) (X : Lp (I → ℝ) 2 (predMeasure ℱ μ T)) :
    StronglyMeasurable[ℱ.predictable] fun z : ℝ≥0 × Ω ↦ c.solPath hB reflect x₀ X z.1 z.2 :=
  StronglyAdapted.isStronglyPredictable_of_leftContinuous
    (c.stronglyAdapted_solPath hB reflect hnull hx₀ X)
    fun ω _ ↦ (c.continuous_solPath hB reflect x₀ X ω).continuousWithinAt

theorem lintegral_iSup_freePath_sq (hx₀ : StronglyMeasurable[ℱ 0] x₀)
    (X : Lp (I → ℝ) 2 (predMeasure ℱ μ T)) (s : ℝ≥0) :
    (∫⁻ ω, (⨆ r ≤ s, ‖c.freePath hB x₀ X r ω‖ₑ) ^ 2 ∂μ)
      ≤ 3 * (∫⁻ ω, ‖x₀ ω‖ₑ ^ 2 ∂μ
        + timeMeasure (Set.Ioc 0 (min s T))
          * ∫⁻ z in cutSet s, ‖c.drift z (X z)‖ₑ ^ 2 ∂(predMeasure ℱ μ T)
        + 4 * ∑ i, ∑' j, ∫⁻ z in cutSet s, ‖c.ampRows X i j z‖ₑ ^ 2
            ∂(predMeasure ℱ μ T)) := by
  set D := driftPath (fun z ↦ c.drift z (X z)) T
  set M := rowVector hB T (c.ampRows X)
  have hx₀m : Measurable x₀ := (hx₀.mono (ℱ.le 0)).measurable
  have hDad := stronglyAdapted_driftPath
    (c.stronglyMeasurable_drift (Lp.stronglyMeasurable X).measurable) T
  have hDm : ∀ t, Measurable fun ω ↦ ‖D t ω‖ₑ := fun t ↦
    ((hDad t).mono (ℱ.le t)).measurable.enorm
  have hDc : ∀ᵐ ω ∂μ, Continuous fun t ↦ D t ω := by
    filter_upwards [ae_integrableOn_section ((c.memLp_drift X).integrable one_le_two)]
      with ω h
    exact continuous_driftPath T h
  have hpt : ∀ ω, (⨆ r ≤ s, ‖c.freePath hB x₀ X r ω‖ₑ) ^ 2
      ≤ 3 * (‖x₀ ω‖ₑ ^ 2 + (⨆ r ≤ s, ‖D r ω‖ₑ) ^ 2 + (⨆ r ≤ s, ‖M r ω‖ₑ) ^ 2) := by
    intro ω
    refine le_trans (pow_le_pow_left₀ bot_le (iSup₂_le fun r hr ↦ ?_) 2)
      (add_three_sq_le _ _ _)
    change ‖x₀ ω + D r ω + M r ω‖ₑ ≤ _
    exact (enorm_add_le _ _).trans (add_le_add ((enorm_add_le _ _).trans
      (add_le_add le_rfl (le_iSup₂ (f := fun r (_ : r ≤ s) ↦ ‖D r ω‖ₑ) r hr)))
        (le_iSup₂ (f := fun r (_ : r ≤ s) ↦ ‖M r ω‖ₑ) r hr))
  have ha : AEMeasurable (fun ω ↦ ‖x₀ ω‖ₑ ^ 2) μ := (hx₀m.enorm.pow_const 2).aemeasurable
  have hb : AEMeasurable (fun ω ↦ (⨆ r ≤ s, ‖D r ω‖ₑ) ^ 2) μ :=
    (aemeasurable_iSup_le hDm hDc s).pow_const 2
  calc
    _ ≤ ∫⁻ ω, 3 * (‖x₀ ω‖ₑ ^ 2 + (⨆ r ≤ s, ‖D r ω‖ₑ) ^ 2
        + (⨆ r ≤ s, ‖M r ω‖ₑ) ^ 2) ∂μ := lintegral_mono hpt
    _ = 3 * (∫⁻ ω, ‖x₀ ω‖ₑ ^ 2 ∂μ + ∫⁻ ω, (⨆ r ≤ s, ‖D r ω‖ₑ) ^ 2 ∂μ
        + ∫⁻ ω, (⨆ r ≤ s, ‖M r ω‖ₑ) ^ 2 ∂μ) := by
      have hab : AEMeasurable
          (fun ω ↦ ‖x₀ ω‖ₑ ^ 2 + (⨆ r ≤ s, ‖D r ω‖ₑ) ^ 2) μ := ha.add hb
      rw [lintegral_const_mul' _ _ (by norm_num), lintegral_add_left' hab,
        lintegral_add_left' ha]
    _ ≤ _ := by
      gcongr
      · exact lintegral_iSup_driftPath_sq
          (c.stronglyMeasurable_drift (Lp.stronglyMeasurable X).measurable).measurable s
      · exact rowVector_maximal hB T s (c.ampRows X)

theorem lintegral_iSup_freePath_sq_lt_top (hx₀ : StronglyMeasurable[ℱ 0] x₀)
    (hx₀2 : MemLp x₀ 2 μ) (X : Lp (I → ℝ) 2 (predMeasure ℱ μ T)) (s : ℝ≥0) :
    (∫⁻ ω, (⨆ r ≤ s, ‖c.freePath hB x₀ X r ω‖ₑ) ^ 2 ∂μ) < ∞ := by
  refine (c.lintegral_iSup_freePath_sq hB hx₀ X s).trans_lt ?_
  have h1 := lintegral_sq_lt_top hx₀2
  have h2 : (∫⁻ z in cutSet s, ‖c.drift z (X z)‖ₑ ^ 2 ∂(predMeasure ℱ μ T)) < ∞ :=
    (setLIntegral_le_lintegral _ _).trans_lt (lintegral_sq_lt_top (c.memLp_drift X))
  have h3 : (∑ i, ∑' j, ∫⁻ z in cutSet s, ‖c.ampRows X i j z‖ₑ ^ 2
      ∂(predMeasure ℱ μ T)) < ∞ :=
    (originalRows_cut_energy_le T s (c.ampRows X)).trans_lt
      (ENNReal.sum_lt_top.mpr fun i _ ↦ ENNReal.ofReal_lt_top)
  have h4 : timeMeasure (Set.Ioc 0 (min s T)) < ∞ := by
    rw [timeMeasure_Ioc_zero]
    exact ENNReal.coe_lt_top
  exact ENNReal.mul_lt_top (by norm_num) (ENNReal.add_lt_top.mpr
    ⟨ENNReal.add_lt_top.mpr ⟨h1, ENNReal.mul_lt_top h4 h2⟩,
      ENNReal.mul_lt_top (by norm_num) h3⟩)

end HSLipschitzCoeff
end
end MindFormal.GroupsWorld

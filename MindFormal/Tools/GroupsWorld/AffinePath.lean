import MindFormal.Tools.GroupsWorld.HilbertPaths
set_option linter.style.header false
set_option maxSynthPendingDepth 5

/-! A dimension-free maximal bound for an adapted drift plus all original
loading rows. The integrands may depend on other coordinates of a solution. -/

namespace MindFormal.GroupsWorld
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology
open ItoFiltration
open MathFin.ItoIntegralL2 (timeMeasure)

variable {Ω I J : Type*} [mΩ : MeasurableSpace Ω] [Fintype I] [Countable J]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {T : ℝ≥0}

def affineRowPath (hB : BrownianFiltration μ ℱ B) (x₀ : Ω → I → ℝ)
    (β : ℝ≥0 × Ω → I → ℝ) (f : I → OriginalRow ℱ μ T J)
    (t : ℝ≥0) (ω : Ω) : I → ℝ :=
  x₀ ω + driftPath β T t ω + rowVector hB T f t ω

omit [Countable J] in
theorem affineRowPath_min (hB : BrownianFiltration μ ℱ B) (x₀ : Ω → I → ℝ)
    (β : ℝ≥0 × Ω → I → ℝ) (f : I → OriginalRow ℱ μ T J) (t : ℝ≥0) (ω : Ω) :
    affineRowPath hB x₀ β f (min t T) ω = affineRowPath hB x₀ β f t ω := by
  funext i
  simp only [affineRowPath, Pi.add_apply, driftPath, min_assoc, min_self, rowVector,
    rowCont_min hB T (f i) t]

omit [Countable J] in
theorem affineRowPath_continuous (hB : BrownianFiltration μ ℱ B) (x₀ : Ω → I → ℝ)
    {β : ℝ≥0 × Ω → I → ℝ} (hβ : MemLp β 2 (predMeasure ℱ μ T))
    (f : I → OriginalRow ℱ μ T J) :
    ∀ᵐ ω ∂μ, Continuous fun t ↦ affineRowPath hB x₀ β f t ω := by
  filter_upwards [ae_integrableOn_section (hβ.integrable one_le_two),
    rowVector_continuous hB T f] with ω h1 h2
  exact (continuous_const.add (continuous_driftPath T h1)).add h2

theorem lintegral_iSup_affineRowPath_sq (hB : BrownianFiltration μ ℱ B)
    {x₀ : Ω → I → ℝ} (hx₀ : StronglyMeasurable[ℱ 0] x₀)
    {β : ℝ≥0 × Ω → I → ℝ} (hβp : StronglyMeasurable[ℱ.predictable] β)
    (hβ : MemLp β 2 (predMeasure ℱ μ T)) (f : I → OriginalRow ℱ μ T J) (s : ℝ≥0) :
    (∫⁻ ω, (⨆ r ≤ s, ‖affineRowPath hB x₀ β f r ω‖ₑ) ^ 2 ∂μ)
      ≤ 3 * (∫⁻ ω, ‖x₀ ω‖ₑ ^ 2 ∂μ
        + timeMeasure (Ioc 0 (min s T))
          * ∫⁻ z in cutSet s, ‖β z‖ₑ ^ 2 ∂(predMeasure ℱ μ T)
        + 4 * ∑ i, ∑' j, ∫⁻ z in cutSet s, ‖f i j z‖ₑ ^ 2
            ∂(predMeasure ℱ μ T)) := by
  set D := driftPath β T
  set M := rowVector hB T f
  have hx₀m : Measurable x₀ := (hx₀.mono (ℱ.le 0)).measurable
  have hDad := stronglyAdapted_driftPath hβp T
  have hDm : ∀ t, Measurable fun ω ↦ ‖D t ω‖ₑ := fun t ↦
    ((hDad t).mono (ℱ.le t)).measurable.enorm
  have hDc : ∀ᵐ ω ∂μ, Continuous fun t ↦ D t ω := by
    filter_upwards [ae_integrableOn_section (hβ.integrable one_le_two)] with ω h
    exact continuous_driftPath T h
  have hpt : ∀ ω, (⨆ r ≤ s, ‖affineRowPath hB x₀ β f r ω‖ₑ) ^ 2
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
      · exact lintegral_iSup_driftPath_sq hβp.measurable s
      · exact rowVector_maximal hB T s f

theorem lintegral_iSup_affineRowPath_sq_lt_top (hB : BrownianFiltration μ ℱ B)
    {x₀ : Ω → I → ℝ} (hx₀ : StronglyMeasurable[ℱ 0] x₀) (hx₀2 : MemLp x₀ 2 μ)
    {β : ℝ≥0 × Ω → I → ℝ} (hβp : StronglyMeasurable[ℱ.predictable] β)
    (hβ : MemLp β 2 (predMeasure ℱ μ T)) (f : I → OriginalRow ℱ μ T J) (s : ℝ≥0) :
    (∫⁻ ω, (⨆ r ≤ s, ‖affineRowPath hB x₀ β f r ω‖ₑ) ^ 2 ∂μ) < ∞ := by
  refine (lintegral_iSup_affineRowPath_sq hB hx₀ hβp hβ f s).trans_lt ?_
  have h1 := lintegral_sq_lt_top hx₀2
  have h2 : (∫⁻ z in cutSet s, ‖β z‖ₑ ^ 2 ∂(predMeasure ℱ μ T)) < ∞ :=
    (setLIntegral_le_lintegral _ _).trans_lt (lintegral_sq_lt_top hβ)
  have h3 : (∑ i, ∑' j, ∫⁻ z in cutSet s, ‖f i j z‖ₑ ^ 2
      ∂(predMeasure ℱ μ T)) < ∞ :=
    (originalRows_cut_energy_le T s f).trans_lt
      (ENNReal.sum_lt_top.mpr fun i _ ↦ ENNReal.ofReal_lt_top)
  have h4 : timeMeasure (Ioc 0 (min s T)) < ∞ := by
    rw [timeMeasure_Ioc_zero]
    exact ENNReal.coe_lt_top
  exact ENNReal.mul_lt_top (by norm_num) (ENNReal.add_lt_top.mpr
    ⟨ENNReal.add_lt_top.mpr ⟨h1, ENNReal.mul_lt_top h4 h2⟩,
      ENNReal.mul_lt_top (by norm_num) h3⟩)

end
end MindFormal.GroupsWorld

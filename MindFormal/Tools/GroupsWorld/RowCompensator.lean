import MindFormal.Tools.GroupsWorld.EnergyBand
import MindFormal.Tools.GroupsWorld.ConditionalSquare
set_option linter.style.header false

/-! The square compensator of the continuous countable original-source
integral. Every conditional identity uses the given common filtration. -/

namespace MindFormal.GroupsWorld
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology
open ItoFiltration

variable {Ω J : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
  [Countable J] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ}

omit [Countable J] in
theorem rowEnergyPath_min {T : ℝ≥0} (f : OriginalRow ℱ μ T J) (t : ℝ≥0) :
    rowEnergyPath f (min t T) = rowEnergyPath f t := by
  funext ω
  simp only [rowEnergyPath, driftPath, min_assoc, min_self]

theorem integral_indicator_one_sq_mul (F : Set Ω) (hF : MeasurableSet F) (Y : Ω → ℝ) :
    (∫ ω, (F.indicator (fun _ ↦ (1 : ℝ)) ω) ^ 2 * Y ω ∂μ) = ∫ ω in F, Y ω ∂μ := by
  rw [← integral_indicator hF]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro ω
  by_cases hω : ω ∈ F
  · simp only [indicator_of_mem hω, one_pow, one_mul]
  · simp only [indicator_of_notMem hω, pow_two, zero_mul]

theorem rowCont_setIntegral_increment_energy [IsProbabilityMeasure μ]
    (hB : BrownianFiltration μ ℱ B) (T : ℝ≥0) (f : OriginalRow ℱ μ T J)
    {a b : ℝ≥0} (hab : a ≤ b) {F : Set Ω} (hF : MeasurableSet[ℱ a] F) :
    (∫ ω in F, (rowCont hB T f b ω - rowCont hB T f a ω) ^ 2 ∂μ) =
      ∫ ω in F, rowEnergyPath f b ω - rowEnergyPath f a ω ∂μ := by
  by_cases haT : a ≤ T
  · let Z := F.indicator (fun _ ↦ (1 : ℝ))
    have hZ : Measurable[ℱ a] Z := measurable_const.indicator hF
    have hC (ω : Ω) : |Z ω| ≤ 1 := by
      by_cases hω : ω ∈ F
      · simp only [Z, indicator_of_mem hω, abs_one, le_refl]
      · simp only [Z, indicator_of_notMem hω, abs_zero, zero_le_one]
    have he := integral_test_increment_sq_eq_energy hB (le_min hab haT)
      (min_le_right b T) Z hZ hC f
    change (∫ ω, (F.indicator (fun _ ↦ (1 : ℝ)) ω) ^ 2 *
      (rowCont hB T f (min b T) ω - rowCont hB T f a ω) ^ 2 ∂μ) =
      ∫ ω, (F.indicator (fun _ ↦ (1 : ℝ)) ω) ^ 2 *
        (rowEnergyPath f (min b T) ω - rowEnergyPath f a ω) ∂μ at he
    rw [integral_indicator_one_sq_mul F (ℱ.le a F hF),
      integral_indicator_one_sq_mul F (ℱ.le a F hF)] at he
    simpa only [rowCont_min hB T f b, rowEnergyPath_min f b] using he
  · have hTa : T ≤ a := (lt_of_not_ge haT).le
    have hTb := hTa.trans hab
    have hma : rowCont hB T f a = rowCont hB T f T := by
      rw [← rowCont_min hB T f a, min_eq_right hTa]
    have hmb : rowCont hB T f b = rowCont hB T f T := by
      rw [← rowCont_min hB T f b, min_eq_right hTb]
    have haa : rowEnergyPath f a = rowEnergyPath f T := by
      rw [← rowEnergyPath_min f a, min_eq_right hTa]
    have hba : rowEnergyPath f b = rowEnergyPath f T := by
      rw [← rowEnergyPath_min f b, min_eq_right hTb]
    simp only [hma, hmb, haa, hba, sub_self, zero_pow (by norm_num : 2 ≠ 0),
      integral_zero]

/-- The compensator is the actual time integral of the sum of squared
original loadings. No finite-source or diagonal-member assumption occurs. -/
theorem rowCont_square_compensator [IsProbabilityMeasure μ]
    (hB : BrownianFiltration μ ℱ B) (T : ℝ≥0) (f : OriginalRow ℱ μ T J) :
    Martingale (fun t ω ↦ rowCont hB T f t ω ^ 2 - rowEnergyPath f t ω) ℱ μ :=
  martingale_square_sub_of_conditional_energy (rowCont_martingale hB T f)
    (fun t ↦ rowCont_memLp hB T t f) (rowEnergyPath_adapted f)
    (rowEnergyPath_integrable f)
    (fun _ _ hab _ hF ↦ rowCont_setIntegral_increment_energy hB T f hab hF)

end
end MindFormal.GroupsWorld

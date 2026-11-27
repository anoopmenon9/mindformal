import MindFormal.Tools.GroupsWorld.EnergyDensity
set_option linter.style.header false

/-! Conditional energy is the integral of the actual predictable density
over the original time band, rather than a newly supplied compensator. -/

namespace MindFormal.GroupsWorld
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology
open ItoFiltration
open MathFin.ItoIntegralL2 (timeMeasure)

variable {Ω J : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
  [Countable J] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ}

theorem rowEnergyDensity_band_ae {T a b : ℝ≥0} (hab : a ≤ b) (Z : Ω → ℝ)
    (hZ : Measurable[ℱ a] Z) {C : ℝ} (hC : ∀ ω, |Z ω| ≤ C)
    (f : OriginalRow ℱ μ T J) :
    rowEnergyDensity (rowBand T hab Z hZ hC f) =ᵐ[predMeasure ℱ μ T]
      fun z ↦ bandWeight a b Z z ^ 2 * rowEnergyDensity f z := by
  filter_upwards [ae_all_iff.mpr (fun j ↦ coeFn_mulBand T hab Z hZ hC (f j))]
    with z hz
  rw [rowEnergyDensity_eq, rowEnergyDensity_eq, ← tsum_mul_left]
  apply tsum_congr
  intro j
  change (mulBand T hab Z hZ hC (f j) z) ^ 2 = _
  rw [hz j, mul_pow]

theorem rowEnergyPath_increment [SFinite μ] {T a b : ℝ≥0}
    (hab : a ≤ b) (hbT : b ≤ T) (f : OriginalRow ℱ μ T J) :
    ∀ᵐ ω ∂μ, (∫ s in Ioc a b, rowEnergyDensity f (s, ω) ∂timeMeasure) =
      rowEnergyPath f b ω - rowEnergyPath f a ω := by
  have hi := integrable_of_integrable_trim ℱ.predictable_le_prod
    (rowEnergyDensity_integrable f)
  filter_upwards [hi.prod_left_ae] with ω hω
  change IntegrableOn (fun s ↦ rowEnergyDensity f (s, ω)) (Ioc 0 T) timeMeasure at hω
  change (∫ s in Ioc a b, rowEnergyDensity f (s, ω) ∂timeMeasure) =
    (∫ s in Ioc 0 (min b T), rowEnergyDensity f (s, ω) ∂timeMeasure) -
    ∫ s in Ioc 0 (min a T), rowEnergyDensity f (s, ω) ∂timeMeasure
  rw [min_eq_left hbT, min_eq_left (hab.trans hbT)]
  have hsets : Ioc (0 : ℝ≥0) b \ Ioc 0 a = Ioc a b := by
    ext s
    simp only [Set.mem_sdiff, mem_Ioc]
    constructor
    · rintro ⟨⟨h0, hb⟩, hna⟩
      exact ⟨lt_of_not_ge (fun ha ↦ hna ⟨h0, ha⟩), hb⟩
    · rintro ⟨ha, hb⟩
      exact ⟨⟨bot_le.trans_lt ha, hb⟩, fun hh ↦ (not_le.mpr ha) hh.2⟩
  have hd := setIntegral_sdiff measurableSet_Ioc
    (hω.mono_set (Ioc_subset_Ioc_right hbT)) (Ioc_subset_Ioc_right hab)
  rw [hsets] at hd
  exact hd

theorem rowBand_energy [SFinite μ] {T a b : ℝ≥0}
    (hab : a ≤ b) (hbT : b ≤ T) (Z : Ω → ℝ)
    (hZ : Measurable[ℱ a] Z) {C : ℝ} (hC : ∀ ω, |Z ω| ≤ C)
    (f : OriginalRow ℱ μ T J) :
    ‖rowBand T hab Z hZ hC f‖ ^ 2 =
      ∫ ω, Z ω ^ 2 * (rowEnergyPath f b ω - rowEnergyPath f a ω) ∂μ := by
  let g : ℝ≥0 × Ω → ℝ := fun z ↦ bandWeight a b Z z ^ 2 * rowEnergyDensity f z
  have hg : StronglyMeasurable[ℱ.predictable] g :=
    ((measurable_bandWeight hab hZ).pow_const 2 |>.mul
      (rowEnergyDensity_measurable f)).stronglyMeasurable
  have hi : Integrable g (predMeasure ℱ μ T) :=
    (rowEnergyDensity_integrable (rowBand T hab Z hZ hC f)).congr
      (rowEnergyDensity_band_ae hab Z hZ hC f)
  have hip := integrable_of_integrable_trim ℱ.predictable_le_prod hi
  change Integrable g ((timeMeasure.restrict (Ioc 0 T)).prod μ) at hip
  have hband (ω : Ω) :
      (∫ s in Ioc 0 T, g (s, ω) ∂timeMeasure) =
        Z ω ^ 2 * ∫ s in Ioc a b, rowEnergyDensity f (s, ω) ∂timeMeasure := by
    have he : (fun s ↦ g (s, ω)) =
        (Ioc a b).indicator (fun s ↦ Z ω ^ 2 * rowEnergyDensity f (s, ω)) := by
      funext s
      by_cases hs : s ∈ Ioc a b
      · simp only [g, bandWeight, indicator_of_mem hs]
      · simp [g, bandWeight, hs]
    have hsub : Ioc a b ⊆ Ioc 0 T := fun _ hs ↦ ⟨bot_le.trans_lt hs.1, hs.2.trans hbT⟩
    rw [he, setIntegral_indicator measurableSet_Ioc, inter_eq_right.mpr hsub,
      integral_const_mul]
  calc
    _ = ∫ z, rowEnergyDensity (rowBand T hab Z hZ hC f) z ∂(predMeasure ℱ μ T) :=
      (integral_rowEnergyDensity _).symm
    _ = ∫ z, g z ∂(predMeasure ℱ μ T) :=
      integral_congr_ae (rowEnergyDensity_band_ae hab Z hZ hC f)
    _ = ∫ ω, ∫ s in Ioc 0 T, g (s, ω) ∂timeMeasure ∂μ := by
      change (∫ z, g z ∂(((timeMeasure.restrict (Ioc 0 T)).prod μ).trim
        ℱ.predictable_le_prod)) = _
      rw [← integral_trim ℱ.predictable_le_prod hg]
      exact integral_prod_symm _ hip
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [rowEnergyPath_increment hab hbT f] with ω hω
      rw [hband, hω]

theorem integral_test_increment_sq_eq_energy [IsProbabilityMeasure μ]
    (hB : BrownianFiltration μ ℱ B) {T a b : ℝ≥0}
    (hab : a ≤ b) (hbT : b ≤ T) (Z : Ω → ℝ)
    (hZ : Measurable[ℱ a] Z) {C : ℝ} (hC : ∀ ω, |Z ω| ≤ C)
    (f : OriginalRow ℱ μ T J) :
    (∫ ω, Z ω ^ 2 * (rowCont hB T f b ω - rowCont hB T f a ω) ^ 2 ∂μ) =
      ∫ ω, Z ω ^ 2 * (rowEnergyPath f b ω - rowEnergyPath f a ω) ∂μ := by
  rw [integral_test_row_increment_sq hB hab hbT Z hZ hC f]
  calc
    _ = ‖rowBand T hab Z hZ hC f‖ ^ 2 :=
      (originalRow_norm_sq T (rowBand T hab Z hZ hC f)).symm
    _ = _ := rowBand_energy hab hbT Z hZ hC f

end
end MindFormal.GroupsWorld

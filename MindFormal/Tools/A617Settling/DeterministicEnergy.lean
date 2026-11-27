import MindFormal.Tools.A617Settling.CorrectedMGF
set_option linter.style.header false

/-! The actual integrated energy of deterministic time tests is deterministic.
It equals their time-L² energy, so the corrected Gaussian identity applies
without supplying a covariance or an endpoint distribution. -/
namespace MindFormal.A617Settling
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology ItoFiltration GroupsWorld
open scoped NNReal ENNReal
open MathFin.ItoIntegralL2 (timeMeasure)
attribute [local instance] Classical.decEq Classical.propDecidable
variable {Ω J : Type*} [mΩ : MeasurableSpace Ω] [Fintype J]
  {ℱ : Filtration ℝ≥0 mΩ} {μ : Measure Ω} [IsProbabilityMeasure μ]

omit [IsProbabilityMeasure μ] in
theorem finiteRow_norm_sq (T : ℝ≥0) (f : J → Lp ℝ 2 (predMeasure ℱ μ T)) :
    ‖finiteRow T f‖ ^ 2 = ∑ j, ‖f j‖ ^ 2 := by
  have h := @lp.norm_rpow_eq_tsum J (fun _ : J ↦ Lp ℝ 2 (predMeasure ℱ μ T)) 2
    (fun _ ↦ inferInstance) (by norm_num : 0 < (2 : ℝ≥0∞).toReal) (finiteRow T f)
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two, tsum_fintype, finiteRow] using h

theorem deterministic_energy (T : ℝ≥0)
    (f : J → Lp ℝ 2 (volume.restrict (Ioc (0 : ℝ) (T : ℝ)))) :
    rowEnergyPath (finiteRow T (fun j ↦ deterministicLp (ℱ := ℱ) (μ := μ) T (f j))) T =ᵐ[μ]
      fun _ ↦ ∑ j, ‖f j‖ ^ 2 := by
  let β : ℝ≥0 × Ω → ℝ := fun p ↦ ∑ j, f j (p.1 : ℝ) ^ 2
  have hβ : Measurable[ℱ.predictable] β := by
    let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
    exact Finset.measurable_sum _ fun j _ ↦
      ((Lp.stronglyMeasurable (f j)).measurable.comp
        (measurable_coe_nnreal_real.comp (predictable_fst (ℱ := ℱ)))).pow_const 2
  have he : rowEnergyDensity (finiteRow T (fun j ↦ deterministicLp (ℱ := ℱ) (μ := μ) T (f j)))
      =ᵐ[predMeasure ℱ μ T] β := by
    filter_upwards [ae_all_iff.mpr fun j ↦
      coeFn_deterministicLp (ℱ := ℱ) (μ := μ) T (f j)] with p hp
    rw [rowEnergyDensity_eq, tsum_fintype]
    exact Finset.sum_congr rfl fun j _ ↦ congrArg (· ^ 2) (hp j)
  have hd := driftPath_congr_pred T (rowEnergyDensity_measurable _) hβ he
  let Q : ℝ := ∫ s in Ioc 0 T, ∑ j, f j (s : ℝ) ^ 2 ∂timeMeasure
  have ha : rowEnergyPath (finiteRow T (fun j ↦ deterministicLp (ℱ := ℱ) (μ := μ) T (f j))) T
      =ᵐ[μ] fun _ ↦ Q := by
    filter_upwards [hd] with ω hω
    exact (hω T).trans (by simp only [driftPath, min_self]; rfl)
  have hQ : Q = ∑ j, ‖f j‖ ^ 2 := by
    have h := integral_rowEnergyPath_terminal
      (finiteRow T (fun j ↦ deterministicLp (ℱ := ℱ) (μ := μ) T (f j)))
    rw [integral_congr_ae ha, integral_const, Measure.real, measure_univ,
      ENNReal.toReal_one, one_smul, finiteRow_norm_sq] at h
    simpa only [(deterministicLp (ℱ := ℱ) (μ := μ) T).norm_map] using h
  exact ha.trans (Eventually.of_forall fun _ ↦ hQ)

end
end MindFormal.A617Settling

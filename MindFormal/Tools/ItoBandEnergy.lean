import MindFormal.Tools.JointDeterministicGaussian
import MindFormal.Tools.ItoMultiplication
set_option linter.style.header false

/-! Conditional increment energy by bounded tests known at the entering time. This is
a step toward the square compensator on the common filtration, not a quadratic-variation
or Itô-formula assertion. -/
namespace MindFormal
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal InnerProductSpace
namespace ItoFiltration
variable {Ω J : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
  {ℱ : Filtration ℝ≥0 mΩ} {B : J → ℝ≥0 → Ω → ℝ}
  [Fintype J] [IsProbabilityMeasure μ]

/-- A bounded entering test can be pulled out of a joint integral on a deterministic
time band. The test and every integrand may read all of the ground's sources. -/
theorem itoVec_mulBand {T a b : ℝ≥0} (hab : a ≤ b) (hbT : b ≤ T)
    (hB : BrownianFiltration μ ℱ B) (f : J → Lp ℝ 2 (predMeasure ℱ μ T))
    (Z : Ω → ℝ) (hZ : Measurable[ℱ a] Z) {C : ℝ} (hC : ∀ ω, |Z ω| ≤ C) :
    ⇑(itoVec hB T (fun j ↦ mulBand T hab Z hZ hC (f j))) =ᵐ[μ]
      fun ω ↦ Z ω * (itoVecCont B T f b ω - itoVecCont B T f a ω) := by
  have hi (j) := coeFn_itoAt_mulBand hB j T T hab Z hZ hC (f j)
  have haT := hab.trans hbT
  filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ
      (fun j ↦ ito hB j T (mulBand T hab Z hZ hC (f j))),
    ae_all_iff.mpr hi,
    (itoVecCont_spec hB T f).2.2.2 a, (itoVecCont_spec hB T f).2.2.2 b]
    with ω hs hh ha hb
  change (∑ j, ito hB j T (mulBand T hab Z hZ hC (f j))) ω = _
  rw [hs, ha, hb]
  simp only [min_eq_left haT, min_eq_left hbT]
  have hh' (j) : ito hB j T (mulBand T hab Z hZ hC (f j)) ω =
      Z ω * (itoAt hB j T b (f j) ω - itoAt hB j T a (f j) ω) := by
    simpa only [min_eq_right hbT, min_eq_right haT, ito] using hh j
  simp_rw [hh']
  rw [← Finset.mul_sum, Finset.sum_sub_distrib]

/-- Conditional zero mean, tested against every bounded variable known at the band's
start. This includes indicators of every event in the original entering sigma field. -/
theorem integral_test_increment_zero {T a b : ℝ≥0} (hab : a ≤ b) (hbT : b ≤ T)
    (hB : BrownianFiltration μ ℱ B) (f : J → Lp ℝ 2 (predMeasure ℱ μ T))
    (Z : Ω → ℝ) (hZ : Measurable[ℱ a] Z) {C : ℝ} (hC : ∀ ω, |Z ω| ≤ C) :
    (∫ ω, Z ω * (itoVecCont B T f b ω - itoVecCont B T f a ω) ∂μ) = 0 := by
  rw [← integral_congr_ae (itoVec_mulBand hab hbT hB f Z hZ hC)]
  exact integral_itoVec_zero hB T _

/-- **Conditional increment energy.** The exact weighted second moment is the sum
of the native predictable energies on the band, for every bounded entering test. -/
theorem integral_test_increment_sq {T a b : ℝ≥0} (hab : a ≤ b) (hbT : b ≤ T)
    (hB : BrownianFiltration μ ℱ B) (f : J → Lp ℝ 2 (predMeasure ℱ μ T))
    (Z : Ω → ℝ) (hZ : Measurable[ℱ a] Z) {C : ℝ} (hC : ∀ ω, |Z ω| ≤ C) :
    (∫ ω, Z ω ^ 2 * (itoVecCont B T f b ω - itoVecCont B T f a ω) ^ 2 ∂μ) =
      ∑ j, ‖mulBand T hab Z hZ hC (f j)‖ ^ 2 := by
  let g := fun j ↦ mulBand T hab Z hZ hC (f j)
  calc
    _ = ∫ ω, (itoVec hB T g ω) ^ 2 ∂μ := by
      apply integral_congr_ae
      filter_upwards [itoVec_mulBand hab hbT hB f Z hZ hC] with ω h
      rw [h, mul_pow]
    _ = ‖itoVec hB T g‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      simp only [real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
    _ = _ := itoVec_norm_sq hB T g

end ItoFiltration
end
end MindFormal

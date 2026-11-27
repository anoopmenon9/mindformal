import MindFormal.Tools.GroupsWorld.CovarianceDensity
set_option linter.style.header false

/-! Product-minus-covariance martingales for all countable original rows.
Polarization is an identity of the constructed continuous versions. -/

namespace MindFormal.GroupsWorld
noncomputable section
open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Topology
open ItoFiltration

variable {Ω J : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
  [Countable J] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ}

omit [Countable J] in
theorem rowCovDensity_symm {T : ℝ≥0} (f g : OriginalRow ℱ μ T J) :
    rowCovDensity f g = rowCovDensity g f := by
  funext z
  exact tsum_congr fun j ↦ mul_comm (f j z) (g j z)

omit [Countable J] in
theorem rowCovDensity_self {T : ℝ≥0} (f : OriginalRow ℱ μ T J) :
    rowCovDensity f f = rowEnergyDensity f := by
  funext z
  rw [rowEnergyDensity_eq, rowCovDensity]
  simp only [sq]

omit [Countable J] in
theorem rowCovPath_self {T : ℝ≥0} (f : OriginalRow ℱ μ T J) :
    rowCovPath f f = rowEnergyPath f := by
  simp only [rowCovPath, rowCovDensity_self, rowEnergyPath]

omit [Countable J] in
theorem rowCovPath_symm {T : ℝ≥0} (f g : OriginalRow ℱ μ T J) :
    rowCovPath f g = rowCovPath g f := by
  rw [rowCovPath, rowCovDensity_symm]
  rfl

theorem rowCovPath_integrable [SFinite μ] {T : ℝ≥0}
    (f g : OriginalRow ℱ μ T J) (t : ℝ≥0) : Integrable (rowCovPath f g t) μ := by
  have hi := (((rowEnergyPath_integrable (f + g) t).sub
    (rowEnergyPath_integrable f t)).sub (rowEnergyPath_integrable g t)).div_const 2
  exact hi.congr ((rowCovPath_polarization f g).mono fun _ h ↦ (h t).symm)

/-- Products retain the full common-source covariance, including perfect
correlation and singular rows. This is a true martingale on the L² window. -/
theorem rowCont_product_compensator [IsProbabilityMeasure μ]
    (hB : BrownianFiltration μ ℱ B) (T : ℝ≥0) (f g : OriginalRow ℱ μ T J) :
    Martingale (fun t ω ↦ rowCont hB T f t ω * rowCont hB T g t ω - rowCovPath f g t ω)
      ℱ μ := by
  have hm := Martingale.smul (1 / 2 : ℝ)
    (((rowCont_square_compensator hB T (f + g)).sub
      (rowCont_square_compensator hB T f)).sub (rowCont_square_compensator hB T g))
  apply hm.congr
    (fun t ↦ (((rowCont_martingale hB T f).stronglyAdapted t).mul
      ((rowCont_martingale hB T g).stronglyAdapted t)).sub (rowCovPath_adapted f g t))
  intro t
  filter_upwards [rowCont_add hB T f g, rowCovPath_polarization f g] with ω ha hc
  simp only [Pi.smul_apply, Pi.sub_apply, Pi.mul_apply, smul_eq_mul]
  rw [ha t, hc t]
  ring

end
end MindFormal.GroupsWorld

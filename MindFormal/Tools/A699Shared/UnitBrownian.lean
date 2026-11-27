import MindFormal.Tools.A699Shared.UnitEnergy
import MindFormal.Tools.MartingaleQuadraticSums
set_option linter.style.header false

namespace MindFormal.A699Shared
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology ItoFiltration GroupsWorld
open scoped NNReal ENNReal
variable {Ω J : Type*} [mΩ : MeasurableSpace Ω] [Finite J]
  {ℱ : Filtration ℝ≥0 mΩ} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {B : J → ℝ≥0 → Ω → ℝ}

theorem unit_rowCont_hasLaw (hB : BrownianFiltration μ ℱ B) {T : ℝ≥0}
    (f : OriginalRow ℱ μ T J)
    (hf : rowEnergyDensity f =ᵐ[predMeasure ℱ μ T] fun _ ↦ 1)
    {t : ℝ≥0} (ht : t ≤ T) : HasLaw (rowCont hB T f t) (gaussianReal 0 t) μ := by
  have hq : rowEnergyPath (cutRow T t f) T =ᵐ[μ] fun _ ↦ (t : ℝ) := by
    simpa only [rowCovPath_self, min_self] using unit_cut_cross f hf ht ht
  exact (row_deterministic_bracket_hasLaw hB T (cutRow T t f) 1 zero_le_one
    (cutRow_bound f zero_le_one (unit_row_bound f hf) t) t hq).congr
      (rowCont_timeCut hB T t f)

theorem unit_rowCont_covariance (hB : BrownianFiltration μ ℱ B) {T : ℝ≥0}
    (f : OriginalRow ℱ μ T J)
    (hf : rowEnergyDensity f =ᵐ[predMeasure ℱ μ T] fun _ ↦ 1)
    {s t : ℝ≥0} (hst : s ≤ t) (ht : t ≤ T) :
    cov[rowCont hB T f s, rowCont hB T f t; μ] = s := by
  have hv := (unit_rowCont_hasLaw hB f hf (hst.trans ht)).variance_eq
  rw [variance_id_gaussianReal,
    variance_eq_integral (rowCont_memLp hB T s f).aemeasurable,
    rowCont_integral_zero] at hv
  simp only [sub_zero] at hv
  rw [covariance_comm, covariance_eq_sub (rowCont_memLp hB T t f)
    (rowCont_memLp hB T s f), rowCont_integral_zero, rowCont_integral_zero,
    zero_mul, sub_zero]
  exact (martingale_integral_mul_eq_sq (rowCont_martingale hB T f)
    (fun u ↦ rowCont_memLp hB T u f) hst).trans hv

/-- Takes the original finite-source Brownian filtration and a continuous
process represented on every finite horizon by its original predictable
Itô row of unit squared norm. Provides the standard Brownian process law,
including the joint finite-dimensional laws. The rows may rotate randomly
with the full adapted native state. No Gaussian or independence conclusion
is an input. Sol consumers normalize their constant-positive-norm native
row and supply the actual integral identity, using the native adapter. -/
theorem isBrownian_of_unit_rows (hB : BrownianFiltration μ ℱ B)
    (W : ℝ≥0 → Ω → ℝ) (hW : ∀ᵐ ω ∂μ, Continuous (fun t ↦ W t ω))
    (hr : ∀ T : ℝ≥0, ∃ f : OriginalRow ℱ μ T J,
      (rowEnergyDensity f =ᵐ[predMeasure ℱ μ T] fun _ ↦ 1) ∧
      ∀ t, t ≤ T → W t =ᵐ[μ] rowCont hB T f t) :
    IsBrownianReal W μ := by
  classical
  have hg : IsGaussianProcess W μ := by
    constructor
    intro I
    let T := I.sup id
    obtain ⟨f, hf, he⟩ := hr T
    have hi (i : I) : (i : ℝ≥0) ≤ T := Finset.le_sup (f := id) i.property
    have h := deterministic_cross_bracket_gaussian hB T
      (fun i : I ↦ cutRow T i f) 1 zero_le_one
      (fun i ↦ cutRow_bound f zero_le_one (unit_row_bound f hf) i)
      (fun i k : I ↦ (min (i : ℝ≥0) k : ℝ≥0))
      (fun i k ↦ unit_cut_cross f hf (hi i) (hi k))
    apply h.congr
    filter_upwards [ae_all_iff.mpr (fun i : I ↦ he i (hi i)),
      ae_all_iff.mpr (fun i : I ↦ rowCont_timeCut hB T i f)] with ω hw hc
    funext i
    exact (hc i).symm.trans (hw i).symm
  have hm (t : ℝ≥0) : ∫ ω, W t ω ∂μ = 0 := by
    obtain ⟨f, hf, he⟩ := hr t
    rw [integral_congr_ae (he t le_rfl), rowCont_integral_zero]
  refine ⟨hg.isPreBrownianReal_of_covariance hm ?_, hW⟩
  intro s t hst
  obtain ⟨f, hf, he⟩ := hr t
  calc
    cov[W s, W t; μ] = cov[rowCont hB t f s, rowCont hB t f t; μ] := by
      simp only [covariance, hm, rowCont_integral_zero, sub_zero]
      exact integral_congr_ae ((he s hst).mul (he t le_rfl))
    _ = s := unit_rowCont_covariance hB f hf hst le_rfl

end
end MindFormal.A699Shared

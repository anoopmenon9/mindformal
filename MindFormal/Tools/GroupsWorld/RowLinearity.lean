import MindFormal.Tools.GroupsWorld.ContinuousPasting
set_option linter.style.header false
set_option maxSynthPendingDepth 5

/-! Linearity and finite-source agreement hold as identities of continuous
processes outside one null set, rather than just identities of L² classes. -/

namespace MindFormal.GroupsWorld
noncomputable section
open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Topology
open ItoFiltration

variable {Ω J : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ}

theorem rowSlice_add (hB : BrownianFiltration μ ℱ B) (T t : ℝ≥0)
    (f g : OriginalRow ℱ μ T J) :
    rowSlice hB T t (f + g) = rowSlice hB T t f + rowSlice hB T t g := by
  simp only [rowSlice, map_add]

theorem rowSlice_smul (hB : BrownianFiltration μ ℱ B) (T t : ℝ≥0)
    (c : ℝ) (f : OriginalRow ℱ μ T J) :
    rowSlice hB T t (c • f) = c • rowSlice hB T t f := by
  simp only [rowSlice, map_smul]

theorem rowCont_add (hB : BrownianFiltration μ ℱ B) (T : ℝ≥0)
    (f g : OriginalRow ℱ μ T J) :
    ∀ᵐ ω ∂μ, ∀ t, rowCont hB T (f + g) t ω =
      rowCont hB T f t ω + rowCont hB T g t ω := by
  have hc : ∀ᵐ ω ∂μ, Continuous fun t ↦ rowCont hB T f t ω + rowCont hB T g t ω := by
    filter_upwards [rowCont_continuous hB T f, rowCont_continuous hB T g] with ω hf hg
    exact hf.add hg
  refine continuous_versions_indistinguishable (rowCont_continuous hB T (f + g)) hc fun t ↦ ?_
  have hv := rowCont_version hB T t (f + g)
  rw [rowSlice_add] at hv
  exact hv.trans ((Lp.coeFn_add _ _).trans
    ((rowCont_version hB T t f).symm.add (rowCont_version hB T t g).symm))

theorem rowCont_smul (hB : BrownianFiltration μ ℱ B) (T : ℝ≥0)
    (c : ℝ) (f : OriginalRow ℱ μ T J) :
    ∀ᵐ ω ∂μ, ∀ t, rowCont hB T (c • f) t ω = c * rowCont hB T f t ω := by
  have hc : ∀ᵐ ω ∂μ, Continuous fun t ↦ c * rowCont hB T f t ω :=
    (rowCont_continuous hB T f).mono fun _ h ↦ h.const_mul c
  refine continuous_versions_indistinguishable (rowCont_continuous hB T (c • f)) hc fun t ↦ ?_
  have hv := rowCont_version hB T t (c • f)
  rw [rowSlice_smul] at hv
  filter_upwards [hv, Lp.coeFn_smul c (rowSlice hB T t f), rowCont_version hB T t f]
    with ω hω hsm hf
  simp only [hω, hsm, hf, Pi.smul_apply, smul_eq_mul]

theorem rowCont_loading_zero (hB : BrownianFiltration μ ℱ B) (T : ℝ≥0) :
    ∀ᵐ ω ∂μ, ∀ t, rowCont hB T (0 : OriginalRow ℱ μ T J) t ω = 0 := by
  refine continuous_versions_indistinguishable (rowCont_continuous hB T 0)
    (Eventually.of_forall fun _ ↦ continuous_const) fun t ↦ ?_
  have hv := rowCont_version hB T t (0 : OriginalRow ℱ μ T J)
  have hz : rowSlice hB T t (0 : OriginalRow ℱ μ T J) = 0 := by
    simp only [rowSlice, map_zero]
  rw [hz] at hv
  exact hv.trans (Lp.coeFn_zero ℝ 2 μ)

theorem rowSlice_finite [Fintype J] (hB : BrownianFiltration μ ℱ B) (T t : ℝ≥0)
    (f : OriginalRow ℱ μ T J) :
    rowSlice hB T t f = ∑ j, itoAt hB j T (min t T) (f j) := by
  simp only [rowSlice, rowIntegral_finite, itoVec, map_sum, conditionalL2_ito]

/-- The full finite-bank constructor agrees with the existing original
continuous vector integral, including zero and singular loading rows. -/
theorem rowCont_finite [Fintype J] (hB : BrownianFiltration μ ℱ B) (T : ℝ≥0)
    (f : OriginalRow ℱ μ T J) :
    ∀ᵐ ω ∂μ, ∀ t, rowCont hB T f t ω = itoVecCont B T f t ω := by
  have hc : ∀ᵐ ω ∂μ, Continuous fun t ↦ itoVecCont B T f t ω := (itoVecCont_spec hB T f).1
  refine continuous_versions_indistinguishable (rowCont_continuous hB T f) hc fun t ↦ ?_
  have hv := rowCont_version hB T t f
  rw [rowSlice_finite] at hv
  exact hv.trans (finiteIntegral_version hB T f Finset.univ t).symm

end
end MindFormal.GroupsWorld

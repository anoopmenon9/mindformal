import MindFormal.Tools.GroupsWorld.FiniteSources
set_option linter.style.header false
set_option maxSynthPendingDepth 5

/-!
L² time slices of the original row integral. Conditional expectation is used
only to extend the already identified original finite-source stopped sums;
it does not select a continuous process or supply a native solution.
-/

namespace MindFormal.GroupsWorld
noncomputable section
open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal InnerProductSpace Topology
open ItoFiltration

variable {Ω J : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ}

/-- Conditional expectation, with its original L² codomain retained. -/
def conditionalL2 (ℱ : Filtration ℝ≥0 mΩ) (μ : Measure Ω) (t : ℝ≥0) :
    Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ :=
  (lpMeas ℝ ℝ (ℱ t) 2 μ).subtypeL.comp (condExpL2 ℝ ℝ (ℱ.le t))

theorem conditionalL2_ae (t : ℝ≥0) (Z : Lp ℝ 2 μ) :
    conditionalL2 ℱ μ t Z =ᵐ[μ] μ[⇑Z | ℱ t] := by
  change (condExpL2 ℝ ℝ (ℱ.le t) Z : Ω → ℝ) =ᵐ[μ] μ[⇑Z | ℱ t]
  simpa only [Lp.toLp_coeFn] using
    (Lp.memLp Z).condExpL2_ae_eq_condExp (ℱ.le t)

omit [IsProbabilityMeasure μ] in
theorem conditionalL2_norm (t : ℝ≥0) (Z : Lp ℝ 2 μ) :
    ‖conditionalL2 ℱ μ t Z‖ ≤ ‖Z‖ :=
  norm_condExpL2_coe_le (ℱ.le t) Z

/-- The extension at a time agrees with the original scalar integral,
including for integrands depending on all the original sources. -/
theorem conditionalL2_ito (hB : BrownianFiltration μ ℱ B) (j : J)
    (T t : ℝ≥0) (f : Lp ℝ 2 (predMeasure ℱ μ T)) :
    conditionalL2 ℱ μ (min t T) (ito hB j T f) = itoAt hB j T (min t T) f := by
  apply Lp.ext
  refine (conditionalL2_ae (min t T) (ito hB j T f)).trans ?_
  have hT : itoCont B j T f T =ᵐ[μ] ⇑(ito hB j T f) := by
    simpa only [min_self, ito] using itoCont_version hB j T f T
  refine (condExp_congr_ae hT.symm).trans ?_
  refine ((scalar_martingale hB j T f).condExp_ae_eq (min_le_right t T)).trans ?_
  simpa only [min_assoc, min_self] using itoCont_version hB j T f (min t T)

/-- The L² slice of the completed original row at `t ∧ T`. -/
def rowSlice (hB : BrownianFiltration μ ℱ B) (T t : ℝ≥0)
    (f : OriginalRow ℱ μ T J) : Lp ℝ 2 μ :=
  conditionalL2 ℱ μ (min t T) (rowIntegral hB T f)

/-- Every time slice is the L² limit of the same original stopped finite sums. -/
theorem rowSlice_finiteSums (hB : BrownianFiltration μ ℱ B) (T t : ℝ≥0)
    (f : OriginalRow ℱ μ T J) :
    Tendsto (fun s : Finset J ↦ ∑ j ∈ s, itoAt hB j T (min t T) (f j)) atTop
      (𝓝 (rowSlice hB T t f)) := by
  have h := ((conditionalL2 ℱ μ (min t T)).continuous.tendsto
    (rowIntegral hB T f)).comp (rowIntegral_finiteSums hB T f)
  change Tendsto (fun s : Finset J ↦ conditionalL2 ℱ μ (min t T)
    (∑ j ∈ s, ito hB j T (f j))) atTop (𝓝 (rowSlice hB T t f)) at h
  simpa only [map_sum, conditionalL2_ito] using h

/-- Time restriction cannot increase the L² distance between two full rows. -/
theorem rowSlice_sub_norm (hB : BrownianFiltration μ ℱ B) (T t : ℝ≥0)
    (f g : OriginalRow ℱ μ T J) :
    ‖rowSlice hB T t f - rowSlice hB T t g‖ ≤ ‖f - g‖ := by
  rw [rowSlice, rowSlice, ← map_sub, ← rowIntegral_sub_norm hB T f g]
  exact conditionalL2_norm _ _

end
end MindFormal.GroupsWorld

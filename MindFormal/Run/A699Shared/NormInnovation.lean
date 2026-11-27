import MindFormal.Run.A699Shared.NormLoading
import MindFormal.Run.A699Shared.ScalarNative
import MindFormal.Tools.A699Shared.ZeroBrownian
import MindFormal.Tools.A699Shared.ScalarRestriction
set_option linter.style.header false

namespace MindFormal.A699Shared
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology ItoFiltration GroupsWorld
open GivenCompleteHistory
open MathFin.ItoIntegralL2 (timeMeasure)
open scoped NNReal ENNReal
attribute [local instance] Classical.propDecidable
variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A] [Fintype J]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)

def normInnovation (a : A)
    (c : CoordinateIndex (Fin (N a)) (n a) (V a) (Λ a)) (χ : ℝ) : ℝ≥0 → Ω → ℝ :=
  progressiveIntegral (unitNativeLoading_progressive E a c χ) 1
    (unitNativeLoading_bound E a c χ) hB

theorem normInnovation_isBrownian (a : A)
    (c : CoordinateIndex (Fin (N a)) (n a) (V a) (Λ a)) {χ : ℝ} (hχ : 0 < χ)
    (hn : ∀ᵐ ω ∂μ, ∀ t, (∑ j, ((E.observed.member a).amplitude
      (E.observed.path a t ω, E.observed.input t ω a, E.observed.rawMode t ω a) c j) ^ 2)
        = χ ^ 2) : IsBrownianReal (normInnovation E a c χ) μ :=
  progressiveIntegral_isBrownian _ _ _ hB (unitNativeRow_energy E a c hχ hn)

theorem native_norm_row (a : A)
    (c : CoordinateIndex (Fin (N a)) (n a) (V a) (Λ a)) {χ : ℝ} (hχ : 0 < χ)
    (hn : ∀ᵐ ω ∂μ, ∀ t, (∑ j, ((E.observed.member a).amplitude
      (E.observed.path a t ω, E.observed.input t ω a, E.observed.rawMode t ω a) c j) ^ 2)
        = χ ^ 2) (k : ℕ) :
    (E.equations.window k).rows a c = χ • restrictRow k
      (stopSet (fun ω ↦ ((E.equations.window k).time ω : WithTop ℝ≥0)))
      (measurableSet_stopSet (E.equations.window k).stopping) (unitNativeRow E a c χ k) := by
  let w := E.equations.window k
  let u := unitNativeLoading E a c χ
  have hu := unitNativeLoading_progressive E a c χ
  have hb := unitNativeLoading_bound E a c χ
  let S := stopSet (fun ω ↦ (w.time ω : WithTop ℝ≥0))
  have hS := measurableSet_stopSet w.stopping
  have hm := stronglyMeasurable_boundedPredVersion hu 1 hb (measurable_progressive_path hu)
  have he (j : J) : (w.rows a c j : ℝ≥0 × Ω → ℝ) =ᵐ[predMeasure ℱ μ k]
      S.indicator (fun p ↦ χ * boundedPredVersion 1 u p j) := by
    have hf : Measurable[ℱ.predictable]
        (S.indicator (fun p ↦ χ * boundedPredVersion 1 u p j)) :=
      (measurable_const.mul ((measurable_pi_apply j).comp hm.measurable)).indicator hS
    have hg := (Lp.stronglyMeasurable (w.rows a c j)).measurable
    have hme := measurableSet_eq_fun (hg.mono ℱ.predictable_le_prod le_rfl)
      (hf.mono ℱ.predictable_le_prod le_rfl)
    apply ae_eq_trim_of_measurable ℱ.predictable_le_prod hg hf
    apply (Measure.ae_prod_iff_ae_ae hme).mpr
    apply (Measure.ae_ae_comm hme).mpr
    filter_upwards [w.rows_native, unitNativeLoading_original E a c hχ hn]
      with ω hw ho
    filter_upwards [hw, ae_restrict_of_ae
      (ae_boundedPredVersion_eq hb (measurable_progressive_path hu) ω)] with t ht hv
    rw [ht a c j]
    have hmS : (t, ω) ∈ S ↔ t ≤ w.time ω := WithTop.coe_le_coe
    by_cases hs : t ≤ w.time ω
    · rw [ite_eq_left hs, indicator_of_mem (hmS.mpr hs)]
      change _ = χ * boundedPredVersion 1 (unitNativeLoading E a c χ) (t, ω) j
      rw [hv, ho t]
      field_simp
    · rw [ite_eq_right hs, indicator_of_notMem (hmS.not.mpr hs)]
  apply Subtype.ext
  funext j
  apply Lp.ext
  filter_upwards [he j, Lp.coeFn_smul χ
      (restrictPred S hS (unitNativeRow E a c χ k j)),
    coeFn_indicatorCLM S hS (unitNativeRow E a c χ k j),
    progressiveRow_ae (μ := μ) hu 1 hb k j] with p hp hs hi hr
  change w.rows a c j p = (χ • restrictPred S hS (unitNativeRow E a c χ k j)) p
  rw [hs]
  change w.rows a c j p = χ * restrictPred S hS (unitNativeRow E a c χ k j) p
  rw [hp, hi]
  by_cases h : p ∈ S
  · rw [indicator_of_mem h, indicator_of_mem h]
    exact congrArg (χ * ·) hr.symm
  · rw [indicator_of_notMem h, indicator_of_notMem h, mul_zero]

/-- Identifies the original stopped native innovation with the constructed
constant-norm Brownian innovation on each actual covering window. All
equalities are on the original ground and simultaneous in time. -/
theorem native_norm_innovation (a : A)
    (c : CoordinateIndex (Fin (N a)) (n a) (V a) (Λ a)) {χ : ℝ} (hχ : 0 < χ)
    (hn : ∀ᵐ ω ∂μ, ∀ t, (∑ j, ((E.observed.member a).amplitude
      (E.observed.path a t ω, E.observed.input t ω a, E.observed.rawMode t ω a) c j) ^ 2)
        = χ ^ 2) :
    ∀ᵐ ω ∂μ, ∀ k : ℕ, ∀ t : ℝ≥0, t ≤ (E.equations.window k).time ω →
      innovation E k a c ω t = χ * normInnovation E a c χ t ω := by
  have he (k : ℕ) : ∀ᵐ ω ∂μ, ∀ t : ℝ≥0, t ≤ (E.equations.window k).time ω →
      innovation E k a c ω t = χ * normInnovation E a c χ t ω := by
    let w := E.equations.window k
    let f := unitNativeRow E a c χ k
    filter_upwards [rowCont_smul hB k χ
        (restrictRow k (stopSet (fun ω ↦ (w.time ω : WithTop ℝ≥0)))
          (measurableSet_stopSet w.stopping) f),
      rowCont_stopSet hB k f w.stopping,
      progressiveIntegral_horizon (unitNativeLoading_progressive E a c χ) 1
        (unitNativeLoading_bound E a c χ) hB k] with ω hs ht hg t htw
    change rowCont hB k (w.rows a c) (t : ℝ).toNNReal ω = _
    rw [Real.toNNReal_coe, native_norm_row E a c hχ hn k, hs t, ht t]
    change χ * rowCont hB k f (min t (w.time ω)) ω = _
    rw [min_eq_left htw]
    exact congrArg (χ * ·) (hg t (htw.trans (w.time_le ω))).symm
  exact ae_all_iff.mpr he

end
end MindFormal.A699Shared

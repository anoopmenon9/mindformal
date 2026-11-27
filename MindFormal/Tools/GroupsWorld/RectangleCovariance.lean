import MindFormal.Tools.GroupsWorld.ElementaryRows
import MindFormal.Tools.GroupsWorld.RowCovarianceAlgebra
import MindFormal.Tools.GroupsWorld.BrownianBlockCross
import StochasticCalculus.QuadraticVariationElementary
set_option linter.style.header false
set_option maxSynthPendingDepth 5

/-! The covariance of predictable rectangle rows is the actual integral
of their overlap. The random coefficients retain the entering events. -/

namespace MindFormal.GroupsWorld
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology
open ItoFiltration StochasticCalculus
open MathFin.ItoIntegralL2 (timeMeasure)

variable {Ω J : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
  {ℱ : Filtration ℝ≥0 mΩ} [Countable J] [DecidableEq J]

def rectangleWeight {T : ℝ≥0} (R : RowRectangle ℱ T J) (z : ℝ≥0 × Ω) : ℝ :=
  (Ioc R.left R.right ×ˢ R.event).indicator (fun _ ↦ 1) z

omit [Countable J] [DecidableEq J] in
theorem rectangleWeight_measurable {T : ℝ≥0} (R : RowRectangle ℱ T J) :
    Measurable[ℱ.predictable] (rectangleWeight R) := by
  let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
  exact measurable_const.indicator (measurableSet_predictable_Ioc_prod _ _ R.known)

omit [Countable J] [DecidableEq J] in
theorem rectangleWeight_factor {T : ℝ≥0} (R : RowRectangle ℱ T J) (s : ℝ≥0) (ω : Ω) :
    rectangleWeight R (s, ω) = nnrealIocIndicator R.left R.right s *
      R.event.indicator (fun _ ↦ (1 : ℝ)) ω := by
  by_cases hs : s ∈ Ioc R.left R.right <;> by_cases hω : ω ∈ R.event <;>
    simp [rectangleWeight, nnrealIocIndicator, hs, hω]

theorem rowCovDensity_single {T : ℝ≥0} (j k : J)
    (f g : Lp ℝ 2 (predMeasure ℱ μ T)) :
    rowCovDensity (singleRow T j f) (singleRow T k g) =ᵐ[predMeasure ℱ μ T]
      fun z ↦ (if j = k then f z * g z else 0) := by
  classical
  have hsingle (i : J) (v : Lp ℝ 2 (predMeasure ℱ μ T)) :
      ∀ᵐ z ∂predMeasure ℱ μ T, ∀ l : J,
        singleRow T i v l z = if l = i then v z else 0 := by
    apply ae_all_iff.mpr
    intro l
    by_cases hli : l = i
    · subst l
      exact .of_forall fun z ↦ by rw [singleRow_apply_self, ite_eq_left (show i = i from rfl)]
    · rw [singleRow_apply_ne _ _ _ hli]
      filter_upwards [Lp.coeFn_zero ℝ 2 (predMeasure ℱ μ T)] with z hz
      rw [ite_eq_right hli]
      exact hz
  filter_upwards [hsingle j f, hsingle k g] with z hf hg
  change (∑' l, singleRow T j f l z * singleRow T k g l z) = _
  simp_rw [hf, hg]
  rw [tsum_eq_single j (fun l hlj ↦ by rw [ite_eq_right hlj, zero_mul])]
  by_cases hjk : j = k
  · simp only [ite_true, ite_eq_left hjk]
  · simp only [ite_true, ite_eq_right hjk, mul_zero]

theorem rowCovDensity_rectangle [IsFiniteMeasure μ] {T : ℝ≥0}
    (R Q : RowRectangle ℱ T J) :
    rowCovDensity (rectangleRow (μ := μ) R) (rectangleRow Q) =ᵐ[predMeasure ℱ μ T]
      fun z ↦ (if R.source = Q.source then (1 : ℝ) else 0) *
        (rectangleWeight R z * rectangleWeight Q z) := by
  classical
  have hR : ⇑(emb μ T (rect R.ordered R.end_le R.known)) =ᵐ[predMeasure ℱ μ T]
      rectangleWeight R := by
    filter_upwards [coeFn_emb T (rect R.ordered R.end_le R.known)] with z hz
    exact hz.trans (congrFun (uncurry_rect R.ordered R.end_le R.known) z)
  have hQ : ⇑(emb μ T (rect Q.ordered Q.end_le Q.known)) =ᵐ[predMeasure ℱ μ T]
      rectangleWeight Q := by
    filter_upwards [coeFn_emb T (rect Q.ordered Q.end_le Q.known)] with z hz
    exact hz.trans (congrFun (uncurry_rect Q.ordered Q.end_le Q.known) z)
  filter_upwards [rowCovDensity_single R.source Q.source
    (emb μ T (rect R.ordered R.end_le R.known))
    (emb μ T (rect Q.ordered Q.end_le Q.known)), hR, hQ] with z hz hr hq
  change rowCovDensity (singleRow T R.source _) (singleRow T Q.source _) z = _
  rw [hz, hr, hq]
  by_cases h : R.source = Q.source <;> simp only [h, ite_true, ite_false, one_mul, zero_mul]

omit [Countable J] [DecidableEq J] in
theorem clippedIntervalCross_min {T : ℝ≥0} (R Q : RowRectangle ℱ T J) (t : ℝ≥0) :
    clippedIntervalCross R.left R.right Q.left Q.right (min t T) =
      clippedIntervalCross R.left R.right Q.left Q.right t := by
  have hcut (u : ℝ≥0) (hu : u ≤ T) : min (min t T) u = min t u := by
    rw [min_assoc, min_eq_right hu]
  unfold clippedIntervalCross
  rw [hcut _ ((min_le_left _ _).trans R.end_le),
    hcut _ ((min_le_left _ _).trans R.end_le),
    hcut _ ((min_le_left _ _).trans (R.ordered.trans R.end_le)),
    hcut _ ((min_le_left _ _).trans (R.ordered.trans R.end_le))]

theorem rowCovPath_rectangle [IsFiniteMeasure μ] {T : ℝ≥0}
    (R Q : RowRectangle ℱ T J) :
    ∀ᵐ ω ∂μ, ∀ t, rowCovPath (rectangleRow (μ := μ) R) (rectangleRow Q) t ω =
      R.event.indicator (fun _ ↦ (1 : ℝ)) ω * Q.event.indicator (fun _ ↦ (1 : ℝ)) ω *
        (if R.source = Q.source then
          clippedIntervalCross R.left R.right Q.left Q.right t else 0) := by
  classical
  let δ : ℝ := if R.source = Q.source then 1 else 0
  let γ : ℝ≥0 × Ω → ℝ := fun z ↦ δ * (rectangleWeight R z * rectangleWeight Q z)
  have hm : Measurable[ℱ.predictable] γ :=
    ((rectangleWeight_measurable R).mul (rectangleWeight_measurable Q)).const_mul δ
  have he := driftPath_congr_pred T
    (rowCovDensity_measurable (rectangleRow (μ := μ) R) (rectangleRow Q)) hm
      (rowCovDensity_rectangle R Q)
  filter_upwards [he] with ω hω t
  change driftPath _ T t ω = _
  rw [hω t]
  have hp (s : ℝ≥0) : γ (s, ω) =
      (δ * R.event.indicator (fun _ ↦ (1 : ℝ)) ω * Q.event.indicator (fun _ ↦ (1 : ℝ)) ω) *
        (nnrealIocIndicator R.left R.right s * nnrealIocIndicator Q.left Q.right s) := by
    dsimp only [γ]
    rw [rectangleWeight_factor, rectangleWeight_factor]
    ring
  change (∫ s in Ioc 0 (min t T), γ (s, ω) ∂nonnegativeLebesgueMeasure) = _
  rw [integral_congr_ae (.of_forall hp), integral_const_mul,
    integral_nnrealIocIndicator_mul R.ordered Q.ordered, show
      clippedIntervalCovariation R.left R.right Q.left Q.right (min t T) =
        clippedIntervalCross R.left R.right Q.left Q.right (min t T) from rfl,
    clippedIntervalCross_min]
  by_cases h : R.source = Q.source
  · simp only [δ, ite_eq_left h, one_mul]
  · simp only [δ, ite_eq_right h, zero_mul, mul_zero]

end
end MindFormal.GroupsWorld

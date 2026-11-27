import MindFormal.Tools.GroupsWorld.RowCrossMartingale
import MindFormal.Tools.GroupsWorld.CrossEnergy
set_option linter.style.header false

/-! Bilinearity of the actual integrated covariance, with one exceptional
set for all times in the fixed horizon. -/

namespace MindFormal.GroupsWorld
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology
open ItoFiltration
open MathFin.ItoIntegralL2 (timeMeasure)

variable {Ω J : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
  {ℱ : Filtration ℝ≥0 mΩ}

theorem driftPath_congr_pred [SFinite μ] (T : ℝ≥0) {β γ : ℝ≥0 × Ω → ℝ}
    (hβ : Measurable[ℱ.predictable] β) (hγ : Measurable[ℱ.predictable] γ)
    (he : β =ᵐ[predMeasure ℱ μ T] γ) :
    ∀ᵐ ω ∂μ, ∀ t, driftPath β T t ω = driftPath γ T t ω := by
  have hp : MeasurableSet[ℱ.predictable] {z | β z = γ z} := by
    let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
    exact measurableSet_eq_fun hβ hγ
  have hsec := ae_ae_of_ae_predMeasure hp he
  filter_upwards [hsec] with ω hω t
  change (∫ s in Ioc 0 (min t T), β (s, ω) ∂timeMeasure) = _
  exact integral_congr_ae (ae_mono
    (Measure.restrict_mono (Ioc_subset_Ioc_right (min_le_right t T)) le_rfl) hω)

theorem driftPath_add_pred [SFinite μ] (T : ℝ≥0) {β γ : ℝ≥0 × Ω → ℝ}
    (hβ : Integrable β (predMeasure ℱ μ T)) (hγ : Integrable γ (predMeasure ℱ μ T)) :
    ∀ᵐ ω ∂μ, ∀ t, driftPath (fun z ↦ β z + γ z) T t ω =
      driftPath β T t ω + driftPath γ T t ω := by
  have hβp := integrable_of_integrable_trim ℱ.predictable_le_prod hβ
  have hγp := integrable_of_integrable_trim ℱ.predictable_le_prod hγ
  filter_upwards [hβp.prod_left_ae, hγp.prod_left_ae] with ω hβω hγω t
  change IntegrableOn (fun s ↦ β (s, ω)) (Ioc 0 T) timeMeasure at hβω
  change IntegrableOn (fun s ↦ γ (s, ω)) (Ioc 0 T) timeMeasure at hγω
  exact integral_add
    (hβω.mono_set (Ioc_subset_Ioc_right (min_le_right t T)))
    (hγω.mono_set (Ioc_subset_Ioc_right (min_le_right t T)))

variable [Countable J]

theorem rowCovDensity_add_left {T : ℝ≥0} (f g h : OriginalRow ℱ μ T J) :
    rowCovDensity (f + g) h =ᵐ[predMeasure ℱ μ T]
      fun z ↦ rowCovDensity f h z + rowCovDensity g h z := by
  have ha : ∀ᵐ z ∂predMeasure ℱ μ T, ∀ j, (f + g) j z = f j z + g j z :=
    ae_all_iff.mpr fun j ↦ Lp.coeFn_add (f j) (g j)
  filter_upwards [ha, rowCovDensity_summable f h, rowCovDensity_summable g h]
    with z hz hf hg
  change (∑' j, (f + g) j z * h j z) =
    (∑' j, f j z * h j z) + (∑' j, g j z * h j z)
  rw [← hf.tsum_add hg]
  exact tsum_congr fun j ↦ by rw [hz j]; ring

theorem rowCovDensity_smul_left {T : ℝ≥0} (c : ℝ) (f g : OriginalRow ℱ μ T J) :
    rowCovDensity (c • f) g =ᵐ[predMeasure ℱ μ T]
      fun z ↦ c * rowCovDensity f g z := by
  have ha : ∀ᵐ z ∂predMeasure ℱ μ T, ∀ j, (c • f) j z = c * f j z :=
    ae_all_iff.mpr fun j ↦ by
      filter_upwards [Lp.coeFn_smul c (f j)] with z hz
      exact hz
  filter_upwards [ha] with z hz
  change (∑' j, (c • f) j z * g j z) = _
  rw [rowCovDensity, ← tsum_mul_left]
  exact tsum_congr fun j ↦ by rw [hz j]; ring

theorem rowCovPath_add_left [SFinite μ] {T : ℝ≥0} (f g h : OriginalRow ℱ μ T J) :
    ∀ᵐ ω ∂μ, ∀ t, rowCovPath (f + g) h t ω = rowCovPath f h t ω + rowCovPath g h t ω := by
  have he := driftPath_congr_pred T (rowCovDensity_measurable (f + g) h)
    ((rowCovDensity_measurable f h).add (rowCovDensity_measurable g h))
      (rowCovDensity_add_left f g h)
  have ha := driftPath_add_pred T (rowCovDensity_integrable f h) (rowCovDensity_integrable g h)
  filter_upwards [he, ha] with ω heω haω t
  exact (heω t).trans (haω t)

theorem rowCovPath_smul_left [SFinite μ] {T : ℝ≥0} (c : ℝ) (f g : OriginalRow ℱ μ T J) :
    ∀ᵐ ω ∂μ, ∀ t, rowCovPath (c • f) g t ω = c * rowCovPath f g t ω := by
  have he := driftPath_congr_pred T (rowCovDensity_measurable (c • f) g)
    ((rowCovDensity_measurable f g).const_mul c) (rowCovDensity_smul_left c f g)
  filter_upwards [he] with ω heω t
  exact (heω t).trans (integral_const_mul c _)

theorem rowCovPath_zero_left [SFinite μ] {T : ℝ≥0} (g : OriginalRow ℱ μ T J) :
    ∀ᵐ ω ∂μ, ∀ t, rowCovPath 0 g t ω = 0 := by
  have h := rowCovPath_smul_left 0 g g
  simpa only [zero_smul, zero_mul] using h

theorem rowCovPath_sum_left [SFinite μ] {T : ℝ≥0} {K : Type*}
    (S : Finset K) (f : K → OriginalRow ℱ μ T J) (g : OriginalRow ℱ μ T J) :
    ∀ᵐ ω ∂μ, ∀ t, rowCovPath (∑ i ∈ S, f i) g t ω = ∑ i ∈ S, rowCovPath (f i) g t ω := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using rowCovPath_zero_left g
  | @insert i S hi ih =>
      have ha := rowCovPath_add_left (f i) (∑ j ∈ S, f j) g
      filter_upwards [ha, ih] with ω haω hiω t
      simpa only [Finset.sum_insert hi, hiω t] using haω t

theorem rowCovPath_sum_right [SFinite μ] {T : ℝ≥0} {K : Type*}
    (S : Finset K) (f : OriginalRow ℱ μ T J) (g : K → OriginalRow ℱ μ T J) :
    ∀ᵐ ω ∂μ, ∀ t, rowCovPath f (∑ i ∈ S, g i) t ω = ∑ i ∈ S, rowCovPath f (g i) t ω := by
  have h := rowCovPath_sum_left S g f
  filter_upwards [h] with ω hω t
  rw [rowCovPath_symm f (∑ i ∈ S, g i), hω t]
  apply Finset.sum_congr rfl
  intro i _
  exact congrFun (congrFun (rowCovPath_symm (g i) f) t) ω

theorem rowCovPath_smul_right [SFinite μ] {T : ℝ≥0} (c : ℝ) (f g : OriginalRow ℱ μ T J) :
    ∀ᵐ ω ∂μ, ∀ t, rowCovPath f (c • g) t ω = c * rowCovPath f g t ω := by
  rw [rowCovPath_symm f (c • g), rowCovPath_symm f g]
  exact rowCovPath_smul_left c g f

end
end MindFormal.GroupsWorld

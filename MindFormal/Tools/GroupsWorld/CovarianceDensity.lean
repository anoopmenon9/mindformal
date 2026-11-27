import MindFormal.Tools.GroupsWorld.RowCompensator
import MindFormal.Tools.ReflectedProcess
set_option linter.style.header false

/-! The actual covariance density sums products in each original source
coordinate. Shared or singular loading rows require no independence. -/

namespace MindFormal.GroupsWorld
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology
open ItoFiltration
open MathFin.ItoIntegralL2 (timeMeasure)

variable {Ω J : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
  [Countable J] {ℱ : Filtration ℝ≥0 mΩ}

def rowCovDensity {T : ℝ≥0} (f g : OriginalRow ℱ μ T J) (z : ℝ≥0 × Ω) : ℝ :=
  ∑' j, f j z * g j z

theorem rowCovDensity_measurable {T : ℝ≥0} (f g : OriginalRow ℱ μ T J) :
    Measurable[ℱ.predictable] (rowCovDensity f g) := by
  let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
  exact Measurable.tsum fun j ↦ (Lp.stronglyMeasurable (f j)).measurable.mul
    (Lp.stronglyMeasurable (g j)).measurable

theorem rowEnergyDensity_summable {T : ℝ≥0} (f : OriginalRow ℱ μ T J) :
    ∀ᵐ z ∂(predMeasure ℱ μ T), Summable fun j ↦ (f j z) ^ 2 := by
  filter_upwards [rowEnergyDensity_finite f] with z hz
  simpa only [ENNReal.toReal_pow, toReal_enorm, Real.norm_eq_abs, sq_abs] using
    ENNReal.summable_toReal hz.ne

theorem rowCovDensity_summable {T : ℝ≥0} (f g : OriginalRow ℱ μ T J) :
    ∀ᵐ z ∂(predMeasure ℱ μ T), Summable fun j ↦ f j z * g j z := by
  filter_upwards [rowEnergyDensity_summable f, rowEnergyDensity_summable g] with z hf hg
  apply (hf.add hg).of_norm_bounded
  intro j
  rw [Real.norm_eq_abs, abs_mul]
  nlinarith [sq_nonneg (|f j z| - |g j z|), sq_nonneg (f j z), sq_nonneg (g j z),
    sq_abs (f j z), sq_abs (g j z)]

theorem rowCovDensity_polarization {T : ℝ≥0} (f g : OriginalRow ℱ μ T J) :
    rowCovDensity f g =ᵐ[predMeasure ℱ μ T]
      fun z ↦ (rowEnergyDensity (f + g) z - rowEnergyDensity f z - rowEnergyDensity g z) / 2 := by
  have hadd : ∀ᵐ z ∂(predMeasure ℱ μ T), ∀ j, (f + g) j z = f j z + g j z :=
    ae_all_iff.mpr fun j ↦ Lp.coeFn_add (f j) (g j)
  filter_upwards [rowEnergyDensity_summable f, rowEnergyDensity_summable g,
    rowCovDensity_summable f g, hadd] with z hf hg hfg ha
  have he : rowEnergyDensity (f + g) z =
      rowEnergyDensity f z + rowEnergyDensity g z + 2 * rowCovDensity f g z := by
    rw [rowEnergyDensity_eq, rowEnergyDensity_eq, rowEnergyDensity_eq, rowCovDensity]
    calc
      _ = ∑' j, (((f j z) ^ 2 + (g j z) ^ 2) + 2 * (f j z * g j z)) := by
        apply tsum_congr
        intro j
        rw [ha j]
        ring
      _ = _ := by
        rw [(hf.add hg).tsum_add (hfg.mul_left 2), hf.tsum_add hg, tsum_mul_left]
  linarith

theorem rowCovDensity_integrable {T : ℝ≥0} (f g : OriginalRow ℱ μ T J) :
    Integrable (rowCovDensity f g) (predMeasure ℱ μ T) :=
  (((rowEnergyDensity_integrable (f + g)).sub (rowEnergyDensity_integrable f)).sub
    (rowEnergyDensity_integrable g)).div_const 2 |>.congr
      (rowCovDensity_polarization f g).symm

def rowCovPath {T : ℝ≥0} (f g : OriginalRow ℱ μ T J) : ℝ≥0 → Ω → ℝ :=
  driftPath (rowCovDensity f g) T

theorem rowCovPath_adapted {T : ℝ≥0} (f g : OriginalRow ℱ μ T J) :
    StronglyAdapted ℱ (rowCovPath f g) :=
  stronglyAdapted_driftPath (rowCovDensity_measurable f g).stronglyMeasurable T

theorem rowCovPath_continuous [SFinite μ] {T : ℝ≥0} (f g : OriginalRow ℱ μ T J) :
    ∀ᵐ ω ∂μ, Continuous fun t ↦ rowCovPath f g t ω := by
  have hi := integrable_of_integrable_trim ℱ.predictable_le_prod
    (rowCovDensity_integrable f g)
  filter_upwards [hi.prod_left_ae] with ω hω
  exact continuous_driftPath T hω

theorem rowCovPath_polarization [SFinite μ] {T : ℝ≥0} (f g : OriginalRow ℱ μ T J) :
    ∀ᵐ ω ∂μ, ∀ t, rowCovPath f g t ω =
      (rowEnergyPath (f + g) t ω - rowEnergyPath f t ω - rowEnergyPath g t ω) / 2 := by
  have hp : MeasurableSet[ℱ.predictable] {z | rowCovDensity f g z =
      (rowEnergyDensity (f + g) z - rowEnergyDensity f z - rowEnergyDensity g z) / 2} := by
    let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
    exact measurableSet_eq_fun (rowCovDensity_measurable f g)
      (((rowEnergyDensity_measurable (f + g)).sub (rowEnergyDensity_measurable f)).sub
        (rowEnergyDensity_measurable g) |>.div_const 2)
  have hsec := ae_ae_of_ae_predMeasure hp (rowCovDensity_polarization f g)
  have hf := integrable_of_integrable_trim ℱ.predictable_le_prod (rowEnergyDensity_integrable f)
  have hg := integrable_of_integrable_trim ℱ.predictable_le_prod (rowEnergyDensity_integrable g)
  have ha := integrable_of_integrable_trim ℱ.predictable_le_prod
    (rowEnergyDensity_integrable (f + g))
  filter_upwards [hsec, hf.prod_left_ae, hg.prod_left_ae, ha.prod_left_ae]
    with ω hω hfi hgi hai t
  change IntegrableOn (fun s ↦ rowEnergyDensity f (s, ω)) (Ioc 0 T) timeMeasure at hfi
  change IntegrableOn (fun s ↦ rowEnergyDensity g (s, ω)) (Ioc 0 T) timeMeasure at hgi
  change IntegrableOn (fun s ↦ rowEnergyDensity (f + g) (s, ω)) (Ioc 0 T) timeMeasure at hai
  have hsub : Ioc (0 : ℝ≥0) (min t T) ⊆ Ioc 0 T := Ioc_subset_Ioc_right (min_le_right t T)
  have hs := ae_mono (Measure.restrict_mono hsub le_rfl) hω
  have hsubi : IntegrableOn (fun s ↦ rowEnergyDensity (f + g) (s, ω) -
      rowEnergyDensity f (s, ω)) (Ioc 0 (min t T)) timeMeasure :=
    (hai.mono_set hsub).sub (hfi.mono_set hsub)
  change (∫ s in Ioc 0 (min t T), rowCovDensity f g (s, ω) ∂timeMeasure) = _
  rw [integral_congr_ae hs, integral_div,
    integral_sub hsubi (hgi.mono_set hsub),
    integral_sub (hai.mono_set hsub) (hfi.mono_set hsub)]
  rfl

end
end MindFormal.GroupsWorld

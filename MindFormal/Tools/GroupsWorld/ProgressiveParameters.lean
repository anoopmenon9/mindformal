import MindFormal.Tools.PredictableVersion
import MindFormal.Tools.GroupsWorld.HilbertCutoff
set_option linter.style.header false

/-! A bounded progressive receipt has a bounded predictable version
for the equations. Its original pointwise values remain the record input. -/

namespace MindFormal.GroupsWorld
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped NNReal Topology
open Filter
open MathFin.ItoIntegralL2 (timeMeasure)

variable {Ω I : Type*} [mΩ : MeasurableSpace Ω] [Fintype I]
  {ℱ : Filtration ℝ≥0 mΩ}

theorem measurable_progressive_path {u : ℝ≥0 → Ω → I → ℝ}
    (hu : Progressive ℱ u) (ω : Ω) : Measurable fun t ↦ u t ω := by
  have hm : ∀ n : ℕ, Measurable fun t : ℝ≥0 ↦ u (min t n) ω := by
    intro n
    have hc : Measurable (fun t : ℝ≥0 ↦
        (⟨min t n, show min t (n : ℝ≥0) ≤ n from min_le_right _ _⟩ : Iic (n : ℝ≥0))) :=
      (measurable_id.min measurable_const).subtype_mk
    exact (hu n).measurable.comp (hc.prodMk measurable_const)
  apply measurable_of_tendsto_metrizable hm
  apply tendsto_pi_nhds.mpr
  intro t
  have he : ∀ᶠ n : ℕ in atTop, u (min t n) ω = u t ω := by
    obtain ⟨N, hN⟩ := exists_nat_ge t
    filter_upwards [eventually_ge_atTop N] with n hn
    rw [min_eq_left (hN.trans (by exact_mod_cast hn))]
  exact tendsto_const_nhds.congr' (by filter_upwards [he] with n hn using hn.symm)

def boundedPredVersion (U : ℝ≥0) (u : ℝ≥0 → Ω → I → ℝ) (z : ℝ≥0 × Ω) : I → ℝ :=
  clampBox U (predVersion u z)

theorem stronglyMeasurable_boundedPredVersion
    {u : ℝ≥0 → Ω → I → ℝ} (hu : Progressive ℱ u) (U : ℝ≥0)
    (hU : ∀ t ω, ‖u t ω‖ ≤ U) (hum : ∀ ω, Measurable fun t ↦ u t ω) :
    StronglyMeasurable[ℱ.predictable] (boundedPredVersion U u) :=
  (clampBox_lipschitz U).continuous.comp_stronglyMeasurable
    (stronglyMeasurable_predVersion hu hU hum)

omit mΩ in
theorem norm_boundedPredVersion_le (U : ℝ≥0) (u : ℝ≥0 → Ω → I → ℝ)
    (z : ℝ≥0 × Ω) : ‖boundedPredVersion U u z‖ ≤ U :=
  mem_closedBall_zero_iff.mp (clampBox_mem U _)

omit mΩ in
theorem ae_boundedPredVersion_eq {u : ℝ≥0 → Ω → I → ℝ} {U : ℝ≥0}
    (hU : ∀ t ω, ‖u t ω‖ ≤ U) (hum : ∀ ω, Measurable fun t ↦ u t ω) (ω : Ω) :
    ∀ᵐ t ∂timeMeasure, boundedPredVersion U u (t, ω) = u t ω := by
  filter_upwards [ae_predVersion_eq hU hum ω] with t ht
  change clampBox U (predVersion u (t, ω)) = _
  rw [ht]
  exact clampBox_of_mem (mem_closedBall_zero_iff.mpr (hU t ω))

omit mΩ in
theorem boundedPredVersion_congr {u v : ℝ≥0 → Ω → I → ℝ} {ω : Ω} {a t : ℝ≥0}
    (U : ℝ≥0) (h : ∀ s ≤ a, u s ω = v s ω) (ht : t ≤ a) :
    boundedPredVersion U u (t, ω) = boundedPredVersion U v (t, ω) := by
  unfold boundedPredVersion
  rw [predVersion_congr h ht]

omit mΩ in
theorem boundedPredVersion_congr_ae {u v : ℝ≥0 → Ω → I → ℝ} {ω : Ω} {a t : ℝ≥0}
    (U : ℝ≥0) (h : ∀ᵐ s ∂timeMeasure, s ∈ Ioc 0 a → u s ω = v s ω) (ht : t ≤ a) :
    boundedPredVersion U u (t, ω) = boundedPredVersion U v (t, ω) := by
  unfold boundedPredVersion
  rw [predVersion_congr_ae h ht]

theorem progressive_clampBox {u : ℝ≥0 → Ω → I → ℝ} (hu : Progressive ℱ u)
    (U : ℝ≥0) : Progressive ℱ (fun t ω ↦ clampBox U (u t ω)) :=
  fun t ↦ (clampBox_lipschitz U).continuous.comp_stronglyMeasurable (hu t)

end
end MindFormal.GroupsWorld

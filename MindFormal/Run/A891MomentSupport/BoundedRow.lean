import MindFormal.Run.A672Repairs.OriginalL2
import MindFormal.Run.A630NativeMargins.BoundedInnovation

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.A891MomentSupport
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter GroupsWorld ItoFiltration
open CountableScopeRepair OriginalWindows A672Repairs
open scoped NNReal ENNReal BigOperators Topology
open MathFin.ItoIntegralL2 (timeMeasure)

variable {Ω J : Type*} [mΩ : MeasurableSpace Ω] [Fintype J]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  {H : ℝ≥0} {X : ℝ≥0 → Ω → ℝ} {σ : ℝ≥0 × Ω → J → ℝ}

/-- Glue the predictable representatives supplied by covering native
windows. Predictability of the unstopped raw coefficient is not assumed. -/
def coveringLoading (w : ℕ → Window hB H X σ) (j : J) (z : ℝ≥0 × Ω) : ℝ :=
  liminf (fun k ↦ (Window.cumulative w k).row j z) atTop

theorem coveringLoading_measurable (w : ℕ → Window hB H X σ) (j : J) :
    Measurable[ℱ.predictable] (coveringLoading w j) :=
  Measurable.liminf fun k ↦ (Lp.stronglyMeasurable ((Window.cumulative w k).row j)).measurable

theorem coveringLoading_native (w : ℕ → Window hB H X σ)
    (cover : ∀ᵐ ω ∂μ, ∃ k, (w k).time ω = H) :
    ∀ᵐ ω ∂μ, ∀ᵐ t ∂timeMeasure.restrict (Ioc 0 H),
      ∀ j, coveringLoading w j (t,ω) = σ (t,ω) j := by
  filter_upwards [Window.cumulative_exhausts w cover,
    ae_all_iff.mpr fun k ↦ (Window.cumulative w k).row_native]
    with ω ⟨K,hK⟩ hn
  filter_upwards [ae_all_iff.mpr hn, ae_restrict_mem measurableSet_Ioc] with t hn ht j
  apply Tendsto.liminf_eq
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ge_atTop K] with k hk
  rw [hn k j, hK k hk, ite_eq_left ht.2]

/-- A uniform bound on the ORIGINAL finite row constructs its genuine
unstopped L² integral. No mean, desired Itô identity or UI is a premise. -/
def boundedOriginalRow (w : ℕ → Window hB H X σ)
    (cover : ∀ᵐ ω ∂μ, ∃ k, (w k).time ω = H) {G : ℝ}
    (bound : ∀ ω, ∀ t ∈ Ioc 0 H, ∑ j, σ (t,ω) j ^ 2 ≤ G ^ 2) :
    OriginalL2 (ℱ := ℱ) (μ := μ) H σ := by
  let f := coveringLoading w
  have hm (j : J) : Measurable[ℱ.predictable] (f j) := coveringLoading_measurable w j
  have hb : ∀ᵐ z ∂predMeasure ℱ μ H, ∑ j, f j z ^ 2 ≤ G ^ 2 := by
    apply ae_pred_of_time (P := fun z ↦ ∑ j, f j z ^ 2 ≤ G ^ 2)
    · let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
      exact measurableSet_le (Finset.measurable_sum _ fun j _ ↦ (hm j).pow_const 2)
        measurable_const
    · filter_upwards [coveringLoading_native w cover] with ω hn
      filter_upwards [hn, ae_restrict_mem measurableSet_Ioc] with t hn ht
      simpa only [f, hn] using bound ω t ht
  have hlp (j : J) : MemLp (f j) 2 (predMeasure ℱ μ H) := by
    apply MemLp.of_bound (hm j).aestronglyMeasurable |G|
    filter_upwards [hb] with z hz
    rw [Real.norm_eq_abs]
    apply (sq_le_sq₀ (abs_nonneg _) (abs_nonneg _)).mp
    simpa only [sq_abs] using
      (Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j)).trans hz
  let row := rowOfMemLp H f hlp (hasSum_fintype _).summable
  refine ⟨row, ?_⟩
  filter_upwards [coveringLoading_native w cover,
    ae_time_of_pred (ae_all_iff.mpr fun j ↦
      rowOfMemLp_ae H f hlp (hasSum_fintype _).summable j)] with ω hn hr
  filter_upwards [hn,hr] with t hn hr j
  exact (hr j).trans (hn j)

end
end MindFormal.A891MomentSupport

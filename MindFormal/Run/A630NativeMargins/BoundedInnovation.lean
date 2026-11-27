import MindFormal.Run.CountableContinuationRepair.Rows
import MindFormal.Tools.GroupsWorld.StochasticMean
import MindFormal.Tools.A617Settling.LikelihoodLimit

set_option linter.style.header false

namespace MindFormal.A630NativeMargins
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter GroupsWorld ItoFiltration
open CountableScopeRepair OriginalWindows
open scoped NNReal ENNReal BigOperators Topology
attribute [local instance] Classical.propDecidable

variable {Ω J : Type*} [mΩ : MeasurableSpace Ω] [Fintype J]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  {H : ℝ≥0} {X : ℝ≥0 → Ω → ℝ} {loading : ℝ≥0 × Ω → J → ℝ}

/-- The global finite activity-row bound also bounds every installed
stopped predictable representative. It is not an unstopping assumption. -/
theorem window_row_bound (w : Window hB H X loading) {G : ℝ}
    (bound : ∀ ω, ∀ t ∈ Ioc 0 H, ∑ j, loading (t, ω) j ^ 2 ≤ G ^ 2) :
    ∀ᵐ z ∂predMeasure ℱ μ H, ∑ j, w.row j z ^ 2 ≤ G ^ 2 := by
  apply ae_pred_of_time (P := fun z ↦ ∑ j, w.row j z ^ 2 ≤ G ^ 2)
  · let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
    exact measurableSet_le
      (Finset.measurable_sum _ fun j _ ↦ (Lp.stronglyMeasurable (w.row j)).measurable.pow_const 2)
      measurable_const
  · filter_upwards [w.row_native] with ω hn
    filter_upwards [hn, ae_restrict_mem measurableSet_Ioc] with t hn ht
    by_cases hs : t ≤ w.time ω
    · simpa only [hn, ite_eq_left hs] using bound ω t ht
    · simpa only [hn, ite_eq_right hs, zero_pow two_ne_zero, Finset.sum_const_zero]
        using sq_nonneg G

theorem window_terminal_bound (w : Window hB H X loading) {G : ℝ}
    (bound : ∀ ω, ∀ t ∈ Ioc 0 H, ∑ j, loading (t, ω) j ^ 2 ≤ G ^ 2) :
    eLpNorm (rowCont hB H w.row H) 2 μ ≤ ENNReal.ofReal (G ^ 2 * H + 1) := by
  have hnorm : lpNorm (rowCont hB H w.row H) 2 μ = ‖rowSlice hB H H w.row‖ := by
    change (eLpNorm _ _ _).toReal = (eLpNorm _ _ _).toReal
    exact congrArg ENNReal.toReal (eLpNorm_congr_ae (rowCont_version hB H H w.row))
  have hs : ‖rowSlice hB H H w.row‖ ^ 2 ≤ H * G ^ 2 := by
    rw [rowSlice_finite, min_self, itoVecAt_norm_sq]
    simpa only [min_self] using sum_norm_cut_sq_le H H w.row (window_row_bound w bound)
  rw [← ofReal_lpNorm (rowCont_memLp hB H H w.row), hnorm]
  apply ENNReal.ofReal_le_ofReal
  nlinarith [sq_nonneg (‖rowSlice hB H H w.row‖ - 1)]

/-- L2-bounded stopped rows give UI and the true zero mean of their actual
finite-horizon limit. Coverage alone would not justify this passage. -/
theorem bounded_innovation_mean (w : ℕ → Window hB H X loading)
    (cover : ∀ᵐ ω ∂μ, ∃ k, (w k).time ω = H) {G : ℝ}
    (bound : ∀ ω, ∀ t ∈ Ioc 0 H, ∑ j, loading (t, ω) j ^ 2 ≤ G ^ 2) :
    Integrable (X H) μ ∧ (∫ ω, X H ω ∂μ) = 0 ∧
      UniformIntegrable
        (fun k ↦ rowCont hB H (Window.cumulative w k).row H) 1 μ := by
  let v := Window.cumulative w
  let f (k : ℕ) := rowCont hB H (v k).row H
  have hf k : MemLp (f k) 2 μ := rowCont_memLp hB H H (v k).row
  let C : ℝ≥0 := ⟨G ^ 2 * H + 1, by positivity⟩
  have hC k : eLpNorm (f k) 2 μ ≤ C := by
    rw [← ENNReal.ofReal_coe_nnreal (p := C)]
    exact window_terminal_bound (v k) bound
  have ui := A617Settling.uniformIntegrable_of_L2_bound f hf C hC
  have hlim : ∀ᵐ ω ∂μ, Tendsto (fun k ↦ f k ω) atTop (𝓝 (X H ω)) := by
    filter_upwards [Window.cumulative_exhausts w cover,
      ae_all_iff.mpr (fun k ↦ (v k).path_native)] with ω ⟨K, hK⟩ hn
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop K] with k hk
    change X H ω = rowCont hB H (v k).row H ω
    rw [hn k H le_rfl, show (v k).time ω = H from hK k hk, min_self]
  have hi := ui.memLp_of_ae_tendsto hlim
  have hl := tendsto_Lp_finite_of_tendsto_ae (p := 1) le_rfl ENNReal.one_ne_top
    (fun k ↦ (hf k).aestronglyMeasurable) hi ui.1 hlim
  have hm := tendsto_integral_of_L1' (X H)
    (.of_forall fun k ↦ (hf k).integrable (by norm_num)) hl
  have hz k : (∫ ω, f k ω ∂μ) = 0 := rowCont_integral_zero hB H H (v k).row
  simp only [hz] at hm
  exact ⟨memLp_one_iff_integrable.mp hi, tendsto_nhds_unique hm tendsto_const_nhds, ui⟩

end
end MindFormal.A630NativeMargins

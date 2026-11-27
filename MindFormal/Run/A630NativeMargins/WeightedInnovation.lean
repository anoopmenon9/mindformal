import MindFormal.Run.A630NativeMargins.BoundedInnovation
import MindFormal.Tools.ExponentialIntegral

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A630NativeMargins
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter GroupsWorld ItoFiltration
open CountableScopeRepair OriginalWindows
open scoped NNReal ENNReal BigOperators Topology

variable {Ω J : Type*} [mΩ : MeasurableSpace Ω] [Fintype J]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  {H : ℝ≥0} {X : ℝ≥0 → Ω → ℝ} {loading : ℝ≥0 × Ω → J → ℝ}

def dampedInnovation (ν : ℝ) (H : ℝ≥0) (X : ℝ≥0 → Ω → ℝ) (ω : Ω) : ℝ :=
  X H ω - ν * ∫ s in (0 : ℝ)..H, Real.exp (-ν * (H-s)) * X s.toNNReal ω

/-- The deterministic exponential kernel is centered on the actual
innovation. The global row bound supplies uniform L2 bounds for the
weighted stopped rows; UI and unstopping are conclusions of this proof. -/
theorem bounded_damped_innovation_mean (w : ℕ → Window hB H X loading)
    (cover : ∀ᵐ ω ∂μ, ∃ k, (w k).time ω = H) {G ν : ℝ} (hν : 0 < ν)
    (bound : ∀ ω, ∀ t ∈ Ioc 0 H, ∑ j, loading (t, ω) j ^ 2 ≤ G ^ 2) :
    Integrable (dampedInnovation ν H X) μ ∧
      (∫ ω, dampedInnovation ν H X ω ∂μ) = 0 := by
  let v := Window.cumulative w
  let L : Lp ℝ 2 (predMeasure ℱ μ H) →L[ℝ] Lp ℝ 2 (predMeasure ℱ μ H) :=
    mulWeightOn H (fun s (_ : Ω) ↦ expWeight ν H s)
    (expWeight_predictable ν H) (expWeight_bound hν.le H)
  let g (k : ℕ) : OriginalRow ℱ μ H J := mapRow H L (v k).row
  let f (k : ℕ) := rowCont hB H (g k) H
  have hf k : MemLp (f k) 2 μ := rowCont_memLp hB H H (g k)
  let C : ℝ≥0 := ⟨max (G ^ 2 * ((1 - Real.exp (-2 * ν * H)) / (2 * ν)) + 1) 0,
    le_max_right _ _⟩
  have hC k : eLpNorm (f k) 2 μ ≤ C := by
    have hnorm : lpNorm (f k) 2 μ = ‖rowSlice hB H H (g k)‖ := by
      change (eLpNorm _ _ _).toReal = (eLpNorm _ _ _).toReal
      exact congrArg ENNReal.toReal (eLpNorm_congr_ae (rowCont_version hB H H (g k)))
    have hs : ‖rowSlice hB H H (g k)‖ ^ 2 ≤
        G ^ 2 * ((1 - Real.exp (-2 * ν * H)) / (2 * ν)) := by
      rw [rowSlice_finite, min_self, itoVecAt_norm_sq]
      apply le_trans (Finset.sum_le_sum (fun j _ ↦ ?_))
        (sum_norm_expWeight_sq_le hν H (v k).row (window_row_bound (v k) bound))
      apply sq_le_sq₀ (norm_nonneg _) (norm_nonneg _) |>.mpr
      exact norm_Lp_toLp_restrict_le (cutSet H) (g k j)
    rw [← ENNReal.ofReal_coe_nnreal (p := C), ← ofReal_lpNorm (hf k), hnorm]
    apply ENNReal.ofReal_le_ofReal
    exact (show ‖rowSlice hB H H (g k)‖ ≤
      G ^ 2 * ((1 - Real.exp (-2 * ν * H)) / (2 * ν)) + 1 by
        nlinarith [sq_nonneg (‖rowSlice hB H H (g k)‖ - 1)]).trans (le_max_left _ _)
  have ui := A617Settling.uniformIntegrable_of_L2_bound f hf C hC
  have hp k := itoVecCont_mulWeightOn_parts_of_hasDerivAt hB H
    (fun s (_ : Ω) ↦ expWeight ν H s) (fun s (_ : Ω) ↦ ν * expWeight ν H s)
    (expWeight_predictable ν H) (expWeight_bound hν.le H)
    (.of_forall fun _ ↦ by unfold expWeight; fun_prop)
    (.of_forall fun _ s _ ↦ expWeight_derivative ν H s) (v k).row
  have hlim : ∀ᵐ ω ∂μ, Tendsto (fun k ↦ f k ω) atTop
      (𝓝 (dampedInnovation ν H X ω)) := by
    filter_upwards [Window.cumulative_exhausts w cover,
      ae_all_iff.mpr (fun k ↦ (v k).path_native), ae_all_iff.mpr hp,
      ae_all_iff.mpr (fun k ↦ rowCont_finite hB H (v k).row),
      ae_all_iff.mpr (fun k ↦ rowCont_finite hB H (g k))]
      with ω ⟨K, hK⟩ hn hp hu hg
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop K] with k hk
    have hx (t : ℝ≥0) (ht : t ≤ H) :
        itoVecCont B H (v k).row t ω = X t ω := by
      rw [← hu k t, hn k t ht, hK k hk, min_eq_left ht]
    change dampedInnovation ν H X ω = rowCont hB H (g k) H ω
    rw [hg k H]
    change _ = itoVecCont B H (fun j ↦ L ((v k).row j)) H ω
    rw [hp k, hx H le_rfl]
    simp only [expWeight, sub_self, mul_zero, Real.exp_zero, one_mul]
    unfold dampedInnovation
    rw [← intervalIntegral.integral_const_mul]
    congr 1
    apply intervalIntegral.integral_congr
    intro s hs
    rw [uIcc_of_le H.coe_nonneg] at hs
    have hsh : s.toNNReal ≤ H := by
      exact_mod_cast (show (s.toNNReal : ℝ) ≤ H by rw [Real.coe_toNNReal _ hs.1]; exact hs.2)
    dsimp only
    rw [hx s.toNNReal hsh]
    ring
  have hi := ui.memLp_of_ae_tendsto hlim
  have hl := tendsto_Lp_finite_of_tendsto_ae (p := 1) le_rfl ENNReal.one_ne_top
    (fun k ↦ (hf k).aestronglyMeasurable) hi ui.1 hlim
  have hm := tendsto_integral_of_L1' (dampedInnovation ν H X)
    (.of_forall fun k ↦ (hf k).integrable (by norm_num)) hl
  have hz k : (∫ ω, f k ω ∂μ) = 0 := rowCont_integral_zero hB H H (g k)
  simp only [hz] at hm
  exact ⟨memLp_one_iff_integrable.mp hi, tendsto_nhds_unique hm tendsto_const_nhds⟩

end
end MindFormal.A630NativeMargins

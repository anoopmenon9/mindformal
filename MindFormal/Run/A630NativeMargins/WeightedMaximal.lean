import MindFormal.Run.A630NativeMargins.InnovationMaximal
import MindFormal.Run.A630NativeMargins.WeightedInnovation
import MindFormal.Tools.ItoPartsStopped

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

def discountedPrimitive (ν : ℝ) (H : ℝ≥0) (X : ℝ≥0 → Ω → ℝ)
    (t : ℝ≥0) (ω : Ω) : ℝ :=
  expWeight ν H t * X t ω - ν * ∫ s in (0 : ℝ)..(t : ℝ),
    Real.exp (-ν * ((H : ℝ)-s)) * X s.toNNReal ω

def weightedRow {ν : ℝ} (hν : 0 < ν) (w : Window hB H X loading) :
    OriginalRow ℱ μ H J :=
  mapRow H (mulWeightOn H (fun s (_ : Ω) ↦ expWeight ν H s)
    (expWeight_predictable ν H) (expWeight_bound hν.le H)) w.row

omit [Fintype J] in
theorem weighted_rows_eventually_native [Finite J] (w : ℕ → Window hB H X loading)
    (cover : ∀ᵐ ω ∂μ, ∃ k, (w k).time ω = H) {ν : ℝ} (hν : 0 < ν) :
    ∀ᵐ ω ∂μ, ∃ K, ∀ k ≥ K, ∀ t ≤ H,
      rowCont hB H (weightedRow hν (Window.cumulative w k)) t ω =
        discountedPrimitive ν H X t ω := by
  let := Fintype.ofFinite J
  let v := Window.cumulative w
  have hp k := itoVecCont_mulWeightOn_parts_all hB H
    (fun s (_ : Ω) ↦ expWeight ν H s) (fun s (_ : Ω) ↦ ν * expWeight ν H s)
    (expWeight_predictable ν H) (expWeight_bound hν.le H)
    (.of_forall fun _ ↦ by unfold expWeight; fun_prop)
    (.of_forall fun _ s _ ↦ expWeight_derivative ν H s) (v k).row
  filter_upwards [Window.cumulative_exhausts w cover,
    ae_all_iff.mpr (fun k ↦ (v k).path_native), ae_all_iff.mpr hp,
    ae_all_iff.mpr (fun k ↦ rowCont_finite hB H (v k).row),
    ae_all_iff.mpr (fun k ↦ rowCont_finite hB H (weightedRow hν (v k)))]
    with ω ⟨K,hK⟩ hn hp hu hg
  refine ⟨K, fun k hk t ht ↦ ?_⟩
  have hx (s : ℝ≥0) (hs : s ≤ H) : itoVecCont B H (v k).row s ω = X s ω := by
    rw [← hu k s, hn k s hs, hK k hk, min_eq_left hs]
  rw [hg k t]
  change itoVecCont B H (fun j ↦ mulWeightOn H _ _ _ ((v k).row j)) t ω = _
  rw [hp k t ht, hx t ht]
  unfold discountedPrimitive
  rw [← intervalIntegral.integral_const_mul]
  congr 1
  apply intervalIntegral.integral_congr
  intro s hs
  rw [uIcc_of_le t.coe_nonneg] at hs
  have hsH : s.toNNReal ≤ H := by
    exact_mod_cast (show (s.toNNReal : ℝ) ≤ H by
      rw [Real.coe_toNNReal _ hs.1]; exact hs.2.trans ht)
  dsimp only
  rw [hx s.toNNReal hsH]
  unfold expWeight
  ring

/-- The exact exponential-kernel energy, followed by Doob and Fatou.
The same original rows are used before and after removing the stops. -/
theorem discounted_maximal_second_moment (w : ℕ → Window hB H X loading)
    (cover : ∀ᵐ ω ∂μ, ∃ k, (w k).time ω = H) {G ν : ℝ} (hν : 0 < ν)
    (bound : ∀ ω, ∀ t ∈ Ioc 0 H, ∑ j, loading (t, ω) j ^ 2 ≤ G ^ 2) :
    (∫⁻ ω, (⨆ t ≤ H, ‖discountedPrimitive ν H X t ω‖ₑ) ^ 2 ∂μ) ≤
      4 * ENNReal.ofReal (G ^ 2 * ((1-Real.exp (-2*ν*H))/(2*ν))) := by
  let v := Window.cumulative w
  let g k := weightedRow hν (v k)
  let f k := rowCont hB H (g k)
  have hb k : (∫⁻ ω, (⨆ t ≤ H, ‖f k t ω‖ₑ)^2 ∂μ) ≤
      4 * ENNReal.ofReal (G ^ 2 * ((1-Real.exp (-2*ν*H))/(2*ν))) := by
    have he := lintegral_enorm_sq_of_ae_Lp _ (rowCont_version hB H H (g k))
    have hn : ‖rowSlice hB H H (g k)‖^2 ≤
        G ^ 2 * ((1-Real.exp (-2*ν*H))/(2*ν)) := by
      rw [rowSlice_finite, min_self, itoVecAt_norm_sq]
      apply le_trans (Finset.sum_le_sum (fun j _ ↦ ?_))
        (sum_norm_expWeight_sq_le hν H (v k).row (window_row_bound (v k) bound))
      apply sq_le_sq₀ (norm_nonneg _) (norm_nonneg _) |>.mpr
      exact norm_Lp_toLp_restrict_le (cutSet H) (g k j)
    apply (martingale_sup_sq (rowCont_martingale hB H (g k))
      (rowCont_continuous hB H (g k)) H).trans
    rw [he]
    gcongr
  have hm k : AEMeasurable (fun ω ↦ (⨆ t ≤ H, ‖f k t ω‖ₑ)^2) μ :=
    (aemeasurable_iSup_le (fun t ↦
      ((rowCont_adapted hB H (g k) t).mono (ℱ.le t)).measurable.enorm)
      (rowCont_continuous hB H (g k)) H).pow_const 2
  calc
    _ = ∫⁻ ω, liminf (fun k : ℕ ↦ (⨆ t ≤ H, ‖f k t ω‖ₑ)^2) atTop ∂μ := by
      apply lintegral_congr_ae
      filter_upwards [weighted_rows_eventually_native w cover hν] with ω ⟨K,hK⟩
      apply (Tendsto.liminf_eq _).symm
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_ge_atTop K] with k hk
      congr 1
      apply iSup_congr
      intro t
      apply iSup_congr
      intro ht
      rw [show f k t ω = discountedPrimitive ν H X t ω from hK k hk t ht]
    _ ≤ liminf (fun k : ℕ ↦ ∫⁻ ω, (⨆ t ≤ H, ‖f k t ω‖ₑ)^2 ∂μ) atTop :=
      lintegral_liminf_le' hm
    _ ≤ _ := liminf_le_of_frequently_le' (.of_forall hb)

/-- Square-integrability and the sharp energy estimate for the unstopped
weighted maximum are derived from the preceding stopped-row proof. -/
theorem discounted_excursion_memLp (w : ℕ → Window hB H X loading)
    (cover : ∀ᵐ ω ∂μ, ∃ k, (w k).time ω = H) {G ν : ℝ} (hν : 0 < ν)
    (bound : ∀ ω, ∀ t ∈ Ioc 0 H, ∑ j, loading (t, ω) j ^ 2 ≤ G ^ 2) :
    let S := innovationSup H (discountedPrimitive ν H X)
    MemLp S 2 μ ∧ (∀ᵐ ω ∂μ, ∀ t ≤ H, |discountedPrimitive ν H X t ω| ≤ S ω) ∧
      (∫ ω, S ω ^ 2 ∂μ) ≤ 4 * (G^2*((1-Real.exp (-2*ν*H))/(2*ν))) := by
  intro S
  let v := Window.cumulative w
  let g k := weightedRow hν (v k)
  let f k := rowCont hB H (g k)
  let Y (ω : Ω) : ℝ≥0∞ := ⨆ t ≤ H, ‖discountedPrimitive ν H X t ω‖ₑ
  have hm k : AEMeasurable (fun ω ↦ ⨆ t ≤ H, ‖f k t ω‖ₑ) μ :=
    aemeasurable_iSup_le (fun t ↦
      ((rowCont_adapted hB H (g k) t).mono (ℱ.le t)).measurable.enorm)
      (rowCont_continuous hB H (g k)) H
  have he : ∀ᵐ ω ∂μ, Y ω = liminf
      (fun k : ℕ ↦ ⨆ t ≤ H, ‖f k t ω‖ₑ) atTop := by
    filter_upwards [weighted_rows_eventually_native w cover hν] with ω ⟨K,hK⟩
    apply (Tendsto.liminf_eq _).symm
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop K] with k hk
    apply iSup_congr
    intro t
    apply iSup_congr
    intro ht
    rw [show f k t ω = discountedPrimitive ν H X t ω from hK k hk t ht]
  have hY : AEMeasurable Y μ := (AEMeasurable.liminf hm).congr
    (he.mono fun _ h ↦ h.symm)
  have hmax := discounted_maximal_second_moment w cover hν bound
  have hfin : (∫⁻ ω, Y ω^2 ∂μ) ≠ ∞ := (hmax.trans_lt (by finiteness)).ne
  have hsq := integrable_toReal_of_lintegral_ne_top (hY.pow_const 2) hfin
  have hreal : AEStronglyMeasurable S μ := hY.ennreal_toReal.aestronglyMeasurable
  refine ⟨(memLp_two_iff_integrable_sq hreal).mpr ?_, ?_, ?_⟩
  · simpa only [ENNReal.toReal_pow, Y, innovationSup, S] using hsq
  · filter_upwards [ae_lt_top' (hY.pow_const 2) hfin] with ω hω t ht
    have hne : Y ω ≠ ∞ := by
      intro heq
      simp only [heq, ENNReal.top_pow two_ne_zero, lt_self_iff_false] at hω
    have hh := ENNReal.toReal_mono hne
      (le_iSup₂ (f := fun t (_ : t ≤ H) ↦ ‖discountedPrimitive ν H X t ω‖ₑ) t ht)
    simpa only [enorm, ENNReal.coe_toReal, coe_nnnorm, Real.norm_eq_abs, Y,
      innovationSup, S] using hh
  · have hR : 0 ≤ G^2*((1-Real.exp (-2*ν*H))/(2*ν)) := by
      apply mul_nonneg (sq_nonneg G)
      apply div_nonneg _ (by positivity)
      exact sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith [H.coe_nonneg]))
    have hh := ENNReal.toReal_mono (show
      4 * ENNReal.ofReal (G^2*((1-Real.exp (-2*ν*H))/(2*ν))) ≠ ∞ by finiteness) hmax
    rw [← integral_toReal (hY.pow_const 2) (ae_lt_top' (hY.pow_const 2) hfin)] at hh
    simpa only [ENNReal.toReal_pow, ENNReal.toReal_mul, ENNReal.toReal_ofNat,
      ENNReal.toReal_ofReal hR, Y, innovationSup, S] using hh

end
end MindFormal.A630NativeMargins

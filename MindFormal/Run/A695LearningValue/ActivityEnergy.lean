import MindFormal.Run.A695LearningValue.Innovation
import MindFormal.Run.A630NativeMargins.WeightedMaximal
import MindFormal.Run.A630NativeMargins.WeightedFirstMoment

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A695LearningValue
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter GroupsWorld ItoFiltration
open CountableScopeRepair OriginalWindows A630NativeMargins
open scoped NNReal ENNReal BigOperators Topology

variable {Ω J : Type*} [mΩ : MeasurableSpace Ω] [Fintype J]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  {H : ℝ≥0} {X : ℝ≥0 → Ω → ℝ} {σ : ℝ≥0 × Ω → J → ℝ}

/-- The endpoint energy has no Doob factor. Fatou removes only the
localization stops; every weighted integral keeps the original rows. -/
theorem damped_innovation_energy (w : ℕ → Window hB H X σ)
    (cover : ∀ᵐ ω ∂μ, ∃ k, (w k).time ω = H) {G ν : ℝ} (hν : 0 < ν)
    (bound : ∀ ω, ∀ t ∈ Ioc 0 H, ∑ j, σ (t, ω) j ^ 2 ≤ G ^ 2) :
    MemLp (dampedInnovation ν H X) 2 μ ∧
      (∫ ω, dampedInnovation ν H X ω ^ 2 ∂μ) ≤
        G ^ 2 * ((1 - Real.exp (-2 * ν * H)) / (2 * ν)) := by
  let v := Window.cumulative w
  let g k := weightedRow hν (v k)
  let f k := rowCont hB H (g k) H
  let Z := dampedInnovation ν H X
  let Q := G ^ 2 * ((1 - Real.exp (-2 * ν * H)) / (2 * ν))
  have hQ : 0 ≤ Q := by
    apply mul_nonneg (sq_nonneg G)
    apply div_nonneg _ (by positivity)
    exact sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith [H.coe_nonneg]))
  have hb k : (∫⁻ ω, ‖f k ω‖ₑ ^ 2 ∂μ) ≤ ENNReal.ofReal Q := by
    rw [lintegral_enorm_sq_of_ae_Lp _ (rowCont_version hB H H (g k))]
    apply ENNReal.ofReal_le_ofReal
    rw [rowSlice_finite, min_self, itoVecAt_norm_sq]
    apply le_trans (Finset.sum_le_sum (fun j _ ↦ ?_))
      (sum_norm_expWeight_sq_le hν H (v k).row (window_row_bound (v k) bound))
    apply sq_le_sq₀ (norm_nonneg _) (norm_nonneg _) |>.mpr
    exact norm_Lp_toLp_restrict_le (cutSet H) (g k j)
  have he : ∀ᵐ ω ∂μ, ∃ K, ∀ k ≥ K, f k ω = Z ω := by
    filter_upwards [weighted_rows_eventually_native w cover hν] with ω ⟨K,hK⟩
    refine ⟨K, fun k hk ↦ ?_⟩
    have hh := hK k hk H le_rfl
    simpa only [f, Z, discountedPrimitive, dampedInnovation, expWeight,
      sub_self, mul_zero, Real.exp_zero, one_mul] using hh
  have hm k : AEMeasurable (fun ω ↦ ‖f k ω‖ₑ ^ 2) μ :=
    ((((rowCont_adapted hB H (g k) H).mono (ℱ.le H)).measurable.enorm).pow_const 2).aemeasurable
  have henergy : (∫⁻ ω, ‖Z ω‖ₑ ^ 2 ∂μ) ≤ ENNReal.ofReal Q := by
    calc
      _ = ∫⁻ ω, liminf (fun k : ℕ ↦ ‖f k ω‖ₑ ^ 2) atTop ∂μ := by
        apply lintegral_congr_ae
        filter_upwards [he] with ω ⟨K,hK⟩
        apply (Tendsto.liminf_eq _).symm
        apply tendsto_const_nhds.congr'
        filter_upwards [eventually_ge_atTop K] with k hk
        rw [hK k hk]
      _ ≤ liminf (fun k : ℕ ↦ ∫⁻ ω, ‖f k ω‖ₑ ^ 2 ∂μ) atTop :=
        lintegral_liminf_le' hm
      _ ≤ _ := liminf_le_of_frequently_le' (.of_forall hb)
  have hz := (bounded_damped_innovation_mean w cover hν bound).1.aestronglyMeasurable
  have hL2 : MemLp Z 2 μ := by
    apply (eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top (by norm_num)
      (by norm_num) hz).mpr
    simpa only [ENNReal.toReal_ofNat, ENNReal.rpow_two] using
      henergy.trans_lt ENNReal.ofReal_lt_top
  refine ⟨hL2, ?_⟩
  rw [lintegral_enorm_sq hL2] at henergy
  exact (ENNReal.ofReal_le_ofReal_iff hQ).mp henergy

theorem damped_innovation_energy_ae (w : ℕ → Window hB H X σ)
    (cover : ∀ᵐ ω ∂μ, ∃ k, (w k).time ω = H) {G ν : ℝ} (hν : 0 < ν)
    (bound : ∀ᵐ ω ∂μ, ∀ t ∈ Ioc 0 H, ∑ j, σ (t, ω) j ^ 2 ≤ G ^ 2) :
    MemLp (dampedInnovation ν H X) 2 μ ∧
      (∫ ω, dampedInnovation ν H X ω ^ 2 ∂μ) ≤
        G ^ 2 * ((1 - Real.exp (-2 * ν * H)) / (2 * ν)) :=
  damped_innovation_energy (fun k ↦ boundedWindow G (w k) bound) cover hν
    (fun ω t _ ↦ boundedLoading_bound G σ (t, ω))

/-- Cauchy--Schwarz in probability gives the coarser absolute-noise
allowance, using the exact endpoint energy rather than a maximal bound. -/
theorem damped_innovation_abs_mean (w : ℕ → Window hB H X σ)
    (cover : ∀ᵐ ω ∂μ, ∃ k, (w k).time ω = H) {G ν : ℝ}
    (hν : 0 < ν) (hG : 0 ≤ G)
    (bound : ∀ᵐ ω ∂μ, ∀ t ∈ Ioc 0 H, ∑ j, σ (t, ω) j ^ 2 ≤ G ^ 2) :
    (∫ ω, |dampedInnovation ν H X ω| ∂μ) ≤ ReflectedOU.chi ν G H := by
  obtain ⟨hm,h2⟩ := damped_innovation_energy_ae w cover hν bound
  have hv := variance_nonneg (fun ω ↦ |dampedInnovation ν H X ω|) μ
  have ha : MemLp (fun ω ↦ |dampedInnovation ν H X ω|) 2 μ := by
    simpa only [Real.norm_eq_abs] using hm.norm
  rw [variance_eq_sub ha] at hv
  simp only [Pi.pow_apply, sq_abs] at hv
  have hc := ReflectedOU.chi_sq (G := G) hν H.coe_nonneg
  rw [← mul_div_assoc, ← hc] at h2
  have hc0 : 0 ≤ ReflectedOU.chi ν G H := mul_nonneg hG (Real.sqrt_nonneg _)
  nlinarith

end
end MindFormal.A695LearningValue

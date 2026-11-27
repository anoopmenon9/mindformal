import MindFormal.Run.A630NativeMargins.BoundedInnovation
import MindFormal.Tools.GroupsWorld.RowCutMaximal

set_option linter.style.header false

namespace MindFormal.A630NativeMargins
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter GroupsWorld ItoFiltration
open CountableScopeRepair OriginalWindows
open scoped NNReal ENNReal BigOperators Topology

variable {Ω J : Type*} [mΩ : MeasurableSpace Ω] [Fintype J]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  {H : ℝ≥0} {X : ℝ≥0 → Ω → ℝ} {loading : ℝ≥0 × Ω → J → ℝ}

/-- The maximal second moment is derived before taking any floor
expectation. Coverage transfers the stopped Doob estimate by Fatou. -/
theorem bounded_innovation_maximal (w : ℕ → Window hB H X loading)
    (cover : ∀ᵐ ω ∂μ, ∃ k, (w k).time ω = H) {G : ℝ}
    (bound : ∀ ω, ∀ t ∈ Ioc 0 H, ∑ j, loading (t, ω) j ^ 2 ≤ G ^ 2) :
    (∫⁻ ω, (⨆ t ≤ H, ‖X t ω‖ₑ) ^ 2 ∂μ) ≤
      4 * ENNReal.ofReal ((H : ℝ) * G ^ 2) := by
  let v := Window.cumulative w
  let f k := rowCont hB H (v k).row
  have hb k : (∫⁻ ω, (⨆ t ≤ H, ‖f k t ω‖ₑ) ^ 2 ∂μ) ≤
      4 * ENNReal.ofReal ((H : ℝ) * G ^ 2) := by
    have he := lintegral_enorm_sq_of_ae_Lp _ (rowCont_version hB H H (v k).row)
    have hn : ‖rowSlice hB H H (v k).row‖ ^ 2 ≤ H * G ^ 2 := by
      rw [rowSlice_finite, min_self, itoVecAt_norm_sq]
      simpa only [min_self] using sum_norm_cut_sq_le H H (v k).row
        (window_row_bound (v k) bound)
    apply (martingale_sup_sq (rowCont_martingale hB H (v k).row)
      (rowCont_continuous hB H (v k).row) H).trans
    rw [he]
    gcongr
  have hm k : AEMeasurable (fun ω ↦ (⨆ t ≤ H, ‖f k t ω‖ₑ) ^ 2) μ :=
    (aemeasurable_iSup_le (fun t ↦
      ((rowCont_adapted hB H (v k).row t).mono (ℱ.le t)).measurable.enorm)
      (rowCont_continuous hB H (v k).row) H).pow_const 2
  calc
    _ = ∫⁻ ω, liminf (fun k : ℕ ↦ (⨆ t ≤ H, ‖f k t ω‖ₑ) ^ 2) atTop ∂μ := by
      apply lintegral_congr_ae
      filter_upwards [Window.cumulative_exhausts w cover,
        ae_all_iff.mpr (fun k ↦ (v k).path_native)] with ω ⟨K, hK⟩ hn
      apply (Tendsto.liminf_eq _).symm
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_ge_atTop K] with k hk
      congr 1
      apply iSup_congr
      intro t
      apply iSup_congr
      intro ht
      rw [show f k t ω = X t ω by
        exact (hn k t ht).trans (by rw [hK k hk, min_eq_left ht])]
    _ ≤ liminf (fun k : ℕ ↦ ∫⁻ ω, (⨆ t ≤ H, ‖f k t ω‖ₑ) ^ 2 ∂μ) atTop :=
      lintegral_liminf_le' hm
    _ ≤ _ := liminf_le_of_frequently_le' (.of_forall hb)

def innovationSup (H : ℝ≥0) (X : ℝ≥0 → Ω → ℝ) (ω : Ω) : ℝ :=
  (⨆ t ≤ H, ‖X t ω‖ₑ).toReal

/-- The square-integrable maximal excursion is obtained from the stopped
paths, rather than imposed as an unstopping or UI assumption. -/
theorem bounded_innovation_sup_memLp (w : ℕ → Window hB H X loading)
    (cover : ∀ᵐ ω ∂μ, ∃ k, (w k).time ω = H) {G : ℝ}
    (bound : ∀ ω, ∀ t ∈ Ioc 0 H, ∑ j, loading (t, ω) j ^ 2 ≤ G ^ 2) :
    MemLp (innovationSup H X) 2 μ ∧
      ∀ᵐ ω ∂μ, ∀ t ≤ H, |X t ω| ≤ innovationSup H X ω := by
  let v := Window.cumulative w
  let f k := rowCont hB H (v k).row
  let S (ω : Ω) : ℝ≥0∞ := ⨆ t ≤ H, ‖X t ω‖ₑ
  have hm k : AEMeasurable (fun ω ↦ ⨆ t ≤ H, ‖f k t ω‖ₑ) μ :=
    aemeasurable_iSup_le (fun t ↦
      ((rowCont_adapted hB H (v k).row t).mono (ℱ.le t)).measurable.enorm)
      (rowCont_continuous hB H (v k).row) H
  have he : ∀ᵐ ω ∂μ, S ω = liminf
      (fun k : ℕ ↦ ⨆ t ≤ H, ‖f k t ω‖ₑ) atTop := by
    filter_upwards [Window.cumulative_exhausts w cover,
      ae_all_iff.mpr (fun k ↦ (v k).path_native)] with ω ⟨K,hK⟩ hn
    apply (Tendsto.liminf_eq _).symm
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop K] with k hk
    apply iSup_congr
    intro t
    apply iSup_congr
    intro ht
    rw [show f k t ω = X t ω by
      exact (hn k t ht).trans (by rw [hK k hk, min_eq_left ht])]
  have hS : AEMeasurable S μ := (AEMeasurable.liminf hm).congr
    (he.mono fun _ h ↦ h.symm)
  have hfin : (∫⁻ ω, S ω ^ 2 ∂μ) ≠ ∞ :=
    (bounded_innovation_maximal w cover bound |>.trans_lt (by finiteness)).ne
  have hsq := integrable_toReal_of_lintegral_ne_top (hS.pow_const 2) hfin
  have hreal : AEStronglyMeasurable (innovationSup H X) μ :=
    hS.ennreal_toReal.aestronglyMeasurable
  refine ⟨(memLp_two_iff_integrable_sq hreal).mpr ?_, ?_⟩
  · simpa only [ENNReal.toReal_pow, S, innovationSup] using hsq
  · filter_upwards [ae_lt_top' (hS.pow_const 2) hfin] with ω hω t ht
    have hne : S ω ≠ ∞ := by
      intro heq
      simp only [heq, ENNReal.top_pow two_ne_zero, lt_self_iff_false] at hω
    have hh := ENNReal.toReal_mono hne
      (le_iSup₂ (f := fun t (_ : t ≤ H) ↦ ‖X t ω‖ₑ) t ht)
    simpa only [enorm, ENNReal.coe_toReal, coe_nnnorm, Real.norm_eq_abs, S,
      innovationSup] using hh

end
end MindFormal.A630NativeMargins

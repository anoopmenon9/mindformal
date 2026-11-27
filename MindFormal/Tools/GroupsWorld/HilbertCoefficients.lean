import MindFormal.Tools.GroupsWorld.HilbertPredictable
set_option linter.style.header false
set_option maxSynthPendingDepth 5

/-! Globally cut-off reflected coefficients with full Hilbert–Schmidt
Lipschitz and growth estimates. The source bank remains countable. -/

namespace MindFormal.GroupsWorld
noncomputable section
open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Topology
open ItoFiltration

variable {Ω I J : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
  {ℱ : Filtration ℝ≥0 mΩ}

structure HSLipschitzCoeff (ℱ : Filtration ℝ≥0 mΩ) (I J : Type*) [Fintype I] where
  drift : ℝ≥0 × Ω → (I → ℝ) → I → ℝ
  amp : ℝ≥0 × Ω → (I → ℝ) → HilbertLoading I J
  drift_meas : ∀ x, StronglyMeasurable[ℱ.predictable] fun z ↦ drift z x
  amp_meas : ∀ x, StronglyMeasurable[ℱ.predictable] fun z ↦ amp z x
  L : ℝ≥0
  drift_lip : ∀ z, LipschitzWith L (drift z)
  amp_lip : ∀ z, LipschitzWith L (amp z)
  K : ℝ
  drift_zero : ∀ z, ‖drift z 0‖ ≤ K
  amp_zero : ∀ z, ‖amp z 0‖ ≤ K

namespace HSLipschitzCoeff
variable [Fintype I] (c : HSLipschitzCoeff ℱ I J)

theorem drift_le (z : ℝ≥0 × Ω) (x : I → ℝ) : ‖c.drift z x‖ ≤ c.K + c.L * ‖x‖ := by
  have h := (c.drift_lip z).dist_le_mul x 0
  rw [dist_eq_norm, dist_eq_norm, sub_zero] at h
  linarith [norm_sub_norm_le (c.drift z x) (c.drift z 0), c.drift_zero z]

theorem amp_le (z : ℝ≥0 × Ω) (x : I → ℝ) : ‖c.amp z x‖ ≤ c.K + c.L * ‖x‖ := by
  have h := (c.amp_lip z).dist_le_mul x 0
  rw [dist_eq_norm, dist_eq_norm, sub_zero] at h
  linarith [norm_sub_norm_le (c.amp z x) (c.amp z 0), c.amp_zero z]

theorem stronglyMeasurable_drift {X : ℝ≥0 × Ω → I → ℝ}
    (hX : Measurable[ℱ.predictable] X) :
    StronglyMeasurable[ℱ.predictable] fun z ↦ c.drift z (X z) :=
  stronglyMeasurable_coeff_comp c.drift_meas (fun z ↦ (c.drift_lip z).continuous) hX

theorem stronglyMeasurable_amp {X : ℝ≥0 × Ω → I → ℝ}
    (hX : Measurable[ℱ.predictable] X) :
    StronglyMeasurable[ℱ.predictable] fun z ↦ c.amp z (X z) :=
  stronglyMeasurable_coeff_comp c.amp_meas (fun z ↦ (c.amp_lip z).continuous) hX

variable {T : ℝ≥0}

theorem memLp_drift [IsFiniteMeasure μ] (X : Lp (I → ℝ) 2 (predMeasure ℱ μ T)) :
    MemLp (fun z ↦ c.drift z (X z)) 2 (predMeasure ℱ μ T) := by
  refine MemLp.of_le (g := fun z ↦ c.K + c.L * ‖X z‖)
    ((memLp_const c.K).add ((Lp.memLp X).norm.const_mul (c.L : ℝ)))
    (c.stronglyMeasurable_drift (Lp.stronglyMeasurable X).measurable).aestronglyMeasurable
    (.of_forall fun z ↦ ?_)
  rw [Real.norm_eq_abs]
  exact (c.drift_le z (X z)).trans (le_abs_self _)

theorem memLp_amp [IsFiniteMeasure μ] (X : Lp (I → ℝ) 2 (predMeasure ℱ μ T)) :
    MemLp (fun z ↦ c.amp z (X z)) 2 (predMeasure ℱ μ T) := by
  refine MemLp.of_le (g := fun z ↦ c.K + c.L * ‖X z‖)
    ((memLp_const c.K).add ((Lp.memLp X).norm.const_mul (c.L : ℝ)))
    (c.stronglyMeasurable_amp (Lp.stronglyMeasurable X).measurable).aestronglyMeasurable
    (.of_forall fun z ↦ ?_)
  rw [Real.norm_eq_abs]
  exact (c.amp_le z (X z)).trans (le_abs_self _)

def ampRows [Countable J] [IsFiniteMeasure μ] (X : Lp (I → ℝ) 2 (predMeasure ℱ μ T)) :
    I → OriginalRow ℱ μ T J :=
  hilbertLoading_rows (fun z ↦ c.amp z (X z))
    (c.stronglyMeasurable_amp (Lp.stronglyMeasurable X).measurable) (c.memLp_amp X)

theorem coeFn_ampRows [Countable J] [IsFiniteMeasure μ]
    (X : Lp (I → ℝ) 2 (predMeasure ℱ μ T)) :
    ∀ᵐ z ∂(predMeasure ℱ μ T), ∀ i j, c.ampRows X i j z = c.amp z (X z) i j :=
  hilbertLoading_rows_ae _ _ _

theorem cut_drift_sub_le [SFinite μ] (X Y : Lp (I → ℝ) 2 (predMeasure ℱ μ T)) (s : ℝ≥0) :
    (∫⁻ z in cutSet s, ‖c.drift z (X z) - c.drift z (Y z)‖ₑ ^ 2 ∂(predMeasure ℱ μ T))
      ≤ (c.L : ℝ≥0∞) ^ 2 * ∫⁻ z in cutSet s, ‖X z - Y z‖ₑ ^ 2 ∂(predMeasure ℱ μ T) := by
  rw [← lintegral_const_mul' _ _ (by simp)]
  refine lintegral_mono fun z ↦ ?_
  rw [← mul_pow]
  exact pow_le_pow_left₀ bot_le
    (by simpa only [edist_eq_enorm_sub] using (c.drift_lip z).edist_le_mul (X z) (Y z)) 2

theorem cut_amp_sub_le [Countable J] [IsFiniteMeasure μ]
    (X Y : Lp (I → ℝ) 2 (predMeasure ℱ μ T)) (s : ℝ≥0) :
    (∑ i, ∑' j, ∫⁻ z in cutSet s, ‖(c.ampRows X i - c.ampRows Y i) j z‖ₑ ^ 2
        ∂(predMeasure ℱ μ T))
      ≤ (c.L : ℝ≥0∞) ^ 2 * ∫⁻ z in cutSet s, ‖X z - Y z‖ₑ ^ 2 ∂(predMeasure ℱ μ T) := by
  have he := hilbertLoading_rows_cut_sub_energy
    (fun z ↦ c.amp z (X z)) (fun z ↦ c.amp z (Y z))
    (c.stronglyMeasurable_amp (Lp.stronglyMeasurable X).measurable)
    (c.stronglyMeasurable_amp (Lp.stronglyMeasurable Y).measurable)
    (c.memLp_amp X) (c.memLp_amp Y) s
  refine he.le.trans ?_
  rw [← lintegral_const_mul' _ _ (by simp)]
  refine lintegral_mono fun z ↦ ?_
  rw [← mul_pow]
  exact pow_le_pow_left₀ bot_le
    (by simpa only [edist_eq_enorm_sub] using (c.amp_lip z).edist_le_mul (X z) (Y z)) 2

end HSLipschitzCoeff
end
end MindFormal.GroupsWorld

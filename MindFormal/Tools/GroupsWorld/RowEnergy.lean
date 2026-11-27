import MindFormal.Tools.GroupsWorld.LocalMartingale
set_option linter.style.header false
set_option maxSynthPendingDepth 5

/-! The Hilbert row norm is the expected total sum-square energy of the
actual predictable loading, not a coordinatewise regularity substitute. -/

namespace MindFormal.GroupsWorld
noncomputable section
open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Topology
open ItoFiltration

variable {Ω J : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
  {ℱ : Filtration ℝ≥0 mΩ}

theorem originalRow_summable (T : ℝ≥0) (f : OriginalRow ℱ μ T J) :
    Summable fun j ↦ ‖f j‖ ^ 2 := by
  have h := @Memℓp.summable J (fun _ : J ↦ Lp ℝ 2 (predMeasure ℱ μ T)) 2
    (fun _ ↦ inferInstance) (by norm_num) f.val f.property
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using h

theorem originalRow_norm_sq (T : ℝ≥0) (f : OriginalRow ℱ μ T J) :
    ‖f‖ ^ 2 = ∑' j, ‖f j‖ ^ 2 := by
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
    @lp.norm_rpow_eq_tsum J (fun _ : J ↦ Lp ℝ 2 (predMeasure ℱ μ T)) 2
      (fun _ ↦ inferInstance) (by norm_num) f

/-- The energy identity is a genuine integral of the sum over all original
sources. Countability permits Tonelli on these predictable representatives. -/
theorem originalRow_energy [Countable J] (T : ℝ≥0) (f : OriginalRow ℱ μ T J) :
    (∫⁻ z, ∑' j, ‖f j z‖ₑ ^ 2 ∂(predMeasure ℱ μ T)) = ENNReal.ofReal (‖f‖ ^ 2) := by
  let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
  rw [lintegral_tsum (fun j ↦ (Lp.aestronglyMeasurable (f j)).enorm.pow_const 2),
    originalRow_norm_sq, ENNReal.ofReal_tsum_of_nonneg (fun j ↦ sq_nonneg _)
      (originalRow_summable T f)]
  apply tsum_congr
  intro j
  exact lintegral_enorm_sq_of_ae_Lp (f j) (ae_eq_refl _)

/-- Package a predictable loading with finite expected total energy. The
individual L² hypotheses are the coordinates of that same loading. -/
def rowOfMemLp (T : ℝ≥0) (σ : J → ℝ≥0 × Ω → ℝ)
    (hσ : ∀ j, MemLp (σ j) 2 (predMeasure ℱ μ T))
    (hs : Summable fun j ↦ ‖(hσ j).toLp (σ j)‖ ^ 2) : OriginalRow ℱ μ T J := by
  refine ⟨fun j ↦ (hσ j).toLp (σ j), ?_⟩
  apply @memℓp_gen J (fun _ : J ↦ Lp ℝ 2 (predMeasure ℱ μ T)) 2 (fun _ ↦ inferInstance)
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using hs

theorem rowOfMemLp_ae (T : ℝ≥0) (σ : J → ℝ≥0 × Ω → ℝ)
    (hσ : ∀ j, MemLp (σ j) 2 (predMeasure ℱ μ T))
    (hs : Summable fun j ↦ ‖(hσ j).toLp (σ j)‖ ^ 2) (j : J) :
    rowOfMemLp T σ hσ hs j =ᵐ[predMeasure ℱ μ T] σ j := (hσ j).coeFn_toLp

end
end MindFormal.GroupsWorld

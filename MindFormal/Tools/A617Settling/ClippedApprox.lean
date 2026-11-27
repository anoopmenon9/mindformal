import MindFormal.Tools.A617Settling.BoundedSteps
import MindFormal.Tools.ItoContinuous
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

/-! Uniformly bounded joint predictable approximants. Clipping is an
analysis operation on the integrand, never a regulator on a physical state.
All coordinates use the installed common grid, with arbitrary extra test times. -/
namespace MindFormal.A617Settling
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology ItoFiltration
open scoped NNReal ENNReal
attribute [local instance] Classical.decEq Classical.propDecidable
variable {Ω J : Type*} [mΩ : MeasurableSpace Ω] [Fintype J]
  {ℱ : Filtration ℝ≥0 mΩ} {μ : Measure Ω} [IsProbabilityMeasure μ]

def clippedProcess (T : ℝ≥0) (V : J → bdd ℱ T) (D : Finset ℝ≥0)
    (K : ℝ) (hK : 0 ≤ K) (j : J) : bdd ℱ T :=
  boundedGrid (bandTime (fun j ↦ (V j).val) T D)
    (gridOf.mono (bandGrid_nonempty _ _ _)) (bandTime_le _ _ _)
    (fun k ω ↦ clip K (bandValue (fun j ↦ (V j).val) T D k ω j))
    (fun k ↦ measurable_const.max (measurable_const.min
      ((measurable_pi_apply j).comp (measurable_bandValue _ _ _ k))))
    (fun _ _ ↦ clip_bounds hK _) ((bandGrid (fun j ↦ (V j).val) T D).card - 1)

theorem clippedProcess_bound (T : ℝ≥0) (V : J → bdd ℱ T) (D : Finset ℝ≥0)
    (K : ℝ) (hK : 0 ≤ K) (j : J) (t : ℝ≥0) (ω : Ω) :
    |(clippedProcess T V D K hK j).val t ω| ≤ K :=
  boundedGrid_bound _ _ _ _ _ hK (fun _ _ ↦ clip_bounds hK _) _ _ _

theorem clippedProcess_eval (T : ℝ≥0) (V : J → bdd ℱ T) (D : Finset ℝ≥0)
    (K : ℝ) (hK : 0 ≤ K) (j : J) {t : ℝ≥0} (ht : t ∈ Ioc 0 T) (ω : Ω) :
    (clippedProcess T V D K hK j).val t ω = clip K ((V j).val t ω) := by
  have hh : t ∈ Ioc (bandTime (fun j ↦ (V j).val) T D 0)
      (bandTime (fun j ↦ (V j).val) T D
        ((bandGrid (fun j ↦ (V j).val) T D).card - 1)) := by
    simpa only [bandTime_zero, bandTime_last] using ht
  obtain ⟨k, hk, hkt⟩ := exists_grid_cell hh
  rw [clippedProcess, boundedGrid_on_cell _ _ _ _ _ _ _ hk hkt]
  rw [simple_eq_bandValue (fun j ↦ (V j).val) T D hk hkt ω j]

theorem predMeasure_ae_time (T : ℝ≥0) :
    ∀ᵐ p ∂predMeasure ℱ μ T, p.1 ∈ Ioc 0 T := by
  rw [predMeasure_eq_restrict]
  exact (ae_restrict_mem (measurableSet_predictable_Ioc_prod
    (𝓕 := ℱ) 0 T MeasurableSet.univ)).mono fun _ hp ↦ hp.1

theorem clippedProcess_error (T : ℝ≥0) (V : J → bdd ℱ T) (D : Finset ℝ≥0)
    (K : ℝ) (hK : 0 ≤ K) (f : J → Lp ℝ 2 (predMeasure ℱ μ T))
    (hf : ∀ j, ∀ᵐ p ∂predMeasure ℱ μ T, |f j p| ≤ K) (j : J) :
    ‖emb μ T (clippedProcess T V D K hK j) - f j‖ ≤ ‖emb μ T (V j) - f j‖ := by
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [Lp.coeFn_sub (emb μ T (clippedProcess T V D K hK j)) (f j),
    Lp.coeFn_sub (emb μ T (V j)) (f j),
    coeFn_emb T (clippedProcess T V D K hK j), coeFn_emb T (V j),
    predMeasure_ae_time (ℱ := ℱ) (μ := μ) T, hf j] with p h1 h2 h3 h4 ht hp
  rw [h1, h2, Pi.sub_apply, Pi.sub_apply, h3, h4]
  change |(clippedProcess T V D K hK j).val p.1 p.2 - f j p| ≤
    |(V j).val p.1 p.2 - f j p|
  rw [clippedProcess_eval T V D K hK j ht p.2]
  exact clip_error hp

def boundedApprox (T : ℝ≥0) (f : J → Lp ℝ 2 (predMeasure ℱ μ T))
    (D : Finset ℝ≥0) (K : ℝ) (hK : 0 ≤ K) (n : ℕ) (j : J) : bdd ℱ T :=
  clippedProcess T (fun j ↦ approx T (f j) n) D K hK j

theorem boundedApprox_bound (T : ℝ≥0) (f : J → Lp ℝ 2 (predMeasure ℱ μ T))
    (D : Finset ℝ≥0) (K : ℝ) (hK : 0 ≤ K) (n : ℕ) (j : J) (t : ℝ≥0) (ω : Ω) :
    |(boundedApprox T f D K hK n j).val t ω| ≤ K :=
  clippedProcess_bound T _ D K hK j t ω

theorem boundedApprox_error (T : ℝ≥0) (f : J → Lp ℝ 2 (predMeasure ℱ μ T))
    (D : Finset ℝ≥0) (K : ℝ) (hK : 0 ≤ K)
    (hf : ∀ j, ∀ᵐ p ∂predMeasure ℱ μ T, |f j p| ≤ K) (n : ℕ) (j : J) :
    ‖emb μ T (boundedApprox T f D K hK n j) - f j‖ ≤ (2⁻¹ : ℝ) ^ n :=
  (clippedProcess_error T _ D K hK f hf j).trans (approx_spec T (f j) n)

theorem boundedApprox_tendsto (T : ℝ≥0) (f : J → Lp ℝ 2 (predMeasure ℱ μ T))
    (D : Finset ℝ≥0) (K : ℝ) (hK : 0 ≤ K)
    (hf : ∀ j, ∀ᵐ p ∂predMeasure ℱ μ T, |f j p| ≤ K) (j : J) :
    Tendsto (fun n ↦ emb μ T (boundedApprox T f D K hK n j)) atTop (𝓝 (f j)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  exact squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ boundedApprox_error T f D K hK hf n j)
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))

end
end MindFormal.A617Settling

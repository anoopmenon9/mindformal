import MindFormal.Tools.ItoBandEnergy
import MindFormal.Tools.ItoBounds
import MindFormal.Tools.A617Settling.BlockMoments
set_option linter.style.header false

/-! Uniform original-innovation energy on a deterministic block. The
integrand remains adapted to the entire original filtration. -/
namespace MindFormal.A617Settling
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal InnerProductSpace
open ItoFiltration

variable {Ω J : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
  {ℱ : Filtration ℝ≥0 mΩ} {B : J → ℝ≥0 → Ω → ℝ}
  [Fintype J] [IsProbabilityMeasure μ]

theorem predMeasure_band (T a b : ℝ≥0) (hab : a ≤ b) (hbT : b ≤ T) :
    (predMeasure ℱ μ T).real (Ioc a b ×ˢ (univ : Set Ω)) = (b : ℝ) - a := by
  rw [Measure.real_def, predMeasure, trim_measurableSet_eq _
    (measurableSet_predictable_Ioc_prod (𝓕 := ℱ) a b MeasurableSet.univ),
    Measure.prod_prod, measure_univ, mul_one, MathFin.ItoIntegralCLM.timeMeasure_T,
    Measure.restrict_apply measurableSet_Ioc, Ioc_inter_Ioc,
    max_eq_left (show (0 : ℝ≥0) ≤ a from bot_le),
    min_eq_left hbT, MathFin.ItoIntegralL2.timeMeasure_Ioc,
    ENNReal.toReal_ofReal (sub_nonneg.mpr (show (a : ℝ) ≤ b from hab))]

theorem original_increment_energy (hB : BrownianFiltration μ ℱ B)
    (T a b : ℝ≥0) (hab : a ≤ b) (hbT : b ≤ T)
    (f : J → Lp ℝ 2 (predMeasure ℱ μ T)) {σ : ℝ}
    (hf : ∀ᵐ z ∂predMeasure ℱ μ T, ∑ j, (f j z) ^ 2 ≤ σ ^ 2) :
    MemLp (fun ω ↦ itoVecCont B T f b ω - itoVecCont B T f a ω) 2 μ ∧
    (∫ ω, (itoVecCont B T f b ω - itoVecCont B T f a ω) ^ 2 ∂μ) ≤
      ((b : ℝ) - a) * σ ^ 2 := by
  have h2 t : MemLp (itoVecCont B T f t) 2 μ :=
    (itoVecCont_second_moment hB T f hf t).1
  refine ⟨(h2 b).sub (h2 a), ?_⟩
  have he := integral_test_increment_sq hab hbT hB f (fun _ ↦ 1)
    measurable_const (C := 1) (by intro; norm_num)
  simp only [one_pow, one_mul] at he
  rw [he]
  let g := fun j ↦ mulBand T hab (fun _ : Ω ↦ (1 : ℝ)) measurable_const
    (C := 1) (by intro; norm_num) (f j)
  let S : Set (ℝ≥0 × Ω) := Ioc a b ×ˢ univ
  let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
  have hS : MeasurableSet S :=
    measurableSet_predictable_Ioc_prod (𝓕 := ℱ) a b MeasurableSet.univ
  have hn j : ‖g j‖ ^ 2 = ∫ z, (g j z) ^ 2 ∂predMeasure ℱ μ T := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    apply integral_congr_ae
    exact ae_of_all _ fun z ↦ by simp [Real.norm_eq_abs]
  have hg : ∀ᵐ z ∂predMeasure ℱ μ T, ∀ j,
      g j z = bandWeight a b (fun _ : Ω ↦ (1 : ℝ)) z * f j z :=
    ae_all_iff.mpr fun j ↦ coeFn_mulBand T hab _ measurable_const _ (f j)
  have hbnd : ∀ᵐ z ∂predMeasure ℱ μ T,
      ∑ j, (g j z) ^ 2 ≤ S.indicator (fun _ ↦ σ ^ 2) z := by
    filter_upwards [hg, hf] with z hz hfz
    simp_rw [hz]
    by_cases hs : z ∈ S
    · simpa [bandWeight, S, hs.1] using hfz
    · have hs' : z.1 ∉ Ioc a b := fun h ↦ hs ⟨h, mem_univ _⟩
      simp [bandWeight, S, hs, hs']
  change ∑ j, ‖g j‖ ^ 2 ≤ _
  simp_rw [hn]
  rw [← integral_finsetSum _ fun j _ ↦ (Lp.memLp (g j)).integrable_sq]
  calc
    _ ≤ ∫ z, S.indicator (fun _ ↦ σ ^ 2) z ∂predMeasure ℱ μ T :=
      integral_mono_ae (integrable_finsetSum _ fun j _ ↦ (Lp.memLp (g j)).integrable_sq)
        ((integrable_const _).indicator hS) hbnd
    _ = ((b : ℝ) - a) * σ ^ 2 := by
      rw [integral_indicator hS, setIntegral_const, smul_eq_mul, predMeasure_band T a b hab hbT]

end
end MindFormal.A617Settling

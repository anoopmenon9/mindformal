import MindFormal.Tools.BrownianFiltration
import MindFormal.Tools.LoadedBrownian
import MindFormal.Tools.ConvergenceInMeasureAlgebra
import MathFin.Foundations.QuadraticVariationL2
set_option linter.style.header false
set_option linter.unusedSectionVars false

/-! Joint-source quadratic variation and the covariation of constant loading rows. -/

namespace MindFormal.BrownianFiltration
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal
open MathFin.QuadraticVariationL2 (unifPart)

variable {Ω J : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
  {ℱ : Filtration ℝ≥0 mΩ} {B : J → ℝ≥0 → Ω → ℝ}

def quadraticSum (X : ℝ≥0 → Ω → ℝ) (T : ℝ≥0) (n : ℕ) (ω : Ω) : ℝ :=
  ∑ k ∈ Finset.range n, (X (unifPart T n (k + 1)) ω - X (unifPart T n k) ω) ^ 2

def covariationSum (X Y : ℝ≥0 → Ω → ℝ) (T : ℝ≥0) (n : ℕ) (ω : Ω) : ℝ :=
  ∑ k ∈ Finset.range n, (X (unifPart T n (k + 1)) ω - X (unifPart T n k) ω) *
    (Y (unifPart T n (k + 1)) ω - Y (unifPart T n k) ω)

theorem measurable_quadraticSum {X : ℝ≥0 → Ω → ℝ} (hX : ∀ t, Measurable (X t))
    (T : ℝ≥0) (n : ℕ) : Measurable (quadraticSum X T n) := by
  unfold quadraticSum
  fun_prop

theorem measurable_loadedSum [Fintype J] (hB : BrownianFiltration μ ℱ B) (a : J → ℝ)
    (t : ℝ≥0) : Measurable (loadedSum a B t) := by
  have hm := hB.measurable
  unfold loadedSum
  fun_prop

/-- The scalar source quadratic variation, on the ground's original filtration. -/
theorem tendstoInMeasure_source_qv (hB : BrownianFiltration μ ℱ B) (j : J) (T : ℝ≥0) :
    TendstoInMeasure μ (quadraticSum (B j) T) atTop (fun _ ↦ (T : ℝ)) :=
  MathFin.QuadraticVariationL2.tendstoInMeasure_qv (hB.brownian j).toIsPreBrownianReal
    (hB.measurable j) T

/-- A constant loading row has quadratic variation equal to its squared Euclidean norm times
elapsed time. The zero row is included, with no artificial nondegeneracy assumption. -/
theorem tendstoInMeasure_loaded_qv [Fintype J] [IsProbabilityMeasure μ]
    (hB : BrownianFiltration μ ℱ B) (a : J → ℝ) (T : ℝ≥0) :
    TendstoInMeasure μ (quadraticSum (loadedSum a B) T) atTop
      (fun _ ↦ loadNormSq a * T) := by
  by_cases hz : loadNormSq a = 0
  · have he : loadedSum a B = 0 := by
      funext t ω
      simp [loadedSum, eq_zero_of_loadNormSq_eq_zero hz]
    have hqzero : quadraticSum (loadedSum a B) T = (fun _ _ ↦ 0) := by
      funext n ω
      simp [he, quadraticSum]
    rw [hqzero, hz]
    simp only [zero_mul]
    exact tendstoInMeasure_of_tendsto_ae (fun _ ↦ aestronglyMeasurable_const)
      (Eventually.of_forall fun _ ↦ tendsto_const_nhds)
  have ha : 0 < loadNormSq a := lt_of_le_of_ne (loadNormSq_nonneg a) (Ne.symm hz)
  let c := (Real.sqrt (loadNormSq a))⁻¹
  let X := fun t ω ↦ c * loadedSum a B t ω
  have hX := loaded_isBrownianReal hB.brownian hB.joint_independent a ha
  have hm : ∀ t, Measurable (X t) := fun t ↦ (hB.measurable_loadedSum a t).const_mul c
  have hq := MathFin.QuadraticVariationL2.tendstoInMeasure_qv hX.toIsPreBrownianReal hm T
  have hzero : TendstoInMeasure μ (fun _ : ℕ ↦ fun _ : Ω ↦ (0 : ℝ)) atTop (fun _ ↦ 0) :=
    tendstoInMeasure_of_tendsto_ae (fun _ ↦ aestronglyMeasurable_const)
      (Eventually.of_forall fun _ ↦ tendsto_const_nhds)
  have hlim := tendstoInMeasure_real_comp₂
    (fun n ↦ (measurable_quadraticSum hm T n).aemeasurable) (fun _ ↦ aemeasurable_const)
    hq hzero (H := fun z ↦ loadNormSq a * z.1) (by fun_prop)
  have hc : loadNormSq a * c ^ 2 = 1 := by
    dsimp [c]
    rw [inv_pow, Real.sq_sqrt ha.le, mul_inv_cancel₀ ha.ne']
  have he (n : ℕ) (ω : Ω) : loadNormSq a * quadraticSum X T n ω =
      quadraticSum (loadedSum a B) T n ω := by
    simp only [quadraticSum, X, ← mul_sub, mul_pow, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [← mul_assoc, hc, one_mul]
  simpa only [he] using hlim

omit mΩ in
/-- Pathwise polarization of the squared-increment sum. -/
theorem covariationSum_polarization (X Y : ℝ≥0 → Ω → ℝ) (T : ℝ≥0) (n : ℕ) (ω : Ω) :
    covariationSum X Y T n ω =
      (quadraticSum (X + Y) T n ω - quadraticSum X T n ω - quadraticSum Y T n ω) / 2 := by
  have he : quadraticSum (X + Y) T n ω - quadraticSum X T n ω - quadraticSum Y T n ω =
      2 * covariationSum X Y T n ω := by
    simp only [quadraticSum, covariationSum, ← Finset.sum_sub_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by simp only [Pi.add_apply]; ring
  rw [he]
  ring

/-- Covariation retains loading correlations: `[a·B,b·B]_T = (Σⱼaⱼbⱼ)T`, in probability
along uniform partitions. Distinct standard sources in particular have zero covariation. -/
theorem tendstoInMeasure_loaded_covariation [Fintype J] [IsProbabilityMeasure μ]
    (hB : BrownianFiltration μ ℱ B) (a b : J → ℝ) (T : ℝ≥0) :
    TendstoInMeasure μ (covariationSum (loadedSum a B) (loadedSum b B) T) atTop
      (fun _ ↦ (∑ j, a j * b j) * T) := by
  have hm (c : J → ℝ) (n) : AEMeasurable (quadraticSum (loadedSum c B) T n) μ :=
    (measurable_quadraticSum (hB.measurable_loadedSum c) T n).aemeasurable
  have h1 := tendstoInMeasure_real_comp₂ (hm (a + b)) (hm a)
    (hB.tendstoInMeasure_loaded_qv (a + b) T) (hB.tendstoInMeasure_loaded_qv a T)
    (H := fun z ↦ z.1 - z.2) (by fun_prop)
  have h2 := tendstoInMeasure_real_comp₂ (fun n ↦ (hm (a + b) n).sub (hm a n)) (hm b)
    h1 (hB.tendstoInMeasure_loaded_qv b T) (H := fun z ↦ (z.1 - z.2) / 2) (by fun_prop)
  have hsum : loadedSum (a + b) B = loadedSum a B + loadedSum b B := by
    funext t ω
    simp only [loadedSum, Pi.add_apply, add_mul, Finset.sum_add_distrib]
  have hnorm : loadNormSq (a + b) - loadNormSq a - loadNormSq b = 2 * ∑ j, a j * b j := by
    simp only [loadNormSq, ← Finset.sum_sub_distrib, Finset.mul_sum, Pi.add_apply]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hval : (loadNormSq (a + b) * T - loadNormSq a * T - loadNormSq b * T) / 2 =
      (∑ j, a j * b j) * T := by nlinarith [hnorm]
  simp only [hsum, Pi.sub_apply, ← covariationSum_polarization, hval] at h2
  exact h2

end
end MindFormal.BrownianFiltration

import MindFormal.Tools.BrownianStrongMarkov
import Mathlib.Probability.Independence.ZeroOne
set_option linter.style.header false

/-! The germ of finitely many original Brownian sources is trivial.
No right continuity of the ambient information is assumed. Independence
from the full source path follows by taking the positive restart to zero. -/
namespace MindFormal.A617Settling
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal BoundedContinuousFunction
variable {Ω J : Type*} [mΩ : MeasurableSpace Ω] [Finite J]
  {ℱ : Filtration ℝ≥0 mΩ} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {B : J → ℝ≥0 → Ω → ℝ}

theorem source_germ_independent (hB : BrownianFiltration μ ℱ B)
    (r : ℕ → ℝ≥0) (hr : Tendsto r atTop (𝓝 0))
    {m : MeasurableSpace Ω} (hm : m ≤ mΩ) (hpast : ∀ n, m ≤ ℱ (r n)) :
    let : MeasurableSpace Ω := mΩ
    Indep m (MeasurableSpace.comap (fun ω (p : J × ℝ≥0) ↦ B p.1 p.2 ω) inferInstance) μ := by
  let : MeasurableSpace Ω := mΩ
  apply indep_comap_process_of_bcf (X := fun (p : J × ℝ≥0) ω ↦ B p.1 p.2 ω)
    hm (fun p ↦ (hB.measurable p.1 p.2).aemeasurable)
  intro A hA I f
  let g : (J → ℝ≥0 → ℝ) → ℝ := fun x ↦ f (fun i : I ↦ x i.1.1 i.1.2)
  have hg : Measurable g := f.continuous.measurable.comp
    (Measurable.of_eval fun i ↦ (measurable_pi_apply _).comp (measurable_pi_apply _))
  have hn (n : ℕ) : (∫ ω in A, g (BrownianFiltration.future B (r n) ω) ∂μ) =
      μ.real A * ∫ ω, f (fun i : I ↦ B i.1.1 i.1.2 ω) ∂μ := by
    rw [Indep.setIntegral_eq_mul (ℱ.le _) (hB.future_indep _).symm
      (hB.measurable_future _).aemeasurable (hpast n A hA) hg.aestronglyMeasurable,
      hB.integral_future_eq_paths _ hg]
  have hc : ∀ᵐ ω ∂μ, ∀ i : I,
      Continuous (fun t ↦ B i.1.1 t ω) ∧ B i.1.1 0 ω = 0 :=
    ae_all_iff.mpr fun i ↦ (hB.brownian i.1.1).cont.and
      (hB.brownian i.1.1).eval_zero_ae_eq_zero
  have hlim : ∀ᵐ ω ∂μ.restrict A, Tendsto
      (fun n ↦ g (BrownianFiltration.future B (r n) ω)) atTop
      (𝓝 (f (fun i : I ↦ B i.1.1 i.1.2 ω))) := by
    filter_upwards [ae_restrict_of_ae hc] with ω hω
    apply f.continuous.tendsto _ |>.comp
    apply tendsto_pi_nhds.mpr
    intro i
    have ht : Tendsto (fun n ↦ r n + i.1.2) atTop (𝓝 i.1.2) := by
      simpa only [zero_add] using hr.add_const i.1.2
    have h := (((hω i).1.tendsto i.1.2).comp ht).sub
      (((hω i).1.tendsto 0).comp hr)
    simpa only [zero_add, (hω i).2, sub_zero, BrownianFiltration.future,
      Function.comp_apply] using h
  have hD := tendsto_integral_of_dominated_convergence (fun _ : Ω ↦ ‖f‖)
    (fun n ↦ (hg.comp (hB.measurable_future (r n))).aestronglyMeasurable.restrict)
    (integrable_const _) (fun _ ↦ Eventually.of_forall fun _ ↦ f.norm_coe_le_norm _) hlim
  have hconst : Tendsto (fun n ↦ ∫ ω in A, g (BrownianFiltration.future B (r n) ω) ∂μ)
      atTop (𝓝 (μ.real A * ∫ ω, f (fun i : I ↦ B i.1.1 i.1.2 ω) ∂μ)) := by
    simp_rw [hn]
    exact tendsto_const_nhds
  exact tendsto_nhds_unique hD hconst

theorem source_germ_zero_one (hB : BrownianFiltration μ ℱ B)
    (r : ℕ → ℝ≥0) (hr : Tendsto r atTop (𝓝 0))
    {m : MeasurableSpace Ω} (hm : m ≤ mΩ) (hpast : ∀ n, m ≤ ℱ (r n))
    (hsource : m ≤ MeasurableSpace.comap
      (fun ω (p : J × ℝ≥0) ↦ B p.1 p.2 ω) inferInstance)
    {E : Set Ω} (hE : MeasurableSet[m] E) :
    let : MeasurableSpace Ω := mΩ
    μ E = 0 ∨ μ E = 1 := by
  let : MeasurableSpace Ω := mΩ
  exact measure_eq_zero_or_one_of_indep_self
    (indep_of_indep_of_le_right (source_germ_independent hB r hr hm hpast) hsource) hE

end
end MindFormal.A617Settling

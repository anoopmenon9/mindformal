import MindFormal.Tools.BrownianStopping
import Mathlib.Probability.Process.FiniteDimensionalLaws
set_option linter.style.header false
set_option linter.unusedSectionVars false

/-!
Strong Markov restart of all Brownian sources on one filtration, at arbitrary finite stopping
times. The entire future family is independent of the stopped information and has the original
product Wiener law. The filtration need not be natural or completed.
-/

namespace MindFormal.BrownianFiltration
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set Function
open scoped NNReal ENNReal BoundedContinuousFunction

variable {Ω J : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
  {ℱ : Filtration ℝ≥0 mΩ} {B : J → ℝ≥0 → Ω → ℝ}

/-- Evaluation of a Brownian source at a measurable finite random time is almost surely
measurable. A continuous measurable modification is used only for this measurability proof. -/
theorem aemeasurable_randomTime (hB : BrownianFiltration μ ℱ B) (j : J)
    {τ : Ω → ℝ≥0} (hτ : Measurable τ) : AEMeasurable (fun ω ↦ B j (τ ω) ω) μ := by
  let X := (hB.brownian j).toIsPreBrownianReal
  have hm : Measurable (Function.uncurry (X.mk (B j))) :=
    measurable_uncurry_of_continuous_of_measurable X.continuous_mk X.measurable_mk
  exact (hm.comp (hτ.prodMk measurable_id)).aemeasurable.congr
    ((hB.brownian j).mk_ae_forall_eq.mono fun ω hω ↦ hω (τ ω))

/-- All increments after a finite stopping time, as one random family of paths. -/
def futureAt (B : J → ℝ≥0 → Ω → ℝ) (τ : Ω → ℝ≥0) (ω : Ω) : J → ℝ≥0 → ℝ :=
  future B (τ ω) ω

theorem aemeasurable_futureAt [Countable J] (hB : BrownianFiltration μ ℱ B) {τ : Ω → ℝ≥0}
    (hτ : IsStoppingTime ℱ (fun ω ↦ (τ ω : WithTop ℝ≥0))) : AEMeasurable (futureAt B τ) μ := by
  let X := fun j ↦ (hB.brownian j).toIsPreBrownianReal
  have hm (j) : Measurable (Function.uncurry ((X j).mk (B j))) :=
    measurable_uncurry_of_continuous_of_measurable (X j).continuous_mk (X j).measurable_mk
  refine ⟨fun ω j t ↦ (X j).mk (B j) (τ ω + t) ω - (X j).mk (B j) (τ ω) ω, ?_, ?_⟩
  · exact Measurable.of_eval fun j ↦ Measurable.of_eval fun t ↦
      ((hm j).comp (((measurable_finiteTime hτ).add_const t).prodMk measurable_id)).sub
        ((hm j).comp ((measurable_finiteTime hτ).prodMk measurable_id))
  · filter_upwards [ae_all_iff.mpr fun j ↦ (hB.brownian j).mk_ae_forall_eq] with ω hω
    funext j t
    exact (congrArg₂ (· - ·) (hω j (τ ω + t)) (hω j (τ ω))).symm

/-- The conditional integral identity for any finite collection of future observations and a
bounded continuous test. The limiting argument uses only almost-sure path continuity. -/
theorem setIntegral_futureAt_bcf [Finite J] [IsProbabilityMeasure μ]
    {I : Type*} [Finite I] (hB : BrownianFiltration μ ℱ B) {τ : Ω → ℝ≥0}
    (hτ : IsStoppingTime ℱ (fun ω ↦ (τ ω : WithTop ℝ≥0)))
    {A : Set Ω} (hA : MeasurableSet[hτ.measurableSpace] A)
    (ρ : I → J × ℝ≥0) (f : (I → ℝ) →ᵇ ℝ) :
    (∫ ω in A, f (fun i ↦ futureAt B τ ω (ρ i).1 (ρ i).2) ∂μ) =
      μ.real A * ∫ ω, f (fun i ↦ B (ρ i).1 (ρ i).2 ω) ∂μ := by
  let g := fun x : J → ℝ≥0 → ℝ ↦ f (fun i ↦ x (ρ i).1 (ρ i).2)
  have hg : Measurable g := f.continuous.measurable.comp
    (Measurable.of_eval fun i ↦ (measurable_pi_apply _).comp (measurable_pi_apply _))
  have hn (n) := hB.setIntegral_future_upperTime hτ hA n hg
    (fun x ↦ f.norm_coe_le_norm (fun i ↦ x (ρ i).1 (ρ i).2))
  have hcont : ∀ᵐ ω ∂μ, ∀ i : I, Continuous (fun t ↦ B (ρ i).1 t ω) :=
    ae_all_iff.mpr fun i ↦ (hB.brownian (ρ i).1).cont
  have hlim : ∀ᵐ ω ∂μ.restrict A, Tendsto
      (fun n ↦ g (future B (upperTime n (τ ω)) ω)) atTop
      (𝓝 (f (fun i ↦ futureAt B τ ω (ρ i).1 (ρ i).2))) := by
    filter_upwards [ae_restrict_of_ae hcont] with ω hc
    apply f.continuous.tendsto _ |>.comp
    apply tendsto_pi_nhds.mpr
    intro i
    exact ((hc i).tendsto _ |>.comp ((tendsto_upperTime (τ ω)).add_const (ρ i).2)).sub
      ((hc i).tendsto _ |>.comp (tendsto_upperTime (τ ω)))
  have hD := tendsto_integral_of_dominated_convergence (fun _ : Ω ↦ ‖f‖)
    (fun n ↦ (hg.comp (hB.measurable_future_upperTime hτ n)).aestronglyMeasurable.restrict)
    (integrable_const _) (fun n ↦ Eventually.of_forall fun ω ↦ f.norm_coe_le_norm _)
    hlim
  have hconst : Tendsto (fun n ↦ ∫ ω in A, g (future B (upperTime n (τ ω)) ω) ∂μ) atTop
      (𝓝 (μ.real A * ∫ ω, f (fun i ↦ B (ρ i).1 (ρ i).2 ω) ∂μ)) := by
    simp_rw [hn]
    exact tendsto_const_nhds
  exact tendsto_nhds_unique hD hconst

/-- The whole future at a finite stopping time is independent of all entering information,
including the initial state and every other source on the ground filtration. -/
theorem futureAt_indep [Finite J] [IsProbabilityMeasure μ]
    (hB : BrownianFiltration μ ℱ B) {τ : Ω → ℝ≥0}
    (hτ : IsStoppingTime ℱ (fun ω ↦ (τ ω : WithTop ℝ≥0))) :
    Indep (MeasurableSpace.comap (futureAt B τ) inferInstance) hτ.measurableSpace μ := by
  have hflat : Indep hτ.measurableSpace
      (MeasurableSpace.comap (fun ω (p : J × ℝ≥0) ↦ futureAt B τ ω p.1 p.2) inferInstance) μ := by
    apply indep_comap_process_of_bcf (X := fun (p : J × ℝ≥0) ω ↦ futureAt B τ ω p.1 p.2)
      hτ.measurableSpace_le
      (fun (p : J × ℝ≥0) ↦ (measurable_pi_apply p.2).comp_aemeasurable
        ((measurable_pi_apply p.1).comp_aemeasurable (hB.aemeasurable_futureAt hτ)))
    intro A hA I f
    have h := hB.setIntegral_futureAt_bcf hτ hA (fun i : I ↦ i.1) f
    have hi := hB.setIntegral_futureAt_bcf hτ (A := univ) MeasurableSet.univ (fun i : I ↦ i.1) f
    simp only [Measure.real, measure_univ, ENNReal.toReal_one, one_mul, Measure.restrict_univ] at hi
    rw [hi]
    exact h
  apply indep_of_indep_of_le_left hflat.symm
  change MeasurableSpace.comap
    ((fun x : J × ℝ≥0 → ℝ ↦ fun j t ↦ x (j, t)) ∘
      (fun ω (p : J × ℝ≥0) ↦ futureAt B τ ω p.1 p.2)) _ ≤ _
  rw [← MeasurableSpace.comap_comp]
  exact MeasurableSpace.comap_mono
    (by fun_prop : Measurable (fun x : J × ℝ≥0 → ℝ ↦ fun j t ↦ x (j, t))).comap_le

/-- At a finite stopping time the full future family has the same law as the original family. -/
theorem map_futureAt_eq_paths [Finite J] [IsProbabilityMeasure μ]
    (hB : BrownianFiltration μ ℱ B) {τ : Ω → ℝ≥0}
    (hτ : IsStoppingTime ℱ (fun ω ↦ (τ ω : WithTop ℝ≥0))) :
    μ.map (futureAt B τ) = μ.map (fun ω j t ↦ B j t ω) := by
  have hm₁ (p : J × ℝ≥0) : AEMeasurable (fun ω ↦ futureAt B τ ω p.1 p.2) μ :=
    (measurable_pi_apply p.2).comp_aemeasurable
      ((measurable_pi_apply p.1).comp_aemeasurable (hB.aemeasurable_futureAt hτ))
  have hm₂ (p : J × ℝ≥0) : AEMeasurable (fun ω ↦ B p.1 p.2 ω) μ :=
    (hB.measurable p.1 p.2).aemeasurable
  have hmf₁ : AEMeasurable (fun ω (p : J × ℝ≥0) ↦ futureAt B τ ω p.1 p.2) μ :=
    (by fun_prop : Measurable (fun x : J → ℝ≥0 → ℝ ↦ fun p : J × ℝ≥0 ↦ x p.1 p.2))
      |>.comp_aemeasurable (hB.aemeasurable_futureAt hτ)
  have hmf₂ : AEMeasurable (fun ω (p : J × ℝ≥0) ↦ B p.1 p.2 ω) μ :=
    (Measurable.of_eval fun (p : J × ℝ≥0) ↦ hB.measurable p.1 p.2).aemeasurable
  have hflat : μ.map (fun ω (p : J × ℝ≥0) ↦ futureAt B τ ω p.1 p.2) =
      μ.map (fun ω (p : J × ℝ≥0) ↦ B p.1 p.2 ω) := by
    apply (map_eq_iff_forall_finset_map_restrict_eq hmf₁ hmf₂).mpr
    intro I
    apply ext_of_forall_integral_eq_of_IsFiniteMeasure
    intro f
    calc
      _ = ∫ ω, f (fun i : I ↦ futureAt B τ ω i.1.1 i.1.2) ∂μ :=
        integral_map ((Finset.measurable_restrict I).comp_aemeasurable hmf₁)
          f.continuous.aestronglyMeasurable
      _ = ∫ ω, f (fun i : I ↦ B i.1.1 i.1.2 ω) ∂μ := by
        simpa only [Measure.restrict_univ, Measure.real, measure_univ, ENNReal.toReal_one, one_mul]
          using hB.setIntegral_futureAt_bcf hτ (A := univ) MeasurableSet.univ (fun i : I ↦ i.1) f
      _ = _ := (integral_map ((Finset.measurable_restrict I).comp_aemeasurable hmf₂)
          f.continuous.aestronglyMeasurable).symm
  have hc : Measurable (fun x : J × ℝ≥0 → ℝ ↦ fun j t ↦ x (j, t)) := by fun_prop
  have h := congrArg (fun ν : Measure (J × ℝ≥0 → ℝ) ↦ ν.map (fun x j t ↦ x (j, t))) hflat
  rwa [AEMeasurable.map_map_of_aemeasurable hc.aemeasurable hmf₁,
    AEMeasurable.map_map_of_aemeasurable hc.aemeasurable hmf₂] at h

/-- Product Wiener law after a finite stopping time, for all sources together. -/
theorem map_futureAt [Fintype J] [IsProbabilityMeasure μ]
    (hB : BrownianFiltration μ ℱ B) {τ : Ω → ℝ≥0}
    (hτ : IsStoppingTime ℱ (fun ω ↦ (τ ω : WithTop ℝ≥0))) :
    μ.map (futureAt B τ) = Measure.pi (fun _ : J ↦ gaussianLimit) := by
  rw [hB.map_futureAt_eq_paths hτ, hB.map_paths]

/-- Conditional freezing at a finite stopping time for a measurable entering state and any
integrable measurable functional of it and the entire future source family. -/
theorem condExp_futureAt [Fintype J] [IsProbabilityMeasure μ]
    {S E : Type*} [MeasurableSpace S] [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (hB : BrownianFiltration μ ℱ B) {τ : Ω → ℝ≥0}
    (hτ : IsStoppingTime ℱ (fun ω ↦ (τ ω : WithTop ℝ≥0)))
    {X : Ω → S} (hX : Measurable[hτ.measurableSpace] X)
    {g : S × (J → ℝ≥0 → ℝ) → E} (hg : StronglyMeasurable g)
    (hint : Integrable (fun ω ↦ g (X ω, futureAt B τ ω)) μ) :
    μ[fun ω ↦ g (X ω, futureAt B τ ω) | hτ.measurableSpace] =ᵐ[μ]
      fun ω ↦ ∫ y, g (X ω, y) ∂(Measure.pi (fun _ : J ↦ gaussianLimit)) := by
  simpa only [hB.map_futureAt hτ] using
    MathFin.condExp_comp_prodMk_of_indep hτ.measurableSpace_le hX (hB.aemeasurable_futureAt hτ)
      (hB.futureAt_indep hτ) hg hint

end
end MindFormal.BrownianFiltration

import MindFormal.Tools.BrownianStrongMarkov
set_option linter.style.header false
set_option linter.unusedSectionVars false

/-!
Reflection of all Brownian sources after a stopping time on their common filtration.
The discrete approximation keeps every future evaluation at a deterministic lag.
-/

namespace MindFormal.BrownianFiltration
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set Function
open scoped NNReal ENNReal BoundedContinuousFunction

variable {Ω J : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
  {ℱ : Filtration ℝ≥0 mΩ} {B : J → ℝ≥0 → Ω → ℝ}

/-- Joint sign symmetry, on the complete source path coordinates. -/
theorem map_neg_paths [Finite J] [IsProbabilityMeasure μ]
    (hB : BrownianFiltration μ ℱ B) :
    μ.map (fun ω j t ↦ -B j t ω) = μ.map (fun ω j t ↦ B j t ω) := by
  let := Fintype.ofFinite J
  have hi := hB.joint_independent.comp (fun _ (x : ℝ≥0 → ℝ) t ↦ -x t)
    (fun _ ↦ by fun_prop)
  have hmap := hi.map_fun_eq_pi_map
    (fun j ↦ (Measurable.of_eval fun t ↦ (hB.measurable j t).neg).aemeasurable)
  simp only [Pi.neg_apply] at hmap
  rw [hB.map_paths, hmap]
  congr 1
  funext j
  exact (hB.brownian j).neg.toIsPreBrownianReal.hasLaw_gaussianLimit
    (Measurable.of_eval fun t ↦ (hB.measurable j t).neg).aemeasurable |>.map_eq

def reflectAt (B : J → ℝ≥0 → Ω → ℝ) (s : ℝ≥0) (ω : Ω) : J → ℝ≥0 → ℝ :=
  fun j t ↦ 2 * B j (min t s) ω - B j t ω

omit mΩ in
theorem past_add_future (s t : ℝ≥0) (j : J) (ω : Ω) :
    B j (min t s) ω + future B s ω j (t - s) = B j t ω := by
  by_cases h : t ≤ s
  · simp [min_eq_left h, tsub_eq_zero_of_le h, future]
  · simp [min_eq_right (le_of_not_ge h), future, add_tsub_cancel_of_le (le_of_not_ge h)]

omit mΩ in
theorem past_sub_future (s t : ℝ≥0) (j : J) (ω : Ω) :
    B j (min t s) ω - future B s ω j (t - s) = reflectAt B s ω j t := by
  have h := past_add_future (B := B) s t j ω
  dsimp [reflectAt]
  linarith

/-- Reflection after a deterministic time preserves finite observations even conditional on
an arbitrary entering event. The past vector may read any of the sources. -/
theorem setIntegral_reflectAt [Finite J] [IsProbabilityMeasure μ] {I : Type*} [Finite I]
    (hB : BrownianFiltration μ ℱ B) (s : ℝ≥0) {A : Set Ω} (hA : MeasurableSet[ℱ s] A)
    (ρ : I → J × ℝ≥0) (f : (I → ℝ) →ᵇ ℝ) :
    (∫ ω in A, f (fun i ↦ reflectAt B s ω (ρ i).1 (ρ i).2) ∂μ) =
      ∫ ω in A, f (fun i ↦ B (ρ i).1 (ρ i).2 ω) ∂μ := by
  let X := fun ω i ↦ B (ρ i).1 (min (ρ i).2 s) ω
  have hX : Measurable[ℱ s] X := by
    have hh (i : I) : Measurable[ℱ s] (fun ω ↦ B (ρ i).1 (min (ρ i).2 s) ω) :=
      hB.measurable_le _ (min_le_right _ _)
    let : MeasurableSpace Ω := ℱ s
    exact Measurable.of_eval hh
  let gPlus := fun z : (I → ℝ) × (J → ℝ≥0 → ℝ) ↦
    f (fun i ↦ z.1 i + z.2 (ρ i).1 ((ρ i).2 - s))
  let gMinus := fun z : (I → ℝ) × (J → ℝ≥0 → ℝ) ↦
    f (fun i ↦ z.1 i - z.2 (ρ i).1 ((ρ i).2 - s))
  have hgp : Measurable gPlus := f.continuous.measurable.comp (by fun_prop)
  have hgm : Measurable gMinus := f.continuous.measurable.comp (by fun_prop)
  have hip : Integrable (fun ω ↦ gPlus (X ω, future B s ω)) μ :=
    Integrable.of_bound (hgp.comp ((hX.mono (ℱ.le s) le_rfl).prodMk
      (hB.measurable_future s))).aestronglyMeasurable ‖f‖
        (Eventually.of_forall fun _ ↦ f.norm_coe_le_norm _)
  have him : Integrable (fun ω ↦ gMinus (X ω, future B s ω)) μ :=
    Integrable.of_bound (hgm.comp ((hX.mono (ℱ.le s) le_rfl).prodMk
      (hB.measurable_future s))).aestronglyMeasurable ‖f‖
        (Eventually.of_forall fun _ ↦ f.norm_coe_le_norm _)
  have hp := hB.condExp_future_copy s hX hgp.stronglyMeasurable hip
  have hm := hB.condExp_future_copy s hX hgm.stronglyMeasurable him
  have he (x : I → ℝ) : (∫ ω, gMinus (x, fun j t ↦ B j t ω) ∂μ) =
      ∫ ω, gPlus (x, fun j t ↦ B j t ω) ∂μ := by
    have hg : Measurable (fun y ↦ gPlus (x, y)) := hgp.comp (measurable_const.prodMk measurable_id)
    calc
      _ = ∫ ω, gPlus (x, fun j t ↦ -B j t ω) ∂μ := by simp only [gMinus, gPlus, sub_eq_add_neg]
      _ = ∫ y, gPlus (x, y) ∂(μ.map (fun ω j t ↦ -B j t ω)) :=
        (integral_map (Measurable.of_eval fun j ↦
          Measurable.of_eval fun t ↦ (hB.measurable j t).neg).aemeasurable
            hg.aestronglyMeasurable).symm
      _ = ∫ y, gPlus (x, y) ∂(μ.map (fun ω j t ↦ B j t ω)) := by rw [hB.map_neg_paths]
      _ = _ := integral_map (Measurable.of_eval fun j ↦
        Measurable.of_eval fun t ↦ hB.measurable j t).aemeasurable hg.aestronglyMeasurable
  have hce : μ[fun ω ↦ gMinus (X ω, future B s ω) | ℱ s] =ᵐ[μ]
      μ[fun ω ↦ gPlus (X ω, future B s ω) | ℱ s] :=
    by
      filter_upwards [hm, hp] with ω hmω hpω
      exact hmω.trans ((he (X ω)).trans hpω.symm)
  have hi := integral_congr_ae (ae_restrict_of_ae (s := A) hce)
  rw [setIntegral_condExp (ℱ.le s) him hA, setIntegral_condExp (ℱ.le s) hip hA] at hi
  simpa only [gMinus, gPlus, X, past_sub_future, past_add_future] using hi

/-- Countable approximation to reflection at a finite stopping time. -/
theorem measurable_reflect_upperTime (hB : BrownianFiltration μ ℱ B) {τ : Ω → ℝ≥0}
    (hτ : IsStoppingTime ℱ (fun ω ↦ (τ ω : WithTop ℝ≥0))) (n : ℕ) :
    Measurable (fun ω ↦ reflectAt B (upperTime n (τ ω)) ω) := by
  apply Measurable.of_eval
  intro j
  apply Measurable.of_eval
  intro t
  have hm : Measurable (fun z : ℕ × Ω ↦
      2 * B j (min t ((z.1 : ℝ≥0) / (n + 1))) z.2 - B j t z.2) :=
    measurable_from_prod_countable_right (α := ℕ) (β := Ω) fun k ↦ by
      simpa only [Pi.sub_def] using
        ((hB.measurable j (min t ((k : ℝ≥0) / (n + 1)))).const_mul 2).sub
          (hB.measurable j t)
  simpa only [upperTime, reflectAt, Nat.cast_add, Nat.cast_one, Function.comp_def, id_eq] using
    hm.comp ((measurable_upperIndex n hτ).prodMk measurable_id)

theorem integral_reflect_upperTime [Finite J] [IsProbabilityMeasure μ]
    {I : Type*} [Finite I] (hB : BrownianFiltration μ ℱ B) {τ : Ω → ℝ≥0}
    (hτ : IsStoppingTime ℱ (fun ω ↦ (τ ω : WithTop ℝ≥0))) (n : ℕ)
    (ρ : I → J × ℝ≥0) (f : (I → ℝ) →ᵇ ℝ) :
    (∫ ω, f (fun i ↦ reflectAt B (upperTime n (τ ω)) ω (ρ i).1 (ρ i).2) ∂μ) =
      ∫ ω, f (fun i ↦ B (ρ i).1 (ρ i).2 ω) ∂μ := by
  let S := fun k ↦ {ω | upperIndex n (τ ω) = k}
  have hmF (k : ℕ) : MeasurableSet[ℱ ((k : ℝ≥0) / (n + 1))] (S k) := by
    simpa only [univ_inter] using
      measurableSet_upperIndex_slice hτ (A := univ) MeasurableSet.univ n k
  have hm (k) : MeasurableSet (S k) := ℱ.le _ _ (hmF k)
  have hdis : Pairwise (Disjoint on S) := by
    intro k l hkl
    exact disjoint_left.mpr fun ω h1 h2 ↦ hkl (h1.symm.trans h2)
  have hcov : (⋃ k, S k) = univ := by ext ω; simp [S]
  have hobs : Measurable (fun x : J → ℝ≥0 → ℝ ↦ f (fun i ↦ x (ρ i).1 (ρ i).2)) :=
    f.continuous.measurable.comp (by fun_prop)
  have hi : Integrable (fun ω ↦ f (fun i ↦
      reflectAt B (upperTime n (τ ω)) ω (ρ i).1 (ρ i).2)) μ :=
    Integrable.of_bound (hobs.comp (hB.measurable_reflect_upperTime hτ n)).aestronglyMeasurable
      ‖f‖ (Eventually.of_forall fun _ ↦ f.norm_coe_le_norm _)
  have hiB : Integrable (fun ω ↦ f (fun i ↦ B (ρ i).1 (ρ i).2 ω)) μ :=
    Integrable.of_bound (f.continuous.measurable.comp
      (Measurable.of_eval fun i ↦ hB.measurable _ _)).aestronglyMeasurable
        ‖f‖ (Eventually.of_forall fun _ ↦ f.norm_coe_le_norm _)
  have hs (k) : (∫ ω in S k, f (fun i ↦
      reflectAt B (upperTime n (τ ω)) ω (ρ i).1 (ρ i).2) ∂μ) =
      ∫ ω in S k, f (fun i ↦ B (ρ i).1 (ρ i).2 ω) ∂μ := by
    calc
      _ = ∫ ω in S k, f (fun i ↦ reflectAt B ((k : ℝ≥0) / (n + 1)) ω (ρ i).1 (ρ i).2) ∂μ := by
        apply setIntegral_congr_fun (hm k)
        intro ω hω
        have hk : upperIndex n (τ ω) = k := hω
        simp only [upperTime, hk]
      _ = _ := hB.setIntegral_reflectAt _ (hmF k) ρ f
  have he : (∑' k, ∫ ω in S k, f (fun i ↦
      reflectAt B (upperTime n (τ ω)) ω (ρ i).1 (ρ i).2) ∂μ) =
      ∑' k, ∫ ω in S k, f (fun i ↦ B (ρ i).1 (ρ i).2 ω) ∂μ := tsum_congr hs
  rw [← integral_iUnion hm hdis hi.integrableOn,
    ← integral_iUnion hm hdis hiB.integrableOn] at he
  simpa only [hcov, Measure.restrict_univ] using he

/-- Reflection at an arbitrary finite stopping time preserves the law of every finite set of
observations of all sources. Neither a natural filtration nor a bounded stopping time is needed. -/
theorem integral_reflect_stopping [Finite J] [IsProbabilityMeasure μ]
    {I : Type*} [Finite I] (hB : BrownianFiltration μ ℱ B) {τ : Ω → ℝ≥0}
    (hτ : IsStoppingTime ℱ (fun ω ↦ (τ ω : WithTop ℝ≥0)))
    (ρ : I → J × ℝ≥0) (f : (I → ℝ) →ᵇ ℝ) :
    (∫ ω, f (fun i ↦ reflectAt B (τ ω) ω (ρ i).1 (ρ i).2) ∂μ) =
      ∫ ω, f (fun i ↦ B (ρ i).1 (ρ i).2 ω) ∂μ := by
  have hc : ∀ᵐ ω ∂μ, ∀ i : I, Continuous (fun t ↦ B (ρ i).1 t ω) :=
    ae_all_iff.mpr fun i ↦ (hB.brownian (ρ i).1).cont
  have hlim : ∀ᵐ ω ∂μ, Tendsto (fun n ↦ f (fun i ↦
      reflectAt B (upperTime n (τ ω)) ω (ρ i).1 (ρ i).2)) atTop
      (𝓝 (f (fun i ↦ reflectAt B (τ ω) ω (ρ i).1 (ρ i).2))) := by
    filter_upwards [hc] with ω hω
    apply f.continuous.tendsto _ |>.comp
    apply tendsto_pi_nhds.mpr
    intro i
    exact (((hω i).tendsto _ |>.comp
      (tendsto_const_nhds.min (tendsto_upperTime (τ ω)))).const_mul 2).sub_const _
  have hobs : Measurable (fun x : J → ℝ≥0 → ℝ ↦ f (fun i ↦ x (ρ i).1 (ρ i).2)) :=
    f.continuous.measurable.comp (by fun_prop)
  have hD := tendsto_integral_of_dominated_convergence (fun _ : Ω ↦ ‖f‖)
    (fun n ↦ (hobs.comp (hB.measurable_reflect_upperTime hτ n)).aestronglyMeasurable)
    (integrable_const _) (fun n ↦ Eventually.of_forall fun _ ↦ f.norm_coe_le_norm _) hlim
  have hconst : Tendsto (fun n ↦ ∫ ω, f (fun i ↦
      reflectAt B (upperTime n (τ ω)) ω (ρ i).1 (ρ i).2) ∂μ) atTop
      (𝓝 (∫ ω, f (fun i ↦ B (ρ i).1 (ρ i).2 ω) ∂μ)) := by
    simp_rw [hB.integral_reflect_upperTime hτ]
    exact tendsto_const_nhds
  exact tendsto_nhds_unique hD hconst

/-- In particular, each reflected endpoint has its original Gaussian distribution. -/
theorem map_reflect_stopping_eval [Finite J] [IsProbabilityMeasure μ]
    (hB : BrownianFiltration μ ℱ B) {τ : Ω → ℝ≥0}
    (hτ : IsStoppingTime ℱ (fun ω ↦ (τ ω : WithTop ℝ≥0))) (j : J) (t : ℝ≥0) :
    μ.map (fun ω ↦ reflectAt B (τ ω) ω j t) = μ.map (B j t) := by
  have hm : AEMeasurable (fun ω ↦ reflectAt B (τ ω) ω j t) μ :=
    ((hB.aemeasurable_randomTime j
      (measurable_const.min (measurable_finiteTime hτ))).const_mul 2).sub
      (hB.measurable j t).aemeasurable
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro f
  let F : (Unit → ℝ) →ᵇ ℝ := f.compContinuous ⟨fun x ↦ x (), continuous_apply ()⟩
  calc
    _ = ∫ ω, f (reflectAt B (τ ω) ω j t) ∂μ := integral_map hm f.continuous.aestronglyMeasurable
    _ = ∫ ω, f (B j t ω) ∂μ := hB.integral_reflect_stopping hτ (fun _ : Unit ↦ (j, t)) F
    _ = _ := (integral_map (hB.measurable j t).aemeasurable f.continuous.aestronglyMeasurable).symm

end
end MindFormal.BrownianFiltration

import MindFormal.Tools.ItoRiemannStieltjes
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.ScalarExit
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal
open ItoFiltration MathFin.QuadraticVariationL2 MathFin.ItoIntegralBrownian
variable {Ω J : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
  {ℱ : Filtration ℝ≥0 mΩ} {B : J → ℝ≥0 → Ω → ℝ}

omit mΩ in
theorem stepWeight_zero_outside (U : ℝ≥0) (w : ℝ≥0 → Ω → ℝ) (n : ℕ)
    (z : ℝ≥0 × Ω) (hz : z.1 ∉ Ioc 0 U) : stepWeight U w n z = 0 := by
  apply Finset.sum_eq_zero
  intro k hk
  apply Set.indicator_of_notMem
  intro hmem
  exact hz ⟨bot_le.trans_lt hmem.1, hmem.2.trans (unifPart_le_T (Finset.mem_range.mp hk))⟩

/-- The existing band multiplier, with a partition ending at U inside a fixed
integrand horizon T. Keeping T fixed permits a process-level Itô identity. -/
def prefixStep (T U : ℝ≥0) (w : ℝ≥0 → Ω → ℝ) (hw : StronglyAdapted ℱ w)
    {C : ℝ} (hC : ∀ t ω, |w t ω| ≤ C) (n : ℕ) :
    Lp ℝ 2 (predMeasure ℱ μ T) →L[ℝ] Lp ℝ 2 (predMeasure ℱ μ T) :=
  ∑ k ∈ Finset.range n, mulBand T (unifPart_mono U n (Nat.le_succ k))
    (w (unifPart U n k)) (hw _).measurable (hC _)

theorem prefixStep_coe (T U : ℝ≥0) (w : ℝ≥0 → Ω → ℝ) (hw : StronglyAdapted ℱ w)
    {C : ℝ} (hC : ∀ t ω, |w t ω| ≤ C) (n : ℕ) (f : Lp ℝ 2 (predMeasure ℱ μ T)) :
    ⇑(prefixStep T U w hw hC n f) =ᵐ[predMeasure ℱ μ T] fun z ↦ stepWeight U w n z*f z := by
  classical
  simp only [prefixStep,sum_apply]
  refine (Lp.coeFn_fun_finsetSum _ _).trans ?_
  filter_upwards [(eventually_all_finset _).mpr fun k _ ↦ coeFn_mulBand T
    (unifPart_mono U n (Nat.le_succ k)) (w (unifPart U n k)) (hw _).measurable (hC _) f]
    with z hz
  simp only [stepWeight,Finset.sum_mul]
  exact Finset.sum_congr rfl hz

/-- Dominated convergence gives the truncated weight in the original
predictable L2 space. No second filtration or stochastic integral is introduced. -/
theorem prefixStep_tendsto [IsFiniteMeasure μ] (T U : ℝ≥0) (w : ℝ≥0 → Ω → ℝ)
    (hw : IsStronglyPredictable ℱ w) {C : ℝ} (hC : ∀ t ω, |w t ω| ≤ C)
    (hc : ∀ ω, ContinuousOn (fun t ↦ w t ω) (Icc 0 U))
    (f : Lp ℝ 2 (predMeasure ℱ μ T)) :
    Tendsto (fun n ↦ prefixStep T U w hw.stronglyAdapted hC n f) atTop
      (𝓝 (restrictPred (Ioc 0 U ×ˢ (univ : Set Ω))
        (measurableSet_predictable_Ioc_prod 0 U MeasurableSet.univ) (mulWeight T w hw hC f))) := by
  let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
  apply (Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).mpr
  have hb : MemLp (fun z ↦ C*‖f z‖) 2 (predMeasure ℱ μ T) := (Lp.memLp f).norm.const_mul C
  refine MathFin.tendsto_eLpNorm_sub_of_dominated_convergence
    (by norm_num : (2:ℝ≥0∞) ≠ ∞) (fun z ↦ C*‖f z‖)
    (fun n ↦ Lp.aestronglyMeasurable _) hb (fun n ↦ ?_) ?_
  · filter_upwards [prefixStep_coe T U w hw.stronglyAdapted hC n f] with z hz
    rw [hz,norm_mul]
    exact mul_le_mul_of_nonneg_right
      ((Real.norm_eq_abs _).trans_le (abs_stepWeight_le U hC n z)) (norm_nonneg _)
  · filter_upwards [ae_all_iff.mpr (fun n ↦ prefixStep_coe T U w hw.stronglyAdapted hC n f),
      coeFn_indicatorCLM (Ioc 0 U ×ˢ (univ : Set Ω))
        (measurableSet_predictable_Ioc_prod (𝓕 := ℱ) 0 U MeasurableSet.univ) (mulWeight T w hw hC f),
      coeFn_mulWeight T w hw hC f] with z hs hr hm
    simp_rw [hs]
    rw [hr]
    by_cases hz : z.1 ∈ Ioc 0 U
    · rw [Set.indicator_of_mem (show z ∈ Ioc 0 U ×ˢ (univ : Set Ω) from ⟨hz,Set.mem_univ _⟩),hm]
      exact (tendsto_stepWeight U hz (hc z.2)).mul_const (f z)
    · rw [Set.indicator_of_notMem (show z ∉ Ioc 0 U ×ˢ (univ : Set Ω) by simpa only [mem_prod,mem_univ,and_true] using hz)]
      simp_rw [stepWeight_zero_outside U w _ z hz,zero_mul]
      exact tendsto_const_nhds

/-- A scalar integral is a martingale in the same common filtration. -/
theorem scalar_integral_martingale [IsProbabilityMeasure μ]
    (hB : BrownianFiltration μ ℱ B) (j : J) (T : ℝ≥0)
    (f : Lp ℝ 2 (predMeasure ℱ μ T)) : Martingale (itoCont B j T f) ℱ μ := by
  have hm := itoCont_adapted hB j T f
  have hi (t) : Integrable (itoCont B j T f t) μ :=
    ((Lp.memLp (itoAt hB j T (min t T) f)).integrable one_le_two).congr
      (itoCont_version hB j T f t).symm
  refine ⟨hm,fun s t hst ↦ ?_⟩
  symm
  apply ae_eq_condExp_of_forall_setIntegral_eq (ℱ.le s) (hi t)
    (fun _ _ _ ↦ (hi s).integrableOn) ?_ (hm s).aestronglyMeasurable
  intro A hA _
  rw [integral_congr_ae (ae_restrict_of_ae (itoCont_version hB j T f s)),
    integral_congr_ae (ae_restrict_of_ae (itoCont_version hB j T f t))]
  rcases le_total s T with hs | hs
  · exact (setIntegral_itoAt hB j T (min_le_min_right T hst) (by rwa [min_eq_left hs]) f).symm
  · rw [min_eq_right hs,min_eq_right (hs.trans hst)]

/-- The existing elementary class for the constant unit loading. -/
def unitClass [IsFiniteMeasure μ] (T : ℝ≥0) : Lp ℝ 2 (predMeasure ℱ μ T) :=
  emb μ T (rect (show (0:ℝ≥0) ≤ T from bot_le) le_rfl (F := univ) MeasurableSet.univ)

theorem unitClass_integral [IsProbabilityMeasure μ] (hB : BrownianFiltration μ ℱ B)
    (j : J) (T t : ℝ≥0) (ht : t ≤ T) :
    ⇑(itoAt hB j T t (unitClass T)) =ᵐ[μ] fun ω ↦ B j t ω-B j 0 ω := by
  simpa only [unitClass,Set.indicator_univ,min_eq_right ht,min_eq_left (show (0:ℝ≥0) ≤ t from zero_le)] using
    itoAt_rect hB j (show (0:ℝ≥0) ≤ T from bot_le) le_rfl
      (F := univ) MeasurableSet.univ t

/-- The zero-time integral is zero as an L2 class. -/
theorem integral_zero_time [IsProbabilityMeasure μ] (hB : BrownianFiltration μ ℱ B)
    (j : J) (T : ℝ≥0) (f : Lp ℝ 2 (predMeasure ℱ μ T)) : itoAt hB j T 0 f = 0 := by
  apply Lp.ext
  have h := itoCont_version hB j T f 0
  have hz : itoCont B j T f 0 = fun _ ↦ (0:ℝ) := funext (itoCont_zero j T f)
  rw [hz, min_eq_left (show (0:ℝ≥0) ≤ T from zero_le)] at h
  change (fun _ ↦ (0:ℝ)) =ᵐ[μ] itoAt hB j T 0 f at h
  exact h.symm.trans (Lp.coeFn_zero ℝ 2 μ).symm

/-- Restricting a weighted class to the prefix gives the original integral at
that prefix endpoint. -/
theorem integral_prefix [IsProbabilityMeasure μ] (hB : BrownianFiltration μ ℱ B)
    (j : J) {T U : ℝ≥0} (hUT : U ≤ T) (f : Lp ℝ 2 (predMeasure ℱ μ T)) :
    itoAt hB j T T (restrictPred (Ioc 0 U ×ˢ (univ : Set Ω))
      (measurableSet_predictable_Ioc_prod 0 U MeasurableSet.univ) f) = itoAt hB j T U f := by
  rw [itoAt_restrict_Ioc hB j T T (a := 0) (b := U) (show (0:ℝ≥0) ≤ U from bot_le) MeasurableSet.univ,
    min_eq_right hUT,min_eq_right (show (0:ℝ≥0) ≤ T from zero_le),integral_zero_time,sub_zero]
  apply Lp.ext
  simpa only [Set.indicator_univ] using coeFn_indicatorCLM univ MeasurableSet.univ (itoAt hB j T U f)

/-- Prefix stochastic sums against the source itself converge to the same
fixed-horizon martingale. This supplies all deterministic times for Itô. -/
theorem source_prefix_riemann [IsProbabilityMeasure μ] (hB : BrownianFiltration μ ℱ B)
    (j : J) {T U : ℝ≥0} (hUT : U ≤ T) (w : ℝ≥0 → Ω → ℝ)
    (hw : IsStronglyPredictable ℱ w) {C : ℝ} (hC : ∀ t ω, |w t ω| ≤ C)
    (hc : ∀ ω, ContinuousOn (fun t ↦ w t ω) (Icc 0 U)) :
    TendstoInMeasure μ (fun n ω ↦ ∑ k ∈ Finset.range n,
      w (unifPart U n k) ω*(B j (unifPart U n (k+1)) ω-B j (unifPart U n k) ω)) atTop
      (itoAt hB j T U (mulWeight T w hw hC (unitClass T))) := by
  have hLp := ((itoAt hB j T T).continuous.tendsto _).comp
    (prefixStep_tendsto T U w hw hC hc (unitClass T))
  rw [integral_prefix hB j hUT] at hLp
  have hlim := tendstoInMeasure_of_tendsto_eLpNorm (by norm_num : (2:ℝ≥0∞) ≠ 0)
    ((Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).mp hLp)
  apply hlim.congr ?_ (EventuallyEq.refl _ _)
  intro n
  have hterm (k : ℕ) (hk : k ∈ Finset.range n) :
      ⇑(itoAt hB j T T (mulBand T (unifPart_mono U n (Nat.le_succ k))
        (w (unifPart U n k)) (hw.stronglyAdapted _).measurable (hC _) (unitClass T))) =ᵐ[μ]
      fun ω ↦ w (unifPart U n k) ω *
        (B j (unifPart U n (k+1)) ω-B j (unifPart U n k) ω) := by
    have hk0 : unifPart U n k ≤ T := (unifPart_le_T (Finset.mem_range.mp hk).le).trans hUT
    have hk1 : unifPart U n (k+1) ≤ T := (unifPart_le_T (Finset.mem_range.mp hk)).trans hUT
    have h := coeFn_itoAt_mulBand hB j T T (unifPart_mono U n (Nat.le_succ k))
      (w (unifPart U n k)) (hw.stronglyAdapted _).measurable (hC _) (unitClass T)
    rw [min_eq_right hk0,min_eq_right hk1] at h
    filter_upwards [h,unitClass_integral hB j T _ hk0,unitClass_integral hB j T _ hk1]
      with ω hω h0 h1
    rw [hω,h0,h1]
    ring
  change (fun ω ↦ (itoAt hB j T T (prefixStep T U w hw.stronglyAdapted hC n (unitClass T))) ω) =ᵐ[μ] _
  simp only [prefixStep,sum_apply,map_sum]
  refine (Lp.coeFn_fun_finsetSum _ _).trans ?_
  filter_upwards [(eventually_all_finset _).mpr hterm] with ω hω
  exact Finset.sum_congr rfl hω

end
end MindFormal.ScalarExit

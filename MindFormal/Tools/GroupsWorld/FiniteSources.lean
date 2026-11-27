import MindFormal.Tools.GroupsWorld.OriginalIntegral
import MindFormal.Tools.ItoBounds
set_option linter.style.header false
set_option maxSynthPendingDepth 5

/-!
Finite partial sums on the original Brownian ground. The estimates use the
sum of the squared source integrand norms, and have no source-cardinality
factor. Integrands may depend on the entire common past.
-/

namespace MindFormal.GroupsWorld
noncomputable section
open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal InnerProductSpace Topology symmDiff
open ItoFiltration

variable {Ω J : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ}

/-- A scalar original continuous integral is a martingale, without a finite
source-bank hypothesis. -/
theorem scalar_martingale (hB : BrownianFiltration μ ℱ B) (j : J) (T : ℝ≥0)
    (f : Lp ℝ 2 (predMeasure ℱ μ T)) :
    Martingale (itoCont B j T f) ℱ μ := by
  have hadapt := itoCont_adapted hB j T f
  have hint : ∀ t, Integrable (itoCont B j T f t) μ := fun t ↦
    ((Lp.memLp (itoAt hB j T (min t T) f)).integrable one_le_two).congr
      (itoCont_version hB j T f t).symm
  refine ⟨hadapt, fun s t hst ↦ ?_⟩
  symm
  refine ae_eq_condExp_of_forall_setIntegral_eq (ℱ.le s) (hint t)
    (fun F _ _ ↦ (hint s).integrableOn) (fun F hF _ ↦ ?_)
    (hadapt s).aestronglyMeasurable
  rw [integral_congr_ae (ae_restrict_of_ae (itoCont_version hB j T f s)),
    integral_congr_ae (ae_restrict_of_ae (itoCont_version hB j T f t))]
  rcases le_total s T with hsT | hTs
  · exact (setIntegral_itoAt hB j T (min_le_min_right T hst) (F := F)
      (by rwa [min_eq_left hsT]) f).symm
  · rw [min_eq_right hTs, min_eq_right (hTs.trans hst)]

/-- Finite sums of the original scalar continuous versions. -/
def finiteIntegral (B : J → ℝ≥0 → Ω → ℝ) (T : ℝ≥0)
    (f : J → Lp ℝ 2 (predMeasure ℱ μ T)) (s : Finset J)
    (t : ℝ≥0) (ω : Ω) : ℝ :=
  ∑ j ∈ s, itoCont B j T (f j) t ω

theorem finiteIntegral_continuous (hB : BrownianFiltration μ ℱ B) (T : ℝ≥0)
    (f : J → Lp ℝ 2 (predMeasure ℱ μ T)) (s : Finset J) :
    ∀ᵐ ω ∂μ, Continuous fun t ↦ finiteIntegral B T f s t ω := by
  filter_upwards [ae_all_iff.mpr fun j : s ↦ itoCont_continuous hB j T (f j)]
    with ω hω
  exact continuous_finsetSum s fun j hj ↦ hω ⟨j, hj⟩

theorem finiteIntegral_martingale (hB : BrownianFiltration μ ℱ B) (T : ℝ≥0)
    (f : J → Lp ℝ 2 (predMeasure ℱ μ T)) (s : Finset J) :
    Martingale (finiteIntegral B T f s) ℱ μ := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have hz : finiteIntegral B T f ∅ = 0 := by
      funext t ω
      simp [finiteIntegral]
    rw [hz]
    exact martingale_zero ℝ ℱ μ
  | @insert j s hj hs =>
    have heq : finiteIntegral B T f (insert j s)
        = itoCont B j T (f j) + finiteIntegral B T f s := by
      funext t ω
      simp [finiteIntegral, Finset.sum_insert hj]
    rw [heq]
    exact (scalar_martingale hB j T (f j)).add hs

/-- Finite sums identify the same original stopped L² random variables. -/
theorem finiteIntegral_version (hB : BrownianFiltration μ ℱ B) (T : ℝ≥0)
    (f : J → Lp ℝ 2 (predMeasure ℱ μ T)) (s : Finset J) (t : ℝ≥0) :
    finiteIntegral B T f s t =ᵐ[μ]
      ⇑(∑ j ∈ s, itoAt hB j T (min t T) (f j)) := by
  refine Filter.EventuallyEq.trans ?_ (Lp.coeFn_fun_finsetSum s _).symm
  filter_upwards [ae_all_iff.mpr fun j : s ↦ itoCont_version hB j T (f j) t] with ω hω
  exact Finset.sum_congr rfl fun j hj ↦ hω ⟨j, hj⟩

theorem finiteIntegral_memLp (hB : BrownianFiltration μ ℱ B) (T : ℝ≥0)
    (f : J → Lp ℝ 2 (predMeasure ℱ μ T)) (s : Finset J) (t : ℝ≥0) :
    MemLp (finiteIntegral B T f s t) 2 μ :=
  (Lp.memLp _).ae_eq (finiteIntegral_version hB T f s t).symm

omit [IsProbabilityMeasure μ] in
theorem lp_integral_sq (Z : Lp ℝ 2 μ) : ∫ ω, (Z ω) ^ 2 ∂μ = ‖Z‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  simp only [RCLike.inner_apply, conj_trivial, sq]

theorem finiteIntegral_terminal_diff_version (hB : BrownianFiltration μ ℱ B)
    (T : ℝ≥0) (f : J → Lp ℝ 2 (predMeasure ℱ μ T)) (s u : Finset J) :
    (fun ω ↦ finiteIntegral B T f s T ω - finiteIntegral B T f u T ω)
      =ᵐ[μ] ⇑((∑ j ∈ s, ito hB j T (f j)) - ∑ j ∈ u, ito hB j T (f j)) := by
  refine ((finiteIntegral_version hB T f s T).sub
    (finiteIntegral_version hB T f u T)).trans ?_
  simpa only [min_self, ito] using (Lp.coeFn_sub _ _).symm

theorem finiteIntegral_terminal_diff_integral (hB : BrownianFiltration μ ℱ B)
    (T : ℝ≥0) (f : J → Lp ℝ 2 (predMeasure ℱ μ T)) (s u : Finset J) :
    ∫ ω, (finiteIntegral B T f s T ω - finiteIntegral B T f u T ω) ^ 2 ∂μ
      = ‖(∑ j ∈ s, ito hB j T (f j)) - ∑ j ∈ u, ito hB j T (f j)‖ ^ 2 := by
  rw [← lp_integral_sq]
  apply integral_congr_ae
  filter_upwards [finiteIntegral_terminal_diff_version hB T f s u] with ω hω
  rw [hω]

/-- Squared norm of a difference of finite original-source sums. -/
theorem finiteIntegral_terminal_norm [DecidableEq J]
    (hB : BrownianFiltration μ ℱ B) (T : ℝ≥0)
    (f : J → Lp ℝ 2 (predMeasure ℱ μ T)) (s u : Finset J) :
    ‖(∑ j ∈ s, ito hB j T (f j)) - ∑ j ∈ u, ito hB j T (f j)‖ ^ 2
      = ∑ j ∈ s ∆ u, ‖f j‖ ^ 2 := by
  rw [Finset.symmDiff_def, Finset.sum_union disjoint_sdiff_sdiff]
  exact @OrthogonalFamily.norm_sq_sdiff_sum ℝ (Lp ℝ 2 μ) _ _ _ J
    (fun _ : J ↦ Lp ℝ 2 (predMeasure ℱ μ T))
    (fun _ ↦ inferInstance) (fun _ ↦ inferInstance)
    (sourceIsometry hB T) (sourceIsometry_orthogonal hB T) inferInstance f s u

/-- Second moment of a finite-sum difference, on the actual continuous
versions rather than separately selected representatives. -/
theorem finiteIntegral_terminal_moment [DecidableEq J]
    (hB : BrownianFiltration μ ℱ B) (T : ℝ≥0)
    (f : J → Lp ℝ 2 (predMeasure ℱ μ T)) (s u : Finset J) :
    ∫⁻ ω, ‖finiteIntegral B T f s T ω - finiteIntegral B T f u T ω‖ₑ ^ 2 ∂μ
      = ENNReal.ofReal (∑ j ∈ s ∆ u, ‖f j‖ ^ 2) := by
  let Z : Lp ℝ 2 μ := (∑ j ∈ s, ito hB j T (f j)) - ∑ j ∈ u, ito hB j T (f j)
  have hver : (fun ω ↦ finiteIntegral B T f s T ω - finiteIntegral B T f u T ω)
      =ᵐ[μ] ⇑Z := by
    refine ((finiteIntegral_version hB T f s T).sub
      (finiteIntegral_version hB T f u T)).trans ?_
    simpa only [Z, min_self, ito] using (Lp.coeFn_sub _ _).symm
  have hlin : (∫⁻ ω, ‖finiteIntegral B T f s T ω - finiteIntegral B T f u T ω‖ₑ ^ 2 ∂μ)
      = ∫⁻ ω, ‖Z ω‖ₑ ^ 2 ∂μ := by
    apply lintegral_congr_ae
    filter_upwards [hver] with ω hω
    rw [hω]
  rw [hlin, lintegral_enorm_sq (Lp.memLp Z)]
  have hn : ∫ ω, (Z ω) ^ 2 ∂μ = ‖Z‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    simp only [RCLike.inner_apply, conj_trivial, sq]
  rw [hn, finiteIntegral_terminal_norm hB T f s u]

/-- The source-count-independent S² difference estimate. -/
theorem finiteIntegral_maximal [DecidableEq J]
    (hB : BrownianFiltration μ ℱ B) (T : ℝ≥0)
    (f : J → Lp ℝ 2 (predMeasure ℱ μ T)) (s u : Finset J) :
    ∫⁻ ω, (⨆ t ≤ T,
      ‖finiteIntegral B T f s t ω - finiteIntegral B T f u t ω‖ₑ) ^ 2 ∂μ
      ≤ 4 * ENNReal.ofReal (∑ j ∈ s ∆ u, ‖f j‖ ^ 2) := by
  have hm := (finiteIntegral_martingale hB T f s).sub
    (finiteIntegral_martingale hB T f u)
  have hc : ∀ᵐ ω ∂μ, Continuous fun t ↦
      finiteIntegral B T f s t ω - finiteIntegral B T f u t ω := by
    filter_upwards [finiteIntegral_continuous hB T f s,
      finiteIntegral_continuous hB T f u] with ω hs hu
    exact hs.sub hu
  simpa only [Pi.sub_apply, finiteIntegral_terminal_moment hB T f s u] using
    martingale_sup_sq hm hc T

end
end MindFormal.GroupsWorld

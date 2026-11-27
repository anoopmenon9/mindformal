import MindFormal.Tools.A617Settling.ShiftIdentity
set_option linter.style.header false

/-! Actual step shifts and their original stochastic integral, cross-energy
and squared energy. The coefficient can be any bounded entering-past read. -/
namespace MindFormal.A617Settling
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology ItoFiltration GroupsWorld
open scoped NNReal ENNReal
open MathFin.ItoIntegralL2 (timeMeasure)
attribute [local instance] Classical.decEq Classical.propDecidable
variable {Ω J : Type*} [mΩ : MeasurableSpace Ω] [Fintype J]
  {ℱ : Filtration ℝ≥0 mΩ} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {B : J → ℝ≥0 → Ω → ℝ} {T a b : ℝ≥0}

def vectorStep (hab : a ≤ b) (hbT : b ≤ T) (Z : Ω → J → ℝ)
    (hZ : Measurable[ℱ a] Z) {K : ℝ} (hK : ∀ j ω, |Z ω j| ≤ K) (j : J) : bdd ℱ T :=
  elementary hab hbT (fun ω ↦ Z ω j) ((measurable_pi_apply j).comp hZ) (hK j)

omit [Fintype J] in
theorem vectorStep_bound (hab : a ≤ b) (hbT : b ≤ T) (Z : Ω → J → ℝ)
    (hZ : Measurable[ℱ a] Z) {K : ℝ} (hK : ∀ j ω, |Z ω j| ≤ K) (h0 : 0 ≤ K) :
    ∀ j, ∀ᵐ p ∂predMeasure ℱ μ T, |emb μ T (vectorStep hab hbT Z hZ hK j) p| ≤ K := by
  intro j
  filter_upwards [coeFn_emb T (vectorStep hab hbT Z hZ hK j)] with p hp
  rw [hp]
  change |(elementary hab hbT (fun ω ↦ Z ω j) _ (hK j)).val p.1 p.2| ≤ K
  rw [elementary_eval]
  split_ifs
  · exact hK j p.2
  · simpa only [abs_zero] using h0

theorem vectorStep_ito (hB : BrownianFiltration μ ℱ B)
    (hab : a ≤ b) (hbT : b ≤ T) (Z : Ω → J → ℝ)
    (hZ : Measurable[ℱ a] Z) {K : ℝ} (hK : ∀ j ω, |Z ω j| ≤ K) :
    (itoVec hB T (fun j ↦ emb μ T (vectorStep hab hbT Z hZ hK j)) : Ω → ℝ) =ᵐ[μ]
      fun ω ↦ ∑ j, Z ω j * (B j b ω - B j a ω) := by
  filter_upwards [simpleVec_ae hB T (vectorStep hab hbT Z hZ hK)] with ω hω
  rw [hω]
  apply Finset.sum_congr rfl
  intro j _
  rw [simpleIto_of_le j _ (vectorStep hab hbT Z hZ hK j).property, Finsupp.sum]
  have hs : (vectorStep hab hbT Z hZ hK j).val.value.support ⊆ {(a,b)} :=
    Finsupp.support_single_subset
  rw [Finset.sum_subset hs (fun p _ hp ↦ by rw [Finsupp.notMem_support_iff.mp hp]; simp),
    Finset.sum_singleton]
  simp only [vectorStep, elementary, Finsupp.single_eq_same]

theorem vectorStep_cov (f : J → Lp ℝ 2 (predMeasure ℱ μ T))
    (hab : a ≤ b) (hbT : b ≤ T) (Z : Ω → J → ℝ)
    (hZ : Measurable[ℱ a] Z) {K : ℝ} (hK : ∀ j ω, |Z ω j| ≤ K) :
    rowCovPath (finiteRow T f)
      (finiteRow T (fun j ↦ emb μ T (vectorStep hab hbT Z hZ hK j))) T =ᵐ[μ]
        fun ω ↦ ∫ s in Ioc a b, ∑ j, f j (s,ω) * Z ω j ∂timeMeasure := by
  let V := vectorStep hab hbT Z hZ hK
  let β : ℝ≥0 × Ω → ℝ := fun p ↦ ∑ j, f j p * (V j).val p.1 p.2
  have hβ : Measurable[ℱ.predictable] β := by
    let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
    exact Finset.measurable_sum _ fun j _ ↦
      (Lp.stronglyMeasurable (f j)).measurable.mul (V j).val.isStronglyPredictable.measurable
  have he : rowCovDensity (finiteRow T f) (finiteRow T (fun j ↦ emb μ T (V j)))
      =ᵐ[predMeasure ℱ μ T] β := by
    filter_upwards [ae_all_iff.mpr fun j ↦ coeFn_emb T (V j)] with p hp
    rw [rowCovDensity, tsum_fintype]
    exact Finset.sum_congr rfl fun j _ ↦ congrArg (f j p * ·) (hp j)
  have hd := driftPath_congr_pred T (rowCovDensity_measurable _ _) hβ he
  filter_upwards [hd] with ω hω
  change driftPath _ T T ω = _
  rw [hω]
  change (∫ s in Ioc 0 (min T T), β (s,ω) ∂timeMeasure) = _
  rw [min_self]
  have hp (s : ℝ≥0) : β (s,ω) = (Ioc a b).indicator
      (fun s ↦ ∑ j, f j (s,ω) * Z ω j) s := by
    change (∑ j, f j (s,ω) * (vectorStep hab hbT Z hZ hK j).val s ω) = _
    by_cases hs : s ∈ Ioc a b
    · simp only [vectorStep, elementary_eval, ite_eq_left hs, Set.indicator_of_mem hs]
    · simp only [vectorStep, elementary_eval, ite_eq_right hs, mul_zero, Finset.sum_const_zero,
        Set.indicator_of_notMem hs]
  rw [integral_congr_ae (Eventually.of_forall hp), setIntegral_indicator measurableSet_Ioc,
    inter_eq_right.mpr (Ioc_subset_Ioc (show (0 : ℝ≥0) ≤ a by positivity) hbT)]

theorem vectorStep_energy (hab : a ≤ b) (hbT : b ≤ T) (Z : Ω → J → ℝ)
    (hZ : Measurable[ℱ a] Z) {K : ℝ} (hK : ∀ j ω, |Z ω j| ≤ K) :
    rowEnergyPath (finiteRow T (fun j ↦ emb μ T (vectorStep hab hbT Z hZ hK j))) T =ᵐ[μ]
      fun ω ↦ ((b : ℝ) - a) * ∑ j, Z ω j ^ 2 := by
  let V := vectorStep hab hbT Z hZ hK
  let β : ℝ≥0 × Ω → ℝ := fun p ↦ ∑ j, (V j).val p.1 p.2 ^ 2
  have hβ : Measurable[ℱ.predictable] β := by
    let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
    exact Finset.measurable_sum _ fun j _ ↦ (V j).val.isStronglyPredictable.measurable.pow_const 2
  have he : rowEnergyDensity (finiteRow T (fun j ↦ emb μ T (V j)))
      =ᵐ[predMeasure ℱ μ T] β := by
    filter_upwards [ae_all_iff.mpr fun j ↦ coeFn_emb T (V j)] with p hp
    rw [rowEnergyDensity_eq, tsum_fintype]
    exact Finset.sum_congr rfl fun j _ ↦ congrArg (· ^ 2) (hp j)
  have hd := driftPath_congr_pred T (rowEnergyDensity_measurable _) hβ he
  filter_upwards [hd] with ω hω
  change driftPath _ T T ω = _
  rw [hω]
  change (∫ s in Ioc 0 (min T T), β (s,ω) ∂timeMeasure) = _
  rw [min_self]
  have hp (s : ℝ≥0) : β (s,ω) = (Ioc a b).indicator (fun _ ↦ ∑ j, Z ω j ^ 2) s := by
    change (∑ j, (vectorStep hab hbT Z hZ hK j).val s ω ^ 2) = _
    by_cases hs : s ∈ Ioc a b
    · simp only [vectorStep, elementary_eval, ite_eq_left hs, Set.indicator_of_mem hs]
    · simp only [vectorStep, elementary_eval, ite_eq_right hs, zero_pow (by decide : 2 ≠ 0),
        Finset.sum_const_zero, Set.indicator_of_notMem hs]
  rw [integral_congr_ae (Eventually.of_forall hp), setIntegral_indicator measurableSet_Ioc,
    inter_eq_right.mpr (Ioc_subset_Ioc (show (0 : ℝ≥0) ≤ a by positivity) hbT),
    integral_const]
  simp only [Measure.real, Measure.restrict_apply_univ, MathFin.ItoIntegralL2.timeMeasure_Ioc,
    smul_eq_mul]
  rw [ENNReal.toReal_ofReal (show 0 ≤ (b : ℝ) - a from
    sub_nonneg.mpr (by exact_mod_cast hab))]

end
end MindFormal.A617Settling

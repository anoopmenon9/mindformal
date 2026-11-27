import MindFormal.Tools.A695LearningValue.ConditionalLabels

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A695LearningValue
noncomputable section
open Set MeasureTheory
open scoped BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

namespace ConditionalLabels
variable {Ω L : Type*} [mΩ : MeasurableSpace Ω] [Fintype L] [MeasurableSpace L]
    [MeasurableSingletonClass L] {μ : Measure Ω} [IsProbabilityMeasure μ]

omit [MeasurableSpace L] [MeasurableSingletonClass L] [IsProbabilityMeasure μ] in
theorem law_mass_measurable (past : MeasurableSpace Ω) (hm : past ≤ mΩ)
    (label : Ω → L) (fallback i : L) :
    Measurable[mΩ] (fun ω ↦ (law (mΩ := mΩ) (μ := μ) past label fallback ω).mass i) := by
  classical
  have hr (j : L) : Measurable[mΩ] (raw (mΩ := mΩ) (μ := μ) past label j) :=
    stronglyMeasurable_condExp.measurable.mono hm le_rfl
  have hg : MeasurableSet[mΩ] {ω | (∀ j, 0 ≤ raw (mΩ := mΩ) (μ := μ) past label j ω) ∧
      ∑ j, raw (mΩ := mΩ) (μ := μ) past label j ω=1} :=
    (show MeasurableSet[mΩ] {ω | ∀ j, 0 ≤ raw (mΩ := mΩ) (μ := μ) past label j ω} from by
      simpa only [Set.ofPred_forall] using
        MeasurableSet.iInter (fun j ↦ measurableSet_le measurable_const (hr j))).inter
      (measurableSet_eq_fun (Finset.measurable_sum _ fun j _ ↦ hr j) measurable_const)
  convert Measurable.ite hg (hr i)
    (measurable_const (a := if i=fallback then (1:ℝ) else 0)) using 1
  · funext ω
    simp only [law]
    split_ifs <;> simp_all
  · exact fun _ ↦ Classical.propDecidable _

end ConditionalLabels
namespace PriceStatistics
variable {L : Type*} [Fintype L]

def independentRead (p q : Law L) : Law (L × L) where
  mass z := p.mass z.1*q.mass z.2
  nonnegative z := mul_nonneg (p.nonnegative _) (q.nonnegative _)
  total := by simp [Fintype.sum_prod_type,← Finset.mul_sum,p.total,q.total]

/-- Conditional independence is precisely the product experiment.
No assertion of independence of the two coupled physical runs is used. -/
theorem independent_distinction (p q : Law L) :
    (∑ z : L × L, if z.1≠z.2 then (independentRead p q).mass z else 0)=distinction p q := by
  have hs : (∑ z : L × L, if z.1=z.2 then (independentRead p q).mass z else 0)=dot p q := by
    simp [Fintype.sum_prod_type,independentRead,dot]
  have ht := (independentRead p q).total
  have hsplit : (∑ z : L × L, if z.1≠z.2 then (independentRead p q).mass z else 0)+
      (∑ z : L × L, if z.1=z.2 then (independentRead p q).mass z else 0)=1 := by
    rw [← Finset.sum_add_distrib]
    convert ht using 1
    apply Finset.sum_congr rfl
    intro z _
    split_ifs <;> simp_all
  unfold distinction
  linarith

theorem excess_nonnegative (p q : Law L) : 0 ≤ excess p q := by
  unfold excess
  positivity

theorem excess_le_card (p q : Law L) : excess p q ≤ Fintype.card L/2 := by
  have hs : (∑ i, (p.mass i-q.mass i)^2) ≤ ∑ _i : L, (1:ℝ) := by
    apply Finset.sum_le_sum
    intro i _
    nlinarith [p.nonnegative i,q.nonnegative i,mass_le_one p i,mass_le_one q i]
  simpa only [excess,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one] using
    div_le_div_of_nonneg_right hs (by norm_num : (0:ℝ)≤2)

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- The shared random training state is averaged after forming the
conditional product, including the no-arrival atom. -/
def average (μ : Measure Ω) (seed : Set Ω) (f : Ω → ℝ) : ℝ :=
  (∫ ω in seed, f ω ∂μ)/μ.real seed

theorem average_lower {seed : Set Ω} (hs : MeasurableSet seed) (hpos : 0 < μ seed)
    {f : Ω → ℝ} (hf : Integrable f μ) {a : ℝ}
    (ha : ∀ᵐ ω ∂μ, ω ∈ seed → a ≤ f ω) :
    a ≤ average μ seed f := by
  have hp : 0 < μ.real seed := ENNReal.toReal_pos hpos.ne' (measure_ne_top _ _)
  apply (le_div_iff₀ hp).mpr
  have hh := integral_mono_ae (integrable_const a) hf.integrableOn
    ((ae_restrict_iff' hs).mpr ha)
  simpa only [setIntegral_const,smul_eq_mul,mul_comm] using hh

theorem average_upper {seed : Set Ω} (hs : MeasurableSet seed) (hpos : 0 < μ seed)
    {f : Ω → ℝ} (hf : Integrable f μ) {a : ℝ}
    (ha : ∀ᵐ ω ∂μ, ω ∈ seed → f ω ≤ a) :
    average μ seed f ≤ a := by
  have hp : 0 < μ.real seed := ENNReal.toReal_pos hpos.ne' (measure_ne_top _ _)
  apply (div_le_iff₀ hp).mpr
  have hh := integral_mono_ae hf.integrableOn (integrable_const a)
    ((ae_restrict_iff' hs).mpr ha)
  simpa only [setIntegral_const,smul_eq_mul,mul_comm] using hh

theorem distinction_integrable (p q : Ω → Law L)
    (hp : ∀ i, Measurable (fun ω ↦ (p ω).mass i))
    (hq : ∀ i, Measurable (fun ω ↦ (q ω).mass i)) :
    Integrable (fun ω ↦ distinction (p ω) (q ω)) μ := by
  have hm : Measurable (fun ω ↦ distinction (p ω) (q ω)) :=
    measurable_const.sub (Finset.measurable_sum _ fun i _ ↦ (hp i).mul (hq i))
  apply (integrable_const (1:ℝ)).mono' hm.aestronglyMeasurable
  exact Filter.Eventually.of_forall fun ω ↦ by
    change |1-dot (p ω) (q ω)| ≤ 1
    rw [abs_of_nonneg (sub_nonneg.mpr (dot_le_one _ _))]
    exact sub_le_self _ (dot_nonnegative _ _)

theorem excess_integrable (p q : Ω → Law L)
    (hp : ∀ i, Measurable (fun ω ↦ (p ω).mass i))
    (hq : ∀ i, Measurable (fun ω ↦ (q ω).mass i)) :
    Integrable (fun ω ↦ excess (p ω) (q ω)) μ := by
  have hm : Measurable (fun ω ↦ excess (p ω) (q ω)) :=
    (Finset.measurable_sum _ fun i _ ↦ ((hp i).sub (hq i)).pow_const 2).div_const 2
  apply (integrable_const ((Fintype.card L:ℝ)/2)).mono' hm.aestronglyMeasurable
  exact Filter.Eventually.of_forall fun ω ↦ by
    rw [Real.norm_eq_abs,abs_of_nonneg (excess_nonnegative _ _)]
    exact excess_le_card _ _

end PriceStatistics
end
end MindFormal.A695LearningValue

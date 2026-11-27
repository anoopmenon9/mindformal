import MindFormal.Tools.GroupsWorld.CertifiedWaiting
import Mathlib.MeasureTheory.Measure.Real
set_option linter.style.header false

/-! Conditional stage bounds retain the selected post-quote history.
All trials in the sum are disjoint meeting/role events. -/

namespace MindFormal.A595Trade
noncomputable section
open MeasureTheory Set
open scoped BigOperators

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem conditional_stage_lower (past : MeasurableSpace Ω) (hsub : past ≤ mΩ)
    {enter next : Set Ω} (he : MeasurableSet[past] enter)
    (hn : MeasurableSet[mΩ] next) {q : ℝ}
    (hl : ∀ᵐ ω ∂μ, ω ∈ enter → q ≤ μ[next.indicator (1 : Ω → ℝ) | past] ω) :
    q * μ.real enter ≤ μ.real (enter ∩ next) := by
  have h := GroupsWorld.certified_survival_step (mΩ := mΩ) hsub he hn
    (Subset.refl (enter \ next)) hl
  have hd := measureReal_inter_add_sdiff (μ := μ) (s := enter) hn
  linarith

theorem stages_factor {ι : Type*} [Fintype ι]
    (meeting quote assent : ι → Set Ω) (rho Q gamma : ι → ℝ)
    (mq ma : ι → MeasurableSpace Ω) (hqsub : ∀ i, mq i ≤ mΩ) (hasub : ∀ i, ma i ≤ mΩ)
    (he : ∀ i, MeasurableSet[mq i] (meeting i))
    (hq : ∀ i, MeasurableSet (quote i)) (ha : ∀ i, MeasurableSet (assent i))
    (heq : ∀ i, MeasurableSet[ma i] (meeting i ∩ quote i))
    (hdisj : Pairwise (fun i j ↦ Disjoint (meeting i) (meeting j)))
    (hr : ∀ i, rho i ≤ μ.real (meeting i))
    (hQ : ∀ i, 0 ≤ Q i) (hg : ∀ i, 0 ≤ gamma i)
    (hql : ∀ i, ∀ᵐ ω ∂μ, ω ∈ meeting i → Q i ≤
      μ[(quote i).indicator (1 : Ω → ℝ) | mq i] ω)
    (hal : ∀ i, ∀ᵐ ω ∂μ, ω ∈ meeting i ∩ quote i → gamma i ≤
      μ[(assent i).indicator (1 : Ω → ℝ) | ma i] ω)
    {outcome : Set Ω} (himplemented : ∀ i, meeting i ∩ quote i ∩ assent i ⊆ outcome) :
    (∑ i, rho i * Q i * gamma i) ≤ μ.real outcome := by
  have hl (i : ι) : rho i * Q i * gamma i ≤ μ.real (meeting i ∩ quote i ∩ assent i) := by
    have h1 := conditional_stage_lower (mΩ := mΩ) (mq i) (hqsub i) (he i) (hq i) (hql i)
    have h2 := conditional_stage_lower (mΩ := mΩ) (ma i) (hasub i) (heq i) (ha i) (hal i)
    calc
      _ ≤ (Q i * μ.real (meeting i)) * gamma i := by
        exact mul_le_mul_of_nonneg_right
          (by nlinarith [mul_le_mul_of_nonneg_left (hr i) (hQ i)]) (hg i)
      _ ≤ μ.real (meeting i ∩ quote i) * gamma i := mul_le_mul_of_nonneg_right h1 (hg i)
      _ ≤ _ := by simpa only [mul_comm] using h2
  have hm (i : ι) : MeasurableSet (meeting i ∩ quote i ∩ assent i) :=
    ((hqsub i _ (he i)).inter (hq i)).inter (ha i)
  calc
    _ ≤ ∑ i, μ.real (meeting i ∩ quote i ∩ assent i) := Finset.sum_le_sum (fun i _ ↦ hl i)
    _ = μ.real (⋃ i, meeting i ∩ quote i ∩ assent i) := by
      symm
      exact measureReal_iUnion_fintype (fun i j hij ↦ (hdisj hij).mono
        (inter_subset_left.trans inter_subset_left) (inter_subset_left.trans inter_subset_left)) hm
    _ ≤ _ := measureReal_mono (iUnion_subset himplemented)

end
end MindFormal.A595Trade

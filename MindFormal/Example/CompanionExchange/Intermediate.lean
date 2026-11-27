import MindFormal.Example.CompanionExchange.Outcomes

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.CompanionExchange
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld ReceiptTiming
open scoped NNReal

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 mΩ} [ℱ.IsRightContinuous]
  {K : Fin 2 → ℝ} {hε : 0 < epsilon} {hε1 : epsilon ≤ 1}
  {hK : ∀ j, K j ∈ Icc (0 : ℝ) 1}
  {B : PairSource → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  {r : PrimitiveGroup.NativeContinuation (exchangeGroup hε hε1 hK) hB}

structure IntermediateOutcome (L : r.Regulator) (ω : Ω) : Prop
    extends CommonOutcome L ω where
  enclosure : ∀ j, |endpointGap L ω j - referenceGap (K j)| ≤ 4*valueError
  positive : ∀ j, rewardThreshold + signAllowance < K j → 0 < endpointGap L ω j ∧
    ((completeExchange L).observed.records 11 ω j false).val.val 1 = (10, Sum.inl a)
  negative : ∀ j, K j < rewardThreshold - signAllowance → endpointGap L ω j < 0 ∧
    ((completeExchange L).observed.records 11 ω j false).val.val 1 = (10, Sum.inl b)
  band : ∀ j, rewardThreshold - signAllowance ≤ K j ∧
    K j ≤ rewardThreshold + signAllowance →
    |endpointGap L ω j| ≤ rewardSlope * |K j - rewardThreshold| + 4*valueError
  unmatched : ((rewardThreshold + signAllowance < K 0 ∧
      K 1 < rewardThreshold - signAllowance) ∨
    (K 0 < rewardThreshold - signAllowance ∧ rewardThreshold + signAllowance < K 1)) →
      ∀ t ∈ Ioc 10 (11 : ℝ), actualHolding L ω t = true

variable {L : r.Regulator} {ω : Ω} (P : ∀ j, NativeSample L ω j)

theorem endpointGap_sample (j : Fin 2) : endpointGap L ω j =
    output ((trialPath P j).state 10) a - output ((trialPath P j).state 10) b := by
  simp only [endpointGap, judgments_sample P, ite_true, Bool.false_eq_true, ite_false]

theorem intermediate_outcome (T : ∀ j, SharpTube (trialPath P j)) :
    IntermediateOutcome L ω := by
  have hp j (h : rewardThreshold + signAllowance < K j) :
      0 < endpointGap L ω j ∧
        ((completeExchange L).observed.records 11 ω j false).val.val 1 = (10, Sum.inl a) := by
    have hs := (approval_intervals P j (T j)).1 h
    exact ⟨by simpa only [endpointGap_sample P] using hs, next_of_positive P j (T j) hs⟩
  have hn j (h : K j < rewardThreshold - signAllowance) :
      endpointGap L ω j < 0 ∧
        ((completeExchange L).observed.records 11 ω j false).val.val 1 = (10, Sum.inl b) := by
    have hs := (approval_intervals P j (T j)).2.1 h
    exact ⟨by simpa only [endpointGap_sample P] using hs, next_of_negative P j (T j) hs⟩
  refine ⟨common_outcome P T, ?_, hp, hn, ?_, ?_⟩
  · intro j
    rw [endpointGap_sample P]
    simpa only [printed_radii.2] using (T j).approval_bound
  · intro j h
    rw [endpointGap_sample P]
    exact (approval_intervals P j (T j)).2.2 h
  · intro h t ht
    change allocation (fun j ↦ actionPast t (r.records 11 ω j false).val) = true
    rcases h with h | h
    · let w : Fin 2 → Content := fun j ↦ if j = 0 then a else b
      have hm j : ((completeExchange L).observed.records 11 ω j false).val.val 1 =
          (10, Sum.inl (w j)) := by
        fin_cases j
        · simpa [w] using (hp 0 h.1).2
        · simpa [w] using (hn 1 h.2).2
      simpa [w, a, b] using allocation_after_test P w hm ht
    · let w : Fin 2 → Content := fun j ↦ if j = 0 then b else a
      have hm j : ((completeExchange L).observed.records 11 ω j false).val.val 1 =
          (10, Sum.inl (w j)) := by
        fin_cases j
        · simpa [w] using (hn 0 h.1).2
        · simpa [w] using (hp 1 h.2).2
      simpa [w, a, b] using allocation_after_test P w hm ht

end
end MindFormal.CompanionExchange

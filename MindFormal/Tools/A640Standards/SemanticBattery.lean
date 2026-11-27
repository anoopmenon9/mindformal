import MindFormal.Tools.A640Standards.Threshold
import MindFormal.Tools.FiniteDecisionTests

set_option linter.style.header false

namespace MindFormal.A640Standards
noncomputable section
open scoped BigOperators

/-- The least counterexample probability is constructed from the finite
battery. Only its tested nonconclusions, not an ambient uniform law, matter. -/
theorem finite_counterexample_gap {Q : Type*} [Finite Q]
    (p : Q → ℝ) (entails : Q → Prop) (bounded : ∀ q, p q ≤ 1)
    (certain : ∀ q, p q = 1 ↔ entails q) (nonempty : ∃ q, ¬ entails q) :
    ∃ qNo, ¬ entails qNo ∧ 0 < 1-p qNo ∧
      ∀ q, ¬ entails q → 1-p qNo ≤ 1-p q := by
  classical
  let : Fintype Q := Fintype.ofFinite Q
  let non : Finset Q := Finset.univ.filter (fun q ↦ ¬ entails q)
  have hn : non.Nonempty := by
    obtain ⟨q,hq⟩ := nonempty
    exact ⟨q,by simpa [non] using hq⟩
  obtain ⟨qNo,hq,hmax⟩ := Finset.exists_max_image non p hn
  have hno : ¬ entails qNo := (Finset.mem_filter.mp hq).2
  have hlt : p qNo < 1 := lt_of_le_of_ne (bounded qNo)
    (fun he ↦ hno ((certain qNo).mp he))
  refine ⟨qNo,hno,by linarith,?_⟩
  intro q he
  have hm := hmax q (by simpa [non] using he)
  linarith

/-- Positive finite evidence gives the conditional frequency, including
its bounds. The semantic support is not an externally fitted activity unit. -/
theorem finite_conditional_bounds {W : Type*} [Fintype W]
    (weight : W → ℝ) (nonnegative : ∀ w, 0 ≤ weight w)
    (evidence conclusion : W → Prop) [DecidablePred evidence] [DecidablePred conclusion]
    (mass : 0 < ∑ w, if evidence w then weight w else 0) :
    0 ≤ (∑ w, if evidence w ∧ conclusion w then weight w else 0) /
      (∑ w, if evidence w then weight w else 0) ∧
    (∑ w, if evidence w ∧ conclusion w then weight w else 0) /
      (∑ w, if evidence w then weight w else 0) ≤ 1 := by
  have h0 : 0 ≤ ∑ w, if evidence w ∧ conclusion w then weight w else 0 := by
    apply Finset.sum_nonneg
    intro w _
    split_ifs
    · exact nonnegative w
    · exact le_rfl
  refine ⟨div_nonneg h0 mass.le,(div_le_one mass).mpr ?_⟩
  apply Finset.sum_le_sum
  intro w _
  by_cases he : evidence w <;> by_cases hc : conclusion w <;> simp [he,hc,nonnegative]

/-- Full semantic support is unnecessary: exactly the tested semantic
counterexamples must have positive conditional mass. -/
theorem tested_counterexample_certain_iff {W : Type*} [Fintype W]
    (weight : W → ℝ) (evidence conclusion : W → Prop)
    [DecidablePred evidence] [DecidablePred conclusion]
    (mass : 0 < ∑ w, if evidence w then weight w else 0)
    (counter : (¬ ∀ w, evidence w → conclusion w) →
      0 < ∑ w, if evidence w ∧ ¬ conclusion w then weight w else 0) :
    (∑ w, if evidence w ∧ conclusion w then weight w else 0) /
      (∑ w, if evidence w then weight w else 0) = 1 ↔
      ∀ w, evidence w → conclusion w := by
  have partition : (∑ w, if evidence w then weight w else 0) =
      (∑ w, if evidence w ∧ conclusion w then weight w else 0) +
        (∑ w, if evidence w ∧ ¬ conclusion w then weight w else 0) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro w _
    by_cases he : evidence w <;> by_cases hc : conclusion w <;> simp [he,hc]
  constructor
  · intro h
    have he := (div_eq_one_iff_eq mass.ne').mp h
    by_contra hn
    linarith [counter hn]
  · intro h
    have hz : (∑ w, if evidence w ∧ ¬ conclusion w then weight w else 0)=0 := by
      apply Finset.sum_eq_zero
      intro w _
      by_cases he : evidence w
      · simp [he,h w he]
      · simp [he]
    rw [hz,add_zero] at partition
    rw [← partition,div_self mass.ne']

/-- Matching all payoff contrasts transfers complete maximizing support
to the actual payoff. The product-law test is deliberately separate. -/
theorem contrast_maximizing_support {C : Type*}
    (learned payoff p : C → ℝ)
    (contrasts : ∀ a b, learned a - learned b = payoff a - payoff b)
    (support : ∀ a, 0 < p a → ∀ b, learned b ≤ learned a) :
    ∀ a, 0 < p a → ∀ b, payoff b ≤ payoff a := by
  intro a ha b
  have hc := contrasts a b
  have hs := support a ha b
  linarith

/-- The source's native maximum-selection premise and contrast calibration
therefore imply every mixed best-reply inequality, with no fitted opponent
mixture. This theorem is also usable for an explicitly enlarged game. -/
theorem bestReply_of_contrasts {C : Type*} [Fintype C]
    (learned payoff p : C → ℝ) (hp : FiniteDecision.Probability p)
    (contrasts : ∀ a b, learned a - learned b = payoff a - payoff b)
    (support : ∀ a, 0 < p a → ∀ b, learned b ≤ learned a) :
    FiniteDecision.BestReply p payoff := by
  apply (FiniteDecision.bestReply_iff p payoff).mpr
  intro b
  have hs := contrast_maximizing_support learned payoff p contrasts support
  calc
    payoff b = ∑ a, p a * payoff b := by rw [← Finset.sum_mul,hp.2,one_mul]
    _ ≤ FiniteDecision.mean p payoff := by
      apply Finset.sum_le_sum
      intro a _
      by_cases ha : 0 < p a
      · exact mul_le_mul_of_nonneg_left (hs a ha b) (hp.1 a)
      · have hz : p a = 0 := le_antisymm (le_of_not_gt ha) (hp.1 a)
        simp [hz]

/-- The weaker exact condition is maximizing support, rather than
calibration of every learned contrast. Positive mass on a strict loser
strictly lowers the average payoff. -/
theorem bestReply_support_iff {C : Type*} [Fintype C]
    (payoff p : C → ℝ) (hp : FiniteDecision.Probability p) :
    FiniteDecision.BestReply p payoff ↔
      ∀ a, 0 < p a → ∀ b, payoff b ≤ payoff a := by
  classical
  constructor
  · intro h a ha b
    have hu := (FiniteDecision.bestReply_iff p payoff).mp h
    have hs : (∑ c, p c*(FiniteDecision.mean p payoff-payoff c)) = 0 := by
      simp only [mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,hp.2,one_mul,
        FiniteDecision.mean,sub_self]
    have ht : p a*(FiniteDecision.mean p payoff-payoff a) ≤ 0 := by
      calc
        _ ≤ ∑ c, p c*(FiniteDecision.mean p payoff-payoff c) :=
          Finset.single_le_sum (fun c _ ↦ mul_nonneg (hp.1 c) (sub_nonneg.mpr (hu c)))
            (Finset.mem_univ a)
        _ = 0 := hs
    have hm : FiniteDecision.mean p payoff ≤ payoff a := by nlinarith
    exact (hu b).trans hm
  · intro hs
    exact bestReply_of_contrasts payoff payoff p hp (fun _ _ ↦ rfl) hs

end
end MindFormal.A640Standards

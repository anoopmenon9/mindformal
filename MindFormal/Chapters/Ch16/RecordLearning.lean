import MindFormal.Chapters.Ch16.CalibratedQueries
set_option linter.style.header false

namespace MindFormal.MarketLearning
noncomputable section
open Set MeasureTheory
open scoped BigOperators NNReal ENNReal

/-- Conditional redemption in a finite received stream. This is the
analyst's statistic of packets, not an update equation given to the mind. -/
def recordMean {R C O : Type*} [Fintype C] [Fintype O]
    (weight : R → C → O → ℝ) (redemption : O → ℝ) (r : R) : ℝ :=
  (∑ c, ∑ o, weight r c o * redemption o) / (∑ c, ∑ o, weight r c o)

/-- Both private - clue conditionals come from this one received joint table. -/
def clueMean {R O : Type*} [Fintype O]
    (weight : R → Bool → O → ℝ) (redemption : O → ℝ) (r : R) (clue : Bool) : ℝ :=
  (∑ o, weight r clue o * redemption o) / (∑ o, weight r clue o)

/-- Public record codes omit the clue itself. Different sampled redemption
means can nevertheless change the acquired bank on the original own - noise
history, when the computed contrast clears both complete bank errors. -/
theorem record_changes_learning {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ}
    {T Λ J R O : Type*} [Fintype T] [Fintype Λ] [Fintype J] [Fintype O]
    (E : StateExperiment Ω N n T Λ J) (z : Ω) (a : T) (b : Fin n)
    (weight : R → Bool → O → ℝ) (redemption : O → ℝ)
    (r0 r1 : R) (i j : Fin N)
    (tau amplitude coefficient attenuation rate average H error : ℝ)
    (errorI : |(E.supportHistory z).v H i b a -
      acquiredBank tau amplitude coefficient attenuation rate average
        (recordMean weight redemption r1) H| ≤ error)
    (errorJ : |(E.supportHistory z).v H j b a -
      acquiredBank tau amplitude coefficient attenuation rate average
        (recordMean weight redemption r0) H| ≤ error)
    (margin : 2 * error < contrastGain tau amplitude coefficient attenuation rate H *
      (recordMean weight redemption r1 - recordMean weight redemption r0)) :
    (∀ r : R, Prod.fst (r,false) = Prod.fst (r,true)) ∧
      (E.supportHistory z).v H j b a < (E.supportHistory z).v H i b a := by
  have h := acquired_bank_contrast tau amplitude coefficient attenuation rate average
    (recordMean weight redemption r1) (recordMean weight redemption r0) H
  exact ⟨fun _ ↦ rfl, by linarith [(abs_le.mp errorI).1, (abs_le.mp errorJ).2]⟩

/-- The reference buy / sell scores use the conditional redemption statistic
of the received record and private clue, taken from one joint table. -/
theorem sampled_trade_scores {R O : Type*} [Fintype O]
    (weight : R → Bool → O → ℝ) (redemption : O → ℝ) (record : R) (clue : Bool)
    (price scale baseline : ℝ) :
    (baseline + scale * clueMean weight redemption record clue - scale * price) - baseline =
      scale * (clueMean weight redemption record clue - price) ∧
    (baseline + scale * price - scale * clueMean weight redemption record clue) - baseline =
      -scale * (clueMean weight redemption record clue - price) := by
  exact learned_trade_scores _ _ _ _

/-- The two contingent criteria use one coherent received joint table. -/
theorem coherent_two_clue_criterion {R O : Type*} [Fintype O]
    (weight : R → Bool → O → ℝ) (redemption : O → ℝ) (record : R)
    (price : ℝ) {scale : ℝ} (hs : 0 < scale) :
    ((∀ clue, 0 < scale * (clueMean weight redemption record clue - price)) ↔
      price < min (clueMean weight redemption record false)
        (clueMean weight redemption record true)) ∧
    ((∀ clue, 0 < -scale * (clueMean weight redemption record clue - price)) ↔
      max (clueMean weight redemption record false)
        (clueMean weight redemption record true) < price) := by
  exact two_clue_criterion _ _ hs

end
end MindFormal.MarketLearning

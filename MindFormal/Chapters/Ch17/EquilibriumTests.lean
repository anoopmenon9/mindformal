import MindFormal.Run.GroupRecords
import MindFormal.Tools.FiniteDecisionTests
import MindFormal.Run.CurrentSegmentLaw
set_option linter.style.header false

namespace MindFormal.Games
noncomputable section
open scoped BigOperators
open FiniteDecision
attribute [local instance] Classical.propDecidable
variable {A C : Type*} [Fintype A] [Fintype C] [Nonempty C]

/-- Expected payoff against the actual independent opponents. Summing over
the whole product also integrates the irrelevant own coordinate to one. -/
def gamePayoff [DecidableEq A] (p : A → C → ℝ) (u : A → (A → C) → ℝ)
    (i : A) (a : C) : ℝ :=
  ∑ s : A → C, (∏ j, p j (s j)) * u i (Function.update s i a)

/-- This test is applied to the joint native free-act law, with absence
included in an enlarged game or separately proved to have zero mass. -/
def ProductLaw (μ : (A → C) → ℝ) (p : A → C → ℝ) : Prop :=
  ∀ s, μ s = ∏ i, p i (s i)

/-- The expected pure payoffs must come from the declared game against
the actual opponents; an acquired value vector is not substituted here. -/
def NashTest (μ : (A → C) → ℝ) (p payoff : A → C → ℝ) : Prop :=
  ProductLaw μ p ∧ ∀ i, BestReply (p i) (payoff i)

/-- OM2.2: product play and zero payoff regret are precisely the Nash
test, because every mixed deviation is a convex combination of pure ones. -/
theorem nash_iff_zero_regret (μ : (A → C) → ℝ) (p payoff : A → C → ℝ)
    (hp : ∀ i, Probability (p i)) :
    NashTest μ p payoff ↔ ProductLaw μ p ∧ ∀ i,
      Finset.univ.sup' Finset.univ_nonempty (payoff i) - mean (p i) (payoff i) = 0 := by
  simp only [NashTest, zero_regret_iff _ _ (hp _)]

omit [Fintype A] [Fintype C] [Nonempty C] in
/-- OM2.3's exact contrast calibration for a specified response family.
The named response-identification hypothesis is where Gaussian strict
convexity, or the corresponding theorem for another family, is needed. -/
theorem quantal_response_calibration (response : A → (C → ℝ) → (C → ℝ))
    (p learned payoff : A → C → ℝ)
    (learnedResponse : ∀ i, p i = response i (learned i))
    (responseIdentifies : ∀ i u v, response i u = response i v ↔
      ∀ a b, u a - u b = v a - v b) :
    (∀ i, p i = response i (payoff i)) ↔
      ∀ i a b, learned i a - learned i b = payoff i a - payoff i b := by
  simp only [learnedResponse, responseIdentifies]

/-- The Nash criterion with expected payoffs computed from the declared
game and actual opponents, rather than a supplied learned value array. -/
theorem game_nash_iff_zero_regret [DecidableEq A]
    (μ : (A → C) → ℝ) (p : A → C → ℝ) (u : A → (A → C) → ℝ)
    (hp : ∀ i, Probability (p i)) :
    NashTest μ p (gamePayoff p u) ↔ ProductLaw μ p ∧ ∀ i,
      Finset.univ.sup' Finset.univ_nonempty (gamePayoff p u i) -
        mean (p i) (gamePayoff p u i) = 0 :=
  nash_iff_zero_regret μ p (gamePayoff p u) hp

omit [Fintype A] [Nonempty C] in
/-- Self-confirmation is payoff optimality under a belief whose declared
linear feedback matches reality. The unobserved freedom is precisely the
feedback kernel; it is not an assertion of correct off-path beliefs. -/
theorem self_confirmation_feedback {V W : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup W] [Module ℝ W] (L : V →ₗ[ℝ] W) (belief actual : V)
    (p : C → ℝ) (payoff : V → C → ℝ) :
    (BestReply p (payoff belief) ∧ L belief = L actual) ↔
      BestReply p (payoff belief) ∧ belief - actual ∈ LinearMap.ker L := by
  rw [feedback_fiber]

/-- An actual recommendation's unnormalized obedience payoff, so a
zero-probability recommendation requires no division. -/
def obedienceGain [DecidableEq A] (μ : (A → C) → ℝ) (u : A → (A → C) → ℝ)
    (i : A) (a b : C) : ℝ :=
  ∑ s, if s i = a then μ s * (u i s - u i (Function.update s i b)) else 0

omit [Nonempty C] in
/-- OM2.6: all recommendation-conditioned inequalities suffice for every
deterministic deviation, and each inequality is recovered by changing just
that recommendation. The actual joint law need not be a product. -/
theorem correlated_obedience_iff [DecidableEq A]
    (μ : (A → C) → ℝ) (u : A → (A → C) → ℝ) (i : A) :
    (∀ a b, 0 ≤ obedienceGain μ u i a b) ↔
      ∀ f : C → C, 0 ≤ ∑ a, obedienceGain μ u i a (f a) := by
  apply obedience_iff
  intro a
  unfold obedienceGain
  apply Finset.sum_eq_zero
  intro s _
  split_ifs with h
  · rw [← h, Function.update_eq_self]
    simp
  · rfl

section CurrentSegment
open MeasureTheory
variable [Nonempty A] {H : ℝ} {N n : A → ℕ} {T Λ : A → Type*}
  [∀ a, Fintype (T a)] [∀ a, Fintype (Λ a)]
  {Memory Source R : Type*} [MeasurableSpace Memory] [MeasurableSpace Source]
  [Fintype R] [MeasurableSpace R] [MeasurableSingletonClass R] [DecidableEq C]

/-- OM2's Nash criterion applied to the joint free-act law actually read
from the current-state segment. Product structure remains a test, never an
assumed consequence of settling. Payoffs use the declared game. -/
theorem nash_current_segment [DecidableEq A]
    (program : CurrentSegmentProgram A H N n T Λ Memory Source)
    (ν : Measure Source) [IsProbabilityMeasure ν] (π : Measure program.State)
    [IsProbabilityMeasure π] (mark : program.Record → R) (hm : Measurable mark)
    (free : R → Bool) (act : R → A → C)
    (p : A → C → ℝ) (u : A → (A → C) → ℝ) (hp : ∀ i, Probability (p i)) :
    NashTest ((program.markedLaw ν π mark hm).price free act) p (gamePayoff p u) ↔
      ProductLaw ((program.markedLaw ν π mark hm).price free act) p ∧ ∀ i,
        Finset.univ.sup' Finset.univ_nonempty (gamePayoff p u i) -
          mean (p i) (gamePayoff p u i) = 0 :=
  game_nash_iff_zero_regret _ p u hp

omit [Nonempty C] in
/-- OM2's correlated obedience test on that same constructed joint law.
Every deterministic recommendation-dependent deviation is covered; no
independence or automatic equilibrium conclusion is introduced. Positive
free mass is needed to interpret the normalized law as a probability, as
proved by `Settled.free_read_current_segment`. -/
theorem obedience_current_segment [DecidableEq A]
    (program : CurrentSegmentProgram A H N n T Λ Memory Source)
    (ν : Measure Source) [IsProbabilityMeasure ν] (π : Measure program.State)
    [IsProbabilityMeasure π] (mark : program.Record → R) (hm : Measurable mark)
    (free : R → Bool) (act : R → A → C) (u : A → (A → C) → ℝ) (i : A) :
    (∀ a b, 0 ≤ obedienceGain ((program.markedLaw ν π mark hm).price free act) u i a b) ↔
      ∀ f : C → C, 0 ≤ ∑ a,
        obedienceGain ((program.markedLaw ν π mark hm).price free act) u i a (f a) :=
  correlated_obedience_iff _ u i

end CurrentSegment

end
end MindFormal.Games

import MindFormal.Run.StageNoAct
import MindFormal.Tools.QuantalIdentification

set_option linter.style.header false

/-! OM2's stage-game tests on one free stage flow, at the run layer.

These are the field's exact tests, declared on the same action alphabet as
the game: Nash (product free acts and every unilateral payoff test), a
specified quantal response fixed point under declared error laws, unitary and
action-dependent self-confirmation by some conjecture of a declared class
through the actual feedback channel, and
signal-conditioned correlated obedience on the actual joint act law. A
declared level-k recursion is a separate behavioral comparison, never an
equilibrium label. The definitions follow chapter 17's untagged tests, with
the response's error law and the conjecture class declared in full, at the
run layer, so that chapter 16 uses them without importing a later chapter. -/

namespace MindFormal.A759CompleteRestart
noncomputable section
open Set MeasureTheory ProbabilityTheory FiniteDecision StageFlow
open scoped NNReal BigOperators
attribute [local instance] Classical.propDecidable

variable {R A C D : Type*} [Fintype R] [Fintype A] [Fintype C]
  [Nonempty C] [DecidableEq A] [DecidableEq C] [DecidableEq D]

/-- Expected payoff against the actual independent opponents. -/
def gamePayoff (p : A → C → ℝ) (u : A → (A → C) → ℝ) (i : A) (a : C) : ℝ :=
  ∑ s : A → C, (∏ j, p j (s j)) * u i (Function.update s i a)

/-- Product play on the actual joint free-act law. -/
def ProductLaw (μ : (A → C) → ℝ) (p : A → C → ℝ) : Prop :=
  ∀ s, μ s = ∏ i, p i (s i)

/-- Product play and every pure unilateral payoff test. -/
def NashTest (μ : (A → C) → ℝ) (p payoff : A → C → ℝ) : Prop :=
  ProductLaw μ p ∧ ∀ i, BestReply (p i) (payoff i)

/-- An actual recommendation's unnormalized obedience gain. -/
def obedienceGain (μ : (A → C) → ℝ) (u : A → (A → C) → ℝ) (i : A) (a b : C) : ℝ :=
  ∑ s, if s i = a then μ s * (u i s - u i (Function.update s i b)) else 0

/-- Fixed independent positive Gaussian variances, declared before the test. -/
structure GaussianSpecification (A C : Type*) where
  variance : A → C → ℝ≥0
  positive : ∀ i a, 0 < variance i a

/-- Declared action-dependent prediction obligations. -/
structure PredictionObligations (A C : Type*) where
  predicts : A → C → C → Prop
  own : ∀ i a, predicts i a a

def StageNash (S : StageFlow R A C D) (u : A → (A → C) → ℝ) : Prop :=
  NashTest S.joint S.marginal (gamePayoff S.marginal u)

/-- The specified quantal response: product acts equal the random-utility
response, under each player's declared error law, to the payoffs against
the actual opponents. Gaussian errors are one declared case. -/
def StageQuantal [LinearOrder C] (S : StageFlow R A C D)
    (u : A → (A → C) → ℝ) (errors : A → Measure (C → ℝ)) : Prop :=
  ProductLaw S.joint S.marginal ∧ ∀ i,
    S.marginal i = Quantal.response (errors i) (gamePayoff S.marginal u i)

/-- Expected payoff under a conjecture on exactly the opponents' acts. -/
def beliefPayoff (u : A → (A → C) → ℝ) (i : A)
    (b : Opponents (C := C) i → ℝ) (a : C) : ℝ :=
  ∑ s, b s * u i (insert i a s)

/-- Unitary self-confirmation: each player has one conjecture in its declared
class under which every played act is optimal and predicts that act's actual
feedback. -/
def StageUnitary (S : StageFlow R A C D) (u : A → (A → C) → ℝ)
    (beliefs : (i : A) → Set (Opponents (C := C) i → ℝ)) : Prop :=
  ProductLaw S.joint S.marginal ∧ ∀ i, ∃ b ∈ beliefs i, Probability b ∧
    ∀ a, 0 < S.marginal i a →
      (∀ c, beliefPayoff u i b c ≤ beliefPayoff u i b a) ∧
      S.feedback i a b = S.feedback i a (S.opponents i)

/-- Action-dependent self-confirmation: each played act has its own
conjecture in the declared class, optimal for it and predicting each
declared obligation's actual feedback. -/
def StageActionDependent (S : StageFlow R A C D) (u : A → (A → C) → ℝ)
    (obligation : PredictionObligations A C)
    (beliefs : (i : A) → C → Set (Opponents (C := C) i → ℝ)) : Prop :=
  ProductLaw S.joint S.marginal ∧ ∀ i a, 0 < S.marginal i a →
    ∃ b ∈ beliefs i a, Probability b ∧
    (∀ c, beliefPayoff u i b c ≤ beliefPayoff u i b a) ∧
    ∀ c, obligation.predicts i a c →
      S.feedback i c b = S.feedback i c (S.opponents i)

def StageCorrelated (S : StageFlow R A C D) (u : A → (A → C) → ℝ) : Prop :=
  ∀ i a b, 0 ≤ obedienceGain S.joint u i a b

/-- A declared level-zero law and a declared tie selection among best replies. -/
structure LevelPrescription (A C : Type*) [Fintype C] where
  base : A → C → ℝ
  base_probability : ∀ i, Probability (base i)
  choose : A → (C → ℝ) → (C → ℝ)
  choose_probability : ∀ i v, Probability (choose i v)
  choose_bestReply : ∀ i v, BestReply (choose i v) v

def LevelPrescription.output (q : LevelPrescription A C) (u : A → (A → C) → ℝ) :
    ℕ → A → C → ℝ
  | 0 => q.base
  | k + 1 => fun i ↦ q.choose i (gamePayoff (q.output u k) u i)

inductive LevelComparison (A C : Type*) [Fintype C]
  | bestReply (rule : LevelPrescription A C)
  | gaussian (base : A → C → ℝ) (probability : ∀ i, Probability (base i))
      (response : GaussianSpecification A C)

def LevelComparison.gaussianOutput [LinearOrder C] (base : A → C → ℝ)
    (g : GaussianSpecification A C) (u : A → (A → C) → ℝ) : ℕ → A → C → ℝ
  | 0 => base
  | k + 1 => fun i ↦ Quantal.response
      (Measure.pi (fun a ↦ gaussianReal 0 (g.variance i a)))
      (gamePayoff (LevelComparison.gaussianOutput base g u k) u i)

def LevelComparison.output [LinearOrder C] (q : LevelComparison A C)
    (u : A → (A → C) → ℝ) : ℕ → A → C → ℝ :=
  match q with
  | .bestReply r => r.output u
  | .gaussian base _ g => LevelComparison.gaussianOutput base g u

/-- A separate behavioral comparison, absent from the label enumeration. -/
def StageLevel [LinearOrder C] (S : StageFlow R A C D) (u : A → (A → C) → ℝ)
    (q : LevelComparison A C) (k : ℕ) : Prop :=
  ∀ i, S.marginal i = q.output u k i

/-- The equilibrium names: Nash, the specified quantal response, unitary and
action-dependent self-confirmation, and correlated obedience. -/
inductive EquilibriumLabel
  | nash | gaussian | unitary | actionDependent | correlated
  deriving DecidableEq

/-- All payoff, response and conjecture data, declared on one alphabet. -/
structure StageComparison (A C : Type*) [Fintype C] where
  payoff : A → (A → C) → ℝ
  errors : A → Measure (C → ℝ)
  unitary : (i : A) → Set (Opponents (C := C) i → ℝ)
  actionDependent : (i : A) → C → Set (Opponents (C := C) i → ℝ)
  obligations : PredictionObligations A C
  level : LevelComparison A C
  depth : ℕ

/-- The labels are exactly the tests passed on this one stage flow. -/
def stageLabels [LinearOrder C] (S : StageFlow R A C D) (d : StageComparison A C) :
    Set EquilibriumLabel
  | .nash => StageNash S d.payoff
  | .gaussian => StageQuantal S d.payoff d.errors
  | .unitary => StageUnitary S d.payoff d.unitary
  | .actionDependent => StageActionDependent S d.payoff d.obligations d.actionDependent
  | .correlated => StageCorrelated S d.payoff

local instance {C : Type*} [LinearOrder C] : LinearOrder (Option C) := WithBot.linearOrder

/-- The game on the original menu (usable only with zero free no-act mass)
or on the enlarged menu with every outside payoff supplied. -/
inductive GameDeclaration (A C : Type*) [Fintype C]
  | original (comparison : StageComparison A C) (fallback : C)
  | enlarged (comparison : StageComparison A (Option C))

omit [Nonempty C] in
/-- The equilibrium labels at the declared game; original-menu labels
require the zero no-act test on the native law. -/
def declaredLabels [LinearOrder C] (S : StageFlow R A (Option C) D) :
    GameDeclaration A C → Set EquilibriumLabel
  | .original d fallback => by
      letI : Nonempty C := ⟨fallback⟩
      exact {e | S.NoActZero ∧ e ∈ stageLabels (S.originalView fallback) d}
  | .enlarged d => stageLabels S d

omit [Nonempty C] in
/-- Level-k is recorded alongside, and never among, equilibrium names. -/
def declaredLevel [LinearOrder C] (S : StageFlow R A (Option C) D) :
    GameDeclaration A C → Prop
  | .original d fallback => by
      letI : Nonempty C := ⟨fallback⟩
      exact S.NoActZero ∧ StageLevel (S.originalView fallback) d.payoff d.level d.depth
  | .enlarged d => StageLevel S d.payoff d.level d.depth

end
end MindFormal.A759CompleteRestart

import MindFormal.Run.FiniteStageLaw
import MindFormal.Chapters.Ch17.GaussianQuantal
set_option linter.style.header false

namespace MindFormal.Games
noncomputable section
open Set MeasureTheory ProbabilityTheory FiniteDecision StageFlow
open scoped NNReal BigOperators
attribute [local instance] Classical.propDecidable

variable {R A C D : Type*} [Fintype R] [Fintype A] [Fintype C]
  [Nonempty C] [DecidableEq A] [DecidableEq C] [DecidableEq D]

/-- Fixed independent positive Gaussian variances in the declared game's
payoff units, including an outside outcome when the game is enlarged. -/
structure GaussianSpecification (A C : Type*) where
  variance : A → C → ℝ≥0
  positive : ∀ i a, 0 < variance i a

/-- Declared action-dependent prediction obligations. Every played act's
own feedback must be predicted; additional experiments constrain precisely
the conjecture rows named here. -/
structure PredictionObligations (A C : Type*) where
  predicts : A → C → C → Prop
  own : ∀ i a, predicts i a a

/-- OM2.1's Nash predicate on the actual joint law and actual marginals,
with pure payoffs computed from the declared game. -/
def StageNash (S : StageFlow R A C D) (u : A → (A → C) → ℝ) : Prop :=
  NashTest S.joint S.marginal (gamePayoff S.marginal u)

omit [DecidableEq D] in
/-- OM2.2 on the same free joint law: product play and zero regret are
equivalent to all mixed unilateral payoff tests. -/
theorem stage_nash_iff (S : StageFlow R A C D) (u : A → (A → C) → ℝ) :
    StageNash S u ↔ ProductLaw S.joint S.marginal ∧ ∀ i,
      Finset.univ.sup' Finset.univ_nonempty (gamePayoff S.marginal u i) -
        mean (S.marginal i) (gamePayoff S.marginal u i) = 0 :=
  game_nash_iff_zero_regret _ _ _ S.marginal_probability

/-- The specified response fixed point, together with product actual
acts. The Gaussian family is declared before the test. -/
def StageQuantal [LinearOrder C] (S : StageFlow R A C D)
    (u : A → (A → C) → ℝ) (g : GaussianSpecification A C) : Prop :=
  ProductLaw S.joint S.marginal ∧ ∀ i,
    S.marginal i = Quantal.response
      (Measure.pi (fun a ↦ gaussianReal 0 (g.variance i a))) (gamePayoff S.marginal u i)

omit [DecidableEq D] in
/-- The existing Gaussian contrast identification restated on this
flow. The learned-response representation is a comparison hold, while the
strict Gaussian identification is proved by the imported theorem. -/
theorem stage_quantal_calibration [LinearOrder C] (S : StageFlow R A C D)
    (u : A → (A → C) → ℝ) (g : GaussianSpecification A C) (learned : A → C → ℝ)
    (learnedResponse : ∀ i, S.marginal i = Quantal.response
      (Measure.pi (fun a ↦ gaussianReal 0 (g.variance i a))) (learned i)) :
    StageQuantal S u g ↔ ProductLaw S.joint S.marginal ∧ ∀ i a b,
      learned i a - learned i b = gamePayoff S.marginal u i a - gamePayoff S.marginal u i b := by
  exact and_congr_right fun _ ↦ gaussian_quantal_calibration g.variance g.positive
    S.marginal learned (gamePayoff S.marginal u) learnedResponse

/-- Expected payoff under a conjecture on exactly the opponents' acts. -/
def beliefPayoff (u : A → (A → C) → ℝ) (i : A)
    (b : Opponents (C := C) i → ℝ) (a : C) : ℝ :=
  ∑ s, b s * u i (insert i a s)

/-- Unitary self-confirmation: one probability conjecture per player;
each played act is optimal under it and predicts that act's actual feedback.
Product play remains an explicit part of this stage-game convention. -/
def StageUnitary (S : StageFlow R A C D) (u : A → (A → C) → ℝ)
    (belief : (i : A) → Opponents (C := C) i → ℝ) : Prop :=
  ProductLaw S.joint S.marginal ∧ (∀ i, Probability (belief i)) ∧
    ∀ i a, 0 < S.marginal i a →
      (∀ b, beliefPayoff u i (belief i) b ≤ beliefPayoff u i (belief i) a) ∧
      S.feedback i a (belief i) = S.feedback i a (S.opponents i)

/-- Action-dependent self-confirmation: separate conjectures for played
acts, each optimality test and each declared prediction obligation retained. -/
def StageActionDependent (S : StageFlow R A C D) (u : A → (A → C) → ℝ)
    (obligation : PredictionObligations A C)
    (belief : (i : A) → C → Opponents (C := C) i → ℝ) : Prop :=
  ProductLaw S.joint S.marginal ∧ ∀ i a, 0 < S.marginal i a →
    Probability (belief i a) ∧
    (∀ b, beliefPayoff u i (belief i a) b ≤ beliefPayoff u i (belief i a) a) ∧
    ∀ c, obligation.predicts i a c →
      S.feedback i c (belief i a) = S.feedback i c (S.opponents i)

omit [Nonempty C] in
/-- OM2.5 for the unitary convention, through the constructed finite
channel; false off-path conjectures are not silently ruled out. -/
theorem stage_unitary_iff (S : StageFlow R A C D) (u : A → (A → C) → ℝ)
    (belief : (i : A) → Opponents (C := C) i → ℝ) :
    StageUnitary S u belief ↔
      ProductLaw S.joint S.marginal ∧ (∀ i, Probability (belief i)) ∧
        ∀ i a, 0 < S.marginal i a →
          (∀ b, beliefPayoff u i (belief i) b ≤ beliefPayoff u i (belief i) a) ∧
          belief i - S.opponents i ∈ LinearMap.ker (S.feedback i a) := by
  simp only [StageUnitary, S.feedback_iff]

omit [Nonempty C] in
/-- OM2.5 for exactly the declared action-dependent prediction rows. -/
theorem stage_actionDependent_iff (S : StageFlow R A C D) (u : A → (A → C) → ℝ)
    (obligation : PredictionObligations A C)
    (belief : (i : A) → C → Opponents (C := C) i → ℝ) :
    StageActionDependent S u obligation belief ↔
      ProductLaw S.joint S.marginal ∧ ∀ i a, 0 < S.marginal i a →
        Probability (belief i a) ∧
        (∀ b, beliefPayoff u i (belief i a) b ≤ beliefPayoff u i (belief i a) a) ∧
        ∀ c, obligation.predicts i a c →
          belief i a - S.opponents i ∈ LinearMap.ker (S.feedback i c) := by
  simp only [StageActionDependent, S.feedback_iff]

/-- OM2.6 directly on the same free joint-act law, without independence. -/
def StageCorrelated (S : StageFlow R A C D) (u : A → (A → C) → ℝ) : Prop :=
  ∀ i a b, 0 ≤ obedienceGain S.joint u i a b

omit [Nonempty C] [DecidableEq D] in
/-- All recommendation-conditioned pure tests are exactly all
deterministic recommendation-dependent deviations on this law. -/
theorem stage_correlated_iff (S : StageFlow R A C D) (u : A → (A → C) → ℝ) :
    StageCorrelated S u ↔ ∀ i (f : C → C),
      0 ≤ ∑ a, obedienceGain S.joint u i a (f a) := by
  exact forall_congr' fun i ↦ correlated_obedience_iff S.joint u i

/-- A declared level-zero distribution and a declared tie-selection
rule among mixed best replies. These are behavioral comparison data, not
properties inferred from native stationarity or internal content counts. -/
structure LevelPrescription (A C : Type*) [Fintype C] where
  base : A → C → ℝ
  base_probability : ∀ i, Probability (base i)
  choose : A → (C → ℝ) → (C → ℝ)
  choose_probability : ∀ i v, Probability (choose i v)
  choose_bestReply : ∀ i v, BestReply (choose i v) v

namespace LevelPrescription
variable (q : LevelPrescription A C) (u : A → (A → C) → ℝ)

/-- The declared finite simultaneous best-response recursion. -/
def output (q : LevelPrescription A C) (u : A → (A → C) → ℝ) : ℕ → A → C → ℝ
  | 0 => q.base
  | k + 1 => fun i ↦ q.choose i (gamePayoff (output q u k) u i)

omit [Nonempty C] [DecidableEq C] [DecidableEq D] in
/-- Each prescribed tier is a probability profile by the declared
level-zero law and the probability-valued tie selection. -/
theorem output_probability (k : ℕ) (i : A) : Probability (q.output u k i) := by
  cases k with
  | zero => exact q.base_probability i
  | succ k => exact q.choose_probability i _

omit [Nonempty C] [DecidableEq C] [DecidableEq D] in
/-- Every declared tier is a best reply to the previous tier, with the
declared selection rule. This says nothing about a physical implementation. -/
theorem output_bestReply (k : ℕ) (i : A) :
    BestReply (q.output u (k+1) i) (gamePayoff (q.output u k) u i) :=
  q.choose_bestReply i _

end LevelPrescription

/-- The entry also allows a separately specified Gaussian finite-depth
comparison. Its scale is declared, rather than inferred from frequencies. -/
inductive LevelComparison (A C : Type*) [Fintype C]
  | bestReply (rule : LevelPrescription A C)
  | gaussian (base : A → C → ℝ) (probability : ∀ i, Probability (base i))
      (response : GaussianSpecification A C)

namespace LevelComparison

/-- The Gaussian recursion uses the same declared positive response at
every tier. The finite priority order supplies its tie rule. -/
def gaussianOutput [LinearOrder C] (base : A → C → ℝ) (g : GaussianSpecification A C)
    (u : A → (A → C) → ℝ) : ℕ → A → C → ℝ
  | 0 => base
  | k + 1 => fun i ↦ Quantal.response
      (Measure.pi (fun a ↦ gaussianReal 0 (g.variance i a)))
      (gamePayoff (gaussianOutput base g u k) u i)

def output [LinearOrder C] (q : LevelComparison A C) (u : A → (A → C) → ℝ) :
    ℕ → A → C → ℝ :=
  match q with
  | .bestReply r => r.output u
  | .gaussian base _ g => gaussianOutput base g u

omit [DecidableEq C] [DecidableEq D] in
/-- Both declared recursion conventions give probability profiles at
each finite tier; no implementation by a native mind is asserted. -/
theorem output_probability [LinearOrder C] (q : LevelComparison A C)
    (u : A → (A → C) → ℝ) (k : ℕ) (i : A) : Probability (q.output u k i) := by
  cases q with
  | bestReply r => exact r.output_probability u k i
  | gaussian base hp g =>
    cases k with
    | zero => exact hp i
    | succ k => exact Quantal.response_probability _ _

end LevelComparison

/-- A separate behavioral comparison, deliberately absent from the
equilibrium-label enumeration below. -/
def StageLevel [LinearOrder C] (S : StageFlow R A C D) (u : A → (A → C) → ℝ)
    (q : LevelComparison A C) (k : ℕ) : Prop :=
  ∀ i, S.marginal i = q.output u k i

inductive EquilibriumLabel
  | nash | gaussian | unitary | actionDependent | correlated
  deriving DecidableEq

/-- All payoff, response and conjecture data are declared on the same
action alphabet. For Option C they explicitly assign no-act payoffs. -/
structure StageComparison (A C : Type*) [Fintype C] where
  payoff : A → (A → C) → ℝ
  gaussian : GaussianSpecification A C
  unitary : (i : A) → Opponents (C := C) i → ℝ
  actionDependent : (i : A) → C → Opponents (C := C) i → ℝ
  obligations : PredictionObligations A C
  level : LevelComparison A C
  depth : ℕ

/-- The labels are exactly the tests passed on this one stage flow.
No equilibrium property follows merely from membership in a reached set. -/
def stageLabels [LinearOrder C] (S : StageFlow R A C D) (d : StageComparison A C) :
    Set EquilibriumLabel
  | .nash => StageNash S d.payoff
  | .gaussian => StageQuantal S d.payoff d.gaussian
  | .unitary => StageUnitary S d.payoff d.unitary
  | .actionDependent => StageActionDependent S d.payoff d.obligations d.actionDependent
  | .correlated => StageCorrelated S d.payoff

end
end MindFormal.Games

import MindFormal.Run.A759CompleteRestart.Labels
import MindFormal.Tools.A678NativeEncounter.Feedback

set_option linter.style.header false

/-! OM2's labels with self-confirmation on the complete controlled record
channel.

Nash, the specified quantal response and correlated obedience are the tests
of `Run/A759CompleteRestart/Labels.lean` on the same stage flow. Unitary and
action-dependent self-confirmation are 19.15.4's and 19.15.5's tests
(`A678NativeEncounter.Feedback.unitary`, `actionDependent`) at a product stage
profile: the conjecture's predicted law of the complete controlled record
equals the law under the actual opponents' profile, for each played act's
declared experiment or each declared obligation, on a channel `L` from
opponents' profiles that the consumer supplies as the complete controlled
record channel. The opponents' law is the product of the other players'
actual free marginals; played acts are those of positive free probability.
Level-k is a separate behavioral comparison, never among the labels. -/

namespace MindFormal.A759CompleteRestart
noncomputable section
open Set MeasureTheory ProbabilityTheory FiniteDecision StageFlow
open scoped NNReal BigOperators ENNReal

/-- A profile of the other players' acts on menu `M`; every set of profiles
is an event. -/
def Profile (A M : Type*) (i : A) : Type _ := Opponents (C := M) i

instance (A M : Type*) (i : A) : MeasurableSpace (Profile A M i) := ⊤

instance (A M : Type*) (i : A) : MeasurableSingletonClass (Profile A M i) :=
  ⟨fun _ ↦ MeasurableSpace.measurableSet_top⟩

instance (A M : Type*) [Fintype A] [DecidableEq A] [Fintype M] (i : A) :
    Fintype (Profile A M i) :=
  inferInstanceAs (Fintype (Opponents (C := M) i))

variable {R A M D : Type*} [Fintype R] [Fintype A] [Fintype M] [DecidableEq A]

/-- The actual opponents' law at the free stage: the product of the other
players' actual free marginals. -/
def opponentsLaw [DecidableEq M] (S : StageFlow R A M D) (i : A) :
    ProbabilityMeasure (Profile A M i) :=
  ⟨(PMF.ofFintype (fun s : Profile A M i ↦ ENNReal.ofReal (S.opponents i s)) (by
    have h := S.opponents_probability i
    calc (∑ s : Profile A M i, ENNReal.ofReal (S.opponents i s))
        = ENNReal.ofReal (∑ s : Opponents (C := M) i, S.opponents i s) :=
          (ENNReal.ofReal_sum_of_nonneg fun s _ ↦ h.1 s).symm
      _ = 1 := by rw [h.2, ENNReal.ofReal_one])).toMeasure, inferInstance⟩

theorem opponentsLaw_singleton [DecidableEq M] (S : StageFlow R A M D) (i : A)
    (s : Profile A M i) :
    (opponentsLaw S i : Measure (Profile A M i)) {s} = ENNReal.ofReal (S.opponents i s) := by
  simp only [opponentsLaw, ProbabilityMeasure.coe_mk,
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton s), PMF.ofFintype_apply]

/-- Player `i`'s payoff from own act `a` against an opponents' profile. -/
def profilePayoff [DecidableEq M] (u : A → (A → M) → ℝ) (i : A) (a : M)
    (q : Profile A M i) : ℝ :=
  u i (insert i a q)

/-- Player `i`'s played acts: those of positive actual free probability. -/
def playedActs [DecidableEq M] (S : StageFlow R A M D) (i : A) : Set M := {a | 0 < S.marginal i a}

variable {Control Y : Type*} [MeasurableSpace Y]

/-- Unitary self-confirmation on the complete controlled record channels
(19.15.4's test): product free play, and for each player one conjecture of
its declared class under which every played act is optimal and whose
predicted complete controlled record law, for every played act's declared
experiment, equals the law under the actual opponents' profile. -/
def ControlledUnitary [DecidableEq M] (S : StageFlow R A M D) (u : A → (A → M) → ℝ)
    (onAct : A → M → Control) (allowed : (i : A) → Set (ProbabilityMeasure (Profile A M i)))
    (L : (i : A) → Control → Kernel (Profile A M i) Y) : Prop :=
  ProductLaw S.joint S.marginal ∧ ∀ i,
    A678NativeEncounter.Feedback.unitary (L i) (onAct i) (opponentsLaw S i) (playedActs S i)
      (profilePayoff u i) (allowed i)

/-- Action-dependent self-confirmation on the complete controlled record
channels (19.15.5's test): product free play, and for each player a declared
tuple of conjectures, one for each own act, making each played act optimal
under its own conjecture and predicting the complete controlled record law at
exactly the declared (conjecture, experiment) obligations. -/
def ControlledActionDependent [DecidableEq M] (S : StageFlow R A M D)
    (u : A → (A → M) → ℝ) (allowed : (i : A) → Set (M → ProbabilityMeasure (Profile A M i)))
    (obligations : A → Set (M × Control)) (L : (i : A) → Control → Kernel (Profile A M i) Y) :
    Prop :=
  ProductLaw S.joint S.marginal ∧ ∀ i,
    A678NativeEncounter.Feedback.actionDependent (L i) (opponentsLaw S i) (playedActs S i)
      (profilePayoff u i) (allowed i) (obligations i)

/-- All payoff, response, conjecture and level data on menu `M`: each
player's declared experiment after each own act, the allowed unitary
conjectures, the allowed action-dependent conjecture tuples and the declared
prediction obligations. -/
structure ControlledGame (A M Control : Type*) [Fintype A] [DecidableEq A] [Fintype M] where
  payoff : A → (A → M) → ℝ
  errors : A → Measure (M → ℝ)
  onAct : A → M → Control
  unitary : (i : A) → Set (ProbabilityMeasure (Profile A M i))
  actionDependent : (i : A) → Set (M → ProbabilityMeasure (Profile A M i))
  obligations : A → Set (M × Control)
  level : LevelComparison A M
  depth : ℕ

/-- The labels are exactly the tests passed on this one stage flow, with
self-confirmation on the complete controlled record channels `L`. -/
def controlledLabels [Nonempty M] [LinearOrder M] (S : StageFlow R A M D)
    (g : ControlledGame A M Control) (L : (i : A) → Control → Kernel (Profile A M i) Y) :
    Set EquilibriumLabel
  | .nash => StageNash S g.payoff
  | .gaussian => StageQuantal S g.payoff g.errors
  | .unitary => ControlledUnitary S g.payoff g.onAct g.unitary L
  | .actionDependent => ControlledActionDependent S g.payoff g.actionDependent g.obligations L
  | .correlated => StageCorrelated S g.payoff

end
end MindFormal.A759CompleteRestart

import MindFormal.Chapters.Ch05.OwnNoiseToolkit.NativeConfidence
import MindFormal.Chapters.Ch05.OwnNoiseToolkit.NativeRecallReference
import MindFormal.Chapters.Ch05.OwnNoiseToolkit.NativeValueClauses
import MindFormal.Chapters.Ch05.ValueRetention.Allocation
set_option linter.style.header false

/-! Entire conditional learned-recollection and native-confidence scope of
05.28.1 and 05.28.6. The final tests concern computed input/competitor bins,
not a desired acquired state, activity lead or observed high rating. -/
namespace MindFormal.ValueRetention
noncomputable section
open MeasureTheory Set OwnNoiseToolkit MatchedSaving
open scoped NNReal

/-- The exact native theorem, universally quantified over its primitive
admitted run, complete-history coefficient tests and final computed cutoffs. -/
def FiniteConfidence (Ω : Type*) [MeasurableSpace Ω] (N n : ℕ) (T Λ J : Type*)
    [Fintype T] [Fintype Λ] [Fintype J] : Prop :=
  ∀ {E : StateExperiment Ω N n T Λ J} {H : ℝ≥0} {B : IntegratedBox E H}
    {i : Fin N} {m : Fin n} {a : T} {L : LearnedHistory B i m a}
    {C : RecallInputs L} {D : Type} (P : ConfidenceProtocol C D)
    (_hH : H ≤ E.horizon) (_hresponse : ∀ z, E.mind.response z = z)
    {bH bL : ℝ} (_hhigh : P.HighCutoff bH) (_hlow : P.LowCutoff bL),
    ∃ good : Set Ω, MeasurableSet good ∧ good ⊆ B.stream ∧
      1 - B.errorProbability ≤ E.ground.μ.real good ∧
      ∀ ω ∈ good,
        (L.acquired ω ≤ ownValue E ω i m a (L.training ω).finish ∧
          ownValue E ω i m a (L.training ω).finish ≤ L.acquiredUpper ω ∧
          L.retained ω ≤ ownValue E ω i m a (L.start ω)) ∧
        (∀ t ∈ Icc (0 : ℝ) H, C.Enclosed ω t ((E.supportHistory ω).realPath t)) ∧
        (∀ d, P.plan.observed (true,d) ω = fun q ↦ Sum.inl (P.plan.label ω (true,d) q)) ∧
        (∀ d, P.plan.observed (false,d) ω = fun q ↦ Sum.inl (P.plan.label ω (false,d) q)) ∧
        ∀ d, P.rating (true,d) ω = bH ∧ P.rating (false,d) ω ≤ bL

/-- The exact native theorem, universally quantified over its primitive
admitted run, complete-history coefficient tests and final computed cutoffs. -/
def ConfidenceExpectations (Ω : Type*) [MeasurableSpace Ω] (N n : ℕ) (T Λ J : Type*)
    [Fintype T] [Fintype Λ] [Fintype J] : Prop :=
  ∀ {E : StateExperiment Ω N n T Λ J} {H : ℝ≥0} {B : IntegratedBox E H}
    {i : Fin N} {m : Fin n} {a : T} {L : LearnedHistory B i m a}
    {C : RecallInputs L} {D : Type} (P : ConfidenceProtocol C D)
    (_hH : H ≤ E.horizon) (_hresponse : ∀ z, E.mind.response z = z)
    {bH bL : ℝ} (_hbH : bH ∈ Icc (1 : ℝ) 7) (_hgap : bL < bH)
    (_hhigh : P.HighCutoff bH) (_hlow : P.LowCutoff bL) (d : D),
    |(∫ ω, P.rating (true,d) ω ∂E.ground.μ) - bH| ≤ 6 * B.errorProbability ∧
    (bH - bL) * (1 - B.errorProbability) - 6 * B.errorProbability ≤
      (∫ ω, P.rating (true,d) ω ∂E.ground.μ) -
        (∫ ω, P.rating (false,d) ω ∂E.ground.μ)

/-- The exact native theorem, universally quantified over its primitive
admitted run, complete-history coefficient tests and final computed cutoffs. -/
def StrictConfidence (Ω : Type*) [MeasurableSpace Ω] (N n : ℕ) (T Λ J : Type*)
    [Fintype T] [Fintype Λ] [Fintype J] : Prop :=
  ∀ {E : StateExperiment Ω N n T Λ J} {H : ℝ≥0} {B : IntegratedBox E H}
    {i : Fin N} {m : Fin n} {a : T} {L : LearnedHistory B i m a}
    {C : RecallInputs L} {D : Type} (P : ConfidenceProtocol C D)
    (_hH : H ≤ E.horizon) (_hresponse : ∀ z, E.mind.response z = z)
    {bH bL : ℝ} (_hbH : bH ∈ Icc (1 : ℝ) 7) (_hgap : bL < bH)
    (_hhigh : P.HighCutoff bH) (_hlow : P.LowCutoff bL)
    (_hbudget : B.errorProbability < (bH - bL) / (6 + (bH - bL))) (d : D),
    (∫ ω, P.rating (false,d) ω ∂E.ground.μ) <
      ∫ ω, P.rating (true,d) ω ∂E.ground.μ

/-- The exact native theorem, universally quantified over its primitive
admitted run, complete-history coefficient tests and final computed cutoffs. -/
def AcquiredRecollection (Ω : Type*) [MeasurableSpace Ω] (N n : ℕ) (T Λ J : Type*)
    [Fintype T] [Fintype Λ] [Fintype J] : Prop :=
  ∀ {E : StateExperiment Ω N n T Λ J} {H : ℝ≥0} {B : IntegratedBox E H}
    {i : Fin N} {m : Fin n} {a : T} {L : LearnedHistory B i m a}
    {C : RecallInputs L} {D : Type} (P : ConfidenceProtocol C D)
    (_hH : H ≤ E.horizon)
    (_hresponse : ∀ z, E.mind.response z = z) {bH bL : ℝ}
    (_hbH : bH ∈ Icc (1 : ℝ) 7) (_hgap : bL < bH)
    (_hretained : ∀ ω ∈ B.stream, 0 < L.retained ω)
    (_hhigh : P.HighCutoff bH) (_hlow : P.LowCutoff bL)
    (_hbudget : B.errorProbability < (bH - bL) / (6 + (bH - bL))),
    (∀ d, (∫ ω, P.rating (false,d) ω ∂E.ground.μ) <
      ∫ ω, P.rating (true,d) ω ∂E.ground.μ) ∧
    ∃ good : Set Ω, MeasurableSet good ∧ 0 < E.ground.μ.real good ∧
      1 - B.errorProbability ≤ E.ground.μ.real good ∧
      ∀ ω ∈ good, 0 < ownValue E ω i m a (L.training ω).finish ∧
        0 < ownValue E ω i m a (L.start ω) ∧
        ∀ d, P.rating (false,d) ω < P.rating (true,d) ω

/-- Full F1.9--12 native confidence law, including both original clocks,
reference/error score tests, the direct responsive-input step and access boundary.
An assigned follow-up can be part of Ω; D = Unit then represents the one
actual follow-up. Multiple D indices represent actual queried sessions,
without requiring that a participant receive all laboratory delays. -/
structure ConfidenceIdentity (Ω : Type*) [MeasurableSpace Ω] (N n : ℕ) (T Λ J : Type*)
    [Fintype T] [Fintype Λ] [Fintype J] : Prop where
  finite : FiniteConfidence Ω N n T Λ J
  expectations : ConfidenceExpectations Ω N n T Λ J
  strict_gap : StrictConfidence Ω N n T Λ J
  windows : ∀ {E : StateExperiment Ω N n T Λ J} {H : ℝ≥0} {B : IntegratedBox E H}
    {i : Fin N} {m : Fin n} {a : T} {L : LearnedHistory B i m a} {C : RecallInputs L}
    {ω : Ω} {clock : Bool} {slot : ℕ} {label : Fin N}
    (W : RecallWindow C ω clock slot label) (_hresponse : ∀ z, E.mind.response z = z)
    (_hgood : E.own.data.toPhysicalNoiseData.Good ω) (_hω : ω ∈ B.stream)
    (_hb : BoxPath B ω) (_hn : NoisePath B ω),
    ∃ t ∈ Icc W.lower W.upper, E.supportRecord H clock slot ω = (t, Sum.inl label)
  reference_windows : ∀ {E : StateExperiment Ω N n T Λ J} {H : ℝ≥0} {B : IntegratedBox E H}
    {i : Fin N} {m : Fin n} {a : T} {L : LearnedHistory B i m a} {C : RecallInputs L}
    {ω : Ω} {clock : Bool} {slot : ℕ} {label : Fin N}
    (R : RecallReference C ω clock slot label) (_hresponse : ∀ z, E.mind.response z = z)
    (_hgood : E.own.data.toPhysicalNoiseData.Good ω) (_hω : ω ∈ B.stream)
    (_hb : BoxPath B ω) (_hn : NoisePath B ω),
    ∃ t ∈ Icc R.lower R.upper, E.supportRecord H clock slot ω = (t, Sum.inl label)
  responsive : ∀ {P J d g : ℝ} (_hP : 0 < P) (_hPJ : J < P)
    (_hd : 0 < d) (_hbranch : 0 < J / P - g),
    max ((J + d) / (P + d) - g) 0 - max (J / P - g) 0 = d * (P - J) / (P * (P + d)) ∧
      0 < max ((J + d) / (P + d) - g) 0 - max (J / P - g) 0
  transversal : ∀ {center ε slope : ℝ} (_hε : 0 < ε) (_hs : 0 < slope)
    (f : ℝ → ℝ)
    (_before : ∀ t, t < center - 2 * ε / slope → f t ≤ slope * (t - center))
    (_after : slope * ((center + 2 * ε / slope) - center) ≤ f (center + 2 * ε / slope)),
    (∀ t, t < center - 2 * ε / slope → f t < - ε) ∧ ε ≤ f (center + 2 * ε / slope)
  no_access : ∀ (E : StateExperiment Ω N n T Λ J) v, E.mind.drive 0 0 v = 0

theorem confidenceIdentity (Ω : Type*) [MeasurableSpace Ω] (N n : ℕ) (T Λ J : Type*)
    [Fintype T] [Fintype Λ] [Fintype J] : ConfidenceIdentity Ω N n T Λ J where
  finite := @ConfidenceProtocol.finite _ _ _ _ _ _ _ _ _ _
  expectations := @ConfidenceProtocol.expectations _ _ _ _ _ _ _ _ _ _
  strict_gap := @ConfidenceProtocol.strict_gap _ _ _ _ _ _ _ _ _ _
  windows := @RecallWindow.realized _ _ _ _ _ _ _ _ _ _
  reference_windows := fun R hr hg hω hb hn ↦ R.window.realized hr hg hω hb hn
  responsive := @responsive_share
  transversal := @transversal_margins
  no_access := fun E v ↦ E.admission.drive_zero v

/-- The complete conditional headline retains the arbitrary-vector allocation
and signed/noise boundaries, the sharper identity-response margins, and the
new acquisition-to-native-confidence caller. Reused clauses receive no new credit. -/
structure RecollectionIdentity (Ω : Type*) [MeasurableSpace Ω] (N n : ℕ) (T Λ J : Type*)
    [Fintype T] [Fintype Λ] [Fintype J] : Prop where
  vector_allocation : AllocationIdentity Ω N n T Λ J
  value_margins : MarginIdentity Ω N n T Λ J
  confidence : ConfidenceIdentity Ω N n T Λ J
  acquired_recollection : AcquiredRecollection Ω N n T Λ J

theorem recollectionIdentity (Ω : Type*) [MeasurableSpace Ω] (N n : ℕ) (T Λ J : Type*)
    [Fintype T] [Fintype Λ] [Fintype J] : RecollectionIdentity Ω N n T Λ J where
  vector_allocation := allocationIdentity Ω N n T Λ J
  value_margins := marginIdentity Ω N n T Λ J
  confidence := confidenceIdentity Ω N n T Λ J
  acquired_recollection := @ConfidenceProtocol.acquired_retained_recollection _ _ _ _ _ _ _ _ _ _

end
end MindFormal.ValueRetention

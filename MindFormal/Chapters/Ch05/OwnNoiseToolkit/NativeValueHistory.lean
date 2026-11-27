import MindFormal.Chapters.Ch05.OwnNoiseToolkit.NativeValueMargins
set_option linter.style.header false

namespace MindFormal.ValueRetention
noncomputable section
open MeasureTheory Set OwnNoiseToolkit
variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Fintype J]

/-- Training data about the received complete history, with no acquired
value, activity advantage, confidence or report supplied as a premise. -/
structure TrainingHistory (E : StateExperiment Ω N n T Λ J) (ω : Ω)
    (i : Fin N) (m : Fin n) (a : T) where
  start : ℝ
  duration : ℝ
  pLo : ℝ
  pHi : ℝ
  rate : ℝ
  KLo : ℝ
  KHi : ℝ
  noise : ℝ
  start_nonneg : 0 ≤ start
  duration_nonneg : 0 ≤ duration
  presence_pos : 0 < pLo
  delivery_pos : 0 < KLo
  initial_zero : ownValue E ω i m a start = 0
  presence : ∀ s ∈ Icc 0 duration,
    pLo ≤ (E.supportHistory ω).p (start + s) i ∧
      (E.supportHistory ω).p (start + s) i ≤ pHi
  derivative : ∀ s ∈ Icc 0 duration,
    |presenceRate (E.supportHistory ω) i (start + s)| ≤ rate
  delivery : ∀ s ∈ Icc 0 duration,
    KLo ≤ (E.supportHistory ω).data.reward ((E.supportHistory ω).input (start + s)) m +
      otherForecast (E.supportHistory ω) i m a (start + s) ∧
    (E.supportHistory ω).data.reward ((E.supportHistory ω).input (start + s)) m +
      otherForecast (E.supportHistory ω) i m a (start + s) ≤ KHi
  innovation : ∀ s ∈ Icc 0 duration,
    |phaseNoise (E.supportHistory ω) i m a start s| ≤ noise

namespace TrainingHistory
variable {E : StateExperiment Ω N n T Λ J} {ω : Ω} {i : Fin N} {m : Fin n} {a : T}

def lower (A : TrainingHistory E ω i m a) : ℝ :=
  acquiredLower (E.mind.η m * A.pLo * A.KLo)
    (acquisitionCap (E.mind.η m) (E.mind.τ a) A.pHi A.rate) A.duration A.noise

def upper (A : TrainingHistory E ω i m a) : ℝ :=
  acquiredUpper (E.mind.η m * A.pHi * A.KHi)
    (acquisitionCap (E.mind.η m) (E.mind.τ a) A.pHi A.rate) A.duration A.noise

theorem bounds (A : TrainingHistory E ω i m a) (hresponse : ∀ z, E.mind.response z = z) :
    A.lower ≤ ownValue E ω i m a (A.start + A.duration) ∧
      ownValue E ω i m a (A.start + A.duration) ≤ A.upper :=
  own_acquisition_bounds E ω hresponse i m a A.start_nonneg A.duration_nonneg
    A.presence_pos A.delivery_pos A.initial_zero A.presence A.derivative A.delivery A.innovation

end TrainingHistory

/-- The whole later interval's exposure, absolute delivery and innovation
bills. The starting learned value is deliberately not a field. -/
structure RetentionHistory (E : StateExperiment Ω N n T Λ J) (ω : Ω)
    (i : Fin N) (m : Fin n) (a : T) (start : ℝ) where
  duration : ℝ
  presenceCap : ℝ
  dose : ℝ
  delivery : ℝ
  variation : ℝ
  noise : ℝ
  duration_nonneg : 0 ≤ duration
  presence : ∀ s ∈ Icc 0 duration, (E.supportHistory ω).p (start + s) i ≤ presenceCap
  squared_presence : (∫ s in (0 : ℝ)..duration,
    (E.supportHistory ω).p (start + s) i ^ 2) ≤ dose
  delivery_bill : E.mind.η m * (∫ s in (0 : ℝ)..duration,
    (E.supportHistory ω).p (start + s) i *
      |(E.supportHistory ω).data.reward ((E.supportHistory ω).input (start + s)) m +
        otherForecast (E.supportHistory ω) i m a (start + s)|) ≤ delivery
  variation_bill : (∫ s in (0 : ℝ)..duration,
    |phaseLoss (E.supportHistory ω) i m a start s|) ≤ variation
  innovation : ∀ s ∈ Icc 0 duration,
    |phaseNoise (E.supportHistory ω) i m a start s| ≤ noise

/-- Acquisition feeds retention on the same original run. In particular,
the retained-value premise is proved from received training and zero start. -/
theorem own_acquired_retained (E : StateExperiment Ω N n T Λ J) (ω : Ω)
    (hresponse : ∀ z, E.mind.response z = z) (i : Fin N) (m : Fin n) (a : T)
    (A : TrainingHistory E ω i m a)
    (R : RetentionHistory E ω i m a (A.start + A.duration)) (hpositive : 0 < A.lower) :
    A.lower ≤ ownValue E ω i m a (A.start + A.duration) ∧
      ownValue E ω i m a (A.start + A.duration) ≤ A.upper ∧
      retainedLower A.lower
        (retentionCap (E.mind.η m) (E.mind.τ a) R.dose R.presenceCap)
        R.delivery R.variation R.noise ≤
          ownValue E ω i m a (A.start + A.duration + R.duration) := by
  have ha := A.bounds hresponse
  refine ⟨ha.1, ha.2, ?_⟩
  exact own_retention_lower E ω hresponse i m a
    (add_nonneg A.start_nonneg A.duration_nonneg) R.duration_nonneg hpositive ha.1
      R.presence R.squared_presence R.delivery_bill R.variation_bill R.innovation

/-- Lower and upper acquisition certificates establish a learned difference
between two complete histories, without presupposing that difference. -/
theorem own_learned_difference (E : StateExperiment Ω N n T Λ J) (ω₁ ω₂ : Ω)
    (hresponse : ∀ z, E.mind.response z = z) (i₁ i₂ : Fin N) (m : Fin n) (a : T)
    (A₁ : TrainingHistory E ω₁ i₁ m a) (A₂ : TrainingHistory E ω₂ i₂ m a) :
    A₁.lower - A₂.upper ≤
      ownValue E ω₁ i₁ m a (A₁.start + A₁.duration) -
        ownValue E ω₂ i₂ m a (A₂.start + A₂.duration) := by
  have h₁ := A₁.bounds hresponse
  have h₂ := A₂.bounds hresponse
  linarith [h₁.1, h₂.2]

end
end MindFormal.ValueRetention

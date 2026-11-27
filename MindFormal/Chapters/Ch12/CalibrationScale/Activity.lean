import MindFormal.Chapters.Ch12.Judgment
set_option linter.style.header false

namespace MindFormal.CalibrationScale
noncomputable section
open Set MeasureTheory
open scoped BigOperators
variable {Ω : Type*} [MeasurableSpace Ω] {A : Type*} [Fintype A]
  {N n : ℕ} {T Λ J : Type*} [Fintype T] [Fintype Λ] [Fintype J]

/-- Declared objective events and positive evidence. The outcome events are
measurable, mutually exclusive, and exhaustive on the same probability space.
This supplies an interpretation, never an activity-calibration premise. -/
structure InterpretedEvents (μ : Measure Ω) (A : Type*) where
  evidence : Set Ω
  atom : A → Set Ω
  evidence_measurable : MeasurableSet evidence
  atom_measurable : ∀ a, MeasurableSet (atom a)
  atom_disjoint : ∀ a b, a ≠ b → Disjoint (atom a) (atom b)
  exhaustive : (⋃ a, atom a) = univ
  evidence_positive : 0 < μ.real evidence

/-- Conditional event probability, fixed by the declared interpretation. -/
def InterpretedEvents.target {μ : Measure Ω} (F : InterpretedEvents μ A) (a : A) : ℝ :=
  μ.real (F.atom a ∩ F.evidence) / μ.real F.evidence

/-- One prescribed positive activity unit, held fixed across the whole
battery. The actual own-noise path and actual read time are arguments. -/
def activityRead (E : StateExperiment Ω N n T Λ J) (χ : ℝ) (ω : Ω) (t : ℝ) (i : Fin N) : ℝ :=
  (E.supportHistory ω).x t i / χ

structure ActivityConclusions (E : StateExperiment Ω N n T Λ J) (χ : ℝ)
    (label : A → Fin N) (F : InterpretedEvents E.ground.μ A) : Prop where
  pathwise : ∀ ω t a,
    activityRead E χ ω t (label a) = F.target a ↔
      (E.supportHistory ω).x t (label a) = χ * F.target a
  instantaneous_error : ∀ ω t a,
    activityRead E χ ω t (label a) - F.target a =
      ((E.supportHistory ω).x t (label a) - (E.supportHistory ω).target (label a) t) / χ +
        max ((E.supportHistory ω).J t (label a) / E.supportPool ω t -
          (E.supportHistory ω).data.activity.g) 0 / χ - F.target a
  simultaneous : ∀ ω t,
    (∀ a, activityRead E χ ω t (label a) = F.target a) ↔
      ∀ a, (E.supportHistory ω).x t (label a) = χ * F.target a
  unit_mass : ∀ ω t,
    FiniteDecision.Probability (fun a ↦ activityRead E χ ω t (label a)) ↔
      (∑ a, (E.supportHistory ω).x t (label a)) = χ

theorem actual_activity_conclusions (E : StateExperiment Ω N n T Λ J)
    {χ : ℝ} (hχ : 0 < χ) (label : A → Fin N) (F : InterpretedEvents E.ground.μ A) :
    ActivityConclusions E χ label F := by
  refine ⟨fun ω t a ↦ ?_, fun ω t a ↦ ?_, fun ω t ↦ ?_, fun ω t ↦ ?_⟩
  · change (E.supportHistory ω).x t (label a) / χ = F.target a ↔ _
    rw [div_eq_iff hχ.ne', mul_comm]
  · change (E.supportHistory ω).x t (label a) / χ - F.target a =
      ((E.supportHistory ω).x t (label a) -
        normalizedTarget (E.supportHistory ω).data.activity.σ
          (E.supportHistory ω).data.activity.g ((E.supportHistory ω).J t) (label a)) / χ +
        normalizedTarget (E.supportHistory ω).data.activity.σ
          (E.supportHistory ω).data.activity.g ((E.supportHistory ω).J t) (label a) / χ - F.target a
    ring
  · exact (Judgment.calibration_own_floor_corner E ω t χ hχ label F.target).2
  · exact (Judgment.calibration_own_floor_corner E ω t χ hχ label F.target).1

end
end MindFormal.CalibrationScale

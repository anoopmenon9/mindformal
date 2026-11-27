import MindFormal.Example.A617Choice.FullTrainingCertificate
import MindFormal.Example.A617Choice.TrainingPhaseNoise
import MindFormal.Run.PhaseInputs

set_option linter.style.header false

namespace MindFormal.A617Choice.FullTraining.Parameters
noncomputable section
open Set MeasureTheory A617Judgment
open scoped NNReal BigOperators
variable {d : ℕ}

def rowPrice (h : ℝ≥0) (bx bw bv : ℝ) (Γ : PageFamily.Coord (d + 3) → ℝ) : ℝ :=
  ∑ c, StateExperiment.conditionalRowPrice
    (TrainingFamily.trainingAllowance bx bw bv c) (Γ c) h

/-- The rows are the original experiment's rows, evaluated on its own
state and strict-past input. This allows an input-dependent offered plateau
and positive low-noise rows elsewhere; no constant-amplitude identity is used. -/
theorem phase_noise_event {Ω J : Type*} [MeasurableSpace Ω] [Fintype J]
    (E : StateExperiment Ω (d + 3) 2 Unit Unit J)
    (a h : ℝ≥0) (hh : 0 < h) (hah : a + h ≤ E.horizon)
    {bx bw bv : ℝ} (hbx : 0 < bx) (hbw : 0 < bw) (hbv : 0 < bv)
    (Γ : PageFamily.Coord (d + 3) → ℝ)
    (hload : ∀ ω, E.own.data.toPhysicalNoiseData.Good ω →
      ∀ s ∈ Ioc a (a + h), ∀ c, ∑ j, (E.ownLoading ω s c j) ^ 2 ≤ (Γ c) ^ 2) :
    ∃ A : Set Ω, MeasurableSet A ∧ 1 - rowPrice h bx bw bv Γ ≤ E.ground.μ.real A ∧
      ∀ ω ∈ A, E.own.data.toPhysicalNoiseData.Good ω ∧
        ∀ t ∈ Icc (a : ℝ) (a + h), ∀ c,
          |(E.supportHistory ω).driver t.toNNReal c - (E.supportHistory ω).driver a c| ≤
            TrainingFamily.trainingAllowance bx bw bv c := by
  obtain ⟨A, hA, hμ, hn⟩ := native_phase_noise E a h hh hah
    (TrainingFamily.trainingAllowance bx bw bv) Γ
    (by intro c; rcases c with c|(c|(c|c)) <;>
      first | assumption | norm_num [TrainingFamily.trainingAllowance]) hload
  exact ⟨A, hA, hμ, fun ω hω ↦ ⟨(hn ω hω).1,
    phase_bound_real (E.supportHistory ω).driver a h
      (TrainingFamily.trainingAllowance bx bw bv) (hn ω hω).2⟩⟩

end
end MindFormal.A617Choice.FullTraining.Parameters

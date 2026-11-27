import MindFormal.Example.A617Choice.TrainingNoise
import MindFormal.Run.A617Judgment.SupportPhaseNoise
import MindFormal.Tools.A617Judgment.SupportPhaseTimes
import MindFormal.Tools.A617Judgment.EpisodeEventCoupling

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A617Choice.TrainingFamily
noncomputable section
open Set MeasureTheory A617Judgment
open scoped NNReal BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable
variable {d : ℕ} (P : Parameters d)

def phaseNoisePrice (h : ℝ≥0) (bx bw bv : ℝ) : ℝ :=
  ∑ c, StateExperiment.conditionalRowPrice
    (trainingAllowance bx bw bv c) (trainingLoading P c) h

/-- Every coordinate of the same original Brownian family is paid on a
continuation phase. The bound is uniform over the actual state, native
focus and causal returns. It supplies no winning or bank event. -/
theorem phase_noise_event {Ω : Type*} [MeasurableSpace Ω]
    (B : EquationGround Ω (PageFamily.Coord (d + 3))) (hB : CompletedEquationGround B)
    (H : ℝ≥0) (W : ConstructedWorld (mind P) B)
    (a h : ℝ≥0) (hh : 0 < h) (hah : a + h ≤ H)
    {bx bw bv : ℝ} (hbx : 0 < bx) (hbw : 0 < bw) (hbv : 0 < bv) :
    let E := experiment B P hB H W
    ∃ A : Set Ω, MeasurableSet A ∧ 1 - phaseNoisePrice P h bx bw bv ≤ B.μ.real A ∧
      ∀ ω ∈ A, E.own.data.toPhysicalNoiseData.Good ω ∧
        ∀ t ∈ Icc (a : ℝ) (a + h), ∀ c,
          |(E.supportHistory ω).driver t.toNNReal c - (E.supportHistory ω).driver a c| ≤
            trainingAllowance bx bw bv c := by
  intro E
  obtain ⟨A, hA, hμ, hn⟩ := native_phase_noise E a h hh hah
    (trainingAllowance bx bw bv) (trainingLoading P)
    (by intro c; rcases c with c|(c|(c|c)) <;>
      first | assumption | norm_num [trainingAllowance])
    (by
      intro ω _ s _ c
      change (∑ j, ((mind P).amplitude
        ((E.supportHistory ω).state s, (E.supportHistory ω).input s,
          (E.supportHistory ω).pulse s) c j) ^ 2) ≤ _
      exact (training_loading_sq P _ c).le)
  refine ⟨A, hA, hμ, ?_⟩
  intro ω hω
  exact ⟨(hn ω hω).1, phase_bound_real (E.supportHistory ω).driver a h
    (trainingAllowance bx bw bv) (hn ω hω).2⟩

end
end MindFormal.A617Choice.TrainingFamily

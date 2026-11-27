import MindFormal.Example.A617Judgment.SupportTrainingNoise
import MindFormal.Example.A617Judgment.SupportQueryInput
import MindFormal.Run.A617Judgment.SupportPhaseNoise
set_option linter.style.header false

namespace MindFormal.A617Judgment.SupportLearning.Parameters
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable
variable {d : ℕ} [NeZero d] (P : Parameters d)

omit [NeZero d]

def inputLoading (u : Port d → ℝ) : Coord d → ℝ
  | .inl _ => P.sW
  | .inr (.inl i) => activityNoise P.R P.quiet (P.on i) (u i)
  | .inr (.inr (.inl _)) => P.sv
  | .inr (.inr (.inr _)) => 0

def phaseNoisePrice (u : Port d → ℝ) (h : ℝ≥0) (bx bw bv : ℝ) : ℝ :=
  ∑ c,StateExperiment.conditionalRowPrice (trainingAllowance bx bw bv c) (P.inputLoading u c) h

theorem inputLoading_sq (u : Port d → ℝ) (z : MindState (Port d) 2 Unit Unit)
    (q : Port d → ℝ) (c : Coord d) :
    (∑ j,(P.loading (z,u,q) c j)^2)=(P.inputLoading u c)^2 := by
  rw [P.loading_rowSq]
  rcases c with c|(c|(c|c)) <;> simp only [loading,inputLoading,ite_true]

theorem inputLoading_blank : P.inputLoading 0=P.trainingLoading := by
  funext c
  rcases c with c|(i|(c|c)) <;> try rfl
  change activityNoise P.R P.quiet (P.on i) 0=P.quiet
  exact activityNoise_quiet_low P.R_pos (by linarith [P.R_pos]) P.quiet (P.on i)

theorem inputLoading_offered (M : Finset (Fin d)) (B : ℝ) (i : Fin d) (hi : i ∈ M) :
    P.inputLoading (P.queryInput M B) (.inr (.inl (optionPort i)))=P.on (optionPort i) := by
  change activityNoise P.R P.quiet (P.on (optionPort i)) (P.queryInput M B (optionPort i))=_
  rw [P.queryInput_option,ite_eq_left hi]
  exact activityNoise_on P.R_pos.ne' _ _

variable {Ω : Type*} [MeasurableSpace Ω]
    (B : EquationGround Ω (Coord d)) (hB : CompletedEquationGround B)
    (H : ℝ≥0) (W : ConstructedWorld P.mind B)

theorem phase_noise_event (a h : ℝ≥0) (hh : 0 < h) (hah : a + h ≤ H)
    (u : Port d → ℝ) {bx bw bv : ℝ} (hbx : 0 < bx) (hbw : 0 < bw) (hbv : 0 < bv)
    (hin : ∀ ω, (P.experimentWorld B hB H W).own.data.toPhysicalNoiseData.Good ω →
      ∀ s ∈ Ioc a (a + h), ((P.experimentWorld B hB H W).supportHistory ω).input s = u) :
    let E := P.experimentWorld B hB H W
    ∃ A : Set Ω,MeasurableSet A ∧ 1-P.phaseNoisePrice u h bx bw bv ≤ B.μ.real A ∧
      ∀ ω ∈ A,E.own.data.toPhysicalNoiseData.Good ω ∧
        ∀ t ∈ Icc a (a+h),∀ c,
          |(E.supportHistory ω).driver t c-(E.supportHistory ω).driver a c| ≤
            trainingAllowance bx bw bv c := by
  intro E
  exact native_phase_noise E a h hh hah (trainingAllowance bx bw bv) (P.inputLoading u)
    (by intro c; rcases c with c|(c|(c|c)) <;> first | assumption | norm_num [trainingAllowance])
    (by
      intro ω hg s hs c
      change (∑ j,(P.loading ((E.supportHistory ω).state s,
        (E.supportHistory ω).input s,(E.supportHistory ω).pulse s) c j)^2) ≤ _
      rw [hin ω hg s hs,P.inputLoading_sq])

end
end MindFormal.A617Judgment.SupportLearning.Parameters

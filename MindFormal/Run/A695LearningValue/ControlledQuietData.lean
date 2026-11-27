import MindFormal.Run.A695LearningValue.ControlledQuiet

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A695LearningValue
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped NNReal Topology BigOperators

variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Fintype J]

theorem admitted_controlled_quiet_positive_data (E : AdmittedExperiment Ω N n T Λ J)
    (d : MindDriftData (Fin N) n T Λ) (hd : PhysicalCoefficientRegularity d)
    (he : E.data.toPhysicalNoiseData.data = d) (H : ℝ≥0)
    (R : ControlledPath d H)
    (control : J → ℝ≥0 → ℝ) (hc : ∀ j, Continuous (control j))
    (hz : ∀ j, control j 0 = 0)
    (loaded : ∀ t : ℝ≥0, ∀ ht : t ≤ H, ∀ c,
      R.requiredDriver hd ⟨t,t.coe_nonneg,ht⟩ c =
        ∑ j, E.constant.matrix c j * control j t)
    {U B δ : ℝ} (hU : 0 ≤ U) (hB : 0 ≤ B) (hδ : 0 < δ)
    (href : ∀ t, ‖R.path t‖ ≤ B)
    (hinput : ∀ t ∈ Icc 0 (H : ℝ), ‖R.input t‖ ≤ U)
    (start : ∀ ω, (E.start.state ω).val = R.start.val)
    (world : ∀ ω, E.data.toPhysicalNoiseData.Good ω →
      ∀ t ∈ Icc 0 (H : ℝ), (E.data.toPhysicalNoiseData.globalData ω).input t = R.input t)
    (mode : ∀ t ∈ Ico 0 (H : ℝ), R.mode t = heldMode none)
    (margins : ∀ t ∈ Icc 0 (H : ℝ), ∀ y : PhysicalState N n T Λ,
      ‖y.val - R.path.IccExtend H.coe_nonneg t‖ ≤ δ →
      ∀ c i, E.mind.reads.guards c y i < 0) :
    ∃ good : Set Ω, MeasurableSet good ∧
      MeasurableSet[E.ground.filtration H] good ∧ 0 < E.ground.μ good ∧
      ∀ ω ∈ good,
        E.data.toPhysicalNoiseData.Good ω ∧
        (∀ t ∈ Icc 0 (H : ℝ),
          ‖(E.data.toPhysicalNoiseData.globalData ω).state t -
            R.path.IccExtend H.coe_nonneg t‖ ≤ δ / 2 ∧
          (E.data.toPhysicalNoiseData.globalData ω).input t = R.input t ∧
          (E.data.toPhysicalNoiseData.globalData ω).pulse t = heldMode none) ∧
        ∀ c m, (((E.data.toPhysicalNoiseData.globalData ω).native H c).search m).event =
          none := by
  subst d
  exact admitted_controlled_quiet_positive E H R control hc hz loaded hU hB hδ
    href hinput start world mode margins

end
end MindFormal.A695LearningValue

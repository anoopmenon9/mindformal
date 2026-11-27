import MindFormal.Example.A617Choice.TrainingProfilePrepared
import MindTag

set_option linter.style.header false

namespace MindFormal.A617Choice
noncomputable section
open Set MeasureTheory TrainingFamily
open scoped NNReal

/-- 16.12.13; ORDER L621. Every finite collection of finite strictly
positive support/requirement profiles and every positive accuracy and
failure tolerance has common primitive RT1.8 mind parameters, two unequal
positive kind rates, a nonconstant surprise gain, positive noise and a
common finite training duration. Separate delivered preparations write the
profiles from zero relations, activities, traces and both value banks.
On any original Brownian ground with the primitive reset-clock statistics,
the constructed causal experiment has a measurable acquisition event of
mass at least 1-p. Each actual support and signed requirement is within
delta. Native focus, both writers, all ports, clock events and primary
action returns operate throughout; positive primary deliveries continue
after training. The reference is computed, never asserted to be a mean.
This existential construction chooses positive constant independent
nontrace amplitudes, as permitted for deterministic profile existence;
it asserts no exact held-OU passage law and no arbitrary relation-matrix
reachability. No desired history, bank, event or proof step is supplied. -/
@[clause "16.12" 13]
theorem result_16_12_13_L621 {J : Type*} [Finite J] {d : ℕ} [NeZero d]
    (z b : J → Fin d → ℝ) (hz : ∀ j i, 0 < z j i) (hb : ∀ j i, 0 < b j i)
    {δ p : ℝ} (hδ : 0 < δ) (hp : 0 < p) :
    ∃ A : ProfilePlan z b δ p,
      (mind A.parameters).η 0 ≠ (mind A.parameters).η 1 ∧
      (mind A.parameters).gain 0 < (mind A.parameters).gain (fun _ _ ↦ 1) ∧
      (∀ k : Fin 2, 0 < A.restingInput (primaryPort d k)) ∧
      ∀ {Ω : Type} [MeasurableSpace Ω]
        (B : EquationGround Ω (PageFamily.Coord (d + 3)))
        (hB : CompletedEquationGround B) (clock : ClockSource B A.clockRate A.clockLaw)
        (j : J),
        let E := A.preparedExperiment B clock hB j
        (∀ ω, (E.supportHistory ω).state 0 = 0) ∧
        ∃ good : Set Ω, MeasurableSet good ∧ 1 - p ≤ B.μ.real good ∧
          ∀ ω ∈ good, E.own.data.toPhysicalNoiseData.Good ω ∧ ∀ i : Fin d,
            |drive A.parameters.ε₀ A.parameters.L A.parameters.εF 1 0
              (mindValue ((E.supportHistory ω).state A.horizon) (i.castAdd 3)) - z j i| < δ ∧
            |1 - A.parameters.γ *
                mindValue ((E.supportHistory ω).state A.horizon) (i.castAdd 3) 0 () +
              A.parameters.γ *
                mindValue ((E.supportHistory ω).state A.horizon) (i.castAdd 3) 1 () - b j i| <
                  δ := by
  obtain ⟨A⟩ := profile_plan_exists z b hz hb hδ hp
  refine ⟨A, rates_differ A.parameters, gain_not_constant A.parameters, ?_, ?_⟩
  · intro k
    rw [A.restingInput_primary]
    exact mul_pos A.parameters.dp_pos A.t_pos
  · intro Ω _ B hB clock j
    exact A.prepared_acquisition B clock hB j

end
end MindFormal.A617Choice

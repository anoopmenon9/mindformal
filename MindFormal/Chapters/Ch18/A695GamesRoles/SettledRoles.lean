import MindTag
import MindFormal.Run.A695GamesRoles.SettledRoles

set_option linter.style.header false
set_option linter.style.longLine false

namespace MindFormal.A695GamesRoles
noncomputable section
open Set MeasureTheory GivenCompleteHistory
open scoped NNReal

variable {Ω A J : Type*} [MeasurableSpace Ω] [Fintype A]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} {ℱ : Filtration ℝ≥0 ‹MeasurableSpace Ω›}

/-- The full stationary augmented law is supplied. Its projection retains
each member's bar and all calibrated carriers; no attraction is asserted. -/
@[clause "23.7" 36]
theorem result_23_7_36_L697 (r : GroupsWorld.ObservedContinuation μ ℱ A N n V Λ J)
    {Aug : Type*} [MeasurableSpace Aug] (π : Measure Aug) (Z : ℝ≥0 → Ω → Aug)
    (hZ : ∀ t, Measurable (Z t)) (stationary : ∀ t, μ.map (Z t) = π)
    (X : (a : A) → Aug → Fin (N a) → ℝ)
    (hX : ∀ a i, Measurable fun z ↦ X a z i)
    (actual : ∀ t ω a i, activity r a t ω i = X a (Z t ω) i)
    (bar : A → ℝ) (cue : (a : A) → Fin (N a))
    (meaning : (a : A) → Finset (Fin (N a))) (t : ℝ≥0) :
    μ {ω | ∀ a, bar a ≤ activity r a t ω (cue a) ∧
        ∀ i ∈ meaning a, activity r a t ω i < bar a} =
      π {z | ∀ a, bar a ≤ X a z (cue a) ∧ ∀ i ∈ meaning a, X a z i < bar a} := by
  exact settled_roles r π Z hZ stationary X hX actual bar cue meaning t

end
end MindFormal.A695GamesRoles

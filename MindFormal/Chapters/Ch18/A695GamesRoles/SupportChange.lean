import MindTag
import MindFormal.Run.A695GamesRoles.Support

set_option linter.style.header false
set_option linter.style.longLine false

namespace MindFormal.A695GamesRoles
noncomputable section
open Set MeasureTheory GivenCompleteHistory
open scoped NNReal

variable {Ω A J : Type*} [MeasurableSpace Ω] [Fintype A]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} {ℱ : Filtration ℝ≥0 ‹MeasurableSpace Ω›}

/-- Both observations use the actual complete support, including every
below-bar contributor, received input, value, signed relation and live pulse. -/
@[clause "23.7" 33]
theorem result_23_7_33_L697
    (r : GroupsWorld.ObservedContinuation μ ℱ A N n V Λ J)
    (a : A) (s t : ℝ≥0) (ω : Ω) (i : Fin (N a)) :
    let P := pool (r.member a).activity.σ (support r a s ω)
    let P' := pool (r.member a).activity.σ (support r a t ω)
    let J := support r a s ω i
    let J' := support r a t ω i
    (J' / P' - J / P = (P * (J' - J) - J * (P' - P)) / (P * P')) ∧
    (J / P < J' / P' ↔ J * (P' - P) < P * (J' - J)) ∧
    (target r a s ω i < target r a t ω i ↔
      J / P < J' / P' ∧ (r.member a).activity.g < J' / P') ∧
    (∀ bar, target r a t ω i - bar =
      max (SupportRead.excess (r.member a).activity.σ (r.member a).activity.g
        (support r a t ω) bar i / P') (-bar)) := by
  exact native_support_change r a s t ω i

end
end MindFormal.A695GamesRoles

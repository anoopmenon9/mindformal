import MindFormal.Run.GivenCompleteHistory.Read
import MindFormal.Run.A641Awareness.SupportAlgebra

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
theorem native_support_change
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
  dsimp only
  have hp : 0 < pool (r.member a).activity.σ (support r a s ω) :=
    pool_pos _ _ (r.member a).activity.σ_pos (fun _ ↦ (r.member a).transform.nonneg _)
  have hp' : 0 < pool (r.member a).activity.σ (support r a t ω) :=
    pool_pos _ _ (r.member a).activity.σ_pos (fun _ ↦ (r.member a).transform.nonneg _)
  refine ⟨?_, ?_, ?_, fun bar ↦ SupportRead.clipped_excess _ _ _ _ _ hp'.ne'⟩
  · field_simp [hp.ne', hp'.ne']
    ring
  · rw [div_lt_div_iff₀ hp hp']
    constructor <;> intro h <;> nlinarith
  · change max (_ - _) 0 < max (_ - _) 0 ↔ _
    rw [max_lt_iff, lt_max_iff, lt_max_iff]
    constructor
    · rintro ⟨h, hpos⟩
      have ha : (r.member a).activity.g <
          support r a t ω i / pool (r.member a).activity.σ (support r a t ω) := by
        rcases hpos with hpos | hpos
        · linarith
        · exact (lt_irrefl _ hpos).elim
      rcases h with h | h
      · exact ⟨by linarith, ha⟩
      · exact ⟨by linarith, ha⟩
    · rintro ⟨h, hpos⟩
      exact ⟨Or.inl (by linarith), Or.inl (by linarith)⟩

end
end MindFormal.A695GamesRoles

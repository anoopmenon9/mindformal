import MindFormal.Run.SupportRecords
import MindFormal.Equations.Scores
set_option linter.style.header false

namespace MindFormal.Choice
noncomputable section
open Set
open scoped NNReal
variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Fintype J]

/-- RT1's moving native first-event conclusion, ordinary activity-floor
corner, with a complete guard/score certificate at the actual release.
Every competing output is tested. The state and both writers remain live. -/
theorem native_choice_certificate_own_floor_corner
    (E : StateExperiment Ω N n T Λ J) (ω : Ω) (H : ℝ≥0)
    (k : ℕ) (w : Fin N) (L U : ℝ)
    (eligible : ((E.supportHistory ω).native H false).release k ≤ U)
    (hU : U ≤ H)
    (before : ∀ t, ((E.supportHistory ω).native H false).release k ≤ t → t < L →
      ∀ j, (E.supportHistory ω).reads.guards false ((E.supportHistory ω).realPath t) j < 0)
    (qualifies : 0 ≤ (E.supportHistory ω).reads.guards false
      ((E.supportHistory ω).realPath U) w)
    (dominates : ∀ t ∈ Icc L U, ∀ j, j ≠ w →
      0 ≤ (E.supportHistory ω).reads.guards false ((E.supportHistory ω).realPath t) j →
      0 ≤ (E.supportHistory ω).reads.guards false ((E.supportHistory ω).realPath t) w ∧
      (E.supportHistory ω).reads.scores false ((E.supportHistory ω).realPath t) j <
        (E.supportHistory ω).reads.scores false ((E.supportHistory ω).realPath t) w) :
    ∃ t ∈ Icc L U, E.supportRecord H false k ω = (t, Sum.inl w) := by
  obtain ⟨t,ht,he⟩ := native_first_certificate
    (((E.supportHistory ω).native H false).search k) w eligible hU before qualifies dominates
  exact ⟨t,ht,by rw [E.support_record_eq H false k ω,he]; rfl⟩

end
end MindFormal.Choice

import MindFormal.Chapters.Ch19.Aware
set_option linter.style.header false

namespace MindFormal.Page
noncomputable section
open scoped NNReal
variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Fintype J]

/-- PG1.18 on every own run: selected activities above α with tracking error
at most d<α obey the strict simultaneous-target budget. -/
theorem activity_tracking_budget (E : StateExperiment Ω N n T Λ J)
    (ω : Ω) (t α d : ℝ) (hd : d < α) (S : Finset (Fin N))
    (hx : ∀ i ∈ S, α ≤ (E.supportHistory ω).x t i)
    (htrack : ∀ i ∈ S, |(E.supportHistory ω).x t i -
      (E.supportHistory ω).target i t| ≤ d) :
    (S.card : ℝ) * ((E.supportHistory ω).data.activity.g + α - d) < 1 := by
  have h := Awareness.target_budget_own_floor_corner E ω t (α - d) (sub_pos.mpr hd) S
    (fun i hi ↦ by have hh := (abs_le.mp (htrack i hi)).2; linarith [hx i hi])
  convert h using 1; ring

end
end MindFormal.Page

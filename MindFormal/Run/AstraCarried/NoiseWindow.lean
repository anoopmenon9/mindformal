import MindFormal.Run.AstraCarried.Handoff
import MindFormal.Run.RestartedExcursion
import MindFormal.Run.PhysicalShift

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.AstraCarried
noncomputable section
open Set MeasureTheory
open scoped NNReal
variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ}
variable {T Λ J : Type*} [Fintype T] [Fintype Λ] [Fintype J]

/-- One excursion event controls the complete original driver on the
continuation window. Trace rows have zero loading but remain in the norm. -/
theorem full_driver_bound (E : StateExperiment Ω N n T Λ J)
    (H : ℝ≥0) (c : HorizonTime (H : ℝ)) {b : ℝ} (hb : 0 ≤ b) {ω : Ω}
    (hg : E.own.data.toPhysicalNoiseData.Good ω)
    (hbad : ω ∉ E.ownExcursion id (fun _ ↦ b)
      (fun _ ↦ (⟨c, c.2.1⟩ : ℝ≥0)) (⟨H - c, sub_nonneg.mpr c.2.2⟩ : ℝ≥0)) :
    ∀ t, ‖shiftDriver c ((E.supportHistory ω).toFinite H).driver t‖ ≤ b := by
  intro t
  apply (pi_norm_le_iff_of_nonneg hb).mpr
  intro j
  have hct : 0 ≤ (c : ℝ) + t := add_nonneg c.2.1 t.2.1
  let a : ℝ≥0 := ⟨c, c.2.1⟩
  let h : ℝ≥0 := ⟨H - c, sub_nonneg.mpr c.2.2⟩
  have ht : (c : ℝ) + t ∈
      Icc (a : ℝ) ((a + h : ℝ≥0) : ℝ) := by
    constructor
    · change (c : ℝ) ≤ c + t
      linarith [t.2.1]
    · change (c : ℝ) + t ≤ c + (H - c)
      linarith [t.2.2]
  have he := E.driver_of_no_excursion id (fun _ ↦ b) hg hbad ht j
  have hcn : ((c : ℝ) + t).toNNReal = (⟨c + t, hct⟩ : ℝ≥0) := by
    ext
    exact Real.coe_toNNReal _ hct
  rw [hcn] at he
  exact he

end
end MindFormal.AstraCarried

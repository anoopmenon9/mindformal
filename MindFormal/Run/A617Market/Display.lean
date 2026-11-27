import MindFormal.Run.SupportHistory
import Mathlib.Analysis.SpecialFunctions.Log.Basic

set_option linter.style.header false
set_option linter.style.longLine false
namespace MindFormal.A617Market
noncomputable section
open Set

def displayReference (target ν t : ℝ) : ℝ :=
  target + (2 / 5 - target) * Real.exp (-(ν * t))

theorem display_reference_endpoint {ν H : ℝ} (hH : ν * H = Real.log 10) :
    displayReference (2 / 5) ν H = 2 / 5 ∧ displayReference (3 / 20) ν H = 7 / 40 := by
  have he : Real.exp (-(ν * H)) = 1 / 10 := by
    rw [hH,Real.exp_neg,Real.exp_log (by norm_num : (0:ℝ) < 10)]
    norm_num
  norm_num [displayReference,he]

/-- The strict reference margin is transferred to D7 of the two complete
actual histories. The error here must be the complete activity error, after
the changing gain, links, values, native focus, returns and full pool have
all been charged. A frozen-numerator instantaneous share is not this error. -/
theorem display_awareness {Ω J T Λ : Type*} [MeasurableSpace Ω]
    [Fintype J] [Fintype T] [Fintype Λ] {N n : ℕ}
    (plain shown : StateExperiment Ω N n T Λ J) (ω : Ω) (i : Fin N)
    (ν H e : ℝ) (hH : ν * H = Real.log 10) (he : e < 1 / 40)
    (hp : |mindActivity ((plain.supportHistory ω).state H) i -
      displayReference (2 / 5) ν H| ≤ e)
    (hs : |mindActivity ((shown.supportHistory ω).state H) i -
      displayReference (3 / 20) ν H| ≤ e) :
    i ∈ plain.aware ω H (1 / 5) ∧ i ∉ shown.aware ω H (1 / 5) := by
  obtain ⟨hrp,hrs⟩ := display_reference_endpoint hH
  rw [hrp] at hp
  rw [hrs] at hs
  have hpa := abs_le.mp hp
  have hsa := abs_le.mp hs
  change (1 / 5:ℝ) ≤ mindActivity ((plain.supportHistory ω).state H) i ∧
    ¬ (1 / 5:ℝ) ≤ mindActivity ((shown.supportHistory ω).state H) i
  constructor
  · linarith
  · exact not_le.mpr (by linarith)

end
end MindFormal.A617Market

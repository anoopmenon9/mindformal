import MindFormal.Run.ResidualNative
import MindFormal.Run.StatePieces
set_option linter.style.header false

/-! Entering pulses expire on their declared clocks even before the first
new native event. The switch program retains this same entering pulse in
every stage, so switching does not reset its remaining duration. -/

namespace MindFormal.GroupsWorld
noncomputable section
open Set MeasureTheory
open scoped NNReal

variable {Ω : Type*} {N : ℕ} {mΩ : MeasurableSpace Ω}
  {ℱ : Filtration ℝ≥0 mΩ}

def enteringPulse (remaining : Ω → Fin N → ℝ≥0) (t : ℝ≥0) (ω : Ω) : Fin N → ℝ :=
  fun i ↦ if t < remaining ω i then 1 else 0

theorem enteringPulse_binary (remaining : Ω → Fin N → ℝ≥0) (t : ℝ≥0) (ω : Ω)
    (i : Fin N) : enteringPulse remaining t ω i ∈ ({0, 1} : Set ℝ) := by
  unfold enteringPulse
  split_ifs <;> simp

theorem enteringPulse_progressive {remaining : Ω → Fin N → ℝ≥0}
    (hr : Measurable[ℱ 0] remaining) : Progressive ℱ (enteringPulse remaining) := by
  intro T
  have hm : Measurable[ℱ T] remaining := hr.mono (ℱ.mono zero_le) le_rfl
  let : MeasurableSpace Ω := ℱ T
  apply Measurable.stronglyMeasurable
  apply Measurable.of_eval
  intro i
  exact Measurable.ite
    (measurableSet_lt (measurable_subtype_coe.comp measurable_fst)
      (((measurable_pi_apply i).comp hm).comp measurable_snd))
    measurable_const measurable_const

def carriedPiecePulse (pause : ℝ) (remaining : Ω → Fin N → ℝ≥0)
    (θ : Ω → WithTop ℝ≥0) (h : Ω → ClockHistories N) (t : ℝ≥0) (ω : Ω) :
    Fin N → ℝ := fun i ↦
  max (enteringPulse remaining t ω i) (piecePulse pause θ h t ω i)

theorem carriedPiecePulse_progressive (pause : ℝ) {remaining : Ω → Fin N → ℝ≥0}
    (hr : Measurable[ℱ 0] remaining) {θ : Ω → WithTop ℝ≥0}
    (hθ : IsStoppingTime ℱ θ) {h : Ω → ClockHistories N}
    (hh : KnownAt ℱ θ (emptyClocks N) h) :
    Progressive ℱ (carriedPiecePulse pause remaining θ h) := by
  intro T
  have he := enteringPulse_progressive hr T
  have hp := progressive_piecePulse pause hθ hh T
  let : MeasurableSpace Ω := ℱ T
  apply Measurable.stronglyMeasurable
  exact Measurable.of_eval fun i ↦
    (((measurable_pi_apply i).comp he.measurable).max
      ((measurable_pi_apply i).comp hp.measurable))

theorem carriedPiecePulse_binary (pause : ℝ) (remaining : Ω → Fin N → ℝ≥0)
    (θ : Ω → WithTop ℝ≥0) (h : Ω → ClockHistories N) (t : ℝ≥0) (ω : Ω)
    (i : Fin N) : carriedPiecePulse pause remaining θ h t ω i ∈ ({0, 1} : Set ℝ) := by
  have he := enteringPulse_binary remaining t ω i
  have hp : piecePulse pause θ h t ω i ∈ ({0, 1} : Set ℝ) := by
    unfold piecePulse
    split_ifs
    · exact historyPulse_binary pause (h ω true).val t i
    · simp
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at he hp ⊢
  rcases he with he | he <;> rcases hp with hp | hp <;>
    simp [carriedPiecePulse, he, hp]

theorem carriedPiecePulse_after (pause : ℝ) (remaining : Ω → Fin N → ℝ≥0)
    (θ : Ω → WithTop ℝ≥0) (h : Ω → ClockHistories N) {t : ℝ≥0} {ω : Ω}
    (ht : θ ω < (t : WithTop ℝ≥0)) :
    carriedPiecePulse pause remaining θ h t ω =
      residualPulse (remaining ω) pause (h ω true).val t := by
  funext i
  simp only [carriedPiecePulse, enteringPulse, piecePulse, ht, ite_true, residualPulse]
  simp only [NNReal.coe_lt_coe]

end
end MindFormal.GroupsWorld

import MindFormal.Example.A617Settling.EvolutionRelation
import MindFormal.Example.A617Settling.Dose
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

/-! The settling estimate on every retained physical preparation. -/
namespace MindFormal.A617Settling.Evolution
noncomputable section
open Set MeasureTheory
open scoped NNReal

/-- The full native relation damping receives at least 3/2 dose on the
four-unit excitation event, including changing inputs and surprise gain. -/
theorem relation_excitation_dose (ε : ℝ) (R : Evolution 1 2 Unit Unit)
    {s : ℝ} (hs : 0 ≤ s)
    (hx : ∀ t ∈ Icc (1 : ℝ) 4, 1 ≤ activity (R.state (s + t))) :
    (3 / 2 : ℝ) ≤ ∫ t in (0 : ℝ)..4,
      relationDamping ε (R.input (s + t)) (R.state (s + t)) := by
  have hi : IntervalIntegrable
      (fun t ↦ relationDamping ε (R.input (s + t)) (R.state (s + t))) volume 0 4 := by
    have h := (relationDamping_integrable ε R hs (by linarith : s ≤ s + 4)).comp_add_left s
    simpa only [sub_self, add_sub_cancel_left] using h
  have h := interval_dose (a := 1) (b := 4) (c := 1 / 2)
    (by norm_num) (by norm_num) le_rfl hi
    (fun t _ ↦ (relationDamping_envelope ε (R.input (s + t)) (R.realPath (s + t))).1)
    (fun t ht ↦ by
      have hl := relationDamping_lower ε (R.input (s + t)) (R.realPath (s + t))
      have hxt := hx t ht
      change 1 ≤ activity (R.realPath (s + t)).val at hxt
      change (1 / 2 : ℝ) ≤
        relationDamping ε (R.input (s + t)) (R.realPath (s + t)).val
      linarith only [hl, hxt])
  norm_num at h
  exact h

/-- The transformed values each receive their own positive certified dose. -/
theorem value_excitation_dose (η : ℝ) (hη : 0 ≤ η)
    (R : Evolution 1 2 Unit Unit) {s : ℝ}
    (hr : ∀ t ∈ Icc (2 : ℝ) 4, traceLevel ≤ trace (R.state (s + t))) :
    2 * η * presenceLevel ^ 2 ≤
      ∫ t in (0 : ℝ)..4, valueDamping η (R.state (s + t)) := by
  have hc : Continuous (fun t : ℝ ↦ valueDamping η (R.state (s + t))) :=
    (valueDamping_continuous η).comp
      (R.realPath.continuous.comp (continuous_const.add continuous_id))
  have h := interval_dose (a := 2) (b := 4) (c := η * presenceLevel ^ 2)
    (by norm_num) (by norm_num) le_rfl (hc.intervalIntegrable _ _)
    (fun t _ ↦ (valueDamping_bounds hη (R.realPath (s + t))).1)
    (fun t ht ↦ valueDamping_of_trace_lower hη (R.realPath (s + t)) (hr t ht))
  nlinarith only [h]

end
end MindFormal.A617Settling.Evolution

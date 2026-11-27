import MindFormal.Example.A617Settling.Damping
import MindFormal.Tools.A617Settling.Dose
set_option linter.style.header false

/-! ST10's doses for the complete ST8 and ST9 damping coefficients. -/
namespace MindFormal.A617Settling
noncomputable section
open Set MeasureTheory
open scoped NNReal

theorem relationDamping_lower (ε : ℝ) (u : Fin 1 → ℝ) (s : Physical) :
    activity s.val / 2 ≤ relationDamping ε u s.val := by
  have hx : 0 ≤ activity s.val := s.property.1 0
  have hM := (gainAt_bounds ε u s.val).1
  have hC := (presence_bounds s).1
  have hMx : activity s.val ≤ gainAt ε u s.val * activity s.val := by
    nlinarith only [mul_le_mul_of_nonneg_right hM hx]
  have hprod : 0 ≤ gainAt ε u s.val * activity s.val * presence s.val :=
    mul_nonneg (mul_nonneg (le_trans (by norm_num) hM) hx) hC
  unfold relationDamping
  nlinarith only [hMx, hprod]

def valueDamping (η : ℝ) (s : PhysicalArray) : ℝ := η * presence s ^ 2

theorem valueDamping_continuous (η : ℝ) :
    Continuous (fun s : Physical ↦ valueDamping η s.val) :=
  (presence_continuous.pow 2).const_mul η

theorem valueDamping_bounds {η : ℝ} (hη : 0 ≤ η) (s : Physical) :
    valueDamping η s.val ∈ Icc (0 : ℝ) η := by
  rcases presence_bounds s with ⟨h0, h1⟩
  constructor
  · exact mul_nonneg hη (sq_nonneg _)
  · unfold valueDamping
    apply mul_le_of_le_one_right hη
    nlinarith only [h0, h1, sq_nonneg (presence s.val - 1)]

theorem valueDamping_of_trace_lower {η : ℝ} (hη : 0 ≤ η) (s : Physical)
    (hr : traceLevel ≤ trace s.val) :
    η * presenceLevel ^ 2 ≤ valueDamping η s.val := by
  have hc := presence_of_trace_lower s hr
  unfold valueDamping
  apply mul_le_mul_of_nonneg_left _ hη
  nlinarith only [presenceLevel_pos, hc, sq_nonneg (presence s.val - presenceLevel)]

/-- The full native relation damping receives at least 3/2 dose on the
four-unit excitation event, including changing inputs and surprise gain. -/
theorem relation_excitation_dose (ε : ℝ) (R : PhysicalGlobalData 1 2 Unit Unit)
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
    (R : PhysicalGlobalData 1 2 Unit Unit) {s : ℝ}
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
end MindFormal.A617Settling

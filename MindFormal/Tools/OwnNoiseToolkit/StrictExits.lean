import MindFormal.Tools.StoppedNeighbourhood
set_option linter.style.header false

namespace MindFormal.OwnNoiseToolkit
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped NNReal
open ItoFiltration

/-- A strict estimate through the common stopped time excludes either continuous
boundary. Keeping both paths abstract makes the first-exit argument opaque to callers. -/
theorem horizon_lt_jointExit {Ω I K : Type*} [Fintype I] [Fintype K]
    {X : ℝ≥0 → Ω → I → ℝ} {Y : ℝ≥0 → Ω → K → ℝ}
    {R S H : ℝ≥0} {ω : Ω}
    (hx : Continuous fun t ↦ X t ω) (hy : Continuous fun t ↦ Y t ω)
    (hstrict : ∀ t ≤ H,
      (t : WithTop ℝ≥0) ≤ min (exitTime X R ω) (exitTime Y S ω) →
      ‖X t ω‖ < R ∧ ‖Y t ω‖ < S) :
    (H : WithTop ℝ≥0) < min (exitTime X R ω) (exitTime Y S ω) := by
  by_contra hn
  have hσH := le_of_not_gt hn
  let σ := min (exitTime X R ω) (exitTime Y S ω)
  let r := stopTime σ H
  have hr : (r : WithTop ℝ≥0) = σ := by
    rw [coe_stopTime, min_eq_right hσH]
  have hrH : r ≤ H := stopTime_le _ _
  rcases le_total (exitTime X R ω) (exitTime Y S ω) with ho | ho
  · have he : (r : WithTop ℝ≥0) = exitTime X R ω := hr.trans (min_eq_left ho)
    obtain ⟨s, hs, hreach⟩ := (exitTime_le_iff hx r).mp he.ge
    have hpre : (s : WithTop ℝ≥0) ≤ σ := by rw [← hr]; exact_mod_cast hs
    exact (not_le.mpr (hstrict s (hs.trans hrH) hpre).1) hreach
  · have he : (r : WithTop ℝ≥0) = exitTime Y S ω := hr.trans (min_eq_right ho)
    obtain ⟨s, hs, hreach⟩ := (exitTime_le_iff hy r).mp he.ge
    have hpre : (s : WithTop ℝ≥0) ≤ σ := by rw [← hr]; exact_mod_cast hs
    exact (not_le.mpr (hstrict s (hs.trans hrH) hpre).2) hreach
end
end MindFormal.OwnNoiseToolkit

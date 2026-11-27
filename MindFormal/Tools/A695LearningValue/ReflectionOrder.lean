import MindFormal.Tools.A695LearningValue.PassageAtoms

set_option linter.style.header false

namespace MindFormal.A695LearningValue
noncomputable section
open Set

/-- A nonnegative nondecreasing additive forcing orders the reflected
paths. No differentiability or stochastic monotonicity is assumed. -/
theorem reflection_nondecreasing_shift {H : ℝ} (f g : C(HorizonTime H, ℝ))
    (h : HorizonTime H → ℝ) (hmono : Monotone h) (hn : ∀ t, 0 ≤ h t)
    (he : ∀ t, g t = f t + h t) (t : HorizonTime H) :
    floorReflection f t ≤ floorReflection g t := by
  have hg0 := (floorReflection_nonnegative g t).1
  by_cases hz : floorRegulator f t=0
  · change f t+floorRegulator f t ≤ g t+floorRegulator g t
    rw [hz,he t]
    linarith [hn t]
  · obtain ⟨s,hst,hs⟩ := floorRegulator_attained f t
    have hrpos : 0 < floorRegulator f t :=
      lt_of_le_of_ne (floorReflection_nonnegative f t).1 (Ne.symm hz)
    have hsneg : 0 < -f s := by
      rw [hs] at hrpos
      exact (lt_max_iff.mp hrpos).resolve_right (lt_irrefl _)
    rw [max_eq_left hsneg.le] at hs
    have hg := (le_max_left (-(g s)) 0).trans (floorRegulator_ge g s t hst)
    have hh := hmono hst
    change f t+floorRegulator f t ≤ g t+floorRegulator g t
    rw [he t,he s] at *
    linarith

/-- A nonnegative additive forcing can reduce the floor regulator only.
Together with monotonicity this bounds the physical response difference. -/
theorem reflection_shift_upper {H : ℝ} (f g : C(HorizonTime H, ℝ))
    (h : HorizonTime H → ℝ) (hn : ∀ t, 0 ≤ h t)
    (he : ∀ t, g t = f t + h t) (t : HorizonTime H) :
    floorReflection g t-floorReflection f t ≤ h t := by
  have hr : floorRegulator g t ≤ floorRegulator f t := by
    apply floorRegulator_le g t (floorReflection_nonnegative f t).1
    intro s hs
    have hf := floorRegulator_ge f s t hs
    have hh := hn s
    rw [he s]
    exact (by linarith : -(f s+h s) ≤ -f s).trans ((le_max_left _ _).trans hf)
  change g t+floorRegulator g t-(f t+floorRegulator f t) ≤ h t
  rw [he t]
  linarith

theorem pathMaximum_mono {H : ℝ} (hH : 0 ≤ H) (f g : C(HorizonTime H, ℝ))
    (hfg : ∀ t, f t ≤ g t) : pathMaximum f ≤ pathMaximum g := by
  obtain ⟨t,ht⟩ := pathMaximum_attained hH f
  rw [← ht]
  exact (hfg t).trans (le_pathMaximum g t)

end
end MindFormal.A695LearningValue

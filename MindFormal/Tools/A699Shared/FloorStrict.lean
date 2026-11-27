import MindFormal.Tools.Skorokhod
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A699Shared
noncomputable section
open Set

/-- A strictly increasing added input raises every positive reflected
endpoint strictly. The running floor maximum is attained before that
endpoint whenever the positive regulator contributes. -/
theorem floorReflection_strict_add {H : ℝ} (f h : C(HorizonTime H, ℝ))
    (t : HorizonTime H) (ht : 0 < h t) (hh : ∀ s < t, h s < h t)
    (hf : 0 < floorReflection f t) :
    floorReflection f t < floorReflection (f + h) t := by
  obtain ⟨s, hst, hs⟩ := floorRegulator_attained f t
  change 0 < f t + floorRegulator f t at hf
  change f t + floorRegulator f t < f t + h t + floorRegulator (f + h) t
  by_cases hk : 0 ≤ -f s
  · rw [max_eq_left hk] at hs
    have hlt : s < t := lt_of_le_of_ne hst (by
      intro he
      rw [he] at hs
      rw [hs] at hf
      linarith)
    have hh' := hh s hlt
    have hg := (le_max_left (-(f + h) s) 0).trans (floorRegulator_ge (f + h) s t hst)
    change -(f s + h s) ≤ floorRegulator (f + h) t at hg
    rw [hs]
    linarith
  · rw [max_eq_right (le_of_not_ge hk)] at hs
    have hg := (floorReflection_nonnegative (f + h) t).1
    rw [hs]
    linarith

end
end MindFormal.A699Shared

import MindFormal.Example.A630NativeMargins.SmoothReference

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A630NativeMargins.Learning
noncomputable section
open Set MeasureTheory Filter
open scoped NNReal Topology BigOperators

theorem reference_derivative {γ H : ℝ} (hγ : 0 < γ) (negative : Bool)
    (hH : 0 < H)
    (branch : ∀ t ∈ Icc 0 H, 0 < mindActivity ((reference hγ negative).state t) 0 ∧
      1 / 3 < raw negative ((reference hγ negative).state t))
    {t : ℝ} (ht : t ∈ Icc 0 H) :
    HasDerivWithinAt (reference hγ negative).state
      (smoothField γ negative ((reference hγ negative).state t)) (Icc 0 H) t := by
  let R := reference hγ negative
  let f : ℝ → State := fun s ↦ smoothField γ negative (R.state s)
  have hc : ContinuousOn f (Icc 0 H) :=
    (smoothField_contDiffOn γ negative 0).continuousOn.comp
      R.state.continuous.continuousOn (fun s hs ↦ (branch s hs).2)
  have hi : IntervalIntegrable f volume 0 t :=
    (hc.intervalIntegrable_of_Icc hH.le).mono_set (by
      rw [uIcc_of_le ht.1, uIcc_of_le hH.le]
      exact Icc_subset_Icc_right ht.2)
  have hm : StronglyMeasurable f := by
    apply Measurable.stronglyMeasurable
    apply Measurable.of_eval
    intro c
    rcases c with _ | (_ | (_ | _))
    all_goals
      unfold f smoothField raw mindActivity mindRelation mindTrace mindValue
      fun_prop
  let : Fact (t ∈ Icc 0 H) := ⟨ht⟩
  have hd := intervalIntegral.integral_hasDerivWithinAt_right hi
    (s := Icc 0 H) (t := Icc 0 H) hm.stronglyMeasurableAtFilter (hc t ht)
  have he := hd.const_add (start negative).val
  apply he.congr
  · intro s hs
    exact reference_smooth_equation hγ negative branch hs
  · exact reference_smooth_equation hγ negative branch ht

theorem reference_contDiffOn {γ H : ℝ} (hγ : 0 < γ) (negative : Bool)
    (hH : 0 < H)
    (branch : ∀ t ∈ Icc 0 H, 0 < mindActivity ((reference hγ negative).state t) 0 ∧
      1 / 3 < raw negative ((reference hγ negative).state t)) (n : ℕ) :
    ContDiffOn ℝ n (reference hγ negative).state (Icc 0 H) := by
  apply ODE.contDiffOn_enat_Icc_of_hasDerivWithinAt
    (f := fun (_ : ℝ) s ↦ smoothField γ negative s)
    (u := {s | 1 / 3 < raw negative s})
  · exact (smoothField_contDiffOn γ negative n).comp contDiffOn_snd (fun _ hs ↦ hs.2)
  · exact fun t ht ↦ reference_derivative hγ negative hH branch ht
  · exact fun t ht ↦ (branch t ht).2

end
end MindFormal.A630NativeMargins.Learning

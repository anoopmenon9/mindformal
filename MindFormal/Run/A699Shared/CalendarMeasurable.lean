import MindFormal.Run.A699Shared.CalendarTube
import MindFormal.Run.NativeRecordSpace
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A699Shared
noncomputable section
open Set MeasureTheory AccessibleOutcome
open scoped NNReal
variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ : Type*}
  [Fintype T] [Fintype Λ]

/-- The whole preparation event is measurable on the original ground.
Compact path norms express the simultaneous state corridor; both histories
are the proved measurable native records. The reference record depends only
on the fixed native reads and pauses, not on the world realization. -/
theorem nativeCalendarEvent_measurable
    (S : PhysicalBrownianData Ω N n T Λ (Noisy N n T)) [IsProbabilityMeasure S.μ]
    (H : ℝ≥0) (y : C(HorizonTime H, PhysicalState N n T Λ)) (E δ : ℝ) :
    MeasurableSet (nativeCalendarEvent S H y E δ) := by
  let : Nonempty Ω := nonempty_of_isProbabilityMeasure S.μ
  let : Nonempty (HorizonTime (H : ℝ)) := ⟨⟨0, le_rfl, H.coe_nonneg⟩⟩
  let ω₀ : Ω := Classical.arbitrary Ω
  let D := fun ω ↦ (S.globalData ω).toFinite H
  let Z := fun ω ↦ physicalPathValue ((D ω).coupledPath)
  have hZ : Measurable Z := by
    apply ContinuousMap.measurable_iff_eval.mpr
    intro t
    have hm := (physicalBrownian_adapted_stopping S).1 ⟨t, t.property.1⟩
    have hm' := hm.mono (S.filtration.le _) le_rfl
    convert measurable_subtype_coe.comp hm' using 1
    funext ω
    have he := physicalGlobal_path_eq (S.globalData ω) H ⟨t, t.property.1⟩ t.property.2
    exact congrArg Subtype.val he.symm
  have hh : Measurable (fun ω ↦ (D ω).coupledHistory) :=
    ((physicalBrownian_adapted_stopping S).2.1 H).mono (S.filtration.le H) le_rfl
  have hn : Measurable (fun ω ↦ ‖Z ω - physicalPathValue y‖) :=
    (hZ.sub measurable_const).norm
  have hhist : MeasurableSet {ω | (D ω).coupledHistory = referenceCalendar (D ω₀) y} := by
    have he : {ω | (D ω).coupledHistory = referenceCalendar (D ω₀) y} =
        {ω | ∀ c k, ((D ω).coupledHistory c).val.val k =
          ((referenceCalendar (D ω₀) y) c).val.val k} := by
      ext ω
      constructor
      · intro h c k; rw [h]
      · intro h
        funext c
        apply Subtype.ext
        apply Subtype.ext
        exact funext (h c)
    rw [he]
    simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter fun c ↦ MeasurableSet.iInter fun k ↦
      (((hh.eval (a := c)).subtype_val.subtype_val).eval (a := k))
        (measurableSet_singleton _)
  have hc : MeasurableSet {ω | (D ω).coupledHistory = referenceCalendar (D ω₀) y ∧
      ‖Z ω - physicalPathValue y‖ ≤ E ∧ ‖Z ω - physicalPathValue y‖ < δ} := hhist.inter
    ((measurableSet_le hn measurable_const).inter (measurableSet_lt hn measurable_const))
  convert hc using 1
  ext ω
  simp only [nativeCalendarEvent, mem_ofPred_eq,
    ContinuousMap.norm_le_of_nonempty, ContinuousMap.norm_lt_iff_of_nonempty, forall_and]
  rfl

end
end MindFormal.A699Shared

import MindFormal.Example.CompanionExchange.MeanSupportAutonomy

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.CompanionExchange.MeanSupport
noncomputable section
open Set MeasureTheory PageReductions GroupsWorld
open scoped NNReal

abbrev SubsystemBank := Fin 2 → C(ℝ≥0, ℝ)

def subsystemDriver (H : ℝ≥0) (w : SubsystemBank) : C(HorizonTime H, State) :=
  ⟨fun t c ↦ match c with
      | .inl _ => w 0 ⟨t, t.property.1⟩ - w 0 0
      | .inr (.inl _) => w 1 ⟨t, t.property.1⟩ - w 1 0
      | _ => 0,
    continuous_pi fun c ↦ by
      rcases c with ij | (i | (iba | il)) <;> fun_prop⟩

theorem subsystemDriver_measurable (H : ℝ≥0) : Measurable (subsystemDriver H) := by
  apply ContinuousMap.measurable_iff_eval.mpr
  intro t
  have hm (i : Fin 2) (s : ℝ≥0) : Measurable (fun w : SubsystemBank ↦ w i s) :=
    (ContinuousMap.measurable_eval s).comp (f := fun w : SubsystemBank ↦ w i)
      (measurable_pi_apply i)
  apply Measurable.of_eval
  intro c
  rcases c with ij | (i | (iba | il))
  · exact (hm 0 ⟨t, t.property.1⟩).sub (hm 0 0)
  · exact (hm 1 ⟨t, t.property.1⟩).sub (hm 1 0)
  · exact measurable_const
  · exact measurable_const

/-- The closed subsystem is constructed with the original nonzero I/II
drivers, D4 and native focus rule. Zero projected value noise is used
only inside this deterministic identification, never as the native model. -/
def closedData (H : ℝ≥0) (w : SubsystemBank) : PhysicalCouplingData H 1 2 Unit Unit where
  horizon_nonneg := H.coe_nonneg
  data := (mind false).drift
  regular := (hsAdmissionOfConstant (admitted false) (constantNoise false)).physical_regular
  rate_nonneg := fun _ ↦ by change (0 : ℝ) ≤ 1; norm_num
  start := start
  driver := subsystemDriver H w
  driver_zero := by
    ext c
    rcases c with ij | (i | (iba | il))
    · apply sub_eq_zero.mpr
      apply congrArg (w 0)
      ext
      rfl
    · apply sub_eq_zero.mpr
      apply congrArg (w 1)
      ext
      rfl
    · rfl
    · rfl
  driver_trace := fun _ _ _ ↦ rfl
  world := {
    read := fun _ _ ↦ 0
    measurable := fun _ _ ↦ measurable_const
    nonnegative := fun _ _ _ _ ↦ le_rfl
    bounded := fun _ _ ↦ ⟨0, le_rfl, fun _ _ ↦ by simp⟩ }
  pause := (mind false).pause
  pause_pos := (admitted false).pause_positive
  guard := (mind false).reads.guards
  score := fun c ↦ (mind false).reads.scores c

theorem closedData_measurable (H : ℝ≥0) :
    Measurable (fun w ↦ (closedData H w).coupledPath) := by
  have hr := physical_response_measurable_horizon (closedData H) (mind false).drift
    (hsAdmissionOfConstant (admitted false) (constantNoise false)).physical_regular
    (fun _ ↦ rfl) H.coe_nonneg measurable_const (subsystemDriver_measurable H)
    measurable_const measurable_const
  exact (physical_coupled_measurable (closedData H) H.coe_nonneg
    (mind false).pause (admitted false).pause_positive
    (mind false).reads.guards (mind false).reads.scores
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) hr).2

end
end MindFormal.CompanionExchange.MeanSupport

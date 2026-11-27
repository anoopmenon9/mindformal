import MindFormal.Example.CompanionExchange.MeanSupportClosedData
import MindFormal.Run.PhysicalGlobalEquations

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.CompanionExchange.MeanSupport
noncomputable section
open Set MeasureTheory GroupsWorld
open scoped NNReal

def subsystemGlobalDriver (w : SubsystemBank) : C(ℝ≥0, State) :=
  ⟨fun t c ↦ match c with
      | .inl _ => w 0 t - w 0 0
      | .inr (.inl _) => w 1 t - w 1 0
      | _ => 0,
    continuous_pi fun c ↦ by
      rcases c with ij | (i | (iba | il)) <;> fun_prop⟩

def closedGlobal (w : SubsystemBank) : PhysicalGlobalData 1 2 Unit Unit where
  data := (mind false).drift
  regular := (hsAdmissionOfConstant (admitted false) (constantNoise false)).physical_regular
  rate_nonneg := fun _ ↦ by change (0 : ℝ) ≤ 1; norm_num
  start := start
  driver := subsystemGlobalDriver w
  driver_zero := by ext c; rcases c with ij | (i | (iba | il)) <;> simp [subsystemGlobalDriver]
  driver_trace := fun _ _ _ ↦ rfl
  read := fun _ _ ↦ 0
  measurable := fun _ _ ↦ measurable_const
  nonnegative := fun _ _ _ _ ↦ le_rfl
  bounded := fun _ _ _ _ ↦ ⟨0, le_rfl, fun _ _ ↦ by simp⟩
  pause := (mind false).pause
  pause_pos := (admitted false).pause_positive
  reads := (mind false).reads

theorem closedGlobal_finite (w : SubsystemBank) (H : ℝ≥0) :
    (closedGlobal w).toFinite H = closedData H w := rfl

theorem closedGlobal_path_measurable : Measurable (fun w ↦ (closedGlobal w).path) := by
  apply ContinuousMap.measurable_iff_eval.mpr
  intro t
  have he (w) := physicalGlobal_path_eq (closedGlobal w) t t le_rfl
  simp only [closedGlobal_finite] at he
  simp_rw [he]
  exact (ContinuousMap.measurable_eval ⟨t, t.coe_nonneg, le_rfl⟩).comp
    (f := fun w ↦ (closedData t w).coupledPath) (closedData_measurable t)

theorem closedGlobal_state_measurable : Measurable (fun w ↦ (closedGlobal w).state) := by
  apply ContinuousMap.measurable_iff_eval.mpr
  intro t
  exact measurable_subtype_coe.comp
    ((ContinuousMap.measurable_eval t.toNNReal).comp (closedGlobal_path_measurable))

end
end MindFormal.CompanionExchange.MeanSupport

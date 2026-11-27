import MindFormal.Run.SupportRecords
import MindFormal.Tools.StoppedNeighbourhood
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false
namespace MindFormal.LeadConfidence
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped NNReal
open ItoFiltration
variable {N n : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ]

/-- The original finite search's optional time is exactly the capped global
native stopping time. In particular a missed answer remains a missed slot. -/
theorem native_cap_eq (G : PhysicalGlobalData N n T Λ) (H : ℝ≥0) (c : Bool) (k : ℕ) :
    ((G.native H c).search k).event.elim (H:ℝ) Prod.fst = (stopTime (G.hitTime c k) H:ℝ) := by
  rw [physicalGlobal_native_event,physicalGlobal_event_eq]
  cases he : G.event c k with
  | none =>
    simp only [PhysicalGlobalData.hitTime,he,censorNativeEvent,Option.elim_none]
    rw [stopTime_of_le le_top]
  | some p =>
    have hp0 := physicalGlobal_event_nonneg G c k p he
    simp only [censorNativeEvent,PhysicalGlobalData.hitTime,he,Option.elim_some]
    by_cases hp : p.1 ≤ H
    · rw [ite_eq_left hp]
      simp only [Option.elim_some,stopTime]
      rw [min_eq_right (WithTop.coe_le_coe.mpr (Real.toNNReal_le_iff_le_coe.mpr hp))]
      exact (Real.coe_toNNReal _ hp0).symm
    · rw [ite_eq_right hp]
      simp only [Option.elim_none,stopTime]
      rw [min_eq_left (WithTop.coe_le_coe.mpr (show H ≤ p.1.toNNReal from by
        change (H:ℝ) ≤ (p.1.toNNReal:ℝ)
        rw [Real.coe_toNNReal _ hp0]
        exact (not_le.mp hp).le))]
      rfl

/-- A present finite event identifies the unique original global event. -/
theorem global_event_of_native (G : PhysicalGlobalData N n T Λ) (H : ℝ≥0)
    (c : Bool) (k : ℕ) (p : ℝ × Fin N)
    (he : ((G.native H c).search k).event=some p) : G.event c k=some p := by
  rw [physicalGlobal_native_event,physicalGlobal_event_eq] at he
  cases hg : G.event c k with
  | none => simp [hg,censorNativeEvent] at he
  | some q =>
    rw [hg] at he
    dsimp [censorNativeEvent] at he
    split_ifs at he
    exact he

/-- The original first output's stopping property is inherited from the
constructed own run, not supplied as an eligibility premise. -/
theorem first_native_stopping {Ω J : Type*} [MeasurableSpace Ω] [Fintype J]
    (E : StateExperiment Ω N n T Λ J) :
    IsStoppingTime E.ground.filtration (fun ω ↦ (E.supportHistory ω).hitTime false 0) :=
  (physicalBrownian_adapted_stopping E.own.data.toPhysicalNoiseData).2.2.2.2 false 0

end
end MindFormal.LeadConfidence

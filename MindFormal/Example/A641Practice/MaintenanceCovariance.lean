import MindFormal.Example.A641Practice.MaintenanceReference

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A641Practice.Maintenance
noncomputable section
open Set MeasureTheory
open scoped NNReal BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

variable {Ω : Type*} [MeasurableSpace Ω] (B : EquationGround Ω Coord)
  (hB : CompletedEquationGround B) {ε : ℝ} (hε : 0<ε)

theorem unpaid_input_range (positive : Bool) {z : Ω}
    (hz : (experiment B hB ε hε false positive).own.data.toPhysicalNoiseData.Good z) :
    ∃ h : FiniteActionHistory (Fin 3),
      ((experiment B hB ε hε false positive).supportHistory z).input 0=returned false positive h := by
  unfold PhysicalGlobalData.input
  rw [max_self,Real.toNNReal_zero]
  change ∃ h,(if (experiment B hB ε hε false positive).own.data.toPhysicalNoiseData.Good z
    then returned false positive _ else 0)=returned false positive h
  simp only [hz,ite_true]
  exact ⟨_,rfl⟩

theorem initial_presence_difference (positive : Bool) (z : Ω) :
    let G := (experiment B hB ε hε false positive).supportHistory z
    actualPresence G 1 0-actualPresence G 2 0=if positive then (1/5:ℝ) else -1/5 := by
  dsimp only
  unfold actualPresence
  have hd : ((experiment B hB ε hε false positive).supportHistory z).data=drift := rfl
  rw [hd,actual_initial B hB ε hε false positive z]
  cases positive <;> norm_num [drift,mind,
    A595Carried.Source.withOutput,A595Carried.Source.withAttention,A595Carried.Source.withGain,
    A595Carried.Source.withDrive,data,A595Carried.Nonidentification.data,RationalMind.toInstance,
    EquationInstance.drift,canonicalPresenceData,initial,mindTrace]

theorem initial_forcing (positive : Bool) {z : Ω}
    (hz : (experiment B hB ε hε false positive).own.data.toPhysicalNoiseData.Good z) :
    let G := (experiment B hB ε hε false positive).supportHistory z
    contrastForcing G 0 1 2 0=if positive then (221/5750:ℝ) else -3263/115000 := by
  obtain ⟨h,hh⟩ := unpaid_input_range B hB hε positive hz
  have hf := actual_focus B hB ε hε false positive z (show (0:ℝ)∈Icc 0 (horizon:ℝ) from ⟨le_rfl,horizon.coe_nonneg⟩)
  dsimp only
  unfold contrastForcing actualGain actualError actualPresence PhysicalGlobalData.x
  have hd : ((experiment B hB ε hε false positive).supportHistory z).data=drift := rfl
  rw [hd,actual_initial B hB ε hε false positive z,hh,hf]
  cases positive <;> unfold returned <;> split_ifs <;>
    norm_num [drift,mind,
      A595Carried.Source.withOutput,A595Carried.Source.withAttention,A595Carried.Source.withGain,
      A595Carried.Source.withDrive,data,A595Carried.Nonidentification.data,RationalMind.toInstance,
      EquationInstance.drift,canonicalPresenceData,initial,mindTrace,mindValue,mindActivity,mindRelation,
      assembledResidual,assembledPresenceRate,after,before,focus,heldMode,Fin.sum_univ_succ,
      A595Carried.Source.drive,Saturation.magnitude,PageFamily.gain,Saturation.ratio,delivery_eq] at *

/-- A uniform occupation over two complete native entering preparations.
The sender difference averages to zero; the full forcing does not. This is
an occupation counterexample, with no invariant-law existence assertion. -/
theorem native_zero_mean_nonzero_forcing (z : Ω)
    (htrue : (experiment B hB ε hε false true).own.data.toPhysicalNoiseData.Good z)
    (hfalse : (experiment B hB ε hε false false).own.data.toPhysicalNoiseData.Good z) :
    let G := fun positive ↦ (experiment B hB ε hε false positive).supportHistory z
    ((actualPresence (G true) 1 0-actualPresence (G true) 2 0)+
      (actualPresence (G false) 1 0-actualPresence (G false) 2 0))/2=0 ∧
    0 < (contrastForcing (G true) 0 1 2 0+contrastForcing (G false) 0 1 2 0)/2 := by
  dsimp only
  rw [initial_presence_difference B hB hε true z,initial_presence_difference B hB hε false z,
    initial_forcing B hB hε true htrue,initial_forcing B hB hε false hfalse]
  norm_num

end
end MindFormal.A641Practice.Maintenance

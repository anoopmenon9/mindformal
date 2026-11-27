import MindFormal.Example.CompanionExchange.MeanSupportIII

set_option linter.style.header false

namespace MindFormal.CompanionExchange.MeanSupport
noncomputable section
open Set

/-- C2 is coordinatewise nonzero innovation, so it permits the shared
column as well as the independent diagonal loading. -/
theorem value_C2 (singular : Bool) (z : InstanceArguments 1 2 Unit Unit) (d : Fin 2) :
    ∃ j, (mind singular).amplitude z (valueIndex d) j ≠ 0 := by
  refine ⟨valueIndex (if singular then 0 else d), ?_⟩
  rw [value_loading]
  norm_num

def learningState : State :=
  Sum.elim (fun _ ↦ 0) (Sum.elim (fun _ ↦ 1) (Sum.elim (fun _ ↦ 1) (fun _ ↦ 1)))

theorem learningState_physical : PhysicalMindState learningState :=
  ⟨fun _ ↦ zero_le_one, fun _ _ ↦ zero_le_one⟩

theorem writer_nonzero (singular : Bool) :
    assembledDrift (mind singular).drift 0 0 learningState (valueIndex 0) ≠ 0 := by
  rw [value_drift singular 0 learningState learningState_physical]
  norm_num [learningState, mindActivity, mindTrace, valueIndex]

end
end MindFormal.CompanionExchange.MeanSupport

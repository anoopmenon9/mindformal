import MindFormal.Chapters.Ch15.MarketResponseCalculus.Pool
import MindFormal.Example.ValueWitnesses.NeutralMind
set_option linter.style.header false

/-! A strict matched-state possibility in an already admitted noisy mind.
This finite-source existence example restricts none of the universal partials. -/
namespace MindFormal.MarketResponseCalculus
noncomputable section
open scoped BigOperators

def strictMind := ValueWitnesses.NeutralFocus.mind 1
def strictBefore : MindState (Fin 2) 1 Unit Unit := fun _ ↦ 0
def strictAfter : MindState (Fin 2) 1 Unit Unit :=
  withBank strictBefore 0 (fun _ _ ↦ 1)

theorem strict_magnitude_witness :
    InstanceAdmission strictMind ∧ PhysicalMindState strictBefore ∧
      PhysicalMindState strictAfter ∧
      (∀ b a, |mindValue strictBefore 0 b a| ≤ |mindValue strictAfter 0 b a|) ∧
      (∃ b a, |mindValue strictBefore 0 b a| < |mindValue strictAfter 0 b a|) ∧
      strictMind.drive 100 0 (mindValue strictBefore 0) <
        strictMind.drive 100 0 (mindValue strictAfter 0) ∧
      pool strictMind.activity.σ
        (assembledInputs strictMind.drift (fun _ ↦ 100) (fun _ ↦ 0) strictBefore) <
      pool strictMind.activity.σ
        (assembledInputs strictMind.drift (fun _ ↦ 100) (fun _ ↦ 0) strictAfter) := by
  refine ⟨ValueWitnesses.NeutralFocus.admitted (by norm_num), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨fun _ ↦ le_rfl, fun _ _ ↦ le_rfl⟩
  · exact ⟨fun _ ↦ le_rfl, fun _ _ ↦ le_rfl⟩
  · intro b a
    change |mindValue strictBefore 0 b a| ≤
      |mindValue (withBank strictBefore 0 (fun _ _ ↦ 1)) 0 b a|
    rw [(bank_projections strictBefore 0 (fun _ _ ↦ 1)).2.2.2.1]
    norm_num [strictBefore, mindValue]
  · refine ⟨0, (), ?_⟩
    change |mindValue strictBefore 0 0 ()| <
      |mindValue (withBank strictBefore 0 (fun _ _ ↦ 1)) 0 0 ()|
    rw [(bank_projections strictBefore 0 (fun _ _ ↦ 1)).2.2.2.1]
    norm_num [strictBefore, mindValue]
  · change ValueWitnesses.NeutralFocus.drive 100 0 (fun _ _ ↦ 0) <
      ValueWitnesses.NeutralFocus.drive 100 0
        (mindValue (withBank strictBefore 0 (fun _ _ ↦ 1)) 0)
    rw [(bank_projections strictBefore 0 (fun _ _ ↦ 1)).2.2.2.1]
    norm_num [ValueWitnesses.NeutralFocus.drive, Saturation.magnitude, Saturation.ratio]
  · have hb : assembledInputs strictMind.drift (fun _ ↦ 100) (fun _ ↦ 0) strictBefore =
        fun _ ↦ (100 : ℝ) := by
      funext j
      fin_cases j <;>
        norm_num [assembledInputs, rawInput, strictMind, strictBefore,
          ValueWitnesses.NeutralFocus.mind, RationalMind.toInstance, positivePartTransform,
          oneContentDriftData, EquationInstance.drift, driveVector, mindValue, mindActivity,
          mindTrace, mindRelation, ValueWitnesses.NeutralFocus.drive, Saturation.magnitude,
          Saturation.ratio, ValueWitnesses.NeutralFocus.data]
    have ha : assembledInputs strictMind.drift (fun _ ↦ 100) (fun _ ↦ 0) strictAfter =
        fun j ↦ if j = 0 then (201 / 2 : ℝ) else 100 := by
      funext j
      fin_cases j <;>
        norm_num [assembledInputs, rawInput, strictMind, strictBefore, strictAfter, withBank,
          ValueWitnesses.NeutralFocus.mind, RationalMind.toInstance, positivePartTransform,
          oneContentDriftData, EquationInstance.drift, driveVector, mindValue, mindActivity,
          mindTrace, mindRelation, ValueWitnesses.NeutralFocus.drive, Saturation.magnitude,
          Saturation.ratio, ValueWitnesses.NeutralFocus.data]
    rw [hb, ha]
    norm_num [pool, Fin.sum_univ_two]

end
end MindFormal.MarketResponseCalculus

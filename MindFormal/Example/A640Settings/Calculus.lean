import MindFormal.Example.A640Settings.ModeReference
import MindFormal.Run.A640Settings.ReferenceCalculus

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A640Settings.Native
noncomputable section
open Set
open scoped NNReal

def enteringVelocity (mode : Fin 3) (high : Bool) (a : ℝ) (ha : 0≤a) : State :=
  assembledDrift (reference mode high a ha).data (after mode) (focus mode) (initial mode).val

def extended (mode : Fin 3) (high : Bool) (a : ℝ) (ha : 0≤a) (ha1 : a≤1/4) : ℝ → State :=
  tangentExtension ((modeReference mode high a ha ha1).path.IccExtend
    shortHorizon.coe_nonneg) (enteringVelocity mode high a ha)

theorem mode_reference_initial (mode : Fin 3) (high : Bool) (a : ℝ) (ha : 0≤a) (ha1 : a≤1/4) :
    (modeReference mode high a ha ha1).path.IccExtend shortHorizon.coe_nonneg 0=(initial mode).val := by
  rw [mode_reference_state mode high a ha ha1 0 (by exact ⟨le_rfl,shortHorizon.coe_nonneg⟩)]
  exact reference_initial mode high a ha

theorem extended_initial (mode : Fin 3) (high : Bool) (a : ℝ) (ha : 0≤a) (ha1 : a≤1/4) :
    extended mode high a ha ha1 0=(initial mode).val := by
  rw [extended,tangentExtension_nonnegative _ _ le_rfl,mode_reference_initial]

/-- The entering derivative is obtained from the complete native solver,
including the strict-past return and the actual first focus. -/
theorem extended_derivative (mode : Fin 3) (high : Bool) (a : ℝ) (ha : 0≤a) (ha1 : a≤1/4) :
    HasDerivAt (extended mode high a ha ha1) (enteringVelocity mode high a ha) 0 := by
  apply tangentExtension_hasDerivAt
  have hh := learningReference_hasDerivWithinAt (reference mode high a ha).regular
    (modeReference mode high a ha ha1) (a:=0) (b:=shortHorizon) (t:=0) le_rfl le_rfl
    (by
      constructor
      · rfl
      · change (0:ℝ)<1/2
        norm_num)
    (show ContinuousOn (modeReference mode high a ha ha1).input (Ico 0 shortHorizon)
      from continuousOn_const)
    (show ContinuousOn (modeReference mode high a ha ha1).mode (Ico 0 shortHorizon)
      from continuousOn_const)
  change HasDerivWithinAt ((modeReference mode high a ha ha1).path.IccExtend shortHorizon.coe_nonneg)
    (assembledDrift (reference mode high a ha).data (after mode) (focus mode)
      ((modeReference mode high a ha ha1).path.IccExtend shortHorizon.coe_nonneg 0)) (Ici 0) 0 at hh
  rw [mode_reference_initial] at hh
  exact hh

theorem extended_eq_native (mode : Fin 3) (high : Bool) (a : ℝ) (ha : 0≤a) (ha1 : a≤1/4)
    {t : ℝ} (ht : t∈Icc (0:ℝ) shortHorizon) :
    extended mode high a ha ha1 t=(reference mode high a ha).state t := by
  rw [extended,tangentExtension_nonnegative _ _ ht.1,mode_reference_state _ _ _ _ _ t ht]

theorem native_derivative_interior (mode : Fin 3) (high : Bool) (a : ℝ) (ha : 0≤a) (ha1 : a≤1/4)
    {t : ℝ} (ht : t∈Ioo (0:ℝ) shortHorizon) :
    HasDerivAt ((modeReference mode high a ha ha1).path.IccExtend shortHorizon.coe_nonneg)
      (assembledDrift (reference mode high a ha).data (after mode) (focus mode)
        ((modeReference mode high a ha ha1).path.IccExtend shortHorizon.coe_nonneg t)) t :=
  reference_hasDerivAt_interior (reference mode high a ha).regular
    (modeReference mode high a ha ha1) continuousOn_const continuousOn_const ht

end
end MindFormal.A640Settings.Native

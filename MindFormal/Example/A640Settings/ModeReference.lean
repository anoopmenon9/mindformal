import MindFormal.Example.A640Settings.InitialEvents
import MindFormal.Run.A640Settings.ModeReference

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.A640Settings.Native
noncomputable section
open Set
open scoped NNReal

def shortHorizon : ℝ≥0 := ⟨1/2,by norm_num⟩

/-- A full smooth-mode reference with its mode and returned input proved
from the two actual initial races. All coordinates are carried from the
native solver; none is replaced by an assigned reference trajectory. -/
def modeReference (mode : Fin 3) (high : Bool) (a : ℝ) (ha : 0≤a) (ha1 : a≤1/4) :
    LearningReference (reference mode high a ha).data shortHorizon := by
  let G := reference mode high a ha
  let R := ResponsivePerturbation.reference G rfl shortHorizon
  apply constantModeReference R (after mode) (focus mode)
  · intro i
    fin_cases mode <;> fin_cases i <;> norm_num [after]
  · intro i
    simp only [focus,heldMode]
    split_ifs <;> simp
  · intro t ht
    rw [(ResponsivePerturbation.reference_input_mode G rfl shortHorizon t ⟨ht.1.le,ht.2⟩).1]
    exact reference_return mode high a ha ha1 shortHorizon ht
      (ht.2.trans (by change (1/2:ℝ)≤1; norm_num))
  · intro t ht
    rw [(ResponsivePerturbation.reference_input_mode G rfl shortHorizon t ⟨ht.1.le,ht.2⟩).2]
    exact pulse_eq G mode high a ha1 (reference_initial mode high a ha) rfl
      (reference_pause mode high a ha true) shortHorizon ⟨ht.1.le,ht.2⟩
      (lt_of_le_of_lt ht.2 (by change (1/2:ℝ)<1; norm_num))

theorem mode_reference_state (mode : Fin 3) (high : Bool) (a : ℝ) (ha : 0≤a) (ha1 : a≤1/4)
    (t : ℝ) (ht : t∈Icc (0:ℝ) shortHorizon) :
    (modeReference mode high a ha ha1).path.IccExtend shortHorizon.coe_nonneg t=
      (reference mode high a ha).state t :=
  ResponsivePerturbation.reference_state _ rfl shortHorizon t ht

end
end MindFormal.A640Settings.Native

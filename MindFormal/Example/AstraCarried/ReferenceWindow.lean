import MindFormal.Example.AstraCarried.Reference
import MindFormal.Example.AstraCarried.NativeContinuation

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.AstraCarried
noncomputable section
open Set MeasureTheory
open scoped NNReal
variable {N : ℕ}

def Calendar.shift (C : Calendar N) (c : ℝ) : Calendar N where
  input := fun t ↦ C.input (c + t)
  measurable := C.measurable.comp (measurable_const.add measurable_id)
  bound := C.bound
  bounded := fun t ↦ C.bounded (c + t)
  nonnegative := fun t i ↦ C.nonnegative (c + t) i

def referencePath (C : Calendar N) (P : Parameters)
    (z : PhysicalState N 1 Unit Unit) (H : ℝ≥0) :
    C(HorizonTime (H : ℝ), MindState (Fin N) 1 Unit Unit) :=
  let D := (C.reference P z).toFinite H
  D.response D.coupledHistory

theorem referencePath_eval (C : Calendar N) (P : Parameters)
    (z : PhysicalState N 1 Unit Unit) (H : ℝ≥0) (t : HorizonTime (H : ℝ)) :
    referencePath C P z H t = (C.reference P z).state t := by
  rw [physicalGlobal_state_eq (C.reference P z) H t t.2]
  exact (Set.IccExtend_val H.coe_nonneg _ t).symm

theorem referencePath_solution (C : Calendar N) (P : Parameters)
    (z : PhysicalState N 1 Unit Unit) (H : ℝ≥0) :
    PhysicalFixedSolution H.coe_nonneg (gainComparison (coefficients N P 1) 0)
      C.input (fun _ ↦ 0) z.val 0 (referencePath C P z H) := by
  let R := C.reference P z
  let D := R.toFinite H
  have h := physical_response_spec D D.coupledHistory
  have h' := fixed_solution_congr_on h
    (fun t ht ↦ (physicalGlobal_input_eq R H t ht).symm.trans
      (reference_input C P z ht.1))
    (fun t ht ↦ (funext (physicalGlobal_pulse_eq R H t ht)).symm.trans
      (reference_focus C P z t))
  have hd : D.driver = 0 := by ext t j; rfl
  rw [hd] at h'
  exact h'

end
end MindFormal.AstraCarried

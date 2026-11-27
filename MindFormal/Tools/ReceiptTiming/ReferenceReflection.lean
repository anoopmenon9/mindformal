import MindFormal.Tools.PathwiseContinuation
import Mathlib.MeasureTheory.SpecificCodomains.Pi

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.ReceiptTiming
noncomputable section
open Set MeasureTheory

theorem intervalIntegrable_coordinates {I : Type*} [Fintype I]
    {f : ℝ → I → ℝ} {a b : ℝ}
    (hf : ∀ i,IntervalIntegrable (fun t ↦ f t i) volume a b) :
    IntervalIntegrable f volume a b :=
  ⟨Integrable.of_eval (fun i ↦ (hf i).1),Integrable.of_eval (fun i ↦ (hf i).2)⟩

theorem productReflection_of_nonnegative {H : ℝ} {I : Type*}
    (reflect : I → Bool) (y : C(HorizonTime H,I → ℝ))
    (hy : ∀ t i,reflect i=true → 0 ≤ y t i) : productReflection reflect y=y := by
  ext t i
  cases hi : reflect i
  · exact (productReflection_coordinates reflect y t i).2 hi
  · have hz : floorRegulator (pathCoordinate y i) t=0 := by
      apply le_antisymm
      · apply floorRegulator_le _ _ le_rfl
        intro s _
        exact neg_nonpos.mpr (hy s i hi)
      · exact (floorReflection_nonnegative _ t).1
    change (if reflect i=true then floorReflection (pathCoordinate y i)
      else pathCoordinate y i) t=y t i
    rw [ite_eq_left hi]
    change y t i+floorRegulator (pathCoordinate y i) t=y t i
    rw [hz,add_zero]

/-- An ordinary integral reference in the physical orthant already solves
the reflected equation; no corridor or regulator is supplied. -/
theorem integral_reference_reflected {H : ℝ} {I : Type*} [Fintype I]
    (hH : 0 ≤ H) (reflect : I → Bool) (f : ℝ → I → ℝ)
    (hf : IntervalIntegrable f volume 0 H) (start : I → ℝ)
    (y : C(HorizonTime H,I → ℝ))
    (he : ∀ t,y t=start+∫ s in (0:ℝ)..t,f s)
    (hy : ∀ t i,reflect i=true → 0 ≤ y t i) :
    reflectedForcing hH reflect f hf start 0=y := by
  have hi : forcingInput hH f hf start 0=y := by
    ext t i
    change (start+(∫ s in (0:ℝ)..t,f s)+0) i=y t i
    rw [add_zero,he t]
  rw [reflectedForcing,hi]
  exact productReflection_of_nonnegative reflect y hy

end
end MindFormal.ReceiptTiming

import MindFormal.Example.ReceptionExtension.World

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.ReceptionExtension
noncomputable section
open Set
attribute [local instance] Classical.propDecidable Classical.decEq

/-- The two certified acts, supplied to the existing strict-past world. -/
def secondHistory (h : ℝ) (i : Fin 2) : FiniteActionHistory (Fin 2) :=
  ⟨fun k ↦ if k=0 then (0,Sum.inl 0) else if k=1 then (2*h,Sum.inl i)
    else emptyActionSlot _,⟨2,fun k hk ↦ by
      simp [show k≠0 by omega,show k≠1 by omega]⟩⟩

theorem second_last (h : ℝ) (i : Fin 2) : lastOne (secondHistory h i) ↔ i=1 := by
  constructor
  · rintro ⟨k,hk,-⟩
    by_cases hk0 : k=0
    · simp [secondHistory,hk0] at hk
    · by_cases hk1 : k=1
      · simpa [secondHistory,hk0,hk1] using hk
      · simp [secondHistory,hk0,hk1,emptyActionSlot] at hk
  · rintro rfl
    refine ⟨1,by simp [secondHistory],?_⟩
    intro l hl
    simp [secondHistory,show l≠0 by omega,show l≠1 by omega,emptyActionSlot]

theorem second_recent (h : ℝ) (hh : 0 < h) (i : Fin 2) :
    recent h (3*h) (secondHistory h i) := by
  refine ⟨1,i,by simp [secondHistory],?_⟩
  simp only [secondHistory,Subtype.coe_mk,ite_false,ite_true,show (1:ℕ)≠0 by decide]
  linarith

/-- The source's two different second acts give different subsequent
received primary input: the label-one return is exactly 1/20. This is the
same world function used in the native comparison, with no external reset. -/
theorem second_return_difference (h : ℝ) (hh : 0 < h) :
    returnedInput h (3*h) (secondHistory h 1) 1-
      returnedInput h (3*h) (secondHistory h 0) 1=1/20 := by
  have htime : ¬3*h < h := by linarith
  norm_num [returnedInput,second_recent h hh,second_last,htime]

end
end MindFormal.ReceptionExtension

import MindFormal.Example.RetellingSeparation.Symmetric.Preparation
import MindFormal.Example.RetellingSeparation.Symmetric.StableInput
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.RetellingSeparation.Symmetric
noncomputable section
open Set RetainedClock
open scoped NNReal
attribute [local instance] Classical.decEq Classical.propDecidable

def delayInput (use : Use) (high : Bool) (t : ℝ) (i : Contents) : ℝ :=
  (if i=event then 20 else 0)+
  (if i=primary then (level high+t/100)/10^6 else 0)+ordinaryInput use t i

theorem inputRead_before_delay (use : Use) (sourceQuery high : Bool)
    (t : ℝ) (h : FiniteActionHistory Contents)
    (ht : 0 ≤ t ∧ t < delay ∧ (t = 0 ∨ nextIndex h ≠ 0)) :
    inputRead use sourceQuery high t h=delayInput use high t := by
  funext i
  have hD : delay < (horizon:ℝ) := by norm_num [delay,questionLength,epsilon,horizon]
  have h1 : ¬ 200-questionLength ≤ t := by
    have : delay=100-questionLength := rfl
    linarith [ht.2.1]
  have h2 : ¬ 300-questionLength ≤ t := by
    have : delay=100-questionLength := rfl
    linarith [ht.2.1]
  have hout : 0 ≤ t ∧ t ≤ horizon ∧ (t=0 ∨ nextIndex h ≠ 0) :=
    ⟨ht.1,(ht.2.1.trans hD).le,ht.2.2⟩
  simp only [inputRead,hout,ite_true,not_le.mpr ht.2.1,h1,h2,false_and,ite_false,
    add_zero,delayInput,ht.2.1,true_and]

variable {Ω : Type*} [MeasurableSpace Ω]
variable (s : ℝ) (hs : 0 < s) (G : EquationGround Ω Sources)
  (hG : CompletedEquationGround G) (use : Use) (sourceQuery high : Bool) (ω : Ω)
local notation "ℰ" => experiment s hs G hG use sourceQuery high preparation
local notation "ℛ" => StateExperiment.supportHistory ℰ ω

theorem actual_delay_input (hω : (ℰ).own.data.toPhysicalNoiseData.Good ω)
    (t : ℝ) (ht : t ∈ Ico (0 : ℝ) delay) :
    (ℛ).input t=delayInput use high t := by
  have hstarted : t=0 ∨ nextIndex
      (actionPast t (((ℛ).toFinite t.toNNReal).coupledHistory false).val) ≠ 0 := by
    by_cases hz : t=0
    · exact Or.inl hz
    · exact Or.inr (past_started s hs G hG use sourceQuery high ω t
        (lt_of_le_of_ne ht.1 (Ne.symm hz)))
  have hread (h : FiniteActionHistory Contents) :
      (ℛ).read t h=inputRead use sourceQuery high t h := by
    change (if (ℰ).own.data.toPhysicalNoiseData.Good ω then
      inputRead use sourceQuery high t h else 0)=_
    rw [ite_eq_left hω]
  unfold PhysicalGlobalData.input
  rw [max_eq_left ht.1,hread]
  exact inputRead_before_delay use sourceQuery high t _ ⟨ht.1,ht.2,hstarted⟩

end
end MindFormal.RetellingSeparation.Symmetric

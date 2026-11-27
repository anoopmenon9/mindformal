import MindFormal.Example.RetellingSeparation.Symmetric.Preparation
import MindFormal.Example.RetellingSeparation.Symmetric.InitialClocks
import MindFormal.Run.ResidualClockIdentity
set_option linter.style.header false

/-! The initial native acknowledgement enables the continuing input.
No later winner or answer is used in this identification. -/
namespace MindFormal.RetellingSeparation.Symmetric
noncomputable section
open Set RetainedClock
open scoped NNReal
attribute [local instance] Classical.decEq Classical.propDecidable

theorem inputRead_primary (use : Use) (sourceQuery high : Bool)
    (t : ℝ) (h : FiniteActionHistory Contents)
    (ht : 0 ≤ t ∧ t ≤ horizon ∧ (t = 0 ∨ nextIndex h ≠ 0)) :
    inputRead use sourceQuery high t h primary = (level high+t/100)/10^6 := by
  cases use <;> cases sourceQuery <;>
    simp [inputRead,ht,ordinaryInput,questionCue,primary,event,original,
      replacement,cue,source,promptOne,promptTwo]

theorem inputRead_event (use : Use) (sourceQuery high : Bool)
    (t : ℝ) (h : FiniteActionHistory Contents)
    (ht : 0 ≤ t ∧ t ≤ horizon ∧ (t = 0 ∨ nextIndex h ≠ 0)) :
    inputRead use sourceQuery high t h event = 20 := by
  cases use <;> cases sourceQuery <;>
    simp [inputRead,ht,ordinaryInput,questionCue,primary,event,original,
      replacement,cue,source,promptOne,promptTwo]

variable {Ω : Type*} [MeasurableSpace Ω]
variable (s : ℝ) (hs : 0 < s) (G : EquationGround Ω Sources)
  (hG : CompletedEquationGround G) (use : Use) (sourceQuery high : Bool) (ω : Ω)

local notation "ℰ" => experiment s hs G hG use sourceQuery high preparation
local notation "ℛ" => StateExperiment.supportHistory ℰ ω

theorem past_started (t : ℝ) (ht : 0 < t) :
    nextIndex (actionPast t (((ℛ).toFinite t.toNNReal).coupledHistory false).val) ≠ 0 := by
  have he := (initial_clocks s hs G hG use sourceQuery high ω
    (t.toNNReal:ℝ) t.toNNReal.coe_nonneg).2
  have hr := ((ℰ).support_record_event_iff t.toNNReal false 0 ω 0 acknowledgement).mpr he
  change ((((ℛ).toFinite t.toNNReal).coupledHistory false).val.val 0) =
    (0,Sum.inl acknowledgement) at hr
  let h := actionPast t (((ℛ).toFinite t.toNNReal).coupledHistory false).val
  have hp : h.val 0 = (0,Sum.inl acknowledgement) := by
    simp only [h,actionPast,hr,ht,ite_true]
  intro hn
  have hn0 := nextIndex_empty h
  rw [hn,hp] at hn0
  contradiction

theorem ongoing_input
    (hω : (ℰ).own.data.toPhysicalNoiseData.Good ω)
    (t : ℝ) (ht : t ∈ Icc (0 : ℝ) horizon) :
    (ℛ).input t event = 20 ∧
      (ℛ).input t primary = (level high+t/100)/10^6 := by
  have ha : t=0 ∨ nextIndex
      (actionPast t (((ℛ).toFinite t.toNNReal).coupledHistory false).val) ≠ 0 := by
    by_cases hz : t=0
    · exact Or.inl hz
    · exact Or.inr (past_started s hs G hG use sourceQuery high ω t
        (lt_of_le_of_ne ht.1 (Ne.symm hz)))
  have hread (h : FiniteActionHistory Contents) :
      (ℛ).read t h = inputRead use sourceQuery high t h := by
    change (if (ℰ).own.data.toPhysicalNoiseData.Good ω then
      inputRead use sourceQuery high t h else 0) = _
    rw [ite_eq_left hω]
  unfold PhysicalGlobalData.input
  rw [max_eq_left ht.1,hread]
  exact ⟨inputRead_event use sourceQuery high t _ ⟨ht.1,ht.2,ha⟩,
    inputRead_primary use sourceQuery high t _ ⟨ht.1,ht.2,ha⟩⟩

end
end MindFormal.RetellingSeparation.Symmetric

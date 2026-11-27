import MindFormal.Example.InspectionTiming.OutsideData
import MindFormal.Chapters.Ch03.InspectionTiming.Native

set_option linter.style.header false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false

/-! Sequential presentation and sequential focus do not close the other
output gates. These are the original native finite events, not assigned acts. -/
namespace MindFormal.InspectionTiming.Outside
noncomputable section
open Set MeasureTheory
open scoped NNReal

variable {Ω : Type*} [MeasurableSpace Ω]
variable (B : EquationGround Ω Coord) (hB : CompletedEquationGround B)
  (attention outside : Bool) (ω : Ω)
local notation "E" => experiment B hB attention outside
local notation "G" => StateExperiment.supportHistory (experiment B hB attention outside) ω

theorem initial_guard (c : Bool) (i : Fin 4) :
    (G).reads.guards c ((G).realPath 0) i =
      if c then initialActivity attention outside i-3/100
      else if i.val<3 then initialActivity attention outside i+initialValue attention outside i-2/5
      else -1 := by
  have hreads : (G).reads=mind.reads := rfl
  have hstart : ((G).realPath 0)=start attention outside :=
    Subtype.ext (physicalGlobal_state_zero G)
  rw [hreads,hstart]
  cases c
  · rw [InspectionTiming.guard_action,(InspectionTiming.reads (physicalReadState i (start
    attention outside))).2]
    change (if i.val<3 then initialActivity attention outside i+initialValue attention outside
      i-0-2/5 else -1)=_
    simp
  · exact InspectionTiming.guard_focus _ _

theorem initial_score (c : Bool) (i : Fin 4) :
    (G).reads.scores c ((G).realPath 0) i =
      if c then initialActivity attention outside i
      else initialActivity attention outside i+initialValue attention outside i := by
  have hreads : (G).reads=mind.reads := rfl
  have hstart : ((G).realPath 0)=start attention outside :=
    Subtype.ext (physicalGlobal_state_zero G)
  rw [hreads,hstart]
  cases c
  · change mind.reads.output (physicalReadState i (start attention outside))=_
    rw [(reads (physicalReadState i (start attention outside))).2]
    change initialActivity attention outside i+initialValue attention outside i-0=_
    simp
  · exact (reads (physicalReadState i (start attention outside))).1

theorem native_pair :
    (((G).native (1/5) true).search 0).event=some (0,focusLabel attention) ∧
      (((G).native (1/5) false).search 0).event=some (0,actLabel attention outside) := by
  constructor
  · let S := (G).native (1/5) true
    have h := (native_release_iff (S.search 0) (by rw [S.initial_release]; norm_num)
      (focusLabel attention)).mpr ⟨?_,?_,?_⟩
    · simpa only [S.initial_release] using h
    · rw [S.initial_release,initial_guard]
      cases attention <;> cases outside <;> norm_num [focusLabel,initialActivity]
    · intro j _
      rw [S.initial_release,initial_score,initial_score]
      cases attention <;> cases outside <;> fin_cases j <;> norm_num [focusLabel,initialActivity]
    · intro j _ he
      rw [S.initial_release,initial_score,initial_score] at he
      cases attention <;> cases outside <;> fin_cases j <;>
        norm_num [focusLabel,initialActivity] at *
  · let S := (G).native (1/5) false
    have h := (native_release_iff (S.search 0) (by rw [S.initial_release]; norm_num)
      (actLabel attention outside)).mpr ⟨?_,?_,?_⟩
    · simpa only [S.initial_release] using h
    · rw [S.initial_release,initial_guard]
      cases attention <;> cases outside <;> norm_num [actLabel,initialActivity,initialValue,utility]
    · intro j hj
      rw [S.initial_release,initial_guard] at hj
      rw [S.initial_release,initial_score,initial_score]
      cases attention <;> cases outside <;> fin_cases j <;>
        norm_num [actLabel,initialActivity,initialValue,utility] at *
    · intro j hj he
      rw [S.initial_release,initial_guard] at hj
      rw [S.initial_release,initial_score,initial_score] at he
      cases attention <;> cases outside <;> fin_cases j <;>
        norm_num [actLabel,initialActivity,initialValue,utility] at *

/-- Both counterpairs select an unpresented, unattended output, with a
finite native focus as well as a finite native act. -/
theorem outside_is_unconsidered (attention : Bool) :
    presentation true 0 (actLabel attention true)=0 ∧
      actLabel attention true≠0 ∧ actLabel attention true≠focusLabel attention := by
  cases attention <;> norm_num [presentation,onset,actLabel,focusLabel]

theorem input_from_record (hω : (E).own.data.toPhysicalNoiseData.Good ω)
    (H : ℝ≥0) (t : ℝ) (ht : t∈Icc 0 (H:ℝ)) :
    (G).input t=received true (t,actionPast t (((G).toFinite H).coupledHistory false).val) := by
  classical
  rw [physicalGlobal_input_eq G H t ht]
  unfold PhysicalWorld.input
  rw [max_eq_left ht.1]
  change (if (E).own.data.toPhysicalNoiseData.Good ω then _ else 0)=_
  rw [ite_eq_left hω]
  rfl

theorem returned_input (hω : (E).own.data.toPhysicalNoiseData.Good ω)
    {t : ℝ} (ht : t∈Ioc 0 (1/5)) :
    (G).input t=returnVector (.inl (actLabel attention outside)) := by
  rw [input_from_record B hB attention outside ω hω (1/5) t
    (by norm_num; exact ⟨ht.1.le,ht.2⟩)]
  have hh := (E).support_record_eq (1/5) false 0 ω
  have he := (native_pair B hB attention outside ω).2
  have hH : ((1/5:ℝ≥0):ℝ)=(1/5:ℝ) := by norm_num
  rw [hH,he] at hh
  change (((G).toFinite (1/5)).coupledHistory false).val.val 0=(0,Sum.inl (actLabel attention
    outside)) at hh
  simp [received,actionPast,hh,ht.1]

/-- Primitive Brownian ground only: the retained output's native answer
is certain on this admitted initial-score branch. Return compatibility is
proved on the original almost-sure physical histories. -/
theorem counterpair (B : EquationGround Ω Coord) (hB : CompletedEquationGround B)
    (attention : Bool) :
    ∀ outside : Bool,
      (∀ ω, ((((experiment B hB attention outside).supportHistory ω).native (1/5) true).search
        0).event=
        some (0,focusLabel attention) ∧
        ((((experiment B hB attention outside).supportHistory ω).native (1/5) false).search
          0).event=
          some (0,actLabel attention outside)) ∧
      (∀ᵐ ω ∂B.μ, ∀ t∈Ioc (0:ℝ) (1/5),
        ((experiment B hB attention outside).supportHistory ω).input t=
          returnVector (.inl (actLabel attention outside))) := by
  intro outside
  refine ⟨native_pair B hB attention outside,?_⟩
  filter_upwards [physicalBrownian_good_ae (experiment B hB attention
    outside).own.data.toPhysicalNoiseData]
    with ω hω
  exact fun t ht ↦ returned_input B hB attention outside ω hω ht

end
end MindFormal.InspectionTiming.Outside

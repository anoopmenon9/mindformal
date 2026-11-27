import MindFormal.Example.RetellingSeparation.Symmetric.Preparation
import MindFormal.Example.RetellingSeparation.Symmetric.StableInput
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.RetellingSeparation.Symmetric
noncomputable section
open Set RetainedClock
open scoped NNReal
attribute [local instance] Classical.decEq Classical.propDecidable

theorem inputRead_le_twenty (use : Use) (sourceQuery high : Bool)
    (t : ℝ) (h : FiniteActionHistory Contents) (i : Contents) :
    inputRead use sourceQuery high t h i ≤ 20 := by
  by_cases ht : 0 ≤ t ∧ t ≤ horizon ∧ (t=0 ∨ nextIndex h ≠ 0)
  · by_cases hi : i=event
    · subst i
      rw [inputRead_event use sourceQuery high t h ht]
    · by_cases hp : i=primary
      · subst i
        rw [inputRead_primary use sourceQuery high t h ht]
        have hl : level high ≤ 2 := by cases high <;> norm_num [level]
        have ht1 : t ≤ 301 := ht.2.1
        linarith
      · have ho : (if t<delay then ordinaryInput use t i else 0) ≤ 5 := by
          split_ifs
          · exact (ordinaryInput_bounds use t i).2
          · norm_num
        have hq :
            (if delay ≤ t ∧ t<100+questionLength ∧ nextIndex h=1 then
              (if i=questionCue sourceQuery then (10:ℝ) else 0) else 0)+
            (if 200-questionLength ≤ t ∧ t<200+questionLength ∧ nextIndex h=2 then
              (if i=promptOne then (10:ℝ) else 0) else 0)+
            (if 300-questionLength ≤ t ∧ t<300+questionLength ∧ nextIndex h=3 then
              (if i=promptTwo then (10:ℝ) else 0) else 0) ≤ 10 := by
          split_ifs <;> norm_num at * <;> omega
        rw [inputRead,ite_eq_left ht,ite_eq_right hi,ite_eq_right hp]
        linarith
  · simp [inputRead,ht]

variable {Ω : Type*} [MeasurableSpace Ω]
variable (s : ℝ) (hs : 0 < s) (G : EquationGround Ω Sources)
  (hG : CompletedEquationGround G) (use : Use) (sourceQuery high : Bool) (ω : Ω)

local notation "ℰ" => experiment s hs G hG use sourceQuery high preparation
local notation "ℛ" => StateExperiment.supportHistory ℰ ω

theorem actual_input_le_twenty (t : ℝ) (i : Contents) : (ℛ).input t i ≤ 20 := by
  unfold PhysicalGlobalData.input
  change ((if (ℰ).own.data.toPhysicalNoiseData.Good ω then
    inputRead use sourceQuery high (max t 0)
      (actionPast (max t 0) (((ℛ).toFinite t.toNNReal).coupledHistory false).val)
      else (0:Contents → ℝ)) i) ≤ 20
  split_ifs
  · exact inputRead_le_twenty _ _ _ _ _ _
  · norm_num

theorem actual_drive_bound (t : ℝ) (i : Contents) :
    0 ≤ (ℛ).data.drive ((ℛ).input t i) ((ℛ).pulse t i) (mindValue ((ℛ).state t) i) ∧
    (ℛ).data.drive ((ℛ).input t i) ((ℛ).pulse t i) (mindValue ((ℛ).state t) i) ≤ 231/10 := by
  have hu := (ℛ).input_nonneg t i
  have hq := (ℛ).pulse_mem t i
  have hq' : 0 ≤ (ℛ).pulse t i ∧ (ℛ).pulse t i ≤ 1 := by
    rcases hq with hq | hq <;> simp_all
  have hd := drive_bounds hu hq'.1 (mindValue ((ℛ).state t) i)
  have hb := actual_input_le_twenty s hs G hG use sourceQuery high ω t i
  change 0 ≤ drive _ _ _ ∧ drive _ _ _ ≤ 231/10
  constructor <;> linarith [hd.1,hd.2]

end
end MindFormal.RetellingSeparation.Symmetric

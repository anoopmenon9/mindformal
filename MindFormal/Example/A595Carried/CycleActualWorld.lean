import MindFormal.Example.A595Carried.CycleFocus

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.A595Carried.Cycle
noncomputable section
open Set MeasureTheory
open scoped NNReal BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

variable {Ω : Type*} [MeasurableSpace Ω] (B : EquationGround Ω Coord)
  (hB : CompletedEquationGround B) {ε : ℝ} (hε : 0<ε) (H : ℝ≥0) (z : Ω)

local notation "ℛ" => StateExperiment.supportHistory (experiment B hB ε hε H) z

theorem actual_data : (ℛ).data=reference.data := rfl
theorem actual_reads : (ℛ).reads=reference.reads := rfl
theorem actual_pause (c : Bool) : (ℛ).pause c=1 := reference_pause c
theorem actual_initial : (ℛ).state 0=initial.val := physicalGlobal_state_zero _

theorem actual_input_bounds (hz : (experiment B hB ε hε H).own.data.toPhysicalNoiseData.Good z)
    (t : ℝ) (i : Fin 2) : 100≤ (ℛ).input t i ∧ (ℛ).input t i≤ 101 := by
  change 100≤ (if (experiment B hB ε hε H).own.data.toPhysicalNoiseData.Good z then
    returned _ else 0) i ∧
    (if (experiment B hB ε hε H).own.data.toPhysicalNoiseData.Good z then returned _ else 0) i≤ 101
  rw [ite_eq_left hz]
  fin_cases i <;> unfold returned <;> split_ifs <;> norm_num

theorem actual_guard (t : ℝ) (i : Fin 2) :
    (ℛ).reads.guards false ((ℛ).realPath t) i=
      if i=0 then output (physicalReadState i ((ℛ).realPath t)).val-1 else -1 := by
  change (if decide (i=0) then output (physicalReadState i ((ℛ).realPath t)).val-
    ((1:ℚ):ℝ) else -1)=_
  norm_num

theorem actual_actions (K : ℝ≥0) (k : ℕ) (hk : (k:ℝ)≤ K) :
    (((ℛ).native K false).search k).event=some ((k:ℝ),0) := by
  have h := native_release_lattice ((ℛ).native K false) 0 ((ℛ).native K false).initial_release 0
    (fun t _ ↦ by
      rw [actual_guard,ite_eq_left rfl]
      linarith [output_lower (physicalReadState 0 ((ℛ).realPath t))])
    (fun t _ j hj hq ↦ by
      rw [actual_guard,ite_eq_right hj] at hq
      linarith) k
  have hp : (ℛ).pause false=1 := actual_pause B hB hε H z false
  convert! h (by simpa only [hp,mul_one,zero_add] using hk) using 1
  · exact congrArg (fun n : ℕ ↦ (((ℛ).native K false).search n).event) (Nat.zero_add k).symm
  · simp [hp]

theorem actual_action_record (K : ℝ≥0) : nativeActionHistory ((ℛ).native K false)=
    nativeActionHistory (reference.native K false) := by
  apply Subtype.ext
  funext k
  simp only [nativeActionHistory]
  by_cases hk : (k:ℝ)≤ K
  · rw [actual_actions B hB hε H z K k hk,reference_event_complete,ite_eq_left hk]
  · have hn : (((ℛ).native K false).search k).event=none := by
      cases he : (((ℛ).native K false).search k).event with
      | none => rfl
      | some p =>
        have hl := native_event_time_lower ((ℛ).native K false) k p.1 p.2 he
        rw [actual_pause,mul_one] at hl
        have ht := (((ℛ).native K false).search k).attained p.1 p.2 he
        exact False.elim (hk (hl.trans ht.2.1))
    rw [hn,reference_event_complete,ite_eq_right hk]

theorem actual_input_eq (hz : (experiment B hB ε hε H).own.data.toPhysicalNoiseData.Good z)
    {t : ℝ} (ht : t∈Icc (0:ℝ) H) : (ℛ).input t=reference.input t := by
  rw [physicalGlobal_input_eq (ℛ) H t ht,physicalGlobal_input_eq reference H t ht]
  change (if (experiment B hB ε hε H).own.data.toPhysicalNoiseData.Good z then
    returned (actionPast (max t 0) (((ℛ).toFinite H).coupledHistory false).val) else 0)=
      returned (actionPast (max t 0) ((reference.toFinite H).coupledHistory false).val)
  rw [ite_eq_left hz,finite_history_native,finite_history_native,actual_action_record B hB hε H z H]

end
end MindFormal.A595Carried.Cycle

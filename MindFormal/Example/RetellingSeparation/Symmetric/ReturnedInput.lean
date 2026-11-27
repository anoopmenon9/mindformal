import MindFormal.Example.RetellingSeparation.Symmetric.Preparation
import MindFormal.Example.RetellingSeparation.Symmetric.QuestionInput
import MindFormal.Run.RetellingSeparation.PastCount
import MindFormal.Run.CoupledHorizon
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.RetellingSeparation.Symmetric
noncomputable section
open Set MeasureTheory RetainedClock
open scoped NNReal
attribute [local instance] Classical.decEq Classical.propDecidable

def blankInput (high : Bool) (t : ℝ) (i : Contents) : ℝ :=
  (if i = event then 20 else 0)+(if i = primary then (level high+t/100)/10^6 else 0)

variable {Ω : Type*} [MeasurableSpace Ω]
variable (s : ℝ) (hs : 0 < s) (G : EquationGround Ω Sources)
  (hG : CompletedEquationGround G) (use : Use) (sourceQuery high : Bool) (ω : Ω)
local notation "ℰ" => experiment s hs G hG use sourceQuery high preparation
local notation "ℛ" => StateExperiment.supportHistory ℰ ω

theorem returned_past_count {m : ℕ} {r t : ℝ} {i : Contents}
    (he : (((ℛ).native horizon false).search m).event = some (r, i))
    (hr : r < t) (ht : t ≤ r + 100) :
    nextIndex (actionPast t (((ℛ).toFinite t.toNNReal).coupledHistory false).val) = m+1 := by
  have hrK : r ≤ t.toNNReal := hr.le.trans (Real.le_coe_toNNReal t)
  have he' := native_schedule_local_transfer ((ℛ).native horizon false)
    ((ℛ).native t.toNNReal false) (a := r) hrK (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
    m r i he le_rfl
  have hhist : (((ℛ).toFinite t.toNNReal).coupledHistory false).val =
      nativeActionHistory ((ℛ).native t.toNNReal false) := by
    apply Subtype.ext
    funext k
    have hh := (ℰ).support_record_eq t.toNNReal false k ω
    change (((ℛ).toFinite t.toNNReal).coupledHistory false).val.val k = _ at hh
    cases hk : (((ℛ).native t.toNNReal false).search k).event <;>
      simpa only [nativeActionHistory,hk,Option.elim_none,Option.elim_some] using hh
  rw [hhist]
  apply native_past_count_of_hit _ he' hr
  simpa only [action_pause] using ht

theorem inputRead_first_blank (t : ℝ) (ht : t ∈ Ioo (100 : ℝ) (200 - questionLength))
    (h : FiniteActionHistory Contents) (hc : nextIndex h = 2) :
    inputRead use sourceQuery high t h = blankInput high t := by
  have hq : 0 < questionLength ∧ questionLength < 1 := by
    norm_num [questionLength,epsilon]
  have hD : delay < t := by
    have hd : delay < (100 : ℝ) := by norm_num [delay,questionLength,epsilon]
    exact hd.trans ht.1
  have hout : 0 ≤ t ∧ t ≤ horizon ∧ (t = 0 ∨ nextIndex h ≠ 0) :=
    ⟨by linarith [ht.1],by norm_num [horizon]; linarith [ht.2],Or.inr (by omega)⟩
  have h1 : ¬200-questionLength ≤ t := not_le.mpr ht.2
  have h2 : ¬300-questionLength ≤ t := by linarith [ht.2]
  funext i
  simp [inputRead,hout,not_lt.mpr hD.le,hc,h1,h2,blankInput]

theorem actual_first_blank_input
    (hω : (ℰ).own.data.toPhysicalNoiseData.Good ω)
    {i : Contents} (he : (((ℛ).native horizon false).search 1).event = some (100, i))
    (t : ℝ) (ht : t ∈ Ioo (100 : ℝ) (200 - questionLength)) :
    (ℛ).input t = blankInput high t := by
  have hq : 0 < questionLength := by norm_num [questionLength,epsilon]
  rw [actual_inputRead s hs G hG use sourceQuery high ω hω t (by linarith [ht.1])]
  apply inputRead_first_blank use sourceQuery high t ht
  have hh := returned_past_count s hs G hG use sourceQuery high ω he
    ht.1 (by linarith [ht.2])
  simpa only [Nat.reduceAdd] using hh

end
end MindFormal.RetellingSeparation.Symmetric

import MindFormal.Example.RetellingSeparation.Symmetric.Preparation
import MindFormal.Example.RetellingSeparation.Symmetric.ReturnedInput
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.RetellingSeparation.Symmetric
noncomputable section
open Set MeasureTheory RetainedClock
open scoped NNReal
attribute [local instance] Classical.decEq Classical.propDecidable

def ratingTime (second : Bool) : ℝ := if second then 300 else 200
def ratingIndex (second : Bool) : ℕ := if second then 3 else 2
def ratingPrompt (second : Bool) : Contents := if second then promptTwo else promptOne
def ratingHigh (second : Bool) : Contents := if second then highTwo else highOne
def ratingLow (second : Bool) : Contents := if second then lowTwo else lowOne
def ratingInput (second high : Bool) (t : ℝ) (i : Contents) : ℝ :=
  blankInput high t i+(if i = ratingPrompt second then 10 else 0)

theorem rating_phase_bounds (second : Bool) {t : ℝ}
    (ht : t ∈ Icc (ratingTime second - questionLength) (ratingTime second)) :
    199 ≤ t ∧ t ≤ horizon ∧ delay < t := by
  have hq : questionLength < 1 := by norm_num [questionLength,epsilon]
  have h199 : 199 ≤ t := by
    cases second <;> norm_num [ratingTime] at ht <;> linarith [ht.1]
  have h300 : t ≤ 300 := by
    cases second <;> norm_num [ratingTime] at ht <;> linarith [ht.2]
  have hd : delay < (100 : ℝ) := by norm_num [delay,questionLength,epsilon]
  exact ⟨h199,h300.trans (by norm_num [horizon]),by linarith⟩

theorem inputRead_rating (use : Use) (sourceQuery high second : Bool)
    (t : ℝ) (ht : t ∈ Icc (ratingTime second - questionLength) (ratingTime second))
    (h : FiniteActionHistory Contents) (hc : nextIndex h = ratingIndex second) :
    inputRead use sourceQuery high t h = ratingInput second high t := by
  have hb := rating_phase_bounds second ht
  have hq : 0 < questionLength ∧ questionLength < 1 := by norm_num [questionLength,epsilon]
  have hc0 : nextIndex h ≠ 0 := by cases second <;> simp_all [ratingIndex]
  have hout : 0 ≤ t ∧ t ≤ horizon ∧ (t = 0 ∨ nextIndex h ≠ 0) :=
    ⟨by linarith [hb.1],hb.2.1,Or.inr hc0⟩
  have hD : ¬t < delay := not_lt.mpr hb.2.2.le
  cases second with
  | false =>
    simp only [ratingTime,Bool.false_eq_true,ite_false] at ht
    simp only [ratingIndex,Bool.false_eq_true,ite_false] at hc
    have hstop : t < 200+questionLength := by linarith [ht.2]
    have hlate : ¬300-questionLength ≤ t := by linarith [ht.2]
    funext i
    simp [inputRead,hout,hD,hc,ht.1,hstop,hlate,ratingInput,blankInput,ratingPrompt]
  | true =>
    simp only [ratingTime,ite_true] at ht
    simp only [ratingIndex,ite_true] at hc
    have hstop : t < 300+questionLength := by linarith [ht.2]
    funext i
    simp [inputRead,hout,hD,hc,ht.1,hstop,ratingInput,blankInput,ratingPrompt]

variable {Ω : Type*} [MeasurableSpace Ω]
variable (s : ℝ) (hs : 0 < s) (G : EquationGround Ω Sources)
  (hG : CompletedEquationGround G) (use : Use) (sourceQuery high : Bool) (ω : Ω)
local notation "ℰ" => experiment s hs G hG use sourceQuery high preparation
local notation "ℛ" => StateExperiment.supportHistory ℰ ω

/-- The previous native answer enables a prompt by its strict-past count.
Its content does not enter the returned input. -/
theorem actual_rating_input
    (hω : (ℰ).own.data.toPhysicalNoiseData.Good ω)
    (second : Bool) {i : Contents}
    (he : (((ℛ).native horizon false).search (ratingIndex second - 1)).event =
      some (ratingTime second - 100, i))
    (t : ℝ) (ht : t ∈ Icc (ratingTime second - questionLength) (ratingTime second)) :
    (ℛ).input t = ratingInput second high t := by
  have hb := rating_phase_bounds second ht
  have hq : questionLength < 1 := by norm_num [questionLength,epsilon]
  have hrt : ratingTime second-100 < t := by linarith [ht.1]
  have htR : t ≤ ratingTime second-100+100 := by linarith [ht.2]
  have hc := returned_past_count s hs G hG use sourceQuery high ω he hrt htR
  have hc' : nextIndex (actionPast t (((ℛ).toFinite t.toNNReal).coupledHistory false).val) =
      ratingIndex second := by
    cases second <;> simpa only [ratingIndex,Bool.false_eq_true,ite_false,ite_true,
      Nat.reduceSub,Nat.reduceAdd] using hc
  rw [actual_inputRead s hs G hG use sourceQuery high ω hω t (by linarith [hb.1])]
  exact inputRead_rating use sourceQuery high second t ht _ hc'

end
end MindFormal.RetellingSeparation.Symmetric

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.A640SharedReports
noncomputable section

def teachingInput:ℝ:=(1/10+1/10000000)/(1-3*(1/10+1/10000000))
def teachingLimit:ℝ:=(teachingInput/2+1/20)/(13/20)
def teachingGain:ℝ:= -Real.log (1-(1/100000)/teachingLimit)/(13/200)

theorem teachingInput_bounds:0 < teachingInput ∧ teachingInput < 143/1000:=by
  norm_num [teachingInput]
theorem teachingLimit_bounds:(1/100000:ℝ) < teachingLimit ∧ teachingLimit < 1:=by
  norm_num [teachingLimit,teachingInput]
theorem teachingGain_positive:0 < teachingGain:=by
  have hw:0 < teachingLimit:=by norm_num [teachingLimit,teachingInput]
  have hh:0 < (1/100000:ℝ)/teachingLimit:=by positivity
  have hl:0 < 1-(1/100000:ℝ)/teachingLimit:=by
    rw [sub_pos,div_lt_one (by norm_num [teachingLimit,teachingInput])]
    exact teachingLimit_bounds.1
  have hn:=Real.log_neg hl (by linarith : 1-(1/100000:ℝ)/teachingLimit < 1)
  unfold teachingGain
  exact div_pos (neg_pos.mpr hn) (by norm_num)

theorem teachingGain_upper:teachingGain < 824/1000000:=by
  have hx:0 < 1-(1/100000:ℝ)/teachingLimit:=by norm_num [teachingLimit,teachingInput]
  have hh:=Real.one_sub_inv_le_log_of_pos hx
  unfold teachingGain
  have hq: -(1-(1-(1/100000:ℝ)/teachingLimit)⁻¹)/(13/200) < 824/1000000:=by
    norm_num [teachingLimit,teachingInput]
  exact lt_of_le_of_lt (by linarith only [hh]) hq

theorem teachingGain_endpoint:
    teachingLimit*(1-Real.exp (-teachingGain*(13/200)))=1/100000:=by
  have hx:0 < 1-(1/100000:ℝ)/teachingLimit:=by norm_num [teachingLimit,teachingInput]
  have he:-teachingGain*(13/200)=Real.log (1-(1/100000:ℝ)/teachingLimit):=by
    unfold teachingGain
    ring
  rw [he,Real.exp_log hx]
  field_simp [ne_of_gt (show 0 < teachingLimit by norm_num [teachingLimit,teachingInput])]
  ring

end
end MindFormal.A640SharedReports

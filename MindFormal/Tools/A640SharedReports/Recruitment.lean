import MindFormal.Tools.A640SharedReports.TeachingArithmetic
import MindFormal.Tools.A640SharedReports.Rectangles

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.A640SharedReports
noncomputable section

def recruitmentTime (ν target start need error:ℝ) : ℝ :=
  Real.log ((target-start)/(target-need-error))/ν

theorem recruitment_bound {ν target start need error duration:ℝ} (hν:0<ν)
    (hstart:start<need+error) (hgap:need+error<target)
    (ht:recruitmentTime ν target start need error ≤ duration) :
    need ≤ expConv ν start (fun _ ↦ target) duration-error := by
  have hd:doseThreshold target start need error ≤ ν*duration:=by
    have he:=(div_le_iff₀ hν).mp ht
    simpa only [recruitmentTime,doseThreshold,mul_comm] using he
  have hh:=dose_threshold hstart hgap hd
  rw [expConv_constant hν]
  unfold rowLower at hh
  simp only [neg_mul] at *
  nlinarith only [hh]

theorem expConv_start_mono {ν target start start' duration:ℝ} (hν:0<ν)
    (hs:start ≤ start') :
    expConv ν start (fun _ ↦ target) duration ≤ expConv ν start' (fun _ ↦ target) duration := by
  rw [expConv_constant hν,expConv_constant hν]
  exact add_le_add (mul_le_mul_of_nonneg_left hs (Real.exp_pos _).le) le_rfl

theorem expConv_lower_floor {ν target start floor duration:ℝ} (hν:0<ν)
    (ht:0 ≤ duration) (hs:floor ≤ start) (hT:floor ≤ target) :
    floor ≤ expConv ν start (fun _ ↦ target) duration := by
  rw [expConv_constant hν]
  have he:Real.exp (-ν*duration) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have hp:0 ≤ Real.exp (-ν*duration):=(Real.exp_pos _).le
  nlinarith [mul_nonneg hp (sub_nonneg.mpr hs),
    mul_nonneg (sub_nonneg.mpr he) (sub_nonneg.mpr hT)]

end
end MindFormal.A640SharedReports

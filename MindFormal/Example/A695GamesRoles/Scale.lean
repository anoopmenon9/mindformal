import MindFormal.Example.A695GamesRoles.ScaleControls

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.A695GamesRoles.Learner
noncomputable section
open Set RetainedCalendar
open scoped NNReal

/-- Numerical primitive doses and complete derived uniform bills. This
record supplies no acquired outcome or favorable history. -/
structure Scale (epsilon : ℝ) : Prop where
  range : epsilon ∈ Ioc (0:ℝ) (1/1000000)
  sixth : epsilon^6 ≤ tiny
  eleventh : epsilon^11 ≤ tiny
  relation : relationPrice epsilon ≤ tiny
  focal : focalPrice epsilon ≤ tiny
  partner : partnerPrice epsilon ≤ 1/1000

theorem scale_exists {price : ℝ} (hp : 0 < price) :
    ∃ epsilon : ℝ,Scale epsilon ∧ failurePrice epsilon ≤ price := by
  obtain ⟨e,he,h6,h11,hW,hF,hP,hfail⟩ := select_scale (by norm_num [tiny] : 0 < tiny) hp
  exact ⟨e,⟨he,h6,h11,hW,hF,hP⟩,hfail⟩

theorem Scale.unit {epsilon : ℝ} (S : Scale epsilon) : epsilon ∈ Ioc (0:ℝ) 1 :=
  ⟨S.range.1,S.range.2.trans (by norm_num)⟩

theorem Scale.half {epsilon : ℝ} (S : Scale epsilon) : epsilon ∈ Ioc (0:ℝ) (1/2) :=
  ⟨S.range.1,S.range.2.trans (by norm_num)⟩

def nativeHorizon (epsilon : ℝ) (he : 0 < epsilon) : ℝ≥0 :=
  ⟨horizon epsilon,(horizon_positive he).le⟩

end
end MindFormal.A695GamesRoles.Learner

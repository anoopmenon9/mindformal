import MindFormal.Example.A695LogicPaper.World

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.A695LogicPaper.Live
noncomputable section
open Set A617Judgment.EpisodeFamily
variable {N : ℕ}
open scoped BigOperators NNReal
attribute [local instance] Classical.decEq Classical.propDecidable

def activeCoordinate : LiveCoord N → Bool
  | .inr (.inr (.inr _)) => false
  | _ => true

/-- All moving nontrace coordinates use distinct members of the
original independent Brownian family, including both value elements. -/
theorem live_source_distinct : ∀ c d : LiveCoord N,
    activeCoordinate c=true → activeCoordinate d=true →
      liveSource c=liveSource d → c=d := by
  intro c d hc hd he
  rcases c with ij | i | ⟨i,b,u⟩ | il <;>
    rcases d with kl | k | ⟨k,d,v⟩ | kl
  all_goals simp only [activeCoordinate] at hc hd
  all_goals try contradiction
  all_goals try fin_cases b
  all_goals try fin_cases d
  all_goals simp_all [liveSource]


theorem live_scale_positive (P : Parameters) (c : LiveCoord N)
    (hc : activeCoordinate c=true) : 0 < liveScale (N := N) P c := by
  rcases c with ij | i | z | z
  · exact P.sW_pos
  · exact P.sx_pos
  · exact P.sv_pos
  · cases hc

theorem original_loading_positive (P : Parameters) (ε α : ℝ)
    (hε : 0 < ε) (hα : 0 < α) (c : LiveCoord N) (hc : activeCoordinate c=true)
    (z : MindState (Fin N) 2 Unit Unit × (Fin N → ℝ) × (Fin N → ℝ)) :
    0 < (liveMind (N := N) P ε α hε hα).amplitude z c (liveSource c) := by
  simpa [liveMind,A595Carried.Source.withGain,primitive,liveMatrix] using
    live_scale_positive P c hc

theorem unequal_value_rates (P : Parameters) (ε α : ℝ) (hε : 0 < ε) (hα : 0 < α) :
    (liveMind (N := N) P ε α hε hα).η 0=1 ∧ (liveMind (N := N) P ε α hε hα).η 1=2 := by
  norm_num [liveMind,A595Carried.Source.withGain,primitive,PageFamily.mind]

/-- Gain is nonconstant already on nonnegative residual arguments. -/
theorem gain_not_constant (P : Parameters) (ε α : ℝ) (hε : 0 < ε) (hα : 0 < α) :
    (liveMind (N := N) P ε α hε hα).gain (fun _ _ ↦ 0) <
      (liveMind (N := N) P ε α hε hα).gain (fun _ _ ↦ 1) := by
  rw [live_gain_formula,live_gain_formula]
  norm_num [Saturation.ratio]
  nlinarith [mul_pos P.m_pos hε]

theorem primary_delivery_positive (u : Fin N → ℝ) (hu : 0 < ∑ i,u i) :
    ∀ b,0 < delivery u b := by
  intro b
  change 0 < (if b=0 then 1 else 2)*(∑ i,u i)
  exact mul_pos (by split_ifs <;> norm_num) hu

end
end MindFormal.A695LogicPaper.Live

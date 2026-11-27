import MindFormal.Example.A652Semantic.LiveWorld

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.A652Semantic
noncomputable section
open Set A617Judgment.EpisodeFamily
open scoped BigOperators NNReal
attribute [local instance] Classical.decEq Classical.propDecidable

def activeCoordinate : LiveCoord → Bool
  | .inr (.inr (.inr _)) => false
  | _ => true

/-- The 28 moving nontrace coordinates use distinct members of the
original independent Brownian family, including both value elements. -/
theorem live_source_distinct : ∀ c d : LiveCoord,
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


theorem live_scale_positive (P : Parameters) (c : LiveCoord)
    (hc : activeCoordinate c=true) : 0 < liveScale P c := by
  rcases c with ij | i | z | z
  · exact P.sW_pos
  · exact P.sx_pos
  · exact P.sv_pos
  · cases hc

theorem original_loading_positive (P : Parameters) (ε α : ℝ)
    (hε : 0 < ε) (hα : 0 < α) (c : LiveCoord) (hc : activeCoordinate c=true)
    (z : MindState (Fin 4) 2 Unit Unit × (Fin 4 → ℝ) × (Fin 4 → ℝ)) :
    0 < (liveMind P ε α hε hα).amplitude z c (liveSource c) := by
  simpa [liveMind,A595Carried.Source.withGain,primitive,liveMatrix] using
    live_scale_positive P c hc

theorem unequal_value_rates (P : Parameters) (ε α : ℝ) (hε : 0 < ε) (hα : 0 < α) :
    (liveMind P ε α hε hα).η 0=1 ∧ (liveMind P ε α hε hα).η 1=2 := by
  norm_num [liveMind,A595Carried.Source.withGain,primitive,PageFamily.mind]

/-- Gain is nonconstant already on nonnegative residual arguments. -/
theorem gain_not_constant (P : Parameters) (ε α : ℝ) (hε : 0 < ε) (hα : 0 < α) :
    (liveMind P ε α hε hα).gain (fun _ _ ↦ 0) <
      (liveMind P ε α hε hα).gain (fun _ _ ↦ 1) := by
  rw [live_gain_formula,live_gain_formula]
  norm_num [Saturation.ratio]
  nlinarith [mul_pos P.m_pos hε]

theorem primary_delivery_positive (u : Fin 4 → ℝ) (hu : 0 < ∑ i,u i) :
    ∀ b,0 < delivery u b := by
  intro b
  change 0 < (if b=0 then 1 else 2)*(∑ i,u i)
  exact mul_pos (by split_ifs <;> norm_num) hu

end
end MindFormal.A652Semantic

import MindFormal.Example.LeadConfidence.FamilyMargins
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false
namespace MindFormal.LeadConfidence
noncomputable section
open Set MeasureTheory
open scoped NNReal

def controlAdvantage : Bool → ℝ | false => 1/50 | true => 1/10

theorem controlAdvantage_bound (b : Bool) : |controlAdvantage b|<3/5 := by
  cases b <;> norm_num [controlAdvantage]

/-- Both printed arms use the same admitted mind, rate vector, contrast
loading and full native world rule, differing only in the unsigned support pair. -/
def controlExperiment {Ω : Type*} [MeasurableSpace Ω] (G : EquationGround Ω LC)
    (hG : CompletedEquationGround G) (R : ℝ≥0) {r : ℚ} (hr : 0<r) (b : Bool) :
    StateExperiment Ω 6 2 Unit Unit LC :=
  experiment G hG R (υ := 1/5) (by norm_num) (sq_pos_of_pos hr)
    (controlAdvantage b) (controlAdvantage_bound b)

/-- A nonempty positive neighbourhood meets the complete printed control's
writer, target, other-output and auxiliary-failure requirements, at any finite H. -/
theorem positive_control_parameters (H : ℝ≥0) :
    ∃ r : ℚ, 0<r ∧ (r:ℝ)<1/4 ∧
      (r:ℝ)^2+(H:ℝ)*(76*(r:ℝ)^3)+(r:ℝ)<2*(r:ℝ) ∧
      (H:ℝ)*(200*(r:ℝ)^3)+(r:ℝ)<2*(r:ℝ) ∧
      219*(r:ℝ)<2/5 ∧ 217*(r:ℝ) ≤ 1/1000 ∧
      208*(H:ℝ)*(r:ℝ)^2<1/20000 := by
  obtain ⟨r,hr,hr4,hW,hV,hT,hN⟩ := positive_family_neighbourhood H (δ := 1/20000) (by norm_num)
  exact ⟨r,hr,hr4,hW,hV,by linarith,by linarith,hN⟩

end
end MindFormal.LeadConfidence

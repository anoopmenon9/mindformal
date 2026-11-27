import MindFormal.Chapters.Ch12.LeadConfidence.ConstantBrackets
import MindFormal.Example.LeadConfidence.FamilyLoading
import MindFormal.Example.TaskPreparations.Noise
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false
namespace MindFormal.LeadConfidence
noncomputable section
open Set MeasureTheory ProbabilityTheory ItoFiltration Transactions
open scoped NNReal ENNReal BigOperators

set_option maxHeartbeats 1000000 in
-- The full coordinate coefficient and bracket calculations require additional elaboration steps.
/-- The actual family's bracket bound follows from its primitive matrix.
It charges every writer and nonanswer innovation and zero for both residuals. -/
theorem family_brackets {Ω : Type*} [MeasurableSpace Ω] (G : EquationGround Ω LC)
    (hG : CompletedEquationGround G) (H R : ℝ≥0) (hHR : H ≤ R)
    {υ ρ : ℚ} (hυ : 0<υ) (hρ : 0<ρ) (d : ℝ) (hd : |d|<3/5)
    (τ : Ω → WithTop ℝ≥0) :
    ∀ᵐ ω ∂G.μ, ∀ c : InnovationIndex 6 2 Unit,
      comparisonBracket (experiment G hG R hυ hρ d hd) (coordinateRead (innovationCoord c))
        (fun j ↦ haveI := (experiment G hG R hυ hρ d hd).ground.probability;
          constRow R (contrastLoading 0 1 (.inr (.inl 0)) (υ:ℝ) c j)) τ H ω ≤
        ENNReal.ofReal ((auxiliarySize ρ c)^2*H) := by
  apply ae_all_iff.mpr
  intro c
  exact constant_comparison_bracket (experiment G hG R hυ hρ d hd)
    (constantNoise G hG R hυ hρ d hd) (innovationCoord c)
    (contrastLoading 0 1 (.inr (.inl 0)) (υ:ℝ) c) τ hHR
    (σ := auxiliarySize ρ c) (family_loading_squares υ ρ c).le

set_option maxHeartbeats 1000000 in
-- The full coordinate coefficient and bracket calculations require additional elaboration steps.
/-- Positive auxiliary loading r² and excursion r cost at most 4Hr² per
nonzero row. The optimized exponential charge, including H=0, is retained. -/
theorem auxiliary_price {r : ℝ} (hr : 0<r) (H : ℝ≥0) :
    bracketPrice r ((r^2)^2*H) ≤ 4*(H:ℝ)*r^2 := by
  by_cases hH : H=0
  · subst H
    simp [bracketPrice]
  · have hHp : (0:ℝ)<H := by exact_mod_cast (pos_iff_ne_zero.mpr hH)
    have hV : (r^2)^2*(H:ℝ) ≠ 0 := by positivity
    rw [bracketPrice,ite_eq_right hV]
    have hb := TaskPreparations.exp_neg_le_inverse
      (show 0<r^2/(2*((r^2)^2*(H:ℝ))) by positivity)
    have he : 1/(r^2/(2*((r^2)^2*(H:ℝ))))=2*(H:ℝ)*r^2 := by field_simp
    rw [he] at hb
    rw [neg_div]
    nlinarith

set_option maxHeartbeats 1000000 in
-- The full coordinate coefficient and bracket calculations require additional elaboration steps.
/-- All 36 relations, 12 value elements and four nonanswer activities are
included in the union bill. The primary contrast is never priced as small. -/
theorem family_price {r : ℝ} (hr : 0<r) (H : ℝ≥0) :
    (∑ c : InnovationIndex 6 2 Unit,
      bracketPrice (auxiliarySize r c) ((auxiliarySize (r^2) c)^2*H)) ≤ 208*(H:ℝ)*r^2 := by
  have he : (∑ c : InnovationIndex 6 2 Unit,
      bracketPrice (auxiliarySize r c) ((auxiliarySize (r^2) c)^2*H))=
        52*bracketPrice r ((r^2)^2*H) := by
    norm_num [auxiliarySize,Fintype.sum_sum_type,Fin.sum_univ_succ,bracketPrice]
    split_ifs <;> ring
  rw [he]
  nlinarith [auxiliary_price hr H]

end
end MindFormal.LeadConfidence

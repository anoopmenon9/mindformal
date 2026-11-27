import MindFormal.Chapters.Ch13.ChoiceCurvature.Response
import MindFormal.Chapters.Ch13.ChoiceCurvature.Comparisons
import Mathlib.Analysis.Calculus.Deriv.Shift
set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false

namespace MindFormal.ChoiceCurvature
noncomputable section
open Set

theorem decrement_curvature {f f' : ℝ → ℝ} {z h f'' : ℝ}
    (hf : HasDerivAt f (f' (z-h)) (z-h))
    (hf' : HasDerivAt f' f'' (z-h)) (hconcave : f'' < 0) :
    HasDerivAt (fun x ↦ f z-f (z-x)) (f' (z-h)) h ∧
    HasDerivAt (fun x ↦ f' (z-x)) (-f'') h ∧ 0 < -f'' := by
  refine ⟨?_,?_,neg_pos.mpr hconcave⟩
  · simpa only [neg_neg] using (HasDerivAt.comp_const_sub z h hf).const_sub (f z)
  · exact HasDerivAt.comp_const_sub z h hf'

theorem full_signed_gaps (G L : ℝ → ℝ) (w υ h rG sG rL sL : ℝ) :
    rG-sG = w*G h-G (υ*h)+(rG-w*G h)-(sG-G (υ*h)) ∧
    rL-sL = L (υ*h)-w*L h+(rL-(-w*L h))-(sL-(-L (υ*h))) := by
  constructor <;> ring

theorem positive_curve_tests (G L : ℝ → ℝ) {w υ h : ℝ}
    (hG : 0 < G h) (hL : 0 < L h) :
    (0 < w*G h-G (υ*h) ↔ G (υ*h)/G h < w) ∧
    (L (υ*h)-w*L h < 0 ↔ L (υ*h)/L h < w) ∧
    (w*G h-G (υ*h) < 0 ↔ w < G (υ*h)/G h) ∧
    (0 < L (υ*h)-w*L h ↔ w < L (υ*h)/L h) := by
  rw [div_lt_iff₀ hG,div_lt_iff₀ hL,lt_div_iff₀ hG,lt_div_iff₀ hL]
  constructor
  · constructor <;> intro hh <;> linarith
  constructor
  · constructor <;> intro hh <;> linarith
  constructor <;> constructor <;> intro hh <;> linarith

theorem ninety_control : ratio 1 (1/2) (9/10) 1=27/29 ∧
    (47/50:ℝ)<19/20 ∧ ratio 1 (1/2) (9/10) 1<47/50 ∧
    0 < gainGap 1 1 (1/2) (47/50) (9/10) 1 0 := by
  norm_num [ratio,gainGap,F,Prospect.branch]

theorem signed_margin {actual reference ε : ℝ} (he : |actual-reference| ≤ ε) :
    (ε < reference → 0 < actual) ∧ (ε < -reference → actual < 0) := by
  have hh := abs_le.mp he
  constructor <;> intro h <;> linarith

theorem unequal_requirement_products {dw dj Tw Tj : ℝ} (hw : 0 < Tw) (hj : 0 < Tj) :
    dw/Tw < dj/Tj ↔ dw*Tj < dj*Tw := by
  exact div_lt_div_iff₀ hw hj

end
end MindFormal.ChoiceCurvature

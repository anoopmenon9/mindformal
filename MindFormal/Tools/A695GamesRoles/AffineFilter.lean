import MindFormal.Tools.A695GamesRoles.HeldPolicy
import MindFormal.Tools.RetellingSeparation.ConvolutionLead

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.A695GamesRoles
noncomputable section
open Set MeasureTheory

theorem filter_affine_two {nu t : ℝ} (hnu : 0 < nu) (x y a b c : ℝ)
    (f g : ℝ → ℝ) (hf : IntervalIntegrable f volume 0 t)
    (hg : IntervalIntegrable g volume 0 t) :
    expConv nu (a*x+b*y+c) (fun s ↦ a*f s+b*g s+c) t=
      a*expConv nu x f t+b*expConv nu y g t+c := by
  rw [RetellingSeparation.expConv_add_exact
    ((hf.const_mul a).add (hg.const_mul b)) intervalIntegrable_const,
    RetellingSeparation.expConv_add_exact (hf.const_mul a) (hg.const_mul b),
    expConv_scale,expConv_scale,RetellingSeparation.expConv_constant hnu]

theorem firstTail_small_lower {nu t : ℝ} (_hnu : 0 < nu)
    (ht : (1/1000000 : ℝ) ≤ nu*t) :
    (1/10000000 : ℝ) ≤ 1-Real.exp (-nu*t) := by
  have ha := Real.add_one_le_exp (1/1000000 : ℝ)
  have hi : Real.exp (-(1/1000000 : ℝ))*Real.exp (1/1000000 : ℝ)=1 := by
    rw [← Real.exp_add]
    norm_num
  have hb : Real.exp (-nu*t) ≤ Real.exp (-(1/1000000 : ℝ)) := by
    apply Real.exp_le_exp.mpr
    linarith
  nlinarith [Real.exp_pos (-(1/1000000 : ℝ)),Real.exp_pos (1/1000000 : ℝ)]

end
end MindFormal.A695GamesRoles

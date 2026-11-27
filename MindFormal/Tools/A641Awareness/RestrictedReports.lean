import Mathlib

set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false

namespace MindFormal.A641Awareness
noncomputable section
open scoped BigOperators RealInnerProductSpace

abbrev Plane := EuclideanSpace ℝ (Fin 2)

def twoReports (p q v : Plane) : Plane := WithLp.toLp 2 ![⟪p,v⟫,⟪q,v⟫]

theorem plane_norm (v : Plane) : ‖v‖^2=v 0^2+v 1^2 := by
  simp [EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_two]

theorem plane_inner (v w : Plane) : ⟪v,w⟫=v 0*w 0+v 1*w 1 := by
  simp [PiLp.inner_apply,Fin.sum_univ_two,mul_comm]

theorem report_conditioning (p q v : Plane) (hp : ‖p‖=1) (hq : ‖q‖=1)
    (hsep : |⟪p,q⟫| < 1) :
    ‖v‖ ≤ ‖twoReports p q v‖/Real.sqrt (1-|⟪p,q⟫|) := by
  let c := ⟪p,q⟫
  let e := twoReports p q v
  let det := p 0*q 1-p 1*q 0
  have hpn : p 0^2+p 1^2=1 := by rw [← plane_norm,hp];norm_num
  have hqn : q 0^2+q 1^2=1 := by rw [← plane_norm,hq];norm_num
  have hd : det^2=1-c^2 := by
    calc
      _ = (p 0^2+p 1^2)*(q 0^2+q 1^2)-(p 0*q 0+p 1*q 1)^2 := by dsimp [det];ring
      _ = _ := by rw [hpn,hqn,← plane_inner];ring
  have he : det^2*‖v‖^2=e 0^2+e 1^2-2*c*e 0*e 1 := by
    calc
      _ = (q 0^2+q 1^2)*(p 0*v 0+p 1*v 1)^2+
          (p 0^2+p 1^2)*(q 0*v 0+q 1*v 1)^2-
          2*(p 0*q 0+p 1*q 1)*(p 0*v 0+p 1*v 1)*(q 0*v 0+q 1*v 1) := by
        rw [plane_norm];dsimp [det];ring
      _ = _ := by
        rw [hpn,hqn]
        simp only [e,twoReports,PiLp.toLp_apply,Matrix.cons_val_zero,Matrix.cons_val_one,
          plane_inner,c]
        ring
  have hup : e 0^2+e 1^2-2*c*e 0*e 1 ≤ (1+|c|)*(e 0^2+e 1^2) := by
    rcases le_total 0 c with hc|hc
    · rw [abs_of_nonneg hc]
      nlinarith only [mul_nonneg hc (sq_nonneg (e 0+e 1))]
    · rw [abs_of_nonpos hc]
      nlinarith only [mul_nonneg (neg_nonneg.mpr hc) (sq_nonneg (e 0-e 1))]
  have hl : (1-|c|)*‖v‖^2 ≤ ‖e‖^2 := by
    have hh : (1+|c|)*((1-|c|)*‖v‖^2) ≤ (1+|c|)*‖e‖^2 := by
      rw [plane_norm v,plane_norm e]
      rw [hd] at he
      have ha : (1+|c|)*(1-|c|)=1-c^2 := by nlinarith only [sq_abs c]
      rw [← mul_assoc,ha,← plane_norm v]
      exact he.le.trans hup
    exact (mul_le_mul_iff_right₀ (by positivity : 0 < 1+|c|)).mp (by simpa [mul_comm] using hh)
  have hg : 0 < 1-|c| := sub_pos.mpr hsep
  apply (le_div_iff₀ (Real.sqrt_pos.mpr hg)).mpr
  apply (sq_le_sq₀ (mul_nonneg (norm_nonneg _) (Real.sqrt_nonneg _)) (norm_nonneg _)).mp
  rw [mul_pow,Real.sq_sqrt hg.le]
  nlinarith only [hl]

end
end MindFormal.A641Awareness

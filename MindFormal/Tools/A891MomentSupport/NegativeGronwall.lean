import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.A891MomentSupport
noncomputable section
open Set MeasureTheory Filter
open scoped Topology

/-- Negative-drift Grönwall for an actual cumulative absolutely continuous
identity. A single upper integral inequality with negative coefficient would
not suffice. The density need only be integrable, not continuous. -/
theorem negative_gronwall {H ν C : ℝ} (hH : 0 ≤ H) (hν : 0 < ν)
    (m q : ℝ → ℝ) (hq : IntervalIntegrable q volume 0 H)
    (hm : ∀ t ∈ Icc 0 H, m t = m 0 + ∫ s in (0:ℝ)..t, q s)
    (hd : ∀ᵐ t, t ∈ Icc 0 H → q t ≤ C - ν * m t) :
    m H ≤ Real.exp (-ν * H) * m 0 + C / ν * (1 - Real.exp (-ν * H)) := by
  let F := fun t : ℝ ↦ m 0 + ∫ s in (0:ℝ)..t, q s
  let Q := fun t : ℝ ↦ Real.exp (ν*t) * (F t - C/ν)
  have hF : AbsolutelyContinuousOnInterval F 0 H :=
    (contDiff_const.contDiffOn.absolutelyContinuousOnInterval).add
      (hq.absolutelyContinuousOnInterval_intervalIntegral (by simp))
  have he : AbsolutelyContinuousOnInterval (fun t : ℝ ↦ Real.exp (ν*t)) 0 H :=
    (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)).contDiffOn.absolutelyContinuousOnInterval
  have hQ : AbsolutelyContinuousOnInterval Q 0 H :=
    he.mul (hF.sub (contDiff_const.contDiffOn.absolutelyContinuousOnInterval))
  have hder : ∀ᵐ t, t ∈ Icc 0 H → deriv Q t ≤ 0 := by
    filter_upwards [hq.ae_hasDerivAt_integral, hd] with t ht hd htH
    have hFt : HasDerivAt F (q t) t :=
      (ht (by simpa only [uIcc_of_le hH] using htH) 0 (by simp)).const_add (m 0)
    have hQt := (((hasDerivAt_id t).const_mul ν).exp).mul (hFt.sub_const (C/ν))
    change HasDerivAt Q _ t at hQt
    rw [hQt.deriv]
    have hbound := hd htH
    rw [hm t htH] at hbound
    have hn : q t + ν*(F t-C/ν) ≤ 0 := by
      dsimp only [F]
      have hv : ν * (C/ν) = C := by field_simp
      nlinarith
    simpa only [id_eq,mul_one] using (show
      Real.exp (ν*t) * ν * (F t-C/ν) + Real.exp (ν*t)*q t ≤ 0 from by
      convert mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos (ν*t)).le hn using 1; ring)
  have hint : ∫ t in (0:ℝ)..H, deriv Q t ≤ 0 := by
    rw [intervalIntegral.integral_of_le hH]
    apply integral_nonpos_of_ae
    filter_upwards [ae_restrict_of_ae hder, ae_restrict_mem measurableSet_Ioc] with t ht htH
    exact ht ⟨htH.1.le,htH.2⟩
  rw [hQ.integral_deriv_eq_sub] at hint
  have hFH : F H = m H := (hm H ⟨hH,le_rfl⟩).symm
  have hF0 : F 0 = m 0 := by simp [F]
  have hh : Real.exp (ν*H) * (m H-C/ν) ≤ m 0-C/ν := by
    simpa only [Q,hFH,hF0,mul_zero,Real.exp_zero,one_mul] using sub_nonpos.mp hint
  have hexp : Real.exp (-ν*H)*Real.exp (ν*H) = 1 := by
    rw [← Real.exp_add]
    have hz : -ν*H+ν*H = 0 := by ring
    rw [hz,Real.exp_zero]
  have hh' := mul_le_mul_of_nonneg_left hh (Real.exp_pos (-ν*H)).le
  rw [← mul_assoc,hexp,one_mul] at hh'
  nlinarith

end
end MindFormal.A891MomentSupport

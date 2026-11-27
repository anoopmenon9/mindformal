import MindFormal.Tools.A595Carried.OmissionFilters

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.A695GamesRoles
noncomputable section
open Set MeasureTheory

/-- A stable filter does not multiply a uniform forcing error by its
activity rate. This applies to the fast native activity clock as well as
the slower, unequal value clocks. -/
theorem filter_uniform_error {nu x xb d e t : ℝ} {T Tb : ℝ → ℝ}
    (hnu : 0 < nu) (ht : 0 ≤ t) (he : 0 ≤ e)
    (hT : IntervalIntegrable T volume 0 t) (hTb : IntervalIntegrable Tb volume 0 t)
    (hx : |x-xb| ≤ d) (h : ∀ s ∈ Icc 0 t, |T s-Tb s| ≤ e) :
    |expConv nu x T t-expConv nu xb Tb t| ≤ d+e := by
  have hh := expConv_sub_le hnu ht hT hTb hx
  have hm : (∫ s in (0:ℝ)..t,Real.exp (-nu*(t-s))*|T s-Tb s|) ≤
      ∫ s in (0:ℝ)..t,Real.exp (-nu*(t-s))*e := by
    apply intervalIntegral.integral_mono_on ht
    · exact (hT.sub hTb).abs.continuousOn_mul (by fun_prop)
    · exact (by fun_prop : Continuous (fun s : ℝ ↦ Real.exp (-nu*(t-s))*e)).intervalIntegrable 0 t
    · intro s hs
      exact mul_le_mul_of_nonneg_left (h s hs) (Real.exp_pos _).le
  rw [intervalIntegral.integral_mul_const] at hm
  have hk := expKernel_integral hnu t
  have hm' := mul_le_mul_of_nonneg_left hm hnu.le
  have hm'' : nu*(e*∫ s in (0:ℝ)..t,Real.exp (-nu*(t-s)))=
      e*(1-Real.exp (-nu*t)) := by
    calc
      _ = e*(nu*∫ s in (0:ℝ)..t,Real.exp (-nu*(t-s))) := by ring
      _ = _ := by rw [hk]
  have hn := mul_nonneg he (Real.exp_pos (-nu*t)).le
  nlinarith

theorem filter_uniform_error_open {nu x xb d e t : ℝ} {T Tb : ℝ → ℝ}
    (hnu : 0 < nu) (ht : 0 ≤ t) (he : 0 ≤ e)
    (hT : IntervalIntegrable T volume 0 t) (hTb : IntervalIntegrable Tb volume 0 t)
    (hx : |x-xb| ≤ d) (h : ∀ s ∈ Ioo 0 t, |T s-Tb s| ≤ e) :
    |expConv nu x T t-expConv nu xb Tb t| ≤ d+e := by
  have hh := expConv_sub_le hnu ht hT hTb hx
  have hm : (∫ s in (0:ℝ)..t,Real.exp (-nu*(t-s))*|T s-Tb s|) ≤
      ∫ s in (0:ℝ)..t,Real.exp (-nu*(t-s))*e := by
    apply intervalIntegral.integral_mono_on_of_le_Ioo ht
    · exact (hT.sub hTb).abs.continuousOn_mul (by fun_prop)
    · exact (by fun_prop : Continuous (fun s : ℝ ↦ Real.exp (-nu*(t-s))*e)).intervalIntegrable 0 t
    · intro s hs
      exact mul_le_mul_of_nonneg_left (h s hs) (Real.exp_pos _).le
  rw [intervalIntegral.integral_mul_const] at hm
  have hk := expKernel_integral hnu t
  have hm' := mul_le_mul_of_nonneg_left hm hnu.le
  have hm'' : nu*(e*∫ s in (0:ℝ)..t,Real.exp (-nu*(t-s)))=
      e*(1-Real.exp (-nu*t)) := by
    calc
      _ = e*(nu*∫ s in (0:ℝ)..t,Real.exp (-nu*(t-s))) := by ring
      _ = _ := by rw [hk]
  have hn := mul_nonneg he (Real.exp_pos (-nu*t)).le
  nlinarith

/-- An L1 forcing price on a nonnegative time interval. It is useful
when the discrepancy is confined to short calendar gaps. -/
theorem filter_integral_error {nu x t : ℝ} {T Tb : ℝ → ℝ}
    (hnu : 0 < nu) (ht : 0 ≤ t)
    (hT : IntervalIntegrable T volume 0 t) (hTb : IntervalIntegrable Tb volume 0 t) :
    |expConv nu x T t-expConv nu x Tb t| ≤
      nu*∫ s in (0:ℝ)..t, |T s-Tb s| := by
  have hh := expConv_sub_le hnu ht hT hTb (show |x-x| ≤ 0 by simp)
  simp only [zero_add] at hh
  apply hh.trans
  apply mul_le_mul_of_nonneg_left _ hnu.le
  apply intervalIntegral.integral_mono_on ht
    ((hT.sub hTb).abs.continuousOn_mul (by fun_prop)) (hT.sub hTb).abs
  intro s hs
  have he : Real.exp (-nu*(t-s)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith [hs.2])
  simpa only [one_mul] using mul_le_mul_of_nonneg_right he (abs_nonneg (T s-Tb s))

end
end MindFormal.A695GamesRoles

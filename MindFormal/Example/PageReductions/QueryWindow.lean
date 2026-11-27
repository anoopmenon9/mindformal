import MindFormal.Example.PageReductions.QueryConvolution
set_option linter.style.header false

/-! The convolution and contraction at an actual query cut, without a
reset or a supplied query trajectory. -/
namespace MindFormal.PageReductions.Query
noncomputable section
open Set MeasureTheory
open scoped NNReal
variable {N n : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ]

theorem activity_convolution_from (R : PhysicalGlobalData N n T Λ) (i : Fin N)
    {a h b : ℝ} (ha : 0 ≤ a) (hh : 0 ≤ h) (hb : 0 ≤ b)
    (hw : ∀ t ∈ Icc a (a + h),
      |R.driver t.toNNReal (.inr (.inl i)) - R.driver a.toNNReal (.inr (.inl i))| ≤ b) :
    ∀ s ∈ Icc 0 h,
      |mindActivity (R.state (a+s)) i-
        expConv R.data.activity.ν (mindActivity (R.state a) i) (fun r ↦ R.target i (a+r)) s| ≤
          2*b := by
  let H : ℝ≥0 := ⟨a+h, add_nonneg ha hh⟩
  let c : HorizonTime (H:ℝ) := ⟨a,ha,by change a ≤ a+h; linarith⟩
  let D := R.toFinite H
  let x := pathCoordinate (D.response D.coupledHistory) (.inr (.inl i))
  let w := pathCoordinate D.driver (.inr (.inl i))
  let o : HorizonTime ((H:ℝ)-c) := ⟨0,le_rfl,sub_nonneg.mpr c.property.2⟩
  have hz : shiftPath c x o = mindActivity (R.state a) i := by
    rw [R.shift_activity H c i o]
    change mindActivity (R.state (a+0)) i = _
    rw [add_zero]
  have he := scalar_convolution (sub_nonneg.mpr c.property.2) R.data.activity.ν_pos
    (shiftPath c x) (shiftPath c w) (fun r ↦ R.target i (c+r))
    (R.activity_window_dynamics H c i) (fun r _ ↦ (R.target_bounds i (c+r)).1) hb (by
      intro t
      rw [R.shift_driver H c i t, R.shift_driver H c i o]
      change |R.driver (a+t).toNNReal (.inr (.inl i))-
        R.driver (a+0).toNNReal (.inr (.inl i))| ≤ b
      rw [add_zero]
      exact hw (a+t) ⟨by linarith [t.property.1], by
        have ht := t.property.2
        change (t:ℝ) ≤ a+h-a at ht
        linarith⟩)
  intro s hs
  let t : HorizonTime ((H:ℝ)-c) := ⟨s,hs.1,by change s ≤ a+h-a; linarith [hs.2]⟩
  have he' := he t
  rw [R.shift_activity H c i t, hz] at he'
  exact he'

/-- A scalar convolution keeps the decaying entering error. The envelope
may vary continuously with the actual path's distance from the fixed point. -/
theorem convolution_enclosure {ν t x c X : ℝ} (hν : 0 < ν) (ht : 0 ≤ t)
    (f F : ℝ → ℝ) (hf : IntervalIntegrable f volume 0 t)
    (hF : IntervalIntegrable F volume 0 t) (hx : |x - c| ≤ X)
    (he : ∀ᵐ s ∂volume, s ∈ Icc 0 t → |f s - c| ≤ F s) :
    |expConv ν x f t-c| ≤ expConv ν X F t := by
  have hid : expConv ν x f t-c =
      Real.exp (-ν*t)*(x-c)+ν*∫ s in (0:ℝ)..t, Real.exp (-ν*(t-s))*(f s-c) := by
    rw [expConv_eq]
    rw [show (fun s ↦ Real.exp (-ν*(t-s))*(f s-c)) =
      (fun s ↦ Real.exp (-ν*(t-s))*f s-Real.exp (-ν*(t-s))*c) by funext s; ring]
    rw [intervalIntegral.integral_sub
      (f := fun s ↦ Real.exp (-ν*(t-s))*f s)
      (g := fun s ↦ Real.exp (-ν*(t-s))*c)
      (hf.continuousOn_mul (by fun_prop))
      ((by fun_prop : Continuous fun s ↦ Real.exp (-ν*(t-s))*c).intervalIntegrable _ _)]
    rw [intervalIntegral.integral_mul_const]
    have hi := expKernel_integral hν t
    linear_combination c * hi
  have hi : |∫ s in (0:ℝ)..t, Real.exp (-ν*(t-s))*(f s-c)| ≤
      ∫ s in (0:ℝ)..t, Real.exp (-ν*(t-s))*F s := by
    apply (intervalIntegral.abs_integral_le_integral_abs ht).trans
    apply intervalIntegral.integral_mono_ae_restrict ht
      (((hf.sub intervalIntegrable_const).continuousOn_mul (by fun_prop)).abs)
      (hF.continuousOn_mul (by fun_prop))
    filter_upwards [ae_restrict_of_ae he, ae_restrict_mem measurableSet_Icc] with s hs hst
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul_of_nonneg_left (hs hst) (Real.exp_pos _).le
  rw [hid, expConv_eq]
  apply (abs_add_le _ _).trans
  rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_pos hν]
  exact add_le_add (mul_le_mul_of_nonneg_left hx (Real.exp_pos _).le)
    (mul_le_mul_of_nonneg_left hi hν.le)

/-- The old finite-query error on the original physical run. Its target
condition is the local coefficient estimate, later discharged by the full
relation cap and computed frozen matrix. -/
theorem query_enclosure (R : PhysicalGlobalData N n T Λ)
    {a h d L b X : ℝ} (ha : 0 ≤ a) (hh : 0 ≤ h) (hd : 0 ≤ d)
    (hL0 : 0 ≤ L) (hL : L < 1) (hb : 0 ≤ b) (hX : 0 ≤ X) (y : Fin N → ℝ)
    (hstart : ∀ i, |mindActivity (R.state a) i - y i| ≤ X)
    (hnoise : ∀ r ∈ Icc a (a + h), ∀ i,
      |R.driver r.toNNReal (.inr (.inl i)) - R.driver a.toNNReal (.inr (.inl i))| ≤ b)
    (htarget : ∀ r ∈ Ioc a (a + h), ∀ i,
      |R.target i r - y i| ≤ d + L * ‖fun j ↦ mindActivity (R.state r) j - y j‖) :
    ∀ t ∈ Icc 0 h, ∀ i,
      |mindActivity (R.state (a+t)) i-y i| ≤
        X*Real.exp (-R.data.activity.ν*(1-L)*t)+(d+4*b)/(1-L) := by
  let φ := fun r ↦ ‖fun j ↦ mindActivity (R.state (a+r)) j-y j‖
  have hφ : Continuous φ := by unfold φ mindActivity; fun_prop
  have he : ∀ t ∈ Icc 0 h, φ t ≤
      expConv R.data.activity.ν X (fun r ↦ d+L*φ r) t+2*b := by
    intro t ht
    have hF : Continuous fun r ↦ d+L*φ r := by fun_prop
    have hnon : 0 ≤ expConv R.data.activity.ν X (fun r ↦ d+L*φ r) t := by
      unfold expConv
      exact mul_nonneg (Real.exp_pos _).le (add_nonneg hX
        (mul_nonneg R.data.activity.ν_pos.le (intervalIntegral.integral_nonneg ht.1
          fun r _ ↦ mul_nonneg (Real.exp_pos _).le (add_nonneg hd (mul_nonneg hL0 (norm_nonneg
            _))))))
    apply (pi_norm_le_iff_of_nonneg (add_nonneg hnon (by positivity))).mpr
    intro i
    have hsub : uIcc a (a+t) ⊆ uIcc 0 (a+t) := by
      rw [uIcc_of_le (le_add_of_nonneg_right ht.1), uIcc_of_le (add_nonneg ha ht.1)]
      exact Icc_subset_Icc ha le_rfl
    have hfi : IntervalIntegrable (fun r ↦ R.target i (a+r)) volume 0 t := by
      have hi := ((R.target_integrable i (add_nonneg ha ht.1)).mono_set hsub).comp_add_left a
      simpa only [sub_self, add_sub_cancel_left] using hi
    have hc := convolution_enclosure R.data.activity.ν_pos ht.1 _ _ hfi
      (hF.intervalIntegrable _ _) (hstart i) (by
        filter_upwards [show ∀ᵐ r : ℝ ∂volume, r ≠ 0 by simp [ae_iff]] with r hr hrs
        exact htarget (a+r) ⟨by have hp : 0 < r := lt_of_le_of_ne hrs.1 hr.symm; linarith,
          by linarith [hrs.2,ht.2]⟩ i)
    have hn := activity_convolution_from R i ha hh hb (fun r hr ↦ hnoise r hr i) t ht
    change |mindActivity (R.state (a+t)) i-y i| ≤ _
    exact (abs_sub_le _ (expConv R.data.activity.ν (mindActivity (R.state a) i)
      (fun r ↦ R.target i (a+r)) t) _).trans (by linarith)
  have hc := convolution_contract R.data.activity.ν_pos hL0 hd hL hb hh φ hφ he
  intro t ht i
  exact (show |mindActivity (R.state (a+t)) i-y i| ≤ φ t from
    by simpa only [Real.norm_eq_abs] using
      norm_le_pi_norm (fun j ↦ mindActivity (R.state (a+t)) j-y j) i).trans (hc t ht)

end
end MindFormal.PageReductions.Query

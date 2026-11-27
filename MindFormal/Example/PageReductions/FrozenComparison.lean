import MindFormal.Example.PageReductions.FrozenBounds
import MindFormal.Example.PageReductions.QueryWindow
set_option linter.style.header false

/-! TR3's path comparison, retaining the entering blank error and the
original continuing physical trajectory. -/
namespace MindFormal.PageReductions.Query
noncomputable section
open Set MeasureTheory
variable {N n : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ]

theorem convolution_difference {ν t u v X : ℝ} (hν : 0 < ν) (ht : 0 ≤ t)
    (f g F : ℝ → ℝ) (hf : IntervalIntegrable f volume 0 t)
    (hg : IntervalIntegrable g volume 0 t) (hF : IntervalIntegrable F volume 0 t)
    (hu : |u - v| ≤ X)
    (he : ∀ᵐ s ∂volume, s ∈ Icc 0 t → |f s - g s| ≤ F s) :
    |expConv ν u f t-expConv ν v g t| ≤ expConv ν X F t := by
  have hid : expConv ν u f t-expConv ν v g t = expConv ν (u-v) (f-g) t := by
    simp only [expConv]
    rw [show (fun r ↦ Real.exp (ν*r)*(f-g) r) =
      (fun r ↦ Real.exp (ν*r)*f r-Real.exp (ν*r)*g r) by funext r; simp; ring]
    rw [intervalIntegral.integral_sub
      (hf.continuousOn_mul (by fun_prop)) (hg.continuousOn_mul (by fun_prop))]
    ring
  rw [hid]
  simpa only [sub_zero,Pi.sub_apply] using
    convolution_enclosure (c := 0) (x := u-v) hν ht (f-g) F (hf.sub hg) hF (by simpa using hu)
      (by simpa only [sub_zero,Pi.sub_apply] using he)

/-- An integral comparison path suffices; no derivative of the reflected
actual path and no independent restart of its state is introduced. -/
theorem frozen_enclosure (R : PhysicalGlobalData N n T Λ)
    {a h d L b δ : ℝ} (ha : 0 ≤ a) (hh : 0 ≤ h) (hd : 0 ≤ d)
    (hL0 : 0 ≤ L) (hL : L < 1) (hb : 0 ≤ b) (hδ : 0 ≤ δ)
    (F : (Fin N → ℝ) → Fin N → ℝ) (hF : Continuous F)
    (x : C(ℝ, Fin N → ℝ))
    (he : ∀ t ∈ Icc 0 h, ∀ i,
      x t i = expConv R.data.activity.ν 0 (fun r ↦ F (x r) i) t)
    (hstart : ∀ i, |mindActivity (R.state a) i| ≤ δ)
    (hnoise : ∀ r ∈ Icc a (a + h), ∀ i,
      |R.driver r.toNNReal (.inr (.inl i)) - R.driver a.toNNReal (.inr (.inl i))| ≤ b)
    (htarget : ∀ r ∈ Ioc a (a + h), ∀ i,
      |R.target i r - F (x (r - a)) i| ≤
        d + L * ‖fun j ↦ mindActivity (R.state r) j - x (r - a) j‖) :
    ∀ t ∈ Icc 0 h, ∀ i,
      |mindActivity (R.state (a+t)) i-x t i| ≤ δ+(d+4*b)/(1-L) := by
  let φ := fun r ↦ ‖fun j ↦ mindActivity (R.state (a+r)) j-x r j‖
  have hφ : Continuous φ := by unfold φ mindActivity; fun_prop
  have hhyp : ∀ t ∈ Icc 0 h, φ t ≤
      expConv R.data.activity.ν δ (fun r ↦ d+L*φ r) t+2*b := by
    intro t ht
    have henv : Continuous fun r ↦ d+L*φ r := by fun_prop
    have hnon : 0 ≤ expConv R.data.activity.ν δ (fun r ↦ d+L*φ r) t := by
      unfold expConv
      exact mul_nonneg (Real.exp_pos _).le (add_nonneg hδ
        (mul_nonneg R.data.activity.ν_pos.le (intervalIntegral.integral_nonneg ht.1
          fun r _ ↦ mul_nonneg (Real.exp_pos _).le
            (add_nonneg hd (mul_nonneg hL0 (norm_nonneg _))))))
    apply (pi_norm_le_iff_of_nonneg (add_nonneg hnon (by positivity))).mpr
    intro i
    have hsub : uIcc a (a+t) ⊆ uIcc 0 (a+t) := by
      rw [uIcc_of_le (le_add_of_nonneg_right ht.1),uIcc_of_le (add_nonneg ha ht.1)]
      exact Icc_subset_Icc ha le_rfl
    have hfi : IntervalIntegrable (fun r ↦ R.target i (a+r)) volume 0 t := by
      have hi := ((R.target_integrable i (add_nonneg ha ht.1)).mono_set hsub).comp_add_left a
      simpa only [sub_self,add_sub_cancel_left] using hi
    have hc := convolution_difference (u := mindActivity (R.state a) i) (v := 0) (X := δ)
      R.data.activity.ν_pos ht.1
      (fun r ↦ R.target i (a+r)) (fun r ↦ F (x r) i) (fun r ↦ d+L*φ r)
      hfi (((continuous_apply i).comp (hF.comp x.continuous)).intervalIntegrable 0 t)
      (henv.intervalIntegrable 0 t) (by simpa using hstart i) (by
        filter_upwards [show ∀ᵐ r : ℝ ∂volume, r ≠ 0 by simp [ae_iff]] with r hr hrs
        have hs : a+r ∈ Ioc a (a+h) :=
          ⟨by have hp := lt_of_le_of_ne hrs.1 hr.symm; linarith, by linarith [hrs.2,ht.2]⟩
        simpa only [add_sub_cancel_left] using htarget (a+r) hs i)
    have hn := activity_convolution_from R i ha hh hb (fun r hr ↦ hnoise r hr i) t ht
    change |mindActivity (R.state (a+t)) i-x t i| ≤ _
    rw [he t ht i]
    exact (abs_sub_le _ (expConv R.data.activity.ν (mindActivity (R.state a) i)
      (fun r ↦ R.target i (a+r)) t) _).trans (by linarith)
  have hc := convolution_contract R.data.activity.ν_pos hL0 hd hL hb hh φ hφ hhyp
  intro t ht i
  have hi : |mindActivity (R.state (a+t)) i-x t i| ≤ φ t := by
    simpa only [Real.norm_eq_abs] using
      norm_le_pi_norm (fun j ↦ mindActivity (R.state (a+t)) j-x t j) i
  have he1 : Real.exp (-R.data.activity.ν*(1-L)*t) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr R.data.activity.ν_pos.le)
        (by linarith)) ht.1)
  have he2 := mul_le_mul_of_nonneg_left he1 hδ
  linarith [hi.trans (hc t ht)]

end
end MindFormal.PageReductions.Query

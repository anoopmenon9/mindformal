import MindFormal.Example.A640SharedReports.TrainingSystem
import MindFormal.Example.PageReductions.QueryWindow

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A640SharedReports.Source
noncomputable section
open Set MeasureTheory A595Carried PageReductions.Query
open scoped NNReal BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

variable {floor:Bool} {H:ℝ≥0} (R:LearningReference (comparisonData floor) H)

theorem ref_activity_conv (hstart:R.start.val=0) (i:Fin 3) {t:ℝ} (ht:t∈Icc (0:ℝ) H):
    refX R t i=expConv (comparisonData floor).activity.ν 0 (R.target i) t:=by
  change refState R t (.inr (.inl i))=_
  rw [refState_at R ht,learningReference_activity_convolution R i ⟨t,ht⟩,hstart,expConv_eq]
  simp only [Pi.zero_apply,mul_zero,zero_add]

theorem ref_activity_from (i:Fin 3) {a t:ℝ} (ha:0≤a) (ht:0≤t) (hH:a+t≤H):
    refX R (a+t) i=expConv (comparisonData floor).activity.ν (refX R a i)
      (fun s ↦ R.target i (a+s)) t:=by
  have hh:=learningReference_activity_shift R i ha (by linarith : a≤a+t) hH
  change refX R (a+t) i=_ at hh
  rw [hh,expConv_eq]
  congr 1
  · congr 1; ring
  · congr 1
    calc
      _ = ∫ s in 0..t,Real.exp (-(comparisonData floor).activity.ν*((a+t)-(a+s)))*
          R.target i (a+s):=by
        rw [intervalIntegral.integral_comp_add_left
          (fun s ↦ Real.exp (-(comparisonData floor).activity.ν*((a+t)-s))*R.target i s) a]
        simp only [add_zero]
      _ = _:=by
        apply intervalIntegral.integral_congr
        intro s _
        dsimp only
        congr 3
        ring

theorem ref_trace_from (hstart:R.start.val=0) (i:Fin 3) {a t:ℝ}
    (ha:0≤a) (ht:0≤t) (hH:a+t≤H):
    refR R (a+t) i=expConv 1000000 (refR R a i) (fun s ↦ refX R (a+s) i) t:=by
  rw [ref_trace R hstart i ⟨add_nonneg ha ht,hH⟩]
  rw [expConv_restart (fun s ↦ refX R s i)
    (((continuous_apply i).comp (refX_continuous R)).intervalIntegrable 0 a)
    (((continuous_apply i).comp (refX_continuous R)).intervalIntegrable a (a+t))]
  rw [← ref_trace R hstart i ⟨ha,by linarith⟩]

/-- A deterministic finite comparison retains its actual entering state
at every cut. Its full pool target is the sole local enclosure hypothesis. -/
theorem ref_query_enclosure {a h d L X:ℝ} (ha:0≤a) (hh:0≤h) (hH:a+h≤H)
    (hd:0≤d) (hL0:0≤L) (hL:L<1) (hX:0≤X) (y:Fin 3→ℝ)
    (hstart:∀ i,|refX R a i-y i|≤X)
    (htarget:∀ r∈Ioo a (a+h),∀ i,
      |R.target i r-y i|≤d+L*‖fun j ↦ refX R r j-y j‖):
    ∀ t∈Icc 0 h,∀ i,|refX R (a+t) i-y i|≤
      X*Real.exp (-(comparisonData floor).activity.ν*(1-L)*t)+d/(1-L):=by
  let φ:ℝ→ℝ:=fun t ↦ ‖fun j ↦ refX R (a+t) j-y j‖
  have hφ:Continuous φ:=by
    have hxc:=refX_continuous R
    dsimp [φ];fun_prop
  have he:∀ t∈Icc 0 h,φ t≤expConv (comparisonData floor).activity.ν X
      (fun s ↦ d+L*φ s) t+2*0:=by
    intro t ht
    have hfc:Continuous (fun s ↦ d+L*φ s):=by fun_prop
    have hfi (i:Fin 3):IntervalIntegrable (fun s ↦ R.target i (a+s)) volume 0 t:=by
      have hi:=((learningReference_target_integrable R i).mono_set
        (show uIcc a (a+t)⊆uIcc 0 (H:ℝ) by
          rw [uIcc_of_le (by linarith [ht.1] : a≤a+t),uIcc_of_le H.coe_nonneg]
          exact Icc_subset_Icc ha (by linarith [ht.2]))).comp_add_left a
      simpa only [sub_self,add_sub_cancel_left] using hi
    have hnon:0≤expConv (comparisonData floor).activity.ν X (fun s ↦ d+L*φ s) t:=by
      unfold expConv
      exact mul_nonneg (Real.exp_pos _).le (add_nonneg hX
        (mul_nonneg (comparisonData floor).activity.ν_pos.le
          (intervalIntegral.integral_nonneg ht.1 (fun s _ ↦
            mul_nonneg (Real.exp_pos _).le (add_nonneg hd (mul_nonneg hL0 (norm_nonneg _)))))))
    apply (pi_norm_le_iff_of_nonneg (by simpa using hnon)).mpr
    intro i
    rw [Real.norm_eq_abs]
    rw [ref_activity_from R i ha ht.1 (by linarith [ht.2])]
    have hc:=convolution_enclosure (comparisonData floor).activity.ν_pos ht.1
      (fun s ↦ R.target i (a+s)) (fun s ↦ d+L*φ s) (hfi i)
      (hfc.intervalIntegrable 0 t) (hstart i) (by
        filter_upwards [show ∀ᵐ s:ℝ ∂volume,s≠0 by simp [ae_iff],
          show ∀ᵐ s:ℝ ∂volume,s≠t by simp [ae_iff]] with s hs hstn hst
        exact htarget (a+s) ⟨by have hp:0<s:=lt_of_le_of_ne hst.1 hs.symm;linarith,
          by have hp:s<t:=lt_of_le_of_ne hst.2 hstn;linarith [ht.2]⟩ i)
    simpa only [mul_zero,add_zero] using hc
  have hc:=convolution_contract (comparisonData floor).activity.ν_pos hL0 hd hL
    (le_rfl : (0:ℝ)≤0) hh φ hφ he
  intro t ht i
  have hp:=norm_le_pi_norm (fun j ↦ refX R (a+t) j-y j) i
  rw [Real.norm_eq_abs] at hp
  exact hp.trans (by simpa only [mul_zero,add_zero] using hc t ht)

end
end MindFormal.A640SharedReports.Source

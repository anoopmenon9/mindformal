import MindFormal.Tools.ReceiptTiming.ScalarVariation
import MindFormal.Tools.ReceiptTiming.KernelPerturbation

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.ReceiptTiming
noncomputable section
open Set MeasureTheory
open scoped Topology

variable {I : Type*} [Fintype I]

/-- A bounded diagonal propagator converts the complete coupled error into
an L1 perturbation estimate. Its bound is uniform over the later horizon. -/
theorem diagonal_perturbation {H M B δ : ℝ} (hH : 0 ≤ H)
    (hM : 0 ≤ M) (hB : 0 ≤ B) (hδ : 0 ≤ δ)
    (a d : ℝ → I → ℝ) (z : ℝ → I → ℝ) (k : ℝ → ℝ)
    (ha : Continuous a) (hd : Continuous d) (hz : Continuous z) (hk : Continuous k)
    (hz0 : z 0=0)
    (hz' : ∀ t ∈ Ioo 0 H,∀ i,
      HasDerivAt (fun t ↦ z t i) (a t i*z t i+d t i) t)
    (hprop : ∀ s t : ℝ,0 ≤ s → s ≤ t → t ≤ H → ∀ i,
      Real.exp ((∫ u in (0:ℝ)..t,a u i)-(∫ u in (0:ℝ)..s,a u i)) ≤ M)
    (hk0 : ∀ t ∈ Icc 0 H,0 ≤ k t)
    (hki : (∫ t in (0:ℝ)..H,k t) ≤ δ)
    (hdb : ∀ t ∈ Icc 0 H,∀ i,|d t i| ≤ k t*(‖z t‖+B)) :
    ∀ t ∈ Icc 0 H,‖z t‖ ≤ M*B*δ*Real.exp (M*δ) := by
  have hineq (t : ℝ) (ht : t ∈ Icc 0 H) :
      ‖z t‖ ≤ 0+M*(∫ s in (0:ℝ)..t,k s*(‖z s‖+B)) := by
    have hint0 : 0 ≤ ∫ s in (0:ℝ)..t,k s*(‖z s‖+B) :=
      intervalIntegral.integral_nonneg ht.1 (fun s hs ↦
        mul_nonneg (hk0 s ⟨hs.1,hs.2.trans ht.2⟩)
          (add_nonneg (norm_nonneg _) hB))
    apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    intro i
    have hai : Continuous (fun u ↦ a u i) := (continuous_apply i).comp ha
    have hdi : Continuous (fun u ↦ d u i) := (continuous_apply i).comp hd
    have hzi : Continuous (fun u ↦ z u i) := (continuous_apply i).comp hz
    have hv := scalar_variation ht.1 (fun u ↦ a u i) (fun u ↦ d u i)
      (fun u ↦ z u i) hai hdi hzi
      (fun u hu ↦ hz' u ⟨hu.1,hu.2.trans_le ht.2⟩ i)
    have hz0i : z 0 i=0 := congrFun hz0 i
    rw [hz0i,mul_zero,zero_add] at hv
    rw [Real.norm_eq_abs,hv]
    apply (intervalIntegral.abs_integral_le_integral_abs ht.1).trans
    simp only [zero_add]
    rw [← intervalIntegral.integral_const_mul]
    have hAc : Continuous (fun s : ℝ ↦ ∫ u in (0:ℝ)..s,a u i) :=
      continuous_iff_continuousAt.mpr (fun s ↦
        (intervalIntegral.integral_hasDerivAt_right (hai.intervalIntegrable 0 s)
          hai.stronglyMeasurable.stronglyMeasurableAtFilter hai.continuousAt).continuousAt)
    apply intervalIntegral.integral_mono_on (μ:=volume) ht.1
      ((Real.continuous_exp.comp (continuous_const.sub hAc)).mul hdi |>.abs
        |>.intervalIntegrable 0 t)
      ((hk.mul (hz.norm.add_const B)).const_mul M |>.intervalIntegrable 0 t)
    intro s hs
    change |Real.exp ((∫ u in (0:ℝ)..t,a u i)-
      (∫ u in (0:ℝ)..s,a u i))*d s i| ≤ M*(k s*(‖z s‖+B))
    rw [abs_mul,abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul (hprop s t hs.1 hs.2 ht.2 i)
      (hdb s ⟨hs.1,hs.2.trans ht.2⟩ i) (abs_nonneg _) hM
  have hh := kernel_perturbation hH hM hB (le_refl (0:ℝ)) hδ
    k (fun t ↦ ‖z t‖) hk hz.norm hk0 hki hineq
  simpa only [zero_add] using hh

end
end MindFormal.ReceiptTiming

import MindFormal.Tools.ReceiptTiming.Timing
import MindFormal.Tools.StieltjesTimeIntegral

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.ReceiptTiming
noncomputable section
open Set MeasureTheory Filter Topology
open scoped BigOperators NNReal

/-- The integral of a continuous original aggregate driver against an adapted
C¹ finite-variation factor, in integration-by-parts form. The next theorem
identifies it with left endpoint sums on the same original path. -/
def transportedInnovation (w m : ℝ → ℝ) (H : ℝ) : ℝ :=
  w H*m H-w 0*m 0-∫ t in (0:ℝ)..H, deriv w t*m t

theorem transportedInnovation_left_sums (H : ℝ≥0) (w w' m : ℝ → ℝ)
    (hw' : ContinuousOn w' (Icc 0 (H:ℝ)))
    (hw : ∀ t ∈ Icc 0 (H:ℝ), HasDerivAt w (w' t) t)
    (hm : ContinuousOn m (Icc 0 (H:ℝ))) :
    Tendsto (fun n ↦ ∑ k ∈ Finset.range n,
      w (MathFin.QuadraticVariationL2.unifPart H n k) *
        (m (MathFin.QuadraticVariationL2.unifPart H n (k+1)) -
          m (MathFin.QuadraticVariationL2.unifPart H n k))) atTop
      (𝓝 (transportedInnovation w m H)) := by
  have hr := StieltjesParts.regularity_of_hasDerivAt H w w' hw' hw
  have hmc : ContinuousOn (fun t : ℝ≥0 ↦ m t) (Icc 0 H) :=
    hm.comp NNReal.continuous_coe.continuousOn (fun t ht ↦ ⟨t.coe_nonneg,ht.2⟩)
  have hl := StieltjesParts.tendsto_left_sums_local H (fun t ↦ w t) (fun t ↦ m t)
    hr.2 hr.1 hmc
  rw [StieltjesParts.localIntegral_eq_intervalIntegral_of_hasDerivAt H w w'
    (fun t ↦ m t) hw' hw hmc] at hl
  convert hl using 1
  unfold transportedInnovation
  simp only [NNReal.coe_zero]
  apply congrArg nhds
  apply congrArg (fun z : ℝ ↦ w H*m H-w 0*m 0-z)
  apply intervalIntegral.integral_congr
  intro t ht
  have ht' : t ∈ Icc 0 (H:ℝ) := by simpa [uIcc_of_le H.coe_nonneg] using ht
  dsimp only
  rw [(hw t ht').deriv,Real.toNNReal_of_nonneg ht'.1]
  simp only [NNReal.coe_mk]
  ring

/-- Local product adapter for an actual integral equation, using only the
aggregate innovation. The original source set is unrestricted. -/
theorem weighted_integral_equation {H : ℝ} (w v b m : ℝ → ℝ)
    (hw : AbsolutelyContinuousOnInterval w 0 H)
    (hb : IntervalIntegrable b volume 0 H)
    (hm : ContinuousOn m (uIcc 0 H))
    (heq : ∀ t ∈ uIcc 0 H,
      v t-v 0 = (∫ s in (0:ℝ)..t,b s)+(m t-m 0)) :
    w H*v H-w 0*v 0 =
      (∫ t in (0:ℝ)..H,w t*b t+deriv w t*v t) + transportedInnovation w m H := by
  let y : ℝ → ℝ := fun t ↦ v 0-m 0+∫ s in (0:ℝ)..t,b s
  have hy : AbsolutelyContinuousOnInterval y 0 H := by
    exact (LipschitzWith.const (v 0-m 0)).lipschitzOnWith.absolutelyContinuousOnInterval.add
      (hb.absolutelyContinuousOnInterval_intervalIntegral (by simp))
  have hyval : ∀ t ∈ uIcc 0 H, y t = v t-m t := by
    intro t ht
    dsimp [y]
    linarith [heq t ht]
  have hvc : ContinuousOn v (uIcc 0 H) :=
    (hy.continuousOn.add hm).congr (fun t ht ↦ by
      change v t = y t+m t
      rw [hyval t ht]
      ring)
  have hp := hw.integral_mul_deriv_eq_deriv_mul hy
  have ha : (∫ t in (0:ℝ)..H,w t*deriv y t) = ∫ t in (0:ℝ)..H,w t*b t := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [hb.ae_hasDerivAt_integral] with t ht htH
    have ht' := uIoc_subset_uIcc htH
    rw [((ht ht' 0 (by simp)).const_add (v 0-m 0)).deriv]
  have hb' : (∫ t in (0:ℝ)..H,deriv w t*y t) =
      (∫ t in (0:ℝ)..H,deriv w t*v t) - ∫ t in (0:ℝ)..H,deriv w t*m t := by
    rw [← intervalIntegral.integral_sub
      (hw.intervalIntegrable_deriv.mul_continuousOn hvc)
      (hw.intervalIntegrable_deriv.mul_continuousOn hm)]
    apply intervalIntegral.integral_congr
    intro t ht
    dsimp only
    rw [hyval t ht]
    ring
  rw [ha,hb',hyval H (by simp),hyval 0 (by simp)] at hp
  rw [intervalIntegral.integral_add
    (hb.continuousOn_mul hw.continuousOn)
    (hw.intervalIntegrable_deriv.mul_continuousOn hvc)]
  unfold transportedInnovation
  linarith

end
end MindFormal.ReceiptTiming

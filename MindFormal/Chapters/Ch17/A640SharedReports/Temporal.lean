import MindTag
import MindFormal.Tools.A640SharedReports.Temporal

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.A640SharedReports.Temporal
noncomputable section
open Set Filter MeasureTheory
open scoped Topology

/-- KM1.5. P: one represented value-kind forecast in the declared held
coefficient temporal comparison, its conditional delivery and identical
scaled/shifted short delivery shapes. H: literal zero conditional TD
residual, continuity at entry, terminal discounted forecast zero, positive
scales/horizon and positive total shape delivery. Steps: none. C: the
discounted delivery representation, exact ratio, strict later-choice
threshold and its monotonicity. The score comparison is made only at an
order-preserving read. Actual release, eligibility, rivals and deadlines
still need their own native race tests; no acquisition is presumed here. -/
@[clause "19.28" 17]
theorem result_19_28_17_L642 (forecast κ dforecast:ℝ→ℝ) {τ L R0 R1 d0 d1:ℝ} (φ:ℝ→ℝ)
    (hτ:0<τ) (hcont:ContinuousWithinAt forecast (Ici 0) 0)
    (hderiv:∀ t∈Ioi (0:ℝ),HasDerivAt forecast (dforecast t) t)
    (hresidual:∀ t∈Ioi (0:ℝ),κ t+dforecast t-forecast t/τ=0)
    (hκ:∀ t∈Ioi (0:ℝ),0 ≤ κ t)
    (hterminal:Tendsto (fun t ↦ Real.exp (-t/τ)*forecast t) atTop (𝓝 0))
    (hR0:0<R0) (hR1:0<R1) (hd0:0 ≤ d0) (hd1:0 ≤ d1) (hL:0<L)
    (hm:Measurable φ) (hn:∀ t,0 ≤ φ t) (hb:∃ M:ℝ,∀ t,φ t ≤ M)
    (hs:∀ t,t∉Icc (0:ℝ) L → φ t=0) (hdelivery:0<∫ t,φ t)
    (hlater:d0<d1) (hlarger:R0<R1) :
    (IntegrableOn (fun t ↦ Real.exp (-t/τ)*κ t) (Ioi 0) ∧
      forecast 0=∫ t in Ioi (0:ℝ),Real.exp (-t/τ)*κ t) ∧
    deliveryValue φ τ R1 d1/deliveryValue φ τ R0 d0=
      (R1/R0)*Real.exp (-(d1-d0)/τ) ∧
    (deliveryValue φ τ R0 d0<deliveryValue φ τ R1 d1 ↔ (d1-d0)/Real.log (R1/R0)<τ) ∧
    StrictMonoOn (fun τ ↦ deliveryValue φ τ R1 d1/deliveryValue φ τ R0 d0) (Ioi 0) ∧
    (∀ score:ℝ→ℝ,StrictMono score →
      (score (deliveryValue φ τ R0 d0)<score (deliveryValue φ τ R1 d1) ↔
        (d1-d0)/Real.log (R1/R0)<τ)) := by
  have ho:∀ t∈Ioi (0:ℝ),HasDerivAt forecast (forecast t/τ-κ t) t:=by
    intro t ht
    convert hderiv t ht using 1
    linarith [hresidual t ht]
  have hv:=later_value_iff hτ hR0 hR1 hd0 hd1 hL hm hn hb hs hdelivery hlater hlarger
  exact ⟨prediction_integral τ forecast κ hcont ho hκ hterminal,
    shifted_shape_ratio hτ hR0 hR1 hd0 hd1 hL hm hn hb hs hdelivery,hv,
    value_ratio_strictMonoOn hR0 hR1 hd0 hd1 hL hm hn hb hs hdelivery hlater,
    fun score hscore ↦ hscore.lt_iff_lt.trans hv⟩

end
end MindFormal.A640SharedReports.Temporal

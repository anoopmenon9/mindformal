import MindFormal.Tools.ReceiptTiming.Fundamental

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.ReceiptTiming
noncomputable section
open Set MeasureTheory Filter Topology
open scoped NNReal BigOperators

/-- An interior ODE suffices for identification on a closed horizon. A C1
extension is constructed by integrating the continuous velocity; this removes
the harmless kinks of the selected constant extension at the endpoints. -/
theorem transportedInnovation_left_sums_interior (H : ℝ≥0) (w g m : ℝ → ℝ)
    (hw : Continuous w) (hg : Continuous g)
    (hd : ∀ t ∈ Ioo 0 (H:ℝ),HasDerivAt w (g t) t)
    (hm : ContinuousOn m (Icc 0 (H:ℝ))) :
    Tendsto (fun n ↦ ∑ k ∈ Finset.range n,
      w (MathFin.QuadraticVariationL2.unifPart H n k) *
        (m (MathFin.QuadraticVariationL2.unifPart H n (k+1))-
          m (MathFin.QuadraticVariationL2.unifPart H n k))) atTop
      (𝓝 (transportedInnovation w m H)) := by
  let W := fun t ↦ w 0+∫ s in (0:ℝ)..t,g s
  have hdW (t : ℝ) : HasDerivAt W (g t) t := by
    exact ((intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable 0 t)
      hg.stronglyMeasurable.stronglyMeasurableAtFilter hg.continuousAt).const_add (w 0))
  have hW (t : ℝ) (ht : t ∈ Icc 0 (H:ℝ)) : W t=w t := by
    have hh := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1 hw.continuousOn
      (fun s hs ↦ hd s ⟨hs.1,hs.2.trans_le ht.2⟩) (hg.intervalIntegrable 0 t)
    dsimp [W]
    linarith
  have hi : transportedInnovation W m H=transportedInnovation w m H := by
    unfold transportedInnovation
    rw [hW H ⟨H.coe_nonneg,le_rfl⟩,hW 0 ⟨le_rfl,H.coe_nonneg⟩]
    congr 1
    apply intervalIntegral.integral_congr_Ioo_of_le H.coe_nonneg
    intro t ht
    dsimp only
    rw [(hdW t).deriv,(hd t ht).deriv]
  have hh := transportedInnovation_left_sums H W g m hg.continuousOn
    (fun t _ ↦ hdW t) hm
  rw [hi] at hh
  convert hh using 1
  funext n
  apply Finset.sum_congr rfl
  intro k hk
  rw [hW _ ⟨NNReal.coe_nonneg _,by
    exact_mod_cast MathFin.ItoIntegralBrownian.unifPart_le_T
      (Finset.mem_range.mp hk).le⟩]

variable {I : Type*} [Fintype I]

/-- The factor is the inverse at each left endpoint. This identifies its
integral against the original continuous aggregate innovation, irrespective
of whether that innovation was formed from finite or countable source rows. -/
theorem FundamentalPair.original_left_sums {H : ℝ≥0} {L : ℝ → I → I → ℝ}
    (F : FundamentalPair H L) (hL : Continuous L) (m : ℝ → I → ℝ)
    (hm : Continuous m) (i j : I) :
    Tendsto (fun n ↦ ∑ k ∈ Finset.range n,
      F.V (MathFin.QuadraticVariationL2.unifPart H n k) i j *
        (m (MathFin.QuadraticVariationL2.unifPart H n (k+1)) j-
          m (MathFin.QuadraticVariationL2.unifPart H n k) j)) atTop
      (𝓝 (transportedInnovation (fun t ↦ F.V t i j) (fun t ↦ m t j) H)) := by
  have hVc := F.continuous_V
  apply transportedInnovation_left_sums_interior H _
    (fun t ↦ -matrixCompose (F.V t) (L t) i j) _
  · fun_prop
  · unfold matrixCompose
    fun_prop
  · exact fun t ht ↦ F.ode_V t ht i j
  · fun_prop

end
end MindFormal.ReceiptTiming

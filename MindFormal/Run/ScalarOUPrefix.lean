import MindFormal.Tools.ScalarOU
import MindFormal.Run.PhysicalRestart
set_option linter.style.header false

namespace MindFormal
noncomputable section
open Set MeasureTheory
open scoped NNReal

/-- 02.20 / SE1, B6 horizon compatibility. A scalar reflected OU equation
with H>=0, rate>=0, arbitrary target and continuous driver restricts to
the same equation on each closed prefix. The regulator and its floor
support are restricted, and ordinary drift integrals agree on the prefix.
This is a pathwise statement for constant additive innovations. -/
theorem scalarDynamics_OU_prefix {H target : ℝ} (hH : 0 ≤ H) (ν : ℝ≥0)
    (x w : C(HorizonTime H, ℝ))
    (hx : ScalarDynamics hH x w (fun r ↦ ν * (target - x.IccExtend hH r)))
    (a : HorizonTime H) :
    ScalarDynamics a.property.1 (prefixPath a x) (prefixPath a w)
      (fun r ↦ ν*(target-(prefixPath a x).IccExtend a.property.1 r)) := by
  obtain ⟨k,hk0,hkm,hkf,hke⟩ := hx.regulator
  refine ⟨(by fun_prop : Continuous (fun r ↦ (ν : ℝ)*
    (target-(prefixPath a x).IccExtend a.property.1 r))).intervalIntegrable _ _,
    ⟨prefixPath a k,hk0,?_,?_,?_⟩,?_⟩
  · intro s t hst
    exact hkm hst
  · intro s t hst hp
    apply hkf (prefixTime a s) (prefixTime a t) hst
    intro u hu
    exact hp ⟨u,u.property.1,(show (u : ℝ) ≤ t from hu.2).trans t.property.2⟩ hu
  · intro t
    have hi : (∫ r in (0 : ℝ)..(t : ℝ),
        (ν : ℝ)*(target-(prefixPath a x).IccExtend a.property.1 r)) =
        ∫ r in (0 : ℝ)..(t : ℝ), (ν : ℝ)*(target-x.IccExtend hH r) := by
      apply intervalIntegral.integral_congr
      intro r hr
      rw [uIcc_of_le t.property.1] at hr
      exact congrArg (fun q : ℝ ↦ (ν : ℝ)*(target-q))
        (prefixPath_extend hH a x r ⟨hr.1,hr.2.trans t.property.2⟩)
    rw [hi]
    exact hke (prefixTime a t)
  · intro t
    exact hx.nonnegative (prefixTime a t)

/-- 02.20 / SE1, B6 horizon compatibility of the CONSTRUCTED reflected OU.
For H,rate,start>=0, any target, continuous driver and closed prefix,
restricting the larger solution gives exactly the independently constructed
smaller solution. Two applications of same-innovation order prove equality;
compatibility is not an extra assumption on the solution family. -/
theorem scalarOU_prefix {H start : ℝ} (hH : 0 ≤ H) (ν : ℝ≥0) (target : ℝ)
    (hs : 0 ≤ start) (w : C(HorizonTime H, ℝ)) (a : HorizonTime H) :
    prefixPath a (scalarOU hH ν target start w) =
      scalarOU a.property.1 ν target start (prefixPath a w) := by
  let x := prefixPath a (scalarOU hH ν target start w)
  let y := scalarOU a.property.1 ν target start (prefixPath a w)
  have hx := scalarDynamics_OU_prefix hH ν _ w
    (scalarOU_dynamics hH ν target hs w) a
  have hy := scalarOU_dynamics a.property.1 ν target hs (prefixPath a w)
  have hzero : x ⟨0,le_rfl,a.property.1⟩ = y ⟨0,le_rfl,a.property.1⟩ := by
    exact (scalarOU_initial hH ν target hs w).trans
      (scalarOU_initial a.property.1 ν target hs (prefixPath a w)).symm
  ext t
  apply le_antisymm
  · apply scalar_same_innovation_order a.property.1 x y (prefixPath a w) _ _
      hx hy t hzero.le
    intro s _ hxy
    change (ν : ℝ)*(target-Set.IccExtend a.property.1 x (s : ℝ)) ≤
      ν*(target-Set.IccExtend a.property.1 y (s : ℝ))
    rw [Set.IccExtend_val,Set.IccExtend_val]
    exact mul_le_mul_of_nonneg_left (sub_le_sub_left hxy _) ν.coe_nonneg
  · apply scalar_same_innovation_order a.property.1 y x (prefixPath a w) _ _
      hy hx t hzero.ge
    intro s _ hxy
    change (ν : ℝ)*(target-Set.IccExtend a.property.1 y (s : ℝ)) ≤
      ν*(target-Set.IccExtend a.property.1 x (s : ℝ))
    rw [Set.IccExtend_val,Set.IccExtend_val]
    exact mul_le_mul_of_nonneg_left (sub_le_sub_left hxy _) ν.coe_nonneg

end
end MindFormal

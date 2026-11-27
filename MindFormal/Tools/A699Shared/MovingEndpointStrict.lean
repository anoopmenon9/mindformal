import MindFormal.Tools.A699Shared.MovingScalar
import MindFormal.Tools.A699Shared.LiftLinear
import MindFormal.Tools.A699Shared.FloorStrict
import MindFormal.Tools.A699Shared.SourceLinearShift
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A699Shared
noncomputable section
open Set MeasureTheory ReflectedOU
open scoped NNReal

theorem loadedCompactPath_add_linear (G : ℝ) (H : ℝ≥0)
    (w : C(Icc (0 : ℝ≥0) H, ℝ)) (c : ℝ) :
    loadedCompactPath G H (w + compactLinearPath H c) =
      loadedCompactPath G H w + linearPath H (G * c) := by
  ext t
  change G * ((w _ + c * (t : ℝ)) - (w _ + c * 0)) =
    G * (w _ - w _) + (G * c) * t
  ring

/-- Strict endpoint increase under a linear shift of the Brownian
driver, wherever the lower endpoint is positive. The deterministic
target is arbitrary and merely interval-integrable. -/
theorem moving_endpoint_linear_strict {ν : ℝ≥0} (hν : 0 < ν)
    {G : ℝ} (hG : 0 < G) (H : ℝ≥0) (T : ℝ → ℝ)
    (hT : IntervalIntegrable T volume 0 H) {start : ℝ} (hs : 0 ≤ start)
    (w : C(Icc (0 : ℝ≥0) H, ℝ)) {r s : ℝ} (hrs : r < s)
    (t : HorizonTime (H : ℝ)) (ht : 0 < (t : ℝ))
    (hx : 0 < movingScalar H.coe_nonneg ν T hT start
      (loadedCompactPath G H (w + compactLinearPath H r)) t) :
    movingScalar H.coe_nonneg ν T hT start
      (loadedCompactPath G H (w + compactLinearPath H r)) t <
    movingScalar H.coe_nonneg ν T hT start
      (loadedCompactPath G H (w + compactLinearPath H s)) t := by
  let v (c : ℝ) := loadedCompactPath G H (w + compactLinearPath H c) +
    scalarPrimitive H.coe_nonneg (fun u ↦ ν * T u) (hT.const_mul _)
  have hv0 (c : ℝ) : v c ⟨0, le_rfl, H.coe_nonneg⟩ = 0 := by
    change loadedCompactPath G H _ _ + ∫ u in (0 : ℝ)..0, (ν : ℝ) * T u = 0
    rw [loadedCompactPath_zero, intervalIntegral.integral_same, add_zero]
  have hvs : v s = v r + linearPath H (G * (s - r)) := by
    dsimp only [v]
    rw [loadedCompactPath_add_linear, loadedCompactPath_add_linear]
    ext u
    change _ + (G * s) * (u : ℝ) + _ = _ + (G * r) * (u : ℝ) + _ +
      (G * (s - r)) * u
    ring
  let f := lift H.coe_nonneg (ν : ℝ) (v r) + ContinuousMap.const _ start
  let g := lift H.coe_nonneg (ν : ℝ) (linearPath H (G * (s - r)))
  have hGsr : 0 < G * (s - r) / (ν : ℝ) :=
    div_pos (mul_pos hG (sub_pos.mpr hrs)) hν
  have hg : 0 < g t := by
    rw [show g t = G * (s - r) / (ν : ℝ) * (Real.exp ((ν : ℝ) * t) - 1) from
      lift_linearPath H.coe_nonneg (ne_of_gt (show (0 : ℝ) < ν from hν)) _ t]
    exact mul_pos hGsr (sub_pos.mpr (Real.one_lt_exp_iff.mpr (mul_pos hν ht)))
  have hgm (u : HorizonTime (H : ℝ)) (hut : u < t) : g u < g t := by
    dsimp only [g]
    rw [lift_linearPath H.coe_nonneg (ne_of_gt (show (0 : ℝ) < ν from hν)),
      lift_linearPath H.coe_nonneg (ne_of_gt (show (0 : ℝ) < ν from hν))]
    apply mul_lt_mul_of_pos_left _ hGsr
    exact sub_lt_sub_right (Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_left hut hν)) 1
  have hl (c : ℝ) : movingScalar H.coe_nonneg ν T hT start
      (loadedCompactPath G H (w + compactLinearPath H c)) =
      decay ν (floorReflection (lift H.coe_nonneg ν (v c) + ContinuousMap.const _ start)) :=
    scalarOU_initial_lift H.coe_nonneg ν hs (v c) (hv0 c)
  have hfs : lift H.coe_nonneg (ν : ℝ) (v s) + ContinuousMap.const _ start = f + g := by
    rw [hvs, A630TwoRaces.lift_add]
    ext u
    change _ + _ + start = _ + start + _
    ring
  rw [hl r] at hx
  have hfp : 0 < floorReflection f t :=
    (mul_pos_iff_of_pos_left (Real.exp_pos _)).mp hx
  rw [hl r, hl s, hfs]
  exact mul_lt_mul_of_pos_left (floorReflection_strict_add f g t hg hgm hfp) (Real.exp_pos _)

end
end MindFormal.A699Shared

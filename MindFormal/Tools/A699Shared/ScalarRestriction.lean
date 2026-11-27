import MindFormal.Tools.A699Shared.PositiveComparison
import MindFormal.Tools.ScalarExit.Process
set_option linter.style.header false

namespace MindFormal.A699Shared
noncomputable section
open Set MeasureTheory
open scoped NNReal

def restrictScalar (H : ℝ) (x : ℝ≥0 → ℝ) (hc : Continuous x) : C(HorizonTime H, ℝ) :=
  ⟨fun t ↦ x t.val.toNNReal,
    (hc.comp continuous_real_toNNReal).comp continuous_subtype_val⟩

theorem restrictScalar_zero {H : ℝ} (hH : 0 ≤ H) (x : ℝ≥0 → ℝ) (hc : Continuous x) :
    restrictScalar H x hc ⟨0, le_rfl, hH⟩ = x 0 := by
  simp only [restrictScalar, ContinuousMap.coe_mk, Real.toNNReal_zero]

theorem restrictScalar_shift {H : ℝ} (x : ℝ≥0 → ℝ) (hc : Continuous x)
    (a : ℝ≥0) (ha : (a : ℝ) ≤ H) (t : HorizonTime (H - a)) :
    shiftPath ⟨a, a.coe_nonneg, ha⟩ (restrictScalar H x hc) t = x (a + t.val.toNNReal) := by
  change x ((a : ℝ) + t).toNNReal = _
  rw [Real.toNNReal_add a.coe_nonneg t.property.1, Real.toNNReal_coe]

/-- Takes the original reflected integral equation on a finite horizon and
an actual later cut. If the path is positive from that cut through the
horizon, a full-target upper bound and an upper bound on its entering value
give the ordinary OU upper comparison driven by the very same increments.
Every term, including the floor regulator's increment, is transported by
the proved scalar shift. No native world or writer is restarted. -/
theorem positive_ou_comparison {H : ℝ≥0} {ν σ d q : ℝ} (hν : 0 ≤ ν)
    (x w : ℝ≥0 → ℝ) (hxc : Continuous x) (hwc : Continuous w)
    (target : ℝ≥0 → ℝ)
    (hx : ScalarDynamics H.coe_nonneg (restrictScalar H x hxc)
      (restrictScalar H (fun t ↦ σ * w t) (hwc.const_mul σ))
      (fun t ↦ ν * (target t.toNNReal - x t.toNNReal)))
    (a : ℝ≥0) (ha : a ≤ H)
    (hp : ∀ t ∈ Icc a H, 0 < x t)
    (htarget : ∀ t ∈ Icc a H, target t ≤ d) (hstart : x a ≤ q)
    (t : ℝ≥0) (ht : a + t ≤ H) :
    x (a + t) ≤ ScalarExit.ouPath ν d q σ (fun s (_ : Unit) ↦ w (a + s) - w a) t () := by
  let c : HorizonTime (H : ℝ) := ⟨a, a.coe_nonneg, ha⟩
  let x' := shiftPath c (restrictScalar H x hxc)
  let w' := shiftPath c (restrictScalar H (fun s ↦ σ * w s) (hwc.const_mul σ))
  let W : ℝ≥0 → Unit → ℝ := fun s _ ↦ w (a + s) - w a
  have hWc (_ : Unit) : Continuous fun s ↦ W s () :=
    (hwc.comp (continuous_const.add continuous_id)).sub continuous_const
  have hW0 (u : Unit) : W 0 u = 0 := by simp [W]
  let Y := ScalarExit.ouPath ν d q σ W
  have hYc := ScalarExit.ouPath_continuous ν d q σ W hWc
  have hY0 : Y 0 () = q := ScalarExit.ouPath_zero ν d q σ W hW0 ()
  let y : C(HorizonTime ((H : ℝ) - c), ℝ) := restrictScalar _ (fun s ↦ Y s ()) (hYc ())
  let g : ℝ → ℝ := fun s ↦ ν * (d - Y s.toNNReal ())
  have hg : IntervalIntegrable g volume 0 ((H : ℝ) - c) :=
    ((continuous_const.sub ((hYc ()).comp continuous_real_toNNReal)).const_mul ν).intervalIntegrable
      _ _
  have hshift (u : HorizonTime ((H : ℝ) - c)) : x' u = x (a + u.val.toNNReal) :=
    restrictScalar_shift x hxc a ha u
  have hdriver (u : HorizonTime ((H : ℝ) - c)) : w' u = σ * w (a + u.val.toNNReal) :=
    restrictScalar_shift (fun s ↦ σ * w s) (hwc.const_mul σ) a ha u
  have hy (u : HorizonTime ((H : ℝ) - c)) :
      y u = y ⟨0, le_rfl, sub_nonneg.mpr c.property.2⟩ +
        (∫ s in (0 : ℝ)..(u : ℝ), g s) +
        (w' u - w' ⟨0, le_rfl, sub_nonneg.mpr c.property.2⟩) := by
    have he := ScalarExit.ouPath_equation ν d q σ W hWc u.val.toNNReal ()
    rw [MathFin.AdaptedDrift.driftPath, setIntegral_Ioc_timeMeasure,
      Real.coe_toNNReal _ u.property.1] at he
    change Y u.val.toNNReal () = _ at he
    rw [hdriver, hdriver]
    change Y u.val.toNNReal () = Y (0 : ℝ).toNNReal () + _ + _
    rw [Real.toNNReal_zero, hY0]
    simp only [add_zero]
    dsimp only [g, W] at he ⊢
    linarith
  let u : HorizonTime ((H : ℝ) - c) := ⟨t, t.coe_nonneg, by
    change (t : ℝ) ≤ (H : ℝ) - a
    have htt : (a : ℝ) + (t : ℝ) ≤ H := by exact_mod_cast ht
    linarith⟩
  have hbound := positive_scalar_upper_order (sub_nonneg.mpr c.property.2) x' y w'
    (fun s ↦ ν * (target ((c : ℝ) + s).toNNReal - x ((c : ℝ) + s).toNNReal)) g
    (hx.shift c) (fun v ↦ ?_) hg hy ?_ (fun v hxy ↦ ?_) u
  · simpa only [hshift, u, Real.toNNReal_coe, y, restrictScalar, ContinuousMap.coe_mk] using hbound
  · rw [hshift]
    apply hp
    refine ⟨le_add_of_nonneg_right (show (0 : ℝ≥0) ≤ v.val.toNNReal from zero_le), ?_⟩
    apply NNReal.coe_le_coe.mp
    simp only [NNReal.coe_add, Real.coe_toNNReal _ v.property.1]
    have hvH : (v : ℝ) ≤ (H : ℝ) - a := v.property.2
    linarith
  · rw [hshift, Real.toNNReal_zero, add_zero]
    change x a ≤ Y (0 : ℝ).toNNReal ()
    rw [Real.toNNReal_zero, hY0]
    exact hstart
  · have hv : a + v.val.toNNReal ∈ Icc a H := by
      refine ⟨le_add_of_nonneg_right (show (0 : ℝ≥0) ≤ v.val.toNNReal from zero_le), ?_⟩
      apply NNReal.coe_le_coe.mp
      simp only [NNReal.coe_add, Real.coe_toNNReal _ v.property.1]
      have hvH : (v : ℝ) ≤ (H : ℝ) - a := v.property.2
      linarith
    rw [hshift] at hxy
    change Y v.val.toNNReal () ≤ x (a + v.val.toNNReal) at hxy
    change ν * (target ((a : ℝ) + v).toNNReal - x ((a : ℝ) + v).toNNReal) ≤
      ν * (d - Y v.val.toNNReal ())
    rw [Real.toNNReal_add a.coe_nonneg v.property.1, Real.toNNReal_coe]
    apply mul_le_mul_of_nonneg_left _ hν
    linarith [htarget _ hv]

end
end MindFormal.A699Shared

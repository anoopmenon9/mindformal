import MindFormal.Run.A617Judgment.Reflected
import MindFormal.Run.A630NativeMargins.WeightedMaximal

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A630NativeMargins
noncomputable section
open Set MeasureTheory CountableContinuationRepair A617Judgment ReflectedOU ItoFiltration
open scoped NNReal Topology

variable {N n : ℕ} {V Λ : Type*} [Fintype V] [Fintype Λ]

theorem lift_discounted (P : SharpPath N n V Λ) (i : Fin N) (H : ℝ≥0)
    (X : ℝ≥0 → ℝ) (hx : ∀ t, P.driver t (.inr (.inl i)) = X t)
    (t : HorizonTime (H : ℝ)) :
    Real.exp (-P.data.activity.ν*H) *
      lift H.coe_nonneg P.data.activity.ν (activityDriver P i H) t =
    discountedPrimitive P.data.activity.ν H (fun s (_ : Unit) ↦ X s)
      (t : ℝ).toNNReal () := by
  let ν := P.data.activity.ν
  have he (s : ℝ) : Real.exp (-ν*H)*Real.exp (ν*s) =
      Real.exp (-ν*((H : ℝ)-s)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hi : Real.exp (-ν*H) *
      (∫ s in (0 : ℝ)..(t : ℝ), ν*Real.exp (ν*s)*
        (activityDriver P i H).IccExtend H.coe_nonneg s) =
      ν * ∫ s in (0 : ℝ)..(t : ℝ), Real.exp (-ν*((H : ℝ)-s))*X s.toNNReal := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro s hs
    rw [uIcc_of_le t.property.1] at hs
    dsimp only
    rw [show (activityDriver P i H).IccExtend H.coe_nonneg s =
      activityDriver P i H ⟨s,hs.1,hs.2.trans t.property.2⟩ from
        Set.IccExtend_val H.coe_nonneg (activityDriver P i H)
          ⟨s,hs.1,hs.2.trans t.property.2⟩,
      activityDriver_eq, hx]
    calc
      _ = ν * (Real.exp (-ν*H)*Real.exp (ν*s))*X s.toNNReal := by ring
      _ = _ := by rw [he]; ring
  change Real.exp (-ν*H) * (Real.exp (ν*t)*activityDriver P i H t - _) = _
  rw [mul_sub, hi, activityDriver_eq, hx]
  unfold discountedPrimitive expWeight
  rw [Real.coe_toNNReal _ t.property.1]
  rw [← mul_assoc, he]

/-- The integrating-factor regulator is the native minimal floor map.
Its deterministic nonnegative target and initial contributions can only
reduce the negative excursion. -/
theorem transformed_floor_bound (P : SharpPath N n V Λ) (i : Fin N) (H : ℝ≥0)
    {S : ℝ} (hS : 0 ≤ S)
    (hb : ∀ t : HorizonTime (H : ℝ),
      |Real.exp (-P.data.activity.ν*H) *
        lift H.coe_nonneg P.data.activity.ν (activityDriver P i H) t| ≤ S) :
    0 ≤ Real.exp (-P.data.activity.ν*H) *
      floorRegulator (nativeActivityLift P i H) ⟨H,H.coe_nonneg,le_rfl⟩ ∧
      Real.exp (-P.data.activity.ν*H) *
        floorRegulator (nativeActivityLift P i H) ⟨H,H.coe_nonneg,le_rfl⟩ ≤ S := by
  let ν := P.data.activity.ν
  have he : Real.exp (ν*H)*Real.exp (-ν*H) = 1 := by
    rw [← Real.exp_add]
    simp
  have hb0 (t : HorizonTime (H : ℝ)) : 0 ≤ mindActivity (P.state 0) i +
      ν * ∫ s in (0 : ℝ)..(t : ℝ), Real.exp (ν*s)*P.target i s := by
    apply add_nonneg ((P.physical 0).1 i)
    apply mul_nonneg P.data.activity.ν_pos.le
    apply intervalIntegral.integral_nonneg t.property.1
    intro s _
    exact mul_nonneg (Real.exp_pos _).le (P.target_bounds i s).1
  have hr := floorRegulator_le (nativeActivityLift P i H)
    ⟨H,H.coe_nonneg,le_rfl⟩ (mul_nonneg (Real.exp_pos _).le hS) (by
      intro t _
      have hn := mul_le_mul_of_nonneg_left (abs_le.mp (hb t)).1 (Real.exp_pos (ν*H)).le
      rw [← mul_assoc, he, one_mul] at hn
      rw [nativeActivityLift_eq]
      have hp := hb0 t
      dsimp only [ν] at *
      nlinarith)
  refine ⟨mul_nonneg (Real.exp_pos _).le (floorReflection_nonnegative _ _).1, ?_⟩
  have hh := mul_le_mul_of_nonneg_left hr (Real.exp_pos (-ν*H)).le
  change Real.exp (-ν*H)*floorRegulator (nativeActivityLift P i H)
    ⟨H,H.coe_nonneg,le_rfl⟩ ≤ Real.exp (-ν*H)*(Real.exp (ν*H)*S) at hh
  have he' : Real.exp (-ν*H)*Real.exp (ν*H) = 1 := by
    rw [mul_comm]
    exact he
  simpa only [← mul_assoc, he', one_mul] using hh

end
end MindFormal.A630NativeMargins

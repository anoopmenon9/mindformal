import MindFormal.Example.SharedNoiseOptimizer.NativeInvariants
import MindFormal.Run.RestartedActivity
import MindFormal.Tools.ReflectedOU.IntegratingFactor
import MindFormal.Tools.ReflectedOU.ProcessLaw
import MindFormal.Tools.BrownianAbsorption.Realization
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.SharedNoiseOptimizer
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped NNReal

variable {Ω : Type*} [MeasurableSpace Ω]

/-- 03.19 OC19: the rate-one actual activity dominates every discounted
increment of the integrating-factor transform of ITS driver. The full target
is nonnegative for all native focus histories. The running floor maximum
dominates the negative transform at the left endpoint. -/
theorem activity_lift_lower {H : ℝ} (D : PhysicalCouplingData H 2 1 Unit Unit)
    (hν : D.data.activity.ν = 1) (a t : HorizonTime H) (hat : a ≤ t) :
    let w := pathCoordinate D.driver (.inr (.inl (0 : Fin 2)))
    Real.exp (-(t : ℝ)) *
      (ReflectedOU.lift D.horizon_nonneg 1 w t -
        ReflectedOU.lift D.horizon_nonneg 1 w a) ≤
      mindActivity (D.response D.coupledHistory t) 0 := by
  let x := pathCoordinate (D.response D.coupledHistory) (.inr (.inl (0 : Fin 2)))
  let w := pathCoordinate D.driver (.inr (.inl (0 : Fin 2)))
  let z := scalarOU D.horizon_nonneg (1 : ℝ≥0) 0 0 w
  have hx : ScalarDynamics D.horizon_nonneg x w
      (fun s ↦ D.scalarTarget D.coupledHistory 0 s - x.IccExtend D.horizon_nonneg s) := by
    simpa only [hν, one_mul] using physical_scalar_dynamics D D.coupledHistory 0
  have hz := scalarOU_dynamics D.horizon_nonneg (1 : ℝ≥0) 0 (le_refl 0) w
  have hzx : z t ≤ x t := by
    apply scalar_same_innovation_order D.horizon_nonneg z x w _ _ hz hx t
      (by rw [scalarOU_initial _ _ _ (le_refl 0)]; exact hx.nonnegative _)
    intro s _ hxs
    change (1 : ℝ) * (0 - Set.IccExtend D.horizon_nonneg z (s : ℝ)) ≤
      D.scalarTarget D.coupledHistory 0 s - Set.IccExtend D.horizon_nonneg x (s : ℝ)
    rw [Set.IccExtend_val, Set.IccExtend_val]
    have hn := (assembledTarget_bounds D.data
      (D.world.input (D.coupledHistory false).val s)
      (historyPulse (D.pause true) (D.coupledHistory true).val s)
      ((D.response D.coupledHistory).IccExtend D.horizon_nonneg s) 0).1
    change 0 ≤ D.scalarTarget D.coupledHistory 0 s at hn
    linarith
  have hw : w ⟨0, le_rfl, D.horizon_nonneg⟩ = 0 := by
    change D.driver ⟨0, le_rfl, D.horizon_nonneg⟩ _ = 0
    rw [D.driver_zero]; rfl
  have he := congrArg (fun p : C(HorizonTime H, ℝ) ↦ p t)
    (ReflectedOU.scalarOU_eq_reflected_lift D.horizon_nonneg (1 : ℝ≥0) w hw)
  have hk := (le_max_left _ _).trans
    (floorRegulator_ge (ReflectedOU.lift D.horizon_nonneg 1 w) a t hat)
  change z t = Real.exp (-1 * (t : ℝ)) *
    (ReflectedOU.lift D.horizon_nonneg 1 w t +
      floorRegulator (ReflectedOU.lift D.horizon_nonneg 1 w) t) at he
  have hlow : Real.exp (-(t : ℝ)) *
      (ReflectedOU.lift D.horizon_nonneg 1 w t -
        ReflectedOU.lift D.horizon_nonneg 1 w a) ≤ z t := by
    rw [he]
    simp only [neg_mul, one_mul]
    exact mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le
  exact hlow.trans hzx

/-- 03.19 OC19: the Gaussian trial is the original source convolution on
the unit interval [m,m+1], expressed by the ordinary integration-by-parts
representative of the completed deterministic stochastic integral. -/
def convolution (P : Parameters) (G : EquationGround Ω Coord) (m : ℕ) (ω : Ω) : ℝ :=
  Real.exp (-((m : ℝ) + 1)) *
    (ReflectedOU.integralProcess 1 P.Gx (G.brownian (.inr (.inl 0))) (m + 1) ω -
      ReflectedOU.integralProcess 1 P.Gx (G.brownian (.inr (.inl 0))) m ω)

/-- 03.19 OC19: on the original probability-one driver-identification
event, each actual unit endpoint dominates its original-source convolution.
No quiet path, conditional future floor or event-time premise is used. -/
theorem ae_convolution_lower (P : Parameters) (G : EquationGround Ω Coord)
    (hG : CompletedEquationGround G) :
    ∀ᵐ ω ∂G.μ, ∀ m : ℕ, convolution P G m ω ≤
      mindActivity ((global P G hG ω).state ((m : ℝ) + 1)) 0 := by
  filter_upwards [ae_fields P G hG,
    (G.isBrownian (.inr (.inl 0))).toIsPreBrownianReal.eval_zero_ae_eq_zero] with ω hω hB₀
  intro m
  let H : ℝ≥0 := m + 1
  let K := global P G hG ω
  let D := K.toFinite H
  let w := pathCoordinate D.driver (.inr (.inl (0 : Fin 2)))
  let a : HorizonTime (H : ℝ) := ⟨m, by positivity, by simp [H]⟩
  let t : HorizonTime (H : ℝ) := ⟨H, H.coe_nonneg, le_rfl⟩
  have hdriver (s : HorizonTime (H : ℝ)) :
      w s = P.Gx * G.brownian (.inr (.inl 0)) (s : ℝ).toNNReal ω := by
    rw [show w s = K.driver (s : ℝ).toNNReal (.inr (.inl 0)) from K.window_driver H 0 s]
    erw [hω.1]
    simp [loading_formula, mindFloor, loading, source]
  have hlift (s : HorizonTime (H : ℝ)) :
      ReflectedOU.lift H.coe_nonneg 1 w s =
        ReflectedOU.integralProcess 1 P.Gx (G.brownian (.inr (.inl 0)))
          (s : ℝ).toNNReal ω := by
    change Real.exp (1 * (s : ℝ)) * w s - _ = _
    rw [hdriver]
    unfold ReflectedOU.integralProcess
    rw [hB₀, sub_zero, Real.coe_toNNReal _ s.property.1]
    congr 1
    apply intervalIntegral.integral_congr_ae
    filter_upwards [] with r hr
    rw [uIoc_of_le s.property.1] at hr
    have hrH : r ∈ Icc 0 (H : ℝ) := ⟨hr.1.le, hr.2.trans s.property.2⟩
    rw [show w.IccExtend H.coe_nonneg r = w ⟨r, hrH⟩ from
      Set.IccExtend_val H.coe_nonneg w ⟨r, hrH⟩, hdriver]
    simp only [sub_zero]
  have h := activity_lift_lower D rfl a t (by dsimp [a, t, H]; simp)
  change Real.exp (-(t : ℝ)) *
    (ReflectedOU.lift H.coe_nonneg 1 w t - ReflectedOU.lift H.coe_nonneg 1 w a) ≤ _ at h
  have hxt : mindActivity (D.response D.coupledHistory t) 0 =
      mindActivity (K.state t) 0 := K.window_activity H 0 t
  rw [hlift t, hlift a, hxt] at h
  simpa [convolution, a, t, H, D, K] using h

end
end MindFormal.SharedNoiseOptimizer

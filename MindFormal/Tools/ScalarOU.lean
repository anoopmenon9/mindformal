import MindFormal.Tools.ScalarComparison
set_option linter.style.header false

namespace MindFormal
noncomputable section
open Set MeasureTheory
open scoped NNReal

/-- 02.20 / SE1, B5--B6: the one-coordinate affine dissipative drift. -/
def scalarOUDrift (ν : ℝ≥0) (target : ℝ) (z : Fin 1 → ℝ) (i : Fin 1) : ℝ :=
  ν * (target - z i)

/-- 02.20 / SE1, B5--B6. For every nonnegative rate and every real target the scalar OU
drift is globally Lipschitz with constant nu. No target sign restriction is
needed for existence; nonnegative targets enter the deterministic bound. -/
theorem scalarOUDrift_lipschitz (ν : ℝ≥0) (target : ℝ) :
    LipschitzWith ν (scalarOUDrift ν target) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [dist_eq_norm,dist_eq_norm]
  apply (pi_norm_le_iff_of_nonneg (mul_nonneg ν.coe_nonneg (norm_nonneg _))).mpr
  intro i
  change |ν * (target-x i) - ν * (target-y i)| ≤ _
  rw [show (ν : ℝ)*(target-x i)-ν*(target-y i) = -ν*(x i-y i) by ring,
    abs_mul,abs_neg,abs_of_nonneg ν.coe_nonneg]
  exact mul_le_mul_of_nonneg_left (norm_le_pi_norm (x-y) i) ν.coe_nonneg

/-- 02.20 / SE1, B5--B6: center a continuous scalar driver at zero and embed it in the
one-coordinate vector solver. Centering defines the solver on the entire
continuous-path space, which permits direct Borel measurability. -/
def scalarOUDriver {H : ℝ} (hH : 0 ≤ H) (w : C(HorizonTime H, ℝ)) :
    C(HorizonTime H, Fin 1 → ℝ) :=
  ContinuousMap.pi (fun _ ↦ w - ContinuousMap.const _ (w ⟨0,le_rfl,hH⟩))

/-- 02.20 / SE1, B5--B6: the constructed unique finite-horizon reflected OU solution,
with a centered continuous additive driver. No passage property is input. -/
def scalarOUVector {H : ℝ} (hH : 0 ≤ H) (ν : ℝ≥0) (target start : ℝ)
    (w : C(HorizonTime H, ℝ)) : C(HorizonTime H, Fin 1 → ℝ) :=
  (reflectedODE_global_lipschitz hH (fun _ ↦ true) (scalarOUDrift ν target)
    (scalarOUDrift_lipschitz ν target) (fun _ ↦ start) (scalarOUDriver hH w)).choose

/-- 02.20 / SE1, B5--B6: scalar coordinate of the constructed reflected OU solution. -/
def scalarOU {H : ℝ} (hH : 0 ≤ H) (ν : ℝ≥0) (target start : ℝ)
    (w : C(HorizonTime H, ℝ)) : C(HorizonTime H, ℝ) :=
  pathCoordinate (scalarOUVector hH ν target start w) 0

/-- 02.20 / SE1, B5--B6. For H>=0, nonnegative rate, arbitrary real target/start and
continuous driver, the chosen OU vector solves its reflected integral
equation. Existence is the factorial Picard construction, not a premise. -/
theorem scalarOU_fixed {H : ℝ} (hH : 0 ≤ H) (ν : ℝ≥0) (target start : ℝ)
    (w : C(HorizonTime H, ℝ)) :
    reflectedPicard hH (fun _ ↦ true) (scalarOUDrift ν target)
      (scalarOUDrift_lipschitz ν target).continuous (fun _ ↦ start)
      (scalarOUDriver hH w) (scalarOUVector hH ν target start w) =
        scalarOUVector hH ν target start w := by
  exact (reflectedODE_global_lipschitz hH (fun _ ↦ true) (scalarOUDrift ν target)
    (scalarOUDrift_lipschitz ν target) (fun _ ↦ start) (scalarOUDriver hH w)).choose_spec.1

/-- 02.20 / SE1, B5--B6. With nonnegative horizon, rate and start, every continuous
driver yields a scalar reflected OU path starting exactly at start. The
driver is centered in the construction; its value at zero is unrestricted. -/
theorem scalarOU_initial {H start : ℝ} (hH : 0 ≤ H) (ν : ℝ≥0) (target : ℝ)
    (hs : 0 ≤ start) (w : C(HorizonTime H, ℝ)) :
    scalarOU hH ν target start w ⟨0,le_rfl,hH⟩ = start := by
  have he := reflectedODE_initial hH (fun _ ↦ true) (scalarOUDrift ν target)
    (scalarOUDrift_lipschitz ν target).continuous (fun _ ↦ start)
    (scalarOUDriver hH w) (scalarOUVector hH ν target start w)
    (by ext i; simp [scalarOUDriver]) (fun _ _ ↦ hs)
    (scalarOU_fixed hH ν target start w)
  exact congrFun he 0

/-- 02.20 / SE1, B5--B6. The constructed OU path satisfies the scalar integral equation
with drift nu*(target-z), the original centered continuous innovation, and
the derived minimal regulator. Assumptions: H,rate,start nonnegative,
arbitrary target/continuous driver. This is constant additive noise only. -/
theorem scalarOU_dynamics {H start : ℝ} (hH : 0 ≤ H) (ν : ℝ≥0) (target : ℝ)
    (hs : 0 ≤ start) (w : C(HorizonTime H, ℝ)) :
    ScalarDynamics hH (scalarOU hH ν target start w) w
      (fun t ↦ ν * (target - (scalarOU hH ν target start w).IccExtend hH t)) := by
  let x := scalarOUVector hH ν target start w
  let b := scalarOUDrift ν target
  let F := reflectedInput hH b (scalarOUDrift_lipschitz ν target).continuous
    (fun _ ↦ start) (scalarOUDriver hH w) x
  have hi : IntervalIntegrable (fun t ↦ b (x.IccExtend hH t)) volume 0 H :=
    ((scalarOUDrift_lipschitz ν target).continuous.comp
      (x.IccExtend hH).continuous).intervalIntegrable _ _
  apply scalarDynamics_of_reflection hH _ w (pathCoordinate F 0) _
    ((by fun_prop : Continuous (fun t ↦ (ν : ℝ) *
      (target - (scalarOU hH ν target start w).IccExtend hH t))).intervalIntegrable _ _) hs
  · intro t
    let proj : (Fin 1 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj 0
    have hit : IntervalIntegrable (fun t ↦ b (x.IccExtend hH t)) volume 0 (t : ℝ) :=
      hi.mono_set (by
        rw [uIcc_of_le hH,uIcc_of_le t.property.1]
        exact Icc_subset_Icc le_rfl t.property.2)
    have hc := proj.intervalIntegral_comp_comm hit
    change (∫ s in (0 : ℝ)..(t : ℝ), b (x.IccExtend hH s) 0) =
      (∫ s in (0 : ℝ)..(t : ℝ), b (x.IccExtend hH s)) 0 at hc
    change start + (∫ s in (0 : ℝ)..(t : ℝ), b (x.IccExtend hH s)) 0 +
      (w t - w ⟨0,le_rfl,hH⟩) = _
    rw [← hc]
    rfl
  · exact congrArg (fun q : C(HorizonTime H, Fin 1 → ℝ) ↦ pathCoordinate q 0)
      (scalarOU_fixed hH ν target start w)

end
end MindFormal

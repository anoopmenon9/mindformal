import MindFormal.Tools.ReflectedODE
import Mathlib.Analysis.LocallyConvex.AbsConvexOpen
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
set_option linter.style.header false

namespace MindFormal
noncomputable section
open Set MeasureTheory
open scoped NNReal Topology

/-- 02.20: the continuous running supremum of the maximum norm of a finite
vector path, implemented using the scalar running floor correction. -/
def runningPathNorm {H : ℝ} {I : Type*} [Fintype I]
    (x : C(HorizonTime H, I → ℝ)) : C(HorizonTime H, ℝ) :=
  floorRegulatorCM ⟨fun t ↦ -‖x t‖, by fun_prop⟩

/-- 02.20. For a continuous finite vector path x, its running norm at t is
nonnegative and bounds the norm of x(s) at every s <= t. There is no probability
or differentiability assumption on x. -/
theorem runningPathNorm_ge {H : ℝ} {I : Type*} [Fintype I]
    (x : C(HorizonTime H, I → ℝ)) (s t : HorizonTime H) (hst : s ≤ t) :
    0 ≤ runningPathNorm x t ∧ ‖x s‖ ≤ runningPathNorm x t := by
  have he := floorRegulator_ge (⟨fun t ↦ -‖x t‖, by fun_prop⟩ :
    C(HorizonTime H, ℝ)) s t hst
  simp only [ContinuousMap.coe_mk, neg_neg, max_eq_left (norm_nonneg _)] at he
  exact ⟨(norm_nonneg _).trans he, he⟩

/-- 02.20. For a continuous finite vector path x and time t, if A >= 0 bounds
every coordinate maximum norm through t, its running norm is at most A.
Together with runningPathNorm_ge this characterizes the actual running supremum. -/
theorem runningPathNorm_le {H : ℝ} {I : Type*} [Fintype I]
    (x : C(HorizonTime H, I → ℝ)) (t : HorizonTime H) {A : ℝ}
    (hA : 0 ≤ A) (hx : ∀ s, s ≤ t → ‖x s‖ ≤ A) : runningPathNorm x t ≤ A := by
  apply floorRegulator_le _ t hA
  simpa using hx

/-- 02.20 RP9. Let g be a continuous real function, H any real horizon, A,K >= 0, and
g >= 0 on [0,H]. If g(t) <= A + K integral(0,t,g) at every time in [0,H], then
g(t) <= A exp(K*t) there. This is the integral Gronwall step, proved from the
ordinary fundamental theorem of calculus; it supplies no stochastic premise. -/
theorem pathwise_integral_gronwall {H A K : ℝ}
    (hA : 0 ≤ A) (hK : 0 ≤ K) (g : ℝ → ℝ) (hg : Continuous g)
    (hgn : ∀ t ∈ Set.Icc 0 H, 0 ≤ g t)
    (hineq : ∀ t ∈ Set.Icc 0 H, g t ≤ A + K * ∫ s in (0 : ℝ)..t, g s) :
    ∀ t ∈ Set.Icc 0 H, g t ≤ A * Real.exp (K * t) := by
  let F := fun t ↦ A + K * ∫ s in (0 : ℝ)..t, g s
  have hFc : Continuous F := continuous_const.add (continuous_const.mul
    (intervalIntegral.continuous_primitive hg.intervalIntegrable 0))
  have hFd (t : ℝ) : HasDerivAt F (K * g t) t :=
    ((hg.integral_hasStrictDerivAt 0 t).hasDerivAt.const_mul K).const_add A
  have hF0 : ‖F 0‖ ≤ A := by simp [F, Real.norm_eq_abs, abs_of_nonneg hA]
  have hbound := norm_le_gronwallBound_of_norm_deriv_right_le
    (f := F) (f' := fun t ↦ K * g t) (δ := A) (K := K) (ε := 0)
    (a := 0) (b := H) hFc.continuousOn
    (fun t _ ↦ (hFd t).hasDerivWithinAt) hF0 (by
      intro t ht
      have ht' : t ∈ Set.Icc 0 H := ⟨ht.1, ht.2.le⟩
      have hg0 := hgn t ht'
      have hle := hineq t ht'
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hK hg0), add_zero]
      exact mul_le_mul_of_nonneg_left (hle.trans (le_abs_self (F t))) hK)
  intro t ht
  calc
    g t ≤ F t := hineq t ht
    _ ≤ ‖F t‖ := le_abs_self _
    _ ≤ A * Real.exp (K * t) := by
      simpa only [gronwallBound_ε0, sub_zero] using hbound t ht

end
end MindFormal

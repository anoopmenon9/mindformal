import MindFormal.Tools.ReflectedOU.Exponential
import MindFormal.Tools.A617Settling.ScalarWindow
set_option linter.style.header false

/-! The integrating-factor transform of a driver's increments after a time `p`, read over a window
of length `ℓ`, is `e^{-νp}` times the increment of the whole driver's transform over `[p, p + s]`.
This is the deterministic identity `∫₀ˢ e^{νr} dw(p + r) = e^{-νp} ∫ₚ^{p+s} e^{νu} dw(u)`. -/

namespace MindFormal.A760RecallComparison
noncomputable section
open Set MeasureTheory MindFormal.ReflectedOU

theorem integral_nu_exp (ν s : ℝ) :
    ∫ r in (0 : ℝ)..s, ν * Real.exp (ν * r) = Real.exp (ν * s) - 1 := by
  have hd (x : ℝ) : HasDerivAt (fun r ↦ Real.exp (ν * r)) (ν * Real.exp (ν * x)) x := by
    have h := ((hasDerivAt_id x).const_mul ν).exp
    simp only [id_eq, mul_one] at h
    exact h.congr_deriv (by ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hd x)
    ((by fun_prop : Continuous fun r ↦ ν * Real.exp (ν * r)).intervalIntegrable _ _)]
  simp

theorem lift_window {p ℓ H : ℝ} (hp : 0 ≤ p) (hℓ : 0 ≤ ℓ) (hH : 0 ≤ H) (hpℓ : p + ℓ ≤ H)
    (ν : ℝ) (w : C(HorizonTime H, ℝ)) (v : C(HorizonTime ℓ, ℝ))
    (hv : ∀ s : HorizonTime ℓ, v s = w (A617Settling.windowTime p ℓ hp hpℓ s) -
      w ⟨p, hp, by linarith⟩) (s : HorizonTime ℓ) :
    lift hℓ ν v s = Real.exp (-ν * p) *
      (lift hH ν w (A617Settling.windowTime p ℓ hp hpℓ s) - lift hH ν w ⟨p, hp, by linarith⟩) := by
  set W := w.IccExtend hH with hWdef
  have hW : Continuous W := (w.IccExtend hH).continuous
  have hWp : w ⟨p, hp, by linarith⟩ = W p := by
    simp only [hWdef, ContinuousMap.coe_IccExtend, Set.IccExtend_of_mem hH _ ⟨hp, by linarith⟩]
  have hWs (r : ℝ) (hm : p + r ∈ Icc (0 : ℝ) H) : w ⟨p + r, hm⟩ = W (p + r) := by
    simp only [hWdef, ContinuousMap.coe_IccExtend, Set.IccExtend_of_mem hH _ hm]
  have hvI (r : ℝ) (hr : r ∈ Icc (0 : ℝ) ℓ) : v.IccExtend hℓ r = W (p + r) - W p := by
    rw [ContinuousMap.coe_IccExtend, Set.IccExtend_of_mem hℓ _ hr, hv, ← hWp,
      ← hWs r ⟨by linarith [hr.1], by linarith [hr.2]⟩]
    rfl
  have hσ : (s : ℝ) ∈ Icc (0 : ℝ) ℓ := s.2
  let g : ℝ → ℝ := fun u ↦ ν * Real.exp (ν * u) * W u
  have hg : Continuous g := by fun_prop
  have hI1 : ∫ r in (0 : ℝ)..(s : ℝ), ν * Real.exp (ν * r) * v.IccExtend hℓ r =
      ∫ r in (0 : ℝ)..(s : ℝ), (Real.exp (-ν * p) * g (p + r) - W p * (ν * Real.exp (ν * r))) := by
    apply intervalIntegral.integral_congr
    intro r hr
    rw [uIcc_of_le hσ.1] at hr
    dsimp only
    rw [hvI r ⟨hr.1, hr.2.trans hσ.2⟩]
    simp only [g]
    have : Real.exp (-ν * p) * Real.exp (ν * (p + r)) = Real.exp (ν * r) := by
      rw [← Real.exp_add]; ring_nf
    rw [show Real.exp (-ν * p) * (ν * Real.exp (ν * (p + r)) * W (p + r)) =
      ν * (Real.exp (-ν * p) * Real.exp (ν * (p + r))) * W (p + r) by ring, this]
    ring
  have hI2 : ∫ r in (0 : ℝ)..(s : ℝ),
      (Real.exp (-ν * p) * g (p + r) - W p * (ν * Real.exp (ν * r))) =
      Real.exp (-ν * p) * (∫ u in p..(p + s), g u) - W p * (Real.exp (ν * s) - 1) := by
    have hc1 : Continuous fun r ↦ Real.exp (-ν * p) * g (p + r) :=
      continuous_const.mul (hg.comp (continuous_const.add continuous_id))
    rw [intervalIntegral.integral_sub (hc1.intervalIntegrable _ _)
      ((by fun_prop : Continuous fun r ↦ W p * (ν * Real.exp (ν * r))).intervalIntegrable _ _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, integral_nu_exp,
      intervalIntegral.integral_comp_add_left g p, add_zero]
  have hsplit : (∫ u in (0 : ℝ)..(p + s), g u) - (∫ u in (0 : ℝ)..p, g u) =
      ∫ u in p..(p + s), g u :=
    intervalIntegral.integral_interval_sub_left (hg.intervalIntegrable _ _)
      (hg.intervalIntegrable _ _)
  simp only [lift, ContinuousMap.coe_mk]
  have hwτ : w (A617Settling.windowTime p ℓ hp hpℓ s) = W (p + s) :=
    hWs s ⟨by linarith [hσ.1], by linarith [hσ.2]⟩
  have hτc : ((A617Settling.windowTime p ℓ hp hpℓ s : HorizonTime H) : ℝ) = p + s := rfl
  rw [hI1, hI2, hv, hwτ, hWp, hτc]
  have hgI (b : ℝ) : ∫ u in (0 : ℝ)..b, ν * Real.exp (ν * u) * w.IccExtend hH u =
      ∫ u in (0 : ℝ)..b, g u := rfl
  rw [hgI, hgI, ← hsplit]
  have e1 : Real.exp (-ν * p) * Real.exp (ν * (p + s)) = Real.exp (ν * s) := by
    rw [← Real.exp_add]; ring_nf
  have e2 : Real.exp (-ν * p) * Real.exp (ν * p) = 1 := by
    rw [← Real.exp_add]; ring_nf; simp
  linear_combination (-W (p + s)) * e1 + (W p) * e2

end
end MindFormal.A760RecallComparison

import MindFormal.Chapters.Ch07.A804CoPresentRepair.RowError
import MindFormal.Chapters.Ch07Concepts.CoholdingRampLag
import MindFormal.Tools.ActivityConvolution

set_option linter.style.header false

/-! (C3) at free constants: the integrated activity and trace lags of a one-block
calendar whose actual activity stays within ε_x of the linear ramp to a. -/

namespace MindFormal.A798CoPresentRecruit
noncomputable section
open Set MeasureTheory ConceptPreparation
open scoped BigOperators

variable {N : ℕ}

theorem lift_sup_norm {v : Fin N → ℝ} {ε : ℝ} (hε : 0 ≤ ε) (hv : ∀ j, |v j| ≤ ε) :
    ‖euclideanLift v‖ ≤ Real.sqrt N * ε := by
  rw [EuclideanSpace.norm_eq, ← Real.sqrt_sq hε, ← Real.sqrt_mul (Nat.cast_nonneg _)]
  apply Real.sqrt_le_sqrt
  calc ∑ j, ‖(euclideanLift v) j‖ ^ 2 ≤ ∑ _ : Fin N, ε ^ 2 := by
        apply Finset.sum_le_sum; intro j _
        simp only [euclideanLift_apply, activityVector, Real.norm_eq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hv j) 2
    _ = _ := by simp

/-- (C3)'s activity lag: ∫‖x-a‖ ≤ ½A t₀ + √N ε_x H. -/
theorem activity_lag {t₀ H εx : ℝ} (ht₀ : 0 < t₀) (hH : t₀ ≤ H) (hεx : 0 ≤ εx)
    (a : Fin N → ℝ) (x : ℝ → Fin N → ℝ) (hx : Continuous x)
    (hclose : ∀ u ∈ Icc 0 H, ∀ j, |x u j - a j * ramp t₀ u| ≤ εx) :
    (∫ u in (0 : ℝ)..H, ‖euclideanLift (x u - a)‖) ≤
      ‖euclideanLift a‖ * (t₀ / 2) + Real.sqrt N * εx * H := by
  have hH0 : 0 ≤ H := ht₀.le.trans hH
  have hc : Continuous fun u ↦ ‖euclideanLift (x u - a)‖ :=
    (euclideanLift.continuous.comp (hx.sub continuous_const)).norm
  have hrc : Continuous fun u : ℝ ↦ 1 - ramp t₀ u := continuous_const.sub (ramp_continuous t₀)
  have hpt : ∀ u ∈ Icc 0 H, ‖euclideanLift (x u - a)‖ ≤
      Real.sqrt N * εx + ‖euclideanLift a‖ * (1 - ramp t₀ u) := by
    intro u hu
    have hsplit : x u - a = (x u - ramp t₀ u • a) - (1 - ramp t₀ u) • a := by
      funext j; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
    have hr := ramp_bounds ht₀ hu.1
    rw [hsplit, map_sub]
    refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
    · apply lift_sup_norm hεx
      intro j
      have := hclose u hu j
      simpa only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mul_comm] using this
    · rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith [hr.2]), mul_comm]
  calc (∫ u in (0 : ℝ)..H, ‖euclideanLift (x u - a)‖) ≤
        ∫ u in (0 : ℝ)..H, (Real.sqrt N * εx + ‖euclideanLift a‖ * (1 - ramp t₀ u)) :=
        intervalIntegral.integral_mono_on hH0 (hc.intervalIntegrable _ _)
          ((continuous_const.add (continuous_const.mul hrc)).intervalIntegrable _ _) hpt
    _ = Real.sqrt N * εx * H + ‖euclideanLift a‖ * (t₀ / 2) := by
        have hc2 : Continuous fun u ↦ ‖euclideanLift a‖ * (1 - ramp t₀ u) :=
          continuous_const.mul hrc
        rw [intervalIntegral.integral_add intervalIntegrable_const
          (hc2.intervalIntegrable _ _),
          intervalIntegral.integral_const_mul (‖euclideanLift a‖) (fun u ↦ 1 - ramp t₀ u),
          ramp_integral_lag ht₀ hH]
        simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
        ring
    _ = _ := by ring

/-- The D4 trace from zero relaxes its integrated distance to a within A/λ of the
activity's: ∫‖r-a‖ ≤ ∫‖x-a‖ + A/λ. -/
theorem trace_lag {lam H : ℝ} (hlam : 0 < lam) (hH : 0 ≤ H) (a : Fin N → ℝ)
    (x r : ℝ → Fin N → ℝ) (hx : Continuous x) (hr : Continuous r) (hr0 : r 0 = 0)
    (heq : ∀ t ∈ Icc 0 H, ∀ j, r t j = r 0 j + ∫ s in (0 : ℝ)..t, lam * (x s j - r s j)) :
    (∫ u in (0 : ℝ)..H, ‖euclideanLift (r u - a)‖) ≤
      (∫ u in (0 : ℝ)..H, ‖euclideanLift (x u - a)‖) + ‖euclideanLift a‖ / lam := by
  set φ := fun u ↦ ‖euclideanLift (x u - a)‖ with hφ
  have hφc : Continuous φ := (euclideanLift.continuous.comp (hx.sub continuous_const)).norm
  have hφ0 : ∀ u, 0 ≤ φ u := fun _ ↦ norm_nonneg _
  let V := fun t ↦ euclideanLift (r t - a)
  have hVc : Continuous V := euclideanLift.continuous.comp (hr.sub continuous_const)
  -- the trace is differentiable inside the window with D4's derivative
  have hderiv : ∀ t ∈ Ioo 0 H, HasDerivAt V (lam • euclideanLift (x t - r t)) t := by
    intro t ht
    have hcoord : ∀ j, HasDerivAt (fun s ↦ r s j) (lam * (x t j - r t j)) t := by
      intro j
      have hg : Continuous fun s ↦ lam * (x s j - r s j) :=
        continuous_const.mul (((continuous_apply j).comp hx).sub ((continuous_apply j).comp hr))
      have hF : HasDerivAt (fun s ↦ r 0 j + ∫ u in (0 : ℝ)..s, lam * (x u j - r u j))
          (lam * (x t j - r t j)) t :=
        ((hg.integral_hasStrictDerivAt 0 t).hasDerivAt).const_add _
      apply hF.congr_of_eventuallyEq
      filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
      exact heq s ⟨hs.1.le, hs.2.le⟩ j
    have hvec : HasDerivAt (fun s ↦ r s - a) (fun j ↦ lam * (x t j - r t j)) t := by
      have := (hasDerivAt_pi.mpr hcoord).sub_const a
      simpa using this
    refine (euclideanLift.hasFDerivAt.comp_hasDerivAt t hvec).congr_deriv ?_
    change euclideanLift (fun j ↦ lam * (x t j - r t j)) = lam • euclideanLift (x t - r t)
    rw [← map_smul]; congr 1
  -- integrating factor
  have hrep : ∀ t ∈ Icc 0 H, Real.exp (lam * t) • V t - V 0 =
      ∫ s in (0 : ℝ)..t, (lam * Real.exp (lam * s)) • euclideanLift (x s - a) := by
    intro t ht
    have hint : IntervalIntegrable (fun s ↦ (lam * Real.exp (lam * s)) • euclideanLift (x s - a))
        volume 0 t :=
      ((by fun_prop : Continuous fun s : ℝ ↦ lam * Real.exp (lam * s)).smul
        (euclideanLift.continuous.comp (hx.sub continuous_const))).intervalIntegrable _ _
    have hΦ := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1
      (f := fun s ↦ Real.exp (lam * s) • V s)
      (f' := fun s ↦ (lam * Real.exp (lam * s)) • euclideanLift (x s - a))
      (((by fun_prop : Continuous fun s ↦ Real.exp (lam * s)).smul hVc).continuousOn)
      (by
        intro s hs
        have hs' : s ∈ Ioo 0 H := ⟨hs.1, hs.2.trans_le ht.2⟩
        have he : HasDerivAt (fun s ↦ Real.exp (lam * s)) (Real.exp (lam * s) * lam) s := by
          simpa using ((hasDerivAt_id s).const_mul lam).exp
        convert he.smul (hderiv s hs') using 1
        simp only [V, ← map_smul, smul_smul, ← map_add]
        congr 1; funext j
        simp only [Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul]; ring)
      hint
    rw [hΦ]
    simp only [mul_zero, Real.exp_zero, one_smul]
  have hV0 : ‖V 0‖ = ‖euclideanLift a‖ := by simp [V, hr0, norm_neg]
  have hpt : ∀ t ∈ Icc 0 H, ‖V t‖ ≤ Real.exp (-lam * t) * ‖euclideanLift a‖ +
      expConv lam 0 φ t := by
    intro t ht
    have h := hrep t ht
    have hVt : V t = Real.exp (-lam * t) • (V 0 + ∫ s in (0 : ℝ)..t,
        (lam * Real.exp (lam * s)) • euclideanLift (x s - a)) := by
      rw [← h, add_sub_cancel, smul_smul, ← Real.exp_add, show -lam * t + lam * t = 0 by ring,
        Real.exp_zero, one_smul]
    rw [hVt, norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    have hn : ‖∫ s in (0 : ℝ)..t, (lam * Real.exp (lam * s)) • euclideanLift (x s - a)‖ ≤
        lam * ∫ s in (0 : ℝ)..t, Real.exp (lam * s) * φ s := by
      refine (intervalIntegral.norm_integral_le_integral_norm ht.1).trans (le_of_eq ?_)
      rw [← intervalIntegral.integral_const_mul]
      congr 1; funext s
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (mul_pos hlam (Real.exp_pos _))]; ring
    calc Real.exp (-lam * t) * ‖V 0 + ∫ s in (0 : ℝ)..t,
          (lam * Real.exp (lam * s)) • euclideanLift (x s - a)‖ ≤
        Real.exp (-lam * t) * (‖euclideanLift a‖ +
          lam * ∫ s in (0 : ℝ)..t, Real.exp (lam * s) * φ s) := by
          apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
          exact (norm_add_le _ _).trans (by rw [hV0]; linarith)
      _ = _ := by unfold expConv; ring
  obtain ⟨-, hint⟩ := expConv_integral (ν := lam) (x₀ := 0) hH (hφc.intervalIntegrable 0 H)
  have hEc : ContinuousOn (expConv lam 0 φ) (Icc 0 H) := by
    have := (expConv_integral (ν := lam) (x₀ := 0) hH (hφc.intervalIntegrable 0 H)).1.continuousOn
    rwa [uIcc_of_le hH] at this
  have hEint : IntervalIntegrable (expConv lam 0 φ) volume 0 H :=
    hEc.intervalIntegrable_of_Icc hH
  have hE0 : ∀ t ∈ Icc 0 H, 0 ≤ expConv lam 0 φ t := by
    intro t ht
    unfold expConv
    exact mul_nonneg (Real.exp_pos _).le (by
      rw [zero_add]
      exact mul_nonneg hlam.le (intervalIntegral.integral_nonneg ht.1 fun w _ ↦
        mul_nonneg (Real.exp_pos _).le (hφ0 w)))
  have hEH := hint 0 H le_rfl hH le_rfl
  rw [expConv_zero, sub_zero, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub (hφc.intervalIntegrable _ _) hEint] at hEH
  have hIE : (∫ t in (0 : ℝ)..H, expConv lam 0 φ t) ≤ ∫ t in (0 : ℝ)..H, φ t := by
    have := hE0 H ⟨hH, le_rfl⟩
    nlinarith
  have hexpI : (∫ t in (0 : ℝ)..H, Real.exp (-lam * t)) ≤ 1 / lam := by
    have hd (t : ℝ) : HasDerivAt (fun t ↦ (1 - Real.exp (-lam * t)) / lam)
        (Real.exp (-lam * t)) t := by
      have h := ((((hasDerivAt_id t).const_mul (-lam)).exp).const_sub 1).div_const lam
      simp only [id] at h
      convert h using 1
      field_simp
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hd t)
      ((by fun_prop : Continuous fun t ↦ Real.exp (-lam * t)).intervalIntegrable _ _)]
    have h1 := Real.exp_pos (-lam * H)
    simp only [mul_zero, Real.exp_zero, sub_self, zero_div, sub_zero]
    exact div_le_div_of_nonneg_right (by linarith) hlam.le
  have hcE : Continuous fun u ↦ Real.exp (-lam * u) * ‖euclideanLift a‖ :=
    (by fun_prop : Continuous fun u ↦ Real.exp (-lam * u)).mul continuous_const
  calc (∫ u in (0 : ℝ)..H, ‖euclideanLift (r u - a)‖) ≤
        ∫ u in (0 : ℝ)..H, (Real.exp (-lam * u) * ‖euclideanLift a‖ + expConv lam 0 φ u) :=
        intervalIntegral.integral_mono_on hH (hVc.norm.intervalIntegrable _ _)
          ((hcE.intervalIntegrable _ _).add hEint) hpt
    _ = (∫ u in (0 : ℝ)..H, Real.exp (-lam * u)) * ‖euclideanLift a‖ +
        ∫ u in (0 : ℝ)..H, expConv lam 0 φ u := by
        rw [intervalIntegral.integral_add (hcE.intervalIntegrable _ _) hEint,
          intervalIntegral.integral_mul_const]
    _ ≤ 1 / lam * ‖euclideanLift a‖ + ∫ u in (0 : ℝ)..H, φ u :=
        add_le_add (mul_le_mul_of_nonneg_right hexpI (norm_nonneg _)) hIE
    _ = _ := by ring

end
end MindFormal.A798CoPresentRecruit

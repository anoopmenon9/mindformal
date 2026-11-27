import MindFormal.Run.ResponsivePerturbation.Linearization
import MindFormal.Run.OwnCorridor

set_option linter.style.header false
set_option linter.style.longLine false

/-! A flow near a C² point: local Lipschitz and Taylor bounds, an a-priori bootstrap keeping an
additively perturbed integral-equation path near the unperturbed one, and the first-variation
remainder `‖x - y - χ z‖ = O(χ²)` uniformly on the window. -/
namespace MindFormal.A705SupportPrograms
noncomputable section
open Set MeasureTheory Metric
open scoped NNReal Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
theorem segment_norm_le {y z u : E} (hu : u ∈ segment ℝ y z) : ‖u - y‖ ≤ ‖z - y‖ := by
  rw [segment_eq_image'] at hu
  obtain ⟨θ, hθ, rfl⟩ := hu
  rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg hθ.1]
  exact mul_le_of_le_one_left (norm_nonneg _) hθ.2

/-- Local bounds from C² regularity at a point. -/
theorem local_bounds {F : E → E} {s0 : E} (hF : ContDiffAt ℝ 2 F s0) :
    ∃ r > 0, ∃ L K : ℝ, 0 ≤ L ∧ 0 ≤ K ∧
      ContinuousOn F (closedBall s0 r) ∧
      ContinuousOn (fderiv ℝ F) (closedBall s0 r) ∧
      (∀ y ∈ closedBall s0 r, ‖fderiv ℝ F y‖ ≤ L) ∧
      (∀ y ∈ closedBall s0 r, ∀ z ∈ closedBall s0 r, ‖F z - F y‖ ≤ L * ‖z - y‖) ∧
      (∀ y ∈ closedBall s0 r, ∀ z ∈ closedBall s0 r,
        ‖F z - F y - fderiv ℝ F y (z - y)‖ ≤ K * ‖z - y‖ ^ 2) := by
  obtain ⟨u, hu, hFu⟩ := hF.contDiffOn (m := 2) le_rfl (by simp)
  obtain ⟨r0, hr0, hball⟩ := Metric.mem_nhds_iff.mp hu
  have hV : IsOpen (ball s0 r0) := isOpen_ball
  have hFV : ContDiffOn ℝ 2 F (ball s0 r0) := hFu.mono hball
  have hr : 0 < r0 / 2 := by positivity
  have hsub : closedBall s0 (r0 / 2) ⊆ ball s0 r0 := closedBall_subset_ball (by linarith)
  have hdiff : ∀ y ∈ ball s0 r0, HasFDerivAt F (fderiv ℝ F y) y := fun y hy ↦
    (((hFV.differentiableOn (by norm_num)) y hy).differentiableAt (hV.mem_nhds hy)).hasFDerivAt
  have hcF : ContinuousOn F (ball s0 r0) := hFV.continuousOn
  have hcD : ContinuousOn (fderiv ℝ F) (ball s0 r0) := hFV.continuousOn_fderiv_of_isOpen hV (by norm_num)
  have hD1 : ContDiffOn ℝ 1 (fderiv ℝ F) (ball s0 r0) := hFV.fderiv_of_isOpen hV (by norm_num)
  have hdiff2 : ∀ y ∈ ball s0 r0, HasFDerivAt (fderiv ℝ F) (fderiv ℝ (fderiv ℝ F) y) y := fun y hy ↦
    (((hD1.differentiableOn (by norm_num)) y hy).differentiableAt (hV.mem_nhds hy)).hasFDerivAt
  have hcD2 : ContinuousOn (fderiv ℝ (fderiv ℝ F)) (ball s0 r0) := hD1.continuousOn_fderiv_of_isOpen hV le_rfl
  have hcomp : IsCompact (closedBall s0 (r0 / 2)) := isCompact_closedBall s0 _
  obtain ⟨L0, hL0⟩ := hcomp.exists_bound_of_continuousOn (hcD.mono hsub)
  obtain ⟨K0, hK0⟩ := hcomp.exists_bound_of_continuousOn (hcD2.mono hsub)
  have hconv : Convex ℝ (closedBall s0 (r0 / 2)) := convex_closedBall s0 _
  refine ⟨r0 / 2, hr, max L0 0, max K0 0, le_max_right _ _, le_max_right _ _, hcF.mono hsub, hcD.mono hsub,
    fun y hy ↦ (hL0 y hy).trans (le_max_left _ _), fun y hy z hz ↦ ?_, fun y hy z hz ↦ ?_⟩
  · exact hconv.norm_image_sub_le_of_norm_hasFDerivWithin_le
      (fun v hv ↦ (hdiff v (hsub hv)).hasFDerivWithinAt) (fun v hv ↦ (hL0 v hv).trans (le_max_left _ _)) hy hz
  · have hseg : segment ℝ y z ⊆ closedBall s0 (r0 / 2) := hconv.segment_subset hy hz
    have hg : ∀ v ∈ segment ℝ y z, HasFDerivWithinAt (fun v ↦ F v - fderiv ℝ F y v)
        (fderiv ℝ F v - fderiv ℝ F y) (segment ℝ y z) v := fun v hv ↦
      ((hdiff v (hsub (hseg hv))).sub (fderiv ℝ F y).hasFDerivAt).hasFDerivWithinAt
    have hbd : ∀ v ∈ segment ℝ y z, ‖fderiv ℝ F v - fderiv ℝ F y‖ ≤ max K0 0 * ‖z - y‖ := by
      intro v hv
      have h1 : ‖fderiv ℝ F v - fderiv ℝ F y‖ ≤ max K0 0 * ‖v - y‖ :=
        hconv.norm_image_sub_le_of_norm_hasFDerivWithin_le
          (fun q hq ↦ (hdiff2 q (hsub hq)).hasFDerivWithinAt) (fun q hq ↦ (hK0 q hq).trans (le_max_left _ _))
          hy (hseg hv)
      exact h1.trans (mul_le_mul_of_nonneg_left (segment_norm_le hv) (le_max_right _ _))
    have hmv := (convex_segment y z).norm_image_sub_le_of_norm_hasFDerivWithin_le hg hbd
      (left_mem_segment ℝ y z) (right_mem_segment ℝ y z)
    have heq : (F z - fderiv ℝ F y z) - (F y - fderiv ℝ F y y) = F z - F y - fderiv ℝ F y (z - y) := by
      rw [map_sub]; abel
    rw [heq] at hmv
    calc _ ≤ max K0 0 * ‖z - y‖ * ‖z - y‖ := hmv
      _ = max K0 0 * ‖z - y‖ ^ 2 := by ring

omit [FiniteDimensional ℝ E] in
/-- An additively perturbed integral-equation path stays near the unperturbed one, satisfies its
equation throughout, and its first-variation remainder is `O(χ²)`. -/
theorem first_variation {F : E → E} {s0 : E} {r L K T χ W : ℝ} (hr : 0 < r) (hL : 0 ≤ L) (hK : 0 ≤ K)
    (hT : 0 ≤ T) (hW : 0 ≤ W)
    (hcF : ContinuousOn F (closedBall s0 r)) (hcD : ContinuousOn (fderiv ℝ F) (closedBall s0 r))
    (hDL : ∀ y ∈ closedBall s0 r, ‖fderiv ℝ F y‖ ≤ L)
    (hLip : ∀ y ∈ closedBall s0 r, ∀ z ∈ closedBall s0 r, ‖F z - F y‖ ≤ L * ‖z - y‖)
    (hTay : ∀ y ∈ closedBall s0 r, ∀ z ∈ closedBall s0 r,
      ‖F z - F y - fderiv ℝ F y (z - y)‖ ≤ K * ‖z - y‖ ^ 2)
    {x y w z : ℝ → E} (hx : Continuous x) (hy : Continuous y) (hz : Continuous z)
    (hyb : ∀ t ∈ Icc 0 T, y t ∈ closedBall s0 (r / 2))
    (hyeq : ∀ t ∈ Icc 0 T, y t = s0 + ∫ s in (0 : ℝ)..t, F (y s))
    (hwW : ∀ t ∈ Icc 0 T, ‖w t‖ ≤ W)
    (hzeq : ∀ t ∈ Icc 0 T, z t = (∫ s in (0 : ℝ)..t, fderiv ℝ F (y s) (z s)) + w t)
    (hx0 : x 0 = s0)
    (hxeq : ∀ t ∈ Icc 0 T, (∀ s ∈ Icc 0 t, ‖x s - y s‖ ≤ r / 2) →
      x t = s0 + (∫ s in (0 : ℝ)..t, F (x s)) + χ • w t)
    (hsmall : |χ| * W * Real.exp (L * T) < r / 2) :
    ∀ t ∈ Icc 0 T, ‖x t - y t‖ ≤ |χ| * W * Real.exp (L * t) ∧
      x t = s0 + (∫ s in (0 : ℝ)..t, F (x s)) + χ • w t ∧
      ‖x t - y t - χ • z t‖ ≤ K * (|χ| * W * Real.exp (L * T)) ^ 2 * T * Real.exp (L * T) := by
  have hy0 : y 0 = s0 := by have := hyeq 0 ⟨le_rfl, hT⟩; simpa using this
  have hball (s : ℝ) (hs : s ∈ Icc 0 T) (hd : ‖x s - y s‖ ≤ r / 2) : x s ∈ closedBall s0 r ∧ y s ∈ closedBall s0 r := by
    have h1 := hyb s hs
    rw [mem_closedBall, dist_eq_norm] at h1
    constructor
    · rw [mem_closedBall, dist_eq_norm]
      calc ‖x s - s0‖ = ‖(x s - y s) + (y s - s0)‖ := by rw [sub_add_sub_cancel]
        _ ≤ ‖x s - y s‖ + ‖y s - s0‖ := norm_add_le _ _
        _ ≤ r := by linarith
    · rw [mem_closedBall, dist_eq_norm]; linarith
  -- the Gronwall estimate on any prefix where the path stays near
  have gron (t : ℝ) (ht : t ∈ Icc 0 T) (hpre : ∀ s ∈ Icc 0 t, ‖x s - y s‖ ≤ r / 2) :
      ∀ s ∈ Icc 0 t, ‖x s - y s‖ ≤ |χ| * W * Real.exp (L * s) := by
    have hcomp (s : ℝ) (hs : s ∈ Icc 0 t) : s ∈ Icc 0 T := ⟨hs.1, hs.2.trans ht.2⟩
    have hFx : ContinuousOn (fun s ↦ F (x s)) (Icc 0 t) :=
      hcF.comp hx.continuousOn (fun s hs ↦ (hball s (hcomp s hs) (hpre s hs)).1)
    have hFy : ContinuousOn (fun s ↦ F (y s)) (Icc 0 t) :=
      hcF.comp hy.continuousOn (fun s hs ↦ (hball s (hcomp s hs) (hpre s hs)).2)
    apply pathwise_integral_gronwall (mul_nonneg (abs_nonneg χ) hW) hL (fun s ↦ ‖x s - y s‖)
      (hx.sub hy).norm (fun _ _ ↦ norm_nonneg _)
    intro s hs
    have hst : Icc 0 s ⊆ Icc 0 t := Icc_subset_Icc le_rfl hs.2
    have hxs := hxeq s (hcomp s hs) (fun q hq ↦ hpre q (hst hq))
    have hys := hyeq s (hcomp s hs)
    have hdiff : x s - y s = (∫ q in (0 : ℝ)..s, F (x q) - F (y q)) + χ • w s := by
      rw [hxs, hys, intervalIntegral.integral_sub ((hFx.mono hst).intervalIntegrable_of_Icc hs.1)
        ((hFy.mono hst).intervalIntegrable_of_Icc hs.1)]
      abel
    have hint : ‖∫ q in (0 : ℝ)..s, F (x q) - F (y q)‖ ≤ ∫ q in (0 : ℝ)..s, L * ‖x q - y q‖ := by
      apply intervalIntegral.norm_integral_le_of_norm_le hs.1
      · filter_upwards with q hq
        have hq' : q ∈ Icc 0 t := ⟨hq.1.le, hq.2.trans hs.2⟩
        obtain ⟨h1, h2⟩ := hball q (hcomp q hq') (hpre q hq')
        exact hLip _ h2 _ h1
      · exact ((continuous_const.mul (hx.sub hy).norm).intervalIntegrable _ _)
    rw [hdiff]
    have hws : ‖χ • w s‖ ≤ |χ| * W := by
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (hwW s (hcomp s hs)) (abs_nonneg χ)
    rw [intervalIntegral.integral_const_mul] at hint
    calc _ ≤ ‖∫ q in (0 : ℝ)..s, F (x q) - F (y q)‖ + ‖χ • w s‖ := norm_add_le _ _
      _ ≤ _ := by linarith
  -- the bootstrap: the path never leaves the half-radius tube
  have hexp (s : ℝ) (hs : s ∈ Icc 0 T) : |χ| * W * Real.exp (L * s) ≤ |χ| * W * Real.exp (L * T) :=
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hs.2 hL))
      (mul_nonneg (abs_nonneg χ) hW)
  have hall : ∀ s ∈ Icc 0 T, ‖x s - y s‖ ≤ r / 2 := by
    let T' : ℝ≥0 := ⟨T, hT⟩
    have hbar := continuous_prefix_barrier (C := Unit) (T := T') (fun s _ ↦ ‖x s - y s‖) (fun _ ↦ r / 2)
      (fun _ ↦ ((hx.sub hy).norm).comp NNReal.continuous_coe)
      (fun _ ↦ by simp [hx0, hy0]; linarith)
      (fun t ht hpre s hs _ ↦ by
        have htT : (t : ℝ) ∈ Icc 0 T := ⟨t.coe_nonneg, by exact_mod_cast ht⟩
        have hpre' : ∀ q ∈ Icc 0 (t : ℝ), ‖x q - y q‖ ≤ r / 2 := fun q hq ↦ by
          have := hpre q.toNNReal (by rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hq.1]; exact hq.2) ()
          rwa [Real.coe_toNNReal _ hq.1] at this
        have hs' : (s : ℝ) ∈ Icc 0 (t : ℝ) := ⟨s.coe_nonneg, by exact_mod_cast hs⟩
        have := gron t htT hpre' s hs'
        have := hexp s ⟨hs'.1, hs'.2.trans htT.2⟩
        linarith)
    intro s hs
    have := hbar s.toNNReal (by rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hs.1]; exact hs.2) ()
    rw [Real.coe_toNNReal _ hs.1] at this
    exact this.le
  have hbound := gron T ⟨hT, le_rfl⟩ hall
  have heqn (t : ℝ) (ht : t ∈ Icc 0 T) := hxeq t ht (fun s hs ↦ hall s ⟨hs.1, hs.2.trans ht.2⟩)
  -- the remainder through the linearized equation
  let pr : ℝ → ℝ := fun s ↦ projIcc 0 T hT s
  have hpr : Continuous pr := continuous_subtype_val.comp continuous_projIcc
  have hprI (s : ℝ) : pr s ∈ Icc 0 T := (projIcc 0 T hT s).2
  have hprEq (s : ℝ) (hs : s ∈ Icc 0 T) : pr s = s := by simp [pr, projIcc_of_mem hT hs]
  have hxb (s : ℝ) : x (pr s) ∈ closedBall s0 r := (hball _ (hprI s) (hall _ (hprI s))).1
  have hyb' (s : ℝ) : y (pr s) ∈ closedBall s0 r := (hball _ (hprI s) (hall _ (hprI s))).2
  have hfC : Continuous fun s ↦ F (x (pr s)) :=
    hcF.comp_continuous (hx.comp hpr) hxb
  have hgC : Continuous fun s ↦ F (y (pr s)) :=
    hcF.comp_continuous (hy.comp hpr) hyb'
  have hAC : Continuous fun s ↦ fderiv ℝ F (y (pr s)) :=
    hcD.comp_continuous (hy.comp hpr) hyb'
  have hcongr (t : ℝ) (ht : t ∈ Icc 0 T) (φ : E → E) :
      (∫ s in (0 : ℝ)..t, φ (x (pr s))) = ∫ s in (0 : ℝ)..t, φ (x s) := by
    apply intervalIntegral.integral_congr
    intro s hs
    rw [uIcc_of_le ht.1] at hs
    simp only [hprEq s ⟨hs.1, hs.2.trans ht.2⟩]
  have hcongry (t : ℝ) (ht : t ∈ Icc 0 T) (φ : E → E) :
      (∫ s in (0 : ℝ)..t, φ (y (pr s))) = ∫ s in (0 : ℝ)..t, φ (y s) := by
    apply intervalIntegral.integral_congr
    intro s hs
    rw [uIcc_of_le ht.1] at hs
    simp only [hprEq s ⟨hs.1, hs.2.trans ht.2⟩]
  have hcongrz (t : ℝ) (ht : t ∈ Icc 0 T) :
      (∫ s in (0 : ℝ)..t, fderiv ℝ F (y (pr s)) (z s)) = ∫ s in (0 : ℝ)..t, fderiv ℝ F (y s) (z s) := by
    apply intervalIntegral.integral_congr
    intro s hs
    rw [uIcc_of_le ht.1] at hs
    simp only [hprEq s ⟨hs.1, hs.2.trans ht.2⟩]
  have hrem := ResponsivePerturbation.linearization_remainder_bound x y z w
    (fun s ↦ F (x (pr s))) (fun s ↦ F (y (pr s))) (fun s ↦ fderiv ℝ F (y (pr s))) s0 χ T L
    (K * (|χ| * W * Real.exp (L * T)) ^ 2) hT hL (by positivity) hx hy hz hfC hgC hAC
    (fun t ht ↦ by rw [hcongr t ht F]; exact heqn t ht)
    (fun t ht ↦ by rw [hcongry t ht F]; exact hyeq t ht)
    (fun t ht ↦ by rw [hcongrz t ht]; exact hzeq t ht)
    (fun t ht ↦ hDL _ (hyb' t))
    (fun t ht ↦ by
      simp only [hprEq t ht]
      obtain ⟨h1, h2⟩ := hball t ht (hall t ht)
      refine (hTay _ h2 _ h1).trans ?_
      have hb := (hbound t ht).trans (hexp t ht)
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hb 2) hK)
  intro t ht
  refine ⟨hbound t ht, heqn t ht, (hrem t ht).trans ?_⟩
  have := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 hL)
  have hε : 0 ≤ K * (|χ| * W * Real.exp (L * T)) ^ 2 * T := by positivity
  exact mul_le_mul_of_nonneg_left this hε

end
end MindFormal.A705SupportPrograms

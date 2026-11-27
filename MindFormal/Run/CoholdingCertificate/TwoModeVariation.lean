import MindFormal.Run.CoholdingCertificate.VectorVariation
import MindFormal.Tools.DeterministicBrownianShift.TwoModeKernel
set_option linter.style.header false

namespace MindFormal.CoholdingCertificate
noncomputable section
open Set MeasureTheory DeterministicBrownianShift

variable {D : Type*} [Fintype D]

/-- Full row variation in the two orthogonal modes. This identity is
derived from the complete vector integral equation, without differentiating
the cumulative Brownian innovation or suppressing a row component. -/
theorem two_mode_variation (S : Submodule ℝ (EuclideanSpace ℝ D))
    {H : ℝ} (hH : 0 ≤ H) (w ξ F : ℝ → EuclideanSpace ℝ D) (μ ν : ℝ → ℝ)
    (w₀ : EuclideanSpace ℝ D) (hw : Continuous w) (hξ : Continuous ξ)
    (hF : Continuous F) (hμ : Continuous μ) (hν : Continuous ν)
    (heq : ∀ t ∈ Icc 0 H, w t = w₀ +
      (∫ s in (0 : ℝ)..t, F s - μ s • S.starProjection (w s) -
        ν s • Sᗮ.starProjection (w s)) + ξ t) :
    w H = twoMode S (doseRetention μ H) (doseRetention ν H) w₀ +
      (∫ t in (0 : ℝ)..H, twoModeKernel S μ ν H t (F t)) +
      (ξ H - ∫ t in (0 : ℝ)..H,
        (doseKernel μ H t * μ t) • S.starProjection (ξ t) +
          (doseKernel ν H t * ν t) • Sᗮ.starProjection (ξ t)) := by
  have hPP (z : EuclideanSpace ℝ D) :
      S.starProjection (S.starProjection z) = S.starProjection z :=
    S.starProjection_eq_self_iff.mpr (S.starProjection_apply_mem z)
  have hPQ (z : EuclideanSpace ℝ D) : S.starProjection (Sᗮ.starProjection z) = 0 := by
    rw [S.starProjection_orthogonal_val, map_sub, hPP, sub_self]
  have hQP (z : EuclideanSpace ℝ D) : Sᗮ.starProjection (S.starProjection z) = 0 := by
    rw [S.starProjection_orthogonal_val, hPP, sub_self]
  have hQQ (z : EuclideanSpace ℝ D) :
      Sᗮ.starProjection (Sᗮ.starProjection z) = Sᗮ.starProjection z :=
    Sᗮ.starProjection_eq_self_iff.mpr (Sᗮ.starProjection_apply_mem z)
  have hmode (L : EuclideanSpace ℝ D →L[ℝ] EuclideanSpace ℝ D)
      (r : ℝ → ℝ) (hr : Continuous r)
      (hdiag : ∀ s, L (F s - μ s • S.starProjection (w s) -
        ν s • Sᗮ.starProjection (w s)) = L (F s) - r s • L (w s)) :
      L (w H) = doseRetention r H • L w₀ +
        (∫ t in (0 : ℝ)..H, doseKernel r H t • L (F t)) +
        (L (ξ H) - ∫ t in (0 : ℝ)..H, (doseKernel r H t * r t) • L (ξ t)) := by
    apply euclidean_variation hH (fun t ↦ L (w t)) (fun t ↦ L (ξ t))
      (fun t ↦ L (F t)) r (L w₀) (L.continuous.comp hw)
      (L.continuous.comp hξ) (L.continuous.comp hF) hr
    intro t ht
    have h := congrArg L (heq t ht)
    have hI : IntervalIntegrable (fun s ↦ F s - μ s • S.starProjection (w s) -
        ν s • Sᗮ.starProjection (w s)) volume 0 t :=
      ((hF.sub (hμ.smul (S.starProjection.continuous.comp hw))).sub
        (hν.smul (Sᗮ.starProjection.continuous.comp hw))).intervalIntegrable 0 t
    rw [map_add, map_add, ← L.intervalIntegral_comp_comm hI] at h
    simpa only [hdiag] using h
  have hP := hmode S.starProjection μ hμ (by
    intro s
    simp only [map_sub, map_smul, hPP, hPQ, smul_zero, sub_zero])
  have hQ := hmode Sᗮ.starProjection ν hν (by
    intro s
    simp only [map_sub, map_smul, hQP, hQQ, smul_zero, sub_zero])
  have hμI : IntervalIntegrable μ volume 0 H := hμ.intervalIntegrable 0 H
  have hνI : IntervalIntegrable ν volume 0 H := hν.intervalIntegrable 0 H
  have hPF : IntervalIntegrable (fun t ↦ doseKernel μ H t • S.starProjection (F t))
      volume 0 H := ((S.starProjection.continuous.comp hF).intervalIntegrable 0 H).continuousOn_smul
        (doseKernel_continuousOn hμI)
  have hQF : IntervalIntegrable (fun t ↦ doseKernel ν H t • Sᗮ.starProjection (F t))
      volume 0 H := by
    exact ((Sᗮ.starProjection.continuous.comp hF).intervalIntegrable 0 H).continuousOn_smul
      (doseKernel_continuousOn hνI)
  have hPξ : IntervalIntegrable (fun t ↦
      (doseKernel μ H t * μ t) • S.starProjection (ξ t)) volume 0 H :=
    (doseKernel_loss_integrable hμI).smul_continuousOn
      (S.starProjection.continuous.comp hξ).continuousOn
  have hQξ : IntervalIntegrable (fun t ↦
      (doseKernel ν H t * ν t) • Sᗮ.starProjection (ξ t)) volume 0 H :=
    (doseKernel_loss_integrable hνI).smul_continuousOn
      (Sᗮ.starProjection.continuous.comp hξ).continuousOn
  calc
    w H = S.starProjection (w H) + Sᗮ.starProjection (w H) :=
      (S.starProjection_add_starProjection_orthogonal _).symm
    _ = _ := by
      rw [hP, hQ]
      unfold twoModeKernel twoMode
      rw [intervalIntegral.integral_add hPF hQF, intervalIntegral.integral_add hPξ hQξ]
      conv_rhs =>
        arg 2
        arg 1
        rw [← S.starProjection_add_starProjection_orthogonal (ξ H)]
      abel

end
end MindFormal.CoholdingCertificate

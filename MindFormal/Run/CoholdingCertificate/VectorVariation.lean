import MindFormal.Run.NativeWriterKernel
set_option linter.style.header false

namespace MindFormal.CoholdingCertificate
noncomputable section
open Set MeasureTheory

variable {D : Type*} [Fintype D]

/-- The existing scalar by-parts identity lifted to a finite Euclidean
row. The continuous cumulative noise is not differentiated. -/
theorem euclidean_variation {H : ℝ} (hH : 0 ≤ H)
    (w ξ F : ℝ → EuclideanSpace ℝ D) (μ : ℝ → ℝ) (w₀ : EuclideanSpace ℝ D)
    (hw : Continuous w) (hξ : Continuous ξ) (hF : Continuous F) (hμ : Continuous μ)
    (heq : ∀ t ∈ Icc 0 H,
      w t = w₀ + (∫ s in (0 : ℝ)..t, F s - μ s • w s) + ξ t) :
    w H = doseRetention μ H • w₀ +
      (∫ t in (0 : ℝ)..H, doseKernel μ H t • F t) +
      (ξ H - ∫ t in (0 : ℝ)..H, (doseKernel μ H t * μ t) • ξ t) := by
  have hμI : IntervalIntegrable μ volume 0 H := hμ.intervalIntegrable 0 H
  have hFI : IntervalIntegrable F volume 0 H := hF.intervalIntegrable 0 H
  have hKF : IntervalIntegrable (fun t ↦ doseKernel μ H t • F t) volume 0 H :=
    hFI.continuousOn_smul (doseKernel_continuousOn hμI)
  have hKξ : IntervalIntegrable
      (fun t ↦ (doseKernel μ H t * μ t) • ξ t) volume 0 H :=
    (doseKernel_loss_integrable hμI).smul_continuousOn hξ.continuousOn
  ext j
  let p : EuclideanSpace ℝ D →L[ℝ] ℝ := PiLp.proj 2 (fun _ : D ↦ ℝ) j
  have hp (z : EuclideanSpace ℝ D) : p z = z j := rfl
  have hscalar := linear_variation_kernel hH (fun t ↦ p (w t)) (fun t ↦ p (ξ t)) μ
    (fun t ↦ p (F t)) hμI
    ((p.continuous.comp hF).intervalIntegrable 0 H)
    (p.continuous.comp hw) (p.continuous.comp hξ) (W0 := p w₀)
    (by
      intro t ht
      have hh := congrArg p (heq t ht)
      have hI : IntervalIntegrable (fun s ↦ F s - μ s • w s) volume 0 t :=
        (hF.sub (hμ.smul hw)).intervalIntegrable 0 t
      rw [map_add, map_add, ← p.intervalIntegral_comp_comm hI] at hh
      simpa only [map_sub, map_smul, smul_eq_mul] using hh)
  have h₁ := p.intervalIntegral_comp_comm hKF
  have h₂ := p.intervalIntegral_comp_comm hKξ
  simp only [map_smul, smul_eq_mul] at h₁ h₂
  simp only [hp] at hscalar h₁ h₂
  simpa only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
    ← h₁, ← h₂] using hscalar

end
end MindFormal.CoholdingCertificate

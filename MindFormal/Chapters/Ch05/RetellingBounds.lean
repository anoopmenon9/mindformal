import MindFormal.Chapters.Ch05.RetellingOwn
set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false
namespace MindFormal.Retelling
noncomputable section
open Set MeasureTheory
open scoped NNReal BigOperators
variable {N n : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ]

/-- F2.4's residual is evaluated at the actual contrast and contains the
entire native forcing and loss, including all other rows and moving parts. -/
def detailResidual (G : PhysicalGlobalData N n T Λ) (d b c : Fin N)
    (γ w : ℝ) (s : ℝ) :=
  detailForcing G d b c s-detailLoss G d c s*detail G d b c s-
    γ*(w-detail G d b c s)

theorem detailResidual_integrable (G : PhysicalGlobalData N n T Λ) (d b c : Fin N)
    (γ w : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    IntervalIntegrable (detailResidual G d b c γ w) volume 0 t := by
  exact ((detailForcing_integrable G d b c ht).sub
    ((detailLoss_integrable G d c ht).mul_continuousOn (detail_continuous G d b c).continuousOn)).sub
      (((continuous_const.sub (detail_continuous G d b c)).const_mul γ).intervalIntegrable 0 t)

theorem detail_constant_loss_history (G : PhysicalGlobalData N n T Λ) (d b c : Fin N)
    (γ w : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    detail G d b c t-w = doseRetention (fun _ ↦ γ) t*(detail G d b c 0-w)+
      (∫ s in (0 : ℝ)..t, doseKernel (fun _ ↦ γ) t s*detailResidual G d b c γ w s)+
      (detailNoise G d b c t-∫ s in (0 : ℝ)..t,
        doseKernel (fun _ ↦ γ) t s*γ*detailNoise G d b c s) := by
  apply linear_variation_kernel ht (fun s ↦ detail G d b c s-w)
    (detailNoise G d b c) (fun _ ↦ γ) (detailResidual G d b c γ w)
    intervalIntegrable_const (detailResidual_integrable G d b c γ w ht)
    ((detail_continuous G d b c).sub continuous_const) (detailNoise_continuous G d b c)
  intro s hs
  have h := detail_increment G d b c le_rfl hs.1
  have he : (fun u ↦ detailResidual G d b c γ w u-γ*(detail G d b c u-w)) =
      fun u ↦ detailForcing G d b c u-detailLoss G d c u*detail G d b c u := by
    funext u; unfold detailResidual; ring
  rw [he]
  have hz : detailNoise G d b c 0 = 0 := by simp [detailNoise,G.driver_zero]
  rw [hz] at h
  linarith

/-- The exact F2.4 comparison bound on the complete actual contrast.
The bounded-noise hypothesis is pathwise here; RetellingBox derives its
probability from stopped original innovations, rather than assuming an event. -/
theorem detail_comparison (G : PhysicalGlobalData N n T Λ) (d b c : Fin N)
    {γ w start e0 ε noise t : ℝ} (hγ : 0 < γ) (ht : 0 ≤ t)
    (h0 : |detail G d b c 0-start| ≤ e0)
    (hr : ∀ s ∈ Icc 0 t, |detailResidual G d b c γ w s| ≤ ε)
    (hn : ∀ s ∈ Icc 0 t, |detailNoise G d b c s| ≤ noise) :
    |detail G d b c t-(w+(start-w)*Real.exp (-γ*t))| ≤
      e0*Real.exp (-γ*t)+(ε/γ)*(1-Real.exp (-γ*t))+2*noise := by
  have hret : doseRetention (fun _ ↦ γ) t = Real.exp (-γ*t) := by
    simp [doseRetention]; ring_nf
  have he : detail G d b c t-(w+(start-w)*Real.exp (-γ*t)) =
      doseRetention (fun _ ↦ γ) t*(detail G d b c 0-start)+
      (∫ s in (0 : ℝ)..t, doseKernel (fun _ ↦ γ) t s*detailResidual G d b c γ w s)+
      (detailNoise G d b c t-∫ s in (0 : ℝ)..t,
        doseKernel (fun _ ↦ γ) t s*γ*detailNoise G d b c s) := by
    have h := detail_constant_loss_history G d b c γ w ht
    rw [hret] at h ⊢
    linarith
  have hb := damped_vector_bound ht (μ := fun _ ↦ γ) intervalIntegrable_const
    (fun _ _ ↦ hγ.le) (detailNoise_continuous G d b c).continuousOn
    (by simpa only [Real.norm_eq_abs] using hn) he
  have hf := forcingBill_le_loss ht (μ := fun _ ↦ γ) intervalIntegrable_const
    (detailResidual_integrable G d b c γ w ht)
    (ℓ := ε/γ) (by
      intro s hs
      rw [Real.norm_eq_abs]
      convert hr s hs using 1; field_simp)
  have hi := mul_le_mul_of_nonneg_left h0 (Real.exp_pos (-γ*t)).le
  rw [Real.norm_eq_abs,hret] at hb
  rw [hret] at hf
  rw [Real.norm_eq_abs] at hb
  nlinarith

end
end MindFormal.Retelling

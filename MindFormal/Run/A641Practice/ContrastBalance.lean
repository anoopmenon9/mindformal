import MindFormal.Run.A641Practice.Contrast

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.A641Practice
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped NNReal
variable {Ω T Λ J : Type*} [MeasurableSpace Ω] {N n : ℕ}
  [Fintype T] [Fintype Λ] [Fintype J]

def historyMean (μ : Measure Ω) (H : ℝ) (f : ℝ → Ω → ℝ) : ℝ :=
  (∫ ω, (∫ s in (0:ℝ)..H, f s ω) ∂μ)/H

def historyCov (μ : Measure Ω) (H : ℝ) (f g : ℝ → Ω → ℝ) : ℝ :=
  historyMean μ H (fun s ω ↦ f s ω*g s ω)-historyMean μ H f*historyMean μ H g

/-- The actual native contrast balance on a stationary finite window.
Stationarity removes the expected endpoint change; the original contrast
innovation expectation is retained. No stopped local mean is discarded. -/
theorem contrast_mean_balance (E : StateExperiment Ω N n T Λ J) (i j k : Fin N)
    {H : ℝ} (hH : 0 < H)
    (h0 : Integrable (fun ω ↦ contrast (E.supportHistory ω) i j k 0) E.ground.μ)
    (hF : Integrable (fun ω ↦ ∫ s in (0:ℝ)..H,
      contrastForcing (E.supportHistory ω) i j k s) E.ground.μ)
    (hP : Integrable (fun ω ↦ ∫ s in (0:ℝ)..H,
      contrastLoss (E.supportHistory ω) i s*contrast (E.supportHistory ω) i j k s) E.ground.μ)
    (hN : Integrable (fun ω ↦ contrastNoise (E.supportHistory ω) i j k H) E.ground.μ)
    (stationary : IdentDistrib (fun ω ↦ contrast (E.supportHistory ω) i j k H)
      (fun ω ↦ contrast (E.supportHistory ω) i j k 0) E.ground.μ E.ground.μ) :
    historyMean E.ground.μ H (fun s ω ↦ contrastLoss (E.supportHistory ω) i s)*
      historyMean E.ground.μ H (fun s ω ↦ contrast (E.supportHistory ω) i j k s) =
    historyMean E.ground.μ H (fun s ω ↦ contrastForcing (E.supportHistory ω) i j k s)-
      historyCov E.ground.μ H (fun s ω ↦ contrastLoss (E.supportHistory ω) i s)
        (fun s ω ↦ contrast (E.supportHistory ω) i j k s)+
      (∫ ω, contrastNoise (E.supportHistory ω) i j k H ∂E.ground.μ)/H := by
  have he : (fun ω ↦ contrast (E.supportHistory ω) i j k H) =ᵐ[E.ground.μ]
      fun ω ↦ contrast (E.supportHistory ω) i j k 0+
        ((∫ s in (0:ℝ)..H, contrastForcing (E.supportHistory ω) i j k s)-
          (∫ s in (0:ℝ)..H, contrastLoss (E.supportHistory ω) i s*
            contrast (E.supportHistory ω) i j k s))+
        contrastNoise (E.supportHistory ω) i j k H := by
    apply Filter.Eventually.of_forall
    intro ω
    dsimp only
    have hc : Continuous (fun s ↦ contrast (E.supportHistory ω) i j k s) := by
      unfold contrast PhysicalGlobalData.W mindRelation
      fun_prop
    rw [← intervalIntegral.integral_sub
      (contrast_forcing_integrable (E.supportHistory ω) i j k hH.le)
      ((contrast_loss_integrable (E.supportHistory ω) i hH.le).mul_continuousOn hc.continuousOn)]
    exact contrast_equation _ i j k hH.le
  have hb := stationary.integral_eq
  have hsum := integral_add (h0.add (hF.sub hP)) hN
  have hsum0 := integral_add h0 (hF.sub hP)
  have hsub := integral_sub hF hP
  simp only [Pi.add_apply,Pi.sub_apply] at hsum hsum0 hsub
  rw [integral_congr_ae he,hsum,hsum0,hsub] at hb
  have hz : (∫ ω, (∫ s in (0:ℝ)..H,
      contrastLoss (E.supportHistory ω) i s*contrast (E.supportHistory ω) i j k s) ∂E.ground.μ) =
    (∫ ω, (∫ s in (0:ℝ)..H, contrastForcing (E.supportHistory ω) i j k s) ∂E.ground.μ)+
      (∫ ω, contrastNoise (E.supportHistory ω) i j k H ∂E.ground.μ) := by linarith only [hb]
  dsimp only [historyCov,historyMean]
  rw [hz,add_div]
  ring

theorem contrast_noise_mean_of_martingale (E : StateExperiment Ω N n T Λ J) (i j k : Fin N)
    (hM : Martingale (fun t : ℝ≥0 ↦ fun ω ↦ contrastNoise (E.supportHistory ω) i j k t)
      E.ground.filtration E.ground.μ) (H : ℝ≥0) :
    (∫ ω, contrastNoise (E.supportHistory ω) i j k H ∂E.ground.μ)=0 := by
  have := E.ground.probability
  have h := hM.setIntegral_eq (i := 0) (j := H) bot_le MeasurableSet.univ
  simpa only [setIntegral_univ,NNReal.coe_zero,contrastNoise,Real.toNNReal_zero,
    PhysicalGlobalData.driver_zero,Pi.zero_apply,sub_self,integral_zero] using h.symm

end
end MindFormal.A641Practice

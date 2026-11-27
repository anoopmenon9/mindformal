import MindFormal.Run.A641Practice.Contrast

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.A641Practice
noncomputable section
open Set MeasureTheory
open scoped NNReal
variable {N n : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ]

def contrastCenter (G : PhysicalGlobalData N n T Λ) (i j k : Fin N) (t : ℝ) : ℝ :=
  doseRetention (contrastLoss G i) t*contrast G i j k 0+
    ∫ s in (0:ℝ)..t,doseKernel (contrastLoss G i) t s*contrastForcing G i j k s

def contrastRemainder (G : PhysicalGlobalData N n T Λ) (i j k : Fin N) (t : ℝ) : ℝ :=
  contrastNoise G i j k t-∫ s in (0:ℝ)..t,
    doseKernel (contrastLoss G i) t s*contrastLoss G i s*contrastNoise G i j k s

theorem contrast_center_exact (G : PhysicalGlobalData N n T Λ) (i j k : Fin N)
    {t : ℝ} (ht : 0≤t) :
    contrast G i j k t=contrastCenter G i j k t+contrastRemainder G i j k t := by
  rw [contrast_variation G i j k ht]
  have hf : Real.exp (-∫ s in (0:ℝ)..t,contrastLoss G i s)*
      (∫ s in (0:ℝ)..t,Real.exp (∫ u in (0:ℝ)..s,contrastLoss G i u)*contrastForcing G i j k s)=
        ∫ s in (0:ℝ)..t,doseKernel (contrastLoss G i) t s*contrastForcing G i j k s := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro s _
    dsimp only [doseKernel]
    rw [Real.exp_add]
    ring
  have hn := exponential_noise_parts (contrastLoss G i) (contrastNoise G i j k) t
  have hi : (∫ s in (0:ℝ)..t,Real.exp (∫ u in (0:ℝ)..s,contrastLoss G i u)*
      contrastLoss G i s*contrastNoise G i j k s)=
      (∫ s in (0:ℝ)..t,contrastNoise G i j k s*
        (contrastLoss G i s*Real.exp (∫ u in (0:ℝ)..s,contrastLoss G i u))) := by
    apply intervalIntegral.integral_congr
    intro s _
    ring
  rw [hi]
  unfold contrastCenter contrastRemainder doseRetention
  linear_combination hf+hn

theorem common_contrast_center (G : PhysicalGlobalData N n T Λ) (i j k : Fin N)
    {t : ℝ} (ht : 0≤t) (hcommon : ∀ s∈Icc 0 t,actualPresence G j s=actualPresence G k s) :
    contrastCenter G i j k t=doseRetention (contrastLoss G i) t*contrast G i j k 0 := by
  unfold contrastCenter
  have hz : (∫ s in (0:ℝ)..t,doseKernel (contrastLoss G i) t s*contrastForcing G i j k s)=0 := by
    calc _ = ∫ s in (0:ℝ)..t,(0:ℝ) := by
            apply intervalIntegral.integral_congr
            intro s hs
            rw [uIcc_of_le ht] at hs
            simp only [contrastForcing,hcommon s hs,sub_self,mul_zero]
      _ = 0 := by simp
  rw [hz,add_zero]

theorem receiver_dose_order (Glo Ghi : PhysicalGlobalData N n T Λ) (i : Fin N)
    {t : ℝ} (ht : 0≤t) (hβ : Glo.data.β=Ghi.data.β) (hβ0 : 0≤Ghi.data.β)
    (hgain : ∀ s∈Icc 0 t,actualGain Glo s=actualGain Ghi s)
    (hgain0 : ∀ s∈Icc 0 t,0≤actualGain Ghi s)
    (hx : ∀ s∈Icc 0 t,Glo.x s i≤Ghi.x s i) :
    doseRetention (contrastLoss Ghi i) t≤doseRetention (contrastLoss Glo i) t := by
  apply Real.exp_le_exp.mpr
  apply neg_le_neg
  apply intervalIntegral.integral_mono_on ht
    (contrast_loss_integrable Glo i ht) (contrast_loss_integrable Ghi i ht)
  intro s hs
  dsimp only [contrastLoss]
  rw [hβ,hgain s hs]
  exact mul_le_mul_of_nonneg_left (hx s hs) (mul_nonneg hβ0 (hgain0 s hs))

theorem sender_center_order (Glo Ghi : PhysicalGlobalData N n T Λ) (i j k : Fin N)
    {t : ℝ} (ht : 0≤t)
    (hstart : contrast Glo i j k 0=contrast Ghi i j k 0)
    (hloss : contrastLoss Glo i=contrastLoss Ghi i)
    (hforcing : ∀ s∈Icc 0 t,contrastForcing Glo i j k s≤contrastForcing Ghi i j k s) :
    contrastCenter Glo i j k t≤contrastCenter Ghi i j k t := by
  unfold contrastCenter
  rw [hloss,hstart]
  apply add_le_add le_rfl
  apply intervalIntegral.integral_mono_on ht
    ((contrast_forcing_integrable Glo i j k ht).continuousOn_mul
      (doseKernel_continuousOn (contrast_loss_integrable Ghi i ht)))
    ((contrast_forcing_integrable Ghi i j k ht).continuousOn_mul
      (doseKernel_continuousOn (contrast_loss_integrable Ghi i ht)))
  intro s hs
  exact mul_le_mul_of_nonneg_left (hforcing s hs) (doseKernel_pos _ _ _).le

theorem sender_forcing_order (Glo Ghi : PhysicalGlobalData N n T Λ) (i j k : Fin N)
    (t : ℝ) (hgain : actualGain Glo t=actualGain Ghi t)
    (hreceiver : (1-Glo.data.β)*actualError Glo i t+Glo.data.β*Glo.x t i=
      (1-Ghi.data.β)*actualError Ghi i t+Ghi.data.β*Ghi.x t i)
    (hpositive : 0≤actualGain Ghi t*
      ((1-Ghi.data.β)*actualError Ghi i t+Ghi.data.β*Ghi.x t i))
    (hsender : actualPresence Glo j t-actualPresence Glo k t≤
      actualPresence Ghi j t-actualPresence Ghi k t) :
    contrastForcing Glo i j k t≤contrastForcing Ghi i j k t := by
  unfold contrastForcing
  rw [hgain,hreceiver]
  exact mul_le_mul_of_nonneg_left hsender hpositive

theorem contrast_noise_test (G : PhysicalGlobalData N n T Λ) (i j k : Fin N)
    {t b : ℝ} (ht : 0≤t) (hloss : ∀ s∈Icc 0 t,0≤contrastLoss G i s)
    (hnoise : ∀ s∈Icc 0 t,|contrastNoise G i j k s|≤b) :
    |contrast G i j k t-contrastCenter G i j k t|≤2*b := by
  rw [contrast_center_exact G i j k ht,add_sub_cancel_left]
  exact dose_noise_bound ht (contrast_loss_integrable G i ht)
    (by unfold contrastNoise;fun_prop) hloss hnoise

/-- Common experience erodes even an unpaid rule contrast after its actual
receiver dose exceeds the finite signed-retention deadline. -/
theorem common_contrast_deadline (G : PhysicalGlobalData N n T Λ) (i j k : Fin N)
    {t b need : ℝ} (ht : 0≤t)
    (hcommon : ∀ s∈Icc 0 t,actualPresence G j s=actualPresence G k s)
    (hloss : ∀ s∈Icc 0 t,0≤contrastLoss G i s)
    (hnoise : ∀ s∈Icc 0 t,|contrastNoise G i j k s|≤b)
    (hstart : 0<contrast G i j k 0) (hneed : 2*b<need)
    (hdose : Real.log (contrast G i j k 0/(need-2*b))<∫ s in (0:ℝ)..t,contrastLoss G i s) :
    contrast G i j k t<need := by
  have hp : 0<(need-2*b)/contrast G i j k 0 := div_pos (sub_pos.mpr hneed) hstart
  have hl : Real.log ((need-2*b)/contrast G i j k 0)=
      -Real.log (contrast G i j k 0/(need-2*b)) := by
    rw [Real.log_div (sub_pos.mpr hneed).ne' hstart.ne',
      Real.log_div hstart.ne' (sub_pos.mpr hneed).ne']
    ring
  have he : doseRetention (contrastLoss G i) t<(need-2*b)/contrast G i j k 0 := by
    unfold doseRetention
    calc _ < Real.exp (Real.log ((need-2*b)/contrast G i j k 0)) := by
            apply Real.exp_lt_exp.mpr
            rw [hl]
            linarith
      _ = _ := Real.exp_log hp
  have hcenter := (lt_div_iff₀ hstart).mp he
  have hbound := (abs_le.mp (contrast_noise_test G i j k ht hloss hnoise)).2
  rw [common_contrast_center G i j k ht hcommon] at hbound
  linarith

end
end MindFormal.A641Practice

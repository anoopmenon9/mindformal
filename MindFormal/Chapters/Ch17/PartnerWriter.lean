import MindFormal.Run.NativeWriterKernel
import MindFormal.Tools.DampedVector
import MindFormal.Chapters.Ch17.PayNative
set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false

namespace MindFormal.PartnerInformation
noncomputable section
open Set MeasureTheory
open scoped NNReal BigOperators
variable {N n : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ]

/-- These are scalar readings of the original complete II writer. -/
def contrast (G : PhysicalGlobalData N n T Λ) (p m j : Fin N) (t : ℝ) : ℝ :=
  G.W t p j-G.W t m j

def contrastNoise (G : PhysicalGlobalData N n T Λ) (p m j : Fin N) (t : ℝ) : ℝ :=
  G.driver t.toNNReal (.inl (p,j))-G.driver t.toNNReal (.inl (m,j))

def damping (G : PhysicalGlobalData N n T Λ) (p m : Fin N) (t : ℝ) : ℝ :=
  G.gain t*(G.data.β*((G.x t p+G.x t m)/2))

def signedForcing (G : PhysicalGlobalData N n T Λ) (p m j : Fin N) (t : ℝ) : ℝ :=
  G.gain t*((1-G.data.β)*G.p t j*(actualError G p t-actualError G m t)+
    G.data.β*(G.x t p-G.x t m)*(G.p t j-(G.W t p j+G.W t m j)/2))

theorem contrast_drift (G : PhysicalGlobalData N n T Λ) (p m j : Fin N) (t : ℝ) :
    assembledDrift G.data (G.input t) (G.pulse t) (G.state t) (.inl (p,j))-
      assembledDrift G.data (G.input t) (G.pulse t) (G.state t) (.inl (m,j)) =
      signedForcing G p m j t-damping G p m t*contrast G p m j t := by
  rw [actual_writer_drift,actual_writer_drift]
  dsimp only [signedForcing,damping,contrast,actualGain,actualPresence,PhysicalGlobalData.gain,
    PhysicalGlobalData.p,PhysicalGlobalData.r,PhysicalGlobalData.x,PhysicalGlobalData.W,writerFactor]
  ring

theorem damping_integrable (G : PhysicalGlobalData N n T Λ) (p m : Fin N)
    {H : ℝ} (hH : 0 ≤ H) : IntervalIntegrable (damping G p m) volume 0 H :=
  G.gain_mul_integrable _ (by unfold PhysicalGlobalData.x mindActivity; fun_prop) hH

theorem forcing_integrable (G : PhysicalGlobalData N n T Λ) (p m j : Fin N)
    {H : ℝ} (hH : 0 ≤ H) : IntervalIntegrable (signedForcing G p m j) volume 0 H := by
  have hcont : Continuous (contrast G p m j) := by
    unfold contrast PhysicalGlobalData.W mindRelation
    fun_prop
  have h := ((physicalGlobal_drift_coordinate_integrable G (.inl (p,j)) le_rfl hH).sub
    (physicalGlobal_drift_coordinate_integrable G (.inl (m,j)) le_rfl hH)).add
      ((damping_integrable G p m hH).mul_continuousOn hcont.continuousOn)
  apply h.congr
  intro t _
  dsimp only
  rw [contrast_drift]
  ring

/-- Exact moving-coefficient variation, with the terminal factor outside any
stochastic integral. This by-parts form uses only ordinary integrals and the
original continuous innovation difference. -/
theorem writer_kernel (G : PhysicalGlobalData N n T Λ) (p m j : Fin N)
    {H : ℝ} (hH : 0 ≤ H) :
    contrast G p m j H = doseRetention (damping G p m) H*contrast G p m j 0+
      (∫ t in (0 : ℝ)..H, doseKernel (damping G p m) H t*signedForcing G p m j t)+
      (contrastNoise G p m j H-∫ t in (0 : ℝ)..H,
        doseKernel (damping G p m) H t*damping G p m t*contrastNoise G p m j t) := by
  apply linear_variation_kernel hH _ _ _ _ (damping_integrable G p m hH)
    (forcing_integrable G p m j hH)
    (by unfold contrast PhysicalGlobalData.W mindRelation; fun_prop)
    (by unfold contrastNoise; fun_prop)
  intro t ht
  have hp := physicalGlobal_coordinate_equation G t ht.1 (.inl (p,j))
  have hm := physicalGlobal_coordinate_equation G t ht.1 (.inl (m,j))
  have hi := intervalIntegral.integral_sub
    (physicalGlobal_drift_coordinate_integrable G (.inl (p,j)) le_rfl ht.1)
    (physicalGlobal_drift_coordinate_integrable G (.inl (m,j)) le_rfl ht.1)
  simp_rw [contrast_drift] at hi
  dsimp only [contrast,contrastNoise,PhysicalGlobalData.W,mindRelation] at hi ⊢
  simp only [add_zero] at hp hm
  linarith

/-- The acquisition price is the full signed excitation and dose, plus
exactly twice the contrast-innovation envelope. Nonnegative damping follows
from admission on the original own-noise history; no population restriction
or coefficient hold is imposed on this pathwise certificate. -/
theorem writer_acquisition {Ω J : Type*} [MeasurableSpace Ω] [Fintype J]
    (E : StateExperiment Ω N n T Λ J) (ω : Ω) (p m j : Fin N)
    {H star allowance : ℝ} (hH : 0 ≤ H)
    (excitation : ∀ t ∈ Icc 0 H,
      damping (E.supportHistory ω) p m t*star ≤ signedForcing (E.supportHistory ω) p m j t)
    (noise : ∀ t ∈ Icc 0 H, |contrastNoise (E.supportHistory ω) p m j t| ≤ allowance) :
    let G := E.supportHistory ω
    doseRetention (damping G p m) H*contrast G p m j 0+
      star*(1-doseRetention (damping G p m) H)-2*allowance ≤ contrast G p m j H := by
  dsimp only
  let G := E.supportHistory ω
  have hn (t : ℝ) (_ht : t ∈ Icc 0 H) : 0 ≤ damping G p m t := by
    unfold damping
    exact mul_nonneg (ProjectedHistory.own_gain_pos E ω t).le
      (mul_nonneg E.admission.binding_positive.le
        (div_nonneg (add_nonneg ((G.realPath t).property.1 p)
          ((G.realPath t).property.1 m)) (by norm_num)))
  have hμ := damping_integrable G p m hH
  have hf := forcing_integrable G p m j hH
  have hforce : star*(1-doseRetention (damping G p m) H) ≤
      ∫ t in (0 : ℝ)..H, doseKernel (damping G p m) H t*signedForcing G p m j t := by
    have h := intervalIntegral.integral_mono_on hH
      ((doseKernel_loss_integrable hμ).mul_const star)
      (hf.continuousOn_mul (doseKernel_continuousOn hμ)) (fun t ht ↦ by
        have he := mul_le_mul_of_nonneg_left (excitation t ht)
          (doseKernel_pos (damping G p m) H t).le
        simpa only [mul_assoc] using he)
    rw [intervalIntegral.integral_mul_const,doseKernel_loss_mass hμ] at h
    nlinarith
  have hnoise := damped_noise_bound hH hμ hn
    (show ContinuousOn (contrastNoise G p m j) (Icc 0 H) by unfold contrastNoise; fun_prop)
    (fun t ht ↦ by simpa only [Real.norm_eq_abs] using noise t ht)
  simp only [smul_eq_mul,Real.norm_eq_abs] at hnoise
  have hb : 0 ≤ allowance := (abs_nonneg _).trans (noise 0 ⟨le_rfl,hH⟩)
  have hr : 0 < doseRetention (damping G p m) H := Real.exp_pos _
  have hlo := (abs_le.mp hnoise).1
  rw [writer_kernel G p m j hH]
  nlinarith [mul_nonneg hr.le hb]

/-- The same complete writer certificate in both forcing directions.
Reversing the two contents reverses the entire error and innovation, while
the damping and its dose are unchanged. -/
theorem writer_signed_bounds {Ω J : Type*} [MeasurableSpace Ω] [Fintype J]
    (E : StateExperiment Ω N n T Λ J) (ω : Ω) (p m j : Fin N)
    {H star allowance : ℝ} (hH : 0 ≤ H)
    (noise : ∀ t ∈ Icc 0 H, |contrastNoise (E.supportHistory ω) p m j t| ≤ allowance) :
    let G := E.supportHistory ω
    ((∀ t ∈ Icc 0 H, damping G p m t*star ≤ signedForcing G p m j t) →
      doseRetention (damping G p m) H*contrast G p m j 0+
        star*(1-doseRetention (damping G p m) H)-2*allowance ≤ contrast G p m j H) ∧
    ((∀ t ∈ Icc 0 H, signedForcing G p m j t ≤ -(damping G p m t*star)) →
      contrast G p m j H ≤ doseRetention (damping G p m) H*contrast G p m j 0-
        star*(1-doseRetention (damping G p m) H)+2*allowance) := by
  dsimp only
  let G := E.supportHistory ω
  have ha : damping G m p = damping G p m := by
    funext t
    unfold damping
    ring
  have hb (t) : signedForcing G m p j t = -signedForcing G p m j t := by
    unfold signedForcing
    ring
  have hn (t) : contrastNoise G m p j t = -contrastNoise G p m j t := by
    unfold contrastNoise
    ring
  have hd (t) : contrast G m p j t = -contrast G p m j t := by
    unfold contrast
    ring
  constructor
  · exact fun h ↦ writer_acquisition E ω p m j hH h noise
  · intro h
    have rev := writer_acquisition E ω m p j hH (by
      intro t ht
      change damping G m p t*star ≤ signedForcing G m p j t
      rw [ha,hb]
      linarith [h t ht]) (by
      intro t ht
      change |contrastNoise G m p j t| ≤ allowance
      rw [hn,abs_neg]
      exact noise t ht)
    change doseRetention (damping G m p) H*contrast G m p j 0+
      star*(1-doseRetention (damping G m p) H)-2*allowance ≤ contrast G m p j H at rev
    rw [ha,hd,hd] at rev
    linarith

/-- The source's logarithmic sufficient dose, with its strict feasibility
margin, including all of the innovation price. -/
theorem sufficient_dose {A star margin allowance : ℝ}
    (hstar : 0 < star) (feasible : margin+2*allowance < star)
    (dose : Real.log (star/(star-margin-2*allowance)) ≤ A) :
    margin ≤ star*(1-Real.exp (-A))-2*allowance := by
  have hg : 0 < star-margin-2*allowance := by linarith
  have hratio : 0 < star/(star-margin-2*allowance) := div_pos hstar hg
  have he := Real.exp_le_exp.mpr dose
  rw [Real.exp_log hratio] at he
  have hprod : Real.exp (-A)*Real.exp A = 1 := by rw [← Real.exp_add]; simp
  have hm := mul_le_mul_of_nonneg_left he (Real.exp_pos (-A)).le
  rw [hprod] at hm
  have hh := (div_le_iff₀ hg).mp (show star*Real.exp (-A)/(star-margin-2*allowance) ≤ 1 by
    convert hm using 1; ring)
  nlinarith

end
end MindFormal.PartnerInformation

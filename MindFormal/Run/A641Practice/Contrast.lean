import MindFormal.Run.OwnNoiseToolkit.NativeLossIntegral
import MindFormal.Run.WritingVariation
import MindFormal.Run.A595Carried.Trace
import MindFormal.Tools.ExponentialDose
import MindFormal.Tools.A641Practice.DoseNoise

set_option linter.style.header false
set_option linter.style.longLine false

namespace MindFormal.A641Practice
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter
open scoped BigOperators NNReal

variable {N n : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ]

def contrast (G : PhysicalGlobalData N n T Λ) (i j k : Fin N) (t : ℝ) : ℝ :=
  G.W t i j - G.W t i k

def contrastLoss (G : PhysicalGlobalData N n T Λ) (i : Fin N) (t : ℝ) : ℝ :=
  G.data.β * actualGain G t * G.x t i

def contrastForcing (G : PhysicalGlobalData N n T Λ) (i j k : Fin N) (t : ℝ) : ℝ :=
  actualGain G t * ((1-G.data.β) * actualError G i t + G.data.β * G.x t i) *
    (actualPresence G j t - actualPresence G k t)

def contrastNoise (G : PhysicalGlobalData N n T Λ) (i j k : Fin N) (t : ℝ) : ℝ :=
  G.driver t.toNNReal (.inl (i,j)) - G.driver t.toNNReal (.inl (i,k))

theorem contrast_drift (G : PhysicalGlobalData N n T Λ) (i j k : Fin N) (t : ℝ) :
    assembledDrift G.data (G.input t) (G.pulse t) (G.state t) (.inl (i,j)) -
      assembledDrift G.data (G.input t) (G.pulse t) (G.state t) (.inl (i,k)) =
    contrastForcing G i j k t - contrastLoss G i t * contrast G i j k t := by
  rw [actual_writer_drift, actual_writer_drift]
  simp only [writerFactor, contrastForcing, contrastLoss, contrast,
    PhysicalGlobalData.W, PhysicalGlobalData.x]
  ring

theorem contrast_loss_integrable (G : PhysicalGlobalData N n T Λ) (i : Fin N)
    {t : ℝ} (ht : 0 ≤ t) : IntervalIntegrable (contrastLoss G i) volume 0 t := by
  let H : ℝ≥0 := ⟨t,ht⟩
  let D := G.toFinite H
  let u : ℝ → Fin N → ℝ := D.world.input (D.coupledHistory false).val
  have hu : Measurable u := D.world.measurable _ (D.coupledHistory false).property
  have hun : ∀ s ∈ Icc 0 t, 0 ≤ u s := by
    intro s hs
    simpa [u, PhysicalWorld.input, max_eq_left hs.1] using
      D.world.nonnegative _ (D.coupledHistory false).property s hs
  have h := gain_path_integrable G.data G.regular ht u hu hun G.state G.state.continuous
    (fun s _ j ↦ (G.realPath s).property.2 j)
    (fun s ↦ G.x s i) (by unfold PhysicalGlobalData.x mindActivity; fun_prop)
  apply (h.const_mul G.data.β).congr
  intro s hs
  rw [uIoc_of_le ht] at hs
  have hue : G.input s = u s := physicalGlobal_input_eq G H s ⟨hs.1.le,hs.2⟩
  simp only [contrastLoss, actualGain, hue]
  ring

theorem contrast_forcing_integrable (G : PhysicalGlobalData N n T Λ) (i j k : Fin N)
    {t : ℝ} (ht : 0 ≤ t) :
    IntervalIntegrable (contrastForcing G i j k) volume 0 t := by
  have hw := (physicalGlobal_drift_coordinate_integrable G (.inl (i,j)) le_rfl ht).sub
    (physicalGlobal_drift_coordinate_integrable G (.inl (i,k)) le_rfl ht)
  have hc : Continuous (contrast G i j k) := by
    unfold contrast PhysicalGlobalData.W mindRelation
    fun_prop
  convert hw.add ((contrast_loss_integrable G i ht).mul_continuousOn hc.continuousOn) using 1
  ext s
  rw [contrast_drift]
  ring

theorem contrast_equation (G : PhysicalGlobalData N n T Λ) (i j k : Fin N)
    {t : ℝ} (ht : 0 ≤ t) :
    contrast G i j k t = contrast G i j k 0 +
      (∫ s in (0:ℝ)..t, contrastForcing G i j k s - contrastLoss G i s * contrast G i j k s) +
        contrastNoise G i j k t := by
  have hj := physicalGlobal_increment G (.inl (i,j)) rfl le_rfl ht
  have hk := physicalGlobal_increment G (.inl (i,k)) rfl le_rfl ht
  simp only [Real.toNNReal_zero, G.driver_zero, Pi.zero_apply, sub_zero] at hj hk
  have hi := intervalIntegral.integral_sub
    (physicalGlobal_drift_coordinate_integrable G (.inl (i,j)) le_rfl ht)
    (physicalGlobal_drift_coordinate_integrable G (.inl (i,k)) le_rfl ht)
  have hd : (fun s ↦ assembledDrift G.data (G.input s) (G.pulse s) (G.state s) (.inl (i,j)) -
      assembledDrift G.data (G.input s) (G.pulse s) (G.state s) (.inl (i,k))) =
      (fun s ↦ contrastForcing G i j k s - contrastLoss G i s * contrast G i j k s) :=
    funext (contrast_drift G i j k)
  rw [hd] at hi
  simp only [contrast, PhysicalGlobalData.W, mindRelation] at hi ⊢
  dsimp only [contrastNoise]
  linarith only [hi, hj, hk]

theorem contrast_variation (G : PhysicalGlobalData N n T Λ) (i j k : Fin N)
    {t : ℝ} (ht : 0 ≤ t) :
    contrast G i j k t = Real.exp (-∫ s in (0:ℝ)..t, contrastLoss G i s) *
      (contrast G i j k 0 + (∫ s in (0:ℝ)..t,
        Real.exp (∫ u in (0:ℝ)..s, contrastLoss G i u) * contrastForcing G i j k s) +
        (Real.exp (∫ s in (0:ℝ)..t, contrastLoss G i s) * contrastNoise G i j k t -
          ∫ s in (0:ℝ)..t, Real.exp (∫ u in (0:ℝ)..s, contrastLoss G i u) *
            contrastLoss G i s * contrastNoise G i j k s)) := by
  exact linear_variation ht _ _ _ _ (contrast_loss_integrable G i ht)
    (contrast_forcing_integrable G i j k ht)
    (by unfold contrast PhysicalGlobalData.W mindRelation; fun_prop)
    (by unfold contrastNoise; fun_prop)
    (fun s hs ↦ contrast_equation G i j k hs.1)

variable {Ω J : Type*} [MeasurableSpace Ω] [Fintype J]

def nativeContrastLoss (E : StateExperiment Ω N n T Λ J) (i : Fin N) :
    StateExperiment.NativeLoss E where
  coefficient := fun s ω ↦ contrastLoss (E.supportHistory ω) i s
  progressive := by
    intro H
    exact ((stronglyMeasurable_const (b := E.mind.β)).mul
      (constructed_gain_progressive E.own.data.toPhysicalNoiseData H)).mul
      (constructed_activity_progressive E.own.data.toPhysicalNoiseData i H)
  integrable := fun ω ↦ contrast_loss_integrable (E.supportHistory ω) i E.horizon.coe_nonneg

def contrastCoordinate (i j k : Fin N) : CoordinateIndex (Fin N) n T Λ → ℝ := by
  classical
  exact fun c ↦ (if c = .inl (i,j) then 1 else 0) - (if c = .inl (i,k) then 1 else 0)

theorem contrast_noise_eq (E : StateExperiment Ω N n T Λ J) (i j k : Fin N)
    (t : ℝ≥0) (ω : Ω) (hω : E.own.data.toPhysicalNoiseData.Good ω) :
    E.linearNoise (contrastCoordinate i j k) t ω =
      contrastNoise (E.supportHistory ω) i j k t := by
  classical
  rw [StateExperiment.linearNoise]
  simp only [contrastCoordinate, sub_mul, Finset.sum_sub_distrib,
    ite_mul, one_mul, zero_mul]
  have hsum (a : CoordinateIndex (Fin N) n T Λ) :
      (∑ c, if c = a then E.ownPath t ω c else 0) = E.ownPath t ω a := by
    rw [Finset.sum_eq_single a]
    · simp
    · intro b _ hb
      simp [hb]
    · simp
  rw [hsum, hsum]
  rw [← E.own_driver_eq hω t (.inl (i,j)), ← E.own_driver_eq hω t (.inl (i,k))]
  simp [contrastNoise]

def contrastInnovation (E : StateExperiment Ω N n T Λ J) (i j k : Fin N) :=
  (nativeContrastLoss E i).integral (contrastCoordinate i j k)

theorem contrast_innovation_adapted (E : StateExperiment Ω N n T Λ J) (i j k : Fin N) :
    StronglyAdapted E.ground.filtration (contrastInnovation E i j k) :=
  (nativeContrastLoss E i).integral_adapted _

theorem native_contrast_accounting (E : StateExperiment Ω N n T Λ J) (i j k : Fin N) :
    ∀ᵐ ω ∂E.ground.μ, ∀ t ≤ E.horizon,
      let G := E.supportHistory ω
      contrast G i j k t = Real.exp (-∫ s in (0:ℝ)..(t:ℝ), contrastLoss G i s) *
        (contrast G i j k 0 + (∫ s in (0:ℝ)..(t:ℝ),
          Real.exp (∫ u in (0:ℝ)..s, contrastLoss G i u) * contrastForcing G i j k s) +
            contrastInnovation E i j k t ω) := by
  filter_upwards [(nativeContrastLoss E i).integral_parts (contrastCoordinate i j k),
    physicalBrownian_good_ae E.own.data.toPhysicalNoiseData] with ω hp hg t ht
  have hn := hp t ht
  simp_rw [contrast_noise_eq E i j k _ ω hg] at hn
  simp only [nativeContrastLoss, OwnNoiseToolkit.integratedLossFactor,
    OwnNoiseToolkit.integratedLoss] at hn
  change contrastInnovation E i j k t ω = _ at hn
  dsimp only
  rw [contrast_variation _ i j k t.coe_nonneg, hn]
  congr 2
  congr 1
  apply intervalIntegral.integral_congr
  intro s hs
  rw [uIcc_of_le t.coe_nonneg] at hs
  dsimp only
  rw [Real.coe_toNNReal s hs.1]
  ring

theorem native_contrast_noise_parts (E : StateExperiment Ω N n T Λ J) (i j k : Fin N) :
    ∀ᵐ ω ∂E.ground.μ, ∀ t ≤ E.horizon,
      let G := E.supportHistory ω
      Real.exp (-∫ s in (0:ℝ)..(t:ℝ), contrastLoss G i s) * contrastInnovation E i j k t ω =
        contrastNoise G i j k t - ∫ s in (0:ℝ)..(t:ℝ),
          doseKernel (contrastLoss G i) t s * contrastLoss G i s * contrastNoise G i j k s := by
  filter_upwards [(nativeContrastLoss E i).integral_parts (contrastCoordinate i j k),
    physicalBrownian_good_ae E.own.data.toPhysicalNoiseData] with ω hp hg t ht
  have hn := hp t ht
  simp_rw [contrast_noise_eq E i j k _ ω hg] at hn
  simp only [nativeContrastLoss, OwnNoiseToolkit.integratedLossFactor,
    OwnNoiseToolkit.integratedLoss] at hn
  have htrunc (s : ℝ) : contrastNoise (E.supportHistory ω) i j k (s.toNNReal:ℝ) =
      contrastNoise (E.supportHistory ω) i j k s := by
    dsimp only [contrastNoise]
    rw [Real.toNNReal_coe]
  simp_rw [htrunc] at hn
  change contrastInnovation E i j k t ω = _ at hn
  dsimp only
  rw [hn]
  exact exponential_noise_parts _ _ _

theorem native_contrast_noise_bound (E : StateExperiment Ω N n T Λ J) (i j k : Fin N) :
    ∀ᵐ ω ∂E.ground.μ, ∀ t ≤ E.horizon, ∀ b : ℝ,
      (∀ s ∈ Icc (0:ℝ) t, |contrastNoise (E.supportHistory ω) i j k s| ≤ b) →
      |Real.exp (-∫ s in (0:ℝ)..(t:ℝ), contrastLoss (E.supportHistory ω) i s) *
        contrastInnovation E i j k t ω| ≤ 2*b := by
  filter_upwards [native_contrast_noise_parts E i j k] with ω hp t ht b hb
  rw [hp t ht]
  apply dose_noise_bound t.coe_nonneg (contrast_loss_integrable _ i t.coe_nonneg)
    (by unfold contrastNoise; fun_prop) _ hb
  intro s _
  exact mul_nonneg (mul_nonneg E.admission.binding_positive.le
    (E.admission.gain_positive _ (fun _ _ ↦ abs_nonneg _)).le)
      (((E.supportHistory ω).realPath s).property.1 i)

omit [Fintype T] in
/-- Matched complete state: changing the focus mode changes neither the
instantaneous trace velocity nor the complete III residual or its gain. -/
theorem contrast_focus_difference (d : MindDriftData (Fin N) n T Λ) (u q q' : Fin N → ℝ)
    (s : MindState (Fin N) n T Λ) (i j k : Fin N) :
    (assembledDrift d u q' s (.inl (i,j)) - assembledDrift d u q' s (.inl (i,k))) -
      (assembledDrift d u q s (.inl (i,j)) - assembledDrift d u q s (.inl (i,k))) =
    (1-d.β) * d.gain (fun a b ↦ |assembledResidual d u s a b|) *
      (d.drive (u i) (q' i) (mindValue s i) - d.drive (u i) (q i) (mindValue s i)) *
      (d.presence (mindTrace s j) - d.presence (mindTrace s k)) := by
  simp only [assembledDrift, Sum.elim_inl]
  ring

end
end MindFormal.A641Practice

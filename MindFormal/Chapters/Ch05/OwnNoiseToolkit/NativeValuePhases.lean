import MindFormal.Chapters.Ch05.OwnNoiseToolkit.NativeValueExposure
set_option linter.style.header false

/-! Every later phase is a segment of the same continuing physical run.
Resetting the origin resets neither its acquired state nor its innovations. -/
namespace MindFormal.ValueRetention
noncomputable section
open MeasureTheory Set
open OwnNoiseToolkit
variable {N n : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ]

def phaseLoss (G : PhysicalGlobalData N n T Λ) (i : Fin N) (m : Fin n)
    (a : T) (t₀ s : ℝ) : ℝ := loss G i m a (t₀ + s)

def phaseForcing (G : PhysicalGlobalData N n T Λ) (i : Fin N) (m : Fin n)
    (a : T) (t₀ s : ℝ) : ℝ := forcing G i m a (t₀ + s)

def phaseNoise (G : PhysicalGlobalData N n T Λ) (i : Fin N) (m : Fin n)
    (a : T) (t₀ s : ℝ) : ℝ := valueNoise G i m a t₀ (t₀ + s)

theorem phase_loss_integrable (G : PhysicalGlobalData N n T Λ)
    (i : Fin N) (m : Fin n) (a : T) (t₀ t : ℝ) :
    IntervalIntegrable (phaseLoss G i m a t₀) volume 0 t :=
  ((loss_continuous G i m a).comp (by fun_prop)).intervalIntegrable 0 t

theorem phase_forcing_integrable (G : PhysicalGlobalData N n T Λ)
    (hresponse : ∀ z, G.data.response z = z) (i : Fin N) (m : Fin n) (a : T)
    {t₀ t : ℝ} (h₀ : 0 ≤ t₀) (ht : 0 ≤ t) :
    IntervalIntegrable (phaseForcing G i m a t₀) volume 0 t := by
  have hi := (forcing_integrable G hresponse i m a (add_nonneg h₀ ht)).mono_set (by
    rw [uIcc_of_le (le_add_of_nonneg_right ht), uIcc_of_le (add_nonneg h₀ ht)]
    exact Icc_subset_Icc h₀ le_rfl)
  change IntervalIntegrable (fun s ↦ forcing G i m a (t₀ + s)) volume 0 t
  simpa only [sub_self, add_sub_cancel_left] using hi.comp_add_left t₀

/-- Stable - kernel form of the actual complete value equation on any phase.
This is derived from III, including all other contents and phase noise. -/
theorem value_kernel_between (G : PhysicalGlobalData N n T Λ)
    (hresponse : ∀ z, G.data.response z = z) (i : Fin N) (m : Fin n) (a : T)
    {t₀ t : ℝ} (h₀ : 0 ≤ t₀) (ht : 0 ≤ t) :
    mindValue (G.state (t₀ + t)) i m a =
      doseRetention (phaseLoss G i m a t₀) t * mindValue (G.state t₀) i m a + (∫ s in (0 : ℝ)..t,
          doseKernel (phaseLoss G i m a t₀) t s * phaseForcing G i m a t₀ s) + (phaseNoise
            G i m a t₀ t - ∫ s in (0 : ℝ)..t,
          doseKernel (phaseLoss G i m a t₀) t s * phaseLoss G i m a t₀ s * phaseNoise G i m
            a t₀ s) := by
  apply linear_variation_kernel ht _ _ _ _
    (phase_loss_integrable G i m a t₀ t)
    (phase_forcing_integrable G hresponse i m a h₀ ht)
    (by unfold mindValue; fun_prop) (by unfold phaseNoise valueNoise; fun_prop)
  intro s hs
  have he := physicalGlobal_increment G (.inr (.inr (.inl (i, m, a)))) rfl
    h₀ (le_add_of_nonneg_right hs.1)
  simp_rw [identity_drift G hresponse] at he
  have hi := intervalIntegral.integral_comp_add_left
    (fun z ↦ forcing G i m a z - loss G i m a z * mindValue (G.state z) i m a)
      t₀ (a := 0) (b := s)
  simp only [add_zero] at hi
  dsimp only [phaseForcing, phaseLoss, phaseNoise, Function.comp_apply, Pi.sub_apply]
  rw [hi]
  change mindValue (G.state (t₀ + s)) i m a - mindValue (G.state t₀) i m a = _ at he
  unfold valueNoise
  linarith

variable {Ω J : Type*} [MeasurableSpace Ω] [Fintype J]

/-- D4's squared - presence identity with the true endpoints of a later phase. -/
theorem own_phase_exposure (E : StateExperiment Ω N n T Λ J) (ω : Ω)
    (i : Fin N) (m : Fin n) (a : T) {t₀ t : ℝ} (h₀ : 0 ≤ t₀) (ht : 0 ≤ t) :
    let G := E.supportHistory ω
    (∫ s in (0 : ℝ)..t, phaseLoss G i m a t₀ s) =
      E.mind.η m / E.mind.τ a * (∫ s in (0 : ℝ)..t, G.p (t₀ + s) i ^ 2) - E.mind.η m / 2 *
        (G.p (t₀ + t) i ^ 2 - G.p t₀ i ^ 2) := by
  let G := E.supportHistory ω
  have shift (f : ℝ → ℝ) : (∫ s in (0 : ℝ)..t, f (t₀ + s)) =
      ∫ s in t₀..(t₀ + t), f s := by
    simpa only [add_zero] using
      intervalIntegral.integral_comp_add_left f t₀ (a := 0) (b := t)
  have hμ := intervalIntegral.integral_interval_sub_left
    ((loss_continuous G i m a).intervalIntegrable (μ := volume) 0 (t₀ + t))
    ((loss_continuous G i m a).intervalIntegrable (μ := volume) 0 t₀)
  have hC := intervalIntegral.integral_interval_sub_left
    (((presence_continuous G i).pow 2).intervalIntegrable (μ := volume) 0 (t₀ + t))
    (((presence_continuous G i).pow 2).intervalIntegrable (μ := volume) 0 t₀)
  dsimp only [Pi.pow_apply] at hC
  have he₁ := own_exposure_endpoint E ω i m a (add_nonneg h₀ ht)
  have he₀ := own_exposure_endpoint E ω i m a h₀
  change (∫ s in (0 : ℝ)..t, loss G i m a (t₀ + s)) =
    E.mind.η m / E.mind.τ a * (∫ s in (0 : ℝ)..t, G.p (t₀ + s) i ^ 2) - E.mind.η m / 2 *
      (G.p (t₀ + t) i ^ 2 - G.p t₀ i ^ 2)
  rw [shift (loss G i m a), shift (fun s ↦ G.p s i ^ 2)]
  change exposure G i m a (t₀ + t) = E.mind.η m / E.mind.τ a * (∫ s in (0 : ℝ)..(t₀ + t),
    G.p s i ^ 2) - E.mind.η m / 2 * (G.p (t₀ + t) i ^ 2 - G.p 0 i ^ 2) at he₁
  change exposure G i m a t₀ = E.mind.η m / E.mind.τ a * (∫ s in (0 : ℝ)..t₀, G.p s i ^ 2)
    - E.mind.η m / 2 * (G.p t₀ i ^ 2 - G.p 0 i ^ 2) at he₀
  change exposure G i m a (t₀ + t) - exposure G i m a t₀ = _ at hμ
  rw [← hμ, he₁, he₀, ← hC]
  ring

end
end MindFormal.ValueRetention

import MindFormal.Chapters.Ch05.OwnNoiseToolkit.NativeDetailIdentity
set_option linter.style.header false

namespace MindFormal.Retelling
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal BigOperators
open ItoFiltration OwnNoiseToolkit StateExperiment

/-- F2.1--3 on arbitrary complete admitted finite runs. The native
stochastic integral and its uniform localization are constructed, not
fields in the premises of this proposition. -/
structure DetailIdentity (Ω : Type*) [MeasurableSpace Ω] (N n : ℕ) (T Λ J : Type*)
    [Fintype T] [Fintype Λ] [Fintype J] : Prop where
  complete_writers : ∀ (G : PhysicalGlobalData N n T Λ) (d b c : Fin N) (t : ℝ),
    assembledDrift G.data (G.input t) (G.pulse t) (G.state t) (.inl (d,c)) -
      assembledDrift G.data (G.input t) (G.pulse t) (G.state t) (.inl (b,c)) =
    G.gain t * ((1-G.data.β)*G.p t c*(actualError G d t-actualError G b t) +
      G.data.β*(G.p t c*(G.x t d-G.x t b)-G.x t d*G.W t d c+G.x t b*G.W t b c))
  loss_forcing : ∀ (G : PhysicalGlobalData N n T Λ) (d b c : Fin N) (t : ℝ),
    assembledDrift G.data (G.input t) (G.pulse t) (G.state t) (.inl (d,c)) -
      assembledDrift G.data (G.input t) (G.pulse t) (G.state t) (.inl (b,c)) =
      detailForcing G d b c t - detailLoss G d c t * detail G d b c t
  interval_equation : ∀ (G : PhysicalGlobalData N n T Λ) (d b c : Fin N)
      {a t : ℝ}, 0 ≤ a → a ≤ t →
    detail G d b c t-detail G d b c a =
      (∫ s in a..t, detailForcing G d b c s-detailLoss G d c s*detail G d b c s) +
        (detailNoise G d b c t-detailNoise G d b c a)
  nonnegative_clock : ∀ (E : StateExperiment Ω N n T Λ J) (ω : Ω)
      (d c : Fin N) (t : ℝ), 0 ≤ detailLoss (E.supportHistory ω) d c t
  loss_integrable : ∀ (G : PhysicalGlobalData N n T Λ) (d c : Fin N)
      {t : ℝ}, 0 ≤ t → IntervalIntegrable (detailLoss G d c) volume 0 t
  forcing_integrable : ∀ (G : PhysicalGlobalData N n T Λ) (d b c : Fin N)
      {t : ℝ}, 0 ≤ t → IntervalIntegrable (detailForcing G d b c) volume 0 t
  adapted_integral : ∀ (E : StateExperiment Ω N n T Λ J) (d b c : Fin N),
    StronglyAdapted E.ground.filtration (detailIto E d b c)
  continuous_integral : ∀ (E : StateExperiment Ω N n T Λ J) (d b c : Fin N),
    ∀ᵐ ω ∂E.ground.μ, Continuous (fun t ↦ detailIto E d b c t ω)
  original_localized_integral : ∀ (E : StateExperiment Ω N n T Λ J) (d b c : Fin N),
    haveI := E.ground.probability
    ∀ᵐ ω ∂E.ground.μ, ∀ᶠ k : ℕ in atTop, ∀ t ≤ E.horizon,
      itoVecCont E.ground.brownian E.horizon
        (E.nativeAllWeightedRow (detailFunctional d b c) d c (k+2)
          (by exact_mod_cast (show (1 : ℕ) ≤ k+2 by omega))) t ω =
        detailIto E d b c t ω
  native_solution : ∀ (E : StateExperiment Ω N n T Λ J) (d b c : Fin N),
    ∀ᵐ ω ∂E.ground.μ, ∀ t ≤ E.horizon,
      detail (E.supportHistory ω) d b c t =
        doseRetention (detailLoss (E.supportHistory ω) d c) t *
          (detail (E.supportHistory ω) d b c 0 +
            (∫ s in (0 : ℝ)..(t : ℝ),
              integratedLossFactor (detailLoss (E.supportHistory ω) d c) s *
                detailForcing (E.supportHistory ω) d b c s) + detailIto E d b c t ω)
  original_noise_bill : ∀ (E : StateExperiment Ω N n T Λ J) (d b c : Fin N),
    ∀ᵐ ω ∂E.ground.μ, ∀ t ≤ E.horizon, ∀ noise : ℝ,
      (∀ s ∈ Icc (0 : ℝ) t, |detailNoise (E.supportHistory ω) d b c s| ≤ noise) →
      |doseRetention (detailLoss (E.supportHistory ω) d c) t *
        detailIto E d b c t ω| ≤ 2 * noise

theorem detailIdentity (Ω : Type*) [MeasurableSpace Ω] (N n : ℕ) (T Λ J : Type*)
    [Fintype T] [Fintype Λ] [Fintype J] : DetailIdentity Ω N n T Λ J where
  complete_writers := detail_drift
  loss_forcing := detail_drift_loss
  interval_equation := detail_increment
  nonnegative_clock := own_detailLoss_nonneg
  loss_integrable := detailLoss_integrable
  forcing_integrable := detailForcing_integrable
  adapted_integral := detailIto_adapted
  continuous_integral := detailIto_continuous
  original_localized_integral := detailIto_localized
  native_solution := detail_native_solution
  original_noise_bill := detail_native_noise_bound

end
end MindFormal.Retelling

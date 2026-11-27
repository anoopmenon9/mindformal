import MindFormal.Run.ProjectedHistory
import MindFormal.Run.OwnNoiseToolkit.NativeLossIntegral

set_option linter.style.header false

namespace MindFormal.A641Awareness
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter
open scoped NNReal BigOperators

variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Fintype J]

/-- The actual transverse loss, with its information and integrability
properties derived from the native run. -/
def nativeProjectedLoss (E : StateExperiment Ω N n T Λ J) (i : Fin N) :
    StateExperiment.NativeLoss E where
  coefficient := fun s ω ↦ ProjectedHistory.loss (E.supportHistory ω) i s
  progressive := by
    intro H
    exact (constructed_gain_progressive E.own.data.toPhysicalNoiseData H).mul
      (stronglyMeasurable_const.mul
        (constructed_activity_progressive E.own.data.toPhysicalNoiseData i H))
  integrable := fun ω ↦ ProjectedHistory.loss_integrable
    (E.supportHistory ω) i E.horizon.coe_nonneg

/-- The adapted forward integral is constructed by localization of the
original common Brownian sources, before any accounting identity is used. -/
def projectedIntegral (E : StateExperiment Ω N n T Λ J) (i : Fin N)
    (b : Fin N → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  (nativeProjectedLoss E i).integral (ProjectedHistory.rowFunctional i b) t ω

theorem projectedIntegral_adapted (E : StateExperiment Ω N n T Λ J)
    (i : Fin N) (b : Fin N → ℝ) :
    StronglyAdapted E.ground.filtration (projectedIntegral E i b) :=
  (nativeProjectedLoss E i).integral_adapted _

theorem projected_noise (E : StateExperiment Ω N n T Λ J)
    (i : Fin N) (b : Fin N → ℝ) (t : ℝ≥0) (ω : Ω)
    (hω : E.own.data.toPhysicalNoiseData.Good ω) :
    E.linearNoise (ProjectedHistory.rowFunctional i b) t ω =
      ProjectedHistory.noise (E.supportHistory ω) i b t := by
  rw [StateExperiment.linearNoise, ProjectedHistory.rowFunctional_apply]
  unfold ProjectedHistory.noise
  simp_rw [Real.toNNReal_coe, ← E.own_driver_eq hω]

/-- Exact conditional-history integrating-factor formula for every fixed
row projection. The stochastic term is the adapted forward integral above;
the future dose is only an outside factor. No Gaussian or independence
claim and no global innovation moment assumption is used. -/
theorem projected_integrating_factor (E : StateExperiment Ω N n T Λ J)
    (i : Fin N) (b : Fin N → ℝ) :
    ∀ᵐ ω ∂E.ground.μ, ∀ t ≤ E.horizon,
      let G := E.supportHistory ω
      ProjectedHistory.row G i b t =
        Real.exp (-∫ s in (0 : ℝ)..(t : ℝ), ProjectedHistory.loss G i s) *
          (ProjectedHistory.row G i b 0 +
            (∫ s in (0 : ℝ)..(t : ℝ),
              Real.exp (∫ u in (0 : ℝ)..s, ProjectedHistory.loss G i u) *
                ProjectedHistory.forcing G i b s) + projectedIntegral E i b t ω) := by
  filter_upwards [(nativeProjectedLoss E i).integral_parts
    (ProjectedHistory.rowFunctional i b),
    physicalBrownian_good_ae E.own.data.toPhysicalNoiseData] with ω hp hg t ht
  have hn := hp t ht
  simp_rw [projected_noise E i b _ ω hg] at hn
  simp only [nativeProjectedLoss, OwnNoiseToolkit.integratedLossFactor,
    OwnNoiseToolkit.integratedLoss] at hn
  change projectedIntegral E i b t ω = _ at hn
  have hh := ProjectedHistory.exposure_history_own_floor_corner
    (E.supportHistory ω) i b t.coe_nonneg
  dsimp only
  rw [hh]
  congr 2
  rw [hn]
  congr 1
  apply intervalIntegral.integral_congr
  intro s _
  simp only [ProjectedHistory.noise, Real.toNNReal_coe]
  ring

end
end MindFormal.A641Awareness

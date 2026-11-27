import MindFormal.Run.OwnNoiseToolkit.NativeLossIntegral

set_option linter.style.header false

namespace MindFormal.A617PaperConsumers
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter
open scoped BigOperators NNReal

variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Fintype J]

/-- CO1's actual, complete single-link loss, with its progressive and local
integrability obligations derived from the native experiment. -/
def linkLoss (E : StateExperiment Ω N n T Λ J) (i j : Fin N) :
    StateExperiment.NativeLoss E where
  coefficient := fun s ω ↦ nativeWriterLoss (E.supportHistory ω) i j s
  progressive := by
    intro H
    have hg := constructed_gain_progressive E.own.data.toPhysicalNoiseData H
    have hp := constructed_presence_progressive E.own.data.toPhysicalNoiseData j H
    have hxj := constructed_activity_progressive E.own.data.toPhysicalNoiseData j H
    have hxi := constructed_activity_progressive E.own.data.toPhysicalNoiseData i H
    exact hg.mul ((((stronglyMeasurable_const (b := 1 - E.mind.β)).mul hp).mul hxj).add
      ((stronglyMeasurable_const (b := E.mind.β)).mul hxi))
  integrable := fun ω ↦ nativeWriterLoss_integrable (E.supportHistory ω) i j
    E.horizon.coe_nonneg

def linkCoordinate (i j : Fin N) : CoordinateIndex (Fin N) n T Λ → ℝ := by
  classical
  exact fun c ↦ if c = .inl (i, j) then 1 else 0

theorem link_noise (E : StateExperiment Ω N n T Λ J) (i j : Fin N)
    (t : ℝ≥0) (ω : Ω) (hω : E.own.data.toPhysicalNoiseData.Good ω) :
    E.linearNoise (linkCoordinate i j) t ω =
      (E.supportHistory ω).driver t (.inl (i, j)) := by
  simpa [StateExperiment.linearNoise, linkCoordinate] using
    (E.own_driver_eq hω t (.inl (i, j))).symm

def linkFactor (G : PhysicalGlobalData N n T Λ) (i j : Fin N) (t : ℝ) : ℝ :=
  Real.exp (∫ s in (0 : ℝ)..t, nativeWriterLoss G i j s)

theorem link_factor_pos (G : PhysicalGlobalData N n T Λ) (i j : Fin N) (t : ℝ) :
    0 < linkFactor G i j t := Real.exp_pos _

/-- Actual adapted forward innovation, constructed from the installed
localized original-source stochastic integrals, not defined by a desired
accounting identity. No global expected-energy assumption is added. -/
def linkInnovation (E : StateExperiment Ω N n T Λ J) (i j : Fin N)
    (t : ℝ≥0) (ω : Ω) : ℝ :=
  (linkLoss E i j).integral (linkCoordinate i j) t ω

theorem link_innovation_adapted (E : StateExperiment Ω N n T Λ J) (i j : Fin N) :
    StronglyAdapted E.ground.filtration (linkInnovation E i j) :=
  (linkLoss E i j).integral_adapted _

theorem native_link_accounting (E : StateExperiment Ω N n T Λ J) (i j : Fin N) :
    ∀ᵐ ω ∂E.ground.μ, ∀ t ≤ E.horizon,
      let G := E.supportHistory ω
      linkFactor G i j t * G.W t i j = G.W 0 i j +
        (∫ s in (0 : ℝ)..(t : ℝ), linkFactor G i j s *
          nativeWriterForcing G i j s) + linkInnovation E i j t ω := by
  filter_upwards [(linkLoss E i j).integral_parts (linkCoordinate i j),
    physicalBrownian_good_ae E.own.data.toPhysicalNoiseData] with ω hp hg t ht
  let G := E.supportHistory ω
  have hn := hp t ht
  simp_rw [link_noise E i j _ ω hg] at hn
  simp only [linkLoss, OwnNoiseToolkit.integratedLossFactor,
    OwnNoiseToolkit.integratedLoss] at hn
  have hv := linear_variation (W0 := G.W 0 i j) t.coe_nonneg (fun s ↦ G.W s i j)
    (fun s ↦ G.driver s.toNNReal (.inl (i, j))) (nativeWriterLoss G i j)
    (nativeWriterForcing G i j) (nativeWriterLoss_integrable G i j t.coe_nonneg)
    (nativeWriterForcing_integrable G i j t.coe_nonneg)
    (by unfold PhysicalGlobalData.W mindRelation; fun_prop) (by fun_prop) ?_
  · have hinv : linkFactor G i j t *
        Real.exp (-∫ s in (0 : ℝ)..(t : ℝ), nativeWriterLoss G i j s) = 1 := by
      rw [linkFactor, ← Real.exp_add]
      simp
    change linkInnovation E i j t ω = _ at hn
    dsimp only
    rw [hv, ← mul_assoc, hinv, one_mul, hn]
    simp only [linkFactor, Real.toNNReal_coe]
    congr 2
    apply intervalIntegral.integral_congr
    intro s _
    ring
  · intro s hs
    have he := physicalGlobal_coordinate_equation G s hs.1 (.inl (i, j))
    simp only [add_zero] at he
    change G.W s i j = _ at he
    rw [he]
    congr 2
    apply intervalIntegral.integral_congr
    intro z _
    exact nativeWriter_drift G i j z

end
end MindFormal.A617PaperConsumers

import MindFormal.Run.Ground
import MindFormal.Equations.NativeReads
import MindFormal.Run.CompleteRunConstantAmplitude
set_option linter.style.header false

namespace MindFormal
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped NNReal

variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ}
  {T Λ J : Type*} [Fintype T] [Fintype Λ] [Fintype J]
  {𝒩 : NoiseCase Ω (CoordinateIndex (Fin N) n T Λ) J}

/-- 02.12: compute the solver input from the single admitted instance, the noise of any
case on the ground's filtration with zero trace rows, the completed ground, constructed world
and physical measurable start. No field identification is an input to this adapter. -/
def admittedData (I : EquationInstance N n T Λ J) (A : InstanceAdmission I)
    (G : EquationGround Ω J) (hG : CompletedEquationGround G) (W : ConstructedWorld I G)
    (X : EquationStart G N n T Λ) (noise : 𝒩.Data G.μ G.filtration)
    (trace_zero : ∀ t z i l, (𝒩.driver noise).path t z (.inr (.inr (.inr (i, l)))) = 0) :
    AmplitudeData Ω N n T Λ J 𝒩 where
  μ := G.μ
  filtration := G.filtration
  complete := hG
  data := I.drift
  regular := A.regular
  presence_differentiable := A.presence_differentiable
  presence_derivative_lipschitz := A.presence_derivative_lipschitz
  rate_nonneg := fun l ↦ (A.rate_positive l).le
  start := X.state
  start_measurable := X.measurable
  noise := noise
  trace_zero := trace_zero
  world := W.world
  causal := W.causal
  nonnegative := W.nonnegative
  pause := I.pause
  pause_pos := A.pause_positive
  reads := I.reads

/-- 02.12: a constant-noise certificate's noise on the Brownian ground, its matrix loading
of the ground's sources. -/
def ConstantInstanceNoise.noise {I : EquationInstance N n T Λ J} (Q : ConstantInstanceNoise I)
    (G : EquationGround Ω J) : ConstantNoise G.μ G.filtration (CoordinateIndex (Fin N) n T Λ) J :=
  ⟨Q.matrix, G.brownian, G.isBrownian, G.adapted⟩

/-- 02.12: an admitted instance's constant noise loads no trace row. -/
theorem ConstantInstanceNoise.trace_zero {I : EquationInstance N n T Λ J}
    (A : InstanceAdmission I) (Q : ConstantInstanceNoise I) (G : EquationGround Ω J)
    (t : ℝ≥0) (z : Ω) (i : Fin N) (l : Λ) :
    (Q.noise G).driver.path t z (.inr (.inr (.inr (i, l)))) = 0 := by
  have h (j : J) : Q.matrix (.inr (.inr (.inr (i, l)))) j = 0 := by
    rw [← Q.constant (0,0,0)]
    exact A.trace_noise_zero _ i l j
  simp [ConstantNoise.driver, constantLoading, ConstantInstanceNoise.noise, h]

/-- 02.12: compute the solver input from the single admitted
instance, constant restriction, completed Brownian ground, constructed world and
physical measurable start, through the adapter for any case of noise. No field
identification is an input to this adapter. -/
def admittedConstantData (I : EquationInstance N n T Λ J) (A : InstanceAdmission I)
    (Q : ConstantInstanceNoise I) (G : EquationGround Ω J)
    (hG : CompletedEquationGround G) (W : ConstructedWorld I G)
    (X : EquationStart G N n T Λ) : ConstantAmplitudeData Ω N n T Λ J :=
  admittedData I A G hG W X (Q.noise G) (Q.trace_zero A G)

/-- 02.12: every data-valued solver field is the chosen instance/ground/
world/start field; the constant loading equals the general amplitude at EVERY
argument. The only hypotheses are admission, a constant-noise certificate, a
completed ground, a constructed-kind world, and the measurable physical start.
Proof-valued fields are identified separately by proof irrelevance. -/
theorem admitted_adapter_fields (I : EquationInstance N n T Λ J) (A : InstanceAdmission I)
    (Q : ConstantInstanceNoise I) (G : EquationGround Ω J)
    (hG : CompletedEquationGround G) (W : ConstructedWorld I G)
    (X : EquationStart G N n T Λ) :
    let D := admittedConstantData I A Q G hG W X
    D.μ = G.μ ∧ D.filtration = G.filtration ∧ D.data = I.drift ∧
    D.start = X.state ∧ D.noise.matrix = Q.matrix ∧ (∀ z, D.noise.matrix = I.amplitude z) ∧
    D.noise.brownian = G.brownian ∧ D.world = W.world ∧ D.pause = I.pause ∧ D.reads = I.reads := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,fun z ↦ (Q.constant z).symm,rfl,rfl,rfl,rfl⟩

/-- 02.12: the existing constructed CompleteRun for an admitted instance.
Beyond admission the EXACT extra requirements are: amplitudes constant at every
allowed argument (here extended to all arguments); a supplied independent standard
Brownian source ground relative to its filtration, with all ambient null sets in
F0; a strict-past own-action world jointly history-progressive with one AE bound
before all histories/horizons, nonnegative and supported on the sensed set; and
an F0-measurable physical start. The solver uses the ordinary activity floor and
empty entering native records. No run, reference/control, native process, passage
law, field identity or chapter conclusion is supplied. The stronger joint ground
and the instance's additional admission conditions are retained by this wrapper. -/
theorem admitted_complete_run (I : EquationInstance N n T Λ J) (A : InstanceAdmission I)
    (Q : ConstantInstanceNoise I) (G : EquationGround Ω J)
    (hG : CompletedEquationGround G) (W : ConstructedWorld I G)
    (X : EquationStart G N n T Λ) :
    (admittedConstantData I A Q G hG W X).toPhysicalBrownianData.EvaluatedCompleteRun := by
  exact completeRun_constantAmplitude _

end
end MindFormal

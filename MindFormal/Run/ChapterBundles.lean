import MindFormal.Run.WorldProcess
import MindFormal.Equations.NativeReads
import MindFormal.Run.FrozenBrownianEvent
import MindFormal.Run.FrozenRun
import MindFormal.Run.LearningBrownianEvent
import MindFormal.Run.LearningRun
set_option linter.style.header false

namespace MindFormal
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped NNReal

/-- 02.12: admission-and-adapter inputs for any case of noise, in the order of the foundation
API: the instance, its admission, the ground, the world and the start, and the case's noise on
the ground's filtration with zero trace rows, read only through its driver. The reference,
horizon, controls and chapter-specific steps are not fields here. Every solver input below is
computed by admittedData. -/
structure NoiseExperiment (Ω : Type*) [MeasurableSpace Ω] (N n : ℕ)
    (T Λ J : Type*) [Fintype T] [Fintype Λ] [Fintype J]
    (𝒩 : NoiseCase Ω (CoordinateIndex (Fin N) n T Λ) J) where
  mind : EquationInstance N n T Λ J
  admission : InstanceAdmission mind
  ground : EquationGround Ω J
  completed : CompletedEquationGround ground
  world : ConstructedWorld mind ground
  start : EquationStart ground N n T Λ
  noise : 𝒩.Data ground.μ ground.filtration
  trace_zero : ∀ t z i l, (𝒩.driver noise).path t z (.inr (.inr (.inr (i, l)))) = 0

/-- 02.12: admission-and-adapter inputs for constant noise, the one built case, in the order of
the foundation API. The reference, horizon, controls and chapter-specific steps are not fields
here. Every solver input below is computed by admittedConstantData. -/
structure AdmittedExperiment (Ω : Type*) [MeasurableSpace Ω] (N n : ℕ)
    (T Λ J : Type*) [Fintype T] [Fintype Λ] [Fintype J] where
  mind : EquationInstance N n T Λ J
  admission : InstanceAdmission mind
  constant : ConstantInstanceNoise mind
  ground : EquationGround Ω J
  completed : CompletedEquationGround ground
  world : ConstructedWorld mind ground
  start : EquationStart ground N n T Λ

variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ}
  {T Λ J : Type*} [Fintype T] [Fintype Λ] [Fintype J]
  {𝒩 : NoiseCase Ω (CoordinateIndex (Fin N) n T Λ) J}

/-- 02.12: the primitive data are derived, never separately supplied. -/
def NoiseExperiment.data (E : NoiseExperiment Ω N n T Λ J 𝒩) : AmplitudeData Ω N n T Λ J 𝒩 :=
  admittedData E.mind E.admission E.ground E.completed E.world E.start E.noise E.trace_zero

instance (E : NoiseExperiment Ω N n T Λ J 𝒩) : IsProbabilityMeasure E.data.μ :=
  E.ground.probability

/-- 02.12: the constant-noise experiment is the general one at the constant case: the
certificate's matrix loading of the ground's Brownian sources. -/
def AdmittedExperiment.toNoise (E : AdmittedExperiment Ω N n T Λ J) :
    NoiseExperiment Ω N n T Λ J (constantCase Ω (CoordinateIndex (Fin N) n T Λ) J) where
  mind := E.mind
  admission := E.admission
  ground := E.ground
  completed := E.completed
  world := E.world
  start := E.start
  noise := E.constant.noise E.ground
  trace_zero := E.constant.trace_zero E.admission E.ground

/-- 02.12: the existing primitive data are derived, never separately supplied. -/
def AdmittedExperiment.data (E : AdmittedExperiment Ω N n T Λ J) :
    AmplitudeData Ω N n T Λ J (constantCase Ω (CoordinateIndex (Fin N) n T Λ) J) :=
  E.toNoise.data

/-- 02.20: own reference conditions follow the admission-and-adapter data, for any case of
noise: nonnegative horizon, verified frozen reference and its quantitative control.
Output regularity is already proved by admission, not another hypothesis. -/
structure NoiseFrozen (Ω : Type*) [MeasurableSpace Ω] (N n : ℕ)
    (T Λ J : Type*) [Fintype T] [Fintype Λ] [Fintype J]
    (𝒩 : NoiseCase Ω (CoordinateIndex (Fin N) n T Λ) J) where
  experiment : NoiseExperiment Ω N n T Λ J 𝒩
  horizon : ℝ≥0
  reference : FrozenReference experiment.data.toPhysicalNoiseData.data horizon
  control : FrozenCorridorControl experiment.data.toPhysicalNoiseData reference

/-- 02.20: the frozen application bundle is computed through the admitted adapter. -/
def NoiseFrozen.run (C : NoiseFrozen Ω N n T Λ J 𝒩) : LiveData Ω N n T Λ J 𝒩 where
  data := C.experiment.data
  probability := C.experiment.ground.probability
  horizon := C.horizon
  reference := C.reference
  control := C.control
  output_regular := C.experiment.admission.output_lipschitz

/-- 02.20: own reference conditions follow the admission-and-adapter data, for constant noise:
nonnegative horizon, verified frozen reference and its quantitative control.
Output regularity is already proved by admission, not another hypothesis. -/
structure AdmittedFrozen (Ω : Type*) [MeasurableSpace Ω] (N n : ℕ)
    (T Λ J : Type*) [Fintype T] [Fintype Λ] [Fintype J] where
  experiment : AdmittedExperiment Ω N n T Λ J
  horizon : ℝ≥0
  reference : FrozenReference experiment.data.toPhysicalBrownianData.data horizon
  control : FrozenCorridorControl experiment.data.toPhysicalBrownianData reference

/-- 02.20: the constant-noise frozen bundle is the general one at the constant case. -/
def AdmittedFrozen.toNoise (C : AdmittedFrozen Ω N n T Λ J) :
    NoiseFrozen Ω N n T Λ J (constantCase Ω (CoordinateIndex (Fin N) n T Λ) J) :=
  ⟨C.experiment.toNoise, C.horizon, C.reference, C.control⟩

/-- 02.20: the frozen application bundle is computed through the admitted adapter. -/
def AdmittedFrozen.run (C : AdmittedFrozen Ω N n T Λ J) :
    LiveData Ω N n T Λ J (constantCase Ω (CoordinateIndex (Fin N) n T Λ) J) :=
  C.toNoise.run

/-- 04.20, 05.26: own conditions for a continuing-learning reference, for any case of noise:
a nonnegative horizon, verified preparation-indexed reference and quantitative
control. Admission-and-adapter inputs precede all three; no native conclusion
or reference-to-source identification is hidden in these fields. -/
structure NoiseLearning (Ω : Type*) [MeasurableSpace Ω] (N n : ℕ)
    (T Λ J : Type*) [Fintype T] [Fintype Λ] [Fintype J]
    (𝒩 : NoiseCase Ω (CoordinateIndex (Fin N) n T Λ) J) where
  experiment : NoiseExperiment Ω N n T Λ J 𝒩
  horizon : ℝ≥0
  reference : Ω → LearningReference experiment.data.toPhysicalNoiseData.data horizon
  control : LearningCorridorControl experiment.data.toPhysicalNoiseData reference

/-- 04.20, 05.26: the learning bundle is computed from admittedData;
local output regularity is a consequence of admission and is not re-assumed. -/
def NoiseLearning.run (C : NoiseLearning Ω N n T Λ J 𝒩) : LearningRun Ω N n T Λ J 𝒩 where
  data := C.experiment.data
  probability := C.experiment.ground.probability
  horizon := C.horizon
  reference := C.reference
  control := C.control
  output_regular := C.experiment.admission.output_lipschitz

/-- 04.20, 05.26: own conditions for a continuing-learning reference, for constant noise:
a nonnegative horizon, verified preparation-indexed reference and quantitative
control. Admission-and-adapter inputs precede all three; no native conclusion
or reference-to-source identification is hidden in these fields. -/
structure AdmittedLearning (Ω : Type*) [MeasurableSpace Ω] (N n : ℕ)
    (T Λ J : Type*) [Fintype T] [Fintype Λ] [Fintype J] where
  experiment : AdmittedExperiment Ω N n T Λ J
  horizon : ℝ≥0
  reference : Ω → LearningReference experiment.data.toPhysicalBrownianData.data horizon
  control : LearningCorridorControl experiment.data.toPhysicalBrownianData reference

/-- 04.20, 05.26: the constant-noise learning bundle is the general one at the constant case. -/
def AdmittedLearning.toNoise (C : AdmittedLearning Ω N n T Λ J) :
    NoiseLearning Ω N n T Λ J (constantCase Ω (CoordinateIndex (Fin N) n T Λ) J) :=
  ⟨C.experiment.toNoise, C.horizon, C.reference, C.control⟩

/-- 04.20, 05.26: the learning bundle is computed from admittedConstantData;
local output regularity is a consequence of admission and is not re-assumed. -/
def AdmittedLearning.run (C : AdmittedLearning Ω N n T Λ J) :
    LearningRun Ω N n T Λ J (constantCase Ω (CoordinateIndex (Fin N) n T Λ) J) :=
  C.toNoise.run

end
end MindFormal

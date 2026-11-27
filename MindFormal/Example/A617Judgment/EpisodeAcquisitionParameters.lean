import MindFormal.Example.A617Judgment.EpisodeNoise
import MindFormal.Tools.A617Judgment.EpisodeAveragedCoordinates
set_option linter.style.header false

/-! N3's certificate consists only of finite parameters and computed
quantities. It does not contain a native row enclosure or desired read. -/
namespace MindFormal.A617Judgment.EpisodeFamily
noncomputable section
open Set MeasureTheory Matrix Episodes
open scoped NNReal BigOperators
variable {N : ℕ}

def amplitude (P : Parameters) (U : ℝ) : ℝ := U/(P.activity.σ+U) - P.activity.g

def activityError (P : Parameters) (U Kw X bx : ℝ) (N : ℕ) : ℝ :=
  (N+1)*((N : ℝ)*Kw*X)/(P.activity.σ+U-(N : ℝ)*Kw*X)+2*bx

def forceError (P : Parameters) (U X dx : ℝ) : ℝ :=
  ((1-P.β)*U+P.β*(X+amplitude P U))*dx

def matrixError (P : Parameters) (U X dx : ℝ) (N : ℕ) : ℝ :=
  ((N : ℝ)*(1-P.β)*(X+amplitude P U)+P.β)*dx

def matrixBound (P : Parameters) (X : ℝ) (N : ℕ) : ℝ :=
  (N : ℝ)*(1-P.β)*X^2+P.β*X

def learnedCeiling (P : Parameters) (Q : Generator (Fin N)) (d : Fin N → ℝ) (U : ℝ) : ℝ :=
  ‖fun i ↦ ‖WithLp.toLp 2 (rowForce Q d P.activity.ν P.rate (amplitude P U) U P.β i)‖ /
    (P.β*amplitude P U*d i)‖

def occupationSize (P : Parameters) (Q : Generator (Fin N)) (d : Fin N → ℝ)
    (U : ℝ) (z : Forcing (Fin N) → ℝ) (j : Forcing (Fin N)) : ℝ :=
  2*Quadratic.bound (Quadratic.normalizedSolution Q d P.activity.ν P.rate
    (amplitude P U) (forcing j)) (amplitude P U)+z j

def occupationX (P : Parameters) (Q : Generator (Fin N)) (d : Fin N → ℝ)
    (U : ℝ) (z : Forcing (Fin N) → ℝ) : ℝ :=
  ‖fun i ↦ occupationSize P Q d U z (.inl i)‖

def occupationRX (P : Parameters) (Q : Generator (Fin N)) (d : Fin N → ℝ)
    (U : ℝ) (z : Forcing (Fin N) → ℝ) : ℝ :=
  ‖fun ji : Fin N × Fin N ↦ occupationSize P Q d U z (.inr (.inl ji))‖

def occupationRS (P : Parameters) (Q : Generator (Fin N)) (d : Fin N → ℝ)
    (U : ℝ) (z : Forcing (Fin N) → ℝ) : ℝ :=
  ‖fun ji : Fin N × Fin N ↦ occupationSize P Q d U z (.inr (.inr ji))‖

def matrixOccupation (P : Parameters) (Q : Generator (Fin N)) (d : Fin N → ℝ)
    (U : ℝ) (z : Forcing (Fin N) → ℝ) : ℝ :=
  (N : ℝ)*(1-P.β)*occupationRX P Q d U z+P.β*occupationX P Q d U z

def forceOccupation (P : Parameters) (Q : Generator (Fin N)) (d : Fin N → ℝ)
    (U : ℝ) (z : Forcing (Fin N) → ℝ) : ℝ :=
  (1-P.β)*U*occupationRS P Q d U z+P.β*occupationRX P Q d U z

def acquisitionError (P : Parameters) (Q : Generator (Fin N)) (d : Fin N → ℝ)
    (U T Kw X bx bw : ℝ) (z : Forcing (Fin N) → ℝ) : ℝ :=
  Real.exp (P.m*matrixBound P X N*T)*
    (P.m*T*(forceError P U X (activityError P U Kw X bx N)+
      matrixError P U X (activityError P U Kw X bx N) N*learnedCeiling P Q d U)+
    P.m*(forceOccupation P Q d U z+2*matrixOccupation P Q d U z*learnedCeiling P Q d U)+bw)

def acquisitionPrice (P : Parameters) (Q : Generator (Fin N)) (d : Fin N → ℝ)
    (U T bx bw : ℝ) (q : ℝ≥0) (z : Forcing (Fin N) → ℝ) : ℝ :=
  min 1 (PageReductions.Flat.tubePrice N P.sx P.sW bx bw T +
    ∑ j,16*(q : ℝ)*(Quadratic.bound (Quadratic.normalizedSolution Q d P.activity.ν
      P.rate (amplitude P U) (forcing j)) (amplitude P U))^2*T/(z j)^2)

structure AcquisitionCertificate (P : Parameters) (Q : Generator (Fin N))
    (d : Fin N → ℝ) (T : ℝ) where
  U : ℝ
  Kw : ℝ
  X : ℝ
  bx : ℝ
  bw : ℝ
  z : Forcing (Fin N) → ℝ
  U_pos : 0 < U
  Kw_pos : 0 < Kw
  bx_pos : 0 < bx
  bw_pos : 0 < bw
  z_pos : ∀ j, 0 < z j
  amplitude_pos : 0 < amplitude P U
  activity_cap : 1 - P.activity.g + 2*bx < X
  quiet_cap : X < 2
  input_clearance : (N : ℝ)*Kw*X < U
  relation_cap : learnedCeiling P Q d U + acquisitionError P Q d U T Kw X bx bw z < Kw

end
end MindFormal.A617Judgment.EpisodeFamily

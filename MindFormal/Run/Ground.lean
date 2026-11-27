import MindFormal.Equations.AdmittedMind
import MindFormal.Run.ActionHistory
import MindFormal.Run.PhysicalCoupledFlow
set_option linter.style.header false

namespace MindFormal
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped NNReal

/-- 02.12, ground: a probability space and a standard independent source
basis relative to the stated filtration. Independence of whole source paths
states the joint family; independence of the entire vector of future increments
from F_s states the relative-filtration condition. Correlated coordinate noises
are formed by the instance's loading matrix. Neither a world nor a start is here. -/
structure EquationGround (Ω J : Type*) [mΩ : MeasurableSpace Ω] where
  μ : Measure Ω
  probability : IsProbabilityMeasure μ
  filtration : Filtration ℝ≥0 mΩ
  brownian : J → ℝ≥0 → Ω → ℝ
  isBrownian : ∀ j, IsBrownianReal (brownian j) μ
  adapted : ∀ j, StronglyAdapted filtration (brownian j)
  joint_independent : iIndepFun (fun j z ↦ fun t ↦ brownian j t z) μ
  future_independent : ∀ s : ℝ≥0, Indep (filtration s)
    (MeasurableSpace.comap (fun z ↦ fun p : J × ℝ≥0 ↦
      brownian p.1 (s + p.2) z - brownian p.1 s z) inferInstance) μ

variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}

/-- 02.12, constructor restriction: every ambient null set belongs to
F0. It is separate from the book's ground and is used by the existing measurable
solver's total extension on exceptional Brownian/world realizations. -/
def CompletedEquationGround (G : EquationGround Ω J) : Prop :=
  ∀ s : Set Ω, G.μ s = 0 → MeasurableSet[G.filtration 0] s

/-- 02.12, D10/D11: an ordinary world is an adapted nonnegative input
process supported on the sensed set, locally bounded on one probability-one
event. This type makes no own-action-history assumption; it also covers the
input of a member of a group of minds on their common ground. -/
structure ProcessWorld (I : EquationInstance N n T Λ J) (G : EquationGround Ω J) where
  input : ℝ≥0 → Ω → Fin N → ℝ
  adapted : Adapted G.filtration input
  nonnegative : ∀ t z, 0 ≤ input t z
  off_sensed : ∀ t z i, i ∉ I.sensed → input t z i = 0
  locally_bounded : ∀ᵐ z ∂G.μ, ∀ H : ℝ≥0,
    ∃ U : ℝ, 0 ≤ U ∧ ∀ t ∈ Iic H, ‖input t z‖ ≤ U

/-- 02.12, constructed-world restriction: a measurable strict-past
function of one's own finite chronological action record. Joint history
progressiveness and the single AE event before all history/horizon bounds are
extra constructor hypotheses. The ordinary ProcessWorld has neither restriction. -/
structure ConstructedWorld (I : EquationInstance N n T Λ J) (G : EquationGround Ω J) where
  world : ℝ → FiniteActionHistory (Fin N) → Ω → Fin N → ℝ
  causal : CausalWorldHyp G.μ G.filtration world
  nonnegative : ∀ z h, ChronologicalHistory h → ∀ t, 0 ≤ t →
    0 ≤ strictPastInput world t h z
  off_sensed : ∀ z h, ChronologicalHistory h → ∀ t, 0 ≤ t →
    ∀ i, i ∉ I.sensed → strictPastInput world t h z i = 0

/-- 02.12, D2--D6: the state at zero is chosen separately from the instance
and world. It is physical and F0-measurable. Ordinary activity reflection and
empty entering native records are the named restriction of the present adapter. -/
structure EquationStart (G : EquationGround Ω J) (N n : ℕ) (T Λ : Type*) where
  state : Ω → PhysicalState N n T Λ
  measurable : Measurable[G.filtration 0] (fun z ↦ (state z).val)

end
end MindFormal

import MindFormal.Tools.A699Shared.MetricExact
import MindFormal.Equations.AssembledDrift
import Mathlib.Analysis.InnerProductSpace.PiL2
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A699Shared
noncomputable section
open MeasureTheory Set
open scoped BigOperators

variable {C T Λ H : Type*} {n : ℕ} [Fintype C] [Fintype Λ]
  [MeasurableSpace H]

abbrev LearnedIndex (C : Type*) (n : ℕ) (T : Type*) := (C × C) ⊕ (C × Fin n × T)

def learnedIndex (j : LearnedIndex C n T) : CoordinateIndex C n T Λ :=
  j.elim Sum.inl (fun iba ↦ .inr (.inr (.inl iba)))

/-- The actual II and III coordinates, with every value kind and horizon. -/
def learnedProjection (s : MindState C n T Λ) : EuclideanSpace ℝ (LearnedIndex C n T) :=
  (EuclideanSpace.equiv (LearnedIndex C n T) ℝ).symm (fun j ↦ s (learnedIndex j))

/-- Specify only the existing learned coordinates; retain all other
physical coordinates in the hidden state. Signed links and values have no
boundary, while no modification of the activity or trace is made. -/
def stateAtLearned (z : EuclideanSpace ℝ (LearnedIndex C n T))
    (s : MindState C n T Λ) : MindState C n T Λ :=
  Sum.elim (fun ij ↦ z (.inl ij))
    (Sum.elim (fun i ↦ s (.inr (.inl i)))
      (Sum.elim (fun iba ↦ z (.inr iba)) (fun il ↦ s (.inr (.inr (.inr il))))))

omit [Fintype C] [Fintype Λ] in
theorem stateAtLearned_self (s : MindState C n T Λ) :
    stateAtLearned (learnedProjection s) s = s := by
  funext c
  rcases c with ij | (i | (iba | il)) <;> rfl

/-- RC6's links-only version retains the whole value array in hidden data. -/
def stateAtLinks (z : EuclideanSpace ℝ (C × C)) (s : MindState C n T Λ) :
    MindState C n T Λ := Sum.elim (fun ij ↦ z ij) (fun c ↦ s (.inr c))

omit [Fintype C] [Fintype Λ] in
theorem stateAtLinks_self (s : MindState C n T Λ) :
    stateAtLinks ((EuclideanSpace.equiv (C × C) ℝ).symm (fun ij ↦ s (.inl ij))) s = s := by
  funext c
  cases c <;> rfl

/-- A specified averaging ensemble, with all state, input, modes and
predictive history allowed in H. The measure, input and hidden state may
depend on every learned coordinate. Its integral is the full literal
assembled writer. Probability and integrability are required only on the
stated domain. An actual conditional-mean interpretation requires the
printed closure/conditional-distribution identification; this type also
admits the explicitly labelled averaging comparisons allowed by RC4/RC6. -/
structure NativeAverage (J : Type*) [Fintype J]
    (d : MindDriftData C n T Λ) (U : Set (EuclideanSpace ℝ J)) where
  index : J → CoordinateIndex C n T Λ
  state : EuclideanSpace ℝ J → H → MindState C n T Λ
  input : EuclideanSpace ℝ J → H → C → ℝ
  mode : EuclideanSpace ℝ J → H → C → ℝ
  ensemble : EuclideanSpace ℝ J → Measure H
  probability : ∀ z ∈ U, IsProbabilityMeasure (ensemble z)
  coordinates : ∀ z ∈ U, ∀ h j, state z h (index j) = z j
  integrable : ∀ z ∈ U, ∀ j, Integrable
    (fun h ↦ assembledDrift d (input z h) (mode z h) (state z h) (index j)) (ensemble z)

namespace NativeAverage
variable {J : Type*} [Fintype J] {d : MindDriftData C n T Λ}
  {U : Set (EuclideanSpace ℝ J)}

/-- No frozen-pattern differentiation is built into the average: π_z and
every hidden physical read stay inside this function of the learned state. -/
def mean (A : NativeAverage (H := H) J d U) : EuclideanSpace ℝ J → EuclideanSpace ℝ J :=
  fun z ↦ (EuclideanSpace.equiv J ℝ).symm (fun j ↦
    ∫ h, assembledDrift d (A.input z h) (A.mode z h) (A.state z h) (A.index j) ∂A.ensemble z)

theorem mean_apply (A : NativeAverage (H := H) J d U) (z : EuclideanSpace ℝ J) (j : J) :
    A.mean z j = ∫ h,
      assembledDrift d (A.input z h) (A.mode z h) (A.state z h) (A.index j) ∂A.ensemble z := rfl

/-- The continuous full-average branch, including domains with holes and
compatible continuous branch potentials. No desired potential or period
condition is a premise of this equivalence. -/
theorem metric_periods (A : NativeAverage (H := H) J d U)
    (G : FixedMetric (EuclideanSpace ℝ J)) (hU : IsOpen U) (hc : IsConnected U)
    (hb : ContinuousOn A.mean U) :
    (∃ F : EuclideanSpace ℝ J → ℝ, ∀ z ∈ U,
      HasGradientAt F (-(G.map.symm (A.mean z))) z) ↔ ZeroPeriods U (G.form A.mean) :=
  G.potential_iff_periods hU hc hb

/-- The complete closed conditional average satisfies the fixed-metric
gradient criterion precisely when its full Jacobian satisfies RC4.1/RC6.1
on the whole simply connected open domain. Sol consumers choose J as all
W/v coordinates for RC4, or all W coordinates for RC6, and bind `index`
to `learnedIndex` or `Sum.inl`. Thus hidden values, gain, traces, input,
pulses and the dependence of the experience distribution are retained. -/
theorem metric_jacobian (A : NativeAverage (H := H) J d U)
    (G : FixedMetric (EuclideanSpace ℝ J)) (hU : IsOpen U) (hsc : IsSimplyConnected U)
    (hb : DifferentiableOn ℝ A.mean U) :
    (∃ F : EuclideanSpace ℝ J → ℝ, ∀ z ∈ U,
      HasGradientAt F (-(G.map.symm (A.mean z))) z) ↔
    ∀ z ∈ U, (fderiv ℝ A.mean z).comp G.map.toContinuousLinearMap =
      G.map.toContinuousLinearMap.comp (fderiv ℝ A.mean z).adjoint :=
  G.potential_iff_jacobian hU hsc hb

end NativeAverage
end
end MindFormal.A699Shared

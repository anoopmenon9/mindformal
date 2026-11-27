import MindTag
import MindFormal.Example.A617Transaction.SourcePopulation
import MindFormal.Example.A617Transaction.SourceQuery
set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false
namespace MindFormal.A617Transaction.Source
noncomputable section
open Set MeasureTheory OmissionTests
open scoped NNReal BigOperators

/-- S11's full compensated rows have two strictly positive source-cue
increments with distinct receiver rates. The old context column is retained. -/
@[clause "04.27" 5]
theorem result_04_27_5_routes_L619 {D t : ℝ} (hD : 0 < D) (ht : 0 < t) :
    (∀ i : Fin 2,0 < mindRelation (referenceState D t) (sourceReceiver i) 2-
      mindRelation (referenceState D 0) (sourceReceiver i) 2) ∧
    (∀ i : Fin 2,mindRelation (referenceState D t) (sourceReceiver i) 2-
      mindRelation (referenceState D 0) (sourceReceiver i) 2=
        D*(1-Real.exp (-(1/2:ℝ)*tc7Levels (sourceReceiver i)*t))) := reference_source_gain hD ht

/-- Three finite integer repetition counts give both strict reference
gaps. Native probability orderings use the complete S4--S7 theorem in
SourceDirections; no reference score is called a response frequency. -/
@[clause "04.27" 5]
theorem result_04_27_5_repetitions_L619 {D : ℝ} (hD : 0 < D) :
    referenceContrast D 0 < referenceContrast D sourceCycle ∧
    referenceContrast D (2*sourceCycle) < referenceContrast D sourceCycle := reference_repetitions hD

variable {ν lam : ℚ} (hν : 0 < ν) (hlam : 0 < lam) (ε : ℝ) (hε : 0 < ε)

/-- The explicit all-writer S11 reference has arbitrarily accurate
positive-noise native perturbations for every finite comparison family.
One mind, noise amplitude and bias radius serve all conditions; all
subsequent causal query programs continue in the same native runs.
This constructs acquisition, while the printed S4--S7 read margins remain
conditions of the native report comparison. -/
@[clause "04.27" 5]
theorem result_04_27_5_family_L619 {K Ω : Type*} [Finite K] [Nonempty K] [MeasurableSpace Ω]
    (D : ℝ) (H : K → ℝ≥0) {δ η : ℝ} (hδ : 0 < δ) (hη : 0 < η) :
    ∃ ρ r : ℝ,∃ hρ : 0 < ρ,0 < r ∧
      ∀ (G : EquationGround Ω Unit) (hG : CompletedEquationGround G)
        (θ : Ω → ℝ) (hθ : Measurable[G.filtration 0] θ),
        (∀ ω,|θ ω| ≤ r) →
        ∀ (f : K → ℝ × FiniteActionHistory (Fin 6) → Fin 6 → ℝ)
          (hf : ∀ k,Measurable (f k)) (U : K → ℝ) (hU : ∀ k,0 ≤ U k)
          (hfb : ∀ k h i,0 ≤ f k h i ∧ f k h i ≤ U k),
          ∃ good : K → Set Ω,∀ k,
            let E := nativeExperiment hν hlam ε hε D ρ hρ (H k) (f k) (hf k) (U k) (hU k) (hfb k) G hG θ hθ
            MeasurableSet (good k) ∧ good k ⊆ {ω | E.data.toPhysicalBrownianData.Good ω} ∧
            1-η ≤ G.μ.real (good k) ∧ ∀ ω ∈ good k,∀ t ∈ Icc 0 (H k:ℝ),
              ‖(E.data.toPhysicalBrownianData.globalData ω).state t-referenceState D t‖ < δ ∧
              (E.data.toPhysicalBrownianData.globalData ω).pulse t=heldMode (some 0) ∧
              (E.data.toPhysicalBrownianData.globalData ω).input t=0 := finite_active_family hν hlam ε hε D H hδ hη

/-- The compensating context is suppressed by a familiar input cue,
using the complete actual I normalization pool and native IV guard. The
source outputs and event primary channel receive no direct query command.
The coefficient and original-noise bounds include all within-test writes. -/
@[clause "04.27" 5]
theorem result_04_27_5_context_L619 (noise : ℝ)
    (R : PhysicalGlobalData 6 1 Unit Unit) (hdata : R.data=(mind hν hlam ε hε noise).drift)
    {S H A b : ℝ} (hS : 0 ≤ S) (hA : 0 ≤ A) (hb : 0 ≤ b)
    (hu : ∀ t ∈ Icc 0 H,R.input (S+t)=question (102*(A+1)))
    (hc : ∀ t ∈ Icc 0 H,questionBackground ε (R.state (S+t)) 3 ≤ A)
    (hqcue : ∀ t ∈ Icc 0 H,-A ≤ questionBackground ε (R.state (S+t)) 2)
    (hn : ∀ t ∈ Icc 0 (S+H),|R.driver t.toNNReal (.inr (.inl 3))| ≤ b) :
    ∀ t ∈ Icc 0 H,
      mindActivity (R.state (S+t)) 3 ≤ Real.exp (-R.data.activity.ν*t)*mindActivity (R.state S) 3+4*b ∧
      (Real.exp (-R.data.activity.ν*t)*mindActivity (R.state S) 3+4*b < R.reads.awarenessBar →
        R.reads.guards true (R.realPath (S+t)) 3 < 0) := native_question_context_suppression hν hlam ε hε noise R hdata hS hA hb hu hc hqcue hn

end
end MindFormal.A617Transaction.Source

import MindFormal.Chapters.Ch07.A595Carried.CT1InputInnovation
import MindFormal.Tools.DeterministicBrownianShift.PastTube

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.A595Carried.CT1
noncomputable section
open Set MeasureTheory CoholdingExample ConceptPreparation AccessibleOutcome
open scoped NNReal BigOperators

variable {N : ℕ}
namespace ControlledBank
variable {P : Parameters} {H : ℝ≥0} {S : PhysicalState N 1 Unit Unit}
  {x u : ℝ → Fin N → ℝ} (B : ControlledBank P H S x u)

def inputPrice (e b : ℝ) : ℝ :=
  (∏ _ : Sources N,BrownianAbsorption.lowerFactor (Real.pi^2*e^2*(H : ℝ)/(8*b^2)))^2*
    Real.exp (-(∑ j ∈ activityCoordinates N,∫ t in Ioc (0 : ℝ) (H : ℝ),
      (deriv (B.inputRawControl j) t)^2/e^2))

/-- Every original scalar is charged in the product, including every
relation/value innovation. Only the CM energy is supported on activity.
The resulting past event is measurable at the exact paid cut. -/
theorem input_preparation_price (hH : 0 < H) (hu : Continuous u) {L : ℝ≥0}
    (hx : ∀ i,LipschitzWith L (fun t ↦ x t i))
    {Ω : Type*} [MeasurableSpace Ω] (G : EquationGround Ω (Sources N))
    {e b : ℝ} (he : 0 < e) (hb : 0 < b) :
    0 < B.inputPrice e b ∧ B.inputPrice e b ≤ G.μ.real
      (DeterministicBrownianShift.Joint.pastShiftedGrid G.brownian H (fun _ ↦ e) B.inputRawControl b) := by
  let := G.probability
  have hp := DeterministicBrownianShift.Joint.ct1_scaled_tube_price
    (groundFiltration G) hH (fun _ ↦ e) (fun _ ↦ he) B.inputRawControl
    (B.inputRawControl_ac hu hx) B.inputRawControl_zero (B.inputRawControl_memLp hu hx)
    (activityCoordinates N) B.inputRawControl_nonactivity hb
  refine ⟨hp.1,hp.2.trans ?_⟩
  exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono
    (DeterministicBrownianShift.Joint.strictTube_pastShiftedGrid H (fun _ ↦ e) B.inputRawControl b))

theorem inputRawControl_continuous (hu : Continuous u) (j : Sources N) :
    Continuous (B.inputRawControl j) := by
  rcases j with ij | (i | iba)
  · exact continuous_const
  · have hf := (continuous_apply (.inr (.inl i))).comp (B.inputForcing_continuous hu)
    exact (((continuous_apply i).comp B.activity_continuous).sub continuous_const).sub
      (by apply continuous_iff_continuousAt.mpr; intro t
          exact (hf.integral_hasStrictDerivAt 0 t).hasDerivAt.continuousAt)
  · exact continuous_const

end ControlledBank

/-- Conditional reliability multiplies paid entry mass by one joint
future-source chance. It never subtracts an unconditional failure from
an arbitrarily small acquisition price. -/
theorem conditional_tube_transfer {Ω : Type*} [MeasurableSpace Ω]
    (G : EquationGround Ω (Sources N)) (H : ℝ≥0) {η b : ℝ} (hη : 0 < η) (hb : 0 < b) :
    ∃ e₀ : ℝ,0 < e₀ ∧ ∀ e : ℝ,0 < e → e ≤ e₀ →
      ∀ (s : ℝ≥0) (A F : Set Ω),MeasurableSet[G.filtration s] A →
      (A ∩ {ω | ∀ j,∀ t ≤ H,|e*(G.brownian j (s+t) ω-G.brownian j s ω)| ≤ b} ≤ᵐ[G.μ] F) →
      (1-η)*G.μ.real A ≤ G.μ.real (A ∩ F) := by
  let := G.probability
  obtain ⟨e₀,he₀,hsmall⟩ := DeterministicBrownianShift.Joint.future_common_event
    (groundFiltration G) H hη hb
  refine ⟨e₀,he₀,?_⟩
  intro e he hemax s A F hA hinc
  apply (hsmall e he hemax s A hA).trans
  apply ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
  filter_upwards [hinc] with ω hω hmem
  exact ⟨hmem.1,hω hmem⟩

/-- The conditional lower bound has a measurable inner witness, so it
also applies when the final native-read predicate is not yet known to be
measurable. No outer-measure upper bound is used as a success probability. -/
theorem conditional_tube_inner {Ω : Type*} [MeasurableSpace Ω]
    (G : EquationGround Ω (Sources N)) (H : ℝ≥0) {η b : ℝ} (hη : 0 < η) (hb : 0 < b) :
    ∃ e₀ : ℝ,0 < e₀ ∧ ∀ e : ℝ,0 < e → e ≤ e₀ →
      ∀ (s : ℝ≥0) (A F : Set Ω),MeasurableSet[G.filtration s] A →
      (A ∩ {ω | ∀ j,∀ t ≤ H,|e*(G.brownian j (s+t) ω-G.brownian j s ω)| ≤ b} ≤ᵐ[G.μ] F) →
      ∃ good : Set Ω,MeasurableSet good ∧ good ⊆ A ∩ F ∧
        (1-η)*G.μ.real A ≤ G.μ.real good := by
  let := G.probability
  obtain ⟨e₀,he₀,hchance⟩ := DeterministicBrownianShift.Joint.future_common_event
    (groundFiltration G) H hη hb
  refine ⟨e₀,he₀,?_⟩
  intro e he hemax s A F hA hinc
  let grid := (BrownianFiltration.future G.brownian s) ⁻¹'
    DeterministicBrownianShift.Joint.rationalTube H e b
  have hgrid : MeasurableSet grid :=
    (DeterministicBrownianShift.Joint.measurableSet_rationalTube H e b).preimage
      ((groundFiltration G).measurable_future s)
  have hreg : ∀ᵐ ω ∂G.μ,ω ∈ A ∩ grid → ω ∈ F := by
    filter_upwards [hinc,DeterministicBrownianShift.Joint.future_rationalTube_allTime_ae
      (groundFiltration G) s H e b] with ω hi hg hω
    exact hi ⟨hω.1,hg.mp hω.2⟩
  obtain ⟨V,hV,hVm,hVF⟩ := hreg.exists_measurable_mem
  let good := (A ∩ grid) ∩ V
  have heq : good =ᵐ[G.μ] A ∩
      {ω | ∀ j,∀ t ≤ H,|e*(G.brownian j (s+t) ω-G.brownian j s ω)| ≤ b} := by
    filter_upwards [hV,DeterministicBrownianShift.Joint.future_rationalTube_allTime_ae
      (groundFiltration G) s H e b] with ω hv hg
    exact propext (by simpa only [good,mem_inter_iff,hv,and_true,grid,mem_preimage,mem_ofPred_eq] using
      (and_congr_right (fun _ ↦ hg)))
  have hA' : MeasurableSet A := (G.filtration.le s) A hA
  refine ⟨good,(hA'.inter hgrid).inter hVm,?_,?_⟩
  · intro ω hω
    exact ⟨hω.1.1,hVF ω hω.2 hω.1⟩
  · rw [measureReal_congr heq]
    exact hchance e he hemax s A hA

end
end MindFormal.A595Carried.CT1

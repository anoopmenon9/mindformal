import MindFormal.Chapters.Ch06.A761WidthSharpness.Experiment
import MindFormal.Chapters.Ch06.A761WidthSharpness.Reads
import MindFormal.Run.CountableContinuationRepair.SharpEvent
import MindFormal.Run.A695LearningValue.ConstantRows
import MindFormal.Tools.DeterministicBrownianShift.TubePrice
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

/-! The member's run on one draw. On almost every draw the native experiment has its
pathwise equations (every writer, value, trace, the pool and both native clocks of its
own run), it enters at its entering state, and each coordinate's innovation is its level
times its own original source, read through the source's continuous version. -/
namespace MindFormal.A761WidthSharpness
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld CountableContinuationRepair
open DeterministicBrownianShift.Joint CountableScopeRepair
open scoped NNReal

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 mΩ} [ℱ.IsRightContinuous] {B : Coord → ℝ≥0 → Ω → ℝ}
  (hB : BrownianFiltration μ ℱ B) (hnull : ∀ s : Set Ω, μ s = 0 → MeasurableSet[ℱ 0] s)
  {m χ ς : ℝ} (hm : 0 < m) (hχ : 0 < χ) (hς : 0 < ς) (e : Entry)

/-- The member's run on one draw, through the horizon `H`. -/
structure Draw (H : ℝ≥0) (ω : Ω) where
  real : SharpRealization (experiment hB hnull hm hχ hς e) () ω
  start : (experiment hB hnull hm hχ hς e).observed.path () 0 ω = e.start.val
  driver : ∀ t ≤ H, ∀ c, real.path.driver t c = level χ ς c * continuousSource hB c t ω

theorem noise_row (c : Coord) (f : Coord → ℝ) :
    ∑ j, noiseMatrix χ ς c j * f j = level χ ς c * f c := by
  classical
  simp [noiseMatrix, Finset.sum_ite_eq]

/-- On almost every draw the member's run is a `Draw`. -/
theorem draw_ae (H : ℝ≥0) : ∀ᵐ ω ∂μ, Nonempty (Draw hB hnull hm hχ hς e H ω) := by
  have hc : ∀ c : Coord, ∀ᵐ ω ∂μ, ∀ t ≤ H,
      CompleteProjection.coordinateInnovation (experiment hB hnull hm hχ hς e) () c t ω =
        ∑ j, noiseMatrix χ ς c j * (B j t ω - B j 0 ω) := fun c ↦
    A695LearningValue.constant_coordinate (experiment hB hnull hm hχ hς e) () c
      (noiseMatrix χ ς c) (fun _ _ ↦ rfl) H
  have h0 : ∀ᵐ ω ∂μ, ∀ c, B c 0 ω = 0 :=
    ae_all_iff.mpr fun c ↦ (hB.brownian c).eval_zero_ae_eq_zero
  filter_upwards [sharp_native (experiment hB hnull hm hχ hς e) ()
      (experiment_floor hB hnull hm hχ hς e), experiment_initial hB hnull hm hχ hς e,
    ae_all_iff.mpr hc, common_source_version hB, h0]
    with ω ⟨P, hd, hs, hi, hmo, hn⟩ hstart hrow hver hz
  refine ⟨⟨⟨P, hd, hs, hi, hmo, hn⟩, hstart, fun t ht c ↦ ?_⟩⟩
  change P.driver t c = _
  rw [hn t c, hrow c t ht, noise_row, hz c, sub_zero, hver c t]

variable {hB hnull hm hχ hς e}

theorem Draw.data {H : ℝ≥0} {ω : Ω} (D : Draw hB hnull hm hχ hς e H ω) :
    D.real.path.data = (mind m χ ς).drift := D.real.data

theorem Draw.input {H : ℝ≥0} {ω : Ω} (D : Draw hB hnull hm hχ hς e H ω) (s : ℝ) :
    D.real.path.input s = input := D.real.input s

theorem Draw.state {H : ℝ≥0} {ω : Ω} (D : Draw hB hnull hm hχ hς e H ω) (s : ℝ) :
    D.real.path.state s = (experiment hB hnull hm hχ hς e).observed.path () s.toNNReal ω :=
  D.real.state s

theorem Draw.state0 {H : ℝ≥0} {ω : Ω} (D : Draw hB hnull hm hχ hς e H ω) :
    D.real.path.state 0 = e.start.val := by
  rw [D.state, Real.toNNReal_zero, D.start]

theorem Draw.pulse {H : ℝ≥0} {ω : Ω} (D : Draw hB hnull hm hχ hς e H ω) (s : ℝ) :
    D.real.path.pulse s =
      (experiment hB hnull hm hχ hς e).observed.rawMode s.toNNReal ω () := D.real.mode s

/-- The member's drift is physically regular (C1 on the physical domain). -/
theorem mind_regular (hm : 0 < m) (hχ : 0 < χ) (hς : 0 < ς) :
    PhysicalCoefficientRegularity (mind m χ ς).drift :=
  canonicalPresence_regular_of_primitives _ (mind_admission hm hχ hς).regular
    (mind_admission hm hχ hς).presence_derivative_lipschitz

end
end MindFormal.A761WidthSharpness

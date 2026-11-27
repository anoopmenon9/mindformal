import MindFormal.Chapters.Ch11.InformationOwn
import MindFormal.Run.OwnBox
set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.PageConsequences
noncomputable section
open Set MeasureTheory
open scoped NNReal
variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Fintype J]

/-- Every trained admitted mind still receives only a return its primitive
interface can supply. This quantifies over all chronological action histories,
so changing weights, scores, native actions or the preparation cannot evade
the obstruction. The second part prices an unavailable external distinction:
with identical complete physical experience, every measurable binary read of
the full state and both records has equal-prior error one half. -/
theorem unavailable_interface (E : StateExperiment Ω N n T Λ J)
    (inputs : Set (Fin N → ℝ))
    (interface : ∀ ω h, ChronologicalHistory h → ∀ t : ℝ≥0,
      strictPastInput E.world.world t h ω ∈ inputs) (H : ℝ≥0) :
    (∀ᵐ ω ∂E.ground.μ, ∀ t : ℝ≥0, (E.supportHistory ω).input t ∈ inputs) ∧
    (∀ u ∉ inputs, E.ground.μ {ω | ∃ t : ℝ≥0, (E.supportHistory ω).input t = u} = 0) ∧
    (let f := fun ω ↦ ((E.supportHistory ω).state H,
        fun c k ↦ E.supportRecord H c k ω)
     let μ := E.ground.μ.map f
     ∀ D, MeasurableSet D → Page.binaryRisk μ μ D = 1/2) := by
  have available : ∀ᵐ ω ∂E.ground.μ, ∀ t : ℝ≥0,
      (E.supportHistory ω).input t ∈ inputs := by
    filter_upwards [physicalBrownian_good_ae E.own.data.toPhysicalNoiseData] with ω hω
    intro t
    have he := constructed_input_formula E.own.data.toPhysicalNoiseData t ω
    rw [ite_eq_left hω] at he
    change (E.supportHistory ω).input t = strictPastInput E.world.world t
      (((E.supportHistory ω).toFinite t).coupledHistory false).val ω at he
    rw [he]
    exact interface ω _ (((E.supportHistory ω).toFinite t).coupledHistory false).property t
  refine ⟨available,?_,?_⟩
  · intro u hu
    have ha : ∀ᵐ ω ∂E.ground.μ, ¬ ∃ t : ℝ≥0, (E.supportHistory ω).input t = u := by
      filter_upwards [available] with ω hω
      rintro ⟨t,ht⟩
      exact hu (ht ▸ hω t)
    simpa only [not_not] using ae_iff.mp ha
  · intro f μ D hD
    let : IsProbabilityMeasure E.ground.μ := E.ground.probability
    have hm : Measurable f := Page.available_read_measurable E H id measurable_id
    let : IsProbabilityMeasure μ :=
      (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr E.ground.probability
    have hc := probReal_add_probReal_compl (μ := μ) hD
    dsimp [Page.binaryRisk]
    linarith

/-- Identical complete available experience supplies no binary distinction,
even when the experiments and their distributions on the source space differ.
This uses the whole state and both retained native records as the instrument. -/
theorem identical_available_law (E F : StateExperiment Ω N n T Λ J) (H : ℝ≥0)
    (same : E.ground.μ.map (fun ω ↦ ((E.supportHistory ω).state H,
        fun c k ↦ E.supportRecord H c k ω)) =
      F.ground.μ.map (fun ω ↦ ((F.supportHistory ω).state H,
        fun c k ↦ F.supportRecord H c k ω))) :
    ∀ D, MeasurableSet D → Page.binaryRisk
      (E.ground.μ.map (fun ω ↦ ((E.supportHistory ω).state H,
        fun c k ↦ E.supportRecord H c k ω)))
      (F.ground.μ.map (fun ω ↦ ((F.supportHistory ω).state H,
        fun c k ↦ F.supportRecord H c k ω))) D = 1/2 := by
  intro D hD
  rw [← same]
  let μ := E.ground.μ.map (fun ω ↦ ((E.supportHistory ω).state H,
    fun c k ↦ E.supportRecord H c k ω))
  let : IsProbabilityMeasure E.ground.μ := E.ground.probability
  have hm := Page.available_read_measurable E H id measurable_id
  let : IsProbabilityMeasure μ :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr E.ground.probability
  have hc := probReal_add_probReal_compl (μ := μ) hD
  change (μ.real D+μ.real Dᶜ)/2=1/2
  linarith

end
end MindFormal.PageConsequences

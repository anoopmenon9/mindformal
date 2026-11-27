import MindFormal.Run.A641Practice.RecordUniqueness
import MindTag

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.A641Practice
noncomputable section
open Set MeasureTheory
open scoped ENNReal NNReal
variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ]

/-- RD7.4: equality of actual received streams and cumulative original
innovations through H, for the same entering acquired mind and native
rules, implies equality of the entire interaction record on the good
event. The selective answer is bounded by the calibrated control plus
the coupling failure. The printed total-variation alternative is also
retained. No state, focus, act or interpretation equality is assumed. -/
@[clause "24.11" 6]
theorem result_24_11_6_L646 (μ : Measure Ω) (changed control : Ω → PhysicalGlobalData N n T Λ)
    (H : ℝ≥0) (answer : Set Ω) (interpretation : Set (CompleteFiniteRecord N n T Λ H))
    {ε : ℝ≥0∞}
    (hanswer : answer ⊆ (fun ω ↦ completeFiniteRecord (changed ω) H) ⁻¹' interpretation) :
    (∀ good : Set Ω, μ goodᶜ ≤ ε →
      (∀ ω ∈ good, (control ω).data=(changed ω).data) →
      (∀ ω ∈ good, (control ω).start=(changed ω).start) →
      (∀ ω ∈ good, (control ω).pause=(changed ω).pause) →
      (∀ ω ∈ good, (control ω).reads=(changed ω).reads) →
      (∀ ω ∈ good, ∀ t : ℝ≥0, t ≤ H → (control ω).driver t=(changed ω).driver t) →
      (∀ ω ∈ good, ∀ t ∈ Icc (0:ℝ) H, (changed ω).input t=(control ω).input t) →
      μ answer ≤ μ ((fun ω ↦ completeFiniteRecord (control ω) H) ⁻¹' interpretation)+ε) ∧
    (RecordDistanceBound μ (fun ω ↦ completeFiniteRecord (changed ω) H)
        (fun ω ↦ completeFiniteRecord (control ω) H) ε → MeasurableSet interpretation →
      μ answer ≤ μ ((fun ω ↦ completeFiniteRecord (control ω) H) ⁻¹' interpretation)+ε) := by
  constructor
  · intro good hbad hd hs hp hr hw hu
    apply record_coupling_bound μ _ _ good answer interpretation hbad _ hanswer
    intro ω hω
    exact complete_record_of_received_stream _ _ H (hd ω hω) (hs ω hω) (hp ω hω)
      (hr ω hω) (hw ω hω) (hu ω hω)
  · exact fun hTV hI ↦ record_distance_bound μ _ _ answer interpretation hTV hI hanswer

end
end MindFormal.A641Practice

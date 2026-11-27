import MindTag
import MindFormal.Run.A641Awareness.Signs
import MindFormal.Tools.A641Awareness.Counting

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.A641Awareness
noncomputable section
open MeasureTheory Set GivenCompleteHistory
open scoped NNReal BigOperators

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  (r : GroupsWorld.ObservedContinuation μ ℱ A N n V Λ J)

/-- AS1 §3. P: an actual complete continuation, with every activity in
the member's own pool. H: positive awareness bar, finite first activity
moments and a valid expected-total bound U, obtained with its original
reflection/noise moment hypotheses. C: the expected actual aware count.
The target-count ceiling is not imposed on a noisy realization. -/
@[clause "23.6" 51]
theorem result_23_6_51_L645 (a : A) (t : ℝ≥0) {bar U : ℝ} (hb : 0 < bar)
    (hi : ∀ i,Integrable (fun ω ↦ activity r a t ω i) μ)
    (hU : (∫ ω,∑ i,activity r a t ω i ∂μ) ≤ U) :
    (∫ ω,awareCount bar (activity r a t ω) ∂μ) ≤ min (N a : ℝ) (U/bar) := by
  have hx : ∀ᵐ ω ∂μ,∀ i,0 ≤ activity r a t ω i := by
    filter_upwards [r.physical] with ω hω
    exact (hω a t).1
  simpa only [Fintype.card_fin] using expected_count μ
    (fun ω ↦ activity r a t ω)
    (fun i ↦ (activity_adapted r a i t).measurable.mono (ℱ.le t) le_rfl)
    hx hi hb hU

/-- AS1 §3. The same actual-history and first-moment premises, with a
positive requested count m, give the displayed Markov tail bound. All
dependence between activities, native modes and returns is retained. -/
@[clause "23.6" 52]
theorem result_23_6_52_L645 (a : A) (t : ℝ≥0) {bar U m : ℝ}
    (hb : 0 < bar) (hm : 0 < m)
    (hi : ∀ i,Integrable (fun ω ↦ activity r a t ω i) μ)
    (hU : (∫ ω,∑ i,activity r a t ω i ∂μ) ≤ U) :
    μ.real {ω | m ≤ awareCount bar (activity r a t ω)} ≤ min 1 (U/(m*bar)) := by
  have hx : ∀ᵐ ω ∂μ,∀ i,0 ≤ activity r a t ω i := by
    filter_upwards [r.physical] with ω hω
    exact (hω a t).1
  exact count_tail μ (fun ω ↦ activity r a t ω)
    (fun i ↦ (activity_adapted r a i t).measurable.mono (ℱ.le t) le_rfl)
    hx hi hb hm hU

end
end MindFormal.A641Awareness

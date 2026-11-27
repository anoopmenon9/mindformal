import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
set_option linter.style.header false

namespace MindFormal.RecordLearners
noncomputable section
open MeasureTheory ProbabilityTheory

/-- Iterate the existing measure/kernel operations once per actual economic
observation. The kernel can depend on the whole economic prefix. -/
def economicUpdates {R S : Type*} [MeasurableSpace S]
    (initial : Measure S) (update : List R → Kernel S S) : List R → Measure S
  | [] => initial
  | r :: tail => economicUpdates ((update [r]) ∘ₘ initial)
      (fun past ↦ update (r :: past)) tail

/-- Deterministic redundant renderings are omitted inputs, as required by
the excluded class. This admits randomized latent updates and responses. -/
theorem fixed_record_laws {R S O Display : Type*}
    [MeasurableSpace S] [MeasurableSpace O]
    (initial : Measure S) (update : List R → Kernel S S)
    (response : List R → Kernel S O) (records₀ records₁ : List (R × Display))
    (matched : records₀.map Prod.fst = records₁.map Prod.fst) :
    economicUpdates initial update (records₀.map Prod.fst) =
      economicUpdates initial update (records₁.map Prod.fst) ∧
    (response (records₀.map Prod.fst)) ∘ₘ
        economicUpdates initial update (records₀.map Prod.fst) =
      (response (records₁.map Prod.fst)) ∘ₘ
        economicUpdates initial update (records₁.map Prod.fst) := by
  constructor <;> rw [matched]

/-- Adjoining a known measurable function of a retained record leaves
exactly the same information sigma-field. -/
theorem known_copy_information {Ω R D : Type*} [MeasurableSpace R] [MeasurableSpace D]
    (record : Ω → R) (display : R → D) (hd : Measurable display) :
    MeasurableSpace.comap (fun ω ↦ (record ω, display (record ω))) inferInstance =
      MeasurableSpace.comap record inferInstance := by
  apply le_antisymm
  · change MeasurableSpace.comap ((fun r ↦ (r, display r)) ∘ record) _ ≤ _
    rw [← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono ((measurable_id.prodMk hd).comap_le)
  · change MeasurableSpace.comap (Prod.fst ∘
      (fun ω ↦ (record ω, display (record ω)))) _ ≤ _
    rw [← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono measurable_fst.comap_le

end
end MindFormal.RecordLearners

import MindTag
import MindFormal.Run.A630EncounterLaws.Timing

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.A630EncounterLaws
noncomputable section
open MeasureTheory GroupsWorld
open scoped NNReal

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A]
  {N n : A → ℕ} {V Λ : A → Type*}
  [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
  (r : ObservedContinuation μ ℱ A N n V Λ J)

/-- OM1.2's count holds on every actual focus and action record in
an endpoint-inclusive interval, including an initially eligible event.
All native drift, pulse, clock and original innovation data remain in r. -/
@[clause "19.13" 10]
theorem result_19_13_10_L631 (H : ℝ≥0) (ω : Ω) (a : A) (entry length : ℝ) :
    (occupiedWindow r H ω a true entry length).ncard ≤
      1+⌊length/(r.member a).pause true⌋₊ ∧
    (occupiedWindow r H ω a false entry length).ncard ≤
      1+⌊length/(r.member a).pause false⌋₊ :=
  ⟨native_window_count r H ω a true entry length,
    native_window_count r H ω a false entry length⟩

/-- OM2 section 6: any actually implemented ordered chain of d positive
serial IV selections costs at least (d-1) native focus pauses. A contents
count does not supply the slots; they are read from r's actual record. -/
@[clause "19.15" 23]
theorem result_19_15_23_L631 (H : ℝ≥0) (ω : Ω) (a : A) {d : ℕ} (hd : 0 < d)
    (index : Fin d → ℕ) (ordered : StrictMono index) (time : Fin d → ℝ)
    (label : Fin d → Fin (N a))
    (slots : ∀ k, (r.records H ω a true).val.val (index k)=(time k,Sum.inl (label k))) :
    ((d-1:ℕ):ℝ)*(r.member a).pause true ≤ time ⟨d-1,by omega⟩-time ⟨0,hd⟩ :=
  native_serial_elapsed r H ω a hd index ordered time label slots

end
end MindFormal.A630EncounterLaws

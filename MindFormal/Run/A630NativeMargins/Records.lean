import MindFormal.Tools.A630NativeMargins.Information
import MindFormal.Run.A595Trade.Construction
import MindFormal.Run.GroupsWorld.NativeMargins

set_option linter.style.header false

namespace MindFormal.A630NativeMargins
noncomputable section
open Set MeasureTheory GroupsWorld
open scoped NNReal

variable {Ω A J X I : Type*} [mΩ : MeasurableSpace Ω] [Fintype A]
  {N n : A → ℕ} {V Λ : A → Type*}
  [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
  (r : ObservedContinuation μ ℱ A N n V Λ J)
  [MeasurableSpace X]

/-- A declared finite read of the complete native record. Encoding is
defined on all complete records, including deferrals, wrong labels and
histories outside a successful corridor. A null convention may retain
any null records, but cannot discard a positive-mass record. -/
structure FiniteInstrument where
  entry : Ω → ℝ≥0
  exit : Ω → WithTop ℝ≥0
  entry_measurable : Measurable entry
  exit_measurable : Measurable exit
  entryBefore : Bool
  deadlineClosed : Bool
  encode : OfferRecord A N n V Λ Unit → X
  encode_measurable : Measurable encode
  partition : I → Setoid X
  retained : Set X
  retains_positive : ∀ x,
    (μ.map (encode ∘ r.offerRecord entry exit (fun _ ↦ ()) entryBefore deadlineClosed))
      {x} ≠ 0 → x ∈ retained

variable {r}
namespace FiniteInstrument
variable (D : FiniteInstrument (X := X) (I := I) r)

def read : Ω → X := D.encode ∘
  r.offerRecord D.entry D.exit (fun _ ↦ ()) D.entryBefore D.deadlineClosed

theorem measurable_read : Measurable D.read :=
  D.encode_measurable.comp (r.measurable_offerRecord D.entry_measurable
    D.exit_measurable measurable_const _ _)

abbrev Record := D.retained

/-- Restriction implements precisely the declared zero-mass convention;
it is unrelated to the success of any stage or whether it was visited. -/
def partitions : I → Setoid D.Record :=
  fun i ↦ (D.partition i).comap Subtype.val

@[instance_reducible] def commonInformation : MeasurableSpace D.Record :=
  information (A640SharedReports.RecordGraph.common D.partitions)

theorem common_intersection :
    D.commonInformation = ⨅ i, information (D.partitions i) :=
  information_intersection D.partitions

theorem atoms (E : Set D.Record) :
    InformationAtom D.commonInformation E ↔ ∃ x, E = component D.partitions x :=
  atom_iff_component D.partitions E

theorem common_knowledge (E : Set D.Record) (x : D.Record) :
    x ∈ commonKnowledge D.partitions E ↔ component D.partitions x ⊆ E :=
  commonKnowledge_iff_component D.partitions E x

end FiniteInstrument
end
end MindFormal.A630NativeMargins

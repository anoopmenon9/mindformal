import MindFormal.Run.A640Standards.StageReads

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A640Standards.NativeRows
noncomputable section
open MeasureTheory ProbabilityTheory GroupsWorld
open scoped NNReal
attribute [local instance] Classical.decEq Classical.propDecidable

variable {Ω A J X : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace X]
  [Fintype A] {N n : A → ℕ} {V Λ : A → Type*}
  [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)

/-- The printed encounter and sampling protocol. These are measurable
read functions on the complete record, not a proposed encounter law,
invariant, response, winner or Markov-sufficiency assertion. -/
structure EncounterProtocol where
  enter : Ω → X
  enter_measurable : Measurable enter
  entry : Ω → ℝ≥0
  entry_measurable : Measurable entry
  exit : Ω → WithTop ℝ≥0
  exit_measurable : Measurable exit
  entryBefore : Bool
  deadlineClosed : Bool
  round : ℕ
  index : A → ℕ
  free : OfferRecord A N n V Λ Unit → Bool
  free_measurable : Measurable free
  retain : OfferRecord A N n V Λ Unit → X
  retain_measurable : Measurable retain

namespace EncounterProtocol
variable (p : EncounterProtocol (Ω := Ω) (A := A) (N := N) (n := n)
  (V := V) (Λ := Λ) (X := X))

/-- Complete marked encounter, internally disintegrated from the actual
original experiment; clocks, duration and missing acts are retained. -/
def kernel : Kernel X (OfferRecord A N n V Λ Unit) :=
  nativeKernel E p.enter p.entry p.exit p.entryBefore p.deadlineClosed

instance kernel_markov : IsMarkovKernel (p.kernel E) := inferInstanceAs
  (IsMarkovKernel (nativeKernel E p.enter p.entry p.exit p.entryBefore p.deadlineClosed))

/-- The stated sufficient retained variable is read from the complete
record. Iterating this kernel is justified only under the source's separate
protocol-sufficiency hold. -/
def transition : Kernel X X := retainedKernel (p.kernel E) p.retain

instance transition_markov : IsMarkovKernel (p.transition E) :=
  retainedKernel_markov (p.kernel E) p.retain p.retain_measurable

def actRead : OfferRecord A N n V Λ Unit → NativeMark A N Unit :=
  recordMark p.round p.index p.free (fun _ _ ↦ ())

omit [Fintype A] [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)] in
theorem actRead_measurable : Measurable p.actRead :=
  recordMark_measurable p.round p.index p.free (fun _ _ ↦ ())
    p.free_measurable measurable_const

theorem actual_joint :
    (μ.map p.enter) ⊗ₘ p.kernel E = μ.map (fun ω ↦ (p.enter ω,
      E.observed.offerRecord p.entry p.exit (fun _ ↦ ())
        p.entryBefore p.deadlineClosed ω)) :=
  nativeKernel_actual E p.enter p.entry p.exit p.enter_measurable
    p.entry_measurable p.exit_measurable p.entryBefore p.deadlineClosed

def marks (π : Measure X) [IsProbabilityMeasure π] : MarkedMass (NativeMark A N Unit) :=
  law (p.kernel E) π p.actRead p.actRead_measurable

def markKernel : Kernel X (NativeMark A N Unit) := (p.kernel E).map p.actRead

instance markKernel_markov : IsMarkovKernel (p.markKernel E) :=
  Kernel.IsMarkovKernel.map (p.kernel E) p.actRead_measurable

/-- Native acts are decoded into the declared finite game. Off-menu and
absent acts survive as None until the exact zero-invalid-mass test. -/
def stage {C : Type*} (π : Measure X) [IsProbabilityMeasure π]
    (decode : (a : A) → Fin (N a) → Option C)
    (positive : 0 < (p.marks E π).accepted Prod.fst) :
    StageFlow (NativeMark A N Unit) A (Option C) Unit where
  marks := p.marks E π
  instrument := instrument decode ()
  positive := positive

end EncounterProtocol
end
end MindFormal.A640Standards.NativeRows

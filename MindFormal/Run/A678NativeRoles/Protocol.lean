import MindFormal.Run.A640Standards.NativeRows
import MindFormal.Run.A674GeneralNoise.Contract

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A678NativeRoles
noncomputable section
open MeasureTheory ProbabilityTheory GroupsWorld
open scoped NNReal

variable {Ω A J X : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace X]
  [Fintype A] {N n : A → ℕ} {V Λ : A → Type*}
  [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)

/-- The sufficient retained instrument reads the preceding retained state
as well as the entire actual encounter. In particular an unbounded history
can be appended rather than replaced by the last encounter. Calendar,
pending deliveries and predictive world history are retained by this read.
The read and interval are supplied; their conditional law is computed. -/
structure Protocol where
  enter : Ω → X
  enter_measurable : Measurable enter
  entry : Ω → ℝ≥0
  entry_measurable : Measurable entry
  exit : Ω → WithTop ℝ≥0
  exit_measurable : Measurable exit
  entryBefore : Bool
  deadlineClosed : Bool
  free : OfferRecord A N n V Λ Unit → Bool
  free_measurable : Measurable free
  retain : X × OfferRecord A N n V Λ Unit → X
  retain_measurable : Measurable retain

namespace Protocol
variable (p : Protocol (Ω := Ω) (A := A) (N := N) (n := n)
  (V := V) (Λ := Λ) (X := X))

def kernel : Kernel X (OfferRecord A N n V Λ Unit) :=
  A640Standards.NativeRows.nativeKernel E p.enter p.entry p.exit p.entryBefore p.deadlineClosed

instance kernel_markov : IsMarkovKernel (p.kernel E) := inferInstanceAs
  (IsMarkovKernel (A640Standards.NativeRows.nativeKernel E p.enter p.entry p.exit
    p.entryBefore p.deadlineClosed))

/-- The state marginal carries the incoming whole history through the
joint kernel before applying the declared history update. -/
def transition : Kernel X X := (Kernel.id ×ₖ p.kernel E).map p.retain

instance transition_markov : IsMarkovKernel (p.transition E) :=
  Kernel.IsMarkovKernel.map _ p.retain_measurable

theorem actual_joint :
    (μ.map p.enter) ⊗ₘ p.kernel E = μ.map (fun ω ↦ (p.enter ω,
      E.observed.offerRecord p.entry p.exit (fun _ ↦ ()) p.entryBefore p.deadlineClosed ω)) :=
  A640Standards.NativeRows.nativeKernel_actual E p.enter p.entry p.exit
    p.enter_measurable p.entry_measurable p.exit_measurable p.entryBefore p.deadlineClosed

end Protocol

end
end MindFormal.A678NativeRoles

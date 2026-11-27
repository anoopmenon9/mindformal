import MindTag
import MindFormal.Run.A678NativeRoles.Contract

set_option linter.style.header false
set_option linter.style.longLine false

namespace MindFormal.A678NativeRoles
noncomputable section
open MeasureTheory ProbabilityTheory GroupsWorld A674GeneralNoise
open scoped NNReal

variable {Ω Ω' A J J' X : Type*}
  [mΩ : MeasurableSpace Ω] [mΩ' : MeasurableSpace Ω'] [MeasurableSpace X]
  [Fintype A] {N n : A → ℕ} {V Λ : A → Type*}
  [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  {μ' : Measure Ω'} [IsProbabilityMeasure μ'] {ℱ' : Filtration ℝ≥0 mΩ'}
  {B' : J' → ℝ≥0 → Ω' → ℝ} {hB' : BrownianFiltration μ' ℱ' B'}
  (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)
  (E' : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB')
  {Pending History Pending' History' : Type*}
  [MeasurableSpace Pending] [MeasurableSpace History]
  [MeasurableSpace Pending'] [MeasurableSpace History']

/-- 19.17.3, MY1.2--MY1.3; L680 core phase.
P: every pair of supplied complete admitted native continuations, every
declared common measurable retained encounter space (including all physical
coordinates, clocks, pending deliveries and unrestricted predictive/world
history), and the same linear scoring of actual primary returns and costs.
The probability spaces and original Brownian grounds may differ.
H: ordinary zero activity floors, actual measurable entering pending/history
reads. The finite branch retains only measurable bounded actual scoring and the defining
successive-retention equalities; it permits zero encounters. Stationary
response is a separate implication under its supplied invariant laws,
positive free masses and OM1's positive block minorization. Settled writer
balances separately retain endpoint equal laws, finite occupation moments
and true zero original-innovation means. Supplied proof steps: none.
C: the complete native finite performance difference including its initial
law term; the one-continuing-rule initial-law-only case; MY1.3 with a derived
bounded centered Poisson solution and its direct/free/future numerator;
uniqueness of the unchanged-kernel stationary average; and both complete
continuing writer laws, with the whole changed II gain, all III kinds/rates,
full I pool/focus, D4 and genuine activity floor. Finite expected increments
retain their innovation mean. The native bindings compute the actual joint
record laws and actual primary-return marks, conditional reads, strict-past actual-act returns, compatible
IV/V records, original stopped loading rows and floor-only push from E/E'.
No finite-history reduction, permanent initial-model kernel parameter,
frozen writer, successful-event premise, restart oracle or new invariant
existence assumption is used. The bounded score extension equals the linear
score on the printed bounded actual returns and modifies no physical input. -/
@[clause "19.17" 3]
theorem result_19_17_3_L680 (floor : FloorOnly E) (floor' : FloorOnly E')
    (pending : Ω → Pending) (history : Ω → History)
    (pending' : Ω' → Pending') (history' : Ω' → History')
    (hp : Measurable pending) (hh : Measurable history)
    (hp' : Measurable pending') (hh' : Measurable history') :
    PerformanceLaw (X := X) E E' floor floor' ∧
    (∀ p : Protocol (Ω := Ω) (A := A) (N := N) (n := n)
        (V := V) (Λ := Λ) (X := X),
      ∀ S : PrimaryReturn A N n V Λ,
      Measurable (fun ω ↦ S.raw E (actualRecord E p ω)) →
      NativeBinding E pending history p.entry p.exit (fun ω ↦ S.raw E (actualRecord E p ω))
        p.entryBefore p.deadlineClosed) ∧
    (∀ p : Protocol (Ω := Ω') (A := A) (N := N) (n := n)
        (V := V) (Λ := Λ) (X := X),
      ∀ S : PrimaryReturn A N n V Λ,
      Measurable (fun ω ↦ S.raw E' (actualRecord E' p ω)) →
      NativeBinding E' pending' history' p.entry p.exit (fun ω ↦ S.raw E' (actualRecord E' p ω))
        p.entryBefore p.deadlineClosed) := by
  exact ⟨performance_law E E' floor floor',
    fun p S hs ↦ native_binding E pending history p.entry p.exit
      (fun ω ↦ S.raw E (actualRecord E p ω)) p.entryBefore p.deadlineClosed floor hp hh
      p.entry_measurable p.exit_measurable hs,
    fun p S hs ↦ native_binding E' pending' history' p.entry p.exit
      (fun ω ↦ S.raw E' (actualRecord E' p ω)) p.entryBefore p.deadlineClosed floor' hp' hh'
      p.entry_measurable p.exit_measurable hs⟩

end
end MindFormal.A678NativeRoles

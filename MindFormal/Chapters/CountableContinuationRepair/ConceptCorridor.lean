import MindFormal.Run.CountableContinuationRepair.Margins
import MindFormal.Run.GivenCompleteHistory.Read
import MindTag
set_option linter.style.header false
set_option linter.style.longLine false

namespace MindFormal.CountableContinuationRepair
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld ItoFiltration
open scoped NNReal BigOperators

/-- 10.10.9 (CC1.9), L567. P: every supplied complete admitted history on
its original probability space and countable (possibly infinite) Brownian
source set, each member, finite horizon and verified complete noiseless
reference. H: CorridorControl is exactly the priced entering/input enclosure,
local bounds on the full assembled I/II/III/D4 writer and original loading
rows, integrated input/native-mode discrepancy, entering error and strict
artificial-box clearance. Both paths use their actual normal pushes on the
same optional product domain. No successful tube or record is a premise.
C: a derived measurable event with failure min(1, ε + Σ rowPrice) excludes
first exit and gives the full max-norm/coordinate corridor
2(d0+max b+Δ)exp(2LH), including both continuing writers. On this SAME event
all arrival, nonarrival, first-label, joint-holding and shifted-level bracket
margins hold. The actual carried clocks, focus mode and causal returned input
retain their literal original sample/time identities. Setting d0=0 gives
CC1.9's printed constant. ReadBounds/Tube.native_mark also transfer qualified
focus or answer races, with every rival and actual carried release retained.
Full P/H/C and boundary reading: Chapters/CountableContinuationRepair/L567.md.
Supplied steps: none. -/
@[clause "10.10" 9]
theorem result_10_10_9_L567
    {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A] [Countable J]
    {N n : A → ℕ} {V Λ : A → Type*} [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
    {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
    (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)
    (a : A) (H : ℝ≥0) (C : CorridorControl E a H) :
    (∃ good : Set Ω, MeasurableSet good ∧ good ⊆ C.enclosure ∧
      1 - C.failure ≤ μ.real good ∧
      ∀ ω ∈ good, C.Tube ω ∧ ∀ α, C.Protected ω α) ∧
    (∀ ω (t : ℝ≥0), t ≤ H → E.observed.rawMode t ω a =
      residualPulse (E.observed.pulseRemaining a ω) ((E.observed.member a).pause true)
        (E.observed.records H ω a true).val t) ∧
    (∀ ω t, E.observed.input t ω = E.receipts.emit t
      (fun b ↦ actionPast t (E.observed.records ⌈t⌉₊ ω b false).val) ω) ∧
    (∀ ω (S : ℝ≥0), S ≤ H → E.observed.records S ω a =
      cutClocks S (E.observed.records H ω a)) ∧
    (type_of% (@CorridorControl.Tube.native_mark)) ∧
    (type_of% (@CorridorControl.Tube.native_defers)) ∧
    (type_of% (@CorridorControl.Tube.native_absent)) := by
  obtain ⟨good, hm, he, hp, hg⟩ := C.certificate
  exact ⟨⟨good, hm, he, hp, fun ω hω ↦ ⟨hg ω hω, (hg ω hω).protected⟩⟩,
    fun ω t ht ↦ GivenCompleteHistory.focus_identity E.observed a ω ht,
    fun ω t ↦ E.receipts.actual t ω,
    fun ω _ hS ↦ E.records_restrict hS ω a,
    @CorridorControl.Tube.native_mark, @CorridorControl.Tube.native_defers,
    @CorridorControl.Tube.native_absent⟩

end
end MindFormal.CountableContinuationRepair

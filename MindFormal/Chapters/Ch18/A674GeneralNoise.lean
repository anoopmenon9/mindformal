import MindFormal.Run.A674GeneralNoise.Contract
import MindFormal.Run.A674GeneralNoise.Comparison
import MindTag

set_option linter.style.header false

namespace MindFormal.A674GeneralNoise
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld
open scoped NNReal

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A] [Nonempty A] [Finite J]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  {Pending WorldHistory Mark : Type*}
  [MeasurableSpace Pending] [MeasurableSpace WorldHistory]
  [MeasurableSpace Mark] [StandardBorelSpace Mark] [Nonempty Mark]

/-- 23.7.27, AS2.7, ORDER L675: native earlier recognition in a finite group.
P: `E false` and `E true` are the supplied coupled and isolated complete
native continuations, each with its original state-dependent predictable
loading on the same finite Brownian ground. Every mind keeps its own bar,
pool, learned signed W and vector values, traces, gain, IV/V records and
causal returns. `required` contains the queried cue and complete meaning
carriers; `Role.recognized` tests cue and meaning simultaneously within each
mind. Empty meaning sets have margin bottom and never satisfy that read.
H: the same entering minds/preparation/clocks/pulses, the declared private
world with partner channels removed, activity's zero floor without other
boundaries, and AS1.10's joint target/loading/preparation enclosure. Semantic
calibration is the declared instrument, valid on the interval for fixed
reads or evaluated at each changed correspondence; its excluded cases are
included in that same enclosure failure (or retained as reference branches).
For validity retained only on a branch, take `calibration=univ`: the
measurable success subevent is explicitly contained in that original branch.
All pending deliveries and causal history are retained in entering
conditioning. Measurable marks and endpoints specify an arbitrary encounter.
C: the general binding is constructed for both native continuations,
including their actual strict-past input identities and complete conditional
encounter laws. A single measurable event of mass at least 1-Q_H certifies
all required original activity rows. For every role and deadline t<=H,
nonnegative lower coupled margins and strictly negative isolated upper
margins on [0,t] give t_all<=t<t_solo. `everyone=false` replaces the minimum
by the maximum and yields t_any<=t<t_solo. Fixed-carrier first times are
measurable; continuity justifies strict separation. Changed correspondences
may depend on time and the realized history: their conclusion explicitly
requires t<t_solo, never attainment of an arbitrary infimum. Random branches
retain measurable calibrated success subevents of mass at least their own
probability minus the same Q_H. Deterministic tests give at least 1-Q_H.
The construction assumes no successful event, independent product law,
universal solver or finite program. It asserts neither understanding nor
automatic group benefit, and transfers no CO5 numeric calibration. The
separate complete-history restart obligation remains open; no state-only
Markov assertion is made. Claim hash rechecked unchanged before tagging:
5053068e19d5a446efe82d33e982c41f8d96fdaaebd6c2addf3e96e92f7c35a9. -/
@[clause "23.7" 27]
theorem result_23_7_27_L675
    (E : Pair (A := A) (N := N) (n := n) (V := V) (Λ := Λ) (hB := hB))
    (P : Preparation E) (floor : ∀ side, FloorOnly (E side))
    (privateWorld : ℝ≥0 → (a : A) → FiniteActionHistory (Fin (N a)) → Ω → (Fin (N a) → ℝ))
    (hprivate : ∀ t past ω a,
      (E true).receipts.emit t past ω a = privateWorld t a (past a) ω)
    (pending : Ω → Pending) (history : Ω → WorldHistory)
    (hp : Measurable pending) (hh : Measurable history)
    (entry : Ω → ℝ≥0) (exit : Ω → WithTop ℝ≥0) (marks : Ω → Mark)
    (ha : Measurable entry) (hb : Measurable exit) (hm : Measurable marks)
    (entryBefore deadlineClosed : Bool)
    (required : (a : A) → Finset (Fin (N a))) (H : ℝ≥0) (hH : 0 < H)
    (D : Bounds E required H) (calibration : Set Ω) (hcalibration : D.enclosure ⊆ calibration) :
    (∀ side, NativeBinding (E side) pending history entry exit marks entryBefore deadlineClosed) ∧
    (E false).observed.member = (E true).observed.member ∧
    (∀ t T : ℝ≥0, t ≤ T → ∀ ω a,
      (E true).observed.input t ω a = privateWorld t a
        (actionPast t ((E true).observed.records T ω a false).val) ω) ∧
    ∃ good : Set Ω, MeasurableSet good ∧ good ⊆ D.enclosure ∧ good ⊆ calibration ∧
      1 - price D ≤ μ.real good ∧
      (∀ ω ∈ good, entering (E false) pending history ω =
        entering (E true) pending history ω) ∧
      (∀ ω ∈ good, ∀ side (t : ℝ≥0), t ≤ H → ∀ a i,
        lowerMargin D side ω t a i ≤ readMargin E required side t ω a i ∧
        readMargin E required side t ω a i ≤ upperMargin D side ω t a i) ∧
      (∀ everyone role cue meaning (t : ℝ≥0), t ≤ H →
        MeasurableSet (success E required everyone role cue meaning t) ∧
        (∀ ω ∈ good, isolatedAbsence D role cue meaning t ω →
          lowerTest D everyone role cue meaning t ω →
          ω ∈ success E required everyone role cue meaning t) ∧
        ((∀ ω ∈ good, isolatedAbsence D role cue meaning t ω ∧
            lowerTest D everyone role cue meaning t ω) →
          1 - price D ≤ μ.real (success E required everyone role cue meaning t)) ∧
        (∀ branch : Set Ω, MeasurableSet branch →
          (∀ ω ∈ branch, isolatedAbsence D role cue meaning t ω ∧
            lowerTest D everyone role cue meaning t ω) →
          ∃ measured : Set Ω, MeasurableSet measured ∧ measured ⊆ calibration ∧ measured ⊆ branch ∧
            measured ⊆ success E required everyone role cue meaning t ∧
            max 0 (μ.real branch - price D) ≤ μ.real measured)) ∧
      (∀ everyone role cue meaning (t : ℝ≥0), t ≤ H → ∀ branch : Set Ω,
        MeasurableSet branch →
        (∀ ω ∈ branch, lowerTest D everyone role (cue t ω) (meaning t ω) t ω ∧
          (t : WithTop ℝ≥0) < changingFirst (E := E) true false role cue meaning ω) →
        ∃ measured : Set Ω, MeasurableSet measured ∧ measured ⊆ calibration ∧ measured ⊆ branch ∧
          measured ⊆ changingSuccess (E := E) everyone role cue meaning t ∧
          max 0 (μ.real branch - price D) ≤ μ.real measured) := by
  exact ⟨fun side ↦ native_binding (E side) pending history entry exit marks
    entryBefore deadlineClosed (floor side) hp hh ha hb hm, P.members,
    isolated_receipts E privateWorld hprivate,
    comparison_certificate D hH P pending history calibration hcalibration⟩

end
end MindFormal.A674GeneralNoise

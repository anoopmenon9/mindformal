import MindTag
import MindFormal.Tools.A876HistoryRepair.InstrumentRecovery
import MindFormal.Example.A876HistoryRepair.RealizedPair

set_option linter.style.header false

namespace MindFormal.A876HistoryRepair
noncomputable section
open Set MeasureTheory

/-- 11.2.1: on the declared controlled experiment family, a search quantity
factors through the complete record-distribution profile exactly when it is
constant on its fibers. For any explicitly declared instrument measurable
space, measurable recovery additionally requires, and follows from, the
quantity-specific measurable images of its measurable value levels. Thus on
the Claim's measurably recoverable quantities the same fiber criterion is
exact; bare quotient factorization asserts no measurable implementation.
Only this quantity's level sets are tested, never all instrument subsets.
Passive verdicts and controlled intervention profiles remain distinct. -/
@[clause "11.2" 1]
theorem result_11_2_1_L878 {P M R V : Type*}
    [MeasurableSpace R] [MeasurableSpace V]
    (law : P → M → Measure R) (allowed : Set P) (quantity : M → V)
    (instrument : MeasurableSpace (Set.range (controlledProfile law allowed))) :
    letI := instrument
    ((∃ recover : Set.range (controlledProfile law allowed) → V,
        ∀ m, recover (controlledObservation law allowed m) = quantity m) ↔
      ∀ m m', (∀ p ∈ allowed, law p m = law p m') → quantity m = quantity m') ∧
    ((∃ recover : Set.range (controlledProfile law allowed) → V,
        Measurable recover ∧
        ∀ m, recover (controlledObservation law allowed m) = quantity m) ↔
      (∀ m m', (∀ p ∈ allowed, law p m = law p m') → quantity m = quantity m') ∧
        MeasurableLevels (controlledObservation law allowed) quantity) := by
  let _ := instrument
  have hc : FiberConstant (controlledObservation law allowed) quantity ↔
      ∀ m m', (∀ p ∈ allowed, law p m = law p m') → quantity m = quantity m' := by
    simp only [FiberConstant, controlledObservation_eq_iff]
  exact ⟨(factorization_iff _ (controlledObservation_surjective law allowed) quantity).trans hc,
    (measurable_factorization_iff _ (controlledObservation_surjective law allowed) quantity).trans
      (and_congr hc Iff.rfl)⟩

/-- 02.1.3, entire record/clock and non-Markov-possibility clause.
For any actual native physical run R, focus events select aware labels,
actions select the declared output mask, focus pulses are binary and
half-open, initial releases are zero and each subsequent release is its
own previous event plus its pause. On any completed three-source Brownian
ground, the admitted two-content construction supplies actual matching
full W,x,v,r at time 1, different calculated IV/V event/release histories
and unequal actual conditional continuation distributions, separated by a
specified measurable fresh future action-record read. Its mixed initial
world preparation has two positive-mass cases and no measurable kernel
through physical state, while its complete native history is sufficient.
The protocol fixes the initial physical state, two sensed ports, primary
delivery, causal strict-past action return and continued observations;
preparation is initial world memory, with no internal coordinate reset.
Original Brownian noise and all II/III/D4 equations remain live. Neither
a successful history nor conditional-law separation is a hypothesis. -/
@[clause "02.1" 3]
theorem result_02_1_3_L878 {Ω : Type*} [MeasurableSpace Ω]
    {N n : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ]
    (R : PhysicalGlobalData N n T Λ)
    (G : EquationGround Ω (Fin 3)) (hG : CompletedEquationGround G) :
    NativeRecordRules R ∧ RealizedHistorySeparation G hG :=
  ⟨native_record_rules R,realized_history_separation G hG⟩

/-- 03.1.8, entire history/physical Markov distinction. For any admitted
constant-additive source-program group E, a sufficient measurable history
contains absolute time, declared starts, full physical state, both timed
records, their decoded own pulses/releases, world memory and stopped
original/private innovation information. Its constructed Markov kernel
gives the actual conditional continuation at every finite stopping time,
for every measurable integrable read; no restart identification is assumed.
The same realized native two-content possibility as 02.1.3 has equal full
physical states and unequal actual conditional future record distributions,
including positive-probability nonfactorization within one experiment.
Its declared starts, initial world preparation, sensed input ports,
causal action return and continued future read introduce no undeclared
internal instrument. General causal worlds are not asserted to be Markov
in physical state; the sufficient-history assertion keeps E's actual
constant-additive source-program hypotheses. -/
@[clause "03.1" 8]
theorem result_03_1_8_L878 {Ω A : Type*} [MeasurableSpace Ω]
    [Fintype A] [Nonempty A] {N n : A → ℕ} {T Λ : A → Type*}
    [∀ a, Fintype (T a)] [∀ a, Fintype (Λ a)] {J : Type*} [Fintype J]
    (E : AdmittedGroup Ω A N n T Λ J)
    (G : EquationGround Ω (Fin 3)) (hG : CompletedEquationGround G) :
    FullHistorySufficient E ∧ RealizedHistorySeparation G hG :=
  ⟨full_history_sufficient E,realized_history_separation G hG⟩

end
end MindFormal.A876HistoryRepair

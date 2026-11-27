import MindFormal.Example.A678PracticeCounters.Witness
import MindTag

set_option linter.style.header false

/-! LI2's three existential countercases on complete continuing native runs.
These are explicitly constant-loading, finite Brownian examples, not a
uniform assertion about all noise or causal worlds. The activity floor is
retained; the relation and value coordinates have no physical boundaries. -/
namespace MindFormal.A678PracticeCounters
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld ItoFiltration
open scoped NNReal

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ} [ℱ.IsRightContinuous]
  {B : Unit → ℝ≥0 → Ω → ℝ} (hB : BrownianFiltration μ ℱ B)

/-- P: 12.34.5, LI2 paragraphs 1 and 4: opposing value can reverse practice
improvement. This is an existential constant-loading corner on the mind's
own strictly positive noise, with every II writer, III kind/horizon, D4,
gain, full pool, focus, IV/V clock and actual-act return retained.
H: a probability ground with its Brownian filtration, right continuity and
null-set completion at zero, the ordinary ground for constructing the run.
No continuation, successful event, winner, hold or calibration is supplied.
C: primitive mode 0 constructs a full native continuation and a joint event
of probability at least 1-10^-6. Outcome contains its complete practice
prefix (correct acts at 0 and 1), strictly acquired useful relation/support,
and increasing opposing value. The control first test act after onset 1/2
is correct at relative time 1/2; after onset 3/2 the actual V search times
out through 5/2. All rivals and releases are proved. The binding conditions
on the entire actual past path, input and both clock histories; it is not
a state-only reduction. Learning continues during both tests. -/
@[clause "12.34" 5]
theorem result_12_34_5_L681
    (hnull : ∀ s : Set Ω, μ s = 0 → MeasurableSet[ℱ 0] s) :
    ∃ (r : Native 0 hB) (L : r.Regulator) (good : Set Ω),
      MeasurableSet good ∧ 1 - 1 / 1000000 ≤ μ.real good ∧
      (∀ q : ℝ≥0, A674GeneralNoise.NativeBinding (complete L) (fun _ : Ω ↦ ())
        (history L q) (fun _ ↦ q) (fun _ ↦ ((5 / 2 : ℝ≥0) : WithTop ℝ≥0))
        (fun _ ↦ ()) true true) ∧
      ∀ ω ∈ good, Outcome L ω := exists_counter 0 hnull

/-- P: 12.34.6, LI2 paragraphs 1 and 4: competing support can reverse
practice improvement. This is an existential constant-loading corner on
the original positive noise. The complete transformed rival input and the
common normalization pool include every content and both full II writers;
III, D4, gain, focus, pulses, clocks and actual-act returns remain native.
H: the stated probability/Brownian ground, right continuity and null-set
completion. Neither a favorable preparation/read enclosure nor a successful
event, frozen writer, desired history or winner is assumed.
C: primitive mode 1 constructs the complete run and a joint event of
probability at least 1-10^-6, covering all practice and both tests. Outcome
includes actual correct practice acts at 0 and 1, strictly increasing useful
relation/support AND competing full transformed input. The control's first
test act is label 0 at relative time 1/2, whereas the later first test act
is wrong label 1 at relative time 1/2, with a strict winning-score margin.
The same preparation and full continuing history supply both reads, and
A674 binds the complete causal history without a memory reduction. -/
@[clause "12.34" 6]
theorem result_12_34_6_L681
    (hnull : ∀ s : Set Ω, μ s = 0 → MeasurableSet[ℱ 0] s) :
    ∃ (r : Native 1 hB) (L : r.Regulator) (good : Set Ω),
      MeasurableSet good ∧ 1 - 1 / 1000000 ≤ μ.real good ∧
      (∀ q : ℝ≥0, A674GeneralNoise.NativeBinding (complete L) (fun _ : Ω ↦ ())
        (history L q) (fun _ ↦ q) (fun _ ↦ ((5 / 2 : ℝ≥0) : WithTop ℝ≥0))
        (fun _ ↦ ()) true true) ∧
      ∀ ω ∈ good, Outcome L ω := exists_counter 1 hnull

/-- P: 12.34.7, LI2 paragraphs 1 and 4: an actual V release limit can
flatten improvement despite acquired useful support. This is an existential
constant-loading corner with positive original noise and all native writers,
III/D4, full pool, gain, focus, pulse/clock and strict-past return coupling.
H: the probability/Brownian ground, right continuity and null-set completion;
no release schedule, selected record, successful event or held query is data.
C: primitive mode 2 constructs the continuing full native run and an event
of probability at least 1-10^-6. Outcome contains correct practice acts at
0 and 1 and a strict increase in both the useful relation and its activity
support between onsets 1/2 and 3/2. V's actual next releases are 1 and 2,
each EXACTLY 1/2 after its onset, and both actual first test records have
the same correct label 0 and relative time 1/2. These identities follow
from native recursion, not an approximate timing bound. A674 binds the
entire actual entering causal history, including input and both clocks. -/
@[clause "12.34" 7]
theorem result_12_34_7_L681
    (hnull : ∀ s : Set Ω, μ s = 0 → MeasurableSet[ℱ 0] s) :
    ∃ (r : Native 2 hB) (L : r.Regulator) (good : Set Ω),
      MeasurableSet good ∧ 1 - 1 / 1000000 ≤ μ.real good ∧
      (∀ q : ℝ≥0, A674GeneralNoise.NativeBinding (complete L) (fun _ : Ω ↦ ())
        (history L q) (fun _ ↦ q) (fun _ ↦ ((5 / 2 : ℝ≥0) : WithTop ℝ≥0))
        (fun _ ↦ ()) true true) ∧
      ∀ ω ∈ good, Outcome L ω := exists_counter 2 hnull

end
end MindFormal.A678PracticeCounters

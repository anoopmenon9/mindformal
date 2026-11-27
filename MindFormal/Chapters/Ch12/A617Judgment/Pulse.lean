import MindFormal.Example.A617Judgment.EpisodePulseClosedOrder
import MindTag
set_option linter.style.header false

namespace MindFormal.A617Judgment
noncomputable section
open Set MeasureTheory Matrix Episodes EpisodeFamily
open scoped BigOperators NNReal
attribute [local instance] Classical.decEq Classical.propDecidable
variable {Ω E Hport : Type*} [MeasurableSpace Ω] [Fintype E] [Fintype Hport]
    [Nonempty E] [Nonempty Hport] {N : ℕ} [NeZero N]

/-- 15.9.42; L620. P: complete original Brownian ground, NC1 native
family and physical acquisition/blank/equal-replacement-pulse calendar.
H: the primitive finite N3/U3 numerical certificate and nonnegative full
learned comparison, with its strict contraction and activity caps. C: on
the constructed measurable native event, both endpoints equal U2's
threshold-aware logarithmic comparison within the complete U3 allowance;
the update pays both endpoint errors. The active interval is calculated by
one linear root and clipping, including positive, negative and zero slope
and an empty interval. Every learned column and every pool member is
included. The retained first-block activity has exactly its exponential
factor. Both matched orders share an intersection event at the sum of
their failure prices, giving U4's closed contrast and its strict-margin
sign. Under the separately declared balanced hierarchy, the very same
event gives the old/new coefficients from their convolutions, the complete
U6 threshold/pool/background/association/recurrence/native error, and the
n-coordinate normalization-deficit bill. Full N3 history, native activity
caps, original positive innovations and both continuing writers are
retained. The fixed A3 unit is declared before the query and is never an
observed-total normalization. There is no read, learned matrix, successful
event, stopped physical writer or mean-reference identity premise. -/
@[clause "15.9" 42]
theorem result_15_9_42_L620
    (B : EquationGround Ω (Coord N)) (hB : CompletedEquationGround B)
    (R : Table E Hport) (label : E ⊕ Hport ≃ Fin N)
    (q : ℝ≥0) (hq : 0 < (q : ℝ))
    (hcap : ∀ i, -(q : ℝ) ≤ (presentationGenerator R label).Q i i)
    (clock : ClockRealization B q ((presentationGenerator R label).markLaw q hq hcap))
    (C : TrainingRead (presentationGenerator R label) (presentationOccupancy R label))
    (hG : ∀ i j, 0 ≤ C.G i j) (Hpulse : ℝ≥0) (hH : C.J.H = Hpulse + Hpulse)
    {K : ℕ} (hTK : (C.T : ℝ) < K) (initial : Fin N) (a b : E) :
    NativeClosedPulseBattery B hB R label q hq hcap clock C Hpulse hTK initial a b :=
  native_closed_pulse_battery B hB R label q hq hcap clock C hG Hpulse hH hTK initial a b

end
end MindFormal.A617Judgment

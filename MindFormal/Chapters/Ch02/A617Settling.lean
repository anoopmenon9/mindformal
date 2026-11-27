import MindFormal.Example.A617Settling.SecondMoments
import MindFormal.Example.A617Settling.Continuing
import MindFormal.Example.A617Settling.Invariant
import MindFormal.Example.A617Settling.EmpiricalReads
import MindTag
set_option linter.style.header false

namespace MindFormal.A617Settling
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped NNReal
variable {A : Type} [Fintype A] [Nonempty A]
variable {Ω : Type*} [MeasurableSpace Ω]

/-- 19.49.1; ORDER L623; source Claim/Boundary, ST6--ST12.
P: the complete one-content, two-value settling mind,
every positive original noise size and its independent
Brownian ground with F0 completion. H: exactly those
displayed ground conditions; no invariant law, Feller
property, tightness or damping event is supplied. C: a
probability on the FULL sufficient state is invariant at
every nonnegative native time. This state retains signed
unbounded relations and both value banks, the D4 trace,
the stream bit, unfinished pulse and both IV/V release
remainders. The singleton is the same responsive ST7
construction as a finite group. ST8--ST11 give tight
native orbits. Continuity at native gates and releases
yields the exponential resolvent's Feller property.
Tight resolvent averages construct a fixed probability;
the exponential renewal identity proves invariance for
every native time, including the immediate-event
convention at time zero. Exponential observation is only
an analysis instrument and changes no input or physical
state. Learning remains uncapped; only activity is
reflected at zero. The escape arm is not assumed. No
uniqueness, attraction or pathwise settling is asserted. -/
@[clause "19.49" 1]
theorem result_19_49_1_L623 (ε : ℝ) (hε : 0 < ε)
    (G : EquationGround Ω (Unit × UnconfinedLearning.Coord))
    (complete : CompletedEquationGround G) :
    ∃ π : ProbabilityMeasure (A595Continuing.GroupState Unit),
      FullStateInvariant ε hε G complete π :=
  exists_fullState_invariant ε hε G complete

/-- 19.49.2; ORDER L623; source Claim/Boundary, ST6--ST12.
P: EVERY finite nonempty act-responsive ST7 population,
every positive original noise size, its independent
Brownian ground and F0 completion. H: precisely those
displayed conditions; no stationary, recurrence,
tightness, continuity or mean-zero writer premise. C: an
invariant probability on the entire population's full
sufficient state, invariant at EVERY native time. Each
member has both separately learned values, the signed
relation, D4 trace and zero-reflected activity; the
state also retains all bits, unfinished IV pulses and
both IV/V release remainders. Every sender changes every
receiver's strict-past input. The installed original
native solution and conditional restart supply the
transition semigroup. ST8--ST11 provide tightness;
native gate/release regularity gives resolvent Feller
continuity. Tight averages construct the fixed law; the
exponential renewal argument proves full-time
invariance. Coincident commuting resets and toggles and
immediate events remain included. No physical cap,
frozen gain, deleted writer, extra noise or learning
reset is used. This asserts existence, without unique
ergodicity, attraction or pathwise convergence. -/
@[clause "19.49" 2]
theorem result_19_49_2_L623 (ε : ℝ) (hε : 0 < ε)
    (G : EquationGround Ω (A × UnconfinedLearning.Coord)) (complete : CompletedEquationGround G) :
    ∃ π : ProbabilityMeasure (A595Continuing.GroupState A),
      FullStateInvariant ε hε G complete π :=
  exists_fullState_invariant ε hε G complete

/-- 19.49.3; ORDER L623; source 19.49 Claim/Boundary, ST6--
ST11. P: any finite nonempty population, every positive
noise size epsilon, the original independent finite
Brownian ground G and its F0 completion, and EVERY fixed
finite full preparation s. H: exactly these displayed
noise and preparation conditions; no moment, excitation,
contraction, stationary law, Feller property or desired
event is supplied. C: one finite constant uniformly
bounds every activity, D4 trace, signed relation and
both separately learned values' second moments, for all
nonnegative times and every member. MemLp records actual
integrability. `Residual.native` is the physical
projection of the installed settling `groupProgram` from
that entire s, identified on every closed horizon by
`residual_path_eq`; its driver is the original epsilon
Brownian source. The state includes all physical arrays,
stream bits, unfinished IV pulse and BOTH IV/V release
remainders. ST8's actual finite-variation factor cancels
the trace derivative; its inverse is bounded. ST9
retains both II writers and the endogenous gain. The
same original activity block supplies a positive damping
dose and its conditional contraction. The ST11 block
integration by parts bounds the actual adapted
innovations; no future exponential is called an adapted
Ito integrand. Every gate, strict-past act return and D4
equation remains live, and only activity is reflected at
zero. No cap, clipping, value/link reset, supplied step
or escape-arm assumption is used. This is a uniform
moment conclusion, not pathwise convergence or
attraction to an invariant probability. -/
@[clause "19.49" 3]
theorem result_19_49_3_L623 (ε : ℝ) (hε : 0 < ε)
    (G : EquationGround Ω (A × UnconfinedLearning.Coord)) (complete : CompletedEquationGround G)
    (s : A595Continuing.GroupState A) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (a : A) (j : UnconfinedLearning.Coord) (t : ℝ≥0),
      MemLp (fun ω ↦ (Residual.native ε hε G complete s a ω).state t j) 2 G.μ ∧
      (∫ ω, (Residual.native ε hε G complete s a ω).state t j ^ 2 ∂G.μ) ≤ C :=
  Residual.native_population_second_moments ε hε G complete s

/-- 19.49.4; ORDER L623; source ST6--ST7 and section 6. P:
every finite nonempty population, every epsilon > 0, the
original independent Brownian ground and its F0
completion, and every fixed finite full preparation. H:
precisely these displayed conditions. No recurrence,
gain variation, selected event, invariant probability or
regular gate is supplied. C: simultaneously for every
member, almost surely, the ACTUAL surprise gain differs
from its initial value arbitrarily soon, and BOTH native
IV and V have events beyond every finite deadline. Every
native act changes the sender's strict-past received
input by at least one half throughout the next own
refractory interval; coincident other acts are retained.
Each sender's toggle changes EVERY receiver's ST7 read,
with its exact positive weight; simultaneous toggles
commute. The recurrence uses actual search slots,
including winners, times and absence. The gain proof
keeps both value banks and the D4 trace derivative,
proves its forecast coefficient nonzero arbitrarily
soon, and uses null gain levels under an equivalent
bounded localized Brownian change of measure. No cap,
frozen gain, deleted writer, reset learning coordinate,
replacement act or supplied desired event enters this
statement. Initial pulses and both releases remain in
the full preparation. This establishes actual continued
learning; no pathwise settling is claimed. -/
@[clause "19.49" 4]
theorem result_19_49_4_L623 (ε : ℝ) (hε : 0 < ε)
    (G : EquationGround Ω (A × UnconfinedLearning.Coord)) (complete : CompletedEquationGround G)
    (s : A595Continuing.GroupState A) : Residual.Continues ε hε G complete s :=
  Residual.native_continues ε hε G complete s

/-- 19.49.5; ORDER L623; source ST12 and section 6. P: every
finite nonempty responsive ST7 population, every
positive original noise size, the independent Brownian
ground and its F0 completion. H: exactly these
conditions; no invariant probability, component,
ergodicity, recurrence or empirical limit is supplied.
C: a CONSTRUCTED ergodic stationary native path law. The
full-state invariant law first gives the actual
stationary native process. Disintegration over bounded
empirical determining tests constructs its ergodic unit-
shift components. Averaging each over one unit of phase
produces a decomposition of that same stationary law
into components invariant under EVERY real time. The
flow's zero-one law includes sets invariant modulo null
sets. Bounded state observables and ALL bounded
measurable reads of complete native windows converge in
continuous-time empirical average at EVERY real horizon
tending to infinity. This includes finite marked-window
frequencies and integrable IV/V counts, bounded by their
actual native refractory times. The records retain
entering and exiting full state, all members' timed IV/V
histories and their marks. Gain still changes
arbitrarily soon and both clocks have native events
beyond every finite deadline on almost every component
path; every native act changes strict-past input.
Conditioning on the entering FULL state gives these
empirical conclusions almost surely for almost every
finite preparation under the chosen component. Its
conditional law is displayed explicitly. All learning
coordinates, D4, bits, unfinished pulses and releases
remain native and uncapped. No unique component, TV
convergence, attraction from every point or pathwise
settling is asserted. -/
@[clause "19.49" 5]
theorem result_19_49_5_L623 (ε : ℝ) (hε : 0 < ε)
    (G : EquationGround Ω (A × UnconfinedLearning.Coord)) (complete : CompletedEquationGround G) :
    ∃ ρ : ProbabilityMeasure (NativeSample A), NativeEmpiricalLaw ε hε G complete ρ :=
  exists_nativeEmpiricalLaw ε hε G complete

end
end MindFormal.A617Settling

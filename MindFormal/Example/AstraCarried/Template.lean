import MindFormal.Example.AstraCarried.CalendarPreparation
import MindFormal.Example.AstraCarried.CalendarComparison
import MindFormal.Tools.AstraCarried.SmoothCalendar
import MindFormal.Example.AstraCarried.AcquiredProbe
import MindFormal.Example.AstraCarried.NativeLaunch
import MindFormal.Example.AstraCarried.ShortAperture
import MindFormal.Example.AstraCarried.BatteryUnion
import MindFormal.Example.AstraCarried.PulseMargins
import MindFormal.Example.AstraCarried.ReferenceParameters

set_option linter.style.header false

/-! # Carried acquisition, reception and memory — independent F2 construction

Takes: finite content and value dimensions, positive primitive rational
rates, a positive original innovation amplitude, a completed independent
Brownian ground, and a causal constructed world. `experiment` constructs
the actual mind from a plain zero state. `Calendar.experiment` is its
action-independent, bounded measurable physical-input specialization.
The constructed source family fixes β=9/10, σ=17/1000 and g=1/10,
with positive constant gain and no primary delivery. The generic Run
handoff/read lemmas retain their finite-coordinate native scope.
Neither constructor accepts a learned bank, selected event, prescribed
native record, success probability, or solved history.

Provides: all signed W/v coordinates with their original positive noises,
activity reflected only at zero, D4, both II writers, the native IV/V
records and the measurable `carried` state at every cut. `coordinate_handoff`
retains the actual innovation increments and Kx, while `carried` retains
the residual pulse and both release clocks. `received_calendar` identifies
the received physical input on the actual run; `setting_same_run` identifies
the full CT1 coupling, including both native record streams.

Acquisition interface: `native_calendar_from_plain` takes a finite
Lipschitz activity display starting at zero, primitive nonnegative bounds,
constant physical drives on the preparation prefix, and an activity/guard
clearance. It constructs the complete full-II bank and D4 trace from zero,
finite-energy activity-only controls, and CT1's strictly positive product
price. The original W/v innovations remain in that product. Later physical
inputs may vary on the same calendar. `smoothCalendar` constructs such a
display from finite primitive jumps; C3's switching and carried-trace bills
and `calendar_step_defect` quantify its comparison to block calculations.
The preparation subfamily has one value coordinate; the carried experiment
and handoff interface retain arbitrary positive finite value dimension.

The assembled `acquired_probe` interface takes primitive finite block
levels/durations, a physical probe calendar, a finite horizon, and positive
error/confidence budgets. It chooses positive rational gain and positive
original noise, derives the acquired bank by `blockBank` from zero, carries
the trace, proves a positive entrance price, and gives conditional
full-window confidence at least `1-ε`. `native_launch` constructs a finite
physical pulse with the fixed feature count, level and duration, uniformly
over the declared bank bound and every carried trace. `short_target_aperture`
derives a moving-feature read interval from strict full-pool margins.

`acquired_battery` shares one positive gain, noise amplitude and entrance
precision over any finite collection of primitive programs and calendars.
Its deterministic `BlockProgram.trace` is chosen before the later probe and
Brownian ground. `calendar_prefix_state` and `delayed_entrance_eq` identify
alternative probes' complete earlier states and their common paid entrance.
`native_battery_of_margins` transfers arrival, whole-window rejection and
joint retention. `native_battery_joint` charges the finite union of the
fixed probe/return battery on that same entrance, with arbitrary dependence.
`pulse_read_close` inserts the actual finite physical cue pulse, deriving
its clearance uniformly before the finite acquired bank is chosen.

Consumer use: choose the source's fixed physical feature map and calendar,
construct its finite display, instantiate the preparation theorem, and prove
the full-bank and native continuation margins for the requested read. The
preparation price is separate from conditional probe confidence. The
installed original-driver excursion bound below applies after the cut to
events known at that cut. A comparison matrix or a positive preparation
price alone is not an acquired arrival/return witness.
-/

namespace MindFormal.AstraCarried
noncomputable section
open Set MeasureTheory
open scoped NNReal
variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ}

/-- The finite original-source bill applies conditionally after a carried
cut. There is no division by the tiny preparation price in this bound. -/
theorem conditional_probe_noise (C : Calendar N) (hn : 1 ≤ n) (P : Parameters)
    {e : ℝ} (he : 0 < e) (G : EquationGround Ω (Sources N n))
    (hG : CompletedEquationGround G) (H : ℝ≥0)
    {D : Type*} [Fintype D]
    (rows : D → CoordinateIndex (Fin N) n Unit Unit) (b : D → ℝ)
    (hb : ∀ d, 0 < b d) {τ : Ω → ℝ≥0}
    (hτ : IsStoppingTime G.filtration (fun ω ↦ (τ ω : WithTop ℝ≥0)))
    (h : ℝ≥0) (hh : 0 < h) (hH : ∀ᵐ ω ∂G.μ, τ ω + h ≤ H)
    {A : Set Ω} (hA : MeasurableSet[hτ.measurableSpace] A) :
    let E := C.experiment hn P e he G hG H
    G.μ.real (A ∩ E.ownExcursion rows b τ h) / G.μ.real A ≤
      ∑ d ∈ Finset.univ.filter (fun d ↦ (constantNoise N n hn P e).matrix (rows d) ≠ 0),
        2 * Real.exp (-(b d ^ 2 /
          (2 * loadNormSq ((constantNoise N n hn P e).matrix (rows d)) * h))) := by
  exact (C.experiment hn P e he G hG H).ownExcursion_conditional
    (constantNoise N n hn P e) rows b hb hτ h hh hH hA

end
end MindFormal.AstraCarried

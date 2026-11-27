import MindFormal.Example.A595Continuing.Events
set_option linter.style.header false

/-! F5 shared contract, ORDER L599 under A602.

TAKES: choose `Arm.settling` (ST6 identity response and bounded signed
value contribution to action) OR `Arm.escape` (ST13 copy-first response
and value-contrast action). Supply a positive constant noise size, the
original finite independent Brownian ground and its F0 completion.
`arms_distinct` proves these are different instances. A native preparation
has arbitrary finite physical arrays and bit(s). A residual input has
arbitrary current physical arrays, bit(s), unfinished IV pulse and BOTH
IV/V release remainders. Activity is reflected at zero; links and values
are signed and uncapped. D4 traces retain their equation and no noise.

PROVIDES: `mind`/`groupMind` and their proved admissions, the exact ST7
`homogeneousWorld`, and `family`/`groupFamily` on that original ground.
`program`/`groupProgram` construct native solutions and both timed records
from EVERY residual input; `native_solution`/`group_native_solution` prove
their equations and gates, and the transition-measurability/law theorems
give their joint measurable update and its source-pushforward kernel.
`record_at_cut` identifies the actual singleton records, and
`transition_at_cut`/`group_transition_at_cut` identify conditional laws at
finite original stopping cuts. The homogeneous world's `record_actual`
also applies to `groupWorld` with the displayed proved admission/loading.
`encounter_stopping`/`group_encounter_stopping` prove that actual IV/V
slots censored at finite deadlines are such cuts; `transition_at_encounter`
specializes the law without assuming the native event is a stopping time.
Only arrays, bits and residual clocks enter the state: histories are solver
outputs, never a growing stored state. Finite groups use disjoint source
blocks and the exact ST7 coupling; no general solver, Feller property or
invariant probability is an input.

USE: instantiate the desired arm in `program` or `groupProgram`; consume
its residual equations, native-record identification and original-noise
restart law. `Escape` derives ST14 and the complete 19.50.3 obstruction
from this contract. The remaining 19.49 consumers must derive ST8--ST12
estimates, actual-gate regularity, invariant existence and empirical laws;
those conclusions are neither supplied nor asserted by this constructor.
The ordinary activity regulator stays in the equations; the escape
projection cancels only the two unreflected value writers. Nothing here
substitutes an anticipating integral for a fresh-innovation calculation.
-/

namespace MindFormal.A595Continuing

/-- The common constructor offers two admitted, distinct alternatives for
each positive noise size; their response hypotheses are never conjoined. -/
theorem template_arms (ε : ℝ) (hε : 0 < ε) :
    InstanceAdmission (mind .settling ε) ∧ InstanceAdmission (mind .escape ε) ∧
      mind .settling ε ≠ mind .escape ε :=
  ⟨admission .settling ε hε, admission .escape ε hε, arms_distinct ε⟩

end MindFormal.A595Continuing

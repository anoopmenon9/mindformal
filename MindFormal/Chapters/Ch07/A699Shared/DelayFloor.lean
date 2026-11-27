import MindFormal.Run.A699Shared.NativeFloor
import MindTag
set_option linter.style.header false

namespace MindFormal.A699Shared
noncomputable section

/-- 12.20.9; L699 G16. P: a complete native delay/probe family, positive
awareness and duration, and a common positive constant sought-coordinate
activity-noise norm and activity rate. H: the actual original finite-source
loading has that norm; activity has its ordinary zero-only floor. No target
path, Gaussian innovation law, favorable event or successful read is supplied.
C: the actual recall probability at every delay is at least the strictly
positive zero-start, zero-target reflected passage probability. Thus it
cannot tend to zero, be an exact positive decaying exponential, or be a
finite positive exponential mixture without a zero-rate atom. The native
innovation is constructed from its original predictable rows; deterministic
brackets identify its Brownian law. All adapted loading directions, arbitrary
physical entering activities, full targets, II/III/D4 writers, world input,
pool and IV/V clocks remain. Different probe arms may have different complete
continuations. Pathwise order and Brownian shift laws give the same floor
without conditioning the innovation on a target path. Sol instantiates
`native_family_floor` with its actual protocol family; `native_delay_floor`
is the single-run specialization. No conclusion is asserted for merely
pointwise nonzero state-dependent norms. Supplied steps: none. -/
@[clause "12.20" 9]
theorem result_12_20_9_L699 :
    (type_of% (@exists_native_norm_activity)) ∧
    (type_of% (@native_delay_floor)) ∧
    (type_of% (@native_family_floor)) :=
  ⟨@exists_native_norm_activity, @native_delay_floor, @native_family_floor⟩

end
end MindFormal.A699Shared

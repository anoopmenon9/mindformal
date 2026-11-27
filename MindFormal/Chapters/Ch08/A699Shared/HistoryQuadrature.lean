import MindFormal.Run.A699Shared.HistoryQuadrature
import MindFormal.Tools.A699Shared.ChronologicalBudget
import MindTag
set_option linter.style.header false

namespace MindFormal.A699Shared
noncomputable section

/-- 13.14.2; L699 G20, H3--H4. P: the specified instance's complete
physical starting arrays, realized causal world with its fixed-history
bounds, native continuous IV/V reads, positive pauses, inherited unfinished
pulses and separate remaining releases. C: the unique complete reference
and its own native histories are constructed, including every I/II/III/D4
writer; its zero-only activity floor is inactive by nonnegative-target
invariance. No presence schedule or selected history is supplied. Bounded
Lipschitz extensions yield successive quadratures converging uniformly to
that same reference with the printed factorial error. Time inputs need
only be measurable; exact native hits retain release endpoints, ties and
grazing, and the finite clock counts prevent finite-time event accumulation.
On an identity scalar response axis the reference bank is its full
chronological matrix propagator applied to the initial bank plus its
ordinary delivery integral. The ordered series converges uniformly, is
identified with that propagator on every subinterval, and has tail at most
exp(A) A^(j+1)/(j+1)! for every stated integral-norm majorant A. Zero
duration and zero matrix mass are retained. This is the reference
construction, not an identification with the noisy mean; actual original
innovations use the separate adapted inverse-matrix transport, not a
future-kernel Ito integral. No cap on the actual activity, links or values
is introduced by the extension used to evaluate quadratures.
Supplied steps: none. Public consumers use HistoryQuadrature and
ChronologicalBudget on the same constructed path and history. -/
@[clause "13.14" 2]
theorem result_13_14_2_L699 :
    (type_of% (@history_reference_solution)) ∧
    (type_of% (@history_reference_quadrature)) ∧
    (type_of% (@history_reference_bank)) ∧
    (type_of% (@orderedSeries_converges)) ∧
    (type_of% (@chronological_segment)) ∧
    (type_of% (@chronological_tail_budget)) :=
  ⟨@history_reference_solution, @history_reference_quadrature, @history_reference_bank,
    @orderedSeries_converges, @chronological_segment, @chronological_tail_budget⟩

end
end MindFormal.A699Shared

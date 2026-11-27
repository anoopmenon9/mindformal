import MindFormal.Run.A699Shared.MeanJacobian
import MindTag
set_option linter.style.header false

namespace MindFormal.A699Shared
noncomputable section

/-- 12.24.3; L699 G17. P: the specified closed conditional average of the
complete Equation II writer, on its connected open learned-link domain,
and a fixed SPD metric. Hidden activity, traces, all values, gain, input,
attention and the conditional experience distribution remain inside the
average. C: a C¹ potential with b = -G grad V exists exactly when the
continuous metric-weighted one-form has zero integral on every closed
finite piecewise smooth curve. On the full simply connected open domain,
for the printed continuously differentiable average, this is exactly
Db G = G Dbᵀ everywhere. The proof constructs local primitives and a
covering of integration constants, then lifts the identity; there is no
convex/star-shaped restriction. Its full Jacobian includes derivatives
of both conditional forcing and conditional loss moments. Along the
closed average its derivative is -grad Vᵀ G grad V. The continuous period
test retains domains with holes and compatible nonsmooth branch averages.
This is geometry of the specified average, not an assertion that noisy
native links obey the mean ODE, that the average closes automatically,
or that a potential has a minimizer. The literal native writer identifies
the average, and all W/v coordinates are available to RC4 consumers via
`learnedIndex`; RC6 consumers choose `Sum.inl` for all W coordinates.
No new independence, moment-centering, clipping or source restriction is
used. Supplied steps: none. -/
@[clause "12.24" 3]
theorem result_12_24_3_L699 :
    (type_of% (@NativeAverage.metric_periods)) ∧
    (type_of% (@NativeAverage.metric_jacobian)) ∧
    (type_of% (@FixedMetric.potential_contDiff)) ∧
    (type_of% (@FixedMetric.potential_equation)) ∧
    (type_of% (@FixedMetric.potential_descent)) ∧
    (type_of% (@link_affine_identity)) ∧
    (type_of% (@mean_row_coordinate)) :=
  ⟨@NativeAverage.metric_periods, @NativeAverage.metric_jacobian,
    @FixedMetric.potential_contDiff, @FixedMetric.potential_equation,
    @FixedMetric.potential_descent, @link_affine_identity, @mean_row_coordinate⟩

end
end MindFormal.A699Shared

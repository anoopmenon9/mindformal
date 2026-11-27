import MindFormal.Run.A699Shared.NativeSmallBar
import MindTag
set_option linter.style.header false

namespace MindFormal.A699Shared
noncomputable section

/-- 03.14.6; L699 G03. P: the actual first native action of a finite
output family from rest, with empty entering action record and O=x.
H: the original output activity rows are independent, constant and all
have the same positive norm; the rate is positive and the activity floor
is zero only. The full native targets, other coordinates, input, focus,
pool and II/III/D4 writers continue. C: as the common positive activity bar
decreases to zero, each uncensored first native label has probability
1/(number of outputs). The theorem covers the printed at-least-two-output
case and also the single-output case. It derives absence of finite
first-hit ties, the equivalent reflected reference law, its finite
no-action mass and the uniform error price. The actual record is linked
to the compact race by native attainment and earliestness, then expanded
to the full horizon; no successful label, passage law, independence of
native activities or target-freezing condition is supplied. The family
may vary its other native data with the bar, so the fixed-mind family is
included. Sol uses `EqualOutputRace` for the printed primitive data and
`native_small_bar_first_labels` for its actual complete records.
Supplied steps: none. -/
@[clause "03.14" 6]
theorem result_03_14_6_L699 : type_of% (@native_small_bar_first_labels) :=
  @native_small_bar_first_labels

end
end MindFormal.A699Shared

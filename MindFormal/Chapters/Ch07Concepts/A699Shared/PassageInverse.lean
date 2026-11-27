import MindFormal.Run.A699Shared.HeldMargin
import MindFormal.Run.A699Shared.NativeHeldRace
import MindTag
set_option linter.style.header false

namespace MindFormal.A699Shared
noncomputable section

/-- 10.11.2; L699, G09. P: the printed reflected scalar held comparison,
on its original Brownian innovation, nonnegative entering activity strictly
below awareness, positive rate, constant positive noise norm and positive
deadline. C: its constructed closed-passage probability is continuous and
strictly increasing in target, with a unique inverse at precisely the
attained levels of the physical target interval [0,1-g). CC2.2 is the exact
open interval in the complete normalized margin; unattained endpoint levels
give the empty/full/one-sided alternatives. At fixed pool the input-margin
width is that pool times the inverse-target width. A clipped zero target
has the single F(0) value. NativeHeld identifies the actual held coordinate
on a complete native run, deriving the scalar source from its literal
finite Brownian row. Native target/margin reads retain every writer and
pool contribution. No desired law, CDF, strictness, continuity or inverse
is supplied. The matched held corner is explicit; moving native targets
use G08 envelopes. Supplied steps: none. Remaining G09 consumer tags are
left to Sol; its race/bias contract is installed alongside this check. -/
@[clause "10.11" 2]
theorem result_10_11_2_L699 :
    (type_of% (@held_passage_inverse)) ∧
    (type_of% (@held_margin_interval)) ∧
    (type_of% (@held_margin_width_and_zero)) ∧
    (type_of% (@native_target_margin)) ∧
    (type_of% (@native_held_path)) :=
  ⟨@held_passage_inverse, @held_margin_interval, @held_margin_width_and_zero,
    @native_target_margin, @native_held_path⟩

end
end MindFormal.A699Shared

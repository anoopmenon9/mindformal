import MindTag
import MindFormal.Tools.A881MovingReturn.FixedComparison
set_option linter.style.header false

namespace MindFormal.A881MovingReturn
noncomputable section

/-- 11.8.1, L887. Exact held fixed-support R10/R11 comparison. The base
retains σ, own support, background and persistent load. The Gauss branch
is its nonsingular Euler integral on the negative real axis. Every ν>0,
including ν=δ, is admitted. D₀=0 uses R4; nonpositive limiting slack,
initially undisplaced targets, clipping, entering activity, the complete
below prefix and unique upward root after the valley are all explicit. -/
@[clause "11.8" 1]
theorem result_11_8_1_L887 (F : FixedSupport) {ν x α : ℝ} (hν : 0 < ν)
    (hg : 0 < F.g) (hx0 : 0 ≤ x) (hx : x < α) (hα : 0 < α) :
    FixedComparison F ν x α :=
  fixed_comparison F hν hg hx0 hx hα

end
end MindFormal.A881MovingReturn

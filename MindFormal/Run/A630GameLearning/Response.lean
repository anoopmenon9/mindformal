import MindFormal.Run.A678NativeRoles.Protocol
import MindFormal.Tools.A630GameLearning.SequenceResponse

set_option linter.style.header false
set_option linter.style.longLine false

namespace MindFormal.A630GameLearning.Sequential
noncomputable section
open MeasureTheory ProbabilityTheory

variable {X R : Type*} [MeasurableSpace X] [MeasurableSpace R]

def eventRow (K : Kernel X R) (S : Set R) (x : X) : ℝ := (K x).real S

theorem eventRow_measurable (K : Kernel X R) {S : Set R} (hS : MeasurableSet S) :
    Measurable (eventRow K S) := (K.measurable_coe hS).ennreal_toReal

theorem eventRow_bound (K : Kernel X R) [IsMarkovKernel K] (S : Set R) (x : X) :
    ‖eventRow K S x‖ ≤ 1 := by
  change ‖(K x).real S‖ ≤ 1
  rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]
  exact ENNReal.toReal_le_of_le_ofReal (by norm_num) (by simpa using prob_le_one (μ := K x) (s := S))

end
end MindFormal.A630GameLearning.Sequential

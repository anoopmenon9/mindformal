import MindFormal.Example.A617Settling.NativeShift
import Mathlib.Topology.Metrizable.ContinuousMap
set_option linter.style.header false

/-! Standard Borel structure on the actual full state and original continuous sources. -/
namespace MindFormal.A617Settling
noncomputable section
open MeasureTheory
open scoped NNReal

instance physical_standardBorel : StandardBorelSpace Physical :=
  (physical_state_closed 1 2 Unit Unit).measurableSet.standardBorel

instance sourcePath_standardBorel : StandardBorelSpace C(ℝ≥0, ℝ) := by
  have : PolishSpace C(ℝ≥0, ℝ) := {}
  infer_instance

end
end MindFormal.A617Settling

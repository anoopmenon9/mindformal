import MindFormal.Run.GroupsWorld.NativePathCode
import MindFormal.Tools.GroupsWorld.OfferTime
import Mathlib.Topology.MetricSpace.Polish
set_option linter.style.header false

/-! Standard Borel spaces for finite or infinite native exit marks and
the countably indexed heterogeneous clock windows. -/

namespace MindFormal.GroupsWorld
open MeasureTheory
open scoped NNReal ENNReal

instance nativeExitStandardBorel : StandardBorelSpace (WithTop ℝ≥0) := by
  change StandardBorelSpace ℝ≥0∞
  infer_instance

instance nativeWindowStandardBorel (A : Type*) [Countable A] (N : A → ℕ) :
    StandardBorelSpace (NativeWindowCode A N) := by
  have : ∀ a, StandardBorelSpace (Bool → ℕ → ActionSlot (Fin (N a))) :=
    fun _ ↦ inferInstance
  have : StandardBorelSpace ((a : A) → Bool → ℕ → ActionSlot (Fin (N a))) :=
    StandardBorelSpace.pi_countable
  exact StandardBorelSpace.pi_countable

instance nativePathsStandardBorel (A : Type*) [Countable A]
    (N n : A → ℕ) (V Λ : A → Type*) [∀ a, Finite (V a)] [∀ a, Finite (Λ a)] :
    StandardBorelSpace (NativePathSpace A N n V Λ) := by
  let : ∀ a, Fintype (V a) := fun _ ↦ Fintype.ofFinite _
  let : ∀ a, Fintype (Λ a) := fun _ ↦ Fintype.ofFinite _
  have : ∀ a, StandardBorelSpace C(ℝ≥0, MindState (Fin (N a)) (n a) (V a) (Λ a)) :=
    fun _ ↦ continuousPath_standardBorel
  exact StandardBorelSpace.pi_countable

end MindFormal.GroupsWorld

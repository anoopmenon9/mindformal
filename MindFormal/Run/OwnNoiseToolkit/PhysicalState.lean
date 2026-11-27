import MindFormal.Run.PhysicalGlobalFields
set_option linter.style.header false
namespace MindFormal.OwnNoiseToolkit
open scoped NNReal
variable {N n : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ]

theorem realPath_val_eq_state (G : PhysicalGlobalData N n T Λ) (t : ℝ) :
    (G.realPath t).val = G.state t := rfl

theorem state_coe_eq_path (G : PhysicalGlobalData N n T Λ) (t : ℝ≥0) :
    G.state (t : ℝ) = (G.path t).val := by
  change (G.path (t : ℝ).toNNReal).val = (G.path t).val
  rw [Real.toNNReal_coe]

theorem state_activity_nonneg (G : PhysicalGlobalData N n T Λ) (t : ℝ) (i : Fin N) :
    0 ≤ mindActivity (G.state t) i := by
  rw [← realPath_val_eq_state G t]
  exact (G.realPath t).property.1 i

theorem state_trace_nonneg (G : PhysicalGlobalData N n T Λ) (t : ℝ) (i : Fin N) (l : Λ) :
    0 ≤ mindTrace (G.state t) i l := by
  rw [← realPath_val_eq_state G t]
  exact (G.realPath t).property.2 i l
end MindFormal.OwnNoiseToolkit

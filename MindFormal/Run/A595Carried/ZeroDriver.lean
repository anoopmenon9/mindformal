import MindFormal.Run.A595Carried.Trace
import MindFormal.Tools.A595Carried.ConvolutionBarrier

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.A595Carried
noncomputable section
open Set MeasureTheory
open scoped NNReal

variable {N n : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ]

theorem zero_driver_activity (G : PhysicalGlobalData N n T Λ) (hd : G.driver=0)
    (i : Fin N) {t : ℝ} (ht : 0≤ t) :
    mindActivity (G.state t) i=G.targetConv i t := by
  have h := G.activity_near_targetConv i (ϖ := 0)
    (fun s _ ↦ by rw [hd]; simp) t ⟨ht,le_rfl⟩
  have hz : |mindActivity (G.state t) i-G.targetConv i t|=0 :=
    le_antisymm (by simpa using h) (abs_nonneg _)
  exact sub_eq_zero.mp (abs_eq_zero.mp hz)

theorem zero_driver_activity_lower (G : PhysicalGlobalData N n T Λ) (hd : G.driver=0)
    (i : Fin N) {t c : ℝ} (ht : 0≤ t)
    (hx : c≤ mindActivity (G.state 0) i) (hT : ∀ s∈Icc 0 t,c≤ G.target i s) :
    c≤ mindActivity (G.state t) i := by
  rw [zero_driver_activity G hd i ht]
  exact expConv_lower G.data.activity.ν_pos ht hx (G.target_integrable i ht) hT

theorem actual_trace_lower (G : PhysicalGlobalData N n T Λ) (i : Fin N) (l : Λ)
    (hrate : 0<G.data.rate l) {t c : ℝ} (ht : 0≤ t)
    (hr : c≤ mindTrace (G.state 0) i l)
    (hx : ∀ s∈Icc 0 t,c≤ mindActivity (G.state s) i) :
    c≤ mindTrace (G.state t) i l := by
  rw [actual_trace_convolution G i l ht]
  rw [← expConv_eq]
  exact expConv_lower hrate ht hr
    (((continuous_apply _).comp G.state.continuous).intervalIntegrable _ _) hx

end
end MindFormal.A595Carried

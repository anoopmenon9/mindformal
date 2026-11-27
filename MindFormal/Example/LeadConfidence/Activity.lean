import MindFormal.Run.RestartedActivity
import MindFormal.Tools.ScalarExit.Tube
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false
namespace MindFormal.LeadConfidence
noncomputable section
open Set MeasureTheory
open scoped NNReal
variable {N n : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ]

/-- The scalar tube is applied to a coordinate of the original physical
history. Its target contains the current bank, vector value, native pulse and
strict-past world input. There is no second state equation. -/
theorem activity_reference_tube (G : PhysicalGlobalData N n T Λ) (H : ℝ≥0) (i : Fin N)
    {T₀ d₀ dT b : ℝ} (hd₀ : 0 ≤ d₀) (hdT : 0 ≤ dT) (hb : 0 ≤ b)
    (y v : C(HorizonTime (H:ℝ),ℝ))
    (hyint : IntervalIntegrable (fun t ↦ G.data.activity.ν*(T₀-y.IccExtend H.coe_nonneg t)) volume 0 H)
    (hyeq : ∀ t, y t = y ⟨0,le_rfl,H.coe_nonneg⟩+
      (∫ s in (0:ℝ)..(t:ℝ), G.data.activity.ν*(T₀-y.IccExtend H.coe_nonneg s))+
        (v t-v ⟨0,le_rfl,H.coe_nonneg⟩))
    (hinterior : ∀ t, d₀+dT ≤ y t)
    (hstart : |mindActivity (G.state 0) i-y ⟨0,le_rfl,H.coe_nonneg⟩| ≤ d₀)
    (hres : ∀ t : HorizonTime (H:ℝ),
      |G.driver (t:ℝ).toNNReal (.inr (.inl i))-(v t-v ⟨0,le_rfl,H.coe_nonneg⟩)| ≤ b)
    (htarget : ∀ t ∈ Icc (0:ℝ) H, |G.target i t-T₀| ≤ dT) (t : HorizonTime (H:ℝ)) :
    |mindActivity (G.state t) i-y t| ≤ d₀+dT+2*b := by
  let D := G.toFinite H
  let x := pathCoordinate (D.response D.coupledHistory) (.inr (.inl i))
  let w := pathCoordinate D.driver (.inr (.inl i))
  have hx : ScalarDynamics H.coe_nonneg x w
      (fun r ↦ G.data.activity.ν*(G.target i r-x.IccExtend H.coe_nonneg r)) := by
    apply (physical_scalar_dynamics D D.coupledHistory i).congr_forcing
    intro r hr
    change G.data.activity.ν*((G.toFinite H).scalarTarget (G.toFinite H).coupledHistory i r-x.IccExtend H.coe_nonneg r) = _
    rw [G.window_target H i ⟨hr.1.le,hr.2.le⟩]
  have he := ScalarExit.reflected_reference_tube H.coe_nonneg G.data.activity.ν_pos.le
    hd₀ hdT hb x y w v (G.target i) hx hyint hyeq hinterior
    (by simpa only [x,D,G.window_activity] using hstart)
    (fun s ↦ by
      simpa only [w,D,G.window_driver,Real.toNNReal_zero,G.driver_zero,Pi.zero_apply,sub_zero] using hres s)
    (fun s ↦ htarget s s.property) t
  simpa only [x,D,G.window_activity] using he

end
end MindFormal.LeadConfidence

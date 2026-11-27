import MindFormal.Run.A699Shared.ReleaseCalendar
import MindFormal.Tools.ForcedCorridor
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A699Shared
noncomputable section
open Set MeasureTheory

variable {H : ℝ} {N n : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ]

/-- AB1.11: complete controlled-calendar transfer with the printed
2(E0 + b0 + drift-error) exp(2 L H) bill. The reference is a deterministic
reflected integral path. Its full drift is checked on the corridor using
its COMPUTED native histories; the actual world's branches there remain
the original strict-past branches. The local coefficient inequality and
strict read margins imply both native history agreement and the full-state
error. Neither a successful native history nor a tube inclusion is an input.
All I/II/III/D4 coordinates and both event clocks are retained. -/
theorem controlled_calendar_corridor (D : PhysicalCouplingData H N n T Λ)
    (y : C(HorizonTime H, PhysicalState N n T Λ))
    (f : ℝ → MindState (Fin N) n T Λ) (hf : IntervalIntegrable f volume 0 H)
    (a : PhysicalState N n T Λ) (v : C(HorizonTime H, MindState (Fin N) n T Λ))
    (hy : reflectedForcing D.horizon_nonneg mindFloor f hf a.val v = physicalPathValue y)
    (hy0 : (y ⟨0, le_rfl, D.horizon_nonneg⟩).val = a.val)
    {d0 b L Δ δ : ℝ} (hd0 : 0 ≤ d0) (hb : 0 ≤ b) (hL : 0 ≤ L) (hΔ : 0 ≤ Δ)
    (hstart : ‖D.start.val - a.val‖ ≤ d0)
    (hdriver : ∀ t, ‖D.driver t - v t‖ ≤ b)
    (m : ℝ → ℝ) (hm : IntervalIntegrable m volume 0 H)
    (hbudget : ∀ t : HorizonTime H, (∫ s in (0 : ℝ)..(t : ℝ), m s) ≤ Δ)
    (hlocal : ∀ t : HorizonTime H, ∀ z : PhysicalState N n T Λ,
      ‖z.val - (y t).val‖ ≤ δ →
      ‖assembledDrift D.data (D.world.input ((referenceCalendar D y) false).val t)
        (historyPulse (D.pause true) ((referenceCalendar D y) true).val t) z.val - f t‖ ≤
          L * ‖z.val - (y t).val‖ + m t)
    (hclear : 2 * (d0 + b + Δ) * Real.exp (2 * L * H) < δ)
    (C : ReleaseClearance D y δ) :
    D.coupledHistory = referenceCalendar D y ∧
      ∀ t, ‖D.response D.coupledHistory t - (y t).val‖ ≤
          2 * (d0 + b + Δ) * Real.exp (2 * L * H) ∧
        ‖D.response D.coupledHistory t - (y t).val‖ < δ := by
  let h := referenceCalendar D y
  let x := D.response h
  let g := fun s ↦ assembledDrift D.data (D.world.input (h false).val s)
    (historyPulse (D.pause true) (h true).val s) (x.IccExtend D.horizon_nonneg s)
  obtain ⟨hx0, hxphys, hg, hx⟩ := physical_response_spec D h
  have hzero : ‖x ⟨0, le_rfl, D.horizon_nonneg⟩ -
      physicalPathValue y ⟨0, le_rfl, D.horizon_nonneg⟩‖ < δ := by
    change ‖D.response h _ - (y _).val‖ < δ
    rw [hx0, hy0]
    have he : 1 ≤ Real.exp (2 * L * H) := Real.one_le_exp (by
      exact mul_nonneg (mul_nonneg (by norm_num) hL) D.horizon_nonneg)
    have hbnd := mul_le_mul_of_nonneg_left he
      (show 0 ≤ 2 * (d0 + b + Δ) by positivity)
    exact hstart.trans_lt (by nlinarith)
  have hgf (t : HorizonTime H)
      (ht : ‖x t - physicalPathValue y t‖ ≤ δ) :
      ‖g t - f t‖ ≤ L * ‖x t - physicalPathValue y t‖ + m t := by
    dsimp only [g]
    rw [show x.IccExtend D.horizon_nonneg t = x t from
      Set.IccExtend_val D.horizon_nonneg x t]
    exact hlocal t (D.physicalPath h t) ht
  have hcorr := reflectedForcing_corridor_closed D.horizon_nonneg mindFloor g f hg hf
    D.start.val a.val D.driver v x (physicalPathValue y) hx hy hd0 hb hL hΔ hstart
    (fun _ _ t _ ↦ hdriver t) m hm hbudget hgf hzero hclear
  have he := C.histories (D.physicalPath h) (fun t ↦ (hcorr t).2)
  have hnative : ∀ c, (h c).val = nativeActionHistory (D.flow.schedule h c) := by
    intro c
    exact (congrArg (fun k : ClockHistories N ↦ (k c).val) he).symm
  have hh := coupled_history_unique D.flow h D.coupledHistory hnative
    (physical_coupled_history_spec D)
  refine ⟨hh.symm, ?_⟩
  rw [← hh]
  exact hcorr

end
end MindFormal.A699Shared

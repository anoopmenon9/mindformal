import MindFormal.Run.PhysicalCoupledMeasurability

set_option linter.style.header false

namespace MindFormal.A695LearningValue
noncomputable section
open Set MeasureTheory

variable {H : ℝ} {N n : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ]

/-- A change of the finite input program can be absorbed into the additive
physical driver. Equality of the free integrated inputs gives equality of
the reflected state and both native records by physical uniqueness. The
identity is verified before reflection, rather than assuming matching races. -/
theorem physical_driver_trade (D E : PhysicalCouplingData H N n T Λ)
    (hstart : D.start = E.start) (hpause : D.pause = E.pause)
    (hguard : D.guard = E.guard) (hscore : D.score = E.score)
    (hi : IntervalIntegrable (fun t ↦ assembledDrift E.data
      (E.world.input (D.coupledHistory false).val t)
      (historyPulse (E.pause true) (D.coupledHistory true).val t)
      ((physicalPathValue D.coupledPath).IccExtend E.horizon_nonneg t)) volume 0 H)
    (htrade : ∀ t : HorizonTime H,
      E.start.val + (∫ s in (0 : ℝ)..(t : ℝ), assembledDrift E.data
        (E.world.input (D.coupledHistory false).val s)
        (historyPulse (E.pause true) (D.coupledHistory true).val s)
        ((physicalPathValue D.coupledPath).IccExtend E.horizon_nonneg s)) + E.driver t =
      D.start.val + (∫ s in (0 : ℝ)..(t : ℝ), assembledDrift D.data
        (D.world.input (D.coupledHistory false).val s)
        (historyPulse (D.pause true) (D.coupledHistory true).val s)
        ((physicalPathValue D.coupledPath).IccExtend D.horizon_nonneg s)) + D.driver t) :
    D.coupledHistory=E.coupledHistory ∧ D.coupledPath=E.coupledPath := by
  have hd := physical_coupled_solution D
  apply physical_coupled_unique E D.coupledPath D.coupledHistory
  refine ⟨⟨?_,hd.1.2.1,hi,?_⟩,?_⟩
  · simpa only [← hstart] using hd.1.1
  · obtain ⟨hdint,hdeq⟩ := hd.1.2.2
    apply Eq.trans _ hdeq
    apply congrArg (productReflection mindFloor)
    exact ContinuousMap.ext htrade
  · intro c
    apply (hd.2 c).trans
    apply native_history_congr_data (D.observe D.coupledPath c)
      (E.observe D.coupledPath c) (congrFun hpause c)
    · simp only [← hguard]
    · simp only [← hscore]

end
end MindFormal.A695LearningValue

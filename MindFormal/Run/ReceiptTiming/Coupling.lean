import MindFormal.Run.PhysicalCoupledMeasurability

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.ReceiptTiming
noncomputable section
open Set

variable {H : ℝ} {N n : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ]

/-- Two native systems whose primitive data, drivers and strict-past worlds
agree before the deadline have the same whole finite solution and both
records. Input equality at the deadline is unnecessary. -/
theorem coupled_congr_before (D E : PhysicalCouplingData H N n T Λ)
    (hd : E.data=D.data) (hs : E.start=D.start) (hw : E.driver=D.driver)
    (hp : E.pause=D.pause) (hg : E.guard=D.guard) (hv : E.score=D.score)
    (hu : ∀ h : FiniteActionHistory (Fin N),
      EqOn (E.world.input h) (D.world.input h) (Ico 0 H)) :
    E.coupledHistory=D.coupledHistory ∧ E.coupledPath=D.coupledPath := by
  apply physical_coupled_unique D E.coupledPath E.coupledHistory
  refine ⟨?_,?_⟩
  · have he := (physical_coupled_solution E).1
    rw [hd,hs,hw,hp] at he
    exact physicalSolution_data_before_transfer D.horizon_nonneg D.data
      (E.world.input (E.coupledHistory false).val)
      (historyPulse (D.pause true) (E.coupledHistory true).val)
      (D.world.input (E.coupledHistory false).val)
      (historyPulse (D.pause true) (E.coupledHistory true).val)
      (hu _) (fun _ _ ↦ rfl) D.start.val D.driver (physicalPathValue E.coupledPath) he
  · intro c
    rw [(physical_coupled_solution E).2 c]
    apply native_history_congr_data
    · exact congrFun hp c
    · funext t i
      rw [hg]
    · funext t i
      rw [hv]

end
end MindFormal.ReceiptTiming

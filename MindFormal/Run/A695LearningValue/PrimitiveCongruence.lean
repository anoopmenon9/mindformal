import MindFormal.Run.PhysicalCoupledFlow

set_option linter.style.header false

namespace MindFormal.A695LearningValue
noncomputable section

variable {H : ℝ} {N n : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ]

/-- A finite physical world contains its primitive read and proofs only. -/
theorem physical_world_ext (D E : PhysicalWorld H N) (h : D.read = E.read) : D = E := by
  cases D
  cases E
  congr

/-- Primitive equality includes both native reads and the complete driver.
Proof fields do not create a different physical coupled construction. -/
theorem physical_coupling_ext (D E : PhysicalCouplingData H N n T Λ)
    (hd : D.data = E.data) (hs : D.start = E.start) (hw : D.driver = E.driver)
    (hu : D.world.read = E.world.read) (hp : D.pause = E.pause)
    (hg : D.guard = E.guard) (hv : D.score = E.score) : D = E := by
  have hu' := physical_world_ext D.world E.world hu
  cases D
  cases E
  congr

end
end MindFormal.A695LearningValue

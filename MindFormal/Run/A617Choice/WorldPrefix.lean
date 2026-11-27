import MindFormal.Run.PhysicalGlobalEquations

set_option linter.style.header false

namespace MindFormal.A617Choice
noncomputable section
open Set
open scoped NNReal
variable {N n : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ]

/-- Changing a primitive world's future cannot change an already completed
coupled preparation, including both native histories. -/
theorem coupled_world_before {H : ℝ} (D : PhysicalCouplingData H N n T Λ)
    (W : PhysicalWorld H N)
    (he : ∀ t ∈ Ico (0 : ℝ) H, ∀ h, D.world.read t h = W.read t h) :
    ({ D with world := W } : PhysicalCouplingData H N n T Λ).coupledPath = D.coupledPath ∧
      ({ D with world := W } : PhysicalCouplingData H N n T Λ).coupledHistory =
        D.coupledHistory := by
  let E : PhysicalCouplingData H N n T Λ := { D with world := W }
  have hc := physical_coupled_solution D
  have hn : PhysicalCoupledSolution E D.coupledPath D.coupledHistory := by
    refine ⟨?_, hc.2⟩
    apply physicalSolution_data_before_transfer D.horizon_nonneg D.data
      (D.world.input (D.coupledHistory false).val)
      (historyPulse (D.pause true) (D.coupledHistory true).val)
      (W.input (D.coupledHistory false).val)
      (historyPulse (D.pause true) (D.coupledHistory true).val) ?_ (fun _ _ ↦ rfl)
      D.start.val D.driver (physicalPathValue D.coupledPath) hc.1
    intro t ht
    simp only [PhysicalWorld.input, max_eq_left ht.1]
    exact he t ht _
  have hh := physical_coupled_unique E D.coupledPath D.coupledHistory hn
  exact ⟨hh.2.symm, hh.1.symm⟩

/-- Equality of the primitive nonworld data transports a finite constructor;
all regularity and boundedness fields are proofs. -/
theorem coupling_with_world {H : ℝ} (D E : PhysicalCouplingData H N n T Λ)
    (hd : D.data = E.data) (hs : D.start = E.start) (hw : D.driver = E.driver)
    (hp : D.pause = E.pause) (hg : D.guard = E.guard) (hf : D.score = E.score) :
    ({ D with world := E.world } : PhysicalCouplingData H N n T Λ) = E := by
  cases D
  cases E
  simp only at hd hs hw hp hg hf
  subst_vars
  rfl

/-- Same primitive preparation and original additive driver imply the same
physical state through the cut. No actual path or record agreement is data. -/
theorem global_world_before (G F : PhysicalGlobalData N n T Λ) (H : ℝ≥0)
    (hd : G.data = F.data) (hs : G.start = F.start)
    (hw : ∀ t : ℝ≥0, t ≤ H → G.driver t = F.driver t)
    (hp : G.pause = F.pause) (hr : G.reads = F.reads)
    (he : ∀ t ∈ Ico (0 : ℝ) H, ∀ h, G.read t h = F.read t h) :
    ∀ t ∈ Icc (0 : ℝ) H, G.state t = F.state t := by
  let D := G.toFinite H
  let E := F.toFinite H
  have hdw : ({ D with world := E.world } : PhysicalCouplingData H N n T Λ) = E :=
    coupling_with_world D E hd hs
      (by ext t; exact congrFun (hw ⟨t, t.property.1⟩ t.property.2) _)
      hp (congrArg (fun r : PhysicalNativeReads N n T ↦ r.guards (Λ := Λ)) hr)
      (congrArg (fun r : PhysicalNativeReads N n T ↦
        fun c ↦ ⇑(r.scores (Λ := Λ) c)) hr)
  have hpath := (coupled_world_before D E.world he).1
  rw [hdw] at hpath
  intro t ht
  have hG := (physicalGlobal_realPath_eq G H t ht).trans
    (Set.IccExtend_val H.property (G.toFinite H).coupledPath ⟨t, ht⟩)
  have hF := (physicalGlobal_realPath_eq F H t ht).trans
    (Set.IccExtend_val H.property (F.toFinite H).coupledPath ⟨t, ht⟩)
  exact (congrArg Subtype.val hG).trans
    ((congrArg (fun x : C(HorizonTime (H : ℝ), PhysicalState N n T Λ) ↦
      (x ⟨t, ht⟩).val) hpath.symm).trans (congrArg Subtype.val hF).symm)

end
end MindFormal.A617Choice

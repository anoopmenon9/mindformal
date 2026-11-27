import MindFormal.Example.ReceiptTiming.NativeEndpoint
import MindFormal.Run.ReceiptTiming.Coupling

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.ReceiptTiming
noncomputable section
open Set MeasureTheory
open scoped NNReal
attribute [local instance] Classical.decEq Classical.propDecidable

theorem receivedInput_preparation_equal (P : Preparation) (arm arm' : Arm) (ε γ : ℝ)
    (p : ℝ × FiniteActionHistory Content) (ht : p.1 < P.S) :
    receivedInput P arm ε γ p=receivedInput P arm' ε γ p := by
  have hm : ¬mainWindow P p := fun h ↦ (not_le.mpr ht) h.1
  have hr : receiptReward P arm γ p=receiptReward P arm' γ p := by
    simp only [receiptReward,hm,false_and,ite_false]
  funext i
  simp only [receivedInput,hr]

variable {Ω : Type*} [MeasurableSpace Ω]

theorem good_world_input (P : Preparation) (arm : Arm) {ε γ : ℝ}
    (hε : 0 < ε) (hγ : 0 < γ) (G : EquationGround Ω Source)
    (hG : CompletedEquationGround G) (ω : Ω)
    (hg : (experiment P arm hε hγ G hG).own.data.toPhysicalNoiseData.Good ω)
    (H : ℝ≥0) (h : FiniteActionHistory Content) (t : ℝ) :
    (((experiment P arm hε hγ G hG).supportHistory ω).toFinite H).world.input
      h t=
      receivedInput P arm ε γ (inputPast h t) := by
  change (if (experiment P arm hε hγ G hG).own.data.toPhysicalNoiseData.Good ω
    then _ else _)=_
  rw [ite_eq_left hg]
  rfl

set_option maxHeartbeats 1000000 in
-- Native uniqueness elaborates both full coefficient and history structures.
/-- The arms share the acquired history itself, including both endogenous
records through S. This follows from original-driver identity, strict-past
world equality and native coupled uniqueness; no common state is assumed. -/
theorem NativeArmTube.common_preparation {F : ReceiptFamily} {arm arm' : Arm}
    {G : EquationGround Ω Source} {hG : CompletedEquationGround G} {ω : Ω}
    (T : NativeArmTube F arm G hG ω) (T' : NativeArmTube F arm' G hG ω) :
    let H : ℝ≥0 := ⟨F.A.P.S,F.A.P.S_positive.le⟩
    (((F.E arm G hG).supportHistory ω).toFinite H).coupledHistory=
      (((F.E arm' G hG).supportHistory ω).toFinite H).coupledHistory ∧
    ∀ t ∈ Icc 0 F.A.P.S,((F.E arm G hG).supportHistory ω).state t=
      ((F.E arm' G hG).supportHistory ω).state t := by
  let H : ℝ≥0 := ⟨F.A.P.S,F.A.P.S_positive.le⟩
  let D := ((F.E arm G hG).supportHistory ω).toFinite H
  let D' := ((F.E arm' G hG).supportHistory ω).toFinite H
  have hSH : F.A.P.S ≤ F.A.P.H := by unfold Preparation.H; linarith
  have hw : D.driver=D'.driver := by
    ext t c
    change ((F.E arm G hG).supportHistory ω).driver ⟨t,t.property.1⟩ c=
      ((F.E arm' G hG).supportHistory ω).driver ⟨t,t.property.1⟩ c
    rw [T.original ⟨t,t.property.1⟩ (t.property.2.trans hSH),
      T'.original ⟨t,t.property.1⟩ (t.property.2.trans hSH)]
  have hu (h : FiniteActionHistory Content) : EqOn (D.world.input h) (D'.world.input h)
      (Ico 0 (H:ℝ)) := by
    intro t ht
    change 0 ≤ t ∧ t < F.A.P.S at ht
    change (((experiment F.A.P arm F.ε_pos F.γ_pos G hG).supportHistory ω).toFinite H).world.input
      h t=
      (((experiment F.A.P arm' F.ε_pos F.γ_pos G hG).supportHistory ω).toFinite H).world.input h t
    rw [good_world_input F.A.P arm F.ε_pos F.γ_pos G hG ω T.good,
      good_world_input F.A.P arm' F.ε_pos F.γ_pos G hG ω T'.good]
    exact receivedInput_preparation_equal F.A.P arm arm' F.ε F.γ _
      (by change max t 0 < F.A.P.S; rw [max_eq_left ht.1]; exact ht.2)
  have hd : D.data=D'.data := by change (mind F.ε).drift=(mind F.ε).drift; rfl
  have hs : D.start=D'.start := by change start=start; rfl
  have hp : D.pause=D'.pause := by change (mind F.ε).pause=(mind F.ε).pause; rfl
  have hg : D.guard=D'.guard := by
    change (mind F.ε).reads.guards=(mind F.ε).reads.guards
    rfl
  have hv : D.score=D'.score := by
    funext c s i
    change (mind F.ε).reads.scores c s i=(mind F.ε).reads.scores c s i
    rfl
  obtain ⟨hh,hx⟩ := coupled_congr_before D' D hd hs hw hp hg hv hu
  refine ⟨hh,?_⟩
  intro t ht
  have hg := physicalGlobal_realPath_eq ((F.E arm G hG).supportHistory ω) H t ht
  have hg' := physicalGlobal_realPath_eq ((F.E arm' G hG).supportHistory ω) H t ht
  change (((F.E arm G hG).supportHistory ω).realPath t).val=
    (((F.E arm' G hG).supportHistory ω).realPath t).val
  rw [hg,hg']
  exact congrArg (fun x : C(HorizonTime (H:ℝ),PhysicalState 4 2 Unit Unit) ↦
    (x.IccExtend H.coe_nonneg t).val) hx

end
end MindFormal.ReceiptTiming

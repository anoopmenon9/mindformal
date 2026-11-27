import MindFormal.Run.PhysicalCoupledAssembly
import MindFormal.Equations.NativeReads
set_option linter.style.header false

namespace MindFormal
noncomputable section
open Set

/-- 02.12: the activity/value read state for one content of a physical state. -/
def physicalReadState {N n : ℕ} {T Λ : Type*} (i : Fin N) :
    C(PhysicalState N n T Λ, NativeReadState n T) :=
  ⟨fun s ↦ ⟨(mindActivity s.val i, mindValue s.val i), s.property.1 i⟩, by
    apply Continuous.subtype_mk
    exact ((continuous_apply (Sum.inr (Sum.inl i) : CoordinateIndex (Fin N) n T Λ)).comp
      continuous_subtype_val).prodMk
      (continuous_pi fun b ↦ continuous_pi fun a ↦
        (continuous_apply (Sum.inr (Sum.inr (Sum.inl (i,b,a))) :
          CoordinateIndex (Fin N) n T Λ)).comp continuous_subtype_val)⟩

/-- 02.12: native score reads on physical states; true is focus, false action. -/
def PhysicalNativeReads.scores {N n : ℕ} {T Λ : Type*}
    (R : PhysicalNativeReads N n T) (c : Bool) : C(PhysicalState N n T Λ, Fin N → ℝ) :=
  ⟨fun s i ↦ if c then R.attention (physicalReadState i s)
    else R.output (physicalReadState i s), by
    cases c <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;> fun_prop⟩

/-- 02.12: the actual awareness/attention minimum and masked output guard. -/
def PhysicalNativeReads.guards {N n : ℕ} {T Λ : Type*}
    (R : PhysicalNativeReads N n T) (c : Bool) : C(PhysicalState N n T Λ, Fin N → ℝ) :=
  ⟨fun s i ↦ if c then min (mindActivity s.val i - R.awarenessBar)
      (R.attention (physicalReadState i s) - R.attentionBar)
    else if R.outputs i then R.output (physicalReadState i s) - R.actionBar else -1, by
    apply continuous_pi
    intro i
    cases c
    · cases R.outputs i <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;>
        fun_prop
    · simp only [ite_true]
      exact (((continuous_apply (.inr (.inl i))).comp continuous_subtype_val).sub
        continuous_const).inf
        ((R.attention.continuous.comp (physicalReadState i).continuous).sub continuous_const)⟩

end
end MindFormal

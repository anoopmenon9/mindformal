import MindFormal.Example.PageFamily
import MindFormal.Run.PhysicalGlobalNative

set_option linter.style.header false

namespace MindFormal.A617PaperConsumers.LocalComparisons
noncomputable section
open Set

def reward : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) :=
  LinearMap.pi fun _ ↦ LinearMap.proj 0

def parameters : PageFamily.Parameters 3 where
  activity := ⟨100, 1, 1 / 10, by norm_num, by norm_num, by norm_num, by norm_num⟩
  a := 1 / 100
  m := 1
  s := 1
  rate := 1
  β := 1 / 2
  awareness := 1 / 5
  attention := 1 / 4
  action := 3 / 10
  pause := fun _ ↦ 1 / 5
  outputs := fun _ ↦ true
  saturated := false
  κ := reward
  a_pos := by norm_num
  m_pos := by norm_num
  s_pos := by norm_num
  rate_pos := by norm_num
  β_pos := by norm_num
  β_lt_one := by norm_num
  awareness_nonneg := by norm_num
  attention_nonneg := by norm_num
  action_nonneg := by norm_num
  pause_pos := fun _ ↦ by norm_num
  κ_nonnegative := fun _ hu _ ↦ hu 0

def mind := PageFamily.mind parameters

theorem admitted : InstanceAdmission mind := PageFamily.admission parameters

def writeState : MindState (Fin 3) 2 Unit Unit
  | .inl (i, j) => if i = 1 ∧ j = 0 then 1 else 0
  | .inr (.inl i) => if i = 2 then 0 else 1 / 10
  | .inr (.inr (.inl _)) => 0
  | .inr (.inr (.inr (i, _))) => if i = 0 then 1 / 5 else 0

def writeStart : PhysicalState 3 2 Unit Unit := ⟨writeState, by
  constructor
  · intro i; fin_cases i <;> norm_num [writeState, mindActivity]
  · intro i l; fin_cases i <;> norm_num [writeState, mindTrace]⟩

def deliveryInput (d : ℝ) : Fin 3 → ℝ := ![d, 0, 0]

theorem delivery_eval (d : ℝ) (b : Fin 2) :
    mind.delivery (fun i ↦ deliveryInput d i.val) b = d := rfl

theorem delivery_apply (u : {i // i ∈ mind.primary} → ℝ) (b : Fin 2) :
    mind.delivery u b = u ⟨0, by simp [mind, parameters, PageFamily.mind]⟩ := rfl

/-- Both primary elements and unequal III rates remain in the admitted
mind. Increasing delivery at a different receiver changes the actual gain,
leaves this receiver's drive fixed, and strengthens its destructive write. -/
theorem reward_destructive :
    (mind.η 0 ≠ mind.η 1) ∧
    (∀ b, 0 < assembledResidual mind.drift (deliveryInput 1) writeState () b) ∧
    (assembledDrift mind.drift (deliveryInput 0) 0 writeState (.inl (1, 0)) = -1 / 20) ∧
    (assembledDrift mind.drift (deliveryInput 1) 0 writeState (.inl (1, 0)) = -1 / 12) ∧
    (assembledDrift mind.drift (deliveryInput 1) 0 writeState (.inl (1, 0)) <
      assembledDrift mind.drift (deliveryInput 0) 0 writeState (.inl (1, 0))) := by
  norm_num [mind, parameters, PageFamily.mind, assembledDrift, assembledResidual,
    assembledPresenceRate, PageFamily.gain, PageFamily.drive, PageFamily.presence,
    PageFamily.primaryInput, reward, deliveryInput, writeState, mindActivity,
    mindRelation, mindTrace, mindValue, Saturation.ratio, Saturation.magnitude,
    EquationInstance.drift, Fin.sum_univ_three]
  norm_num [delivery_apply]

def focusState : MindState (Fin 3) 2 Unit Unit
  | .inr (.inl _) => 2 / 5
  | _ => 0

def focusStart : PhysicalState 3 2 Unit Unit := ⟨focusState, by
  constructor
  · intro i; norm_num [focusState, mindActivity]
  · intro i l; norm_num [focusState, mindTrace]⟩

def focusInput : Fin 3 → ℝ := ![1, 1, 0]

/-- The attended rival is above both actual IV bars, and all coordinates
belong to an admitted initial state. The complete pool gives a strictly
smaller target to content 1 at this admissible onset. -/
theorem rival_focus_destructive :
    mind.reads.awarenessBar ≤ mindActivity focusState 0 ∧
    mind.reads.attentionBar ≤ mind.reads.attention (physicalReadState 0 focusStart) ∧
    normalizedTarget mind.activity.σ mind.activity.g
      (assembledInputs mind.drift focusInput (Function.update 0 0 1) focusState) 1 <
    normalizedTarget mind.activity.σ mind.activity.g
      (assembledInputs mind.drift focusInput 0 focusState) 1 := by
  norm_num [mind, parameters, PageFamily.mind, PageFamily.score, PageFamily.drive,
    PageFamily.presence, assembledInputs, normalizedTarget, pool, rawInput,
    focusInput, focusState, focusStart, physicalReadState, mindActivity,
    mindRelation, mindTrace, mindValue, positivePartTransform,
    Saturation.ratio, Saturation.magnitude, EquationInstance.drift,
    Function.update_apply, Fin.sum_univ_three, oneContentDriftData]

end
end MindFormal.A617PaperConsumers.LocalComparisons

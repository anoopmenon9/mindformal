import MindFormal.Example.PageReductions.PreparedBit
import MindFormal.Example.PageReductions.SmoothPresence
set_option linter.style.header false

/-! PAGE1 A7: the common-start sensory-loaded bit, using the original
one-content mind and strict-past action-ignoring presentation. -/
namespace MindFormal.PageReductions.NativeBit
noncomputable section
open Set MeasureTheory
open scoped NNReal
attribute [local instance] Classical.decEq Classical.propDecidable

def firstDelivery : (Fin 1 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) where
  toFun := fun u b ↦ if b = 0 then u 0 else 0
  map_add' := by intros; ext b; by_cases h : b = 0 <;> simp [h]
  map_smul' := by intros; ext b; by_cases h : b = 0 <;> simp [h]

def loadedSource (c : Coord 1) : Coord 1 := match c with
  | .inr (.inr (.inl (i, _, t))) => .inr (.inr (.inl (i, 0, t)))
  | c => c

def loadedParameters : Parameters 1 where
  activity := ⟨1, 2, 1/2, by norm_num, by norm_num, by norm_num, by norm_num⟩
  β := 1/2
  focus := 1
  residue := 1
  gain := 1
  rate := 1
  saturated := true
  κ := firstDelivery
  awareness := 1/5
  attention := 1/5
  action := 0
  outputs := fun _ ↦ true
  pause := fun _ ↦ 1
  noise := fun _ ↦ 1
  source := loadedSource
  β_pos := by norm_num
  β_lt_one := by norm_num
  focus_pos := by norm_num
  gain_pos := by norm_num
  rate_pos := by norm_num
  awareness_nonneg := by norm_num
  pause_pos := fun _ ↦ by norm_num
  noise_pos := fun _ ↦ by norm_num
  κ_nonnegative := fun u hu b ↦ by
    dsimp [firstDelivery]
    split_ifs <;> first | exact hu 0 | exact le_rfl

def loadedMind : EquationInstance 1 2 Unit Unit (Coord 1) :=
  { mind loadedParameters with presence := SmoothPresence.presence }

theorem loadedAdmission : InstanceAdmission loadedMind := by
  refine { admission loadedParameters with
    regular := { regular loadedParameters with
      presence := admitted_lipschitz_on_balls SmoothPresence.presence_lipschitz _ }
    presence_differentiable := fun r _ ↦
      (SmoothPresence.presence_deriv r).differentiableAt.differentiableWithinAt
    presence_derivative_lipschitz := SmoothPresence.derivative_regular
    presence_growth := SmoothPresence.presence_growth
    presence_nonnegative := SmoothPresence.presence_order.1
    presence_monotone := SmoothPresence.presence_order.2.1
    presence_zero := SmoothPresence.presence_order.2.2 }

def loadedStart : PhysicalState 1 2 Unit Unit :=
  ⟨fun c ↦ match c with
    | .inr (.inr (.inl (_, b, _))) => if b = 0 then -1 else 0
    | .inr (.inr (.inr _)) => 3
    | _ => 0,
   by constructor <;> intros <;> norm_num [mindActivity, mindTrace]⟩

def loadedMenu (bit : Bool) (k : Fin 2) : Fin 1 → ℝ :=
  fun _ ↦ if k = 0 ∧ bit = true then 4 else 0

def loadedSelect (t : ℝ) (_ : FiniteActionHistory (Fin 1)) : Fin 2 :=
  if t ≤ 1 then 0 else 1

theorem loadedSelect_measurable : Measurable (Function.uncurry loadedSelect) :=
  measurable_const.ite (measurableSet_le measurable_fst measurable_const) measurable_const

variable {Ω : Type*} [MeasurableSpace Ω]

def loadedWorld (G : EquationGround Ω (Coord 1)) (bit : Bool) :
    ConstructedWorld loadedMind G :=
  { world loadedParameters G (loadedMenu bit)
      (fun _ _ ↦ by dsimp [loadedMenu]; split_ifs <;> norm_num)
      loadedSelect loadedSelect_measurable with }

def loadedExperiment (G : EquationGround Ω (Coord 1)) (hG : CompletedEquationGround G)
    (H : ℝ≥0) (bit : Bool) : StateExperiment Ω 1 2 Unit Unit (Coord 1) :=
  { experimentWorld loadedParameters G hG H
      (world loadedParameters G (loadedMenu bit)
        (fun _ _ ↦ by dsimp [loadedMenu]; split_ifs <;> norm_num)
        loadedSelect loadedSelect_measurable) loadedStart with
    mind := loadedMind
    admission := loadedAdmission
    world := loadedWorld G bit }

theorem loaded_same_start (G : EquationGround Ω (Coord 1)) (hG : CompletedEquationGround G)
    (H : ℝ≥0) :
    (loadedExperiment G hG H false).start = (loadedExperiment G hG H true).start := rfl

theorem loaded_input (G : EquationGround Ω (Coord 1)) (hG : CompletedEquationGround G)
    (H : ℝ≥0) (bit : Bool) (ω : Ω)
    (hω : (loadedExperiment G hG H bit).own.data.toPhysicalNoiseData.Good ω)
    {t : ℝ} (ht : 0 ≤ t) :
    ((loadedExperiment G hG H bit).supportHistory ω).input t 0 =
      if t ≤ 1 ∧ bit = true then 4 else 0 := by
  let R := (loadedExperiment G hG H bit).supportHistory ω
  rw [physicalGlobal_input_eq R ⟨t, ht⟩ t ⟨ht, le_rfl⟩]
  unfold PhysicalWorld.input
  rw [max_eq_left ht]
  change (if (loadedExperiment G hG H bit).own.data.toPhysicalNoiseData.Good ω then
    loadedMenu bit (loadedSelect t _) else 0) 0 = _
  rw [ite_eq_left hω]
  by_cases h : t ≤ 1 <;> cases bit <;> simp [loadedSelect, loadedMenu, h]

/-- The covariance cancellation is proved for the actual own innovations. -/
theorem loaded_shared_driver (G : EquationGround Ω (Coord 1))
    (hG : CompletedEquationGround G) (H : ℝ≥0) (bit : Bool) :
    ∀ᵐ ω ∂G.μ, ∀ t ≤ H,
      ((loadedExperiment G hG H bit).supportHistory ω).driver t (.inr (.inr (.inl (0, 0, ())))) =
        ((loadedExperiment G hG H bit).supportHistory ω).driver t (.inr (.inr (.inl (0, 1, ()))))
          := by
  let E := loadedExperiment G hG H bit
  let hc : ConstantInstanceNoise loadedMind :=
    { constantNoise loadedParameters with }
  filter_upwards [E.ownPath_constant hc,
    physicalBrownian_good_ae E.own.data.toPhysicalNoiseData] with ω he hω t ht
  rw [E.own_driver_eq hω, E.own_driver_eq hω, he t ht, he t ht]
  rfl

end
end MindFormal.PageReductions.NativeBit

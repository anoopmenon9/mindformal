import MindFormal.Run.NativeHeldFocus
import MindFormal.Run.AccessibleOutcome.Reference

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedFintypeInType false

namespace MindFormal.A695LearningValue
noncomputable section
open Set MeasureTheory
open scoped NNReal Topology

variable {H : ℝ≥0} {N n : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ]

/-- Primitive prescribed data for a translated-support construction.
The required innovation is computed below by subtracting every complete
writer. A native outcome is neither a field nor a premise. -/
structure ControlledPath (d : MindDriftData (Fin N) n T Λ) (H : ℝ≥0) where
  start : PhysicalState N n T Λ
  input : ℝ → Fin N → ℝ
  mode : ℝ → Fin N → ℝ
  input_measurable : Measurable input
  mode_measurable : Measurable mode
  input_nonnegative : ∀ t ∈ Icc 0 (H : ℝ), 0 ≤ input t
  mode_binary : ∀ t ∈ Icc 0 (H : ℝ), ∀ i, mode t i ∈ ({0,1} : Set ℝ)
  input_bound : ∃ U : ℝ, 0 ≤ U ∧ ∀ t ∈ Icc 0 (H : ℝ), ‖input t‖ ≤ U
  path : C(HorizonTime H, MindState (Fin N) n T Λ)
  initial : path ⟨0,le_rfl,H.coe_nonneg⟩ = start.val
  physical : ∀ t, PhysicalMindState (path t)

variable {d : MindDriftData (Fin N) n T Λ}

/-- Local primitive regularity and compactness derive integrability of
the entire I--III/D4 drift along the prescribed path and measurable mode. -/
theorem ControlledPath.forcing_integrable (R : ControlledPath d H)
    (hd : PhysicalCoefficientRegularity d) :
    IntervalIntegrable (learningForcing d H.coe_nonneg R.input R.mode R.path)
      volume 0 (H : ℝ) := by
  obtain ⟨U,hU,hbound⟩ := R.input_bound
  have hi := localDrift_integrable H.coe_nonneg
    (assembledDrift_localDriftOn (extendMindData d) (extendMindData_regular d hd)
      hU R.input R.mode R.input_measurable R.mode_measurable hbound
      (fun t ht ↦ binary_array_norm _ (R.mode_binary t ht))) R.path
  apply hi.congr
  intro t ht
  rw [uIoc_of_le H.coe_nonneg] at ht
  have ht' : t ∈ Icc 0 (H : ℝ) := ⟨ht.1.le,ht.2⟩
  exact extendMindData_drift_eq d (R.input t) (R.mode t)
    (R.path.IccExtend H.coe_nonneg t) (R.input_nonnegative t ht')
    (R.mode_binary t ht') (by
      rw [show R.path.IccExtend H.coe_nonneg t = R.path ⟨t,ht'⟩ from
        Set.IccExtend_val H.coe_nonneg R.path ⟨t,ht'⟩]
      exact (R.physical _).2)

def ControlledPath.requiredDriver (R : ControlledPath d H)
    (hd : PhysicalCoefficientRegularity d) :
    C(HorizonTime H, MindState (Fin N) n T Λ) :=
  R.path - ContinuousMap.const _ R.start.val - horizonPrimitive H.coe_nonneg
    (learningForcing d H.coe_nonneg R.input R.mode R.path) (R.forcing_integrable hd)

theorem ControlledPath.requiredDriver_zero (R : ControlledPath d H)
    (hd : PhysicalCoefficientRegularity d) :
    R.requiredDriver hd ⟨0,le_rfl,H.coe_nonneg⟩ = 0 := by
  change R.path ⟨0,le_rfl,H.coe_nonneg⟩ - R.start.val - (∫ s in (0 : ℝ)..0,
    learningForcing d H.coe_nonneg R.input R.mode R.path s) = 0
  rw [R.initial]
  simp

/-- Subtracting the full drift gives the exact reflected equation.
Nonnegative prescribed activities need no extra floor regulator. -/
theorem ControlledPath.equation (R : ControlledPath d H)
    (hd : PhysicalCoefficientRegularity d) :
    reflectedForcing H.coe_nonneg mindFloor
      (learningForcing d H.coe_nonneg R.input R.mode R.path) (R.forcing_integrable hd)
      R.start.val (R.requiredDriver hd) = R.path := by
  have hfree : forcingInput H.coe_nonneg
      (learningForcing d H.coe_nonneg R.input R.mode R.path) (R.forcing_integrable hd)
      R.start.val (R.requiredDriver hd) = R.path := by
    ext t j
    change (R.start.val + horizonPrimitive H.coe_nonneg _ (R.forcing_integrable hd) t +
      (R.path t - R.start.val - horizonPrimitive H.coe_nonneg _ (R.forcing_integrable hd) t)) j = _
    simp
  change productReflection mindFloor _ = R.path
  rw [hfree]
  ext t j
  cases hj : mindFloor j
  · simp [productReflection,hj,pathCoordinate]
  · have hn : ∀ t, 0 ≤ R.path t j := by
      intro s
      rcases j with ij | (i | (iba | il))
      · simp [mindFloor] at hj
      · exact (R.physical s).1 i
      · simp [mindFloor] at hj
      · simp [mindFloor] at hj
    have hr : floorRegulator (pathCoordinate R.path j) t = 0 :=
      le_antisymm (floorRegulator_le _ t le_rfl (fun s _ ↦ neg_nonpos.mpr (hn s)))
        (floorReflection_nonnegative _ t).1
    change (if mindFloor j = true then floorReflection (pathCoordinate R.path j)
      else pathCoordinate R.path j) t = R.path t j
    rw [hj]
    change R.path t j + floorRegulator (pathCoordinate R.path j) t = R.path t j
    rw [hr,add_zero]

def ControlledPath.prefix (R : ControlledPath d H) (a : ℝ≥0) (ha : a ≤ H) :
    ControlledPath d a where
  start := R.start
  input := R.input
  mode := R.mode
  input_measurable := R.input_measurable
  mode_measurable := R.mode_measurable
  input_nonnegative t ht := R.input_nonnegative t ⟨ht.1,ht.2.trans ha⟩
  mode_binary t ht := R.mode_binary t ⟨ht.1,ht.2.trans ha⟩
  input_bound := by
    obtain ⟨U,hU,hb⟩ := R.input_bound
    exact ⟨U,hU,fun t ht ↦ hb t ⟨ht.1,ht.2.trans ha⟩⟩
  path := ⟨fun t ↦ R.path ⟨t,t.property.1,t.property.2.trans ha⟩,
    R.path.continuous.comp (by fun_prop)⟩
  initial := R.initial
  physical t := R.physical _

omit [Fintype T] [Fintype Λ] in
theorem ControlledPath.prefix_IccExtend (R : ControlledPath d H) {a : ℝ≥0}
    (ha : a ≤ H) {t : ℝ} (ht : t ∈ Icc 0 (a : ℝ)) :
    (R.prefix a ha).path.IccExtend a.coe_nonneg t = R.path.IccExtend H.coe_nonneg t := by
  rw [show (R.prefix a ha).path.IccExtend a.coe_nonneg t = (R.prefix a ha).path ⟨t,ht⟩ from
    Set.IccExtend_val a.coe_nonneg (R.prefix a ha).path ⟨t,ht⟩,
    show R.path.IccExtend H.coe_nonneg t = R.path ⟨t,ht.1,ht.2.trans ha⟩ from
      Set.IccExtend_val H.coe_nonneg R.path ⟨t,ht.1,ht.2.trans ha⟩]
  rfl

theorem ControlledPath.requiredDriver_prefix (R : ControlledPath d H)
    (hd : PhysicalCoefficientRegularity d) {a : ℝ≥0} (ha : a ≤ H)
    (t : HorizonTime (a : ℝ)) :
    (R.prefix a ha).requiredDriver hd t =
      R.requiredDriver hd ⟨t,t.property.1,t.property.2.trans ha⟩ := by
  change R.path ⟨t,t.property.1,t.property.2.trans ha⟩ - R.start.val -
    (∫ s in (0 : ℝ)..(t : ℝ), learningForcing d a.coe_nonneg R.input R.mode
      (R.prefix a ha).path s) = _
  change _ = R.path ⟨t,t.property.1,t.property.2.trans ha⟩ - R.start.val -
    (∫ s in (0 : ℝ)..(t : ℝ), learningForcing d H.coe_nonneg R.input R.mode R.path s)
  congr 1
  apply intervalIntegral.integral_congr
  intro s hs
  rw [uIcc_of_le t.property.1] at hs
  unfold learningForcing
  rw [R.prefix_IccExtend ha ⟨hs.1,hs.2.trans t.property.2⟩]

end
end MindFormal.A695LearningValue

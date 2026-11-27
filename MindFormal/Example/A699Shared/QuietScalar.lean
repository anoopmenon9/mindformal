import MindFormal.Example.A699Shared.QuietTarget
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A699Shared
noncomputable section
open Set MeasureTheory ProbabilityTheory AstraCarried AccessibleOutcome
open DeterministicBrownianShift.Joint
open scoped NNReal
variable {Ω I : Type*} [MeasurableSpace Ω] {N : ℕ}

def activitySource (concept : I ↪ Fin N) : I ↪ Sources N 1 :=
  ⟨fun i ↦ .inr (.inl (concept i)), by intro i j h; exact concept.injective (by simpa using h)⟩

def quietActivity (C : Calendar N) (P : Parameters) {e : ℝ} (he : 0 < e)
    (G : EquationGround Ω (Sources N 1)) (hG : CompletedEquationGround G)
    (H : ℝ≥0) (ω : Ω) (i : Fin N) : C(HorizonTime (H : ℝ), ℝ) :=
  pathCoordinate (stateWindow (C.experiment (by omega) P e he G hG H) 0 H ω) (.inr (.inl i))

theorem quietActivity_measurable (C : Calendar N) (P : Parameters) {e : ℝ} (he : 0 < e)
    (G : EquationGround Ω (Sources N 1)) (hG : CompletedEquationGround G)
    (H : ℝ≥0) (i : Fin N) : Measurable (fun ω ↦ quietActivity C P he G hG H ω i) := by
  apply ContinuousMap.measurable_iff_eval.mpr
  intro t
  exact (measurable_pi_apply (.inr (.inl i))).comp
    ((ContinuousMap.measurable_eval t).comp
      (stateWindow_measurable (C.experiment (by omega) P e he G hG H) 0 H))

theorem quietActivity_zero (C : Calendar N) (P : Parameters) {e : ℝ} (he : 0 < e)
    (G : EquationGround Ω (Sources N 1)) (hG : CompletedEquationGround G)
    (H : ℝ≥0) (ω : Ω) (i : Fin N) :
    quietActivity C P he G hG H ω i ⟨0,le_rfl,H.coe_nonneg⟩ = 0 := by
  change ((C.experiment (by omega) P e he G hG H).supportHistory ω).state (0+0)
    (.inr (.inl i)) = 0
  rw [zero_add,physicalGlobal_state_zero]
  rfl

/-- The exact scalar reflected equations of any injective family of native
activities. The common target is the full moving pool on the original
filtration; only its original independent activity innovations are selected.
No output independence or passage law is assumed. -/
theorem quietActivity_dynamics (C : Calendar N) (P : Parameters) {e : ℝ} (he : 0 < e)
    (G : EquationGround Ω (Sources N 1)) (hG : CompletedEquationGround G)
    (H : ℝ≥0) (concept : I ↪ Fin N) :
    ∀ᵐ ω ∂G.μ, ∀ i,
      ScalarDynamics H.coe_nonneg (quietActivity C P he G hG H ω (concept i))
        (loadedCompactPath e H (sourcePaths (groundSubfamily G (activitySource concept)) H ω i))
        (fun t ↦ (P.ν : ℝ) * (quietNativeTarget C P he G hG H t.toNNReal ω (concept i) -
          (quietActivity C P he G hG H ω (concept i)).IccExtend H.coe_nonneg t)) := by
  let E := C.experiment (by omega) P e he G hG H
  filter_upwards [physicalBrownian_good_ae E.own.data.toPhysicalNoiseData,
    native_quiet_driver C P he G hG H] with ω hg hw i
  let R := E.supportHistory ω
  have hd : R.data = coefficients N P 1 := by
    simp only [R,E,PhysicalNoiseData.globalData,hg,ite_true]
    rfl
  have ht (t : ℝ≥0) : physicalGlobalTarget R (concept i) t =
      quietNativeTarget C P he G hG H t ω (concept i) := by
    unfold physicalGlobalTarget quietNativeTarget quietTargetMap
    change normalizedTarget R.data.activity.σ R.data.activity.g
      (assembledInputs R.data (R.input t) (R.pulse t) (R.state t)) (concept i) =
      normalizedTarget (coefficients N P 1).activity.σ (coefficients N P 1).activity.g
        (assembledInputs (extendMindData (coefficients N P 1)) (C.input t) 0 (R.state t))
        (concept i)
    have hext := extendMindData_inputs_eq (coefficients N P 1) (C.input t)
      (0 : Fin N → ℝ) (R.state t) (C.nonnegative t)
      (by intro j; exact Or.inl rfl) ((R.realPath t).property.2)
    rw [hext]
    rw [hd,received_calendar C (by omega) P e he G hG H ω hg t t.coe_nonneg,
      native_focus_zero C (by omega) P he G hG H ω hg t]
  have hx : restrictScalar H (fun t ↦ mindActivity (R.state t) (concept i))
      (physicalGlobalActivity_continuous R (concept i)) =
      quietActivity C P he G hG H ω (concept i) := by
    ext t
    simp only [restrictScalar,quietActivity,pathCoordinate,stateWindow,ContinuousMap.coe_mk,
      zero_add,Real.coe_toNNReal _ t.property.1]
    rfl
  have hw' : restrictScalar H (fun t ↦ R.driver t (.inr (.inl (concept i))))
      ((continuous_apply _).comp R.driver.continuous) =
      loadedCompactPath e H (sourcePaths (groundSubfamily G (activitySource concept)) H ω i) := by
    have hh := congrArg (fun p ↦ pathCoordinate p (.inr (.inl (concept i)))) hw
    convert hh using 1
    · ext t
      change R.driver t.val.toNNReal (.inr (.inl (concept i))) =
        R.driver ⟨t,t.property.1⟩ (.inr (.inl (concept i)))
      apply congrArg (fun s : ℝ≥0 ↦ R.driver s (.inr (.inl (concept i))))
      exact Subtype.ext (Real.coe_toNNReal (t : ℝ) t.property.1)
    · ext t
      rfl
  have hs := physical_global_scalar R (concept i) H
  rw [hx,hw'] at hs
  apply hs.congr_forcing
  intro t htm
  dsimp only
  rw [hd,ht]
  change (P.ν : ℝ) * (_ - mindActivity (R.state t.toNNReal) (concept i)) = _
  congr 1
  congr 1
  rw [ContinuousMap.coe_IccExtend,Set.IccExtend_of_mem H.coe_nonneg _
    (show t ∈ Icc (0 : ℝ) H from ⟨htm.1.le,htm.2.le⟩)]
  simp only [quietActivity,pathCoordinate,stateWindow,ContinuousMap.coe_mk,
    Real.coe_toNNReal _ htm.1.le,zero_add]
  rfl

end
end MindFormal.A699Shared

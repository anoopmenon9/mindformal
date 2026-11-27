import MindFormal.Example.Coholding.CH1.ControlPath
set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false

/-! Inverse-loading primitives for the complete held-state control.
Every II writer, the nonlinear full-residual gain and the two III equations
enter the forcing before its residual is inverted. -/
namespace MindFormal.CoholdingCH1.Controls
noncomputable section
open Set MeasureTheory
open scoped BigOperators NNReal

def forcing (joint : Bool) (t : ℝ) : State :=
  explicitDrift epsilon (rightInput joint epsilon) holdingFocus (state joint t)

theorem forcing_eq (joint : Bool) (e t : ℝ) :
    assembledDrift (mind joint epsilon epsilon_positive epsilon_admissible e).drift
      (rightInput joint epsilon) holdingFocus (state joint t) = forcing joint t :=
  funext fun c ↦ explicit_drift joint epsilon epsilon_positive epsilon_admissible e
    _ _ _ (physical joint t) c

theorem state_continuous (joint : Bool) : Continuous (state joint) :=
  continuous_pi fun c ↦ (smooth joint c).continuous

theorem forcing_continuous (joint : Bool) : Continuous (forcing joint) := by
  have hc (c : Coord) : Continuous (fun t ↦ state joint t c) := (smooth joint c).continuous
  apply continuous_pi
  intro c
  rcases c with ⟨i,j⟩ | (i | (⟨i,b,a⟩ | ⟨i,l⟩))
  all_goals dsimp only [forcing,explicitDrift,explicitResidual,explicitTarget,explicitInput,
    mindActivity,mindRelation,mindValue,mindTrace,Saturation.ratio,Saturation.magnitude]
  all_goals fun_prop (disch := intro x; exact ne_of_gt (by positivity))

def loading (e : ℝ) (he : 0 < e) : (Sources → ℝ) ≃L[ℝ] (Sources → ℝ) :=
  (LinearEquiv.smulOfNeZero ℝ (Sources → ℝ) e he.ne').toContinuousLinearEquiv

theorem loading_apply (e : ℝ) (he : 0 < e) (v : Sources → ℝ) (j : Sources) :
    loading e he v j = e*v j := rfl

theorem finite_energy (joint : Bool) (e : ℝ) (he : 0 < e) (j : Sources) :
    MemLp (fun t ↦ AccessibleOutcome.controlDerivative (loading e he)
      (state joint) (forcing joint) t j) 2
        (volume.restrict (Ioc (0:ℝ) (finiteHorizon:ℝ))) := by
  let v : ℝ → State := fun t c ↦ deriv (fun s ↦ state joint s c) t
  have hv : Continuous v := continuous_pi fun c ↦ (smooth joint c).continuous_deriv_one
  let A := (loading e he).symm.toContinuousLinearMap.comp
    (AccessibleOutcome.noisyProjection (Λ := Unit))
  have hc : Continuous (fun t ↦ A (v t-forcing joint t) j) :=
    (continuous_apply j).comp (A.continuous.comp (hv.sub (forcing_continuous joint)))
  obtain ⟨M,hM⟩ := isCompact_Icc.bddAbove_image hc.norm.continuousOn
  apply MemLp.of_bound hc.aestronglyMeasurable M
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  exact hM ⟨t,⟨ht.1.le,ht.2⟩,rfl⟩

def control (joint : Bool) (e : ℝ) (he : 0 < e) :
    Sources → Lp ℝ 2 (volume.restrict (Ioc (0:ℝ) (finiteHorizon:ℝ))) :=
  AccessibleOutcome.controlLp (loading e he) (state joint) (forcing joint)
    (finite_energy joint e he)

def innovation (joint : Bool) : C(HorizonTime (finiteHorizon:ℝ),State) :=
  path joint-ContinuousMap.const _ (start joint epsilon).val-
    horizonPrimitive finiteHorizon.coe_nonneg (forcing joint)
      ((forcing_continuous joint).intervalIntegrable _ _)

theorem loaded_control (joint : Bool) (e : ℝ) (he : 0 < e)
    (t : ℝ≥0) (ht : t ≤ finiteHorizon) :
    AccessibleOutcome.fullLoading (Λ := Unit) (loading e he)
      (fun j ↦ DeterministicBrownianShift.Joint.primitive finiteHorizon (control joint e he) j t) =
        innovation joint ⟨t,t.coe_nonneg,by exact_mod_cast ht⟩ := by
  have h := AccessibleOutcome.loaded_primitive (loading e he) (state joint) (forcing joint)
    (ac joint) ((forcing_continuous joint).intervalIntegrable _ _)
    (finite_energy joint e he) (by
      intro i l
      cases l
      exact Filter.Eventually.of_forall fun s ↦ trace_equation joint i s) t ht
  rw [initial] at h
  exact h

/-- The full proposed path solves its reflected equation under the
constructed innovation; no actual trajectory equation is assumed. -/
theorem controlled_equation (joint : Bool) :
    reflectedForcing finiteHorizon.coe_nonneg mindFloor (forcing joint)
      ((forcing_continuous joint).intervalIntegrable _ _)
      (start joint epsilon).val (innovation joint) = path joint := by
  have hfree : forcingInput finiteHorizon.coe_nonneg (forcing joint)
      ((forcing_continuous joint).intervalIntegrable _ _)
      (start joint epsilon).val (innovation joint) = path joint := by
    ext t c
    change ((start joint epsilon).val+(∫ s in (0:ℝ)..(t:ℝ),forcing joint s)+
      (path joint t-(start joint epsilon).val-(∫ s in (0:ℝ)..(t:ℝ),forcing joint s))) c = _
    simp
  change productReflection mindFloor _ = path joint
  rw [hfree]
  ext t c
  rcases c with ij | (i | (iba | il))
  · rfl
  · have hr : floorRegulator (pathCoordinate (path joint) (.inr (.inl i))) t = 0 :=
      le_antisymm (floorRegulator_le _ t le_rfl (fun s _ ↦
        neg_nonpos.mpr ((physical joint s).1 i))) (floorReflection_nonnegative _ t).1
    change state joint t (.inr (.inl i))+
      floorRegulator (pathCoordinate (path joint) (.inr (.inl i))) t = _
    rw [hr,add_zero]
    rfl
  · rfl
  · rfl

theorem value_control_zero (joint : Bool) (e : ℝ) (he : 0 < e)
    (i : Fin 3) (b : Fin 2) :
    ∀ᵐ t ∂volume.restrict (Ioc (0:ℝ) (finiteHorizon:ℝ)),
      control joint e he (.inr (.inr (i,b,()))) t = 0 := by
  filter_upwards [(finite_energy joint e he (.inr (.inr (i,b,())))).coeFn_toLp] with t ht
  change AccessibleOutcome.controlLp _ _ _ _ _ t = 0
  rw [AccessibleOutcome.controlLp,ht]
  have hh := AccessibleOutcome.loading_controlDerivative (loading e he) (state joint)
    (forcing joint) t (.inr (.inr (i,b,())))
  change e*AccessibleOutcome.controlDerivative (loading e he) (state joint) (forcing joint) t
    (.inr (.inr (i,b,()))) =
      deriv (fun s ↦ state joint s (.inr (.inr (.inl (i,b,()))))) t-
        explicitDrift epsilon (rightInput joint epsilon) holdingFocus (state joint t)
          (.inr (.inr (.inl (i,b,())))) at hh
  rw [value_equation,sub_self] at hh
  exact (mul_eq_zero.mp hh).resolve_left he.ne'

end
end MindFormal.CoholdingCH1.Controls

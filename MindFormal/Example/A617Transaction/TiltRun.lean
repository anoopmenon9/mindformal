import MindFormal.Example.A617Transaction.Clock
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A617Transaction.Symmetric
noncomputable section
open Set ContentPermutation
open scoped NNReal
attribute [local instance] Classical.decEq Classical.propDecidable

variable {H : ℝ}

def tiltedData (D : PhysicalCouplingData H 3 2 Unit (Fin 2))
    (z : C(HorizonTime H,ℝ)) : PhysicalCouplingData H 3 2 Unit (Fin 2) :=
  {D with
    start := ⟨tilt D.start.val (z ⟨0,le_rfl,D.horizon_nonneg⟩),tilt_physical D.start.property _⟩
    driver := ⟨fun t ↦ D.driver t+(z t-z ⟨0,le_rfl,D.horizon_nonneg⟩) • contrastDirection,by fun_prop⟩
    driver_zero := by simp [D.driver_zero]
    driver_trace := by
      intro t i l
      change mindTrace (tilt (D.driver t) _) i l=0
      rw [tilt_trace]
      exact D.driver_trace t i l }

def tiltedPath (D : PhysicalCouplingData H 3 2 Unit (Fin 2))
    (z : C(HorizonTime H,ℝ)) : C(HorizonTime H,PhysicalState 3 2 Unit (Fin 2)) :=
  ⟨fun t ↦ ⟨tilt (D.response D.coupledHistory t) (z t),
    tilt_physical ((physical_response_spec D D.coupledHistory).2.1 t) _⟩,by
      apply Continuous.subtype_mk
      exact (D.response D.coupledHistory).continuous.add (z.continuous.smul continuous_const)⟩

def tiltedHistory (D : PhysicalCouplingData H 3 2 Unit (Fin 2))
    (z : C(HorizonTime H,ℝ)) : ClockHistories 3 := fun c ↦
  ⟨nativeActionHistory ((tiltedData D z).observe (tiltedPath D z) c),
    nativeActionHistory_chronological _⟩

/-- Adding a continuous value forcing commutes with the ordinary activity floor. -/
theorem reflection_tilt (f : C(HorizonTime H,Coord → ℝ)) (z : C(HorizonTime H,ℝ)) :
    productReflection mindFloor ⟨fun t ↦ tilt (f t) (z t),by unfold tilt; fun_prop⟩=
      ⟨fun t ↦ tilt (productReflection mindFloor f t) (z t),by unfold tilt; fun_prop⟩ := by
  apply ContinuousMap.ext
  intro t
  funext c
  by_cases hc : mindFloor c=true
  · have hz : contrastDirection c=0 := by
      rcases c with ij | (i | (iba | il)) <;> simp_all [mindFloor,contrastDirection]
    have hp : pathCoordinate (⟨fun t ↦ tilt (f t) (z t),by unfold tilt; fun_prop⟩ : C(HorizonTime H,Coord → ℝ)) c=
        pathCoordinate f c := by
      ext s
      simp [pathCoordinate,tilt,hz]
    simpa only [productReflection,ContinuousMap.pi_eval,hc,ite_true,
      ContinuousMap.coe_mk,tilt,Pi.add_apply,Pi.smul_apply,smul_eq_mul,hz,mul_zero,add_zero]
      using congrArg (fun p ↦ floorReflection p t) hp
  · simp [productReflection,hc,pathCoordinate,tilt]

/-- A value tilt of the full solved path solves the modified original
I/II/III/D4 equation. Native input and pulse equality are supplied only here;
the consumer below derives both from its own clocks. -/
theorem tilted_fixed {ε : ℝ} (D : PhysicalCouplingData H 3 2 Unit (Fin 2))
    (hd : D.data=(mind ε).drift) (z : C(HorizonTime H,ℝ))
    (hs : ∀ t, state swap (D.response D.coupledHistory t)=D.response D.coupledHistory t)
    (hu : ∀ t ∈ Icc 0 H, (tiltedData D z).world.input (tiltedHistory D z false).val t=
      D.world.input (D.coupledHistory false).val t)
    (hq : historyPulse ((tiltedData D z).pause true) (tiltedHistory D z true).val=
      historyPulse (D.pause true) (D.coupledHistory true).val) :
    PhysicalFixedSolution D.horizon_nonneg D.data
      ((tiltedData D z).world.input (tiltedHistory D z false).val)
      (historyPulse ((tiltedData D z).pause true) (tiltedHistory D z true).val)
      (tiltedData D z).start.val (tiltedData D z).driver
      (physicalPathValue (tiltedPath D z)) := by
  let f₀ := fun t ↦ assembledDrift D.data (D.world.input (D.coupledHistory false).val t)
    (historyPulse (D.pause true) (D.coupledHistory true).val t)
    ((D.response D.coupledHistory).IccExtend D.horizon_nonneg t)
  let f₁ := fun t ↦ assembledDrift D.data
    ((tiltedData D z).world.input (tiltedHistory D z false).val t)
    (historyPulse ((tiltedData D z).pause true) (tiltedHistory D z true).val t)
    ((physicalPathValue (tiltedPath D z)).IccExtend D.horizon_nonneg t)
  have he : EqOn f₁ f₀ (Icc 0 H) := by
    intro t ht
    dsimp only [f₁,f₀]
    rw [hu t ht,hq,ContinuousMap.coe_IccExtend,ContinuousMap.coe_IccExtend,
      Set.IccExtend_of_mem _ _ ht,Set.IccExtend_of_mem _ _ ht,hd]
    exact tilt_drift _ _ (hs ⟨t,ht⟩) _ _
  have hi₀ : IntervalIntegrable f₀ MeasureTheory.volume 0 H := (physical_response_spec D D.coupledHistory).2.2.choose
  have hi₁ : IntervalIntegrable f₁ MeasureTheory.volume 0 H := hi₀.congr (fun t ht ↦
    (he ⟨(uIoc_of_le D.horizon_nonneg ▸ ht).1.le,(uIoc_of_le D.horizon_nonneg ▸ ht).2⟩).symm)
  let free := forcingInput D.horizon_nonneg f₁ hi₁ (tiltedData D z).start.val (tiltedData D z).driver
  have hfree : free=⟨fun t ↦ tilt (D.freePath D.coupledHistory t) (z t),by unfold tilt; fun_prop⟩ := by
    ext t c
    have hi : (∫ s in (0:ℝ)..(t:ℝ),f₁ s)=(∫ s in (0:ℝ)..(t:ℝ),f₀ s) := by
      apply intervalIntegral.integral_congr
      intro s hs'
      rw [uIcc_of_le t.property.1] at hs'
      exact he ⟨hs'.1,hs'.2.trans t.property.2⟩
    change (tilt D.start.val (z ⟨0,le_rfl,D.horizon_nonneg⟩) +
      (∫ s in (0:ℝ)..(t:ℝ),f₁ s)+(D.driver t+
      (z t-z ⟨0,le_rfl,D.horizon_nonneg⟩) • contrastDirection)) c=
        tilt (D.start.val+(∫ s in (0:ℝ)..(t:ℝ),f₀ s)+D.driver t) (z t) c
    rw [hi]
    simp only [tilt,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    ring
  refine ⟨?_,fun t ↦ (tiltedPath D z t).property,hi₁,?_⟩
  · change tilt (D.response D.coupledHistory ⟨0,le_rfl,D.horizon_nonneg⟩) _=tilt D.start.val _
    rw [(physical_response_spec D D.coupledHistory).1]
  · change productReflection mindFloor free=physicalPathValue (tiltedPath D z)
    rw [hfree,reflection_tilt,physical_response_reflected D D.coupledHistory]
    rfl

end
end MindFormal.A617Transaction.Symmetric

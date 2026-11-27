import MindFormal.Example.CompanionExchange.MeanSupportNative
import MindFormal.Run.PhysicalSolverMeasurability

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.CompanionExchange.MeanSupport
noncomputable section
open Set MeasureTheory PageReductions
open scoped NNReal

abbrev State := MindState (Fin 1) 2 Unit Unit

/-- This projection is used only to identify the autonomous subsystem.
The actual native model still has its original nonzero value loading. -/
def eraseValues : State →L[ℝ] State :=
  ContinuousLinearMap.pi fun c ↦ match c with
    | .inr (.inr (.inl _)) => 0
    | _ => ContinuousLinearMap.proj c

theorem eraseValues_activity (z : State) (i : Fin 1) :
    mindActivity (eraseValues z) i = mindActivity z i := rfl

theorem eraseValues_trace (z : State) (i : Fin 1) (l : Unit) :
    mindTrace (eraseValues z) i l = mindTrace z i l := rfl

theorem eraseValues_value (z : State) (i : Fin 1) (d : Fin 2) (t : Unit) :
    mindValue (eraseValues z) i d t = 0 := rfl

theorem eraseValues_physical {z : State} (hz : PhysicalMindState z) :
    PhysicalMindState (eraseValues z) := hz

def physicalErase : C(PhysicalState 1 2 Unit Unit, PhysicalState 1 2 Unit Unit) :=
  ⟨fun z ↦ ⟨eraseValues z.val,eraseValues_physical z.property⟩,
    (eraseValues.continuous.comp continuous_subtype_val).subtype_mk _⟩

/-- Constant gain, value-independent D and zero delivery close the entire
W/x/r writer while leaving the full III writer in the original model. -/
theorem eraseValues_drift (singular : Bool) (q : Fin 1 → ℝ) (z : State) :
    assembledDrift (mind singular).drift 0 q (eraseValues z) =
      eraseValues (assembledDrift (mind singular).drift 0 q z) := by
  funext c
  rcases c with ij | (i | (iba | il))
  · rfl
  · rfl
  · simp [assembledDrift, assembledResidual, mind, NativeBit.mind, parameters,
      EquationInstance.drift, mindValue, eraseValues]
  · rfl

theorem focus_guard_invariant (singular : Bool) (z : PhysicalState 1 2 Unit Unit) :
    (mind singular).reads.guards true (physicalErase z) =
      (mind singular).reads.guards true z := rfl

theorem focus_score_invariant (singular : Bool) (z : PhysicalState 1 2 Unit Unit) :
    (mind singular).reads.scores true (physicalErase z) =
      (mind singular).reads.scores true z := rfl

def erasePath {H : ℝ} (x : C(HorizonTime H, State)) : C(HorizonTime H, State) :=
  ⟨fun t ↦ eraseValues (x t),eraseValues.continuous.comp x.continuous⟩

theorem erase_reflection {H : ℝ} (x : C(HorizonTime H, State)) :
    erasePath (productReflection mindFloor x) = productReflection mindFloor (erasePath x) := by
  ext t c
  rcases c with ij | (i | (iba | il))
  · rfl
  · congr 1
  · rfl
  · rfl

theorem erase_forcing {H : ℝ} (hH : 0 ≤ H) (f : ℝ → State)
    (hf : IntervalIntegrable f volume 0 H) (a : State) (w : C(HorizonTime H, State)) :
    erasePath (reflectedForcing hH mindFloor f hf a w) =
      reflectedForcing hH mindFloor (fun s ↦ eraseValues (f s))
        ⟨eraseValues.integrable_comp hf.1,eraseValues.integrable_comp hf.2⟩
        (eraseValues a) (erasePath w) := by
  rw [reflectedForcing,erase_reflection]
  apply congrArg (productReflection mindFloor)
  ext t c
  have hi := hf.mono_set (by
    rw [uIcc_of_le t.property.1,uIcc_of_le hH]
    exact Icc_subset_Icc le_rfl t.property.2)
  have he := eraseValues.intervalIntegral_comp_comm hi
  change eraseValues (a + (∫ s in (0 : ℝ)..(t : ℝ),f s) + w t) c =
    (eraseValues a + (∫ s in (0 : ℝ)..(t : ℝ),eraseValues (f s)) + eraseValues (w t)) c
  rw [map_add,map_add,he]

/-- Projection of an actual fixed-history solution satisfies the original
physical equation with projected additive driver. No successful path,
support property or Gaussian law is assumed. -/
theorem erase_fixed_solution {H : ℝ} (hH : 0 ≤ H) (singular : Bool)
    (q : ℝ → Fin 1 → ℝ) (a : State) (w x : C(HorizonTime H, State))
    (hx : PhysicalFixedSolution hH (mind singular).drift (fun _ ↦ 0) q a w x) :
    PhysicalFixedSolution hH (mind singular).drift (fun _ ↦ 0) q
      (eraseValues a) (erasePath w) (erasePath x) := by
  obtain ⟨h0,hphys,hi,he⟩ := hx
  refine ⟨congrArg eraseValues h0,fun t ↦ eraseValues_physical (hphys t),?_,?_⟩
  · exact IntervalIntegrable.congr_ae
      (⟨eraseValues.integrable_comp hi.1,eraseValues.integrable_comp hi.2⟩ :
        IntervalIntegrable (fun s ↦ eraseValues
          (assembledDrift (mind singular).drift 0 (q s) (x.IccExtend hH s))) volume 0 H)
      (.of_forall fun s ↦ (eraseValues_drift singular (q s) (x.IccExtend hH s)).symm)
  · have hh := congrArg erasePath he
    rw [erase_forcing] at hh
    convert hh using 1
    congr 1
    funext s
    exact eraseValues_drift singular (q s) (x.IccExtend hH s)

end
end MindFormal.CompanionExchange.MeanSupport

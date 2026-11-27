import MindFormal.Run.PhysicalCoupledAssembly
import MindFormal.Run.PhysicalNonexplosion
set_option linter.style.header false

namespace MindFormal
noncomputable section
open Set MeasureTheory
open scoped BigOperators

variable {H : ℝ} {N n : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ]

/-- 02.12: every scalar coordinate of the actual physical response
satisfies its original drift integral plus its specified additive innovation
and exactly the activity-floor push. The complete physical constant-amplitude
data, valid prescribed histories and t in [0,H] are the only assumptions.
The finite coordinate projection commutes with the Bochner integral; no
coordinate equation is supplied as a premise. Native assembly supplies h. -/
theorem physical_response_coordinate (D : PhysicalCouplingData H N n T Λ)
    (h : ClockHistories N) (t : HorizonTime H) (j : CoordinateIndex (Fin N) n T Λ) :
    D.response h t j = D.start.val j +
      (∫ s in (0 : ℝ)..(t : ℝ),
        assembledDrift D.data (D.world.input (h false).val s)
          (historyPulse (D.pause true) (h true).val s)
          ((D.response h).IccExtend D.horizon_nonneg s) j) + D.driver t j +
      if mindFloor j then floorRegulator (pathCoordinate (D.freePath h) j) t else 0 := by
  let f := fun s ↦ assembledDrift D.data (D.world.input (h false).val s)
    (historyPulse (D.pause true) (h true).val s)
    ((D.response h).IccExtend D.horizon_nonneg s)
  have hi : IntervalIntegrable f volume 0 t := (physical_response_spec D h).2.2.choose.mono_set
    (by rw [uIcc_of_le t.property.1,uIcc_of_le D.horizon_nonneg]
        exact Icc_subset_Icc le_rfl t.property.2)
  let proj : MindState (Fin N) n T Λ →L[ℝ] ℝ := ContinuousLinearMap.proj j
  have hc := proj.intervalIntegral_comp_comm hi
  change (∫ s in (0 : ℝ)..(t : ℝ), f s j) = (∫ s in (0 : ℝ)..(t : ℝ), f s) j at hc
  have he := congrArg (fun x : C(HorizonTime H, MindState (Fin N) n T Λ) ↦ x t j)
    (physical_response_reflected D h)
  cases hj : mindFloor j
  · change (if mindFloor j = true then floorReflection (pathCoordinate (D.freePath h) j)
      else pathCoordinate (D.freePath h) j) t = _ at he
    rw [hj] at he
    change D.start.val j + (∫ s in (0 : ℝ)..(t : ℝ), f s) j + D.driver t j = _ at he
    simp only [Bool.false_eq_true, ite_false, add_zero]
    rw [← hc] at he
    exact he.symm
  · change (if mindFloor j = true then floorReflection (pathCoordinate (D.freePath h) j)
      else pathCoordinate (D.freePath h) j) t = _ at he
    rw [hj] at he
    change D.start.val j + (∫ s in (0 : ℝ)..(t : ℝ), f s) j + D.driver t j +
      floorRegulator (pathCoordinate (D.freePath h) j) t = _ at he
    simp only [ite_true]
    rw [← hc] at he
    exact he.symm

/-- 02.12, I: the actual activity equation and its constructed regulator.
Full physical constant-amplitude data, valid histories, an activity label and
a horizon time suffice. The complete self-including input/pool and the actual
history pulse are retained by assembledInputs; no target or reflection term
is dropped. Native assembly supplies the histories of the coupled run. -/
theorem physical_response_activity (D : PhysicalCouplingData H N n T Λ)
    (h : ClockHistories N) (t : HorizonTime H) (i : Fin N) :
    mindActivity (D.response h t) i = mindActivity D.start.val i +
      (∫ s in (0 : ℝ)..(t : ℝ), D.data.activity.ν *
        (normalizedTarget D.data.activity.σ D.data.activity.g
          (assembledInputs D.data (D.world.input (h false).val s)
            (historyPulse (D.pause true) (h true).val s)
            ((D.response h).IccExtend D.horizon_nonneg s)) i -
          mindActivity ((D.response h).IccExtend D.horizon_nonneg s) i)) +
      mindActivity (D.driver t) i + D.regulator h t i := by
  exact physical_response_coordinate D h t (.inr (.inl i))

end
end MindFormal

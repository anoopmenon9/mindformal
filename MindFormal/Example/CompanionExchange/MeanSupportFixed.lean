import MindFormal.Example.CompanionExchange.MeanSupportAutonomy
import MindFormal.Tools.CompanionExchange.NormalFloor
import MindFormal.Run.A640SharedReports.OriginalCoordinates
import MindFormal.Run.A678NativeEncounter.Group

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.CompanionExchange.MeanSupport
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld CountableContinuationRepair
open CountableScopeRepair
open scoped NNReal

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 mΩ} [ℱ.IsRightContinuous]
  {singular : Bool} {B : Coord → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  {r : PrimitiveGroup.NativeContinuation (group singular) hB}

def nativeHorizon (L : r.Regulator) (H : ℝ≥0) (ω : Ω) : C(HorizonTime H, State) :=
  onHorizon (H := H) (nativePath (complete L) () ω)

/-- The installed native floor equation is an actual physical fixed
solution on every finite horizon, with its original coordinate innovation. -/
theorem native_fixed (L : r.Regulator) (H : ℝ≥0) : ∀ᵐ ω ∂μ,
    ∃ w : C(HorizonTime H, State),
      (∀ t c, w t c = CompleteProjection.coordinateInnovation (complete L) () c
        ⟨t, t.property.1⟩ ω) ∧
      PhysicalFixedSolution H.coe_nonneg (mind singular).drift (fun _ ↦ 0)
        (fun s ↦ r.rawMode s.toNNReal ω ()) start.val w (nativeHorizon L H ω) := by
  filter_upwards [A678NativeEncounter.floor_representation (complete L) (floor_only L) () H,
    r.initial, r.physical] with ω h h0 hphys
  obtain ⟨hf, w, p, hw, he, _⟩ := h
  have hstart : (complete L).observed.path () 0 ω = start.val := h0 ()
  let f := fun s : ℝ ↦ assembledDrift (mind singular).drift 0
    (r.rawMode s.toNNReal ω ()) ((nativeHorizon L H ω).IccExtend H.coe_nonneg s)
  have hc : EqOn (nativeWriter (complete L) () ω) f (Icc 0 (H : ℝ)) := by
    intro s hs
    dsimp only [f]
    rw [show (nativeHorizon L H ω).IccExtend H.coe_nonneg s = nativeHorizon L H ω ⟨s, hs⟩
      from Set.IccExtend_val H.coe_nonneg (nativeHorizon L H ω) ⟨s, hs⟩]
    have ht : s.toNNReal = (⟨s, hs.1⟩ : ℝ≥0) := by
      ext
      exact Real.coe_toNNReal s hs.1
    change assembledDrift (mind singular).drift (r.rawInput s.toNNReal ω ())
      (r.rawMode s.toNNReal ω ()) (r.path () s.toNNReal ω) =
        assembledDrift (mind singular).drift 0 (r.rawMode s.toNNReal ω ())
          (r.path () ⟨s, hs.1⟩ ω)
    rw [native_input_zero, ht]
    rfl
  have hi : IntervalIntegrable f volume 0 H := (intervalIntegrable_congr (by
    intro s hs
    apply hc
    rw [uIoc_of_le H.coe_nonneg] at hs
    exact ⟨hs.1.le, hs.2⟩)).mp hf
  refine ⟨w, hw, ?_, ?_, hi, ?_⟩
  · change r.path () 0 ω = start.val
    exact h0 ()
  · intro t
    exact hphys () ⟨t, t.property.1⟩
  · have hh := normal_eq_productReflection p
      (forcingInput H.coe_nonneg (nativeWriter (complete L) () ω) hf
        ((complete L).observed.path () 0 ω) w) he
    rw [hstart] at hh
    apply (reflectedForcing_congr_on H.coe_nonneg mindFloor f
      (nativeWriter (complete L) () ω) hi hf start.val w (fun _ hs ↦ (hc hs).symm)).trans
    exact hh.symm

end
end MindFormal.CompanionExchange.MeanSupport

import MindFormal.Equations.CompanionNoisePilot.GrainMaps
import MindFormal.Tools.CompanionNoisePilot.ScaledFloor
import MindFormal.Run.AssembledContinuation
set_option linter.style.header false

namespace MindFormal.CompanionNoisePilot
noncomputable section

/-- The lift commutes with the entire ordinary reflection operator. Values
and relations are unreflected, and only the synchronized activity is scaled. -/
theorem grain_reflection {H : ℝ} (p : C(HorizonTime H, CoarseGrain))
    (t : HorizonTime H) :
    productReflection mindFloor
      ((⟨grainLift,grainLift.continuous⟩ : C(CoarseGrain,FineGrain)).comp p) t =
      grainLift (productReflection mindFloor p t) := by
  funext c
  rcases c with ij | (i | (iba | il))
  · simp [productReflection, mindFloor, pathCoordinate, grainFactor, grainSource]
  · have hp : pathCoordinate
        ((⟨grainLift,grainLift.continuous⟩ : C(CoarseGrain,FineGrain)).comp p)
        (.inr (.inl i)) = (1 / 2 : ℝ) • pathCoordinate p (.inr (.inl 0)) := by
      ext s
      simp [pathCoordinate, grainFactor, grainSource]
    simpa [productReflection, mindFloor, grainFactor, grainSource, hp] using
      scaled_floor_reflection (pathCoordinate p (.inr (.inl 0))) (1 / 2)
        (by norm_num) t
  · rcases iba with ⟨i,h,a⟩
    simp [productReflection, mindFloor, pathCoordinate, grainFactor, grainSource]
  · simp [productReflection, mindFloor, pathCoordinate, grainFactor, grainSource]

end
end MindFormal.CompanionNoisePilot

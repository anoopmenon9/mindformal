import MindFormal.Tools.PathwiseContinuation
set_option linter.style.header false

/-!
02.12: restriction and restart of the ordinary floor map. The driver is
continuous and additive; stochastic applications have constant amplitudes.
Restart preserves the accumulated regulator and starts its new increment at
zero. These identities precede, and do not assume, a coupled native run.
-/

namespace MindFormal
noncomputable section
open Set MeasureTheory

/-- 02.12: embed a shorter nonnegative horizon into its ambient horizon. -/
def prefixTime {H : ℝ} (a : HorizonTime H) : C(HorizonTime (a : ℝ), HorizonTime H) :=
  ⟨fun t ↦ ⟨t, t.property.1, t.property.2.trans a.property.2⟩, by fun_prop⟩

/-- 02.12: restriction of a continuous path to the closed prefix ending at a. -/
def prefixPath {H : ℝ} {E : Type*} [TopologicalSpace E]
    (a : HorizonTime H) (f : C(HorizonTime H, E)) : C(HorizonTime (a : ℝ), E) :=
  f.comp (prefixTime a)

/-- 02.12: restriction commutes with the scalar floor regulator. For any
continuous free path, any prefix endpoint a and any time in that prefix, the
running push agrees with the ambient push, independently of the future path. -/
theorem floorRegulator_prefix {H : ℝ} (a : HorizonTime H)
    (f : C(HorizonTime H, ℝ)) (t : HorizonTime (a : ℝ)) :
    floorRegulator (prefixPath a f) t = floorRegulator f (prefixTime a t) := by
  apply le_antisymm
  · apply floorRegulator_le _ _ (floorReflection_nonnegative f _).1
    intro s hs
    exact (le_max_left _ _).trans (floorRegulator_ge f _ _ hs)
  · apply floorRegulator_le _ _ (floorReflection_nonnegative (prefixPath a f) t).1
    intro s hs
    let s' : HorizonTime (a : ℝ) := ⟨s, s.property.1, hs.trans t.property.2⟩
    exact (le_max_left _ _).trans (floorRegulator_ge (prefixPath a f) s' t hs)

/-- 02.12: product reflection of any continuous free path commutes with
restriction to a closed prefix, for every coordinate mask. This is a pathwise
constant-additive-driver identity; no solution or record compatibility is assumed. -/
theorem productReflection_prefix {H : ℝ} {I : Type*} (a : HorizonTime H)
    (reflect : I → Bool) (f : C(HorizonTime H, I → ℝ)) :
    productReflection reflect (prefixPath a f) = prefixPath a (productReflection reflect f) := by
  ext t i
  cases hi : reflect i
  · simp [productReflection, hi, prefixPath, pathCoordinate]
  · change (if reflect i = true then floorReflection (pathCoordinate (prefixPath a f) i)
        else pathCoordinate (prefixPath a f) i) t =
      (if reflect i = true then floorReflection (pathCoordinate f i)
        else pathCoordinate f i) (prefixTime a t)
    rw [ite_eq_left hi, ite_eq_left hi]
    change (prefixPath a f) t i + floorRegulator (pathCoordinate (prefixPath a f) i) t =
      f (prefixTime a t) i + floorRegulator (pathCoordinate f i) (prefixTime a t)
    exact congrArg (fun k ↦ f (prefixTime a t) i + k)
      (floorRegulator_prefix a (pathCoordinate f i) t)

end
end MindFormal

import MindFormal.Tools.Skorokhod
set_option linter.style.header false

/-! The actual nonzero-time restart of the zero-floor Skorokhod map. -/

namespace MindFormal
noncomputable section
open Set

def shiftTime {H : ℝ} (s : HorizonTime H) : C(HorizonTime (H - s), HorizonTime H) :=
  ⟨fun t ↦ ⟨s + t, add_nonneg s.2.1 t.2.1, by linarith [t.2.2]⟩, by fun_prop⟩

def shiftPath {H : ℝ} {E : Type*} [TopologicalSpace E] (s : HorizonTime H)
    (f : C(HorizonTime H, E)) : C(HorizonTime (H - s), E) := f.comp (shiftTime s)

/-- After time `s`, the new free input is the old input plus its accumulated floor regulator.
Equivalently, start at the reflected state at `s` and add the future free-input increments. -/
def floorRestartInput {H : ℝ} (s : HorizonTime H) (f : C(HorizonTime H, ℝ)) :
    C(HorizonTime (H - s), ℝ) :=
  shiftPath s f + ContinuousMap.const _ (floorRegulator f s)

theorem floorRestartInput_eq {H : ℝ} (s : HorizonTime H) (f : C(HorizonTime H, ℝ))
    (t : HorizonTime (H - s)) :
    floorRestartInput s f t = floorReflection f s + (f (shiftTime s t) - f s) := by
  change f (shiftTime s t) + floorRegulator f s = f s + floorRegulator f s + _
  ring

/-- The restarted regulator is exactly the old regulator's increment after the restart time. -/
theorem floorRegulator_shift {H : ℝ} (s : HorizonTime H) (f : C(HorizonTime H, ℝ))
    (t : HorizonTime (H - s)) :
    floorRegulator (floorRestartInput s f) t =
      floorRegulator f (shiftTime s t) - floorRegulator f s := by
  have hst : s ≤ shiftTime s t := by change (s : ℝ) ≤ s + t; linarith [t.2.1]
  have hmono := floorRegulator_monotone f hst
  apply le_antisymm
  · apply floorRegulator_le _ _ (sub_nonneg.mpr hmono)
    intro u hut
    have hu : shiftTime s u ≤ shiftTime s t := by
      change (s : ℝ) + u ≤ s + t
      exact add_le_add le_rfl (show (u : ℝ) ≤ t from hut)
    have h := (le_max_left _ _).trans (floorRegulator_ge f _ _ hu)
    change -(f (shiftTime s u) + floorRegulator f s) ≤ _
    linarith
  · have hb : floorRegulator f (shiftTime s t) ≤
        floorRegulator f s + floorRegulator (floorRestartInput s f) t := by
      apply floorRegulator_le _ _ (add_nonneg (floorReflection_nonnegative f s).1
        (floorReflection_nonnegative (floorRestartInput s f) t).1)
      intro u hut
      by_cases hus : u ≤ s
      · have hu := (le_max_left _ _).trans (floorRegulator_ge f u s hus)
        linarith [(floorReflection_nonnegative (floorRestartInput s f) t).1]
      · let v : HorizonTime (H - s) := ⟨u - s, sub_nonneg.mpr (le_of_not_ge hus), by
          linarith [u.2.2]⟩
        have hvt : v ≤ t := by change (u : ℝ) - s ≤ t; change (u : ℝ) ≤ s + t at hut; linarith
        have hev : shiftTime s v = u := by apply Subtype.ext; change (s : ℝ) + (u - s) = u; ring
        have hv := (le_max_left _ _).trans
          (floorRegulator_ge (floorRestartInput s f) v t hvt)
        change -(f (shiftTime s v) + floorRegulator f s) ≤ _ at hv
        rw [hev] at hv
        linarith
    linarith

/-- Reflection commutes with a nonzero-time restart from the actual entering reflected state. -/
theorem floorReflection_shift {H : ℝ} (s : HorizonTime H) (f : C(HorizonTime H, ℝ)) :
    floorReflection (floorRestartInput s f) = shiftPath s (floorReflection f) := by
  ext t
  change (f (shiftTime s t) + floorRegulator f s) +
    floorRegulator (floorRestartInput s f) t = f (shiftTime s t) + floorRegulator f (shiftTime s t)
  rw [floorRegulator_shift]
  ring

/-- Restart a vector input from its actual reflected state, with future input increments.
The mask may reflect any subset of coordinates and retains every signed coordinate. -/
def productRestartInput {H : ℝ} {I : Type*} (reflect : I → Bool)
    (s : HorizonTime H) (f : C(HorizonTime H, I → ℝ)) :
    C(HorizonTime (H - s), I → ℝ) :=
  shiftPath s f + ContinuousMap.const _ (productReflection reflect f s - f s)

/-- The zero-floor product reflection used by the native run commutes with restarting from
the entering reflected state. This is pathwise, so the chosen time may later depend on the path. -/
theorem productReflection_shift {H : ℝ} {I : Type*} (reflect : I → Bool)
    (s : HorizonTime H) (f : C(HorizonTime H, I → ℝ)) :
    productReflection reflect (productRestartInput reflect s f) =
      shiftPath s (productReflection reflect f) := by
  ext t i
  cases hi : reflect i
  · simp [productReflection, productRestartInput, shiftPath, pathCoordinate, hi]
  · have he : pathCoordinate (productRestartInput reflect s f) i =
        floorRestartInput s (pathCoordinate f i) := by
      ext u
      simp [pathCoordinate, productRestartInput, productReflection, floorRestartInput,
        shiftPath, hi, floorReflection, floorRegulatorCM]
    have h := congrArg (fun p ↦ p t) (floorReflection_shift s (pathCoordinate f i))
    rw [← he] at h
    simpa [productReflection, hi, shiftPath] using h

end
end MindFormal

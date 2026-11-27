import MindFormal.Tools.ReflectedPaths
set_option linter.style.header false

/-! The minimal product reflection commutes with restriction of the
physical horizon. The statement compares the actual running regulators. -/

namespace MindFormal.GroupsWorld
noncomputable section
open Set
open scoped NNReal

variable {I : Type*} [Fintype I]

omit [Fintype I] in
theorem floorRegulator_horizon (p : ℝ≥0 → I → ℝ) (hp : Continuous p)
    (S T u : ℝ≥0) (huS : u ≤ S) (huT : u ≤ T) (i : I) :
    floorRegulator (pathCoordinate (toHorizon S p hp) i) (horizonPoint S u) =
      floorRegulator (pathCoordinate (toHorizon T p hp) i) (horizonPoint T u) := by
  have hle (S T : ℝ≥0) (huS : u ≤ S) (huT : u ≤ T) :
      floorRegulator (pathCoordinate (toHorizon S p hp) i) (horizonPoint S u) ≤
        floorRegulator (pathCoordinate (toHorizon T p hp) i) (horizonPoint T u) := by
    apply floorRegulator_le _ _ (floorReflection_nonnegative _ _).1
    intro s hs
    have hsu : Real.toNNReal s ≤ u := by
      apply Real.toNNReal_le_iff_le_coe.mpr
      have hs' : (s : ℝ) ≤ ((min u S : ℝ≥0) : ℝ) := hs
      simpa only [min_eq_left huS] using hs'
    have hst : horizonPoint T (Real.toNNReal s) ≤ horizonPoint T u := by
      change ((min (Real.toNNReal s) T : ℝ≥0) : ℝ) ≤ (min u T : ℝ≥0)
      exact_mod_cast min_le_min hsu le_rfl
    have hg := floorRegulator_ge (pathCoordinate (toHorizon T p hp) i)
      (horizonPoint T (Real.toNNReal s)) (horizonPoint T u) hst
    have hv : pathCoordinate (toHorizon T p hp) i
        (horizonPoint T (Real.toNNReal s)) =
        pathCoordinate (toHorizon S p hp) i s := by
      change p (Real.toNNReal ((min (Real.toNNReal s) T : ℝ≥0) : ℝ)) i =
        p (Real.toNNReal s) i
      rw [Real.toNNReal_coe, min_eq_left (hsu.trans huT)]
    exact (le_max_left _ _).trans (hv ▸ hg)
  exact le_antisymm (hle S T huS huT) (hle T S huT huS)

theorem reflectPath_floor_horizon (mask : I → Bool) {p : ℝ≥0 → I → ℝ}
    (hp : Continuous p) {S T : ℝ≥0} (hST : S ≤ T) (t : ℝ≥0) :
    reflectPath (.floor mask) S p t =
      reflectPath (.floor mask) T p (min t S) := by
  rw [reflectPath_of_continuous _ _ hp, reflectPath_of_continuous _ _ hp]
  funext i
  have hbase : toHorizon S p hp (horizonPoint S t) =
      toHorizon T p hp (horizonPoint T (min t S)) := by
    rw [toHorizon_horizonPoint, toHorizon_horizonPoint,
      min_eq_left ((min_le_right t S).trans hST)]
  have hpoint : horizonPoint S t = horizonPoint S (min t S) := by
    apply Subtype.ext
    simp only [horizonPoint, min_assoc, min_self]
  cases hi : mask i
  · simpa [PathReflection.floor, productReflection, hi, pathCoordinate] using congrFun hbase i
  · have hreg : floorRegulator (pathCoordinate (toHorizon S p hp) i) (horizonPoint S t) =
        floorRegulator (pathCoordinate (toHorizon T p hp) i) (horizonPoint T (min t S)) := by
      rw [hpoint]
      exact floorRegulator_horizon p hp S T (min t S) (min_le_right t S)
        ((min_le_right t S).trans hST) i
    simpa [PathReflection.floor, productReflection, hi, floorReflection, floorRegulatorCM,
      pathCoordinate] using congrArg₂ (fun x y : ℝ ↦ x + y) (congrFun hbase i) hreg

end
end MindFormal.GroupsWorld

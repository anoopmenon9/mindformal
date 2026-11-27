import MindFormal.Tools.GroupsWorld.RegulatorIntegral
import MindFormal.Tools.ReflectedPaths
set_option linter.style.header false

/-! The actual minimal product-floor push, including its singular
finite-variation term and its zero contribution to coordinate energy. -/

namespace MindFormal.GroupsWorld
noncomputable section
open Set Filter
open scoped NNReal Topology

variable {I : Type*}

def floorPush (T : ℝ≥0) (mask : I → Bool) (p : ℝ≥0 → I → ℝ)
    (t : ℝ≥0) (i : I) : ℝ := by
  classical
  exact if hp : Continuous p then
    if mask i then floorRegulator (pathCoordinate (toHorizon T p hp) i) (horizonPoint T t)
    else 0 else 0

theorem floorPush_continuous (T : ℝ≥0) (mask : I → Bool) (p : ℝ≥0 → I → ℝ) (i : I) :
    Continuous fun t ↦ floorPush T mask p t i := by
  classical
  by_cases hp : Continuous p
  · by_cases hi : mask i = true
    · simpa only [floorPush, dite_eq_left hp, ite_eq_left hi, Function.comp_def] using
        (floorRegulator_continuous (pathCoordinate (toHorizon T p hp) i)).comp
          (continuous_horizonPoint T)
    · simpa only [floorPush, dite_eq_left hp, ite_eq_right hi] using
        (continuous_const : Continuous fun _ : ℝ≥0 ↦ (0 : ℝ))
  · simpa only [floorPush, dite_eq_right hp] using
      (continuous_const : Continuous fun _ : ℝ≥0 ↦ (0 : ℝ))

theorem floorPush_monotone (T : ℝ≥0) (mask : I → Bool) (p : ℝ≥0 → I → ℝ) (i : I) :
    Monotone fun t ↦ floorPush T mask p t i := by
  classical
  by_cases hp : Continuous p
  · by_cases hi : mask i = true
    · intro s t hst
      simp only [floorPush, dite_eq_left hp, ite_eq_left hi]
      exact floorRegulator_monotone _ (show horizonPoint T s ≤ horizonPoint T t from
        min_le_min_right T hst)
    · simpa only [floorPush, dite_eq_left hp, ite_eq_right hi] using
        (monotone_const : Monotone fun _ : ℝ≥0 ↦ (0 : ℝ))
  · simpa only [floorPush, dite_eq_right hp] using
      (monotone_const : Monotone fun _ : ℝ≥0 ↦ (0 : ℝ))

theorem floorPush_boundedVariation (T H : ℝ≥0) (mask : I → Bool)
    (p : ℝ≥0 → I → ℝ) (i : I) :
    BoundedVariationOn (fun t ↦ floorPush T mask p t i) (Icc 0 H) := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (floorPush_continuous T mask p i).continuousOn
  exact (floorPush_monotone T mask p i).monotoneOn (Icc 0 H) |>.boundedVariationOn
    (fun s hs ↦ by simpa only [Real.norm_eq_abs] using hC s hs)

variable [Fintype I]

theorem reflectPath_floor_eq (T : ℝ≥0) (mask : I → Bool) {p : ℝ≥0 → I → ℝ}
    (hp : Continuous p) (t : ℝ≥0) (i : I) :
    reflectPath (.floor mask) T p t i = p (min t T) i + floorPush T mask p t i := by
  classical
  rw [reflectPath_of_continuous _ T hp]
  change productReflection mask (toHorizon T p hp) (horizonPoint T t) i = _
  cases hi : mask i <;>
    simp [productReflection, hi, floorPush, hp, floorReflection, floorRegulatorCM,
      pathCoordinate, toHorizon_horizonPoint]

theorem reflectPath_floor_nonneg (T : ℝ≥0) (mask : I → Bool) {p : ℝ≥0 → I → ℝ}
    (hp : Continuous p) {i : I} (hi : mask i = true) (t : ℝ≥0) :
    0 ≤ reflectPath (.floor mask) T p t i := by
  rw [reflectPath_of_continuous _ T hp]
  exact (productReflection_coordinates mask (toHorizon T p hp) (horizonPoint T t) i).1 hi

theorem floorPush_flat (T : ℝ≥0) (mask : I → Bool) {p : ℝ≥0 → I → ℝ}
    (hp : Continuous p) {i : I} (hi : mask i = true) {a b : ℝ≥0}
    (hab : a ≤ b) (hbT : b ≤ T)
    (hpos : ∀ s ∈ Icc a b, 0 < reflectPath (.floor mask) T p s i) :
    floorPush T mask p a i = floorPush T mask p b i := by
  classical
  simp only [floorPush, dite_eq_left hp, ite_eq_left hi]
  apply floorRegulator_flat _ _ _ (show horizonPoint T a ≤ horizonPoint T b from
    min_le_min_right T hab)
  intro s hs
  have haT := hab.trans hbT
  have hsa : a ≤ Real.toNNReal s := by
    rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ s.property.1]
    have hh : (horizonPoint T a : ℝ) ≤ (s : ℝ) := hs.1
    simpa only [horizonPoint, min_eq_left haT] using hh
  have hsb : Real.toNNReal s ≤ b := by
    rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ s.property.1]
    have hh : (s : ℝ) ≤ (horizonPoint T b : ℝ) := hs.2
    simpa only [horizonPoint, min_eq_left hbT] using hh
  have he : horizonPoint T (Real.toNNReal s) = s := by
    apply Subtype.ext
    simp only [horizonPoint, min_eq_left (hsb.trans hbT), Real.coe_toNNReal _ s.property.1]
  have hh := hpos (Real.toNNReal s) ⟨hsa, hsb⟩
  rw [reflectPath_of_continuous _ T hp] at hh
  change 0 < productReflection mask (toHorizon T p hp)
    (horizonPoint T (Real.toNNReal s)) i at hh
  rw [he] at hh
  change 0 < (if mask i then floorReflection (pathCoordinate (toHorizon T p hp) i)
    else pathCoordinate (toHorizon T p hp) i) s at hh
  rwa [ite_eq_left hi] at hh

theorem floorPush_energy_zero (T : ℝ≥0) (mask : I → Bool) {p : ℝ≥0 → I → ℝ}
    (hp : Continuous p) {i : I} (hi : mask i = true) :
    StieltjesParts.localIntegral T (fun s ↦ floorPush T mask p s i)
      (fun s ↦ reflectPath (.floor mask) T p s i) = 0 := by
  apply monotone_stieltjes_zero T _ _ ((floorPush_monotone T mask p i).monotoneOn (Icc 0 T))
    (floorPush_continuous T mask p i).continuousOn
    ((continuous_apply i).comp (continuous_reflectPath (.floor mask) T p)).continuousOn
    (fun s _ ↦ reflectPath_floor_nonneg T mask hp hi s)
  exact fun a b hab hb hpos ↦ floorPush_flat T mask hp hi hab hb hpos

end
end MindFormal.GroupsWorld

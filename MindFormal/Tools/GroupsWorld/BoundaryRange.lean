import MindFormal.Tools.IntervalPushes
set_option linter.style.header false

/-! Arbitrary product ranges are centered at a feasible deterministic point.
Positive widths are retained. The physical reflection constructs both normal
pushes, including ranges which do not contain zero. -/

namespace MindFormal.GroupsWorld
noncomputable section
open Set
open scoped NNReal

structure ProductRange (I : Type*) where
  lower : I → Option ℝ
  upper : I → Option ℝ
  width : ∀ i a b, lower i = some a → upper i = some b → a < b
  anchor : I → ℝ
  anchor_lower : ∀ i a, lower i = some a → a ≤ anchor i
  anchor_upper : ∀ i b, upper i = some b → anchor i ≤ b

namespace ProductRange
variable {I : Type*} (bd : ProductRange I) {H : ℝ}

def Contains (x : I → ℝ) : Prop :=
  ∀ i, (∀ a, bd.lower i = some a → a ≤ x i) ∧
    (∀ b, bd.upper i = some b → x i ≤ b)

def centered : Boundary I where
  lower i := (bd.lower i).map (fun a ↦ a - bd.anchor i)
  upper i := (bd.upper i).map (fun b ↦ b - bd.anchor i)
  lower_nonpos i a ha := by
    rcases Option.map_eq_some_iff.mp ha with ⟨b, hb, rfl⟩
    exact sub_nonpos.mpr (bd.anchor_lower i b hb)
  upper_nonneg i b hb := by
    rcases Option.map_eq_some_iff.mp hb with ⟨a, ha, rfl⟩
    exact sub_nonneg.mpr (bd.anchor_upper i a ha)

theorem centered_width (i : I) (a b : ℝ)
    (ha : bd.centered.lower i = some a) (hb : bd.centered.upper i = some b) : a < b := by
  rcases Option.map_eq_some_iff.mp ha with ⟨a', ha', rfl⟩
  rcases Option.map_eq_some_iff.mp hb with ⟨b', hb', rfl⟩
  exact sub_lt_sub_right (bd.width i a' b' ha' hb') _

def reflection (f : C(HorizonTime H, I → ℝ)) : C(HorizonTime H, I → ℝ) :=
  ContinuousMap.pi fun i ↦ intervalReflection (bd.lower i) (bd.upper i) (pathCoordinate f i)

theorem reflection_mem (f : C(HorizonTime H, I → ℝ)) (t : HorizonTime H) :
    bd.Contains (bd.reflection f t) := fun i ↦
  intervalReflection_mem _ _ (fun a b ha hb ↦ (bd.width i a b ha hb).le) _ t

theorem centered_reflection (f : C(HorizonTime H, I → ℝ)) :
    bd.reflection f = ContinuousMap.const _ bd.anchor +
      bd.centered.reflection (f - ContinuousMap.const _ bd.anchor) := by
  ext t i
  have lower_cancel (a : ℝ) :
      pathCoordinate (f - ContinuousMap.const _ bd.anchor) i -
        ContinuousMap.const _ (a - bd.anchor i) =
      pathCoordinate f i - ContinuousMap.const _ a := by
    ext s
    change (f s i - bd.anchor i) - (a - bd.anchor i) = f s i - a
    ring
  have upper_cancel (b : ℝ) :
      ContinuousMap.const _ (b - bd.anchor i) -
        pathCoordinate (f - ContinuousMap.const _ bd.anchor) i =
      ContinuousMap.const _ b - pathCoordinate f i := by
    ext s
    change (b - bd.anchor i) - (f s i - bd.anchor i) = b - f s i
    ring
  cases hl : bd.lower i with
  | none =>
    cases hu : bd.upper i with
    | none =>
      change intervalReflection _ _ _ t = bd.anchor i + intervalReflection _ _ _ t
      simp only [centered, hl, hu, Option.map_none, intervalReflection]
      change f t i = bd.anchor i + (f t i - bd.anchor i)
      ring
    | some b =>
      change intervalReflection _ _ _ t = bd.anchor i + intervalReflection _ _ _ t
      simp only [centered, hl, hu, Option.map_none, Option.map_some, intervalReflection]
      rw [upper_cancel]
      change b - floorReflection _ t = bd.anchor i + (b - bd.anchor i - floorReflection _ t)
      ring
  | some a =>
    cases hu : bd.upper i with
    | none =>
      change intervalReflection _ _ _ t = bd.anchor i + intervalReflection _ _ _ t
      simp only [centered, hl, hu, Option.map_none, Option.map_some, intervalReflection]
      rw [lower_cancel]
      change a + floorReflection _ t = bd.anchor i + (a - bd.anchor i + floorReflection _ t)
      ring
    | some b =>
      change intervalReflection _ _ _ t = bd.anchor i + intervalReflection _ _ _ t
      simp only [centered, hl, hu, Option.map_some, intervalReflection]
      rw [lower_cancel, show b - bd.anchor i - (a - bd.anchor i) = b - a by ring]
      change a + capMap _ _ t = bd.anchor i + (a - bd.anchor i + capMap _ _ t)
      ring

theorem separate_pushes (hH : 0 ≤ H) (f : C(HorizonTime H, I → ℝ))
    (hstart : bd.Contains (f ⟨0, le_rfl, hH⟩)) :
    ∃ kp km : C(HorizonTime H, I → ℝ),
      (∀ i, Monotone fun t ↦ kp t i) ∧ (∀ i, Monotone fun t ↦ km t i) ∧
      kp ⟨0, le_rfl, hH⟩ = 0 ∧ km ⟨0, le_rfl, hH⟩ = 0 ∧
      (∀ t, bd.reflection f t = f t + kp t - km t) ∧
      (∀ i, bd.lower i = none → ∀ t, kp t i = 0) ∧
      (∀ i, bd.upper i = none → ∀ t, km t i = 0) ∧
      (∀ i a, bd.lower i = some a → ∀ s t, s ≤ t →
        (∀ r ∈ Icc s t, a < bd.reflection f r i) → kp s i = kp t i) ∧
      (∀ i b, bd.upper i = some b → ∀ s t, s ≤ t →
        (∀ r ∈ Icc s t, bd.reflection f r i < b) → km s i = km t i) := by
  choose kp km hp hm hp0 hm0 he hpa hma hpf hmf using fun i ↦
    intervalReflection_separate_pushes (bd.lower i) (bd.upper i) hH (bd.width i)
      (pathCoordinate f i) (hstart i).1 (hstart i).2
  refine ⟨ContinuousMap.pi kp, ContinuousMap.pi km, hp, hm,
    funext hp0, funext hm0, fun t ↦ funext fun i ↦ he i t,
    fun i hi t ↦ ?_, fun i hi t ↦ ?_, hpf, hmf⟩
  · exact congrArg (fun p : C(HorizonTime H, ℝ) ↦ p t) (hpa i hi)
  · exact congrArg (fun p : C(HorizonTime H, ℝ) ↦ p t) (hma i hi)

end ProductRange
end
end MindFormal.GroupsWorld

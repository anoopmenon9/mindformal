import Mathlib.Topology.ContinuousMap.Compact
set_option linter.style.header false

namespace MindFormal
noncomputable section
open Set

/-- 02.12: the compact time interval on a finite real horizon. -/
abbrev HorizonTime (H : ℝ) := Set.Icc (0 : ℝ) H

/-- 02.12: the running negative-part maximum, written on a fixed compact
domain by stopping every time argument at t. For nonnegative H this is exactly
supremum of max(-f(s),0) over 0 <= s <= t. -/
def floorRegulator {H : ℝ} (f : C(HorizonTime H, ℝ)) (t : HorizonTime H) : ℝ :=
  sSup ((fun s : HorizonTime H ↦ max (-(f (min s t))) 0) '' Set.univ)

/-- 02.12. For any continuous scalar path on [0,H], the explicitly defined
floor regulator is continuous as a function of time. This topological result
also allows an empty time interval; positivity and initial conditions are
handled separately. No probability or loading premise is used. -/
theorem floorRegulator_continuous {H : ℝ} (f : C(HorizonTime H, ℝ)) :
    Continuous (floorRegulator f) := by
  apply isCompact_univ.continuous_sSup
  fun_prop

/-- 02.12: the minimal activity-floor correction as a continuous map. -/
def floorRegulatorCM {H : ℝ} (f : C(HorizonTime H, ℝ)) : C(HorizonTime H, ℝ) :=
  ⟨floorRegulator f, floorRegulator_continuous f⟩

/-- 02.12: the scalar Skorokhod map Gamma at the zero floor. -/
def floorReflection {H : ℝ} (f : C(HorizonTime H, ℝ)) : C(HorizonTime H, ℝ) :=
  f + floorRegulatorCM f

/-- 02.12. For a continuous path f on [0,H] and times s <= t, its running
floor regulator at t dominates max(-f(s),0). The existence of the supplied
times already makes the interval nonempty. -/
theorem floorRegulator_ge {H : ℝ} (f : C(HorizonTime H, ℝ))
    (s t : HorizonTime H) (hst : s ≤ t) :
    max (-(f s)) 0 ≤ floorRegulator f t := by
  apply le_csSup (isCompact_univ.bddAbove_image (by fun_prop))
  exact ⟨s, Set.mem_univ s, by simp [min_eq_left hst]⟩

/-- 02.12. For a continuous path on [0,H], a time t in that interval and a
nonnegative bound A, if -f(s) <= A at every s <= t, the floor regulator at t is
at most A. This is the upper half of the explicit running-supremum formula. -/
theorem floorRegulator_le {H : ℝ} (f : C(HorizonTime H, ℝ))
    (t : HorizonTime H) {A : ℝ} (hA : 0 ≤ A)
    (hf : ∀ s, s ≤ t → -(f s) ≤ A) : floorRegulator f t ≤ A := by
  unfold floorRegulator
  refine csSup_le ?_ ?_
  · exact ⟨max (-(f t)) 0, t, Set.mem_univ t, by simp⟩
  · rintro _ ⟨s, _, rfl⟩
    exact max_le (hf _ (min_le_right _ _)) hA

/-- 02.12. For every continuous scalar input on [0,H] and every time in that
interval, the explicit regulator and its reflected path are nonnegative.
There is no hypothesis that the input path stays above the floor. -/
theorem floorReflection_nonnegative {H : ℝ} (f : C(HorizonTime H, ℝ))
    (t : HorizonTime H) : 0 ≤ floorRegulator f t ∧ 0 ≤ floorReflection f t := by
  have h := floorRegulator_ge f t t le_rfl
  have h0 := le_max_right (-(f t)) 0
  have hf := le_max_left (-(f t)) 0
  change 0 ≤ floorRegulator f t ∧ 0 ≤ f t + floorRegulator f t
  constructor <;> linarith

/-- 02.12. The running floor regulator of any continuous scalar path on
[0,H] is nondecreasing. This derives the sign of the boundary push from its
formula, rather than supplying that sign as an interface hypothesis. -/
theorem floorRegulator_monotone {H : ℝ} (f : C(HorizonTime H, ℝ)) :
    Monotone (floorRegulator f) := by
  intro s t hst
  apply floorRegulator_le f s (floorReflection_nonnegative f t).1
  intro u hus
  exact (le_max_left _ _).trans (floorRegulator_ge f u t (hus.trans hst))

/-- 02.12. If H >= 0 and a continuous input starts at f(0) >= 0, its floor
regulator starts at zero and reflection preserves the initial value. No
assumption is made about later signs of the input. -/
theorem floorReflection_initial {H : ℝ} (hH : 0 ≤ H)
    (f : C(HorizonTime H, ℝ)) (hf : 0 ≤ f ⟨0, le_rfl, hH⟩) :
    floorRegulator f ⟨0, le_rfl, hH⟩ = 0 ∧
      floorReflection f ⟨0, le_rfl, hH⟩ = f ⟨0, le_rfl, hH⟩ := by
  have he : floorRegulator f ⟨0, le_rfl, hH⟩ = 0 := by
    apply le_antisymm
    · apply floorRegulator_le f _ le_rfl
      intro s hs
      have hs0 : s = ⟨0, le_rfl, hH⟩ := Subtype.ext (le_antisymm hs s.property.1)
      simpa [hs0] using neg_nonpos.mpr hf
    · exact (floorReflection_nonnegative f _).1
  refine ⟨he, ?_⟩
  change f _ + floorRegulator f _ = f _
  rw [he, add_zero]

/-- 02.12. At any time t in [0,H], the running floor correction of a
continuous path is attained as max(-f(s),0) at some s <= t. This also includes
zero correction and follows from compactness, not differentiability. -/
theorem floorRegulator_attained {H : ℝ} (f : C(HorizonTime H, ℝ))
    (t : HorizonTime H) :
    ∃ s, s ≤ t ∧ floorRegulator f t = max (-(f s)) 0 := by
  obtain ⟨s, _, hs⟩ := isCompact_univ.exists_sSup_image_eq
    (show (Set.univ : Set (HorizonTime H)).Nonempty from ⟨t, Set.mem_univ t⟩)
    (show ContinuousOn (fun s : HorizonTime H ↦ max (-(f (min s t))) 0) Set.univ
      from by fun_prop)
  exact ⟨min s t, min_le_right _ _, hs⟩

/-- 02.12. If the reflected path from a continuous input is strictly positive
on the closed interval [a,b] of times, with a <= b, its regulator has equal
values at a and b. This proves the minimal-floor support condition in
CompleteRun.reflection; contacts elsewhere may occur infinitely often. -/
theorem floorRegulator_flat {H : ℝ} (f : C(HorizonTime H, ℝ))
    (a b : HorizonTime H) (hab : a ≤ b)
    (hpos : ∀ t ∈ Set.Icc a b, 0 < floorReflection f t) :
    floorRegulator f a = floorRegulator f b := by
  apply le_antisymm (floorRegulator_monotone f hab)
  obtain ⟨s, hsb, hs⟩ := floorRegulator_attained f b
  by_cases hsa : s ≤ a
  · rw [hs]
    exact floorRegulator_ge f s a hsa
  · have has : a ≤ s := (lt_of_not_ge hsa).le
    by_cases hz : floorRegulator f b = 0
    · rw [hz]
      exact (floorReflection_nonnegative f a).1
    · have hp : 0 < floorRegulator f b :=
        lt_of_le_of_ne (floorReflection_nonnegative f b).1 (Ne.symm hz)
      have hsneg : 0 < -(f s) := by
        rw [hs] at hp
        exact (lt_max_iff.mp hp).resolve_right (lt_irrefl _)
      rw [max_eq_left hsneg.le] at hs
      have hmono := floorRegulator_monotone f hsb
      have hpositive := hpos s ⟨has, hsb⟩
      change 0 < f s + floorRegulator f s at hpositive
      linarith

/-- 02.12. For continuous paths f,g on [0,H], a nonnegative error allowance
delta, and a time t, if |f(s)-g(s)| <= delta for all s <= t, the two running
regulators differ by at most delta at t. This proves causality and the
one-Lipschitz bound for the regulator without any initial-value restriction. -/
theorem floorRegulator_error {H : ℝ} (f g : C(HorizonTime H, ℝ))
    (t : HorizonTime H) {δ : ℝ} (hd : 0 ≤ δ)
    (hfg : ∀ s, s ≤ t → |f s - g s| ≤ δ) :
    |floorRegulator f t - floorRegulator g t| ≤ δ := by
  have bound (f g : C(HorizonTime H, ℝ))
      (hfg : ∀ s, s ≤ t → |f s - g s| ≤ δ) :
      floorRegulator f t ≤ floorRegulator g t + δ := by
    apply floorRegulator_le f t (add_nonneg (floorReflection_nonnegative g t).1 hd)
    intro s hs
    have hg := (le_max_left _ _).trans (floorRegulator_ge g s t hs)
    have hf := (abs_le.mp (hfg s hs)).1
    linarith
  have h1 := bound f g hfg
  have h2 := bound g f (fun s hs ↦ by simpa [abs_sub_comm] using hfg s hs)
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- 02.12, 02.20 RP9. For two continuous scalar inputs on [0,H], delta >= 0,
and a time t, a uniform input difference at most delta through t gives reflected
difference at most 2*delta at t. This is the pathwise floor-map Lipschitz bound;
it applies to additive driving paths without asserting a probability bound. -/
theorem floorReflection_error {H : ℝ} (f g : C(HorizonTime H, ℝ))
    (t : HorizonTime H) {δ : ℝ} (hd : 0 ≤ δ)
    (hfg : ∀ s, s ≤ t → |f s - g s| ≤ δ) :
    |floorReflection f t - floorReflection g t| ≤ 2 * δ := by
  have h1 := hfg t le_rfl
  have h2 := floorRegulator_error f g t hd hfg
  change |(f t + floorRegulator f t) - (g t + floorRegulator g t)| ≤ 2 * δ
  rw [show (f t + floorRegulator f t) - (g t + floorRegulator g t) =
      (f t - g t) + (floorRegulator f t - floorRegulator g t) by ring]
  exact (abs_add_le _ _).trans (by linarith)

/-- 02.12: a continuous coordinate read of a vector-valued path. -/
def pathCoordinate {H : ℝ} {I : Type*} (f : C(HorizonTime H, I → ℝ))
    (i : I) : C(HorizonTime H, ℝ) := ⟨fun t ↦ f t i, by fun_prop⟩

/-- 02.12: product reflection applies the zero-floor map exactly to the
coordinates marked by reflect, and the identity to every other coordinate.
In the ordinary mind domain the marked coordinates are activities; relation
and value coordinates remain signed, and traces can remain unreflected. -/
def productReflection {H : ℝ} {I : Type*} (reflect : I → Bool)
    (f : C(HorizonTime H, I → ℝ)) : C(HorizonTime H, I → ℝ) :=
  ContinuousMap.pi (fun i ↦ if reflect i then floorReflection (pathCoordinate f i)
    else pathCoordinate f i)

/-- 02.12, 02.20. For a finite coordinate set, any chosen subset of zero-floor
reflected coordinates, continuous paths f,g on [0,H], delta >= 0 and time t,
an input supremum-norm difference at most delta through t gives product-reflected
difference at most 2*delta at t. Unreflected coordinates are retained. This is
the additive-path estimate; no probability or independent loading is used. -/
theorem productReflection_error {H : ℝ} {I : Type*} [Fintype I]
    (reflect : I → Bool) (f g : C(HorizonTime H, I → ℝ))
    (t : HorizonTime H) {δ : ℝ} (hd : 0 ≤ δ)
    (hfg : ∀ s, s ≤ t → ‖f s - g s‖ ≤ δ) :
    ‖productReflection reflect f t - productReflection reflect g t‖ ≤ 2 * δ := by
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  have hb (s : HorizonTime H) (hs : s ≤ t) : |f s i - g s i| ≤ δ :=
    (pi_norm_le_iff_of_nonneg hd).mp (hfg s hs) i
  cases hi : reflect i
  · have he : |f t i - g t i| ≤ 2 * δ := (hb t le_rfl).trans (by linarith)
    simpa [productReflection, hi, pathCoordinate, Real.norm_eq_abs] using he
  · simpa [productReflection, hi, Real.norm_eq_abs] using
      (floorReflection_error (pathCoordinate f i) (pathCoordinate g i) t hd hb)

/-- 02.12. On a finite coordinate set and any finite horizon, the product of
the zero-floor reflection maps and identities is two-Lipschitz in the uniform
supremum metric on continuous vector paths. The bound does not grow with the
number of coordinates. No probability premise is involved. -/
theorem productReflection_lipschitz {H : ℝ} {I : Type*} [Fintype I]
    (reflect : I → Bool) : LipschitzWith 2 (@productReflection H I reflect) := by
  refine LipschitzWith.of_dist_le_mul fun f g ↦ ?_
  apply (ContinuousMap.dist_le (by positivity)).mpr
  intro t
  rw [dist_eq_norm]
  apply productReflection_error reflect f g t (dist_nonneg (x := f) (y := g))
  intro s _
  simpa only [dist_eq_norm] using (ContinuousMap.dist_apply_le_dist (f := f) (g := g) s)

/-- 02.12. For any continuous vector input, every coordinate selected for
zero-floor reflection is nonnegative at every time. The other coordinates
are exactly the original signed input coordinates. No finite-set assumption
is needed for this coordinatewise fact. -/
theorem productReflection_coordinates {H : ℝ} {I : Type*}
    (reflect : I → Bool) (f : C(HorizonTime H, I → ℝ)) (t : HorizonTime H) (i : I) :
    (reflect i = true → 0 ≤ productReflection reflect f t i) ∧
    (reflect i = false → productReflection reflect f t i = f t i) := by
  constructor
  · intro hi
    simpa [productReflection, hi] using (floorReflection_nonnegative (pathCoordinate f i) t).2
  · intro hi
    simp [productReflection, hi, pathCoordinate]

/-- 02.12. If H >= 0, a continuous vector input is given and every coordinate
marked for floor reflection starts nonnegative, product reflection preserves
the entire starting vector. Signed unreflected coordinates have no sign restriction. -/
theorem productReflection_initial {H : ℝ} {I : Type*} (hH : 0 ≤ H)
    (reflect : I → Bool) (f : C(HorizonTime H, I → ℝ))
    (hf : ∀ i, reflect i = true → 0 ≤ f ⟨0, le_rfl, hH⟩ i) :
    productReflection reflect f ⟨0, le_rfl, hH⟩ = f ⟨0, le_rfl, hH⟩ := by
  funext i
  cases hi : reflect i
  · exact (productReflection_coordinates reflect f _ i).2 hi
  · have he := (floorReflection_initial hH (pathCoordinate f i) (hf i hi)).2
    simpa [productReflection, hi, pathCoordinate] using he

/-- 02.12. Product floor reflection sends the identically zero continuous
vector path to itself, for any horizon and coordinate mask. This is the zero
comparison used in the pathwise growth estimate; no coordinate is discarded. -/
theorem productReflection_zero {H : ℝ} {I : Type*} (reflect : I → Bool) :
    productReflection reflect (0 : C(HorizonTime H, I → ℝ)) = 0 := by
  apply ContinuousMap.ext
  intro t
  funext i
  have hz : floorRegulator (0 : C(HorizonTime H, ℝ)) t = 0 := by
    apply le_antisymm
    · exact floorRegulator_le _ t le_rfl (by simp)
    · exact (floorReflection_nonnegative _ t).1
  have hcoord : pathCoordinate (0 : C(HorizonTime H, I → ℝ)) i =
      (0 : C(HorizonTime H, ℝ)) := by ext; rfl
  cases hi : reflect i
  · simp [productReflection, hi, pathCoordinate]
  · change (if reflect i = true then floorReflection (pathCoordinate 0 i)
      else pathCoordinate 0 i) t = 0
    rw [ite_eq_left hi, hcoord]
    change 0 + floorRegulator (0 : C(HorizonTime H, ℝ)) t = 0
    simp [hz]

end
end MindFormal

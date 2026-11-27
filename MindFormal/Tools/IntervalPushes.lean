import MindFormal.Tools.IntervalReflection
import Mathlib.Topology.EMetricSpace.VariationOnFromTo
import Mathlib.Topology.UniformSpace.HeineCantor
set_option linter.style.header false

/-! Scalar support lemmas for the existing two-sided interval map.
The signed cap correction is not itself an increasing upper regulator. -/
namespace MindFormal
noncomputable section
open Set

variable {H : ℝ}

theorem runMin_le_of_mem (g : C(HorizonTime H, ℝ))
    {s r t : HorizonTime H} (hsr : s ≤ r) (hrt : r ≤ t) :
    runMin g s t ≤ g r := by
  simpa [min_eq_left (hsr.trans hrt), min_eq_left hrt, max_eq_right hsr]
    using runMin_le g s t r

theorem runMin_antitone_right (g : C(HorizonTime H, ℝ))
    {q s t : HorizonTime H} (hqs : q ≤ s) (hst : s ≤ t) :
    runMin g q t ≤ runMin g q s := by
  apply le_runMin
  intro r
  apply runMin_le_of_mem g
  · simp [min_eq_left hqs]
  · exact (max_le ((min_le_right _ _).trans hst)
      ((min_le_right _ _).trans hst))

theorem runMin_split (g : C(HorizonTime H, ℝ))
    {q s t : HorizonTime H} (hqs : q ≤ s) (hst : s ≤ t) :
    runMin g q t = min (runMin g q s) (runMin g s t) := by
  apply le_antisymm
  · apply le_min (runMin_antitone_right g hqs hst)
    apply le_runMin
    intro r
    apply runMin_le_of_mem g
    · simpa [min_eq_left hst] using hqs.trans (le_max_left s (min r t))
    · exact max_le (min_le_right _ _) (min_le_right _ _)
  · apply le_runMin
    intro r
    let u := max (min q t) (min r t)
    have hqu : q ≤ u := by simp [u, min_eq_left (hqs.trans hst)]
    have hut : u ≤ t := max_le (min_le_right _ _) (min_le_right _ _)
    rcases le_total u s with hus | hsu
    · exact (min_le_left _ _).trans (runMin_le_of_mem g hqu hus)
    · exact (min_le_right _ _).trans (runMin_le_of_mem g hsu hut)

theorem capRegulator_attained (c : ℝ) (g : C(HorizonTime H, ℝ))
    (t : HorizonTime H) : ∃ s, s ≤ t ∧
      capRegulator c g t = min (max (g s - c) 0) (runMin g s t) := by
  have hc : Continuous (fun s : HorizonTime H ↦
      min (max (g (min s t) - c) 0) (runMin g s t)) := by
    exact (((g.continuous.comp (continuous_id.min continuous_const)).sub
      continuous_const).max continuous_const).min
        ((continuous_runMin g).comp (continuous_id.prodMk continuous_const))
  obtain ⟨s, _, hs⟩ := isCompact_univ.exists_sSup_image_eq
    (show (univ : Set (HorizonTime H)).Nonempty from ⟨t, mem_univ _⟩) hc.continuousOn
  refine ⟨min s t, min_le_right _ _, ?_⟩
  change capRegulator c g t = _ at hs
  simpa only [runMin, min_assoc, min_self] using hs

/-- The correction cannot increase past its old value unless the input
reaches a correspondingly higher upper-face level. -/
theorem capRegulator_le_after (c : ℝ) (g : C(HorizonTime H, ℝ))
    {s t : HorizonTime H} (hst : s ≤ t) {A : ℝ}
    (hA : ∀ r ∈ Icc s t, g r ≤ A) :
    capRegulator c g t ≤ max (capRegulator c g s) (max (A - c) 0) := by
  apply capRegulator_le
  intro q
  let r := min q t
  have hrt : r ≤ t := min_le_right _ _
  by_cases hrs : r ≤ s
  · have he : min q s = r := by dsimp [r] at hrs ⊢; grind
    have hm : runMin g q t ≤ runMin g r s := by
      have : runMin g q t = runMin g r t := by simp [r, runMin]
      rw [this]
      exact runMin_antitone_right g hrs hst
    have h := capRegulator_ge c g r s
    rw [min_eq_left hrs] at h
    exact ((min_le_min_left _ hm).trans h).trans (le_max_left _ _)
  · exact ((min_le_left _ _).trans (max_le_max_right 0
      (sub_le_sub_right (hA r ⟨le_of_not_ge hrs, hrt⟩) c))).trans (le_max_right _ _)

/-- The correction cannot fall below its old value before the input
reaches the new running minimum. -/
theorem capRegulator_ge_after (c : ℝ) (g : C(HorizonTime H, ℝ))
    {s t : HorizonTime H} (hst : s ≤ t) :
    min (capRegulator c g s) (runMin g s t) ≤ capRegulator c g t := by
  obtain ⟨q, hqs, hq⟩ := capRegulator_attained c g s
  have h := capRegulator_ge c g q t
  rw [min_eq_left (hqs.trans hst), runMin_split g hqs hst, ← min_assoc, ← hq] at h
  exact h

theorem capRegulator_nonnegative (c : ℝ) (g : C(HorizonTime H, ℝ))
    (hg : ∀ r, 0 ≤ g r) (t : HorizonTime H) : 0 ≤ capRegulator c g t :=
  (le_min (le_max_right _ _) (le_runMin g t t fun _ ↦ hg _)).trans
    (capRegulator_ge c g t t)

/-- On a closed interval avoiding the upper face, the signed cap
correction is nonincreasing. -/
theorem capRegulator_antitone_away_cap {c : ℝ}
    (g : C(HorizonTime H, ℝ)) (hg : ∀ r, 0 ≤ g r)
    {s t : HorizonTime H} (hst : s ≤ t)
    (hcap : ∀ r ∈ Icc s t, capMap c g r < c) :
    capRegulator c g t ≤ capRegulator c g s := by
  obtain ⟨u, hu, hmax⟩ := isClosed_Icc.isCompact.exists_isMaxOn
    (show (Icc s t).Nonempty from ⟨s, le_rfl, hst⟩) g.continuous.continuousOn
  have h0 := capRegulator_nonnegative c g hg s
  by_cases ha : g u - c ≤ capRegulator c g s
  · exact (capRegulator_le_after c g hst hmax).trans
      (max_le le_rfl (max_le ha h0))
  · have ha' := lt_of_not_ge ha
    have hb : capRegulator c g u ≤ g u - c :=
      (capRegulator_le_after c g hu.1 (fun r hr ↦ hmax
        ⟨hr.1, hr.2.trans hu.2⟩)).trans
          (max_le ha'.le (max_le le_rfl (h0.trans ha'.le)))
    have hf := hcap u hu
    rw [capMap_apply] at hf
    linarith

/-- On a closed interval avoiding the lower face, the signed cap
correction is nondecreasing. -/
theorem capRegulator_monotone_away_floor {c : ℝ}
    (g : C(HorizonTime H, ℝ)) {s t : HorizonTime H} (hst : s ≤ t)
    (hfloor : ∀ r ∈ Icc s t, 0 < capMap c g r) :
    capRegulator c g s ≤ capRegulator c g t := by
  obtain ⟨u, hu, hmin⟩ := isClosed_Icc.isCompact.exists_isMinOn
    (show (Icc s t).Nonempty from ⟨s, le_rfl, hst⟩) g.continuous.continuousOn
  have hm : ∀ v, s ≤ v → v ≤ t → g u ≤ runMin g s v := by
    intro v hsv hvt
    apply le_runMin
    intro r
    apply hmin
    exact ⟨by simp [min_eq_left hsv],
      (max_le (min_le_right _ _) (min_le_right _ _)).trans hvt⟩
  by_cases ha : capRegulator c g s ≤ g u
  · exact (le_min le_rfl (ha.trans (hm t hst le_rfl))).trans
      (capRegulator_ge_after c g hst)
  · have hb : g u ≤ capRegulator c g u :=
      (le_min (le_of_not_ge ha) (hm u hu.1 hu.2)).trans
        (capRegulator_ge_after c g hu.1)
    have hf := hfloor u hu
    rw [capMap_apply] at hf
    linarith

/-- The net correction supplied by the existing interval formula. -/
def intervalCorrection (c : ℝ) (f : C(HorizonTime H, ℝ)) :
    C(HorizonTime H, ℝ) :=
  floorRegulatorCM f - ⟨capRegulator c (floorReflection f),
    continuous_capRegulator c (floorReflection f)⟩

theorem intervalCorrection_away_floor {c : ℝ}
    (f : C(HorizonTime H, ℝ)) {s t : HorizonTime H} (hst : s ≤ t)
    (hfloor : ∀ r ∈ Icc s t, 0 < capMap c (floorReflection f) r) :
    intervalCorrection c f t ≤ intervalCorrection c f s := by
  have hn := capRegulator_monotone_away_floor (floorReflection f) hst hfloor
  have hf : floorRegulator f s = floorRegulator f t := by
    apply floorRegulator_flat f s t hst
    intro r hr
    have := hfloor r hr
    rw [capMap_apply] at this
    linarith [capRegulator_nonnegative c (floorReflection f)
      (fun r ↦ (floorReflection_nonnegative f r).2) r]
  change floorRegulator f t - _ ≤ floorRegulator f s - _
  rw [hf]
  exact sub_le_sub_left hn _

theorem intervalCorrection_away_cap {c : ℝ} (f : C(HorizonTime H, ℝ))
    {s t : HorizonTime H} (hst : s ≤ t)
    (hcap : ∀ r ∈ Icc s t, capMap c (floorReflection f) r < c) :
    intervalCorrection c f s ≤ intervalCorrection c f t := by
  have hn := capRegulator_antitone_away_cap (floorReflection f)
    (fun r ↦ (floorReflection_nonnegative f r).2) hst hcap
  change floorRegulator f s - _ ≤ floorRegulator f t - _
  exact sub_le_sub (floorRegulator_monotone f hst) hn

/-- Positive width and continuity make the net interval correction have
bounded variation. A fine finite time mesh avoids one face on each piece. -/
theorem intervalCorrection_boundedVariation {c : ℝ} (hc : 0 < c) (hH : 0 ≤ H)
    (f : C(HorizonTime H, ℝ)) :
    BoundedVariationOn (intervalCorrection c f) univ := by
  let x := capMap c (floorReflection f)
  let k := intervalCorrection c f
  obtain ⟨δ, hδ, hclose⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous x.continuous)
    (c / 2) (by positivity)
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn k.continuous.continuousOn
  let grid (n : ℕ) : HorizonTime H :=
    ⟨min ((n : ℝ) * (δ / 2)) H, le_min (by positivity) hH, min_le_right _ _⟩
  have hmono : Monotone grid := fun i j hij ↦
    min_le_min_right H (mul_le_mul_of_nonneg_right (by exact_mod_cast hij) (by positivity))
  have hstep (n : ℕ) : (grid (n + 1) : ℝ) - grid n ≤ δ / 2 := by
    dsimp [grid]
    by_cases hn : H ≤ (n : ℝ) * (δ / 2)
    · rw [min_eq_right hn]
      linarith [min_le_right (((n + 1 : ℕ) : ℝ) * (δ / 2)) H]
    · rw [min_eq_left (le_of_not_ge hn)]
      have := min_le_left (((n + 1 : ℕ) : ℝ) * (δ / 2)) H
      push_cast at this
      push_cast
      nlinarith
  have hnear (n : ℕ) (r : HorizonTime H) (hr : r ∈ Icc (grid n) (grid (n + 1))) :
      |x r - x (grid n)| < c / 2 := by
    rw [← Real.dist_eq]
    apply hclose
    change dist (r : ℝ) (grid n : ℝ) < δ
    rw [Real.dist_eq]
    rw [abs_of_nonneg (sub_nonneg.mpr (show (grid n : ℝ) ≤ r from hr.1))]
    have := hstep n
    have hr' : (r : ℝ) ≤ grid (n + 1) := hr.2
    linarith
  have hpiece (n : ℕ) : BoundedVariationOn k (Icc (grid n) (grid (n + 1))) := by
    by_cases hx : x (grid n) < c / 2
    · have hface : ∀ r ∈ Icc (grid n) (grid (n + 1)), x r < c := by
        intro r hr
        have := (abs_lt.mp (hnear n r hr)).2
        linarith
      have hm : MonotoneOn k (Icc (grid n) (grid (n + 1))) := by
        intro s hs t ht hst
        exact intervalCorrection_away_cap f hst fun r hr ↦
          hface r ⟨hs.1.trans hr.1, hr.2.trans ht.2⟩
      exact hm.boundedVariationOn fun r _ ↦ by simpa [Real.norm_eq_abs] using hC r (mem_univ _)
    · have hface : ∀ r ∈ Icc (grid n) (grid (n + 1)), 0 < x r := by
        intro r hr
        have := (abs_lt.mp (hnear n r hr)).1
        linarith
      have hm : MonotoneOn (fun r ↦ -k r) (Icc (grid n) (grid (n + 1))) := by
        intro s hs t ht hst
        exact neg_le_neg (intervalCorrection_away_floor f hst fun r hr ↦
          hface r ⟨hs.1.trans hr.1, hr.2.trans ht.2⟩)
      have hb := hm.boundedVariationOn (C := C) fun r _ ↦ by
        simpa [Real.norm_eq_abs] using hC r (mem_univ _)
      simpa only [Function.comp_def, Pi.neg_apply, id_eq, neg_neg] using
        (LipschitzWith.id.neg.comp_boundedVariationOn hb)
  obtain ⟨n, hn⟩ := exists_nat_gt (H / (δ / 2))
  have hn' : H ≤ (n : ℝ) * (δ / 2) :=
    ((div_lt_iff₀ (by positivity : 0 < δ / 2)).mp hn).le
  have hgrid : Icc (grid 0) (grid n) = univ := by
    ext r
    simp only [mem_Icc, mem_univ, iff_true]
    constructor
    · change min (((0 : ℕ) : ℝ) * (δ / 2)) H ≤ (r : ℝ)
      simpa [min_eq_left hH] using r.property.1
    · change (r : ℝ) ≤ min ((n : ℝ) * (δ / 2)) H
      simpa [min_eq_right hn'] using r.property.2
  have he := eVariationOn.sum k (s := univ) hmono (n := n) (fun _ _ _ ↦ mem_univ _)
  simp only [univ_inter, hgrid] at he
  change eVariationOn k univ ≠ ⊤
  rw [← he]
  exact ENNReal.sum_ne_top.mpr fun i _ ↦ hpiece i

theorem intervalCorrection_initial {c : ℝ} (hH : 0 ≤ H)
    (f : C(HorizonTime H, ℝ)) (hf : f ⟨0, le_rfl, hH⟩ ∈ Icc 0 c) :
    intervalCorrection c f ⟨0, le_rfl, hH⟩ = 0 := by
  let z : HorizonTime H := ⟨0, le_rfl, hH⟩
  have hf0 := floorReflection_initial hH f hf.1
  have hg0 : floorReflection f z ∈ Icc 0 c := by simpa [z, hf0.2] using hf
  obtain ⟨s, hs, he⟩ := capRegulator_attained c (floorReflection f) z
  have hs0 : s = z := Subtype.ext (le_antisymm hs s.property.1)
  rw [hs0, runMin_self, max_eq_right (sub_nonpos.mpr hg0.2),
    min_eq_left hg0.1] at he
  change floorRegulator f z - capRegulator c (floorReflection f) z = 0
  rw [he, hf0.1, sub_zero]

private theorem variation_neg {α : Type*} [LinearOrder α] (f : α → ℝ) (s : Set α) :
    eVariationOn (fun t ↦ -f t) s = eVariationOn f s := by
  simp only [eVariationOn, edist_neg_neg]

private theorem variation_mono_interval {α : Type*} [LinearOrder α]
    {f : α → ℝ} {s t : α} (hst : s ≤ t) (hf : MonotoneOn f (Icc s t)) :
    variationOnFromTo f univ s t = f t - f s := by
  have he := hf.eVariationOn_eq (left_mem_Icc.mpr hst) (right_mem_Icc.mpr hst)
  simp only [inter_self] at he
  rw [variationOnFromTo.eq_of_le _ _ hst, univ_inter, he,
    ENNReal.toReal_ofReal (sub_nonneg.mpr (hf ⟨le_rfl, hst⟩ ⟨hst, le_rfl⟩ hst))]

private theorem variation_anti_interval {α : Type*} [LinearOrder α]
    {f : α → ℝ} {s t : α} (hst : s ≤ t) (hf : AntitoneOn f (Icc s t)) :
    variationOnFromTo f univ s t = f s - f t := by
  have hm : MonotoneOn (fun r ↦ -f r) (Icc s t) :=
    fun _ hs _ ht hst ↦ neg_le_neg (hf hs ht hst)
  have he := variation_mono_interval hst hm
  rw [variationOnFromTo.eq_of_le _ _ hst, univ_inter, variation_neg] at he
  rw [variationOnFromTo.eq_of_le _ _ hst, univ_inter]
  linarith

/-- The existing map on a positive-width interval has two continuous
increasing zero-start pushes. Each is constant on closed intervals away
from its own face. No regulator or minimality premise is supplied. -/
theorem intervalReflection_minimal_pushes {c : ℝ} (hc : 0 < c) (hH : 0 ≤ H)
    (f : C(HorizonTime H, ℝ)) (hf : f ⟨0, le_rfl, hH⟩ ∈ Icc 0 c) :
    ∃ kp km : C(HorizonTime H, ℝ),
      Monotone kp ∧ Monotone km ∧
      kp ⟨0, le_rfl, hH⟩ = 0 ∧ km ⟨0, le_rfl, hH⟩ = 0 ∧
      (∀ t, capMap c (floorReflection f) t = f t + kp t - km t) ∧
      (∀ s t, s ≤ t → (∀ r ∈ Icc s t, 0 < capMap c (floorReflection f) r) →
        kp s = kp t) ∧
      (∀ s t, s ≤ t → (∀ r ∈ Icc s t, capMap c (floorReflection f) r < c) →
        km s = km t) := by
  let k := intervalCorrection c f
  let z : HorizonTime H := ⟨0, le_rfl, hH⟩
  let v := variationOnFromTo k univ z
  have hb := intervalCorrection_boundedVariation hc hH f
  have h0 : k z = 0 := intervalCorrection_initial hH f hf
  have hv : Continuous v := continuous_iff_continuousAt.mpr fun t ↦
    (hb.continuousAt_variationOnFromTo_iff z t).mpr k.continuous.continuousAt
  let kp : C(HorizonTime H, ℝ) := ⟨fun t ↦ (v t + k t) / 2,
    (hv.add k.continuous).div_const 2⟩
  let km : C(HorizonTime H, ℝ) := ⟨fun t ↦ (v t - k t) / 2,
    (hv.sub k.continuous).div_const 2⟩
  have hp := variationOnFromTo.add_self_monotoneOn hb.locallyBoundedVariationOn (mem_univ z)
  have hm := variationOnFromTo.sub_self_monotoneOn hb.locallyBoundedVariationOn (mem_univ z)
  have hv0 : v z = 0 := variationOnFromTo.self _ _ _
  refine ⟨kp, km, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro s t hst
    exact div_le_div_of_nonneg_right (hp (mem_univ s) (mem_univ t) hst) (by norm_num)
  · intro s t hst
    exact div_le_div_of_nonneg_right (hm (mem_univ s) (mem_univ t) hst) (by norm_num)
  · change (v z + k z) / 2 = 0
    rw [hv0, h0]; norm_num
  · change (v z - k z) / 2 = 0
    rw [hv0, h0]; norm_num
  · intro t
    change capMap c (floorReflection f) t = f t + (v t + k t) / 2 - (v t - k t) / 2
    change f t + floorRegulator f t - capRegulator c (floorReflection f) t =
      f t + (v t + (floorRegulator f t - capRegulator c (floorReflection f) t)) / 2 -
        (v t - (floorRegulator f t - capRegulator c (floorReflection f) t)) / 2
    ring
  · intro s t hst hface
    have hk : AntitoneOn k (Icc s t) := fun r hr u hu hru ↦
      intervalCorrection_away_floor f hru fun a ha ↦
        hface a ⟨hr.1.trans ha.1, ha.2.trans hu.2⟩
    have he := variationOnFromTo.sub_right hb.locallyBoundedVariationOn
      (mem_univ z) (mem_univ t) (mem_univ s)
    rw [variation_anti_interval hst hk] at he
    change (v s + k s) / 2 = (v t + k t) / 2
    change v t - v s = k s - k t at he
    linarith
  · intro s t hst hface
    have hk : MonotoneOn k (Icc s t) := fun r hr u hu hru ↦
      intervalCorrection_away_cap f hru fun a ha ↦
        hface a ⟨hr.1.trans ha.1, ha.2.trans hu.2⟩
    have he := variationOnFromTo.sub_right hb.locallyBoundedVariationOn
      (mem_univ z) (mem_univ t) (mem_univ s)
    rw [variation_mono_interval hst hk] at he
    change (v s - k s) / 2 = (v t - k t) / 2
    change v t - v s = k t - k s at he
    linarith

/-- Optional floors and caps: both separate pushes are constructed, with
zero push at an absent face. The endpoints need not contain zero. -/
theorem intervalReflection_separate_pushes (lo hi : Option ℝ) (hH : 0 ≤ H)
    (hw : ∀ a b, lo = some a → hi = some b → a < b)
    (f : C(HorizonTime H, ℝ))
    (hl : ∀ a, lo = some a → a ≤ f ⟨0, le_rfl, hH⟩)
    (hu : ∀ b, hi = some b → f ⟨0, le_rfl, hH⟩ ≤ b) :
    ∃ kp km : C(HorizonTime H, ℝ),
      Monotone kp ∧ Monotone km ∧
      kp ⟨0, le_rfl, hH⟩ = 0 ∧ km ⟨0, le_rfl, hH⟩ = 0 ∧
      (∀ t, intervalReflection lo hi f t = f t + kp t - km t) ∧
      (lo = none → kp = 0) ∧ (hi = none → km = 0) ∧
      (∀ a, lo = some a → ∀ s t, s ≤ t →
        (∀ r ∈ Icc s t, a < intervalReflection lo hi f r) → kp s = kp t) ∧
      (∀ b, hi = some b → ∀ s t, s ≤ t →
        (∀ r ∈ Icc s t, intervalReflection lo hi f r < b) → km s = km t) := by
  cases lo with
  | none =>
    cases hi with
    | none =>
      exact ⟨0, 0, monotone_const, monotone_const, rfl, rfl,
        by simp [intervalReflection], fun _ ↦ rfl, fun _ ↦ rfl, by simp, by simp⟩
    | some b =>
      let g := ContinuousMap.const (HorizonTime H) b - f
      have hg : 0 ≤ g ⟨0, le_rfl, hH⟩ := sub_nonneg.mpr (hu b rfl)
      refine ⟨0, floorRegulatorCM g, monotone_const, floorRegulator_monotone g,
        rfl, (floorReflection_initial hH g hg).1, ?_, fun _ ↦ rfl, by simp,
        by simp, ?_⟩
      · intro t
        change b - (b - f t + floorRegulator g t) = f t + 0 - floorRegulator g t
        ring
      · intro b' hb s t hst hface
        cases Option.some.inj hb
        apply floorRegulator_flat g s t hst
        intro r hr
        have := hface r hr
        change b - floorReflection g r < b at this
        linarith
  | some a =>
    cases hi with
    | none =>
      let g := f - ContinuousMap.const (HorizonTime H) a
      have hg : 0 ≤ g ⟨0, le_rfl, hH⟩ := sub_nonneg.mpr (hl a rfl)
      refine ⟨floorRegulatorCM g, 0, floorRegulator_monotone g, monotone_const,
        (floorReflection_initial hH g hg).1, rfl, ?_, by simp, fun _ ↦ rfl,
        ?_, by simp⟩
      · intro t
        change a + (f t - a + floorRegulator g t) = f t + floorRegulator g t - 0
        ring
      · intro a' ha s t hst hface
        cases Option.some.inj ha
        apply floorRegulator_flat g s t hst
        intro r hr
        have := hface r hr
        change a < a + floorReflection g r at this
        linarith
    | some b =>
      let g := f - ContinuousMap.const (HorizonTime H) a
      have hg : g ⟨0, le_rfl, hH⟩ ∈ Icc 0 (b - a) :=
        ⟨sub_nonneg.mpr (hl a rfl), sub_le_sub_right (hu b rfl) a⟩
      obtain ⟨kp, km, hp, hm, hp0, hm0, he, hpf, hmf⟩ :=
        intervalReflection_minimal_pushes (sub_pos.mpr (hw a b rfl rfl)) hH g hg
      refine ⟨kp, km, hp, hm, hp0, hm0, ?_, by simp, by simp, ?_, ?_⟩
      · intro t
        change a + capMap (b - a) (floorReflection g) t = _
        rw [he]
        change a + (f t - a + kp t - km t) = _
        ring
      · intro a' ha s t hst hface
        cases Option.some.inj ha
        apply hpf s t hst
        intro r hr
        have := hface r hr
        change a < a + capMap (b - a) (floorReflection g) r at this
        linarith
      · intro b' hb s t hst hface
        cases Option.some.inj hb
        apply hmf s t hst
        intro r hr
        have := hface r hr
        change a + capMap (b - a) (floorReflection g) r < b at this
        linarith

end
end MindFormal

import MindFormal.Tools.A699Shared.ReflectedDriverBound
import MindFormal.Tools.A699Shared.ReflectedSurvival
import MindFormal.Tools.BrownianTubeSupport
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A699Shared
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter BrownianAbsorption
open scoped NNReal ENNReal

def reflectedHit {Ω : Type*} (W : ℝ≥0 → Ω → ℝ)
    (hc : ∀ ω, Continuous fun t ↦ W t ω) (H : ℝ≥0) (l : ℝ) : Set Ω :=
  {ω | ∃ t ≤ H, l ≤ reflectedBrownianPath 0 (fun s ↦ W s ω) (hc ω) t}

theorem reflectedHit_eq_compl_tube {Ω : Type*} (W : ℝ≥0 → Ω → ℝ)
    (hc : ∀ ω, Continuous fun t ↦ W t ω) (H : ℝ≥0) (l : ℝ) :
    reflectedHit W hc H l =
      (tube (fun t ω ↦ reflectedBrownianPath 0 (fun s ↦ W s ω) (hc ω) t) H l)ᶜ := by
  ext ω
  constructor
  · rintro ⟨t, ht, hl⟩ hω
    exact (not_le_of_gt (hω t ht)) (hl.trans (le_abs_self _))
  · intro hn
    by_contra hh
    apply hn
    intro t ht
    rw [abs_of_nonneg (reflectedBrownianPath_nonneg (le_refl 0) _ (hc ω) t)]
    exact lt_of_not_ge (fun h ↦ hh ⟨t, ht, h⟩)

theorem reflectedHit_antitone {Ω : Type*} (W : ℝ≥0 → Ω → ℝ)
    (hc : ∀ ω, Continuous fun t ↦ W t ω) (H : ℝ≥0) :
    Antitone (reflectedHit W hc H) := by
  intro l m hlm ω hω
  obtain ⟨t, ht, hm⟩ := hω
  exact ⟨t, ht, hlm.trans hm⟩

variable {Ω : Type*} [mΩ : MeasurableSpace Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : Unit → ℝ≥0 → Ω → ℝ}

omit [IsProbabilityMeasure μ] in
theorem reflectedHit_measurable (hB : BrownianFiltration μ ℱ B)
    (hc : ∀ ω, Continuous fun t ↦ B () t ω) (H : ℝ≥0) (l : ℝ) :
    MeasurableSet (reflectedHit (B ()) hc H l) := by
  rw [reflectedHit_eq_compl_tube]
  exact (measurableSet_tube
    (fun t ↦ (((reflectedBrownianPath_adapted ℱ 0 (B ()) hc (hB.adapted ())) t).mono
      (ℱ.le t)).measurable)
    (fun ω ↦ reflectedBrownianPath_continuous (le_refl 0) _ (hc ω)) H l).compl

omit [IsProbabilityMeasure μ] in
/-- A constructed ramp tube has positive mass and hits the lower level
while avoiding the higher level throughout the horizon. It proves strict
level order without an assumed killed density or a conditioned noise law. -/
theorem reflectedHit_difference_pos (hB : BrownianFiltration μ ℱ B)
    (hc : ∀ ω, Continuous fun t ↦ B () t ω) {H : ℝ≥0} (hH : 0 < H)
    {l m : ℝ} (hl : 0 ≤ l) (hlm : l < m) :
    0 < μ (reflectedHit (B ()) hc H l \ reflectedHit (B ()) hc H m) := by
  have hHr : 0 < (H : ℝ) := hH
  let q := (l + m) / (2 * H)
  let ε := (m - l) / 8
  have hq : 0 ≤ q := div_nonneg (by linarith) (by positivity)
  have hε : 0 < ε := by dsimp [ε]; linarith
  have hqH : q * H = (l + m) / 2 := by dsimp [q]; field_simp
  have hp := BrownianTube.brownian_translatedTube (hB.brownian ())
    (fun t ↦ q * t) (continuous_const.mul NNReal.continuous_coe)
    (by simp) H hε
  apply hp.trans_le
  apply measure_mono_ae
  filter_upwards [(hB.brownian ()).eval_zero_ae_eq_zero] with ω h0
  intro htube
  have hclose (t : ℝ≥0) (ht : t ≤ H) := reflected_ramp_bound hq hε.le
    (fun s ↦ B () s ω) (hc ω) H
    (fun s hs ↦ by rw [h0, sub_zero]; exact (htube s hs).le) t ht
  constructor
  · refine ⟨H, le_rfl, ?_⟩
    have hh := (abs_le.1 (hclose H le_rfl)).1
    rw [hqH] at hh
    dsimp [ε] at hh
    linarith
  · rintro ⟨t, ht, hh⟩
    have hh' := (abs_le.1 (hclose t ht)).2
    have htq : q * t ≤ q * H := mul_le_mul_of_nonneg_left (show (t : ℝ) ≤ H from ht) hq
    rw [hqH] at htq
    dsimp [ε] at hh'
    linarith

theorem reflectedHit_probability_strictAnti (hB : BrownianFiltration μ ℱ B)
    (hc : ∀ ω, Continuous fun t ↦ B () t ω) {H : ℝ≥0} (hH : 0 < H) :
    StrictAntiOn (fun l ↦ μ.real (reflectedHit (B ()) hc H l)) (Ici 0) := by
  intro l hl m _ hlm
  have hp := reflectedHit_difference_pos hB hc hH hl hlm
  have hr : 0 < μ.real (reflectedHit (B ()) hc H l \ reflectedHit (B ()) hc H m) :=
    ENNReal.toReal_pos hp.ne' (measure_ne_top _ _)
  rw [measureReal_sdiff (reflectedHit_antitone (B ()) hc H hlm.le)
    (reflectedHit_measurable hB hc H m)] at hr
  exact sub_pos.1 hr

/-- Every finite positive level has a strictly positive reflected
Brownian passage probability at a positive horizon. This supplies RC7/8's
noise floor uniformly once the transformed lengths are bounded above. -/
theorem reflectedHit_probability_pos (hB : BrownianFiltration μ ℱ B)
    (hc : ∀ ω, Continuous fun t ↦ B () t ω) {H : ℝ≥0} (hH : 0 < H)
    {l : ℝ} (hl : 0 ≤ l) : 0 < μ.real (reflectedHit (B ()) hc H l) := by
  have h := reflectedHit_probability_strictAnti hB hc hH hl
    (show l + 1 ∈ Ici 0 from by simp only [mem_Ici]; linarith) (lt_add_one l)
  exact (measureReal_nonneg).trans_lt h

theorem reflectedHit_probability_series (hB : BrownianFiltration μ ℱ B)
    (hc : ∀ ω, Continuous fun t ↦ B () t ω) {H : ℝ≥0} (hH : 0 < H)
    {l : ℝ} (hl : 0 < l) :
    μ.real (reflectedHit (B ()) hc H l) = 1 - survivalSeries (ell H l) := by
  have hA := measurableSet_tube
    (fun t ↦ (((reflectedBrownianPath_adapted ℱ 0 (B ()) hc (hB.adapted ())) t).mono
      (ℱ.le t)).measurable)
    (fun ω ↦ reflectedBrownianPath_continuous (le_refl 0) _ (hc ω)) H l
  rw [reflectedHit_eq_compl_tube, measureReal_compl hA,
    show μ.real univ = 1 from by simp,
    reflected_survival_series hB hc hH (le_refl 0) hl.le hl, mul_zero,
    mixedCosineSeries_zero]

end
end MindFormal.A699Shared

import MindFormal.Tools.A699Shared.ReflectedLevelOrder
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A699Shared
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter BrownianAbsorption
open scoped NNReal ENNReal

theorem reflectedHit_deadline_monotone {Ω : Type*} (W : ℝ≥0 → Ω → ℝ)
    (hc : ∀ ω, Continuous fun t ↦ W t ω) (l : ℝ) :
    Monotone (fun H ↦ reflectedHit W hc H l) := by
  intro H K hHK ω hω
  obtain ⟨t, ht, hh⟩ := hω
  exact ⟨t, ht.trans hHK, hh⟩

variable {Ω : Type*} [mΩ : MeasurableSpace Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : Unit → ℝ≥0 → Ω → ℝ}

omit [IsProbabilityMeasure μ] in
/-- A positive Brownian ramp tube crosses the level between any two
distinct deadlines. This gives strict time order for the actual first-hit
event without differentiating an alternating spectral series. -/
theorem reflectedHit_deadline_difference_pos (hB : BrownianFiltration μ ℱ B)
    (hc : ∀ ω, Continuous fun t ↦ B () t ω) {H K : ℝ≥0} (hHK : H < K)
    {l : ℝ} (hl : 0 < l) :
    0 < μ (reflectedHit (B ()) hc K l \ reflectedHit (B ()) hc H l) := by
  have hK : 0 < (K : ℝ) := lt_of_le_of_lt H.coe_nonneg hHK
  have hd : 0 < (H : ℝ) + K := by positivity
  let q := 2 * l / ((H : ℝ) + K)
  let ε := l * ((K : ℝ) - H) / (8 * ((H : ℝ) + K))
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have hε : 0 < ε := by dsimp [ε]; exact div_pos (mul_pos hl (sub_pos.2 hHK)) (by positivity)
  have hlow : q * H + 2 * ε < l := by
    have he : q * H = l - 8 * ε := by
      dsimp [q, ε]
      field_simp
      ring
    linarith
  have hhigh : l < q * K - 2 * ε := by
    have he : q * K = l + 8 * ε := by
      dsimp [q, ε]
      field_simp
      ring
    linarith
  have hp := BrownianTube.brownian_translatedTube (hB.brownian ())
    (fun t ↦ q * t) (continuous_const.mul NNReal.continuous_coe) (by simp) K hε
  apply hp.trans_le
  apply measure_mono_ae
  filter_upwards [(hB.brownian ()).eval_zero_ae_eq_zero] with ω h0
  intro htube
  have hclose (t : ℝ≥0) (ht : t ≤ K) := reflected_ramp_bound hq hε.le
    (fun s ↦ B () s ω) (hc ω) K
    (fun s hs ↦ by rw [h0, sub_zero]; exact (htube s hs).le) t ht
  constructor
  · refine ⟨K, le_rfl, ?_⟩
    linarith [(abs_le.1 (hclose K le_rfl)).1]
  · rintro ⟨t, ht, hh⟩
    have htq : q * t ≤ q * H := mul_le_mul_of_nonneg_left
      (show (t : ℝ) ≤ H from ht) hq
    linarith [(abs_le.1 (hclose t (ht.trans hHK.le))).2]

theorem reflectedHit_deadline_strictMono (hB : BrownianFiltration μ ℱ B)
    (hc : ∀ ω, Continuous fun t ↦ B () t ω) {l : ℝ} (hl : 0 < l) :
    StrictMono (fun H ↦ μ.real (reflectedHit (B ()) hc H l)) := by
  intro H K hHK
  have hp := reflectedHit_deadline_difference_pos hB hc hHK hl
  have hr : 0 < μ.real (reflectedHit (B ()) hc K l \ reflectedHit (B ()) hc H l) :=
    ENNReal.toReal_pos hp.ne' (measure_ne_top _ _)
  rw [measureReal_sdiff (reflectedHit_deadline_monotone (B ()) hc l hHK.le)
    (reflectedHit_measurable hB hc H l)] at hr
  exact sub_pos.1 hr

end
end MindFormal.A699Shared

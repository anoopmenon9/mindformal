import MindFormal.Tools.A699Shared.CalibratedStoppedPath
import MindFormal.Tools.A699Shared.ReflectedSurvival
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A699Shared
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter BrownianAbsorption
open scoped NNReal

/-- The evaluated positive-horizon calibrated passage probability. Boundary
reads are supplied separately; this expression applies to positive length. -/
def calibratedPassage (ν χ T α x₀ H : ℝ) : ℝ :=
  1 - mixedCosineSeries (ell H (calibratedLength ν χ T α))
    (Real.pi / (2 * calibratedLength ν χ T α) * calibratedTransform ν χ T x₀)

/-- The inverse construction preserves the actual first-hit event, rather
than merely an endpoint distribution. No Brownian law is needed here. -/
theorem calibratedStopped_hit_iff {Ω : Type*} {ν χ α T x₀ : ℝ}
    (hν : 0 < ν) (hα : 0 ≤ α) (hχ : Real.sqrt (2 * ν) * α < χ)
    (hT : 0 ≤ T) (hx : x₀ ∈ Icc 0 α) (H : ℝ≥0)
    (W : ℝ≥0 → Ω → ℝ) (hc : ∀ ω, Continuous fun s ↦ W s ω) (ω : Ω) :
    (∃ t ≤ H, α ≤ calibratedStopped ν χ α T x₀ H W hc t ω) ↔
      ∃ t ≤ H, calibratedLength ν χ T α ≤
        reflectedProcess (calibratedTransform ν χ T x₀) W hc t ω := by
  let z := calibratedTransform ν χ T x₀
  let l := calibratedLength ν χ T α
  let τ := reflectedStopTime z l H W hc ω
  have hz := calibrated_entering_range hν hα hχ hT hx
  constructor
  · rintro ⟨t, ht, hp⟩
    have he := le_antisymm (calibratedStopped_range hν hα hχ hT hx H W hc t ω).2 hp
    have hy := calibratedStopped_transform hν hα hχ hT hx H W hc t ω
    rw [he] at hy
    exact ⟨min t τ, (min_le_left _ _).trans ht, hy.le⟩
  · intro hh
    have hcontact : reflectedProcess z W hc τ ω = l :=
      cappedLevelHit_contact (reflectedBrownianPath_continuous hz.1 _ (hc ω))
        ((reflectedBrownianPath_zero hz.1 _ (hc ω)).trans_le hz.2) hh
    refine ⟨τ, cappedLevelHit_le _ l H ω, ?_⟩
    change α ≤ calibratedInverse ν χ T (reflectedProcess z W hc (min τ τ) ω)
    rw [min_self, hcontact]
    exact (calibrated_inverse_transform hν (calibrated_margin hν.le hα hχ).1
      (calibrated_variance_pos hν.le hα hχ hT ⟨hα, le_rfl⟩)).ge

theorem calibratedStopped_hit_eq_compl_tube {Ω : Type*} {ν χ α T x₀ : ℝ}
    (hν : 0 < ν) (hα : 0 ≤ α) (hχ : Real.sqrt (2 * ν) * α < χ)
    (hT : 0 ≤ T) (hx : x₀ ∈ Icc 0 α) (H : ℝ≥0)
    (W : ℝ≥0 → Ω → ℝ) (hc : ∀ ω, Continuous fun s ↦ W s ω) :
    {ω | ∃ t ≤ H, α ≤ calibratedStopped ν χ α T x₀ H W hc t ω} =
      (tube (reflectedProcess (calibratedTransform ν χ T x₀) W hc)
        H (calibratedLength ν χ T α))ᶜ := by
  ext ω
  rw [mem_ofPred_eq, calibratedStopped_hit_iff hν hα hχ hT hx H W hc ω]
  have hz := calibrated_entering_range hν hα hχ hT hx
  constructor
  · rintro ⟨t, ht, hl⟩ hω
    exact (not_le_of_gt (hω t ht)) (hl.trans (le_abs_self _))
  · intro hn
    by_contra hh
    apply hn
    intro t ht
    change |reflectedBrownianPath (calibratedTransform ν χ T x₀) _ (hc ω) t| < _
    rw [abs_of_nonneg (reflectedBrownianPath_nonneg hz.1 _ (hc ω) t)]
    exact lt_of_not_ge (fun h ↦ hh ⟨t, ht, h⟩)

variable {Ω : Type*} [mΩ : MeasurableSpace Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : Unit → ℝ≥0 → Ω → ℝ}

/-- RC7.6 evaluated on the constructed physical calibrated path: the
probability of awareness by H is the full cosine series, from every
entering state between the physical floor and awareness. The first-hit
identity, reflecting boundary and absorbing endpoint are proved. The
original Brownian source and continuous realization are the only random
inputs; the state-dependent SDE is constructed in `CalibratedStoppedSDE`. -/
theorem calibrated_passage_series (hB : BrownianFiltration μ ℱ B)
    (hc : ∀ ω, Continuous fun s ↦ B () s ω) {H : ℝ≥0} (hH : 0 < H)
    {ν χ α T x₀ : ℝ} (hν : 0 < ν) (hα : 0 < α)
    (hχ : Real.sqrt (2 * ν) * α < χ) (hT : 0 ≤ T) (hx : x₀ ∈ Icc 0 α) :
    μ.real {ω | ∃ t ≤ H, α ≤ calibratedStopped ν χ α T x₀ H (B ()) hc t ω} =
      calibratedPassage ν χ T α x₀ H := by
  have hz := calibrated_entering_range hν hα.le hχ hT hx
  have hl := calibrated_length_pos hν hα hχ hT
  have hm := reflectedBrownianPath_adapted ℱ (calibratedTransform ν χ T x₀)
    (B ()) hc (hB.adapted ())
  have hA := measurableSet_tube (fun t ↦ ((hm t).mono (ℱ.le t)).measurable)
    (fun ω ↦ reflectedBrownianPath_continuous hz.1 _ (hc ω)) H (calibratedLength ν χ T α)
  rw [calibratedStopped_hit_eq_compl_tube hν hα.le hχ hT hx H (B ()) hc]
  change μ.real (tube (fun t ω ↦ reflectedBrownianPath (calibratedTransform ν χ T x₀)
    (fun s ↦ B () s ω) (hc ω) t) H (calibratedLength ν χ T α))ᶜ = _
  rw [measureReal_compl hA]
  rw [show μ.real univ = 1 from by simp,
    reflected_survival_series hB hc hH hz.1 hz.2 hl]
  rfl

theorem calibrated_passage_truncation {ν χ α T x₀ H : ℝ}
    (hν : 0 < ν) (hα : 0 < α) (hχ : Real.sqrt (2 * ν) * α < χ)
    (hT : 0 ≤ T) (hH : 0 < H) (J : ℕ) :
    |calibratedPassage ν χ T α x₀ H -
      (1 - (4 / Real.pi) * ∑ j ∈ Finset.range J,
        mixedCosineTerm (ell H (calibratedLength ν χ T α))
          (Real.pi / (2 * calibratedLength ν χ T α) * calibratedTransform ν χ T x₀) j)| ≤
      (4 / Real.pi) * magnitude (ell H (calibratedLength ν χ T α)) J /
        (1 - Real.exp (-8 * ell H (calibratedLength ν χ T α) * ((J : ℝ) + 1))) := by
  have h := mixedCosine_truncation (ell_pos hH (calibrated_length_pos hν hα hχ hT))
    (Real.pi / (2 * calibratedLength ν χ T α) * calibratedTransform ν χ T x₀) J
  unfold calibratedPassage
  rwa [show (1 - mixedCosineSeries _ _) - (1 - (4 / Real.pi) *
    ∑ j ∈ Finset.range J, mixedCosineTerm _ _ j) =
      -(mixedCosineSeries (ell H (calibratedLength ν χ T α))
        (Real.pi / (2 * calibratedLength ν χ T α) * calibratedTransform ν χ T x₀) -
          (4 / Real.pi) * ∑ j ∈ Finset.range J, mixedCosineTerm _ _ j) by ring, abs_neg]

end
end MindFormal.A699Shared

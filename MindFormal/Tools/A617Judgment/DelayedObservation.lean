import MindFormal.Tools.A617Judgment.EpisodeProgressive
set_option linter.style.header false

namespace MindFormal.A617Judgment.Episodes
noncomputable section
open Set MeasureTheory
open LevyStochCalc.Probability
variable {Ω : Type*} [mΩ : MeasurableSpace Ω]

/-- An observation needs to be available at query onset, rather than at
the beginning of acquisition. No independence from that past is assumed. -/
theorem delayed_observation {ℱ : Filtration ℝ mΩ} (t₀ : ℝ) (Y : Ω → ℝ)
    (hY : Measurable[ℱ t₀] Y) :
    ProgressivelyMeasurable ℱ (fun ω t ↦ if t ≤ t₀ then 0 else Y ω) := by
  apply ProgressivelyMeasurable.of_isStronglyProgressive
  intro t
  let : MeasurableSpace Ω := ℱ t
  by_cases ht : t ≤ t₀
  · have he : (fun p : Iic t × Ω ↦ if (p.1 : ℝ) ≤ t₀ then 0 else Y p.2)=
        (fun _ : Iic t × Ω ↦ (0 : ℝ)) := by
      funext p
      exact ite_eq_left (p.1.property.trans ht)
    rw [he]
    exact stronglyMeasurable_const
  · exact ((measurable_const : Measurable (fun _ : Iic t × Ω ↦ (0 : ℝ))).ite
      (measurableSet_Iic.preimage (measurable_subtype_coe.comp measurable_fst))
      ((hY.mono (ℱ.mono (not_le.mp ht).le) le_rfl).comp measurable_snd)).stronglyMeasurable

end
end MindFormal.A617Judgment.Episodes

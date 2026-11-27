import MindFormal.Tools.CompanionSocial.FairBit

set_option linter.style.header false

namespace MindFormal.CompanionSocial
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal

variable {Ω : Type*} [MeasurableSpace Ω]

def revealTail (μ : Measure Ω) (T : Ω → ℝ≥0∞) (H : ℝ≥0) : ℝ≥0∞ :=
  μ {ω | (H : ℝ≥0∞) < T ω}

/-- Almost-sure finite reveal, rather than a postulated tail limit,
implies vanishing tails on the cofinal natural deadlines. -/
theorem revealTail_tendsto (μ : Measure Ω) [IsProbabilityMeasure μ]
    (T : Ω → ℝ≥0∞) (hT : Measurable T) (finite : ∀ᵐ ω ∂μ, T ω ≠ ⊤) :
    Tendsto (fun n : ℕ ↦ revealTail μ T n) atTop (𝓝 0) := by
  let A : ℕ → Set Ω := fun n ↦ {ω | (n : ℝ≥0∞) < T ω}
  have hA : ∀ n, MeasurableSet (A n) := fun _ ↦ measurableSet_lt measurable_const hT
  have ha : Antitone A := by
    intro m n h ω hn
    change (m : ℝ≥0∞) < T ω
    change (n : ℝ≥0∞) < T ω at hn
    exact lt_of_le_of_lt (by exact_mod_cast h) hn
  have hz : μ (⋂ n, A n) = 0 := by
    have hn : ∀ᵐ ω ∂μ, ω ∉ ⋂ n, A n := by
      filter_upwards [finite] with ω hω hm
      obtain ⟨n, hn⟩ := ENNReal.exists_nat_gt hω
      exact (not_lt_of_ge hn.le) ((mem_iInter.mp hm) n)
    have he : {ω | ¬ω ∉ ⋂ n, A n} = ⋂ n, A n := by
      ext ω
      simp only [mem_ofPred_eq, not_not]
    rw [← he]
    exact ae_iff.mp hn
  have ht := tendsto_measure_iInter_atTop (μ := μ)
    (fun n ↦ (hA n).nullMeasurableSet) ha ⟨0, measure_ne_top _ _⟩
  simpa [hz, A, revealTail, Function.comp_def] using ht

theorem revealTail_infimum (μ : Measure Ω) [IsProbabilityMeasure μ]
    (T : Ω → ℝ≥0∞) (hT : Measurable T) (finite : ∀ᵐ ω ∂μ, T ω ≠ ⊤)
    (C : ℝ≥0∞) (hC : C ≠ 0) : (⨅ H : ℝ≥0, revealTail μ T H / C) = 0 := by
  have ht : Tendsto (fun n : ℕ ↦ revealTail μ T n / C) atTop (𝓝 0) := by
    simpa only [Function.comp_def, ENNReal.zero_div] using
      ((ENNReal.continuous_div_const C hC).tendsto 0).comp
      (revealTail_tendsto μ T hT finite)
  have hi : (⨅ n : ℕ, revealTail μ T n / C) = 0 :=
    iInf_eq_of_forall_le_of_tendsto (fun _ ↦ bot_le) ht
  have hb : (⨅ H : ℝ≥0, revealTail μ T H / C) ≤ 0 := by
    rw [← hi]
    exact le_iInf fun n ↦ iInf_le (fun H : ℝ≥0 ↦ revealTail μ T H / C) n
  exact le_antisymm hb bot_le

end
end MindFormal.CompanionSocial

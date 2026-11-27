import MindFormal.Tools.A695LogicPaper.PaperGameBilling

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.A695LogicPaper.PaperGames
noncomputable section
open Set MeasureTheory
open scoped symmDiff
variable {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
  (μ : Measure Ω) [IsProbabilityMeasure μ]

/-- Coupling until actual exposure bounds the difference on every measurable
record event, hence the complete record total variation. No noisy exploratory
exposure is discarded. -/
theorem record_total_variation_bound (record0 record1 : Ω → X)
    (hm0 : Measurable record0) (hm1 : Measurable record1)
    (exposure : Set Ω) (d : ℝ) (hp : μ.real exposure ≤ d)
    (hc : ∀ ω,ω∉exposure → record0 ω=record1 ω) :
    ∀ A : Set X,MeasurableSet A →
      |(μ.map record0).real A-(μ.map record1).real A| ≤ d := by
  intro A hA
  rw [map_measureReal_apply hm0 hA,map_measureReal_apply hm1 hA]
  apply (abs_measureReal_sub_le_measureReal_symmDiff
    (hA.preimage hm0).nullMeasurableSet (hA.preimage hm1).nullMeasurableSet).trans
  apply (measureReal_mono (μ:=μ) ?_).trans hp
  intro ω hω
  by_contra hn
  have he:=hc ω hn
  rcases hω with h | h
  · exact h.2 (by simpa only [mem_preimage,← he] using h.1)
  · exact h.2 (by simpa only [mem_preimage,he] using h.1)

omit [MeasurableSpace X] in
/-- Opposite forecasts on indistinguishable records must pay at least the
unexposed mass in combined error. The same measurable reader is applied to
both actual records. -/
theorem opposite_record_forecast (record0 record1 : Ω → X) (reader : X → Bool)
    (exposure : Set Ω) (hm : MeasurableSet exposure) (d : ℝ)
    (hp : μ.real exposure ≤ d) (hc : ∀ ω,ω∉exposure → record0 ω=record1 ω) :
    1-d ≤ μ.real {ω | reader (record0 ω)≠false}+
      μ.real {ω | reader (record1 ω)≠true} := by
  apply unexposed_forecast_obstruction μ _ _ exposure hm d hp
  intro ω hω
  have he:=congrArg reader (hc ω hω)
  change reader (record0 ω)≠false ∨ reader (record1 ω)≠true
  cases h : reader (record0 ω)
  · exact Or.inr (by rw [← he,h];decide)
  · exact Or.inl (by decide)

end
end MindFormal.A695LogicPaper.PaperGames

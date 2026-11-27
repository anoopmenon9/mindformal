import MindFormal.Tools.BinaryInformation

set_option linter.style.header false

namespace MindFormal.A678NativeEncounter
noncomputable section
open Set MeasureTheory

variable {Ω Y : Type*} [MeasurableSpace Ω] [MeasurableSpace Y]

/-- Coupling bounds use only the chance of exposing a diagnostic branch;
no independence or discrete record alphabet is needed. -/
theorem exposure_tv (ρ : Measure Ω) [IsProbabilityMeasure ρ]
    (f g : Ω → Y) (hf : Measurable f) (hg : Measurable g)
    (bad : Set Ω) (same : ∀ ω ∉ bad, f ω = g ω) :
    Page.totalVariation (ρ.map f) (ρ.map g) ≤ ρ.real bad := by
  have event (f g : Ω → Y) (hf : Measurable f) (hg : Measurable g)
      (same : ∀ ω ∉ bad, f ω = g ω) (s : Set Y) (hs : MeasurableSet s) :
      (ρ.map f).real s ≤ (ρ.map g).real s + ρ.real bad := by
    rw [Measure.real, Measure.map_apply hf hs, Measure.real, Measure.map_apply hg hs]
    apply (measureReal_mono (s₂ := g ⁻¹' s ∪ bad) ?_).trans
      (measureReal_union_le _ _)
    intro ω hω
    by_cases hb : ω ∈ bad
    · exact Or.inr hb
    · apply Or.inl
      change g ω ∈ s
      change f ω ∈ s at hω
      rwa [← same ω hb]
  rw [(Page.totalVariation_attained (ρ.map f) (ρ.map g)).1]
  have h := event g f hg hf (fun ω hω ↦ (same ω hω).symm)
    (Page.densityDecision (ρ.map f) (ρ.map g))
    (Page.densityDecision_measurable (ρ.map f) (ρ.map g))
  linarith

/-- Equal-frequency classification cannot exceed the exposure price. -/
theorem exposure_accuracy (ρ : Measure Ω) [IsProbabilityMeasure ρ]
    (f g : Ω → Y) (hf : Measurable f) (hg : Measurable g)
    (bad : Set Ω) (same : ∀ ω ∉ bad, f ω = g ω)
    (p : ℝ) (hp : ρ.real bad ≤ p) (decision : Set Y) (hd : MeasurableSet decision) :
    1 - Page.binaryRisk (ρ.map f) (ρ.map g) decision ≤ (1 + p) / 2 := by
  have h := Page.binary_errors_lower (ρ.map f) (ρ.map g) hd
  have ht := (exposure_tv ρ f g hf hg bad same).trans hp
  dsimp only [Page.binaryRisk]
  linarith

/-- Localization/forcing/dose failures and innovation failures add, with
no independence. This applies also when one of the failure sets is null. -/
theorem acquisition_failure_bill (ρ : Measure Ω) [IsProbabilityMeasure ρ]
    (failure region noise : Set Ω) (h : failure ⊆ region ∪ noise)
    (ε price : ℝ) (hr : ρ.real region ≤ ε) (hn : ρ.real noise ≤ price) :
    ρ.real failure ≤ ε + price :=
  (measureReal_mono h).trans ((measureReal_union_le _ _).trans (add_le_add hr hn))

end
end MindFormal.A678NativeEncounter

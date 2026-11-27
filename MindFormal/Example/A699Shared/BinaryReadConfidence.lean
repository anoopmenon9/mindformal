import MindFormal.Example.A699Shared.SeedReadMargins
import MindFormal.Example.AstraCarried.BatteryUnion
import MindFormal.Tools.A699Shared.PastComplement
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A699Shared
noncomputable section
open Set MeasureTheory AstraCarried
variable {Ω : Type*} [m₀ : MeasurableSpace Ω] {N : ℕ}

/-- The complete-history conditional arrival chance inherits the
strict helping or harming bounds from a joint arrival/retention read.
No success probability is assumed by the concrete seed constructors. -/
theorem conditional_binary_read_confidence (μ : Measure Ω) [IsProbabilityMeasure μ]
    (past : Set.Iic m₀) {A : Set Ω} (hA : MeasurableSet[past.1] A)
    {J : Type*} [Fintype J] (E : StateExperiment Ω N 1 Unit Unit J)
    (c H α ε : ℝ) (accepted high : Bool) (recipient first : Fin N)
    (hprob : ∀ F : Set Ω, MeasurableSet[past.1] F → F ≤ᵐ[μ] A → 0 < μ.real F →
      1-ε ≤ μ.real (F ∩ (binarySeedRead accepted high recipient first).event E c H α)/μ.real F) :
    ∀ᵐ ω ∂μ, ω ∈ A →
      (accepted=true → 1-ε ≤ conditionalProbability μ past.1 (arrival E c H α recipient) ω) ∧
      (accepted=false → conditionalProbability μ past.1 (arrival E c H α recipient) ω ≤ ε) := by
  have hbase (B : Set Ω) (hB : MeasurableSet B)
      (hsub : (binarySeedRead accepted high recipient first).event E c H α ⊆ B) :
      ∀ᵐ ω ∂μ, ω ∈ A → 1-ε ≤ conditionalProbability μ past.1 B ω := by
    apply conditionalProbability_lower_of_ratio μ past.1 past.2 hA hB (1-ε)
    intro F hF hFA hpos
    apply (hprob F hF hFA hpos).trans
    apply div_le_div_of_nonneg_right _ hpos.le
    apply measureReal_mono _ (measure_ne_top _ _)
    exact inter_subset_inter_right _ hsub
  cases accepted with
  | true =>
    have hc := hbase (arrival E c H α recipient) (arrival_measurable _ _ _ _ _) (by
      intro ω hω
      exact hω.1 recipient (by simp [binarySeedRead]))
    filter_upwards [hc] with ω hω hωA
    exact ⟨fun _ ↦ hω hωA,by simp⟩
  | false =>
    have hc := hbase (arrival E c H α recipient)ᶜ (arrival_measurable _ _ _ _ _).compl (by
      intro ω hω
      exact hω.2.1 recipient (by simp [binarySeedRead]))
    have he := conditionalProbability_compl μ past.1 past.2 (arrival_measurable E c H α recipient)
    filter_upwards [hc,he] with ω hω heω hωA
    refine ⟨by simp,fun _ ↦ ?_⟩
    have hh := hω hωA
    rw [heω] at hh
    linarith

end
end MindFormal.A699Shared

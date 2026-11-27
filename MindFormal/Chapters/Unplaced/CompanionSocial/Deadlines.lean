import MindTag
import MindFormal.Tools.CompanionSocial.Deadlines

set_option linter.style.header false

namespace MindFormal.CompanionSocial
noncomputable section
open Set MeasureTheory Filter Topology
open scoped NNReal ENNReal

/-- 19.5.5: the supplied complete exactly revealing records, at EVERY
finite nonnegative deadline, have optimal risks p_H/2 and p_H/4. Almost-sure
finite T proves both fixed-deadline infima zero; positive finite tails make
every measurable predictor's risk strictly positive. Waiting to random T
is not a member of this fixed-deadline family. Record spaces may depend
on the deadline. No successful decoder is supplied as a premise. -/
@[clause "19.5" 5]
theorem result_19_5_5 {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (T : Ω → ℝ≥0∞) (hT : Measurable T)
    (finite : ∀ᵐ ω ∂μ, T ω ≠ ⊤)
    (positive : ∀ H : ℝ≥0, revealTail μ T H ≠ 0)
    (R : ℝ≥0 → Type*) [∀ H, MeasurableSpace (R H)]
    (B : ∀ H, BitRecord (R H)) (A : ∀ H, Set (R H))
    (measurable : ∀ H, MeasurableSet (A H))
    (mass : ∀ H, (B H).recordLaw (A H) = revealTail μ T H)
    (fair : ∀ H, ∀ᵐ r ∂(B H).recordLaw, r ∈ A H → (B H).posterior r = 1 / 2)
    (reveal : ∀ H, ∀ᵐ r ∂(B H).recordLaw,
      r ∉ A H → (B H).posterior r = 0 ∨ (B H).posterior r = 1) :
    (∀ H, ∃ d : R H → Bool, ∃ a : R H → ℝ,
      Measurable d ∧ Measurable a ∧
      binaryRisk (B H) d = revealTail μ T H / 2 ∧
      squareRisk (B H) a = revealTail μ T H / 4 ∧
      (∀ e, Measurable e → binaryRisk (B H) d ≤ binaryRisk (B H) e) ∧
      (∀ e, Measurable e → squareRisk (B H) a ≤ squareRisk (B H) e)) ∧
    (⨅ H : ℝ≥0, ⨅ d : {d : R H → Bool // Measurable d}, binaryRisk (B H) d.val) = 0 ∧
    (⨅ H : ℝ≥0, ⨅ a : {a : R H → ℝ // Measurable a}, squareRisk (B H) a.val) = 0 ∧
    ∀ H, (∀ d, Measurable d → 0 < binaryRisk (B H) d) ∧
      (∀ a, Measurable a → 0 < squareRisk (B H) a) := by
  have attain H := exact_reveal (B H) (A H) (measurable H) (fair H) (reveal H)
  have bestb H : (⨅ d : {d : R H → Bool // Measurable d}, binaryRisk (B H) d.val) =
      revealTail μ T H / 2 := by
    apply le_antisymm
    · obtain ⟨d, a, hd, ha, hb, hs, ho, hp⟩ := attain H
      exact (iInf_le _ ⟨d, hd⟩).trans_eq (hb.trans (congrArg (fun p : ℝ≥0∞ ↦ p / 2) (mass H)))
    · apply le_iInf
      intro d
      rw [← mass H]
      exact binary_lower (B H) (A H) (measurable H) (fair H) d.val d.property
  have bests H : (⨅ a : {a : R H → ℝ // Measurable a}, squareRisk (B H) a.val) =
      revealTail μ T H / 4 := by
    apply le_antisymm
    · obtain ⟨d, a, hd, ha, hb, hs, ho, hp⟩ := attain H
      exact (iInf_le _ ⟨a, ha⟩).trans_eq (hs.trans (congrArg (fun p : ℝ≥0∞ ↦ p / 4) (mass H)))
    · apply le_iInf
      intro a
      rw [← mass H]
      exact square_lower (B H) (A H) (measurable H) (fair H) a.val a.property
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro H
    simpa only [mass H] using attain H
  · simp_rw [bestb]
    exact revealTail_infimum μ T hT finite 2 (by norm_num)
  · simp_rw [bests]
    exact revealTail_infimum μ T hT finite 4 (by norm_num)
  · intro H
    constructor
    · intro d hd
      have hb := binary_lower (B H) (A H) (measurable H) (fair H) d hd
      rw [mass H] at hb
      exact (ENNReal.div_pos (positive H) (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)).trans_le hb
    · intro a ha
      have hs := square_lower (B H) (A H) (measurable H) (fair H) a ha
      rw [mass H] at hs
      exact (ENNReal.div_pos (positive H) (by norm_num : (4 : ℝ≥0∞) ≠ ⊤)).trans_le hs

end
end MindFormal.CompanionSocial

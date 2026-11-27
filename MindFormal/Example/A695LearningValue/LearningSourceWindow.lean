import MindFormal.Example.A695LearningValue.LearningOriginalRows
import MindFormal.Tools.A695LearningValue.SourceWindowIndependence
import MindFormal.Tools.A695LearningValue.SourceWindowLaw
import MindFormal.Run.A695LearningValue.NativeRecallComparison

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A695LearningValue.LearningLeading
noncomputable section
open Set MeasureTheory A595Carried A595Carried.Omission
open scoped NNReal

variable {N : ℕ} (P : Parameters) (D : Display N) (s : Sources N → ℝ)
  (hs : ∀ j, 0 < s j) {Ω : Type*} [MeasurableSpace Ω]
  (B : EquationGround Ω (Sources N)) (hB : CompletedEquationGround B) (H : ℝ≥0)

theorem mixedSourceGround : BrownianFiltration B.μ B.filtration B.brownian :=
  ⟨B.isBrownian,B.adapted,B.joint_independent,B.future_independent⟩

/-- The window entering the native scalar comparison is the original
finite source window, simultaneously on every activity row. -/
theorem mixed_window_rows (c L : ℝ≥0) (hcH : c + L ≤ H) :
    ∀ᵐ z ∂B.μ,∀ i (t : HorizonTime (L : ℝ)),
      ((mixedExperiment P D s hs B hB H).supportHistory z).driver
          ((c : ℝ)+t).toNNReal (.inr (.inl i))-
        ((mixedExperiment P D s hs B hB H).supportHistory z).driver c (.inr (.inl i))=
      s (.inr (.inl i))*(sourceWindow (mixedSourceGround B) c L z (.inr (.inl i))
          (realTime L t)-sourceWindow (mixedSourceGround B) c L z (.inr (.inl i))
          ⟨0,bot_le,bot_le⟩) := by
  filter_upwards [mixed_original_rows P D s hs B hB H,
    sourceWindow_original (mixedSourceGround B) c L] with z hz hw i t
  have ht : ((c : ℝ)+t).toNNReal=c+realTime L t := by
    apply NNReal.coe_injective
    rw [Real.coe_toNNReal _ (by linarith [c.coe_nonneg,t.property.1])]
    rfl
  have hr (u : ℝ≥0) (hu : u ≤ H) :
      ((mixedExperiment P D s hs B hB H).supportHistory z).driver u (.inr (.inl i))=
        s (.inr (.inl i))*B.brownian (.inr (.inl i)) u z := by
    simpa only [noiseRow] using hz u hu (.inr (.inl i))
  rw [ht,hr (c+realTime L t) (by
    exact (add_le_add le_rfl (show (realTime L t : ℝ≥0) ≤ L from t.property.2)).trans hcH),
    hr c ((le_add_of_nonneg_right (show (0 : ℝ≥0) ≤ L from bot_le)).trans hcH)]
  rw [hw (.inr (.inl i)) (realTime L t),hw (.inr (.inl i)) ⟨0,bot_le,bot_le⟩]
  simp only [add_zero]
  ring

end
end MindFormal.A695LearningValue.LearningLeading

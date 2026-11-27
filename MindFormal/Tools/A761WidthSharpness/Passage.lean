import MindFormal.Tools.A739PassageEvaluation.HeldBracket
import MindFormal.Tools.A699Shared.HeldLaw
import MindFormal.Tools.A699Shared.PassageTime
import MindFormal.Tools.A699Shared.HeldGeometry
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

/-! The constant-target comparison of 11.11 (`sourceComparison`, `𝔉_H[T] = sourcePassage`)
is the held reflected OU path of the installed change-of-measure tools, so its passage
probability is continuous in the held target (the equivalent-law price of a target shift,
with no boundary atom assumed). -/
namespace MindFormal.A761WidthSharpness
noncomputable section
open Set MeasureTheory ProbabilityTheory
open MindFormal.A699Shared MindFormal.A739PassageEvaluation
open MindFormal.DeterministicBrownianShift.Joint
open scoped NNReal ENNReal

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 mΩ} {B : Unit → ℝ≥0 → Ω → ℝ}

omit [IsProbabilityMeasure μ] in
/-- The constant-target comparison is the held reflected OU path. -/
theorem sourceComparison_held (hB : BrownianFiltration μ ℱ B) (H ν : ℝ≥0) (T : ℝ)
    {x0 : ℝ} (hx0 : 0 ≤ x0) (χ : ℝ) (ω : Ω) :
    sourceComparison hB H ν (fun _ ↦ T) intervalIntegrable_const x0 χ ω =
      heldPath ν χ H T x0 (sourcePaths hB H ω ()) := by
  unfold sourceComparison heldPath
  exact held_scalar_eq H.coe_nonneg ν T hx0 _ _
    (movingScalar_dynamics H.coe_nonneg ν (fun _ ↦ T) intervalIntegrable_const hx0 _)
    (movingScalar_initial H.coe_nonneg ν (fun _ ↦ T) intervalIntegrable_const hx0 _)

omit [IsProbabilityMeasure μ] in
/-- `𝔉_H[T]` is the held passage probability of the installed tools. -/
theorem sourcePassage_held (hB : BrownianFiltration μ ℱ B) (H ν : ℝ≥0) (T : ℝ)
    {x0 : ℝ} (hx0 : 0 ≤ x0) (χ α : ℝ) :
    sourcePassage hB H ν (fun _ ↦ T) intervalIntegrable_const x0 χ α =
      heldPassage hB ν χ H x0 α T := by
  unfold sourcePassage heldPassage heldEvent
  congr 1
  ext ω
  simp only [mem_ofPred_eq, sourceComparison_held hB H ν T hx0 χ ω]
  have h := compactFirstHit_le H.coe_nonneg α (heldPath ν χ H T x0 (sourcePaths hB H ω ())) H
  constructor
  · rintro ⟨t, ht⟩
    have : compactFirstHit H.coe_nonneg α (heldPath ν χ H T x0 (sourcePaths hB H ω ())) ≤
        (H : ℝ≥0∞) := by
      refine h.mpr ⟨t.val.toNNReal, Real.toNNReal_le_iff_le_coe.mpr t.property.2, ?_⟩
      rwa [ContinuousMap.coe_IccExtend, Real.coe_toNNReal _ t.property.1,
        IccExtend_of_mem _ _ t.property]
    exact_mod_cast this
  · intro hle
    obtain ⟨s, hs, hα⟩ := h.mp (by exact_mod_cast hle)
    refine ⟨⟨s, s.coe_nonneg, by exact_mod_cast hs⟩, ?_⟩
    rwa [ContinuousMap.coe_IccExtend, IccExtend_of_mem _ _ ⟨s.coe_nonneg, by exact_mod_cast hs⟩]
      at hα

/-- `𝔉_H[T]` is continuous in the held target `T`. -/
theorem sourcePassage_continuous (hB : BrownianFiltration μ ℱ B) (H ν : ℝ≥0) {χ : ℝ}
    (hχ : χ ≠ 0) {x0 : ℝ} (hx0 : 0 ≤ x0) (α : ℝ) :
    Continuous fun T : ℝ ↦
      sourcePassage hB H ν (fun _ ↦ T) intervalIntegrable_const x0 χ α := by
  simp_rw [sourcePassage_held hB H ν _ hx0]
  exact heldPassage_continuous hB ν hχ H hx0 α

end
end MindFormal.A761WidthSharpness

import MindFormal.Chapters.Ch07Concepts.A695LearningValue.Signed
import MindFormal.Example.A695LearningValue.ConceptEvaluation
import MindFormal.Tools.A695LearningValue.LocalProbability

set_option linter.style.header false
set_option linter.style.longLine false

namespace MindFormal.A695LearningValue.Concept
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld CountableScopeRepair Filter
open scoped NNReal Topology BigOperators

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℝ≥0 mΩ} [ℱ.IsRightContinuous]
    {noise : ℝ} {hn : 0 < noise} {side : Fin 2}
    {B : Sources → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
    {r : PrimitiveGroup.NativeContinuation (group (μ := μ) (ℱ := ℱ) hn side) hB}

theorem complete_path (L : r.Regulator) : (complete L).observed.path = r.path := rfl

theorem write_evaluations (L : r.Regulator) (ω : Ω)
    (hp : ∀ a t, PhysicalMindState (r.path a t ω))
    (hmark : ∀ a c, (r.records 1 ω a c).val.val 0 = (0, Sum.inl 0))
    {t : ℝ} (ht : t ∈ Icc 0 (1 / 8)) :
    writeGain (complete L) 0 ω t = gainEval (initialInput side) (r.path 0 t.toNNReal ω) ∧
    writeLoss (complete L) 0 ω 0 0 t = lossEval (r.path 0 t.toNNReal ω) ∧
    writeSource (complete L) 0 ω 0 0 t = sourceEval (initialInput side) (r.path 0 t.toNNReal ω) := by
  have ht' : (t.toNNReal : ℝ) ≤ 1 / 8 := by rw [Real.coe_toNNReal t ht.1]; exact ht.2
  refine ⟨?_, ?_, ?_⟩
  · change rowGain nativeData (r.rawInput t.toNNReal ω 0) (r.path 0 t.toNNReal ω) = _
    rw [input_initial ht' ω 0]
    exact gain_eval _ _ (hp 0 t.toNNReal)
  · change writerLoss nativeData.β 1 (nativeData.presence _) _ _ = _
    rw [native_beta, native_presence]
    simp only [writerLoss, lossEval, GivenCompleteHistory.state, complete_path]
    ring
  · change writerForcing nativeData.β 1 (nativeData.presence _)
      (nativeData.drive ((r.rawInput t.toNNReal ω 0) 0) ((r.rawMode t.toNNReal ω 0) 0)
        (mindValue (r.path 0 t.toNNReal ω) 0)) _ _ = _
    rw [native_beta, native_presence, native_drive, initial_pulse ω hmark ht' 0,
      input_initial ht' ω 0]
    simp only [writerForcing, sourceEval, GivenCompleteHistory.state, complete_path]
    ring

theorem writer_evaluation (L : r.Regulator) (ω : Ω)
    (hp : ∀ a t, PhysicalMindState (r.path a t ω))
    (hmark : ∀ a c, (r.records 1 ω a c).val.val 0 = (0, Sum.inl 0))
    {t : ℝ} (ht : t ∈ Icc 0 (1 / 8)) :
    GivenCompleteHistory.writer (complete L) 0 ω t.toNNReal (.inl (0, 0)) =
      gainEval (initialInput side) (r.path 0 t.toNNReal ω) *
        (sourceEval (initialInput side) (r.path 0 t.toNNReal ω) -
          lossEval (r.path 0 t.toNNReal ω) * mindRelation (r.path 0 t.toNNReal ω) 0 0) := by
  have he := write_evaluations L ω hp hmark ht
  rw [complete_writer]
  simp only [completeSource, completeLoss, he.1, he.2.1, he.2.2, linkPath,
    GivenCompleteHistory.state, complete_path]
  ring

set_option maxHeartbeats 800000 in
-- The localized equation and constant original rows are removed on a common window.
theorem relation_equation (L : r.Regulator) : ∀ᵐ ω ∂μ, ∀ t ≤ (1 : ℝ≥0),
    mindRelation (r.path 0 t ω) 0 0 = mindRelation (r.path 0 0 ω) 0 0 +
      (∫ s in (0 : ℝ)..(t : ℝ),
        GivenCompleteHistory.writer (complete L) 0 ω s.toNNReal (.inl (0, 0))) +
      ∑ j, noise * data.loading (.inl (0, 0)) j * (B j t ω - B j 0 ω) := by
  filter_upwards [GivenCompleteHistory.coordinate_dynamics (complete L),
    (complete L).equations.coverage, constant_window_innovations L,
    A674GeneralNoise.floor_only_push (complete L) (floor_only L)] with ω he hc hn hp t ht
  obtain ⟨k, hk⟩ := hc 1
  have hh := (he k 0 1 hk (.inl (0, 0))).2 t ht
  rw [(hp 0 t).1 0 0, add_zero, hn k 0 (.inl (0, 0)) t ht (ht.trans hk)] at hh
  simpa only [complete_path, mindRelation] using hh

structure Facts (L : r.Regulator) (ω : Ω) : Prop where
  initial : ∀ a, r.path a 0 ω = start side
  physical : ∀ a t, PhysicalMindState (r.path a t ω)
  marks : ∀ a c, (r.records 1 ω a c).val.val 0 = (0, Sum.inl 0)
  relation : ∀ t ≤ (1 : ℝ≥0),
    mindRelation (r.path 0 t ω) 0 0 = mindRelation (r.path 0 0 ω) 0 0 +
      (∫ s in (0 : ℝ)..(t : ℝ),
        GivenCompleteHistory.writer (complete L) 0 ω s.toNNReal (.inl (0, 0))) +
      ∑ j, noise * data.loading (.inl (0, 0)) j * (B j t ω - B j 0 ω)

theorem facts_ae (L : r.Regulator) : ∀ᵐ ω ∂μ, Facts L ω := by
  filter_upwards [r.initial, (complete L).observed.physical, initial_marks L,
    relation_equation L] with ω hi hp hm he
  exact ⟨hi, hp, hm, he⟩

end
end MindFormal.A695LearningValue.Concept

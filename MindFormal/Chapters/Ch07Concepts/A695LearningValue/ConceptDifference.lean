import MindFormal.Chapters.Ch07Concepts.A695LearningValue.ConceptAlgebra

set_option linter.style.header false
set_option linter.style.longLine false

namespace MindFormal.A695LearningValue.Concept
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld Filter
open scoped NNReal Topology BigOperators

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℝ≥0 mΩ} [ℱ.IsRightContinuous]
    {noise : ℝ} {hn : 0 < noise}
    {B : Sources → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
    {r1 : PrimitiveGroup.NativeContinuation (group (μ := μ) (ℱ := ℱ) hn 1) hB}
    {r0 : PrimitiveGroup.NativeContinuation (group (μ := μ) (ℱ := ℱ) hn 0) hB}

def pairPath (r1 : PrimitiveGroup.NativeContinuation (group (μ := μ) (ℱ := ℱ) hn 1) hB)
    (r0 : PrimitiveGroup.NativeContinuation (group (μ := μ) (ℱ := ℱ) hn 0) hB)
    (ω : Ω) (t : ℝ) : State × State := (r1.path 0 t.toNNReal ω, r0.path 0 t.toNNReal ω)

omit [ℱ.IsRightContinuous] in
theorem pairPath_continuous (ω : Ω) : Continuous (pairPath r1 r0 ω) :=
  ((r1.continuous 0 ω).comp continuous_real_toNNReal).prodMk
    ((r0.continuous 0 ω).comp continuous_real_toNNReal)

theorem difference_continuous : Continuous difference :=
  (relation00_continuous.comp continuous_fst).sub
    (relation00_continuous.comp continuous_snd)

theorem difference_zero (L1 : r1.Regulator) (L0 : r0.Regulator) (ω : Ω)
    (h1 : Facts L1 ω) (h0 : Facts L0 ω) : difference (pairPath r1 r0 ω 0) = 0 := by
  simp only [difference, pairPath, Real.toNNReal_zero, h1.initial, h0.initial,
    relation00, mindRelation, start, sub_self]

theorem difference_integral (L1 : r1.Regulator) (L0 : r0.Regulator) (ω : Ω)
    (h1 : Facts L1 ω) (h0 : Facts L0 ω) {t : ℝ} (ht : t ∈ Icc 0 (1 / 8)) :
    difference (pairPath r1 r0 ω t) =
      ∫ s in (0 : ℝ)..t, stateWriter 1 (r1.path 0 s.toNNReal ω) -
        stateWriter 0 (r0.path 0 s.toNNReal ω) := by
  have ht1 : t.toNNReal ≤ (1 : ℝ≥0) :=
    Real.toNNReal_le_iff_le_coe.mpr (ht.2.trans (by norm_num))
  have he1 := h1.relation t.toNNReal ht1
  have he0 := h0.relation t.toNNReal ht1
  rw [Real.coe_toNNReal t ht.1] at he1 he0
  have hi1 := (stateWriter_continuous 1).comp ((r1.continuous 0 ω).comp continuous_real_toNNReal)
  have hi0 := (stateWriter_continuous 0).comp ((r0.continuous 0 ω).comp continuous_real_toNNReal)
  have hw1 : (∫ s in (0 : ℝ)..t, GivenCompleteHistory.writer (complete L1) 0 ω s.toNNReal (.inl (0, 0))) =
      ∫ s in (0 : ℝ)..t, stateWriter 1 (r1.path 0 s.toNNReal ω) := by
    apply intervalIntegral.integral_congr
    intro s hs
    rw [uIcc_of_le ht.1] at hs
    exact writer_evaluation L1 ω h1.physical h1.marks ⟨hs.1, hs.2.trans ht.2⟩
  have hw0 : (∫ s in (0 : ℝ)..t, GivenCompleteHistory.writer (complete L0) 0 ω s.toNNReal (.inl (0, 0))) =
      ∫ s in (0 : ℝ)..t, stateWriter 0 (r0.path 0 s.toNNReal ω) := by
    apply intervalIntegral.integral_congr
    intro s hs
    rw [uIcc_of_le ht.1] at hs
    exact writer_evaluation L0 ω h0.physical h0.marks ⟨hs.1, hs.2.trans ht.2⟩
  rw [hw1, h1.initial] at he1
  rw [hw0, h0.initial] at he0
  rw [intervalIntegral.integral_sub
    (f := fun s : ℝ ↦ stateWriter 1 (r1.path 0 s.toNNReal ω))
    (g := fun s : ℝ ↦ stateWriter 0 (r0.path 0 s.toNNReal ω))
    (hi1.intervalIntegrable 0 t) (hi0.intervalIntegrable 0 t)]
  dsimp only [difference, pairPath, relation00]
  have hz1 : mindRelation (start 1) 0 0 = 0 := rfl
  have hz0 : mindRelation (start 0) 0 0 = 0 := rfl
  rw [hz1, zero_add] at he1
  rw [hz0, zero_add] at he0
  linarith only [he1, he0]

theorem native_difference_slope (L1 : r1.Regulator) (L0 : r0.Regulator) (ω : Ω)
    (h1 : Facts L1 ω) (h0 : Facts L0 ω) :
    HasDerivWithinAt (fun t ↦ difference (pairPath r1 r0 ω t)) 3 (Ici 0) 0 := by
  let f := fun t : ℝ ↦ stateWriter 1 (r1.path 0 t.toNNReal ω) -
    stateWriter 0 (r0.path 0 t.toNNReal ω)
  have hf : Continuous f :=
    ((stateWriter_continuous 1).comp ((r1.continuous 0 ω).comp continuous_real_toNNReal)).sub
      ((stateWriter_continuous 0).comp ((r0.continuous 0 ω).comp continuous_real_toNNReal))
  have hf0 : f 0 = 3 := by
    simpa only [f, Real.toNNReal_zero, h1.initial, h0.initial] using initial_writer_difference
  have hd := intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable 0 0)
    hf.aestronglyMeasurable.stronglyMeasurableAtFilter hf.continuousAt
  rw [hf0] at hd
  apply (hd.hasDerivWithinAt (s := Ici (0 : ℝ))).congr_of_eventuallyEq_of_mem
  · filter_upwards [Icc_mem_nhdsGE (show (0 : ℝ) < 1 / 8 by norm_num)] with t ht
    exact difference_integral L1 L0 ω h1 h0 ht
  · simp

theorem native_lower_bound (L1 : r1.Regulator) (L0 : r0.Regulator) (ω : Ω)
    (h1 : Facts L1 ω) (h0 : Facts L0 ω) {H : ℝ≥0} (hH : (H : ℝ) ≤ 1 / 8)
    (hcoef : ∀ t ∈ Icc (0 : ℝ) H, LocalCoefficients (pairPath r1 r0 ω t)) :
    lowerEndpoint H ≤ difference (pairPath r1 r0 ω H) := by
  let p := pairPath r1 r0 ω
  have hp := pairPath_continuous (r1 := r1) (r0 := r0) ω
  have hz := difference_continuous.comp hp
  have ha := damping_continuous.comp hp
  have hb := forcing_continuous.comp hp
  have hz0 := difference_zero L1 L0 ω h1 h0
  have heq : ∀ t ∈ Icc (0 : ℝ) H, difference (p t) = difference (p 0) +
      (∫ s in (0 : ℝ)..t, forcing (p s) - damping (p s) * difference (p s)) + 0 := by
    intro t ht
    rw [hz0, zero_add, add_zero, difference_integral L1 L0 ω h1 h0 ⟨ht.1, ht.2.trans hH⟩]
    apply intervalIntegral.integral_congr
    intro s _
    exact writer_difference (p s)
  have hh := Concepts.L79.signed_write_nonneg_damping H.coe_nonneg (by norm_num : (0 : ℝ) ≤ 3)
    (fun t ↦ difference (p t)) (fun _ ↦ 0) (fun t ↦ damping (p t)) (fun t ↦ forcing (p t))
    hz.continuousOn continuous_const.continuousOn (ha.intervalIntegrable 0 H)
    (hb.intervalIntegrable 0 H) heq rfl
    (fun t ht ↦ (local_bounds (hcoef t ht)).1)
    (fun t ht ↦ (local_bounds (hcoef t ht)).2.1)
    (fun t ht ↦ (local_bounds (hcoef t ht)).2.2)
    (by norm_num : (0 : ℝ) ≤ 81 / 100) (by rw [hz0])
    (χ := (H : ℝ) ^ 2) (fun _ _ ↦ by simp only [abs_zero]; positivity)
  have hz0p : difference (p 0) = 0 := hz0
  simpa only [hz0p, mul_zero, zero_add, lowerEndpoint, Concepts.L79.decayIntegral,
    show (3 : ℝ) ≠ 0 by norm_num, ite_false] using hh

end
end MindFormal.A695LearningValue.Concept

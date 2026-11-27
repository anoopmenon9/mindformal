import MindFormal.Tools.A699Shared.SourceGuard
import MindFormal.Tools.A699Shared.HeldRaceGeometry
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A699Shared
noncomputable section
open Set MeasureTheory ProbabilityTheory
open DeterministicBrownianShift.Joint
open scoped NNReal ENNReal

variable {I Ω : Type*} [Fintype I] [mΩ : MeasurableSpace Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : I → ℝ≥0 → Ω → ℝ}

omit [Fintype I] in
theorem like_passage_equal (hB : BrownianFiltration μ ℱ B) (H ν : ℝ≥0)
    (T : ℝ → ℝ) (hT : IntervalIntegrable T volume 0 H) (start χ level : ℝ) (i j : I) :
    μ.real {ω | movingFirstHit H.coe_nonneg ν T hT start level
      (loadedCompactPath χ H (sourcePaths hB H ω i)) ≤ H} =
    μ.real {ω | movingFirstHit H.coe_nonneg ν T hT start level
      (loadedCompactPath χ H (sourcePaths hB H ω j)) ≤ H} := by
  have hi := (sourcePaths_identDistrib hB H i j).comp
    ((movingFirstHit_measurable H.coe_nonneg ν T hT start level).comp
      (loadedCompactPath_measurable χ H))
  exact congrArg ENNReal.toReal (hi.measure_mem_eq (s := Iic (H : ℝ≥0∞)) measurableSet_Iic)

/-- SF11's binomial form for like members, in the original scalar
passage function. A named member supplies the common scalar law; the
heterogeneous theorem also covers an empty bank without choosing one. -/
theorem like_quorum_guard_bounds (hB : BrownianFiltration μ ℱ B)
    {H ν : ℝ≥0} (hH : 0 < H) (hν : 0 < ν) (i₀ : I)
    (T : ℝ → ℝ) (hT : IntervalIntegrable T volume 0 H)
    (hT0 : ∀ s ∈ Icc (0 : ℝ) H, 0 ≤ T s)
    {start χ guard need d : ℝ} (hs : 0 ≤ start) (hχ : 0 < χ) (hd : 0 < d)
    (hsg : start ≤ guard) (hmargin : need + d ≤ guard * Real.exp (-(ν : ℝ) * H)) (m : ℕ) :
    binomialTail (Fintype.card I) m ((1 - keepPrice ν χ H d) * μ.real
      {ω | movingFirstHit H.coe_nonneg ν T hT start guard
        (loadedCompactPath χ H (sourcePaths hB H ω i₀)) ≤ H}) ≤
      sourceQuorumProbability hB H ν (fun _ ↦ T) (fun _ ↦ hT) (fun _ ↦ start)
        (fun _ ↦ χ) (fun _ ↦ need) m ∧
    sourceQuorumProbability hB H ν (fun _ ↦ T) (fun _ ↦ hT) (fun _ ↦ start)
        (fun _ ↦ χ) (fun _ ↦ need) m ≤
      binomialTail (Fintype.card I) m (μ.real {ω | movingFirstHit H.coe_nonneg ν T hT
        start need (loadedCompactPath χ H (sourcePaths hB H ω i₀)) ≤ H}) := by
  have hh := source_quorum_guard_bounds hB hH hν (fun _ ↦ T) (fun _ ↦ hT)
    (fun _ ↦ hT0) (fun _ ↦ start) (fun _ ↦ χ) (fun _ ↦ guard) (fun _ ↦ need)
    (fun _ ↦ d) (fun _ ↦ hs) (fun _ ↦ hχ) (fun _ ↦ hd) (fun _ ↦ hsg)
    (fun _ ↦ hmargin) m
  have hg (i : I) := like_passage_equal hB H ν T hT start χ guard i i₀
  have hn (i : I) := like_passage_equal hB H ν T hT start χ need i i₀
  change poissonBinomial (fun i ↦ (1 - keepPrice ν χ H d) * μ.real
      {ω | movingFirstHit H.coe_nonneg ν T hT start guard
        (loadedCompactPath χ H (sourcePaths hB H ω i)) ≤ H}) m ≤ _ ∧
    _ ≤ poissonBinomial (fun i ↦ μ.real {ω | movingFirstHit H.coe_nonneg ν T hT start need
      (loadedCompactPath χ H (sourcePaths hB H ω i)) ≤ H}) m at hh
  simp only [hg, hn, poissonBinomial_constant] at hh
  exact hh

end
end MindFormal.A699Shared

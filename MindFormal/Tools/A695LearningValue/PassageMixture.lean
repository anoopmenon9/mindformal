import MindFormal.Tools.A695LearningValue.RecallForcing
import Mathlib.MeasureTheory.Integral.Indicator
import Mathlib.MeasureTheory.Measure.Prod

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A695LearningValue
noncomputable section
open Set MeasureTheory ProbabilityTheory ReflectedOU Filter Topology
open DeterministicBrownianShift.Joint
open scoped NNReal

variable {Ω J : Type*} [MeasurableSpace Ω] [Finite J]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℝ≥0 ‹MeasurableSpace Ω›} {B : J → ℝ≥0 → Ω → ℝ}

/-- An entering law with no atom at the tested level preserves the
positive-level no-atom result. Starts above that level are excluded by
the actual path's entering value, rather than by a start-at-zero premise. -/
theorem ou_mixture_no_atom (hB : BrownianFiltration μ ℱ B) (H : ℝ≥0) (j : J)
    (η : Measure ℝ) [IsProbabilityMeasure η] {γ α : ℝ}
    (hγ : 0 < γ) (hα : 0 < α) (hη : ∀ᵐ a ∂η, 0 ≤ a)
    (hηα : η {α} = 0) (v : C(HorizonTime (H : ℝ), ℝ))
    (hv : v ⟨0, le_rfl, H.coe_nonneg⟩ = 0) :
    (η.prod μ) {p | pathMaximum (centeredOU H p.1 γ v (sourcePaths hB H p.2 j))=α}=0 := by
  have hm : Measurable (fun p : ℝ × Ω ↦
      pathMaximum (centeredOU H p.1 γ v (sourcePaths hB H p.2 j))) :=
    (pathMaximum_continuous (H : ℝ)).measurable.comp
      ((centeredOU_joint_continuous H γ).measurable.comp
        (measurable_fst.prodMk (measurable_const.prodMk
          (((measurable_pi_apply j).comp (sourcePaths_measurable hB H)).comp measurable_snd))))
  apply Measure.measure_prod_null_of_ae_null (measurableSet_eq_fun hm measurable_const)
  have hne : ∀ᵐ a ∂η,a ≠ α := by
    simpa only [ae_iff,not_not,Set.ofPred_eq_eq_singleton] using hηα
  filter_upwards [hη,hne] with a ha hna
  rcases lt_or_gt_of_ne hna with hlt | hgt
  · exact ou_maximum_no_atom hB H j ha hγ hα hlt v hv
  · have he : {ω | pathMaximum (centeredOU H a γ v (sourcePaths hB H ω j))=α}=∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro ω hω
      have hl := le_pathMaximum (centeredOU H a γ v (sourcePaths hB H ω j))
        ⟨0,le_rfl,H.coe_nonneg⟩
      rw [centeredOU_initial H ha γ v hv,hω] at hl
      exact (not_le_of_gt hgt) hl
    change μ {ω | pathMaximum (centeredOU H a γ v (sourcePaths hB H ω j))=α}=0
    rw [he,measure_empty]

/-- A positive-level no-atom statement is exactly what is needed to
pass finite-deadline events through almost-sure scalar convergence. -/
theorem passage_measure_tendsto {S I : Type*} [MeasurableSpace S]
    (ν : Measure S) [IsFiniteMeasure ν] (l : Filter I) [IsCountablyGenerated l]
    (X : I → S → ℝ) (Y : S → ℝ) (α : ℝ)
    (hX : ∀ i, Measurable (X i)) (hY : Measurable Y)
    (hlim : ∀ᵐ s ∂ν, Tendsto (fun i ↦ X i s) l (𝓝 (Y s)))
    (hn : ν {s | Y s=α} = 0) :
    Tendsto (fun i ↦ ν {s | α ≤ X i s}) l (𝓝 (ν {s | α ≤ Y s})) := by
  apply tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure l
    (measurableSet_le measurable_const hY)
    (fun i ↦ measurableSet_le measurable_const (hX i))
  have hne : ∀ᵐ s ∂ν,Y s ≠ α := by simpa only [ae_iff,not_not] using hn
  filter_upwards [hlim,hne] with s hs hna
  rcases lt_or_gt_of_ne hna with hlt | hgt
  · filter_upwards [hs.eventually_lt_const hlt] with i hi
    exact iff_of_false (not_le_of_gt hi) (not_le_of_gt hlt)
  · filter_upwards [hs.eventually_const_lt hgt] with i hi
    exact iff_of_true hi.le hgt.le

end
end MindFormal.A695LearningValue

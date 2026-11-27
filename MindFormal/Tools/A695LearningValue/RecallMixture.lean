import MindFormal.Tools.A695LearningValue.RecallProbability
import MindFormal.Tools.A695LearningValue.PassageMixture

set_option linter.style.header false

namespace MindFormal.A695LearningValue
noncomputable section
open Set MeasureTheory ProbabilityTheory
open DeterministicBrownianShift.Joint
open scoped NNReal

variable {Ω J : Type*} [MeasurableSpace Ω] [Countable J]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℝ≥0 ‹MeasurableSpace Ω›} {B : J → ℝ≥0 → Ω → ℝ}

/-- A common entering distribution preserves strict recall order whenever
it puts positive mass below the positive tested gate. -/
theorem recall_mixture_probability_strict (hB : BrownianFiltration μ ℱ B)
    (H : ℝ≥0) (hH : 0 < H) (j : J) (η : Measure ℝ) [IsProbabilityMeasure η]
    {γ α K L : ℝ} (hγ : 0 < γ) (hα : 0 < α) (hKL : K < L)
    (hη : 0 < η (Ico 0 α)) :
    (η.prod μ).real {p | α ≤ pathMaximum
      (centeredOU H p.1 γ (K • recallForcing (H : ℝ)) (sourcePaths hB H p.2 j))} <
    (η.prod μ).real {p | α ≤ pathMaximum
      (centeredOU H p.1 γ (L • recallForcing (H : ℝ)) (sourcePaths hB H p.2 j))} := by
  let peak := fun (c : ℝ) (p : ℝ × Ω) ↦ pathMaximum
    (centeredOU H p.1 γ (c • recallForcing (H : ℝ)) (sourcePaths hB H p.2 j))
  have hm (c : ℝ) : Measurable (peak c) :=
    (pathMaximum_continuous (H : ℝ)).measurable.comp
      ((centeredOU_joint_continuous H γ).measurable.comp
        (measurable_fst.prodMk (measurable_const.prodMk
          (((measurable_pi_apply j).comp (sourcePaths_measurable hB H)).comp measurable_snd))))
  let S := {p | peak K p < α ∧ α < peak L p}
  have hp : 0 < (η.prod μ) S := by
    by_contra hn
    have he : (η.prod μ) S=0 := nonpos_iff_eq_zero.mp (not_lt.mp hn)
    have hz := Measure.measure_ae_null_of_prod_null he
    have hi : Ico 0 α ⊆ {a | ¬ μ (Prod.mk a ⁻¹' S)=0} := by
      intro a ha
      exact ne_of_gt (recall_separating_probability hB H hH j ha.1 hγ hα ha.2 hKL)
    have hzero : η (Ico 0 α)=0 := measure_mono_null hi (ae_iff.mp hz)
    exact (ne_of_gt hη) hzero
  let A := {p | α ≤ peak K p}
  let C := {p | α ≤ peak L p}
  have hA : MeasurableSet A := measurableSet_le measurable_const (hm K)
  have hAC : A ⊆ C := fun p hp ↦ hp.trans (recall_maximum_order H p.1 γ hKL.le _)
  have hd : 0 < (η.prod μ) (C \ A) :=
    hp.trans_le (measure_mono (fun _ hp ↦ ⟨hp.2.le,not_le.mpr hp.1⟩))
  have hr : 0 < (η.prod μ).real (C \ A) :=
    ENNReal.toReal_pos (ne_of_gt hd) (measure_ne_top _ _)
  rw [measureReal_sdiff hAC hA] at hr
  exact sub_pos.mp hr

end
end MindFormal.A695LearningValue

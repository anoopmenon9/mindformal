import MindFormal.Tools.A695LearningValue.RecallSeparation
import MindFormal.Tools.A695LearningValue.RecallOrder
import MindFormal.Tools.A695LearningValue.BrownianPathBall

set_option linter.style.header false

namespace MindFormal.A695LearningValue
noncomputable section
open Set MeasureTheory ProbabilityTheory
open DeterministicBrownianShift.Joint
open scoped NNReal

variable {Ω J : Type*} [MeasurableSpace Ω] [Countable J]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℝ≥0 ‹MeasurableSpace Ω›} {B : J → ℝ≥0 → Ω → ℝ}

omit [IsProbabilityMeasure μ] in
theorem recall_separating_probability (hB : BrownianFiltration μ ℱ B)
    (H : ℝ≥0) (hH : 0 < H) (j : J) {a γ α K L : ℝ}
    (ha : 0 ≤ a) (hγ : 0 < γ) (hα : 0 < α) (haα : a < α) (hKL : K < L) :
    0 < μ {ω |
      pathMaximum (centeredOU H a γ (K • recallForcing (H : ℝ)) (sourcePaths hB H ω j)) < α ∧
      α < pathMaximum (centeredOU H a γ (L • recallForcing (H : ℝ)) (sourcePaths hB H ω j))} := by
  let peak := fun (c : ℝ) (w : C(Icc (0 : ℝ≥0) H, ℝ)) ↦
    pathMaximum (centeredOU H a γ (c • recallForcing (H : ℝ)) w)
  have hc (c : ℝ) : Continuous (peak c) :=
    (pathMaximum_continuous (H : ℝ)).comp ((centeredOU_joint_continuous H γ).comp
      (continuous_const.prodMk (continuous_const.prodMk continuous_id)))
  let S := {w | peak K w < α ∧ α < peak L w}
  have hS : IsOpen S := (isOpen_lt (hc K) continuous_const).inter
    (isOpen_lt continuous_const (hc L))
  obtain ⟨w,hw0,hwK,hwL⟩ := recall_separating_control H hH ha hγ hα haα hKL
  obtain ⟨r,hr,hsub⟩ := Metric.isOpen_iff.mp hS w ⟨hwK,hwL⟩
  exact (brownian_path_ball_pos hB H j w hw0 hr).trans_le
    (measure_mono (fun _ hω ↦ hsub hω))

/-- Strict coefficient order gives strict passage-probability order on
the original source law, including its minimal activity reflection. -/
theorem recall_probability_strict (hB : BrownianFiltration μ ℱ B)
    (H : ℝ≥0) (hH : 0 < H) (j : J) {a γ α K L : ℝ}
    (ha : 0 ≤ a) (hγ : 0 < γ) (hα : 0 < α) (haα : a < α) (hKL : K < L) :
    μ.real {ω | α ≤ pathMaximum
      (centeredOU H a γ (K • recallForcing (H : ℝ)) (sourcePaths hB H ω j))} <
    μ.real {ω | α ≤ pathMaximum
      (centeredOU H a γ (L • recallForcing (H : ℝ)) (sourcePaths hB H ω j))} := by
  let A := {ω | α ≤ pathMaximum
    (centeredOU H a γ (K • recallForcing (H : ℝ)) (sourcePaths hB H ω j))}
  let C := {ω | α ≤ pathMaximum
    (centeredOU H a γ (L • recallForcing (H : ℝ)) (sourcePaths hB H ω j))}
  have hA : MeasurableSet A := measurableSet_le measurable_const
    ((pathMaximum_continuous (H : ℝ)).measurable.comp
      ((centeredOU_measurable H a γ _).comp
        ((measurable_pi_apply j).comp (sourcePaths_measurable hB H))))
  have hAC : A ⊆ C := fun ω hω ↦ hω.trans (recall_maximum_order H a γ hKL.le _)
  have hp : 0 < μ (C \ A) :=
    (recall_separating_probability hB H hH j ha hγ hα haα hKL).trans_le
      (measure_mono (fun _ hω ↦ ⟨hω.2.le,not_le.mpr hω.1⟩))
  have hr : 0 < μ.real (C \ A) := ENNReal.toReal_pos (ne_of_gt hp) (measure_ne_top _ _)
  rw [measureReal_sdiff hAC hA] at hr
  exact sub_pos.mp hr

end
end MindFormal.A695LearningValue

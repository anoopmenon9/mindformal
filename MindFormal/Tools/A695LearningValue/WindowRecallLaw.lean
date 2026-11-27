import MindFormal.Tools.A695LearningValue.WindowOU
import MindFormal.Tools.A695LearningValue.HalfNormalPassage

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A695LearningValue
noncomputable section
open Set MeasureTheory ProbabilityTheory ReflectedOU
open scoped NNReal

variable {Ω J : Type*} [mΩ : MeasurableSpace Ω] [Finite J]
  {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 mΩ} {B : J → ℝ≥0 → Ω → ℝ}

def windowProbeMaximum (hB : BrownianFiltration μ ℱ B)
    (s R L : ℝ≥0) (γ K : ℝ) (j : J) (ω : Ω) : ℝ :=
  pathMaximum (centeredOU L (windowOUStart hB s R γ j ω) γ
    (K • recallForcing (L : ℝ)) (sourceWindow hB (s+R) L ω j))

/-- Consecutive original windows yield exactly the half-normal entering
law times the probe path law. The common Gaussian representation is a
law identity, not a replacement Brownian motion on the native run. -/
theorem window_probe_identDistrib (hB : BrownianFiltration μ ℱ B)
    (hnull : ∀ A : Set Ω, μ A=0 → MeasurableSet[ℱ 0] A)
    (s R L : ℝ≥0) (hR : 0 < R) {γ : ℝ} (hγ : 0 < γ) (K : ℝ) (j : J) :
    IdentDistrib (windowProbeMaximum hB s R L γ K j)
      (fun p : ℝ × Ω ↦ probeMaximum hB L γ K j
        (normalStartPair (chi 1 γ R) p)) μ ((gaussianReal 0 (1/2)).prod μ) := by
  let F := fun p : ℝ × (J → C(Icc (0 : ℝ≥0) L, ℝ)) ↦
    pathMaximum (centeredOU L p.1 γ (K • recallForcing (L : ℝ)) (p.2 j))
  have hm : Measurable F :=
    (pathMaximum_continuous (L : ℝ)).measurable.comp
      ((centeredOU_joint_continuous L γ).measurable.comp
        (measurable_fst.prodMk (measurable_const.prodMk
          ((measurable_pi_apply j).comp measurable_snd))))
  have h1 := (windowOUStart_probe_identDistrib hB hnull s R L hR hγ j).comp hm
  have hχ : 0 ≤ chi 1 γ R :=
    (chi_pos (by norm_num) hγ (show 0 < (R : ℝ) from hR)).le
  have hn := normalStartPair_law (μ := μ) hχ
  have h2 : IdentDistrib (normalStartPair (Ω := Ω) (chi 1 γ R)) id
      ((gaussianReal 0 (1/2)).prod μ) ((halfNormal (chi 1 γ R)).prod μ) :=
    ⟨hn.aemeasurable,measurable_id.aemeasurable,by rw [hn.map_eq,Measure.map_id]⟩
  exact h1.trans ((h2.comp (probeMaximum_measurable hB L γ K j)).symm)

end
end MindFormal.A695LearningValue

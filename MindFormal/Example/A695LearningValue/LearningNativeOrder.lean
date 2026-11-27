import MindFormal.Example.A695LearningValue.LearningLinkSchedule
import MindFormal.Example.A695LearningValue.LearningRecallProbability
import MindFormal.Example.A695LearningValue.LearningOrderNative

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A695LearningValue.LearningLeading
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology A595Carried A595Carried.Omission
open scoped NNReal

variable {Ω : Type*} [MeasurableSpace Ω]
  (B : EquationGround Ω (Sources 2)) (hB : CompletedEquationGround B)

def sequenceLink (D : Display 2) (a L : ℝ≥0) {γ : ℝ} (hγ : 0 < γ)
    (n : ℕ) (z : Ω) : ℝ :=
  mindRelation (((mixedExperiment (recallParameters n)
    (probeDisplay D (recallCut a n)) (sequenceLoading γ n)
    (sequenceLoading_pos hγ n) B hB (recallAll a L n)).supportHistory z).state
      (recallCut a n)) 1 0

theorem sequenceLink_measurable (D : Display 2) (a L : ℝ≥0)
    {γ : ℝ} (hγ : 0 < γ) (n : ℕ) : Measurable (sequenceLink B hB D a L hγ n) :=
  frozen_coordinate_measurable
    (mixedExperiment (recallParameters n) (probeDisplay D (recallCut a n))
      (sequenceLoading γ n) (sequenceLoading_pos hγ n) B hB
      (recallAll a L n)).own.data.toPhysicalNoiseData (.inl (1,0)) (recallCut a n)

/-- The complete native learned-link order has arbitrarily high finite
reliability. Both histories use the original common finite source ground;
the union bound pays for both complete-run excursion events. -/
theorem sequence_link_order (D E : Display 2) (a L : ℝ≥0) {γ : ℝ} (hγ : 0 < γ)
    (hD : ∀ u : ℝ, (a : ℝ) < u → D.input u=0)
    (hE : ∀ u : ℝ, (a : ℝ) < u → E.input u=0)
    (hDE : trainedCoefficient D a < trainedCoefficient E a)
    {failure : ℝ} (hf : 0 < failure) :
    ∀ᶠ n in atTop, 1-failure ≤ B.μ.real
      {z | sequenceLink B hB D a L hγ n z < sequenceLink B hB E a L hγ n z} := by
  let := B.probability
  have he := (tendsto_order.1 ((sequenceLinkError_tendsto a L hγ).const_mul 2)).2
    (trainedCoefficient E a-trainedCoefficient D a) (by simpa using sub_pos.mpr hDE)
  have hp := (tendsto_order.1
    ((sequenceBad_tendsto B hB D a L hγ).add
      (sequenceBad_tendsto B hB E a L hγ))).2 failure (by simpa using hf)
  filter_upwards [sequence_link_error B hB D a L hγ hD,
    sequence_link_error B hB E a L hγ hE,he,hp] with n hd he hδ hp
  let S := {z | sequenceLink B hB D a L hγ n z < sequenceLink B hB E a L hγ n z}
  have hcover : B.μ.real (univ : Set Ω) ≤
      B.μ.real ((S ∪ sequenceBad B hB D a L hγ n) ∪ sequenceBad B hB E a L hγ n) := by
    apply ENNReal.toReal_mono (measure_ne_top _ _)
    apply measure_mono_ae
    filter_upwards [hd,he] with z hzD hzE _
    by_cases hbD : z ∈ sequenceBad B hB D a L hγ n
    · exact Or.inl (Or.inr hbD)
    by_cases hbE : z ∈ sequenceBad B hB E a L hγ n
    · exact Or.inr hbE
    apply Or.inl ∘ Or.inl
    change sequenceLink B hB D a L hγ n z < sequenceLink B hB E a L hγ n z
    have h1 := (abs_le.mp (hzD hbD)).2
    have h2 := (abs_le.mp (hzE hbE)).1
    change sequenceLink B hB D a L hγ n z/recallM n-trainedCoefficient D a ≤
      sequenceLinkError a L γ n at h1
    change -sequenceLinkError a L γ n ≤
      sequenceLink B hB E a L hγ n z/recallM n-trainedCoefficient E a at h2
    have hh : sequenceLink B hB D a L hγ n z/recallM n <
        sequenceLink B hB E a L hγ n z/recallM n := by linarith
    exact (div_lt_div_iff_of_pos_right (Real.exp_pos _)).mp hh
  have hu : B.μ.real ((S ∪ sequenceBad B hB D a L hγ n) ∪
      sequenceBad B hB E a L hγ n) ≤
      (B.μ.real S+B.μ.real (sequenceBad B hB D a L hγ n))+
        B.μ.real (sequenceBad B hB E a L hγ n) := (measureReal_union_le
    (S ∪ sequenceBad B hB D a L hγ n) (sequenceBad B hB E a L hγ n)).trans
      (add_le_add (measureReal_union_le S (sequenceBad B hB D a L hγ n)) le_rfl)
  have hone : B.μ.real (univ : Set Ω)=1 := by simp
  rw [hone] at hcover
  change 1-failure ≤ B.μ.real S
  linarith

end
end MindFormal.A695LearningValue.LearningLeading

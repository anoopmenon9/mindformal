import MindFormal.Example.A595Carried.OmissionExperiment
import MindFormal.Example.Coholding.Anisotropic

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A695LearningValue.LearningLeading
noncomputable section
open Set MeasureTheory A595Carried A595Carried.Omission
open scoped NNReal BigOperators

/-- RC1 and RC4 independently retain activity noise at the recall scale
while relation and value loadings may be smaller. The sources stay finite
and independent, with every original nontrace loading strictly positive. -/
def mixedMind (N : ℕ) (P : Parameters) (s : Sources N → ℝ) :
    EquationInstance N 1 Unit Unit (Sources N) :=
  {mind N P 1 with amplitude := fun _ ↦ CoholdingExample.anisotropicMatrix s}

theorem mixed_admission (N : ℕ) (P : Parameters) (s : Sources N → ℝ)
    (hs : ∀ j, 0 < s j) : InstanceAdmission (mixedMind N P s) := by
  let A := CoholdingExample.anisotropic_admission N base s hs
  exact {admission N P (show (0 : ℝ) < 1 by norm_num) with
    amplitude_lipschitz := A.amplitude_lipschitz
    amplitude_growth := A.amplitude_growth
    activity_amplitude_bounded := A.activity_amplitude_bounded
    activity_noise_present := A.activity_noise_present
    relation_noise_present := A.relation_noise_present
    value_noise_present := A.value_noise_present
    trace_noise_zero := A.trace_noise_zero}

def mixedNoise (N : ℕ) (P : Parameters) (s : Sources N → ℝ) :
    ConstantInstanceNoise (mixedMind N P s) :=
  ⟨CoholdingExample.anisotropicMatrix s,fun _ ↦ rfl⟩

theorem mixed_drift (N : ℕ) (P : Parameters) (s : Sources N → ℝ) :
    (mixedMind N P s).drift=(mind N P 1).drift := rfl

theorem mixed_row_square (N : ℕ) (P : Parameters) (s : Sources N → ℝ) (j : Sources N) :
    loadNormSq ((mixedNoise N P s).matrix (noiseRow j))=(s j)^2 := by
  rcases j with ij | (i | iba) <;>
    simp [loadNormSq,mixedNoise,CoholdingExample.anisotropicMatrix,
      CoholdingExample.rationalLoading,noiseRow,apply_ite]

def recallLoading (N : ℕ) (activity structural : ℝ) : Sources N → ℝ
  | .inl _ => structural
  | .inr (.inl _) => activity
  | .inr (.inr _) => structural

theorem recallLoading_positive (N : ℕ) {a w : ℝ} (ha : 0 < a) (hw : 0 < w) :
    ∀ j,0 < recallLoading N a w j := by
  rintro (ij | (i | iba)) <;> assumption

variable {N : ℕ} (P : Parameters) (D : Display N) (s : Sources N → ℝ)
  (hs : ∀ j, 0 < s j) {Ω : Type*} [MeasurableSpace Ω]
  (B : EquationGround Ω (Sources N)) (hB : CompletedEquationGround B) (H : ℝ≥0)

/-- Full native run with no event history or physical path in its data. -/
def mixedExperiment : StateExperiment Ω N 1 Unit Unit (Sources N) :=
  episodeExperiment (mixedMind N P s) (mixed_admission N P s hs) B hB D.program
    (fun _ i hi ↦ False.elim (hi (Finset.mem_univ i))) (start N)
    ⟨H,0,0,0⟩ (fun c ↦ (∑ j,(CoholdingExample.anisotropicMatrix s c j)^2)+1)
    (fun c ↦ by positivity) (by
      intro z hz c
      change (∑ j,(CoholdingExample.anisotropicMatrix s c j)^2) ≤
        ((∑ j,(CoholdingExample.anisotropicMatrix s c j)^2)+1)^2
      have hnn : 0 ≤ ∑ j,(CoholdingExample.anisotropicMatrix s c j)^2 :=
        Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      nlinarith)

theorem mixed_initial (z : Ω) :
    ((mixedExperiment P D s hs B hB H).supportHistory z).state 0=0 :=
  physicalGlobal_state_zero _

end
end MindFormal.A695LearningValue.LearningLeading

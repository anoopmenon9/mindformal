import MindFormal.Example.A595Carried.ActiveWorld
import MindFormal.Run.ChapterBundles

set_option linter.style.header false
set_option linter.style.longLine false

namespace MindFormal.A695LearningValue.CrossResponse
noncomputable section
open Set MeasureTheory
open scoped NNReal

abbrev Coord := A595Carried.Active.Coord

/-- Only the response matrix is replaced by the two equal full-sum rows.
The two element rates, value-dependent drive and reads, bounded nonconstant
gain, both relation writers and action-dependent world remain active. -/
def data : RationalMind 3 2 Unit Unit Coord :=
  {A595Carried.Active.data with response := fun _ _ ↦ 1}

theorem data_admissible : data.Admissible := by decide +kernel

def mind (ε θ : ℝ) : EquationInstance 3 2 Unit Unit Coord :=
  let I := A595Carried.Source.withAttention
    (A595Carried.Source.withGain (A595Carried.Source.withDrive
      (data.toInstance data_admissible ε) 1 (1/10) 1 1) 0 1) (1/1000)
  {I with reads := {I.reads with actionBar := θ}}

theorem admitted {ε : ℝ} (hε : 0 < ε) (θ : ℝ) : InstanceAdmission (mind ε θ) := by
  have A := A595Carried.Source.withAttention_admitted _
    (A595Carried.Source.withGain_admitted _
      (A595Carried.Source.withDrive_admitted _ (data.admission data_admissible hε)
        (by norm_num : (0 : ℝ) < 1) (by norm_num : (0 : ℝ) ≤ 1/10)
        (by norm_num : (0 : ℝ) ≤ 1) (by norm_num : (0 : ℝ) ≤ 1))
      (by norm_num : (0 : ℝ) ≤ 0) (by norm_num : (0 : ℝ) < 1))
    (by norm_num : (0 : ℝ) < 1/1000)
  exact {A with}

theorem amplitude_eq (ε θ : ℝ) (z : InstanceArguments 3 2 Unit Unit) :
    (mind ε θ).amplitude z = PageFamily.matrix ε := by
  funext c j
  rcases c with c | (c | (c | c)) <;>
    simp only [mind, A595Carried.Source.withDrive, A595Carried.Source.withGain,
      A595Carried.Source.withAttention, data, A595Carried.Active.data,
      A595Carried.Nonidentification.data, RationalMind.toInstance, PageFamily.matrix]
  all_goals first | (split_ifs <;> norm_num) | norm_num

def constant (ε θ : ℝ) : ConstantInstanceNoise (mind ε θ) :=
  ⟨PageFamily.matrix ε, amplitude_eq ε θ⟩

theorem response (ε θ : ℝ) (z : Fin 2 → ℝ) (b : Fin 2) :
    (mind ε θ).response z b = z 0 + z 1 := by
  fin_cases b <;>
    norm_num [mind, A595Carried.Source.withDrive, A595Carried.Source.withGain,
      A595Carried.Source.withAttention, data, RationalMind.toInstance, Fin.sum_univ_succ]

theorem rates (ε θ : ℝ) : (mind ε θ).η 0 = 1 ∧ (mind ε θ).η 1 = 2 := by
  constructor <;>
    norm_num [mind, A595Carried.Source.withDrive, A595Carried.Source.withGain,
      A595Carried.Source.withAttention, data, A595Carried.Active.data,
      RationalMind.toInstance]

variable {Ω : Type*} [MeasurableSpace Ω]

def experiment (G : EquationGround Ω Coord) (hG : CompletedEquationGround G)
    (X : EquationStart G 3 2 Unit Unit) {ε : ℝ} (hε : 0 < ε) (θ : ℝ) :
    AdmittedExperiment Ω 3 2 Unit Unit Coord where
  mind := mind ε θ
  admission := admitted hε θ
  constant := constant ε θ
  ground := G
  completed := hG
  world := A595Carried.Active.program.world (mind ε θ) G (fun p i hi ↦ by
    have hs : (mind ε θ).sensed = {0, 2} := rfl
    rw [hs] at hi
    have hi1 : i = 1 := by fin_cases i <;> simp_all
    subst i
    change A595Carried.Active.returned p.2 1 = 0
    unfold A595Carried.Active.returned
    split_ifs <;> rfl)
  start := X

theorem value_rows (ε θ : ℝ) : ∀ i b j,
    (constant ε θ).matrix (.inr (.inr (.inl (i, b, ())))) j =
      if j = .inr (.inr (.inl (i, b, ()))) then ε else 0 := by
  intro i b j
  simp [constant, PageFamily.matrix]

end
end MindFormal.A695LearningValue.CrossResponse

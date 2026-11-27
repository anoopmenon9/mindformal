import MindFormal.Example.A695LogicPaper.TC7SupportedResidue
import MindFormal.Example.OmissionTests.TC7Mind

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.A695LogicPaper.TC7
noncomputable section
open Set MindFormal.OmissionTests
open scoped NNReal Topology BigOperators

def writeGain : ℚ := 1/1000000000000

def focusDrive : ℚ := 1/1000000000000000000000000000000

def examinationDrives (i : Fin 6) : ℝ := if i=0 then (focusDrive : ℝ) else 0

def smallData (ν lam : ℚ) : RationalMind 6 1 Unit Unit Unit :=
  omissionData ν lam 1 (1/100) (1/2) writeGain 1 focusDrive
    (21/200) (11/100) (3/20) (1/10) 10 0 0

theorem smallData_admissible {ν lam : ℚ} (hν : 0<ν) (hlam : 0<lam) :
    (smallData ν lam).Admissible := by
  apply omissionData_admissible <;> norm_num [writeGain,focusDrive] <;> assumption

theorem levels_in_support (i : Fin 6) : tc7Levels i∈Ioo (1/100:ℝ) (13/100) := by
  fin_cases i <;> norm_num [tc7Levels]

def controlledResidue (ε : ℝ) : ℝ → ℝ := Classical.choose
  (supported_residue tc7Levels
    (tc7ResidueLevels 1 (1/100) ε (1/2) tc7Levels examinationDrives)
    tc7Levels_properties.2.1 (Ioo (1/100) (13/100)) isOpen_Ioo levels_in_support)

theorem controlledResidue_spec (ε : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (controlledResidue ε) ∧ HasCompactSupport (controlledResidue ε) ∧
      (∀ i,controlledResidue ε (tc7Levels i)=
        tc7ResidueLevels 1 (1/100) ε (1/2) tc7Levels examinationDrives i) ∧
      (∀ r,r∉Ioo (1/100:ℝ) (13/100) → controlledResidue ε r=0) ∧
      (∀ r,|controlledResidue ε r|≤
        ∑ i,|tc7ResidueLevels 1 (1/100) ε (1/2) tc7Levels examinationDrives i|) ∧
      ∃ K : ℝ≥0,LipschitzWith K (controlledResidue ε) := Classical.choose_spec
  (supported_residue tc7Levels
    (tc7ResidueLevels 1 (1/100) ε (1/2) tc7Levels examinationDrives)
    tc7Levels_properties.2.1 (Ioo (1/100) (13/100)) isOpen_Ioo levels_in_support)

def smallInstance {ν lam : ℚ} (hν : 0<ν) (hlam : 0<lam)
    (ε : ℝ) (hε : 0<ε) (noise : ℝ) : EquationInstance 6 1 Unit Unit Unit :=
  { (smallData ν lam).toInstance (smallData_admissible hν hlam) noise with
    transform := scaledPositivePart ε hε
    residue := fun r ↦ controlledResidue ε (r ()) }

theorem small_admission {ν lam : ℚ} (hν : 0<ν) (hlam : 0<lam)
    (ε : ℝ) (hε : 0<ε) {noise : ℝ} (hn : 0<noise) :
    InstanceAdmission (smallInstance hν hlam ε hε noise) := by
  obtain ⟨K,hK⟩ := (controlledResidue_spec ε).2.2.2.2.2
  exact customized_admission _
    ((smallData ν lam).admission (smallData_admissible hν hlam) hn)
    ε hε _ (hK.comp (LipschitzWith.eval ()))

/-- Both response deficits are small. Auxiliary rows have cancelling
inhibition of the cue, so that suppressing the context later also removes
their transformed read inputs from the common pool. -/
def fullDeficit (i : Fin 6) : ℝ :=
  if i=0 then 1/10000 else if i=1 then 1/1000000 else if i=2 then 0 else 1

/-- One complete coefficient array is shared between the two arms. -/
def retainedPerturbation (i j : Fin 6) : ℝ :=
  twoColumnDeficit tc7Levels 2 3 (fullDeficit i) j*
    Real.exp (-(1/2:ℝ)*tc7Levels i*(1/2))

theorem retainedPerturbation_cancels (i : Fin 6) :
    ∑ j,retainedPerturbation i j*tc7Levels j=0 := by
  simp only [retainedPerturbation]
  calc
    _ = (∑ j,twoColumnDeficit tc7Levels 2 3 (fullDeficit i) j*tc7Levels j)*
        Real.exp (-(1/2:ℝ)*tc7Levels i*(1/2)) := by
      rw [Finset.sum_mul]
      congr 1
      funext j
      ring
    _ = 0 := by
      rw [twoColumnDeficit_cancels tc7Levels 2 3 (fullDeficit i)
        (ne_of_gt (tc7Levels_properties.1 3)),zero_mul]

def smallReference {ν lam : ℚ} (hν : 0<ν) (hlam : 0<lam)
    (ε : ℝ) (hε : 0<ε) (noise : ℝ) (H : ℝ≥0) :
    LearningReference (smallInstance hν hlam ε hε noise).drift H := by
  apply tc7Reference _ H writeGain ε hε tc7Levels examinationDrives (heldMode (some 0))
    retainedPerturbation
  · exact fun i ↦ (tc7Levels_properties.1 i).le
  · simpa [smallInstance,EquationInstance.drift,smallData,omissionData,
      RationalMind.toInstance] using tc7Levels_properties.2.2.2.1
  · exact retainedPerturbation_cancels
  · intro i
    simpa [smallInstance,EquationInstance.drift,smallData,omissionData,
      RationalMind.toInstance] using (tc7_denominator i).ne'
  · rfl
  · intro r
    simp [smallInstance,smallData,omissionData,RationalMind.toInstance,EquationInstance.drift]
  · simpa [smallInstance,EquationInstance.drift,smallData,omissionData,
      RationalMind.toInstance] using (controlledResidue_spec ε).2.2.1
  · intro i
    simp [smallInstance,smallData,omissionData,RationalMind.toInstance,heldMode,
      examinationDrives,EquationInstance.drift,eq_comm]
  · intro z
    simp [smallInstance,smallData,omissionData,RationalMind.toInstance,EquationInstance.drift]
  · ext b
    simp [smallInstance,smallData,omissionData,RationalMind.toInstance,EquationInstance.drift]
  · ext b
    simp [smallInstance,smallData,omissionData,RationalMind.toInstance,EquationInstance.drift]
  · intro i
    simp only [heldMode]
    split_ifs <;> simp

end
end MindFormal.A695LogicPaper.TC7

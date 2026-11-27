import MindFormal.Example.A695LearningValue.LearningScheduleBounds
import MindFormal.Tools.A695LearningValue.WindowRecallLaw

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A695LearningValue.LearningLeading
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology A595Carried A595Carried.Omission
open scoped NNReal

def recallLast (n : ℕ) : ℝ≥0 := 2*((n : ℝ≥0)+1)
def recallMid (a : ℝ≥0) (n : ℕ) : ℝ≥0 := a+recallLast n
def recallCut (a : ℝ≥0) (n : ℕ) : ℝ≥0 := recallMid a n+recallLast n
def recallAll (a L : ℝ≥0) (n : ℕ) : ℝ≥0 := recallCut a n+L

theorem recallLast_coe (n : ℕ) : (recallLast n : ℝ)=2*recallStep n := by
  simp [recallLast,recallStep]
theorem recallMid_coe (a : ℝ≥0) (n : ℕ) : (recallMid a n : ℝ)=a+2*recallStep n := by
  simp [recallMid,recallLast_coe]
theorem recallCut_coe (a : ℝ≥0) (n : ℕ) : (recallCut a n : ℝ)=a+4*recallStep n := by
  simp only [recallCut,NNReal.coe_add,recallMid_coe,recallLast_coe]
  ring
theorem recallAll_coe (a L : ℝ≥0) (n : ℕ) : (recallAll a L n : ℝ)=recallH a L n := by
  simp [recallAll,recallCut_coe,recallH]

def sequenceLoading (γ : ℝ) (n : ℕ) : Sources 2 → ℝ :=
  recallLoading 2 (recallM n*γ) ((recallM n)^3)

theorem sequenceLoading_pos {γ : ℝ} (hγ : 0 < γ) (n : ℕ) :
    ∀ j, 0 < sequenceLoading γ n j :=
  recallLoading_positive 2 (mul_pos (Real.exp_pos _) hγ) (pow_pos (Real.exp_pos _) 3)

variable {Ω : Type*} [MeasurableSpace Ω]
  (B : EquationGround Ω (Sources 2)) (hB : CompletedEquationGround B)
  (D : Display 2) (a L : ℝ≥0) {γ : ℝ} (hγ : 0 < γ)

def sequenceMaximum (n : ℕ) : Ω → ℝ :=
  nativeRecallMaximum (recallParameters n) (probeDisplay D (recallCut a n))
    (sequenceLoading γ n) (sequenceLoading_pos hγ n) B hB (recallAll a L n) L (recallCut a n)

def sequenceBad (n : ℕ) : Set Ω :=
  mixedBad (recallParameters n) (probeDisplay D (recallCut a n))
    (sequenceLoading γ n) (sequenceLoading_pos hγ n) B hB (recallAll a L n)
    (recallRadius a L n)

theorem sequenceBad_tendsto :
    Tendsto (fun n ↦ B.μ.real (sequenceBad B hB D a L hγ n)) atTop (𝓝 0) := by
  apply squeeze_zero (fun _ ↦ ENNReal.toReal_nonneg)
    (g := fun n ↦ 16*(recallM n)^4)
  · intro n
    have hH : 0 < recallAll a L n := by
      rw [← NNReal.coe_pos,recallAll_coe]
      exact recallH_pos a.coe_nonneg L.coe_nonneg n
    have hh := mixed_noise_price (recallParameters n) (probeDisplay D (recallCut a n))
      (sequenceLoading γ n) (sequenceLoading_pos hγ n) B hB (recallAll a L n) hH
      (recallRadius_pos a.coe_nonneg L.coe_nonneg n)
    norm_num only [Nat.cast_ofNat] at hh
    rw [recallAll_coe] at hh
    have hp := recall_radius_price a.coe_nonneg L.coe_nonneg n
    simp only [neg_div] at hp
    exact hh.trans (by nlinarith)
  · simpa using (recallM_tendsto.pow 4).const_mul 16

end
end MindFormal.A695LearningValue.LearningLeading

import MindFormal.Example.A695LearningValue.SpacingNativeRead
import MindFormal.Example.A695LearningValue.LearningHorizon
import MindFormal.Example.A695LearningValue.LearningRecallProbability
import MindFormal.Tools.A695LearningValue.ShortSpacingOrder

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A695LearningValue.LearningLeading
noncomputable section
open Set MeasureTheory Filter Topology A595Carried.Omission LearningKernels
open scoped NNReal

variable {Ω : Type*} [MeasurableSpace Ω]
  (B : EquationGround Ω (Sources 2)) (hB : CompletedEquationGround B)

def spacingHorizon (p L : ℝ≥0) (n : ℕ) : ℝ≥0 := recallAll (2*p+3) L n

def spacingProbability (p L : ℝ≥0) {γ : ℝ} (hγ : 0 < γ) (n : ℕ) (g : ℝ) : ℝ :=
  spacingRecall (recallParameters n) p (4*recallStep n)
    (sequenceLoading γ n) (sequenceLoading_pos hγ n) B hB (spacingHorizon p L n) L g

/-- Every moving read on the allowed gap interval is the actual native
awareness event, rather than an endpoint-extended surrogate. -/
theorem spacingProbability_native (p L : ℝ≥0) {γ : ℝ} (hγ : 0 < γ)
    (n : ℕ) {g : ℝ} (hg : g ∈ Icc (0 : ℝ) 3) :
    spacingProbability B hB p L hγ n g = B.μ.real {z |
      1 ≤ nativeRecallMaximum (recallParameters n)
        (spacingDisplay p (4*recallStep n) g) (sequenceLoading γ n)
        (sequenceLoading_pos hγ n) B hB (spacingHorizon p L n) L
        (2*p+g+4*recallStep n) z} := by
  have hc : 0 ≤ 2*(p : ℝ)+g+4*recallStep n := by
    have := recallStep_pos n
    linarith [p.coe_nonneg,hg.1]
  have hH : 2*(p : ℝ)+g+4*recallStep n+L ≤ spacingHorizon p L n := by
    simp only [spacingHorizon,recallAll_coe,recallH,NNReal.coe_add,NNReal.coe_mul,
      NNReal.coe_ofNat]
    linarith [hg.2]
  apply congrArg B.μ.real
  ext z
  exact (congrArg (1 ≤ ·) (spacingRead_native (recallParameters n) p
    (4*recallStep n) g (sequenceLoading γ n) (sequenceLoading_pos hγ n) B hB
    (spacingHorizon p L n) L hc hH z)).to_iff

/-- The individual shorter experiment used in the limit calculation
has exactly the same native read as the common-horizon finite design. -/
theorem spacingProbability_sequence (p L g : ℝ≥0) (hg : g ≤ 3)
    {γ : ℝ} (hγ : 0 < γ) (n : ℕ) :
    spacingProbability B hB p L hγ n g =
      B.μ.real {z | 1 ≤ sequenceMaximum B hB (pairedDisplay p g) (2*p+g) L hγ n z} := by
  rw [spacingProbability_native B hB p L hγ n
    (show (g : ℝ) ∈ Icc (0 : ℝ) 3 from ⟨g.coe_nonneg,hg⟩)]
  have hd : spacingDisplay (p : ℝ) (4*recallStep n) g =
      probeDisplay (pairedDisplay p g) (recallCut (2*p+g) n) := by
    unfold spacingDisplay
    congr 1
    simp only [recallCut_coe,NNReal.coe_add,NNReal.coe_mul,NNReal.coe_ofNat]
  have hH : recallAll (2*p+g) L n ≤ spacingHorizon p L n := by
    dsimp only [recallAll,recallCut,recallMid,spacingHorizon]
    gcongr
  have he := nativeRecall_horizon (recallParameters n)
    (probeDisplay (pairedDisplay p g) (recallCut (2*p+g) n))
    (sequenceLoading γ n) (sequenceLoading_pos hγ n) B hB
    (recallAll (2*p+g) L n) (spacingHorizon p L n) L hH
    (cut := recallCut (2*p+g) n) (recallCut _ _).coe_nonneg (by
      change (recallCut (2*p+g) n : ℝ)+L ≤ (recallCut (2*p+g) n+L : ℝ≥0)
      rw [NNReal.coe_add])
  apply measureReal_congr
  filter_upwards [he] with z hz
  rw [hd]
  have hc : (recallCut (2*p+g) n : ℝ)=2*(p : ℝ)+g+4*recallStep n := by
    simp only [recallCut_coe,NNReal.coe_add,NNReal.coe_mul,NNReal.coe_ofNat]
  change (1 ≤ nativeRecallMaximum _ _ _ _ _ _ _ _ _ z) =
    (1 ≤ nativeRecallMaximum _ _ _ _ _ _ _ _ _ z)
  rw [← hc,← hz]

/-- At each fixed allowed gap the complete native finite-design
probabilities have the retained-noise passage limit. -/
theorem spacingProbability_tendsto (p L g : ℝ≥0) (hg : g ≤ 3)
    {γ : ℝ} (hγ : 0 < γ) :
    Tendsto (fun n ↦ spacingProbability B hB p L hγ n g) atTop
      (𝓝 (limitingRecall B L γ (twoCoefficient (1/2) p g) 1)) := by
  have hc : trainedCoefficient (pairedDisplay p g) ((2*p+g : ℝ≥0) : ℝ)=
      twoCoefficient (1/2) p g := by
    simp only [NNReal.coe_add,NNReal.coe_mul,NNReal.coe_ofNat]
    exact paired_coefficient (recallParameters 0) p.coe_nonneg g.coe_nonneg 1 0
  have ht := sequence_recall_tendsto B hB (pairedDisplay p g) (2*p+g) L hγ
    (by norm_num : (0 : ℝ) < 1)
    (fun u hu ↦ paired_blank g.coe_nonneg p.coe_nonneg hu)
  simp_rw [← spacingProbability_sequence B hB p L g hg hγ] at ht
  rwa [hc] at ht

end
end MindFormal.A695LearningValue.LearningLeading

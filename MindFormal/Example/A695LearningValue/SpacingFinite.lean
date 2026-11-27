import MindFormal.Example.A695LearningValue.SpacingSequence

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A695LearningValue.LearningLeading
noncomputable section
open Set MeasureTheory Filter Topology A595Carried.Omission LearningKernels
open scoped NNReal

variable {Ω : Type*} [MeasurableSpace Ω]
  (B : EquationGround Ω (Sources 2)) (hB : CompletedEquationGround B)

def spacingNativeRecall (p L : ℝ≥0) {γ : ℝ} (hγ : 0 < γ) (n : ℕ) (g : ℝ) : ℝ :=
  B.μ.real {z | ∃ t : HorizonTime (L : ℝ), (recallParameters n).α ≤
    mindActivity (((mixedExperiment (recallParameters n)
      (spacingDisplay p (4*recallStep n) g) (sequenceLoading γ n)
      (sequenceLoading_pos hγ n) B hB (spacingHorizon p L n)).supportHistory z).state
      (2*p+g+4*recallStep n+t)) 1}

theorem spacingProbability_event (p L : ℝ≥0) {γ : ℝ} (hγ : 0 < γ)
    (n : ℕ) {g : ℝ} (hg : g ∈ Icc (0 : ℝ) 3) :
    spacingProbability B hB p L hγ n g=spacingNativeRecall B hB p L hγ n g := by
  rw [spacingProbability_native B hB p L hγ n hg]
  apply congrArg B.μ.real
  ext z
  have hα : (recallParameters n).m=(recallParameters n).α := rfl
  simpa only [mul_one,hα,mem_ofPred_eq] using
    nativeRecall_event (recallParameters n) (spacingDisplay p (4*recallStep n) g)
    (sequenceLoading γ n) (sequenceLoading_pos hγ n) B hB (spacingHorizon p L n) L
    (2*p+g+4*recallStep n) z 1

/-- Short positive pairings give strict endpoint-to-interior passage
orders at a finite positive gain and all positive original loadings. The
compact maximum is taken over every allowed gap, with one common delay. -/
theorem finite_spacing_design (L : ℝ≥0) (hL : 0 < L) :
    ∃ p : ℝ≥0, ∃ hp : (0 : ℝ) < p, ∃ n : ℕ, ∃ gstar ∈ Ioo (0 : ℝ) 3,
      IsMaxOn (spacingNativeRecall B hB p L (sq_pos_of_pos hp) n)
        (Icc 0 3) gstar ∧
      spacingNativeRecall B hB p L (sq_pos_of_pos hp) n 0 <
        spacingNativeRecall B hB p L (sq_pos_of_pos hp) n gstar ∧
      spacingNativeRecall B hB p L (sq_pos_of_pos hp) n 3 <
        spacingNativeRecall B hB p L (sq_pos_of_pos hp) n gstar := by
  obtain ⟨δ,hδ,hshort⟩ := short_spacing_endpoints
  let p : ℝ≥0 := ⟨δ/2,by positivity⟩
  have hp : (0 : ℝ) < p := by change (0 : ℝ)<δ/2; positivity
  have hpδ : (p : ℝ)<δ := by change δ/2<δ; linarith
  have hco := hshort p hp hpδ
  have hγ : 0 < (p : ℝ)^2 := sq_pos_of_pos hp
  have hzero := (spacingProbability_tendsto B hB p L 0 (by norm_num) hγ).eventually_lt
    (spacingProbability_tendsto B hB p L (6/7)
      (by exact_mod_cast (show (6/7 : ℝ) ≤ 3 by norm_num)) hγ)
    (limitingRecall_strict B L hL hγ (by norm_num) hco.1)
  have hthree := (spacingProbability_tendsto B hB p L 3 (by norm_num) hγ).eventually_lt
    (spacingProbability_tendsto B hB p L (6/7)
      (by exact_mod_cast (show (6/7 : ℝ) ≤ 3 by norm_num)) hγ)
    (limitingRecall_strict B L hL hγ (by norm_num) hco.2)
  obtain ⟨n,hn0,hn3⟩ := (hzero.and hthree).exists
  obtain ⟨gstar,hgs,hmax,hg0,hg3⟩ := spacingRecall_interior (recallParameters n) p
    (4*recallStep n) (sequenceLoading _ n) (sequenceLoading_pos hγ n) B hB
    (spacingHorizon p L n) L (g := 6/7) (by norm_num) hn0 hn3
  have he (g : ℝ) (hg : g ∈ Icc (0 : ℝ) 3) :=
    spacingProbability_event B hB p L hγ n hg
  have hgs' : gstar ∈ Icc (0 : ℝ) 3 := ⟨hgs.1.le,hgs.2.le⟩
  refine ⟨p,hp,n,gstar,hgs,?_,?_,?_⟩
  · intro g hg
    change spacingNativeRecall B hB p L hγ n g ≤ spacingNativeRecall B hB p L hγ n gstar
    rw [← he g hg,← he gstar hgs']
    exact hmax hg
  · rw [← he 0 (by norm_num),← he gstar hgs']
    exact hg0
  · rw [← he 3 (by norm_num),← he gstar hgs']
    exact hg3

end
end MindFormal.A695LearningValue.LearningLeading

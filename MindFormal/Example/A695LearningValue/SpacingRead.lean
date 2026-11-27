import MindFormal.Example.A695LearningValue.LearningInputPrice
import MindFormal.Example.A695LearningValue.LearningInputWindows
import MindFormal.Run.A695LearningValue.ActivityWindow
import MindFormal.Tools.A695LearningValue.ClosedProbability
import Mathlib.Topology.ContinuousMap.SecondCountableSpace

set_option linter.style.header false

namespace MindFormal.A695LearningValue.LearningLeading
noncomputable section
open Set MeasureTheory A595Carried.Omission
open scoped NNReal

variable {Ω : Type*} [MeasurableSpace Ω]
  (P : Parameters) (p d : ℝ) (s : Sources 2 → ℝ) (hs : ∀ j, 0 < s j)
  (B : EquationGround Ω (Sources 2)) (hB : CompletedEquationGround B) (H L : ℝ≥0)

def spacingRead (g : ℝ)
    (x : C(HorizonTime (H : ℝ), MindState (Fin 2) 1 Unit Unit)) : ℝ :=
  pathMaximum (P.m⁻¹ • activityWindow H L 1 (2*p+g+d) x)

def spacingRecall (g : ℝ) : ℝ :=
  B.μ.real {z | 1 ≤ spacingRead P p d H L g
    (mixedCompactPath P (spacingDisplay p d g) s hs B hB H z)}

theorem spacingRead_continuous : Continuous (fun a :
    ℝ × C(HorizonTime (H : ℝ), MindState (Fin 2) 1 Unit Unit) ↦
      spacingRead P p d H L a.1 a.2) := by
  apply (pathMaximum_continuous (L : ℝ)).comp
  simpa only [Pi.smul_def,Function.comp_def] using
    ((activityWindow_continuous H L (1 : Fin 2)).comp
      ((by fun_prop : Continuous (fun a : ℝ × C(HorizonTime (H : ℝ),
        MindState (Fin 2) 1 Unit Unit) ↦ 2*p+a.1+d)).prodMk continuous_snd)).const_smul P.m⁻¹

/-- Closed passage events attain their maximum without imposing a
threshold no-atom premise on the complete native path. -/
theorem spacingRecall_upperSemicontinuous :
    UpperSemicontinuous (spacingRecall P p d s hs B hB H L) := by
  let := B.probability
  exact closed_read_upperSemicontinuous B.μ
    (fun g ↦ mixedCompactPath P (spacingDisplay p d g) s hs B hB H)
    (fun g ↦ mixedCompactPath_measurable P (spacingDisplay p d g) s hs B hB H)
    (spacingRead P p d H L)
    (fun x ↦ (spacingRead_continuous P p d H L).comp
      (continuous_id.prodMk continuous_const))
    (fun g ↦ ((spacingRead_continuous P p d H L).comp
      (continuous_const.prodMk continuous_id)).measurable)
    (mixed_path_local_total_variation P s hs B hB H (spacingDisplay p d)
      (spacingChange p d) (spacingChange_measurable p d) (spacing_input_eq p d)
      (fun g ↦ spacingChange_mass_tendsto p d g H)) 1

theorem spacingRecall_interior {g : ℝ} (hg : g ∈ Ioo (0 : ℝ) 3)
    (h0 : spacingRecall P p d s hs B hB H L 0 < spacingRecall P p d s hs B hB H L g)
    (h3 : spacingRecall P p d s hs B hB H L 3 < spacingRecall P p d s hs B hB H L g) :
    ∃ gstar ∈ Ioo (0 : ℝ) 3,
      IsMaxOn (spacingRecall P p d s hs B hB H L) (Icc 0 3) gstar ∧
      spacingRecall P p d s hs B hB H L 0 < spacingRecall P p d s hs B hB H L gstar ∧
      spacingRecall P p d s hs B hB H L 3 < spacingRecall P p d s hs B hB H L gstar := by
  obtain ⟨gstar,hgs,hmax⟩ := UpperSemicontinuousOn.exists_isMaxOn
    (show (Icc (0 : ℝ) 3).Nonempty from ⟨0,by norm_num⟩) isCompact_Icc
    ((spacingRecall_upperSemicontinuous P p d s hs B hB H L).upperSemicontinuousOn _)
  have hle := hmax (show g ∈ Icc (0 : ℝ) 3 from ⟨hg.1.le,hg.2.le⟩)
  have h0' := h0.trans_le hle
  have h3' := h3.trans_le hle
  have hn0 : gstar ≠ 0 := by intro he; subst gstar; exact (lt_irrefl _ h0')
  have hn3 : gstar ≠ 3 := by intro he; subst gstar; exact (lt_irrefl _ h3')
  exact ⟨gstar,⟨lt_of_le_of_ne hgs.1 hn0.symm,lt_of_le_of_ne hgs.2 hn3⟩,
    hmax,h0',h3'⟩

end
end MindFormal.A695LearningValue.LearningLeading

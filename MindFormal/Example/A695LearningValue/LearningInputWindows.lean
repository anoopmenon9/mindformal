import MindFormal.Example.A695LearningValue.LearningProbeProgram
import MindFormal.Example.A695LearningValue.LearningSpacing
import MindFormal.Tools.A695LearningValue.TimeWindows

set_option linter.style.header false

namespace MindFormal.A695LearningValue.LearningLeading
noncomputable section
open Set MeasureTheory Filter Topology A595Carried.Omission
open MathFin.ItoIntegralL2 (timeMeasure)
open scoped NNReal

def spacingDisplay (p d g : ℝ) : Display 2 :=
  probeDisplay (pairedDisplay p g) (2*p+g+d)

def spacingChange (p d g g' : ℝ) : Set ℝ≥0 :=
  ((↑) : ℝ≥0 → ℝ) ⁻¹' (uIcc (p+g) (p+g') ∪
    uIcc (2*p+g) (2*p+g') ∪ uIcc (2*p+g+d) (2*p+g'+d))

theorem spacingChange_measurable (p d g g' : ℝ) :
    MeasurableSet (spacingChange p d g g') :=
  ((measurableSet_uIcc.union measurableSet_uIcc).union measurableSet_uIcc).preimage
    measurable_coe_nnreal_real

theorem spacing_input_eq (p d g g' : ℝ) (t : ℝ≥0)
    (ht : t ∉ spacingChange p d g g') :
    (spacingDisplay p d g').input t = (spacingDisplay p d g).input t := by
  classical
  have h₁ : (t : ℝ) ∉ uIcc (p+g) (p+g') := fun h ↦ ht (Or.inl (Or.inl h))
  have h₂ : (t : ℝ) ∉ uIcc (2*p+g) (2*p+g') := fun h ↦ ht (Or.inl (Or.inr h))
  have h₃ : (t : ℝ) ∉ uIcc (2*p+g+d) (2*p+g'+d) := fun h ↦ ht (Or.inr h)
  have h₁' := (comparisons_eq_off_uIcc h₁).1
  have h₂' := (comparisons_eq_off_uIcc h₂).2
  have h₃' := (comparisons_eq_off_uIcc h₃).2
  ext i
  simp only [spacingDisplay,probeDisplay,pairedDisplay,mem_Ioc,mem_union]
  simp only [← h₁',← h₂',← h₃']

theorem spacingChange_mass (p d g g' : ℝ) (H : ℝ≥0) :
    timeMeasure.real (spacingChange p d g g' ∩ Ioc 0 H) ≤ 3*|g'-g| := by
  have he : spacingChange p d g g' ∩ Ioc 0 H =
      (((↑) : ℝ≥0 → ℝ) ⁻¹' uIcc (p+g) (p+g') ∩ Ioc 0 H) ∪
      (((↑) : ℝ≥0 → ℝ) ⁻¹' uIcc (2*p+g) (2*p+g') ∩ Ioc 0 H) ∪
      (((↑) : ℝ≥0 → ℝ) ⁻¹' uIcc (2*p+g+d) (2*p+g'+d) ∩ Ioc 0 H) := by
    simp only [spacingChange,preimage_union,union_inter_distrib_right]
  rw [he]
  have h₁ := time_window_mass (p+g) (p+g') H
  have h₂ := time_window_mass (2*p+g) (2*p+g') H
  have h₃ := time_window_mass (2*p+g+d) (2*p+g'+d) H
  have hn (a : ℝ) : |(a+g')-(a+g)| = |g'-g| := by congr 1; ring
  rw [hn] at h₁ h₂
  have hn' : |(2*p+g'+d)-(2*p+g+d)| = |g'-g| := by congr 1; ring
  rw [hn'] at h₃
  have hu := measureReal_union_le (μ := timeMeasure)
    ((((↑) : ℝ≥0 → ℝ) ⁻¹' uIcc (p+g) (p+g') ∩ Ioc 0 H) ∪
      (((↑) : ℝ≥0 → ℝ) ⁻¹' uIcc (2*p+g) (2*p+g') ∩ Ioc 0 H))
    (((↑) : ℝ≥0 → ℝ) ⁻¹' uIcc (2*p+g+d) (2*p+g'+d) ∩ Ioc 0 H)
  have hv := measureReal_union_le (μ := timeMeasure)
    (((↑) : ℝ≥0 → ℝ) ⁻¹' uIcc (p+g) (p+g') ∩ Ioc 0 H)
    (((↑) : ℝ≥0 → ℝ) ⁻¹' uIcc (2*p+g) (2*p+g') ∩ Ioc 0 H)
  linarith

theorem spacingChange_mass_tendsto (p d g : ℝ) (H : ℝ≥0) :
    Tendsto (fun g' ↦ timeMeasure.real (spacingChange p d g g' ∩ Ioc 0 H))
      (𝓝 g) (𝓝 0) := by
  apply squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg)
    (Eventually.of_forall fun g' ↦ spacingChange_mass p d g g' H)
  have hc : Continuous (fun g' : ℝ ↦ 3*|g'-g|) := by fun_prop
  simpa only [sub_self,abs_zero,mul_zero] using hc.tendsto g

end
end MindFormal.A695LearningValue.LearningLeading

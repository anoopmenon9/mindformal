import MindFormal.Example.A695LearningValue.LearningInputBindings
import MindFormal.Tools.A695LearningValue.LocalTotalVariation

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A695LearningValue.LearningLeading
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology A595Carried A595Carried.Omission
open MathFin.ItoIntegralL2 (timeMeasure)
open scoped NNReal BigOperators

variable {N : ℕ} (P : Parameters) (D : Display N) (s : Sources N → ℝ)
  (hs : ∀ j, 0 < s j) {Ω : Type*} [MeasurableSpace Ω]
  (B : EquationGround Ω (Sources N)) (hB : CompletedEquationGround B) (H : ℝ≥0)

def mixedCompactPath (z : Ω) : C(HorizonTime (H : ℝ), MindState (Fin N) 1 Unit Unit) :=
  nativeCompactPath ((mixedPhysicalNoiseData P D s hs B hB H).globalData z) H

theorem mixedCompactPath_measurable : Measurable (mixedCompactPath P D s hs B hB H) :=
  nativeCompactPath_measurable (mixedPhysicalNoiseData P D s hs B hB H) H

def mixedControlBound (R : ℝ≥0) : ℝ≥0 :=
  let S := mixedPhysicalNoiseData P D s hs B hB H
  inputControlBound S.data S.regular (CoholdingExample.anisotropicLoading N s hs) 1 R

/-- Complete native path probabilities respond continuously to short
changes of the received display. Both clocks and every writer are retained
in the coupling; its exceptional event is the old full-state norm tail. -/
theorem mixed_input_probability (E : Display N) (R : ℝ≥0)
    (A : Set C(HorizonTime (H : ℝ), MindState (Fin N) 1 Unit Unit))
    (hA : MeasurableSet A) (δ : ℝ) (hδ : 0 < δ)
    (change : Set ℝ≥0) (hm : MeasurableSet change)
    (heq : ∀ t ∉ change, E.input t = D.input t) :
    B.μ.real ((mixedCompactPath P E s hs B hB H) ⁻¹' A) ≤
      B.μ.real ((mixedCompactPath P D s hs B hB H) ⁻¹' A)+
      B.μ.real {z | (R : ℝ)<‖mixedCompactPath P D s hs B hB H z‖}+
      (δ+(Real.exp ((Fintype.card (Sources N) : ℝ)*
        (mixedControlBound P D s hs B hB H R)^2*
        timeMeasure.real (change ∩ Ioc 0 H))-1)/δ) := by
  classical
  let := B.probability
  let S := mixedPhysicalNoiseData P D s hs B hB H
  let F := mixedPathSystem P E s hs B hB H
  let L := CoholdingExample.anisotropicLoading N s hs
  obtain ⟨hd,hstart,hpause,hreads⟩ := mixed_input_compat P D s hs B hB H E
  have hp := native_input_probability S (mixed_native_brownian P D s hs B hB H) F H L 1 R
    (fun t ↦ E.input t) (fun t ↦ D.input t)
    (E.measurable.comp measurable_coe_nnreal_real)
    (D.measurable.comp measurable_coe_nnreal_real)
    hd hstart hpause hreads (fun _ _ ↦ rfl)
    (mixed_input_read P D s hs B hB H) (mixed_input_bound D E)
    (mixed_input_loading P s hs B hB H E) (mixed_input_driver P D s hs B hB H)
    change hm heq δ hδ A hA
  have he : B.μ.real {z | physicalPathValue
      (F.path H (DeterministicBrownianShift.Joint.sourcePaths (mixedBrownian B) H z)) ∈ A} =
      B.μ.real ((mixedCompactPath P E s hs B hB H) ⁻¹' A) := by
    as_aux_lemma =>
      apply measureReal_congr
      filter_upwards [mixed_path_binding P E s hs B hB H H le_rfl] with z hz
      exact congrArg (· ∈ A) hz.symm
  change B.μ.real {z | physicalPathValue
      (F.path H (DeterministicBrownianShift.Joint.sourcePaths (mixedBrownian B) H z)) ∈ A} ≤ _ at hp
  rw [he] at hp
  exact hp

/-- The original finite path law is locally continuous in total
variation whenever only a vanishing amount of input time is changed. -/
theorem mixed_path_local_total_variation
    {G : Type*} [TopologicalSpace G] (display : G → Display N)
    (change : G → G → Set ℝ≥0)
    (hm : ∀ g g', MeasurableSet (change g g'))
    (heq : ∀ g g' t, t ∉ change g g' → (display g').input t = (display g).input t)
    (hmass : ∀ g, Tendsto (fun g' ↦ timeMeasure.real (change g g' ∩ Ioc 0 H))
      (𝓝 g) (𝓝 0)) :
    ∀ g ε, 0 < ε → ∀ᶠ g' in 𝓝 g,
      ∀ A : Set C(HorizonTime (H : ℝ), MindState (Fin N) 1 Unit Unit), MeasurableSet A →
        B.μ.real ((mixedCompactPath P (display g') s hs B hB H) ⁻¹' A) ≤
          B.μ.real ((mixedCompactPath P (display g) s hs B hB H) ⁻¹' A)+ε := by
  let := B.probability
  exact local_total_variation_of_support_price B.μ
    (fun g ↦ mixedCompactPath P (display g) s hs B hB H)
    (fun g n ↦ B.μ.real {z | (n : ℝ)<‖mixedCompactPath P (display g) s hs B hB H z‖})
    (fun g n ↦ (Fintype.card (Sources N) : ℝ)*
      (mixedControlBound P (display g) s hs B hB H n)^2)
    (fun g g' ↦ timeMeasure.real (change g g' ∩ Ioc 0 H))
    (fun g ↦ norm_tail_tendsto (mixedCompactPath_measurable P (display g) s hs B hB H))
    hmass (fun g n g' δ hδ A hA ↦
      mixed_input_probability P (display g) s hs B hB H (display g') n A hA δ hδ
        (change g g') (hm g g') (heq g g'))

end
end MindFormal.A695LearningValue.LearningLeading

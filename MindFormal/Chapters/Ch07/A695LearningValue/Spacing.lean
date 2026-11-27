import MindFormal.Example.A695LearningValue.LearningLimit
import MindTag

set_option linter.style.header false

namespace MindFormal.A695LearningValue.LearningLeading
noncomputable section
open Set MeasureTheory Filter Topology A595Carried A595Carried.Omission LearningKernels
open scoped NNReal

/-- RC1 paragraph 5, (RC1.8). The neutral two-content native family starts
with every physical coordinate zero, one activity trace, both II writers,
all III coordinates and its own distinct focus/action races. The complete
first structural coefficient is derived through both presentations, their
gap and the entire remaining binding tail. Its uniform cubic remainder
gives the printed one-trace coefficient. The leading kernel has a unique
interior maximum, with the displayed derivative and half-binding peak 6/7.
The finite native relation error includes the complete long blank and
vanishing tail; arbitrary positive original innovations give a measurable
event with the stated finite error and probability, original drivers and
native clock protection. Small-gain conditions are primitive parameter
inequalities, and every path cap is proved internally. The peak is for
the leading coefficient; the separate exact noisy recall optimum is not
identified with that peak. No initial association, held writer, imposed
native event or successful trajectory is supplied. -/
@[clause "12.19" 10]
theorem result_12_19_10_L698 {Ω : Type*} [MeasurableSpace Ω] (P : Parameters) :
    (∀ p gap : ℝ, 0 ≤ p → 0 ≤ gap → ∀ i j : Fin 2,
      fullCoefficient P (pairedDisplay p gap) i j (2*p+gap)=twoCoefficient P.β p gap ∧
      Tendsto (fun d : ℝ ↦ coefficient P (pairedDisplay p gap) i j (2*p+gap+d))
        atTop (𝓝 (twoCoefficient P.β p gap))) ∧
    (∀ p gap L : ℝ, 0 ≤ p → gap ∈ Icc 0 L → ∀ i j : Fin 2,
      |fullCoefficient P (pairedDisplay p gap) i j (2*p+gap)-
        p^2*(b0 P.β+kernel P.β gap)| ≤ (L+3)*p^3) ∧
    peak P.β ∈ Ioo (0 : ℝ) 1 ∧
    (∀ gap : ℝ, HasDerivAt (kernel P.β)
      (Real.exp (-gap)*(b1 P.β-b0 P.β-b1 P.β*gap)) gap) ∧
    StrictMonoOn (kernel P.β) (Iic (peak P.β)) ∧
    StrictAntiOn (kernel P.β) (Ici (peak P.β)) ∧
    (∀ gap : ℝ, gap ≠ peak P.β → kernel P.β gap < kernel P.β (peak P.β)) ∧
    peak (1/2)=6/7 ∧
    (∀ (p gap d L : ℝ) (H : ℝ≥0), 0 < p → gap ∈ Icc 0 L → 0 ≤ d →
      (H : ℝ) = 2*p+gap+d → 3*(4*P.m*H) ≤ 1 → 2*(4*P.m*H) ≤ 1/2 →
      2*(P.m*(4*(2*p+gap)+4)) ≤ 1/2 →
      (∀ i j : Fin 2,
        |mindRelation ((reference P (pairedDisplay p gap)).state H) i j-
          P.m*p^2*(b0 P.β+kernel P.β gap)| ≤ spacingError P p gap d L) ∧
      (∀ δ failure : ℝ, 0 < δ → 0 < failure →
        ∃ ε : ℝ,∃ hε : 0 < ε,
          ∀ (B : EquationGround Ω (Sources 2)) (hB : CompletedEquationGround B),
            ∃ good : Set Ω,MeasurableSet good ∧ 1-failure ≤ B.μ.real good ∧
              ∀ z ∈ good,CertifiedPath P (pairedDisplay p gap) B hB hε H δ z ∧
                ∀ i j,|mindRelation
                  (((experiment P (pairedDisplay p gap) B hB hε H).supportHistory z).state H)
                    i j-P.m*p^2*(b0 P.β+kernel P.β gap)| ≤
                      δ+spacingError P p gap d L)) := by
  have hβ : P.β ∈ Ioo (0 : ℝ) 1 := ⟨P.β_pos,P.β_lt_one⟩
  refine ⟨?_,?_,peak_bounds hβ,kernel_deriv P.β,kernel_strictMono hβ,
    kernel_strictAnti hβ,fun _ h ↦ kernel_unique_peak hβ h,half_peak,?_⟩
  · intro p gap hp hg i j
    exact ⟨paired_coefficient P hp hg i j,paired_coefficient_tendsto P hp hg i j⟩
  · intro p gap L hp hg i j
    exact paired_coefficient_error P hp hg i j
  · intro p gap d L H hp hg hd htime hsmall hhalf hfinal
    refine ⟨fun i j ↦ paired_native_error P hp hg hd H htime hsmall hhalf hfinal i j,?_⟩
    intro δ failure hδ hf
    exact paired_noise_error P hp hg hd H htime hsmall hhalf hfinal hδ hf

end
end MindFormal.A695LearningValue.LearningLeading

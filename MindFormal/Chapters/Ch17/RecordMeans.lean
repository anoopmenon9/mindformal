import MindFormal.Chapters.Ch15.NativeFamilyProbabilities
import MindFormal.Tools.MinorizedObservables
set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.MessageRecords
noncomputable section
open Set MeasureTheory
open scoped NNReal

/-- A complete finite-range record includes its absence marker. Agreement
on a derived event pays the range times its full failure mass. -/
theorem bounded_record_error {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (x r : Ω → ℝ)
    (hx : Integrable x μ) (hr : Integrable r μ) {R e : ℝ}
    (hR : 0 ≤ R) (range : ∀ z, x z ∈ Icc 0 R ∧ r z ∈ Icc 0 R)
    (good : Set Ω) (hgood : MeasurableSet good)
    (mass : 1-e ≤ μ.real good) (same : ∀ z ∈ good, x z = r z) :
    |(∫ z, x z ∂μ) - ∫ z, r z ∂μ| ≤ R*e := by
  have hi := hx.sub hr
  have split := integral_add_compl hgood hi
  have hg : (∫ z in good, (x z-r z) ∂μ) = 0 := by
    apply integral_eq_zero_of_ae
    exact (ae_restrict_mem hgood).mono (fun z hz ↦ sub_eq_zero.mpr (same z hz))
  have hp : μ.real goodᶜ ≤ e := by
    have := probReal_add_probReal_compl (μ := μ) hgood
    linarith
  have hb : |∫ z in goodᶜ, (x z-r z) ∂μ| ≤ R*μ.real goodᶜ := by
    calc
      _ ≤ ∫ z in goodᶜ, |x z-r z| ∂μ := abs_integral_le_integral_abs
      _ ≤ ∫ _ in goodᶜ, R ∂μ := integral_mono hi.integrableOn.abs
          (integrable_const R) (fun z ↦ by
            rw [abs_le]
            obtain ⟨⟨hx0,hxR⟩,⟨hr0,hrR⟩⟩ := range z
            constructor <;> linarith)
      _ = R*μ.real goodᶜ := by simp [mul_comm]
  simp only [Pi.sub_apply] at split
  rw [hg, zero_add, integral_sub hx hr] at split
  rw [← split]
  exact hb.trans (mul_le_mul_of_nonneg_left hp hR)

/-- Native finite-menu numbers are bounded measurable reads of the original
slot; the absence value remains explicit, so neither completion nor a
conditional expectation is supplied. -/
theorem native_number_integrable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ}
    {T Λ J : Type*} [Fintype T] [Fintype Λ] [Fintype J]
    (E : StateExperiment Ω N n T Λ J) (H : ℝ≥0) (k : ℕ)
    (number : Fin N ⊕ Unit → ℝ) :
    Integrable (fun z ↦ number ((E.supportRecord H false k z).2)) E.ground.μ := by
  let := E.ground.probability
  apply MinorizedInvariant.bounded_integrable E.ground.μ
    (C := Finset.univ.sup' Finset.univ_nonempty (fun a : Fin N ⊕ Unit ↦ ‖number a‖))
    ((measurable_of_finite number).comp (E.support_record_measurable H false k).snd)
  intro z
  exact Finset.le_sup' (fun a ↦ ‖number a‖) (Finset.mem_univ _)

/-- A strict reference difference survives exactly the complete two-arm
range bill. The inputs may be dependent and include unmatched failures. -/
theorem paired_mean_direction {x₀ x₁ r₀ r₁ e₀ e₁ R : ℝ}
    (h₀ : |x₀-r₀| ≤ R*e₀) (h₁ : |x₁-r₁| ≤ R*e₁)
    (margin : R*(e₀+e₁) < r₁-r₀) : x₀ < x₁ := by
  have ha := abs_le.mp h₀
  have hb := abs_le.mp h₁
  nlinarith

/-- A primitive preparation region with a proved menu displacement supplies
the reference mean gap. No mass of native or reference crossings is assumed. -/
theorem profile_gap {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (f g : Ω → ℝ)
    (hf : Integrable f μ) (hg : Integrable g μ) (P : Set Ω)
    (hP : MeasurableSet P) (δ : ℝ)
    (ordered : ∀ z, f z ≤ g z) (onProfile : ∀ z ∈ P, δ ≤ g z-f z) :
    δ*μ.real P ≤ (∫ z, g z ∂μ)-(∫ z, f z ∂μ) := by
  have h := integral_mono ((integrable_const δ).indicator hP) (hg.sub hf)
    (fun z ↦ by
      by_cases hz : z ∈ P
      · simpa [hz] using onProfile z hz
      · simpa [hz] using sub_nonneg.mpr (ordered z))
  simpa [integral_indicator hP, integral_sub hg hf, mul_comm] using h

end
end MindFormal.MessageRecords

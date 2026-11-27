import MindFormal.Tools.A897RecallCompletion.ListProbability
import Mathlib.Probability.ConditionalProbability

set_option linter.style.header false
set_option linter.style.longLine false

/-! Assignment fibres retain the initial cutoff CDF by independence.
The conditional failure mass is charged on each fibre, before averaging. -/
namespace MindFormal.A897RecallCompletion
noncomputable section
open Set MeasureTheory ProbabilityTheory

variable {Ω P : Type*} [MeasurableSpace Ω] [MeasurableSpace P]
  (μ : Measure Ω) [IsProbabilityMeasure μ]

omit [MeasurableSpace P] in
/-- The native scalar equation holds almost surely. Preserve its null
set through the probability transfer instead of adding a pointwise solver
assumption or assuming the probability space is completed. -/
theorem list_cdf_sandwich_ae (Z : Ω → ℝ) (F : ℝ → ℝ) (K p Δ ε : ℝ)
    (cdf : ∀ x, μ.real {ω | Z ω ≤ x} = F x)
    (recalled G : Set Ω) (hG : MeasurableSet G) (hp : 1 - ε ≤ μ.real G)
    (lower : ∀ᵐ ω ∂μ, ω ∈ G → Z ω ≤ K * p - Δ → ω ∈ recalled)
    (upper : ∀ᵐ ω ∂μ, ω ∈ G → ω ∈ recalled → Z ω ≤ K * p + Δ) :
    F (K * p - Δ) - ε ≤ μ.real recalled ∧
      μ.real recalled ≤ F (K * p + Δ) + ε := by
  have hg : μ.real Gᶜ ≤ ε := by
    rw [probReal_compl_eq_one_sub hG]
    linarith
  have hl : {ω | Z ω ≤ K * p - Δ} ≤ᵐ[μ] recalled ∪ Gᶜ := by
    filter_upwards [lower] with ω hω hz
    by_cases hw : ω ∈ G
    · exact Or.inl (hω hw hz)
    · exact Or.inr hw
  have hu : recalled ≤ᵐ[μ] {ω | Z ω ≤ K * p + Δ} ∪ Gᶜ := by
    filter_upwards [upper] with ω hω hr
    by_cases hw : ω ∈ G
    · exact Or.inl (hω hw hr)
    · exact Or.inr hw
  have hlo := (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hl)).trans
    (measureReal_union_le recalled Gᶜ)
  have hup := (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hu)).trans
    (measureReal_union_le {ω | Z ω ≤ K * p + Δ} Gᶜ)
  change μ.real {ω | Z ω ≤ K * p - Δ} ≤ _ at hlo
  change μ.real recalled ≤ _ at hup
  rw [cdf] at hlo hup
  exact ⟨by linarith, by linarith⟩

omit [MeasurableSpace P] [IsProbabilityMeasure μ] in
theorem assignment_cond_real (assigned : Ω → P) (p : P)
    (hA : MeasurableSet (assigned ⁻¹' {p})) (S : Set Ω) :
    (μ[|assigned ⁻¹' {p}]).real S =
      μ.real (S ∩ assigned ⁻¹' {p}) / μ.real (assigned ⁻¹' {p}) := by
  rw [measureReal_def, cond_apply hA, ENNReal.toReal_mul, ENNReal.toReal_inv, inter_comm]
  change (μ.real (assigned ⁻¹' {p}))⁻¹ * μ.real (S ∩ assigned ⁻¹' {p}) = _
  ring

omit [IsProbabilityMeasure μ] in
theorem assigned_cond_cdf (Z : Ω → ℝ) (assigned : Ω → P)
    (hind : IndepFun Z assigned μ) (p : P)
    (hp : MeasurableSet ({p} : Set P)) (hA : MeasurableSet (assigned ⁻¹' {p}))
    (hpos : 0 < μ.real (assigned ⁻¹' {p})) (x : ℝ) :
    (μ[|assigned ⁻¹' {p}]).real {ω | Z ω ≤ x} = μ.real {ω | Z ω ≤ x} := by
  rw [assignment_cond_real μ assigned p hA]
  exact assigned_cdf μ Z assigned hind p hp hpos x

/-- This consumes literal events once the two native implications have
been derived. It does not silently assume that an unconditional noise
price holds after conditioning on an assigned category. -/
theorem conditional_list_sandwich (Z : Ω → ℝ) (F : ℝ → ℝ)
    (assigned : Ω → P) (hind : IndepFun Z assigned μ) (p : P)
    (hp : MeasurableSet ({p} : Set P)) (hA : MeasurableSet (assigned ⁻¹' {p}))
    (hpos : 0 < μ.real (assigned ⁻¹' {p})) (K category Δ ε : ℝ)
    (cdf : ∀ x, μ.real {ω | Z ω ≤ x} = F x)
    (recalled G : Set Ω) (hG : MeasurableSet G)
    (good : 1 - ε ≤ μ.real (G ∩ assigned ⁻¹' {p}) / μ.real (assigned ⁻¹' {p}))
    (lower : ∀ᵐ ω ∂μ, ω ∈ G → assigned ω = p → Z ω ≤ K * category - Δ → ω ∈ recalled)
    (upper : ∀ᵐ ω ∂μ, ω ∈ G → assigned ω = p → ω ∈ recalled → Z ω ≤ K * category + Δ) :
    F (K * category - Δ) - ε ≤
        μ.real (recalled ∩ assigned ⁻¹' {p}) / μ.real (assigned ⁻¹' {p}) ∧
      μ.real (recalled ∩ assigned ⁻¹' {p}) / μ.real (assigned ⁻¹' {p}) ≤
        F (K * category + Δ) + ε := by
  have hne : μ (assigned ⁻¹' {p}) ≠ 0 := by
    intro h
    have hz : μ.real (assigned ⁻¹' {p}) = 0 := by simp [measureReal_def, h]
    linarith
  let ν := μ[|assigned ⁻¹' {p}]
  let : IsProbabilityMeasure ν := cond_isProbabilityMeasure hne
  have hf : ∀ x, ν.real {ω | Z ω ≤ x} = F x := by
    intro x
    exact (assigned_cond_cdf μ Z assigned hind p hp hA hpos x).trans (cdf x)
  have hgood : 1 - ε ≤ ν.real (G ∩ assigned ⁻¹' {p}) := by
    rw [show ν.real (G ∩ assigned ⁻¹' {p}) =
      μ.real (G ∩ assigned ⁻¹' {p}) / μ.real (assigned ⁻¹' {p}) by
        rw [show ν = μ[|assigned ⁻¹' {p}] from rfl, assignment_cond_real μ assigned p hA,
          inter_assoc, inter_self]]
    exact good
  have h := list_cdf_sandwich_ae ν Z F K category Δ ε hf recalled
    (G ∩ assigned ⁻¹' {p}) (hG.inter hA) hgood
    (by
      filter_upwards [cond_absolutelyContinuous.ae_le lower] with ω hω hG hz
      exact hω hG.1 hG.2 hz)
    (by
      filter_upwards [cond_absolutelyContinuous.ae_le upper] with ω hω hG hr
      exact hω hG.1 hG.2 hr)
  simpa only [ν, assignment_cond_real μ assigned p hA] using h

end
end MindFormal.A897RecallCompletion

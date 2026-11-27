import MindFormal.Tools.MinorizedObservables
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Topology.Algebra.UniformConvergence
set_option linter.style.header false

namespace MindFormal.VaryingProbability
noncomputable section
open Set MeasureTheory Filter Topology

variable {X ι : Type*} [MeasurableSpace X]

/-- Convergence of the selected measures against every bounded measurable
read. Total-variation convergence implies this condition; it is weaker than
requiring a derivative of the selected measures. -/
def ReadsTendsto (π : ι → Measure X) (π₀ : Measure X) (l : Filter ι) : Prop :=
  ∀ (f : X → ℝ), Measurable f → (∃ C, ∀ x, ‖f x‖ ≤ C) →
    Tendsto (fun t ↦ ∫ x, f x ∂π t) l (𝓝 (∫ x, f x ∂π₀))

/-- Uniform convergence of bounded measurable integrands can be passed
through changing probability measures with bounded-read convergence.
Both changes are controlled; no integral limit is supplied for the varying read. -/
theorem integral_tendsto_uniform (π : ι → Measure X) [∀ t, IsProbabilityMeasure (π t)]
    (π₀ : Measure X) {l : Filter ι} (hπ : ReadsTendsto π π₀ l)
    {F : ι → X → ℝ} {f : X → ℝ} (hF : ∀ t, Measurable (F t))
    (hf : Measurable f) {C : ℝ} (bf : ∀ x, ‖f x‖ ≤ C)
    (hu : TendstoUniformly F f l) :
    Tendsto (fun t ↦ ∫ x, F t x ∂π t) l (𝓝 (∫ x, f x ∂π₀)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hu' := Metric.tendstoUniformly_iff.mp hu (ε / 2) (by positivity)
  have hp := Metric.tendsto_nhds.mp (hπ f hf ⟨C,bf⟩) (ε / 2) (by positivity)
  filter_upwards [hu', hp] with t ht hp
  have hdiff : ∀ x, ‖F t x - f x‖ ≤ ε / 2 := fun x ↦ by
    simpa only [dist_eq_norm, norm_sub_rev] using (ht x).le
  have hi := MinorizedInvariant.bounded_integrable (π t) hf bf
  have hiF : Integrable (F t) (π t) := by
    apply MinorizedInvariant.bounded_integrable _ (hF t) (C := ε / 2 + C)
    intro x
    calc
      ‖F t x‖ ≤ ‖F t x - f x‖ + ‖f x‖ := norm_le_norm_sub_add _ _
      _ ≤ _ := add_le_add (hdiff x) (bf x)
  have hb : ‖(∫ x, F t x ∂π t) - ∫ x, f x ∂π t‖ ≤ ε / 2 := by
    rw [← integral_sub hiF hi]
    simpa only [measureReal_def, measure_univ, ENNReal.toReal_one, mul_one] using
      norm_integral_le_of_norm_le_const (μ := π t) (Eventually.of_forall hdiff)
  calc
    dist (∫ x, F t x ∂π t) (∫ x, f x ∂π₀) ≤
        dist (∫ x, F t x ∂π t) (∫ x, f x ∂π t) +
        dist (∫ x, f x ∂π t) (∫ x, f x ∂π₀) := dist_triangle _ _ _
    _ < ε := by simp only [dist_eq_norm] at hp ⊢; linarith

omit [MeasurableSpace X] in
/-- Uniform differentiability implies uniform continuity at the base
parameter, for bounded derivative reads. The state space is unrestricted. -/
theorem uniform_continuity_of_slope {F : ℝ → X → ℝ} {f' : X → ℝ} {a C : ℝ}
    (bound : ∀ x, ‖f' x‖ ≤ C)
    (hu : TendstoUniformly (fun t x ↦ (F t x - F a x) / (t - a)) f' (𝓝[≠] a)) :
    TendstoUniformly F (F a) (𝓝[≠] a) := by
  apply Metric.tendstoUniformly_iff.mpr
  intro ε hε
  have hs := Metric.tendstoUniformly_iff.mp hu 1 zero_lt_one
  have small : ∀ᶠ t in 𝓝[≠] a, |t-a| < ε / (|C| + 1) := by
    have ht : Tendsto (fun t : ℝ ↦ |t-a|) (𝓝[≠] a) (𝓝 0) := by
      have ht0 : Tendsto (fun t : ℝ ↦ t) (𝓝[≠] a) (𝓝 a) :=
        tendsto_id.mono_left nhdsWithin_le_nhds
      simpa using (ht0.sub
        (tendsto_const_nhds : Tendsto (fun _ : ℝ ↦ a) (𝓝[≠] a) (𝓝 a))).abs
    exact ht.eventually (gt_mem_nhds (by positivity))
  filter_upwards [hs, small, self_mem_nhdsWithin] with t ht hsmall hne x
  have hta : t-a ≠ 0 := sub_ne_zero.mpr hne
  have hb : ‖(F t x - F a x) / (t-a)‖ ≤ |C| + 1 := by
    have hd : ‖(F t x - F a x) / (t-a) - f' x‖ ≤ 1 := by
      simpa only [dist_eq_norm, norm_sub_rev] using (ht x).le
    calc
      _ ≤ ‖(F t x - F a x) / (t-a) - f' x‖ + ‖f' x‖ := norm_le_norm_sub_add _ _
      _ ≤ 1 + C := add_le_add hd (bound x)
      _ ≤ _ := by linarith [le_abs_self C]
  have he : F t x - F a x = (t-a) * ((F t x - F a x) / (t-a)) := by field_simp
  rw [dist_eq_norm, norm_sub_rev, he, norm_mul, Real.norm_eq_abs]
  exact (mul_le_mul_of_nonneg_left hb (abs_nonneg _)).trans_lt
    ((lt_div_iff₀ (by positivity : 0 < |C|+1)).mp hsmall)

end
end MindFormal.VaryingProbability

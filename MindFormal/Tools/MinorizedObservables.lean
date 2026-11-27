import MindFormal.Tools.MinorizedInvariant
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Real
set_option linter.style.header false

namespace MindFormal.MinorizedInvariant
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped ENNReal

variable {X : Type*} [MeasurableSpace X]

/-- Uniformly bounded measurable real reads are integrable under every
finite measure. This helper retains the complete measurable state space. -/
theorem bounded_integrable (μ : Measure X) [IsFiniteMeasure μ]
    {g : X → ℝ} (hg : Measurable g) {C : ℝ} (bound : ∀ x, ‖g x‖ ≤ C) :
    Integrable g μ :=
  (integrable_const C).mono' hg.aestronglyMeasurable (Filter.Eventually.of_forall bound)

/-- The residual split gives the observable version of uniform mixing.
No density, finite state space or supplied observable convergence is used. -/
theorem iterate_integral_bound (κ : Kernel X X) [IsMarkovKernel κ]
    (ν : Measure X) [IsProbabilityMeasure ν] (ε : ℝ≥0∞) (hε : ε ≤ 1)
    (minor : ∀ x, ε • ν ≤ κ x)
    (μ ζ : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure ζ]
    (n : ℕ) {g : X → ℝ} (hg : Measurable g) {C : ℝ}
    (bound : ∀ x, ‖g x‖ ≤ C) :
    ‖(∫ x, g x ∂iterate κ μ n) - ∫ x, g x ∂iterate κ ζ n‖ ≤
      2 * C * (1 - ε).toReal ^ n := by
  let r := residual κ ν ε hε minor
  let q := refreshed κ ν ε hε minor n
  have hμ := iterate_split κ ν ε hε minor μ n
  have hζ := iterate_split κ ν ε hε minor ζ n
  have hq : q ≤ iterate κ μ n := by
    rw [hμ]; exact Measure.le_iff.mpr fun s _ ↦ le_add_right le_rfl
  have hrμ : iterate r μ n ≤ iterate κ μ n := by
    rw [hμ]; exact Measure.le_iff.mpr fun s _ ↦ le_add_left le_rfl
  have hrζ : iterate r ζ n ≤ iterate κ ζ n := by
    rw [hζ]; exact Measure.le_iff.mpr fun s _ ↦ le_add_left le_rfl
  have : IsFiniteMeasure q := isFiniteMeasure_of_le _ hq
  have : IsFiniteMeasure (iterate r μ n) := isFiniteMeasure_of_le _ hrμ
  have : IsFiniteMeasure (iterate r ζ n) := isFiniteMeasure_of_le _ hrζ
  have mass (ρ : Measure X) [IsProbabilityMeasure ρ] :
      (iterate r ρ n).real univ = (1 - ε).toReal ^ n := by
    simp only [measureReal_def, r, residual_iterate_mass, measure_univ, mul_one,
      ENNReal.toReal_pow]
  have hm := norm_integral_le_of_norm_le_const
    (μ := iterate r μ n) (Filter.Eventually.of_forall bound)
  have hz := norm_integral_le_of_norm_le_const
    (μ := iterate r ζ n) (Filter.Eventually.of_forall bound)
  rw [mass] at hm hz
  rw [hμ, hζ, integral_add_measure (bounded_integrable q hg bound)
    (bounded_integrable (iterate r μ n) hg bound),
    integral_add_measure (bounded_integrable q hg bound)
    (bounded_integrable (iterate r ζ n) hg bound)]
  calc
    _ = ‖(∫ x, g x ∂iterate r μ n) - ∫ x, g x ∂iterate r ζ n‖ := by congr 1; ring
    _ ≤ ‖∫ x, g x ∂iterate r μ n‖ + ‖∫ x, g x ∂iterate r ζ n‖ := norm_sub_le _ _
    _ ≤ C * (1 - ε).toReal ^ n + C * (1 - ε).toReal ^ n := add_le_add hm hz
    _ = _ := by ring

/-- The same estimate for every step under the entry's m-step
minorization, including steps between block boundaries. -/
theorem iterate_integral_bound_blocks (κ : Kernel X X) [IsMarkovKernel κ]
    (ν : Measure X) [IsProbabilityMeasure ν] (ε : ℝ≥0∞) (hε : ε ≤ 1)
    (m : ℕ) (minor : ∀ x, ε • ν ≤ power κ m x)
    (π : Measure X) [IsProbabilityMeasure π] (invariant : κ ∘ₘ π = π)
    (μ : Measure X) [IsProbabilityMeasure μ] (n : ℕ)
    {g : X → ℝ} (hg : Measurable g) {C : ℝ} (bound : ∀ x, ‖g x‖ ≤ C) :
    ‖(∫ x, g x ∂iterate κ μ n) - ∫ x, g x ∂π‖ ≤
      2 * C * (1 - ε).toReal ^ (n / m) := by
  have hi : power κ m ∘ₘ π = π := (power_comp κ π m).trans
    (iterate_invariant κ π invariant m)
  have h := iterate_integral_bound (power κ m) ν ε hε minor
    (iterate κ μ (n % m)) π (n / m) hg bound
  rw [iterate_invariant _ π hi, iterate_power] at h
  have he : iterate κ (iterate κ μ (n % m)) (m * (n / m)) = iterate κ μ n := by
    change (fun ρ ↦ κ ∘ₘ ρ)^[m * (n / m)] ((fun ρ ↦ κ ∘ₘ ρ)^[n % m] μ) =
      (fun ρ ↦ κ ∘ₘ ρ)^[n] μ
    rw [← Function.iterate_add_apply, Nat.div_add_mod]
  rwa [he] at h

/-- Repeating a geometric bound a positive finite number of times
preserves summability; this is the actual block-minorization rate. -/
theorem summable_geometric_blocks {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1)
    {m : ℕ} (hm : 0 < m) : Summable (fun n : ℕ ↦ q ^ (n / m)) := by
  have : NeZero m := ⟨Nat.ne_of_gt hm⟩
  have hs : Summable (fun p : ℕ × Fin m ↦ q ^ p.1) := by
    apply (summable_prod_of_nonneg (fun _ ↦ pow_nonneg hq0 _)).mpr
    refine ⟨fun _ ↦ (hasSum_fintype _).summable, ?_⟩
    simpa only [tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul] using (summable_geometric_of_lt_one hq0 hq1).mul_left (m : ℝ)
  exact (Nat.divModEquiv m).summable_iff.mpr hs

end
end MindFormal.MinorizedInvariant

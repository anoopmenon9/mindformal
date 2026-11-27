import MindFormal.Tools.KernelResponse
import MindFormal.Tools.A678NativeRoles.FinitePerformance

set_option linter.style.header false
set_option linter.style.longLine false

namespace MindFormal.A630GameLearning.Sequential
noncomputable section
open MeasureTheory ProbabilityTheory KernelPoisson
open scoped BigOperators

variable {X : Type*} [MeasurableSpace X]

/-- SQ17.1's response uses exactly its summable bounded centered Poisson
series. No minorization, derivative or asserted Poisson equation is added. -/
theorem response (P Q : Kernel X X) [IsMarkovKernel P] [IsMarkovKernel Q]
    (π ρ : Measure X) [IsProbabilityMeasure π] [IsProbabilityMeasure ρ]
    (hp : P ∘ₘ π = π) (hq : Q ∘ₘ ρ = ρ)
    (G G' w w' : X → ℝ) (hG : Measurable G) (hG' : Measurable G')
    (hw : Measurable w) (hw' : Measurable w')
    (bG : ∀ x, ‖G x‖ ≤ 1) (bG' : ∀ x, ‖G' x‖ ≤ 1)
    (bw : ∀ x, ‖w x‖ ≤ 1) (bw' : ∀ x, ‖w' x‖ ≤ 1)
    (pos : 0 < ∫ x, w x ∂π) (pos' : 0 < ∫ x, w' x ∂ρ)
    (b : ℕ → ℝ) (hs : Summable b)
    (bound : ∀ k x, ‖term P (fun y ↦ G y - freeRatio π G w * w y) k x‖ ≤ b k) :
    let q := freeRatio π G w
    let H := solution P (fun x ↦ G x - q * w x)
    Measurable H ∧ (∀ x, ‖H x‖ ≤ ∑' k, b k) ∧
      (∫ x, H x ∂π) = 0 ∧
      (∀ x, H x - (∫ y, H y ∂P x) = G x - q * w x) ∧
      freeRatio ρ G' w' - q =
        (∫ x, G' x - G x - q * (w' x - w x) +
          ((∫ y, H y ∂Q x) - ∫ y, H y ∂P x) ∂ρ) / (∫ x, w' x ∂ρ) := by
  let q := freeRatio π G w
  let H := solution P (fun x ↦ G x - q * w x)
  have hg := hG.sub (hw.const_mul q)
  have bg (x) : ‖G x - q * w x‖ ≤ 1 + |q| := by
    calc
      _ ≤ ‖G x‖ + ‖q * w x‖ := norm_sub_le _ _
      _ ≤ 1 + |q| * 1 := by
        rw [norm_mul, Real.norm_eq_abs q]
        exact add_le_add (bG x) (mul_le_mul_of_nonneg_left (bw x) (abs_nonneg q))
      _ = _ := by ring
  obtain ⟨hm, hb, hc, he⟩ := KernelPoisson.series P π hp hg bg
    (freeRatio_centered π hG hw bG bw pos) b hs bound
  change Measurable H at hm
  change (∀ x, ‖H x‖ ≤ ∑' k, b k) at hb
  change (∫ x, H x ∂π) = 0 at hc
  change (∀ x, H x - (∫ y, H y ∂P x) = G x - q * w x) at he
  refine ⟨hm, hb, hc, he, ?_⟩
  have hi := MinorizedInvariant.bounded_integrable ρ hm hb
  have hQi : Integrable (fun x ↦ ∫ y, H y ∂Q x) ρ :=
    MinorizedInvariant.bounded_integrable ρ hm.stronglyMeasurable.integral_kernel.measurable
      (fun x ↦ by simpa only [probReal_univ, mul_one] using
        norm_integral_le_of_norm_le_const (μ := Q x) (Filter.Eventually.of_forall hb))
  have hQ : (∫ x, (∫ y, H y ∂Q x) ∂ρ) = ∫ x, H x ∂ρ := by
    rw [← KernelPoisson.integral_comp Q ρ hm hb, hq]
  have iG := MinorizedInvariant.bounded_integrable ρ hG' bG'
  have iw := (MinorizedInvariant.bounded_integrable ρ hw' bw').const_mul q
  have hn : (∫ x, G' x - G x - q * (w' x - w x) +
      ((∫ y, H y ∂Q x) - ∫ y, H y ∂P x) ∂ρ) =
      (∫ x, G' x ∂ρ) - q * ∫ x, w' x ∂ρ := by
    calc
      _ = ∫ x, (G' x - q * w' x) + (∫ y, H y ∂Q x) - H x ∂ρ := by
        apply integral_congr_ae
        exact Filter.Eventually.of_forall fun x ↦ by
          have hx := he x
          change H x - (∫ y, H y ∂P x) = G x - q * w x at hx
          linarith
      _ = _ := by
        have hsub := integral_sub ((iG.sub iw).add hQi) hi
        have hadd := integral_add (iG.sub iw) hQi
        have hdiff := integral_sub iG iw
        simp only [Pi.sub_apply, Pi.add_apply] at hsub hadd hdiff
        rw [hsub, hadd, hdiff, integral_const_mul, hQ]
        ring
  change freeRatio ρ G' w' - q = _
  rw [hn]
  unfold freeRatio
  field_simp [ne_of_gt pos']

open A678NativeRoles.FinitePerformance

def terminalScore (N : ℕ) (f : Read X) (j : ℕ) : Read X :=
  if j = N then f else zero

theorem total_terminal (ζ : ℕ → Measure X) (f : Read X) (N : ℕ) :
    total ζ (terminalScore N f) (N + 1) = ∫ x, f x ∂ζ N := by
  unfold total
  rw [Finset.sum_eq_single N]
  · simp [terminalScore]
  · intro j _ hj
    simp [terminalScore, hj, zero]
  · simp

/-- One changed edge, the new preceding-edge law, and the old following
edge value. Universal bounded measurable reads determine the full finite
kernel product. The last, zero-continuation term is kept explicitly. -/
theorem edge_product (P Q : ℕ → Kernel X X)
    [∀ k, IsMarkovKernel (P k)] [∀ k, IsMarkovKernel (Q k)]
    (π : Measure X) [IsProbabilityMeasure π] (f : Read X) (N : ℕ) :
    (∫ x, f x ∂propagate Q π N) - (∫ x, f x ∂propagate P π N) =
      ∑ j ∈ Finset.range (N + 1), ∫ x,
        ((∫ y, value P (terminalScore N f) (N + 1) (j + 1) y ∂Q j x) -
          (∫ y, value P (terminalScore N f) (N + 1) (j + 1) y ∂P j x))
        ∂propagate Q π j := by
  have h := difference P Q (terminalScore N f) (terminalScore N f)
    (propagate P π) (propagate Q π) (N + 1) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
  simpa only [total_terminal, propagate, sub_self, zero_add, correction] using h

end
end MindFormal.A630GameLearning.Sequential

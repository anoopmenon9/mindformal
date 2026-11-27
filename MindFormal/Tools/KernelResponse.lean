import MindFormal.Tools.KernelPoisson
set_option linter.style.header false

namespace MindFormal.KernelPoisson
noncomputable section
open Set MeasureTheory ProbabilityTheory
open MinorizedInvariant
open scoped ENNReal

variable {X : Type*} [MeasurableSpace X]

/-- A free-mark probability is the stationary mark mass divided by the
stationary free mass. Positivity is required by the theorems interpreting it. -/
def freeRatio (π : Measure X) (G w : X → ℝ) : ℝ := (∫ x, G x ∂π) / ∫ x, w x ∂π

/-- Subtracting the free-mass-weighted probability centers the observable.
Only bounded measurable marks and a nonzero free denominator are needed. -/
theorem freeRatio_centered (π : Measure X) [IsProbabilityMeasure π]
    {G w : X → ℝ} (hG : Measurable G) (hw : Measurable w)
    {CG Cw : ℝ} (bG : ∀ x, ‖G x‖ ≤ CG) (bw : ∀ x, ‖w x‖ ≤ Cw)
    (positive : 0 < ∫ x, w x ∂π) :
    (∫ x, G x - freeRatio π G w * w x ∂π) = 0 := by
  rw [integral_sub (bounded_integrable π hG bG)
    ((bounded_integrable π hw bw).const_mul _), integral_const_mul]
  exact sub_eq_zero.mpr (div_mul_cancel₀ _ (ne_of_gt positive)).symm

/-- Exact signed response, OM1.3. The complete-state Poisson series is
constructed by positive block minorization. The second invariant measure
may belong to any other Markov kernel on the same state space; it need not
share the first kernel's minorization. Both free denominators are retained. -/
theorem freeRatio_difference (κ κ' : Kernel X X) [IsMarkovKernel κ] [IsMarkovKernel κ']
    (ν : Measure X) [IsProbabilityMeasure ν] (ε : ℝ≥0∞)
    (hε : ε ≤ 1) (positiveε : ε ≠ 0) (m : ℕ) (hm : 0 < m)
    (minor : ∀ x, ε • ν ≤ power κ m x)
    (π π' : Measure X) [IsProbabilityMeasure π] [IsProbabilityMeasure π']
    (invariant : κ ∘ₘ π = π) (invariant' : κ' ∘ₘ π' = π')
    {G G' w w' : X → ℝ} (hG : Measurable G) (hG' : Measurable G')
    (hw : Measurable w) (hw' : Measurable w')
    {CG CG' Cw Cw' : ℝ} (bG : ∀ x, ‖G x‖ ≤ CG) (bG' : ∀ x, ‖G' x‖ ≤ CG')
    (bw : ∀ x, ‖w x‖ ≤ Cw) (bw' : ∀ x, ‖w' x‖ ≤ Cw')
    (positive : 0 < ∫ x, w x ∂π) (positive' : 0 < ∫ x, w' x ∂π') :
    let μ := freeRatio π G w
    let h := solution κ (fun x ↦ G x - μ * w x)
    freeRatio π' G' w' - μ =
      (∫ x, (G' x - G x) - μ * (w' x - w x) +
        ((∫ y, h y ∂κ' x) - ∫ y, h y ∂κ x) ∂π') / (∫ x, w' x ∂π') := by
  let μ := freeRatio π G w
  let g := fun x ↦ G x - μ * w x
  let h := solution κ g
  have hg : Measurable g := hG.sub (hw.const_mul μ)
  have bg (x) : ‖g x‖ ≤ CG + |μ| * Cw := by
    calc
      _ ≤ ‖G x‖ + ‖μ * w x‖ := norm_sub_le _ _
      _ = ‖G x‖ + |μ| * ‖w x‖ := by rw [norm_mul, Real.norm_eq_abs μ]
      _ ≤ _ := add_le_add (bG x) (mul_le_mul_of_nonneg_left (bw x) (abs_nonneg μ))
  have centered := freeRatio_centered π hG hw bG bw positive
  obtain ⟨hh, ⟨B, bh⟩, _, poisson⟩ :=
    of_minorization κ ν ε hε positiveε m hm minor π invariant hg bg centered
  have ih : Integrable h π' := bounded_integrable π' hh bh
  have ip : Integrable (fun x ↦ ∫ y, h y ∂κ' x) π' :=
    bounded_integrable π' hh.stronglyMeasurable.integral_kernel.measurable
      (fun x ↦ by simpa [measureReal_def] using
        norm_integral_le_of_norm_le_const (μ := κ' x) (Filter.Eventually.of_forall bh))
  have hp : (∫ x, (∫ y, h y ∂κ' x) ∂π') = ∫ x, h x ∂π' := by
    rw [← integral_comp κ' π' hh bh, invariant']
  have iG' := bounded_integrable π' hG' bG'
  have iw' := (bounded_integrable π' hw' bw').const_mul μ
  have numerator :
      (∫ x, (G' x - G x) - μ * (w' x - w x) +
        ((∫ y, h y ∂κ' x) - ∫ y, h y ∂κ x) ∂π') =
      (∫ x, G' x ∂π') - μ * ∫ x, w' x ∂π' := by
    calc
      _ = ∫ x, (G' x - μ * w' x) + (∫ y, h y ∂κ' x) - h x ∂π' := by
        apply integral_congr_ae
        apply Filter.Eventually.of_forall
        intro x
        have he := poisson x
        change h x - (∫ y, h y ∂κ x) = G x - μ * w x at he
        linarith
      _ = _ := by
        have he := integral_sub ((iG'.sub iw').add ip) ih
        have ha := integral_add (iG'.sub iw') ip
        have hs := integral_sub iG' iw'
        dsimp only [Pi.sub_apply, Pi.add_apply] at he ha hs
        rw [he, ha, hs, integral_const_mul, hp]
        ring
  change freeRatio π' G' w' - μ = _
  rw [numerator]
  unfold freeRatio
  field_simp

end
end MindFormal.KernelPoisson

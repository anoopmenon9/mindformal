import Mathlib.Analysis.Calculus.ImplicitFunction.ProdDomain
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Tactic

set_option linter.style.header false

namespace MindFormal.CompanionTransactions
noncomputable section
open Filter
open scoped Topology

theorem scalar_linear (L : ℝ →L[ℝ] ℝ) (x : ℝ) : L x = x * L 1 := by
  simpa only [smul_eq_mul, mul_one] using L.map_smul x (1 : ℝ)

/-- Implicit differentiation of a stable specified root. Stability is
continuity of the selected first crossing, not its differentiability.
The consumer below identifies this root with the actual native first act. -/
theorem stable_root_derivative (m : ℝ × ℝ → ℝ) (L : ℝ × ℝ →L[ℝ] ℝ)
    (p₀ t₀ : ℝ) (first : ℝ → ℝ)
    (smooth : HasStrictFDerivAt m L (p₀, t₀))
    (transverse : L (0, 1) ≠ 0) (atPoint : first p₀ = t₀)
    (stable : ContinuousAt first p₀)
    (roots : ∀ᶠ p in 𝓝 p₀, m (p, first p) = m (p₀, t₀)) :
    HasDerivAt first (-L (1,0) / L (0,1)) p₀ := by
  let R := L ∘L ContinuousLinearMap.inr ℝ ℝ ℝ
  let P := L ∘L ContinuousLinearMap.inl ℝ ℝ ℝ
  have hR : R 1 = L (0,1) := rfl
  let inverse := (L (0,1))⁻¹ • ContinuousLinearMap.id ℝ ℝ
  have right : R ∘L inverse = ContinuousLinearMap.id ℝ ℝ := by
    apply ContinuousLinearMap.ext
    intro x
    change R ((L (0,1))⁻¹ * x) = x
    rw [scalar_linear R, hR]
    field_simp
  have left : inverse ∘L R = ContinuousLinearMap.id ℝ ℝ := by
    apply ContinuousLinearMap.ext
    intro x
    change (L (0,1))⁻¹ * R x = x
    rw [scalar_linear R, hR]
    field_simp
  have invertible : R.IsInvertible := .of_inverse right left
  let root := smooth.implicitFunctionOfProdDomain invertible
  have localEq : first =ᶠ[𝓝 p₀] root := by
    have ht : Tendsto (fun p ↦ (p, first p)) (𝓝 p₀) (𝓝 (p₀,t₀)) := by
      simpa only [atPoint, id_eq] using (continuousAt_id.prodMk stable).tendsto
    filter_upwards [ht.eventually (smooth.eventually_apply_eq_iff_implicitFunctionOfProdDomain
      invertible), roots] with p he hp
    exact (he.mp hp).symm
  have hd := (smooth.hasStrictFDerivAt_implicitFunctionOfProdDomain invertible).hasFDerivAt
    |>.hasDerivAt
  have hi : R.inverse (P 1) = L (1,0) / L (0,1) := by
    rw [ContinuousLinearMap.inverse_eq right left]
    change (L (0,1))⁻¹ * L (1,0) = _
    ring
  have hv : (-(R.inverse) ∘L P) 1 = -L (1,0) / L (0,1) := by
    simp only [ContinuousLinearMap.comp_apply, neg_apply, hi]
    ring
  rw [show -(L ∘L ContinuousLinearMap.inr ℝ ℝ ℝ).inverse ∘L
      (L ∘L ContinuousLinearMap.inl ℝ ℝ ℝ) = -(R.inverse) ∘L P from rfl, hv] at hd
  exact hd.congr_of_eventuallyEq localEq

end
end MindFormal.CompanionTransactions

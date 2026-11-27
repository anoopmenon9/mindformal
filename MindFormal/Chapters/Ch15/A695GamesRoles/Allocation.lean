import MindTag
import MindFormal.Tools.A695GamesRoles.BlockOrder

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.A695GamesRoles
noncomputable section
open Set MeasureTheory ProbabilityTheory ItoFiltration
open A617Transaction.HeldGaussian
open scoped NNReal BigOperators

variable {Block Ω J : Type*} [Fintype Block] {N : ℕ}
  [mΩ : MeasurableSpace Ω] [Fintype J]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ}

/-- PM3.5, the named fixed-presence, fixed-delivery linear comparison.
All finite blocks retain their own rates and horizons and share the original
Brownian sources. Every linear projection transports arbitrary entering
moments; only the Gaussian entering branch concludes normality and its
strict sign formula. The two actual held III maps give the opposite reads;
continuation allowances smaller than one eighth preserve their signs. -/
@[clause "18.13" 7]
theorem result_18_13_7_L697 (hB : BrownianFiltration μ ℱ B)
    (C : Block → Fin N → ℝ) (eta tau delivery : Block → ℝ)
    (sigma : Block → Fin N → J → ℝ) (he : ∀ i, 0 ≤ eta i) (ht : ∀ i, 0 < tau i)
    (H : ℝ≥0) (v : Block × Fin N → Ω → ℝ)
    (known : ∀ p, Measurable[ℱ 0] (v p)) (square : ∀ p, MemLp (v p) 2 μ) :
    (∀ (w : Block → Fin N → ℝ),
      (∀ i, (∑ c, C i c ^ 2) ≠ 0) → ∀ (i : Block) (c : Fin N) (t : ℝ),
      HasDerivAt (fun s ↦ heldValueMap (C i) (eta i) (tau i) (delivery i) s (w i) c)
        (C i c*eta i*(delivery i-(∑ k, C i k*
          heldValueMap (C i) (eta i) (tau i) (delivery i) t (w i) k)/tau i)) t) ∧
    (∀ ell w : Block → Fin N → ℝ,
      (∑ i, ∑ c, ell i c*heldValueMap (C i) (eta i) (tau i) (delivery i) H (w i) c) =
        (∑ p : Block × Fin N, blockEntering C ell eta tau H p*w p.1 p.2)+
          blockDelivery C ell eta tau delivery H) ∧
    exposureIntegral H 0 = H ∧
    (∀ c eta tau : ℝ, 0 < c → 0 < eta → 0 < tau →
      let gamma := eta*c^2/tau
      let h := Real.log 2/gamma
      0 < h ∧ (∑ i, exposureA c i ^ 2) = c^2 ∧ (∑ i, exposureB c i ^ 2) = c^2 ∧
      (∀ w, heldValueMap (exposureA c) eta tau 0 h w = allocationA w) ∧
      (∀ w, heldValueMap (exposureB c) eta tau 0 h w = allocationB w)) ∧
    ((allocationB (allocationA ![1,0])) 0+2*(allocationB (allocationA ![1,0])) 1 = 1/8 ∧
      (allocationA (allocationB ![1,0])) 0+2*(allocationA (allocationB ![1,0])) 1 = -1/8 ∧
      ∀ (actualAB actualBA errorAB errorBA : ℝ), errorAB < 1/8 → errorBA < 1/8 →
        |actualAB-1/8| ≤ errorAB → |actualBA+1/8| ≤ errorBA → 0 < actualAB ∧ actualBA < 0) ∧
    ∀ ell q : Block → Fin N → ℝ,
    let X := blockRead hB C ell eta tau delivery sigma he ht H v
    let Y := blockRead hB C q eta tau delivery sigma he ht H v
    let m := blockDelivery C ell eta tau delivery H+enteringMean (μ := μ) C ell eta tau H v
    let V := enteringCovariance (μ := μ) C ell ell eta tau H v+
      allocationEnergy (blockModeRate (blockRate C eta tau)) H (blockModeLoading C ell sigma)
    (∫ ω, X ω ∂μ) = m ∧
    cov[X,Y; μ] = enteringCovariance (μ := μ) C ell q eta tau H v+
      allocationCross (blockModeRate (blockRate C eta tau)) H
        (blockModeLoading C ell sigma) (blockModeLoading C q sigma) ∧
    Var[X; μ] = V ∧
    (HasGaussianLaw (enteringRead C ell eta tau H v) μ →
      HasGaussianLaw X μ ∧
      (0 < V → μ.real {ω | 0 < X ω} = A617Market.normalCDF (m/Real.sqrt V)) ∧
      (V = 0 → μ.real {ω | 0 < X ω} = if 0 < m then 1 else 0)) := by
  refine ⟨?_, (fun ell w ↦ block_held_affine C ell w eta tau delivery H), by simp [exposureIntegral],
    fun _ _ _ hc he ht ↦ held_exposure_maps hc he ht, allocation_order_reversal, ?_⟩
  · intro w hC i c t
    exact block_mean_equation C w eta tau delivery hC (fun i ↦ (ht i).ne') i c t
  · exact held_allocation_moments hB C eta tau delivery sigma he ht H v known square

end
end MindFormal.A695GamesRoles

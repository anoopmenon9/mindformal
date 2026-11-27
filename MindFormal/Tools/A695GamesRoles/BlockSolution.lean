import MindFormal.Tools.A695GamesRoles.AllocationCross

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

omit [Fintype Block] in
theorem blockModeRate_nonnegative (C : Block → Fin N → ℝ)
    (eta tau : Block → ℝ) (he : ∀ i, 0 ≤ eta i) (ht : ∀ i, 0 < tau i)
    (p : Block × Bool) : 0 ≤ blockModeRate (blockRate C eta tau) p := by
  unfold blockModeRate blockRate
  split_ifs
  · exact div_nonneg (mul_nonneg (he _) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
      (ht _).le
  · exact le_rfl

def enteringRead (C ell : Block → Fin N → ℝ) (eta tau : Block → ℝ)
    (H : ℝ≥0) (v : Block × Fin N → Ω → ℝ) (ω : Ω) : ℝ :=
  ∑ p, blockEntering C ell eta tau H p*v p ω

def blockRead (hB : BrownianFiltration μ ℱ B) (C ell : Block → Fin N → ℝ)
    (eta tau delivery : Block → ℝ) (sigma : Block → Fin N → J → ℝ)
    (he : ∀ i, 0 ≤ eta i) (ht : ∀ i, 0 < tau i) (H : ℝ≥0)
    (v : Block × Fin N → Ω → ℝ) (ω : Ω) : ℝ :=
  blockDelivery C ell eta tau delivery H + enteringRead C ell eta tau H v ω +
    itoVec hB H (fun j ↦ deterministicLp H
      (allocationRow (blockModeRate (blockRate C eta tau))
        (blockModeRate_nonnegative C eta tau he ht) H (blockModeLoading C ell sigma) j)) ω

def enteringMean (C ell : Block → Fin N → ℝ) (eta tau : Block → ℝ)
    (H : ℝ≥0) (v : Block × Fin N → Ω → ℝ) : ℝ :=
  ∑ p, blockEntering C ell eta tau H p*(∫ ω, v p ω ∂μ)

def enteringCovariance (C ell q : Block → Fin N → ℝ) (eta tau : Block → ℝ)
    (H : ℝ≥0) (v : Block × Fin N → Ω → ℝ) : ℝ :=
  ∑ p, ∑ k, blockEntering C ell eta tau H p * cov[v p,v k; μ] *
    blockEntering C q eta tau H k

omit [IsProbabilityMeasure μ] in
theorem enteringRead_square (C ell : Block → Fin N → ℝ) (eta tau : Block → ℝ)
    (H : ℝ≥0) (v : Block × Fin N → Ω → ℝ) (square : ∀ p, MemLp (v p) 2 μ) :
    MemLp (enteringRead C ell eta tau H v) 2 μ :=
  memLp_finsetSum _ (fun p _ ↦ (square p).const_mul _)

theorem enteringRead_known (C ell : Block → Fin N → ℝ) (eta tau : Block → ℝ)
    (H : ℝ≥0) (v : Block × Fin N → Ω → ℝ) (known : ∀ p, Measurable[ℱ 0] (v p)) :
    Measurable[ℱ 0] (enteringRead C ell eta tau H v) :=
  Finset.measurable_sum _ (fun p _ ↦ (known p).const_mul _)

omit [Fintype Block] in
/-- The mean flow solves the held linear III equation, separately at
every block's value rate and horizon. -/
theorem block_mean_equation (C v : Block → Fin N → ℝ) (eta tau delivery : Block → ℝ)
    (hC : ∀ i, (∑ c, C i c ^ 2) ≠ 0) (ht : ∀ i, tau i ≠ 0) (i : Block) (c : Fin N)
    (t : ℝ) : HasDerivAt (fun s ↦ heldValueMap (C i) (eta i) (tau i) (delivery i) s (v i) c)
      (C i c*eta i*(delivery i-(∑ k, C i k*
        heldValueMap (C i) (eta i) (tau i) (delivery i) t (v i) k)/tau i)) t :=
  A617Transaction.heldValue_derivative (C i) (v i) (eta i) (tau i) (delivery i) t (hC i) (ht i) c

/-- PM3.5 in all linear projections, including cross-block covariance.
The entering bank may be selected by earlier trades and need not be
Gaussian. Only the final conditional sign branch uses a Gaussian law. -/
theorem held_allocation_moments (hB : BrownianFiltration μ ℱ B)
    (C : Block → Fin N → ℝ) (eta tau delivery : Block → ℝ)
    (sigma : Block → Fin N → J → ℝ) (he : ∀ i, 0 ≤ eta i) (ht : ∀ i, 0 < tau i)
    (H : ℝ≥0) (v : Block × Fin N → Ω → ℝ)
    (known : ∀ p, Measurable[ℱ 0] (v p)) (square : ∀ p, MemLp (v p) 2 μ) :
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
  intro ell q X Y m V
  have sk := enteringRead_square C ell eta tau H v square
  have sq := enteringRead_square C q eta tau H v square
  have kk := enteringRead_known C ell eta tau H v known
  have kq := enteringRead_known C q eta tau H v known
  have hm : (∫ ω, enteringRead C ell eta tau H v ω ∂μ) =
      enteringMean (μ := μ) C ell eta tau H v := by
    unfold enteringRead enteringMean
    rw [integral_finsetSum _ (fun p _ ↦ (square p).integrable (by norm_num) |>.const_mul _)]
    simp only [integral_const_mul]
  have hv : Var[enteringRead C ell eta tau H v; μ] =
      enteringCovariance (μ := μ) C ell ell eta tau H v :=
    entering_covariance v square _
  have ha := allocation_moments hB H (blockModeRate (blockRate C eta tau))
    (blockModeRate_nonnegative C eta tau he ht) (blockModeLoading C ell sigma)
    (enteringRead C ell eta tau H v) kk sk (blockDelivery C ell eta tau delivery H)
  dsimp only at ha
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa only [X, blockRead, m, hm] using ha.2.1
  · have hc := affine_cross_covariance hB H (blockModeRate (blockRate C eta tau))
      (blockModeRate_nonnegative C eta tau he ht) (blockModeLoading C ell sigma)
      (blockModeLoading C q sigma) (enteringRead C ell eta tau H v)
      (enteringRead C q eta tau H v) kk kq sk sq
      (blockDelivery C ell eta tau delivery H) (blockDelivery C q eta tau delivery H)
    dsimp only at hc
    change cov[X,Y; μ] = _ at hc
    have hz := entering_cross_covariance v square (blockEntering C ell eta tau H)
      (blockEntering C q eta tau H)
    change cov[enteringRead C ell eta tau H v, enteringRead C q eta tau H v; μ] =
      enteringCovariance (μ := μ) C ell q eta tau H v at hz
    exact hc.trans (congrArg (·+_) hz)
  · have hx : Var[X; μ] = Var[enteringRead C ell eta tau H v; μ]+
        allocationEnergy (blockModeRate (blockRate C eta tau)) H (blockModeLoading C ell sigma) :=
      ha.2.2.1
    exact hx.trans (congrArg (·+_) hv)
  · intro hg
    refine ⟨(ha.2.2.2 hg).1.hasGaussianLaw, ?_⟩
    simpa only [X, blockRead, V, m, hm, hv] using (ha.2.2.2 hg).2

end
end MindFormal.A695GamesRoles

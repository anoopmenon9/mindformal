import MindFormal.Tools.A699Shared.HorizonRows
import MindFormal.Tools.A699Shared.FloorStieltjesValue
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A699Shared
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter GroupsWorld ItoFiltration
open scoped NNReal ENNReal Topology
open MathFin.ItoIntegralL2 (timeMeasure)

variable {Ω J : Type*} [mΩ : MeasurableSpace Ω] [Countable J]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ}

set_option maxHeartbeats 800000 in
-- Horizon restriction transports dependent predictable rows and their Itô test proofs.
/-- The scalar Itô identity at any smaller time uses the SAME original
derivative-weighted row on the full horizon. Continuous path versions and
the actual finite-variation decomposition suffice; no enlarged filtration
or independently chosen comparison integral is used. -/
theorem scalar_original_ito_at (hB : BrownianFiltration μ ℱ B) (T : ℝ≥0)
    (r : OriginalRow ℱ μ T J) (c : Ω → ℝ) (A X : ℝ≥0 → Ω → ℝ)
    (hX : ∀ᵐ ω ∂μ, ∀ s, X s ω = c ω + A s ω + rowCont hB T r s ω)
    (hc : Measurable c) (hA : ∀ s, Measurable (A s))
    (hAc : ∀ᵐ ω ∂μ, ContinuousOn (fun s ↦ A s ω) (Icc 0 T))
    (hAv : ∀ᵐ ω ∂μ, BoundedVariationOn (fun s ↦ A s ω) (Icc 0 T))
    (hp : IsStronglyPredictable ℱ X) (hXc : ∀ ω, Continuous fun s ↦ X s ω)
    {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) {C : ℝ}
    (hC : ∀ s ω, |deriv f (X s ω)| ≤ C) {S : ℝ≥0} (hST : S ≤ T) :
    ∀ᵐ ω ∂μ, f (X S ω) - f (X 0 ω) =
      StieltjesParts.localIntegral S (fun s ↦ A s ω) (fun s ↦ deriv f (X s ω)) +
        rowCont hB T (scalarItoRow T r hp hf hC) S ω +
          (1 / 2 : ℝ) * ∫ s in Ioc 0 S,
            deriv (deriv f) (X s ω) * rowEnergyDensity r (s, ω) ∂timeMeasure := by
  let Y : ℝ≥0 → Ω → ℝ := fun s ω ↦ X (min s S) ω
  let D : ℝ≥0 → Ω → ℝ := fun s ω ↦ A (min s S) ω
  have hYc (ω : Ω) : Continuous fun s ↦ Y s ω :=
    (hXc ω).comp (continuous_id.min continuous_const)
  have hYa : StronglyAdapted ℱ Y := fun s ↦
    (hp.stronglyAdapted (min s S)).mono (ℱ.mono (min_le_left s S))
  have hYp : IsStronglyPredictable ℱ Y :=
    hYa.isStronglyPredictable_of_leftContinuous (fun ω _ ↦ (hYc ω).continuousWithinAt)
  have hCY : ∀ s ω, |deriv f (Y s ω)| ≤ C := fun s ω ↦ hC (min s S) ω
  have hD : ∀ᵐ ω ∂μ, ∀ s, Y s ω = c ω + D s ω +
      rowCont hB S (horizonRow hST r) s ω := by
    filter_upwards [hX, rowCont_horizon hB hST r] with ω hx hr s
    rw [hr s]
    exact hx (min s S)
  have hDeq (ω : Ω) : EqOn (fun s ↦ D s ω) (fun s ↦ A s ω) (Icc 0 S) :=
    fun s hs ↦ congrArg (fun t ↦ A t ω) (min_eq_left hs.2)
  have hDc : ∀ᵐ ω ∂μ, ContinuousOn (fun s ↦ D s ω) (Icc 0 S) := by
    filter_upwards [hAc] with ω hω
    exact (hω.mono (Icc_subset_Icc_right hST)).congr (hDeq ω)
  have hDv : ∀ᵐ ω ∂μ, BoundedVariationOn (fun s ↦ D s ω) (Icc 0 S) := by
    filter_upwards [hAv] with ω hω
    unfold BoundedVariationOn
    rw [eVariationOn.congr (fun s hs ↦ hDeq ω hs)]
    exact hω.mono (Icc_subset_Icc_right hST)
  have hi := scalar_original_ito hB S (horizonRow hST r) c D Y hD hc
    (fun s ↦ hA (min s S)) hDc hDv hYp (Eventually.of_forall hYc) hf hCY
  have hrow : scalarItoRow S (horizonRow hST r) hYp hf hCY =
      horizonRow hST (scalarItoRow T r hp hf hC) := by
    apply horizon_rowWeight_eq
    intro s hs ω
    change deriv f (X (min s S) ω) = deriv f (X s ω)
    rw [min_eq_left hs]
  rw [hrow] at hi
  filter_upwards [hi, rowCont_horizon_at hB hST (scalarItoRow T r hp hf hC) S,
    horizon_rowEnergy_sections hST r, hAc, hAv] with ω hi hr hE hac hav
  have hacS := hac.mono (Icc_subset_Icc_right hST)
  have havS := hav.mono (Icc_subset_Icc_right hST)
  have hg : ContinuousOn (fun s ↦ deriv f (X s ω)) (Icc 0 S) :=
    ((hf.continuous_deriv (by norm_num)).comp (hXc ω)).continuousOn
  have hgy : ContinuousOn (fun s ↦ deriv f (Y s ω)) (Icc 0 S) :=
    ((hf.continuous_deriv (by norm_num)).comp (hYc ω)).continuousOn
  have hst : StieltjesParts.localIntegral S (fun s ↦ D s ω)
      (fun s ↦ deriv f (Y s ω)) =
        StieltjesParts.localIntegral S (fun s ↦ A s ω) (fun s ↦ deriv f (X s ω)) := by
    rw [StieltjesParts.localIntegral_congr S _ (hDeq ω)]
    apply stieltjes_integrand_congr S _ _ _ havS hacS hgy hg
    intro s hs
    change deriv f (X (min s S) ω) = deriv f (X s ω)
    rw [min_eq_left hs.2]
  have he : (∫ s in Ioc 0 S, deriv (deriv f) (Y s ω) *
      rowEnergyDensity (horizonRow hST r) (s, ω) ∂timeMeasure) =
      ∫ s in Ioc 0 S, deriv (deriv f) (X s ω) * rowEnergyDensity r (s, ω) ∂timeMeasure := by
    apply integral_congr_ae
    filter_upwards [hE, ae_restrict_mem measurableSet_Ioc] with s hes hs
    change deriv (deriv f) (X (min s S) ω) * _ = _
    rw [min_eq_left hs.2, hes]
  rw [hst, he, hr] at hi
  simpa only [Y, min_self, min_eq_left (show (0 : ℝ≥0) ≤ S from bot_le)] using hi

end
end MindFormal.A699Shared

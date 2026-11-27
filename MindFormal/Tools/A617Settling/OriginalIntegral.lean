import MindFormal.Tools.ScalarExit.PrefixRiemann
import MindFormal.Tools.ItoPartsWithin
import MindFormal.Tools.ItoBounds
set_option linter.style.header false

/-! Constant original-source rows as predictable integrals. These
identities keep the original source and common filtration, so a later
bounded adapted multiplier can be applied without replacing the noise. -/
namespace MindFormal.A617Settling
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal
open ItoFiltration

variable {Ω J : Type*} [mΩ : MeasurableSpace Ω] [Fintype J] [DecidableEq J]
  {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 mΩ} {B : J → ℝ≥0 → Ω → ℝ}

def originalRow (T : ℝ≥0) (j : J) (σ : ℝ) (k : J) : Lp ℝ 2 (predMeasure ℱ μ T) :=
  if k = j then σ • ScalarExit.unitClass T else 0

theorem original_integral (hB : BrownianFiltration μ ℱ B) (T t : ℝ≥0) (ht : t ≤ T)
    (j : J) (σ : ℝ) :
    itoVecCont B T (originalRow (μ := μ) (ℱ := ℱ) T j σ) t =ᵐ[μ]
      fun ω ↦ σ * (B j t ω - B j 0 ω) := by
  have hsum : (∑ k, itoAt hB k T t (originalRow (μ := μ) (ℱ := ℱ) T j σ k)) =
      σ • itoAt hB j T t (ScalarExit.unitClass T) := by
    simp [originalRow, apply_ite]
  filter_upwards [(itoVecCont_spec hB T (originalRow (μ := μ) (ℱ := ℱ) T j σ)).2.2.2 t,
    Lp.coeFn_fun_finsetSum Finset.univ (fun k ↦
      itoAt hB k T t (originalRow (μ := μ) (ℱ := ℱ) T j σ k)),
    Lp.coeFn_smul σ (itoAt hB j T t (ScalarExit.unitClass T)),
    ScalarExit.unitClass_integral hB j T t ht] with ω hv hsumω hsmul hunit
  rw [min_eq_left ht] at hv
  rw [hv, ← hsumω, hsum, hsmul, Pi.smul_apply, smul_eq_mul, hunit]

theorem original_integral_all (hB : BrownianFiltration μ ℱ B) (T : ℝ≥0)
    (j : J) (σ : ℝ) :
    ∀ᵐ ω ∂μ, ∀ t ≤ T,
      itoVecCont B T (originalRow (μ := μ) (ℱ := ℱ) T j σ) t ω = σ * (B j t ω - B j 0 ω) := by
  have hM : ∀ᵐ ω ∂μ, Continuous (fun t ↦
      itoVecCont B T (originalRow (μ := μ) (ℱ := ℱ) T j σ) (min t T) ω) :=
    ((itoVecCont_spec hB T _).1).mono fun _ h ↦ h.comp (continuous_id.min continuous_const)
  have hY : ∀ᵐ ω ∂μ, Continuous (fun t : ℝ≥0 ↦ σ * (B j (min t T) ω - B j 0 ω)) := by
    filter_upwards [(hB.brownian j).cont] with ω hω
    exact continuous_const.mul ((hω.comp (continuous_id.min continuous_const)).sub continuous_const)
  filter_upwards [ae_forall_eq_of_continuous hM hY (fun t ↦
    original_integral hB T (min t T) (min_le_right _ _) j σ)] with ω hω t ht
  simpa only [min_eq_left ht] using hω t

theorem original_weighted_parts (hB : BrownianFiltration μ ℱ B) (T : ℝ≥0)
    (j : J) (σ : ℝ) (w v : ℝ → Ω → ℝ)
    (hw : IsStronglyPredictable ℱ (fun t : ℝ≥0 ↦ w t)) {C : ℝ}
    (hC : ∀ t ∈ Icc 0 T, ∀ ω, |w t ω| ≤ C)
    (hv : ∀ᵐ ω ∂μ, ContinuousOn (fun t ↦ v t ω) (Icc 0 (T : ℝ)))
    (hd : ∀ᵐ ω ∂μ, ∀ x ∈ Icc 0 (T : ℝ),
      HasDerivWithinAt (fun t ↦ w t ω) (v x ω) (Ici 0) x) :
    ∀ᵐ ω ∂μ, ∀ t ≤ T,
      itoVecCont B T (fun k ↦ mulWeightOn T (fun s ↦ w s) hw hC
        (originalRow (μ := μ) (ℱ := ℱ) T j σ k)) t ω =
      w t ω * (σ * (B j t ω - B j 0 ω)) -
        ∫ s in (0 : ℝ)..(t : ℝ), (σ * (B j s.toNNReal ω - B j 0 ω)) * v s ω := by
  filter_upwards [original_integral_all hB T j σ,
    itoVecCont_mulWeightOn_parts_within_all hB T w v hw hC hv hd
      (originalRow (μ := μ) (ℱ := ℱ) T j σ)]
    with ω hi hp t ht
  rw [hp t ht, hi t ht]
  congr 1
  apply intervalIntegral.integral_congr
  intro s hs
  rw [uIcc_of_le t.coe_nonneg] at hs
  dsimp only
  rw [hi s.toNNReal ((Real.toNNReal_le_iff_le_coe.mpr hs.2).trans ht)]

end
end MindFormal.A617Settling

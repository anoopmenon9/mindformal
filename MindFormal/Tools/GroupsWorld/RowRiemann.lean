import MindFormal.Tools.GroupsWorld.RowMultiplication
set_option linter.style.header false

/-! Left stochastic sums converge to the derivative-weighted original
countable-source integral. All weights use the common past. -/

namespace MindFormal.GroupsWorld
noncomputable section
open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Topology
open ItoFiltration MathFin.QuadraticVariationL2 MathFin.ItoIntegralBrownian

variable {Ω J : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
  {ℱ : Filtration ℝ≥0 mΩ}

theorem mapRow_finsetSum (T : ℝ≥0) {K : Type*} (S : Finset K)
    (L : K → Lp ℝ 2 (predMeasure ℱ μ T) →L[ℝ] Lp ℝ 2 (predMeasure ℱ μ T))
    (f : OriginalRow ℱ μ T J) :
    mapRow T (∑ i ∈ S, L i) f = ∑ i ∈ S, mapRow T (L i) f := by
  apply Subtype.ext
  funext j
  simp only [mapRow_apply, lp.coeFn_sum, Finset.sum_apply, sum_apply]

theorem rowStep_eq_sum (T : ℝ≥0) (w : ℝ≥0 → Ω → ℝ) (hw : StronglyAdapted ℱ w)
    {C : ℝ} (hC : ∀ t ω, |w t ω| ≤ C) (f : OriginalRow ℱ μ T J) (n : ℕ) :
    rowStep T w hw hC f n = ∑ k ∈ Finset.range n,
      rowBand T (unifPart_mono T n (Nat.le_succ k))
        (w (unifPart T n k)) (hw _).measurable (hC _) f := by
  exact mapRow_finsetSum T (Finset.range n) _ f

def rowRiemannSum (X w : ℝ≥0 → Ω → ℝ) (T : ℝ≥0) (n : ℕ) (ω : Ω) : ℝ :=
  ∑ k ∈ Finset.range n, w (unifPart T n k) ω *
    (X (unifPart T n (k + 1)) ω - X (unifPart T n k) ω)

variable [IsProbabilityMeasure μ] {B : J → ℝ≥0 → Ω → ℝ}

theorem rowIntegral_step (hB : BrownianFiltration μ ℱ B)
    (T : ℝ≥0) (w : ℝ≥0 → Ω → ℝ) (hw : StronglyAdapted ℱ w)
    {C : ℝ} (hC : ∀ t ω, |w t ω| ≤ C) (f : OriginalRow ℱ μ T J) (n : ℕ) :
    ⇑(rowIntegral hB T (rowStep T w hw hC f n)) =ᵐ[μ]
      rowRiemannSum (rowCont hB T f) w T n := by
  rw [rowStep_eq_sum, map_sum]
  refine (Lp.coeFn_fun_finsetSum _ _).trans ?_
  have hterms := (Finset.range n).eventually_all.mpr fun k hk ↦
    rowIntegral_band_ae hB (unifPart_mono T n (Nat.le_succ k))
      (unifPart_le_T (Finset.mem_range.mp hk))
      (w (unifPart T n k)) (hw _).measurable (hC _) f
  filter_upwards [hterms] with ω hω
  exact Finset.sum_congr rfl hω

theorem rowRiemannSum_tendsto (hB : BrownianFiltration μ ℱ B)
    (T : ℝ≥0) (w : ℝ≥0 → Ω → ℝ) (hw : IsStronglyPredictable ℱ w)
    {C : ℝ} (hC : ∀ t ω, |w t ω| ≤ C)
    (hc : ∀ᵐ ω ∂μ, ContinuousOn (fun t ↦ w t ω) (Set.Icc 0 T))
    (f : OriginalRow ℱ μ T J) :
    TendstoInMeasure μ (rowRiemannSum (rowCont hB T f) w T) atTop
      (rowCont hB T (rowWeight T w hw hC f) T) := by
  have hLp := ((rowIntegral hB T).continuous.tendsto _).comp
    (rowStep_tendsto T w hw hC hc f)
  have h := tendstoInMeasure_of_tendsto_eLpNorm (by norm_num : (2 : ℝ≥0∞) ≠ 0)
    ((Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).mp hLp)
  exact h.congr (fun n ↦ rowIntegral_step hB T w hw.stronglyAdapted hC f n)
    (rowCont_terminal hB T (rowWeight T w hw hC f)).symm

end
end MindFormal.GroupsWorld

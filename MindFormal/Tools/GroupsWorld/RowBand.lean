import MindFormal.Tools.GroupsWorld.RowOperator
set_option linter.style.header false

/-! Conditional increment energy for countably many original sources.
Every test is measurable in the original common entering information. -/

namespace MindFormal.GroupsWorld
noncomputable section
open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal InnerProductSpace Topology
open ItoFiltration

variable {Ω J : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ}

def rowBand (T : ℝ≥0) {a b : ℝ≥0} (hab : a ≤ b) (Z : Ω → ℝ)
    (hZ : Measurable[ℱ a] Z) {C : ℝ} (hC : ∀ ω, |Z ω| ≤ C)
    (f : OriginalRow ℱ μ T J) : OriginalRow ℱ μ T J :=
  mapRow T (mulBand T hab Z hZ hC) f

theorem rowIntegral_band (hB : BrownianFiltration μ ℱ B)
    {T a b : ℝ≥0} (hab : a ≤ b) (hbT : b ≤ T) (Z : Ω → ℝ)
    (hZ : Measurable[ℱ a] Z) {C : ℝ} (hC : ∀ ω, |Z ω| ≤ C)
    (f : OriginalRow ℱ μ T J) :
    rowIntegral hB T (rowBand T hab Z hZ hC f) =
      boundedMulCLM Z (hZ.mono (ℱ.le a) le_rfl).aestronglyMeasurable C
        (Eventually.of_forall fun ω ↦ (Real.norm_eq_abs _).trans_le (hC ω))
        (rowSlice hB T b f - rowSlice hB T a f) := by
  let L : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ :=
    boundedMulCLM Z (hZ.mono (ℱ.le a) le_rfl).aestronglyMeasurable C
    (Eventually.of_forall fun ω ↦ (Real.norm_eq_abs _).trans_le (hC ω))
  have haT := hab.trans hbT
  have hL := (L.continuous.tendsto _).comp
    ((rowSlice_finiteSums hB T b f).sub (rowSlice_finiteSums hB T a f))
  have heq : (fun s : Finset J ↦ ∑ j ∈ s,
      ito hB j T (rowBand T hab Z hZ hC f j)) =
      fun s : Finset J ↦ L ((∑ j ∈ s, itoAt hB j T (min b T) (f j)) -
        ∑ j ∈ s, itoAt hB j T (min a T) (f j)) := by
    funext s
    simp only [rowBand, mapRow_apply, ito, itoAt_mulBand,
      min_eq_right hbT, min_eq_right haT, min_eq_left hbT, min_eq_left haT,
      L, map_sub, map_sum, Finset.sum_sub_distrib]
  have hrow := rowIntegral_finiteSums hB T (rowBand T hab Z hZ hC f)
  rw [heq] at hrow
  exact tendsto_nhds_unique hrow hL

theorem rowIntegral_band_ae (hB : BrownianFiltration μ ℱ B)
    {T a b : ℝ≥0} (hab : a ≤ b) (hbT : b ≤ T) (Z : Ω → ℝ)
    (hZ : Measurable[ℱ a] Z) {C : ℝ} (hC : ∀ ω, |Z ω| ≤ C)
    (f : OriginalRow ℱ μ T J) :
    ⇑(rowIntegral hB T (rowBand T hab Z hZ hC f)) =ᵐ[μ]
      fun ω ↦ Z ω * (rowCont hB T f b ω - rowCont hB T f a ω) := by
  rw [rowIntegral_band hB hab hbT Z hZ hC f]
  filter_upwards [coeFn_boundedMulCLM Z (hZ.mono (ℱ.le a) le_rfl).aestronglyMeasurable C
      (Eventually.of_forall fun ω ↦ (Real.norm_eq_abs _).trans_le (hC ω))
      (rowSlice hB T b f - rowSlice hB T a f),
    Lp.coeFn_sub (rowSlice hB T b f) (rowSlice hB T a f),
    rowCont_version hB T b f, rowCont_version hB T a f] with ω hmul hsub hb ha
  rw [hmul, hsub, Pi.sub_apply, ← hb, ← ha]

/-- The conditional variance identity is tested against every bounded
entering variable. It neither assumes independent rows nor changes ground. -/
theorem integral_test_row_increment_sq (hB : BrownianFiltration μ ℱ B)
    {T a b : ℝ≥0} (hab : a ≤ b) (hbT : b ≤ T) (Z : Ω → ℝ)
    (hZ : Measurable[ℱ a] Z) {C : ℝ} (hC : ∀ ω, |Z ω| ≤ C)
    (f : OriginalRow ℱ μ T J) :
    (∫ ω, Z ω ^ 2 * (rowCont hB T f b ω - rowCont hB T f a ω) ^ 2 ∂μ) =
      ∑' j, ‖mulBand T hab Z hZ hC (f j)‖ ^ 2 := by
  calc
    _ = ∫ ω, (rowIntegral hB T (rowBand T hab Z hZ hC f) ω) ^ 2 ∂μ := by
      apply integral_congr_ae
      filter_upwards [rowIntegral_band_ae hB hab hbT Z hZ hC f] with ω hω
      rw [hω, mul_pow]
    _ = ‖rowIntegral hB T (rowBand T hab Z hZ hC f)‖ ^ 2 := lp_integral_sq _
    _ = _ := rowIntegral_norm_sq hB T _

end
end MindFormal.GroupsWorld

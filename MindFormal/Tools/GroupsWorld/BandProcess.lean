import MindFormal.Tools.GroupsWorld.RowBand
set_option linter.style.header false
set_option maxSynthPendingDepth 5

/-! Original-row band multiplication at every time, including events
known at time zero. This identifies initial-state localization on the
same original noise rather than supplying a new process. -/

namespace MindFormal.GroupsWorld
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology
open ItoFiltration

variable {Ω J : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ}

theorem rowSlice_band (hB : BrownianFiltration μ ℱ B)
    (T t : ℝ≥0) {a b : ℝ≥0} (hab : a ≤ b) (Z : Ω → ℝ)
    (hZ : Measurable[ℱ a] Z) {C : ℝ} (hC : ∀ ω, |Z ω| ≤ C)
    (f : OriginalRow ℱ μ T J) :
    rowSlice hB T t (rowBand T hab Z hZ hC f) =
      boundedMulCLM Z (hZ.mono (ℱ.le a) le_rfl).aestronglyMeasurable C
        (Eventually.of_forall fun ω ↦ (Real.norm_eq_abs _).trans_le (hC ω))
        (rowSlice hB T (min t b) f - rowSlice hB T (min t a) f) := by
  let L : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ :=
    boundedMulCLM Z (hZ.mono (ℱ.le a) le_rfl).aestronglyMeasurable C
      (Eventually.of_forall fun ω ↦ (Real.norm_eq_abs _).trans_le (hC ω))
  have hleft := rowSlice_finiteSums hB T t (rowBand T hab Z hZ hC f)
  have hright := (L.continuous.tendsto _).comp
    ((rowSlice_finiteSums hB T (min t b) f).sub (rowSlice_finiteSums hB T (min t a) f))
  have hb : min (min t T) b = min (min t b) T := by ac_rfl
  have ha : min (min t T) a = min (min t a) T := by ac_rfl
  have heq : (fun S : Finset J ↦ ∑ j ∈ S,
      itoAt hB j T (min t T) (rowBand T hab Z hZ hC f j)) =
      fun S : Finset J ↦ L ((∑ j ∈ S, itoAt hB j T (min (min t b) T) (f j)) -
        ∑ j ∈ S, itoAt hB j T (min (min t a) T) (f j)) := by
    funext S
    simp only [rowBand, mapRow_apply, itoAt_mulBand, hb, ha, L, map_sub, map_sum,
      Finset.sum_sub_distrib]
  rw [heq] at hleft
  exact tendsto_nhds_unique hleft hright

theorem rowCont_band_at (hB : BrownianFiltration μ ℱ B)
    (T t : ℝ≥0) {a b : ℝ≥0} (hab : a ≤ b) (Z : Ω → ℝ)
    (hZ : Measurable[ℱ a] Z) {C : ℝ} (hC : ∀ ω, |Z ω| ≤ C)
    (f : OriginalRow ℱ μ T J) :
    rowCont hB T (rowBand T hab Z hZ hC f) t =ᵐ[μ]
      fun ω ↦ Z ω * (rowCont hB T f (min t b) ω - rowCont hB T f (min t a) ω) := by
  have hs := coeFn_boundedMulCLM Z (hZ.mono (ℱ.le a) le_rfl).aestronglyMeasurable C
    (Eventually.of_forall fun ω ↦ (Real.norm_eq_abs _).trans_le (hC ω))
    (rowSlice hB T (min t b) f - rowSlice hB T (min t a) f)
  filter_upwards [rowCont_version hB T t (rowBand T hab Z hZ hC f), hs,
    Lp.coeFn_sub (rowSlice hB T (min t b) f) (rowSlice hB T (min t a) f),
    rowCont_version hB T (min t b) f, rowCont_version hB T (min t a) f]
    with ω hv hsω hsub hb ha
  rw [hv, rowSlice_band hB T t hab Z hZ hC f, hsω, hsub, Pi.sub_apply, hb, ha]

theorem rowCont_band (hB : BrownianFiltration μ ℱ B)
    (T : ℝ≥0) {a b : ℝ≥0} (hab : a ≤ b) (Z : Ω → ℝ)
    (hZ : Measurable[ℱ a] Z) {C : ℝ} (hC : ∀ ω, |Z ω| ≤ C)
    (f : OriginalRow ℱ μ T J) :
    ∀ᵐ ω ∂μ, ∀ t, rowCont hB T (rowBand T hab Z hZ hC f) t ω =
      Z ω * (rowCont hB T f (min t b) ω - rowCont hB T f (min t a) ω) := by
  apply ae_forall_eq_of_continuous (rowCont_continuous hB T _) _
    (fun t ↦ rowCont_band_at hB T t hab Z hZ hC f)
  filter_upwards [rowCont_continuous hB T f] with ω hω
  exact ((hω.comp (continuous_id.min continuous_const)).sub
    (hω.comp (continuous_id.min continuous_const))).const_mul (Z ω)

def initialRow (T : ℝ≥0) (E : Set Ω) (hE : MeasurableSet[ℱ 0] E)
    (f : OriginalRow ℱ μ T J) : OriginalRow ℱ μ T J :=
  rowBand T (bot_le : (0 : ℝ≥0) ≤ T) (E.indicator fun _ ↦ (1 : ℝ))
    (measurable_const.indicator hE) (C := 1)
    (fun ω ↦ by by_cases hω : ω ∈ E <;> simp [hω]) f

theorem rowCont_initialRow (hB : BrownianFiltration μ ℱ B)
    (T : ℝ≥0) (E : Set Ω) (hE : MeasurableSet[ℱ 0] E)
    (f : OriginalRow ℱ μ T J) :
    ∀ᵐ ω ∂μ, ∀ t, rowCont hB T (initialRow T E hE f) t ω = E.indicator (rowCont hB T f t) ω := by
  have h := rowCont_band hB T (bot_le : (0 : ℝ≥0) ≤ T) (E.indicator fun _ ↦ (1 : ℝ))
    (measurable_const.indicator hE) (C := 1)
    (fun ω ↦ by by_cases hω : ω ∈ E <;> simp [hω]) f
  filter_upwards [h] with ω hω t
  rw [show rowCont hB T (initialRow T E hE f) t ω =
    (E.indicator fun _ ↦ (1 : ℝ)) ω *
      (rowCont hB T f (min t T) ω - rowCont hB T f (min t 0) ω) from hω t]
  rw [min_zero, rowCont_zero, sub_zero, congrFun (rowCont_min hB T f t) ω]
  by_cases hω : ω ∈ E <;> simp [hω]

end
end MindFormal.GroupsWorld

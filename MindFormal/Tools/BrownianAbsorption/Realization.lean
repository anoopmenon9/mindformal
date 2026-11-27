import MindFormal.Tools.BrownianAbsorption.Survival
set_option linter.style.header false

/-! The absorbing survival law on the original Brownian ground. A measurable
continuous modification is put on its own natural filtration, and the common
whole-path identification transfers the result back to the original sources. -/

namespace MindFormal.BrownianAbsorption
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- 02.20 / 03.19: a measurable scalar Brownian motion supplies the
joint Brownian-filtration contract on its natural filtration with one source.
Whole-future independence follows from Brownian past/future independence. -/
theorem scalarBrownianFiltration {X : ℝ≥0 → Ω → ℝ} (hX : IsBrownianReal X μ)
    (hm : ∀ t, Measurable (X t)) :
    BrownianFiltration μ (Filtration.natural X (fun t ↦ (hm t).stronglyMeasurable))
      (fun _ : Unit ↦ X) where
  brownian _ := hX
  adapted _ := Filtration.stronglyAdapted_natural _
  joint_independent := iIndepFun.of_subsingleton
  future_independent s := by
    rw [Filtration.natural_eq_comap]
    have hi := (IndepFun_iff_Indep _ _ _).mp (hX.toIsPreBrownianReal.indepFun_shift s).symm
    apply indep_of_indep_of_le_right hi
    change MeasurableSpace.comap
      ((fun (f : ℝ≥0 → ℝ) (p : Unit × ℝ≥0) ↦ f p.2) ∘
        (fun ω t ↦ X (s + t) ω - X s ω)) inferInstance ≤ _
    rw [← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono
      (show Measurable (fun (f : ℝ≥0 → ℝ) (p : Unit × ℝ≥0) ↦ f p.2) by
        exact measurable_pi_iff.mpr fun p ↦ measurable_pi_apply p.2).comap_le

/-- 02.20 / 03.19: on the original probability ground of any standard
Brownian motion, including merely almost-surely continuous realizations,
the strict whole-path tube has the exact absorbing-interval survival series.
The continuous modification and its Brownian filtration are constructed. -/
theorem brownian_measure_tube_eq_series {X : ℝ≥0 → Ω → ℝ}
    (hX : IsBrownianReal X μ) {H : ℝ≥0} (hH : 0 < H) {r : ℝ} (hr : 0 < r) :
    μ.real (tube X H r) = survivalSeries (ell (H : ℝ) r) := by
  let Y := hX.toIsPreBrownianReal.mk X
  have hY : IsBrownianReal Y μ := hX.toIsPreBrownianReal.isBrownianReal_mk
  have hm : ∀ t, Measurable (Y t) := hX.toIsPreBrownianReal.measurable_mk
  have hc : ∀ ω, Continuous (fun t ↦ Y t ω) := hX.toIsPreBrownianReal.continuous_mk
  have he : μ (tube X H r) = μ (tube Y H r) := measure_tube_eq hX hY H r
  change (μ (tube X H r)).toReal = _
  rw [he]
  exact measure_tube_eq_series (scalarBrownianFiltration hY hm) () hc hH hr

/-- 02.20 / 03.19: independent Brownian coordinates on their original
joint ground have rectangular whole-path survival probability q(H,r)^d.
No pathwise continuity is assumed, and the empty-coordinate branch is one. -/
theorem measure_rectangular_eq_series {J : Type*} [Fintype J]
    {B : J → ℝ≥0 → Ω → ℝ} (hB : ∀ j, IsBrownianReal (B j) μ)
    (hind : iIndepFun (fun j ω t ↦ B j t ω) μ)
    {H : ℝ≥0} (hH : 0 < H) {r : ℝ} (hr : 0 < r) :
    μ.real {ω | ∀ j, ω ∈ tube (B j) H r} =
      survivalSeries (ell (H : ℝ) r) ^ Fintype.card J := by
  calc
    _ = ∏ j, μ.real (tube (B j) H r) := by
      simp only [Measure.real, measure_rectangular hB hind H r, ENNReal.toReal_prod]
    _ = ∏ _ : J, survivalSeries (ell (H : ℝ) r) :=
      Finset.prod_congr rfl fun j _ ↦ brownian_measure_tube_eq_series (hB j) hH hr
    _ = _ := by simp

/-- 02.20 / 03.19: the exact two-term factor is positive and its d-th
power bounds the rectangular probability on the original independent ground.
This is an unshifted survival bound, with no native-event inclusion assumed. -/
theorem rectangular_lower_bound {J : Type*} [Fintype J]
    {B : J → ℝ≥0 → Ω → ℝ} (hB : ∀ j, IsBrownianReal (B j) μ)
    (hind : iIndepFun (fun j ω t ↦ B j t ω) μ)
    {H : ℝ≥0} (hH : 0 < H) {r : ℝ} (hr : 0 < r) :
    0 < lowerFactor (ell (H : ℝ) r) ^ Fintype.card J ∧
      lowerFactor (ell (H : ℝ) r) ^ Fintype.card J ≤
        μ.real {ω | ∀ j, ω ∈ tube (B j) H r} := by
  have ha := ell_pos (show (0 : ℝ) < H by exact_mod_cast hH) hr
  rw [measure_rectangular_eq_series hB hind hH hr]
  refine ⟨pow_pos (lowerFactor_pos ha) _, ?_⟩
  exact pow_le_pow_left₀ (lowerFactor_pos ha).le (lowerFactor_le_series ha) _

end
end MindFormal.BrownianAbsorption

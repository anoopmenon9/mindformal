import MindFormal.Tools.BrownianOccupation.Windows
import MindFormal.Tools.BrownianOccupation.GaussianBounds
import MindFormal.Tools.BrownianReflectionPrinciple
set_option linter.style.header false

/-! Reflection and the fresh-increment law bound the probability of a
Brownian zero in a fixed recent window. The countable grid is used only
to make the full-path conditioning event measurable. -/

namespace MindFormal.BrownianOccupation
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal

/-- A cylinder-measurable zero test which agrees with the actual zero
search on continuous paths. No measurability of the subset of continuous
paths inside the full product path space is claimed. -/
def gridZero (f : ℝ≥0 → ℝ) (θ : ℝ≥0) : Prop :=
  ∀ k : ℕ, ∃ q : ℚ, -(1 / ((k : ℝ) + 1)) < -|f (rationalGridTime θ q)|

theorem gridZero_iff {f : ℝ≥0 → ℝ} (hf : Continuous f) (θ : ℝ≥0) :
    gridZero f θ ↔ ∃ u ≤ θ, f u = 0 := by
  have h := exists_native_iff_grid hf.abs.neg ((0 : ℝ≥0) : WithTop ℝ≥0) θ
  simpa only [gridZero, WithTop.coe_le_coe, zero_le, true_and,
    Pi.neg_apply, neg_nonneg, abs_nonpos_iff] using h.symm

theorem measurableSet_gridZero (θ : ℝ≥0) :
    MeasurableSet {p : ℝ × (ℝ≥0 → ℝ) | gridZero (fun u ↦ p.1 + p.2 u) θ} := by
  simp only [gridZero, ofPred_forall, ofPred_exists]
  exact MeasurableSet.iInter fun k ↦ MeasurableSet.iUnion fun q ↦
    measurableSet_lt measurable_const (by fun_prop)

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- For Brownian increments started at zero, reflection bounds the
chance of reaching the level opposite an entering value `x` by the
exponential square of `x`. This covers `x=0` as well. -/
theorem shifted_zero_probability_le_exp {D : ℝ≥0 → Ω → ℝ} (hD : IsBrownianReal D μ)
    (x : ℝ) {θ : ℝ≥0} (hθ : 0 < θ) :
    μ.real {ω | ∃ u ≤ θ, x + D u ω = 0} ≤ Real.exp (-x ^ 2 / (2 * θ)) := by
  let : IsProbabilityMeasure μ := hD.isGaussianProcess.isProbabilityMeasure
  by_cases hx : 0 ≤ x
  · have hsub : {ω | ∃ u ≤ θ, x + D u ω = 0} ⊆ {ω | ∃ u ≤ θ, x ≤ -D u ω} := by
      rintro ω ⟨u, hu, hz⟩
      exact ⟨u, hu, by linarith⟩
    calc
      _ ≤ μ.real {ω | ∃ u ≤ θ, x ≤ -D u ω} := measureReal_mono hsub (measure_ne_top _ _)
      _ = 2 * (gaussianReal 0 θ).real (Ici x) :=
        BrownianFiltration.reflection_principle hD.neg hx hθ.ne'
      _ ≤ _ := gaussian_upper_tail_le hθ hx
  · have hx' : 0 ≤ -x := by linarith
    have hsub : {ω | ∃ u ≤ θ, x + D u ω = 0} ⊆ {ω | ∃ u ≤ θ, -x ≤ D u ω} := by
      rintro ω ⟨u, hu, hz⟩
      exact ⟨u, hu, by linarith⟩
    calc
      _ ≤ μ.real {ω | ∃ u ≤ θ, -x ≤ D u ω} := measureReal_mono hsub (measure_ne_top _ _)
      _ = 2 * (gaussianReal 0 θ).real (Ici (-x)) :=
        BrownianFiltration.reflection_principle hD hx' hθ.ne'
      _ ≤ Real.exp (-(-x) ^ 2 / (2 * θ)) := gaussian_upper_tail_le hθ hx'
      _ = _ := by rw [neg_sq]

/-- The probability of a zero in `[s,s+θ]` is at most the square root
of `θ/(s+θ)`. The entering Gaussian and the entire future increment path
are independent by the proved Brownian weak Markov law. -/
theorem zero_after_probability_le {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B μ)
    (hm : ∀ t, Measurable (B t)) (hc : ∀ ω, Continuous (fun t ↦ B t ω))
    (s : ℝ≥0) {θ : ℝ≥0} (hθ : 0 < θ) :
    μ.real {ω | ∃ u ≤ θ, B (s + u) ω = 0} ≤ Real.sqrt ((θ : ℝ) / (s + θ)) := by
  let : IsProbabilityMeasure μ := hB.isGaussianProcess.isProbabilityMeasure
  let D : ℝ≥0 → Ω → ℝ := fun u ω ↦ B (s + u) ω - B s ω
  let P : Ω → (ℝ≥0 → ℝ) := fun ω u ↦ D u ω
  let S : Set (ℝ × (ℝ≥0 → ℝ)) := {p | gridZero (fun u ↦ p.1 + p.2 u) θ}
  have hS : MeasurableSet S := measurableSet_gridZero θ
  have hmP : Measurable P := Measurable.of_eval fun u ↦ (hm _).sub (hm _)
  have hcD (ω) : Continuous (fun u ↦ D u ω) := by dsimp [D]; fun_prop
  have hi : IndepFun (B s) P μ := by
    exact ((hB.indepFun_shift s).comp measurable_id
      (measurable_pi_apply ⟨s, show s ≤ s from le_rfl⟩)).symm
  have hlaw := hi.map_prod_eq_prod_map_map (hm s).aemeasurable hmP.aemeasurable
  rw [(hB.hasLaw_eval s).map_eq] at hlaw
  have hevent : μ {ω | ∃ u ≤ θ, B (s + u) ω = 0} =
      ((gaussianReal 0 s).prod (μ.map P)) S := by
    rw [← hlaw, Measure.map_apply ((hm s).prodMk hmP) hS]
    congr 1
    ext ω
    change (∃ u ≤ θ, B (s + u) ω = 0) ↔ gridZero (fun u ↦ B s ω + D u ω) θ
    rw [gridZero_iff ((hcD ω).const_add _)]
    simp only [D, ← add_sub_assoc, add_sub_cancel_left]
  have hkernel (x : ℝ) : μ.map P (Prod.mk x ⁻¹' S) =
      μ {ω | ∃ u ≤ θ, x + D u ω = 0} := by
    rw [Measure.map_apply hmP (hS.preimage measurable_prodMk_left)]
    congr 1
    ext ω
    exact gridZero_iff ((hcD ω).const_add x) θ
  have hbound : μ {ω | ∃ u ≤ θ, B (s + u) ω = 0} ≤
      ENNReal.ofReal (Real.sqrt ((θ : ℝ) / (s + θ))) := by
    rw [hevent, Measure.prod_apply hS]
    simp_rw [hkernel]
    calc
      _ ≤ ∫⁻ x, ENNReal.ofReal (Real.exp (-x ^ 2 / (2 * θ))) ∂gaussianReal 0 s := by
        apply lintegral_mono
        intro x
        dsimp only
        rw [← ENNReal.ofReal_toReal (measure_ne_top μ _)]
        exact ENNReal.ofReal_le_ofReal (shifted_zero_probability_le_exp (hB.shift s) x hθ)
      _ = _ := by
        have hint : Integrable (fun x : ℝ ↦ Real.exp (-x ^ 2 / (2 * θ))) (gaussianReal 0 s) := by
          apply (integrable_const (1 : ℝ)).mono' (by fun_prop)
          apply ae_of_all
          intro x
          rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
          apply Real.exp_le_one_iff.mpr
          exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)
        rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ ↦ (Real.exp_pos _).le),
          gaussian_exp_square_integral s θ hθ]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hbound).trans_eq
    (ENNReal.toReal_ofReal (Real.sqrt_nonneg _))

/-- Exact translation of a nontruncated recent zero window to an
increment window. The equality case `t=θ` retains the initial zero. -/
theorem zeroWindow_iff_after (x : ℝ≥0 → ℝ) {θ t : ℝ≥0} (hθt : θ ≤ t) :
    zeroWindow (fun u ↦ x u.toNNReal) θ t ↔ ∃ u ≤ θ, x (t - θ + u) = 0 := by
  have hsub : ((t : ℝ) - θ).toNNReal = t - θ := by
    rw [← NNReal.coe_sub hθt, Real.toNNReal_coe]
  rw [zeroWindow_iff_search, hsub]
  simp only [NNReal.coe_nonneg, Real.toNNReal_coe, true_and, neg_nonneg, abs_nonpos_iff]
  constructor
  · rintro ⟨v, hvt, hsv, hz⟩
    refine ⟨v - (t - θ), ?_, ?_⟩
    · apply tsub_le_iff_right.mpr
      simpa only [add_comm θ, tsub_add_cancel_of_le hθt] using hvt
    · simpa only [add_tsub_cancel_of_le hsv] using hz
  · rintro ⟨u, hu, hz⟩
    refine ⟨t - θ + u, ?_, le_self_add, hz⟩
    exact (add_le_add le_rfl hu).trans_eq (tsub_add_cancel_of_le hθt)

/-- For any Brownian realization, the probability of a zero in the
preceding pause window at `t ≥ θ` is at most `sqrt(θ/t)`. This includes
the boundary `t=θ` and needs no extra representative assumptions. -/
theorem zeroWindow_probability_le {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B μ)
    {θ t : ℝ≥0} (hθ : 0 < θ) (hθt : θ ≤ t) :
    μ.real {ω | zeroWindow (fun u ↦ B u.toNNReal ω) θ t} ≤ Real.sqrt ((θ : ℝ) / t) := by
  let Y := hB.toIsPreBrownianReal.mk B
  have h := zero_after_probability_le hB.toIsPreBrownianReal.isBrownianReal_mk
    hB.toIsPreBrownianReal.measurable_mk hB.toIsPreBrownianReal.continuous_mk (t - θ) hθ
  rw [← NNReal.coe_add, tsub_add_cancel_of_le hθt] at h
  have he : μ.real {ω | zeroWindow (fun u ↦ B u.toNNReal ω) θ t} =
      μ.real {ω | ∃ u ≤ θ, Y (t - θ + u) ω = 0} := by
    apply measureReal_congr
    filter_upwards [hB.mk_ae_forall_eq] with ω hω
    apply propext
    simpa only [Y, hω] using zeroWindow_iff_after (fun u ↦ B u ω) hθt
  exact he.trans_le h

end
end MindFormal.BrownianOccupation

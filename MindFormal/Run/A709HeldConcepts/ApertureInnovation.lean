import MindFormal.Run.A709HeldConcepts.ApertureLoading
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A709HeldConcepts
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology ItoFiltration GroupsWorld
open GivenCompleteHistory A699Shared
open scoped NNReal ENNReal
attribute [local instance] Classical.propDecidable
variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A] [Fintype J]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)

theorem aperture_native_row (a : A)
    (c : CoordinateIndex (Fin (N a)) (n a) (V a) (Λ a)) {χ : ℝ} (hχ : 0 < χ)
    (H : ℝ≥0)
    (hn : ∀ᵐ ω ∂μ, ∀ t ≤ H, (∑ j, ((E.observed.member a).amplitude
      (E.observed.path a t ω, E.observed.input t ω a, E.observed.rawMode t ω a) c j) ^ 2)
        = χ ^ 2) (k : ℕ) :
    let τ := fun ω ↦ ((min ((E.equations.window k).time ω) H : ℝ≥0) : WithTop ℝ≥0)
    let hτ : IsStoppingTime ℱ τ := by
      dsimp only [τ]
      simpa only [WithTop.coe_min] using (E.equations.window k).stopping.min_const H
    restrictRow k (stopSet τ) (measurableSet_stopSet hτ) ((E.equations.window k).rows a c) =
      χ • restrictRow k (stopSet τ) (measurableSet_stopSet hτ) (apertureRow E a c χ H k) := by
  intro τ hτ
  let w := E.equations.window k
  let u := apertureLoading E a c χ H
  have hu := apertureLoading_progressive E a c χ H
  have hb := apertureLoading_bound E a c χ H
  let S := stopSet τ
  have hS := measurableSet_stopSet hτ
  have hm := stronglyMeasurable_boundedPredVersion hu 1 hb (measurable_progressive_path hu)
  have he (j : J) : (S.indicator (w.rows a c j) : ℝ≥0 × Ω → ℝ)
      =ᵐ[predMeasure ℱ μ k] S.indicator (fun p ↦ χ * boundedPredVersion 1 u p j) := by
    have hf : Measurable[ℱ.predictable]
        (S.indicator (fun p ↦ χ * boundedPredVersion 1 u p j)) :=
      (measurable_const.mul ((measurable_pi_apply j).comp hm.measurable)).indicator hS
    have hg := ((Lp.stronglyMeasurable (w.rows a c j)).indicator hS).measurable
    have hme := measurableSet_eq_fun (hg.mono ℱ.predictable_le_prod le_rfl)
      (hf.mono ℱ.predictable_le_prod le_rfl)
    apply ae_eq_trim_of_measurable ℱ.predictable_le_prod hg hf
    apply (Measure.ae_prod_iff_ae_ae hme).mpr
    apply (Measure.ae_ae_comm hme).mpr
    filter_upwards [w.rows_native, apertureLoading_original E a c hχ H hn] with ω hw ho
    filter_upwards [hw, ae_restrict_of_ae
      (ae_boundedPredVersion_eq hb (measurable_progressive_path hu) ω)] with t ht hv
    by_cases hs : t ≤ min (w.time ω) H
    · have hmS : (t, ω) ∈ S := WithTop.coe_le_coe.mpr hs
      rw [indicator_of_mem hmS, indicator_of_mem hmS, ht a c j,
        ite_eq_left (hs.trans (min_le_left _ _)), hv, ho t,
        min_eq_left (hs.trans (min_le_right _ _))]
      field_simp
    · have hmS : (t, ω) ∉ S := fun h ↦ hs (WithTop.coe_le_coe.mp h)
      rw [indicator_of_notMem hmS, indicator_of_notMem hmS]
  apply Subtype.ext
  funext j
  apply Lp.ext
  filter_upwards [he j,
    coeFn_indicatorCLM S hS (w.rows a c j),
    Lp.coeFn_smul χ (restrictPred S hS (apertureRow E a c χ H k j)),
    coeFn_indicatorCLM S hS (apertureRow E a c χ H k j),
    progressiveRow_ae (μ := μ) hu 1 hb k j] with p hp hi hs hi' hr
  change restrictPred S hS (w.rows a c j) p =
    (χ • restrictPred S hS (apertureRow E a c χ H k j)) p
  rw [hi, hs]
  change S.indicator (w.rows a c j) p =
    χ * restrictPred S hS (apertureRow E a c χ H k j) p
  rw [hi', hp]
  by_cases h : p ∈ S
  · rw [indicator_of_mem h, indicator_of_mem h]
    exact congrArg (χ * ·) hr.symm
  · rw [indicator_of_notMem h, indicator_of_notMem h, mul_zero]

/-- The finite-aperture Brownian proof extension equals the ORIGINAL
native stochastic integral on every covering window, throughout [0,H]. -/
theorem aperture_native_innovation (a : A)
    (c : CoordinateIndex (Fin (N a)) (n a) (V a) (Λ a)) {χ : ℝ} (hχ : 0 < χ)
    (H : ℝ≥0)
    (hn : ∀ᵐ ω ∂μ, ∀ t ≤ H, (∑ j, ((E.observed.member a).amplitude
      (E.observed.path a t ω, E.observed.input t ω a, E.observed.rawMode t ω a) c j) ^ 2)
        = χ ^ 2) :
    ∀ᵐ ω ∂μ, ∀ k : ℕ, ∀ t : ℝ≥0, t ≤ H → t ≤ (E.equations.window k).time ω →
      innovation E k a c ω t = χ * apertureInnovation E a c χ H t ω := by
  have he (k : ℕ) : ∀ᵐ ω ∂μ, ∀ t : ℝ≥0, t ≤ H →
      t ≤ (E.equations.window k).time ω →
      innovation E k a c ω t = χ * apertureInnovation E a c χ H t ω := by
    let w := E.equations.window k
    let τ := fun ω ↦ ((min (w.time ω) H : ℝ≥0) : WithTop ℝ≥0)
    have hτ : IsStoppingTime ℱ τ := by
      dsimp only [τ]
      simpa only [WithTop.coe_min] using w.stopping.min_const H
    let f := apertureRow E a c χ H k
    have heq := aperture_native_row E a c hχ H hn k
    have hr := restricted_rowCont_eq hB k (w.rows a c) f χ
      (fun ω ↦ min (w.time ω) H) hτ heq
    filter_upwards [hr,
      progressiveIntegral_horizon (apertureLoading_progressive E a c χ H) 1
        (apertureLoading_bound E a c χ H) hB k] with ω hrω hg t htH htw
    change rowCont hB k (w.rows a c) (t : ℝ).toNNReal ω = _
    rw [Real.toNNReal_coe]
    exact (hrω t (le_min htw htH)).trans
      (congrArg (χ * ·) (hg t (htw.trans (w.time_le ω))).symm)
  exact ae_all_iff.mpr he

end
end MindFormal.A709HeldConcepts

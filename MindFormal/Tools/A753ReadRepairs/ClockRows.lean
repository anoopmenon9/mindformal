import MindFormal.Tools.A699Shared.UnitBrownian
import MindFormal.Tools.A699Shared.OrthonormalRows

set_option linter.style.header false

/-! A continuous process represented on every horizon by an original row whose bracket is a
deterministic clock `V` is a standard Brownian motion read on the clock's inverse. This is the
unit-row characterization with the identity clock replaced by any order isomorphism. -/
namespace MindFormal.A753ReadRepairs
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology ItoFiltration GroupsWorld
open MindFormal.A699Shared
open scoped NNReal ENNReal
attribute [local instance] Classical.propDecidable

variable {Ω J : Type*} [mΩ : MeasurableSpace Ω] [Finite J]
  {ℱ : Filtration ℝ≥0 mΩ} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {B : J → ℝ≥0 → Ω → ℝ}

/-- Two cuts of a row whose bracket is the clock have the clock at the earlier cut as their
cross bracket. -/
theorem clock_cut_cross {T : ℝ≥0} (f : OriginalRow ℱ μ T J) (V : ℝ≥0 → ℝ)
    (hV : ∀ t, t ≤ T → rowEnergyPath f t =ᵐ[μ] fun _ ↦ V t)
    {s t : ℝ≥0} (hs : s ≤ T) :
    rowCovPath (cutRow T s f) (cutRow T t f) T =ᵐ[μ] fun _ ↦ V (min s t) := by
  have hd := driftPath_congr_pred T (rowCovDensity_measurable (cutRow T s f) (cutRow T t f))
    (rowEnergyDensity_measurable (cutRow T (min s t) f)) (cut_cross_density f s t)
  filter_upwards [hd, rowEnergyPath_cut f (min s t), hV (min s t) ((min_le_left s t).trans hs)]
    with ω hdω hcω hvω
  change driftPath _ T T ω = _
  rw [hdω T, ← rowEnergyPath, cutRow, hcω T, min_eq_right ((min_le_left s t).trans hs), hvω]

theorem clock_rowCont_hasLaw (hB : BrownianFiltration μ ℱ B) {T : ℝ≥0}
    (f : OriginalRow ℱ μ T J) {K : ℝ} (hK : 0 ≤ K) (hf : ∀ j, ∀ᵐ p ∂predMeasure ℱ μ T, |f j p| ≤ K)
    (V : ℝ≥0 → ℝ≥0) (hV : ∀ t, t ≤ T → rowEnergyPath f t =ᵐ[μ] fun _ ↦ (V t : ℝ))
    {t : ℝ≥0} (ht : t ≤ T) : HasLaw (rowCont hB T f t) (gaussianReal 0 (V t)) μ := by
  have hq : rowEnergyPath (cutRow T t f) T =ᵐ[μ] fun _ ↦ (V t : ℝ) := by
    simpa only [rowCovPath_self, min_self] using
      clock_cut_cross f (fun t ↦ (V t : ℝ)) hV (t := t) ht
  exact (row_deterministic_bracket_hasLaw hB T (cutRow T t f) K hK
    (cutRow_bound f hK hf t) (V t) hq).congr (rowCont_timeCut hB T t f)

/-- A continuous process represented, on every horizon from some `T₀` on, by a bounded original
row whose bracket path is the deterministic clock `V` (an order isomorphism of the time axis) is,
read on `V⁻¹`, a standard Brownian motion. Joint Gaussianity, the covariance and the zero mean are
all derived; the rows may be random and state dependent. -/
theorem isBrownian_of_clock_rows (hB : BrownianFiltration μ ℱ B) (V : ℝ≥0 ≃o ℝ≥0)
    (W : ℝ≥0 → Ω → ℝ) (hW : ∀ᵐ ω ∂μ, Continuous (fun t ↦ W t ω)) (T₀ : ℝ≥0)
    (hr : ∀ T : ℝ≥0, T₀ ≤ T → ∃ (f : OriginalRow ℱ μ T J) (K : ℝ), 0 ≤ K ∧
      (∀ j, ∀ᵐ p ∂predMeasure ℱ μ T, |f j p| ≤ K) ∧
      (∀ t, t ≤ T → rowEnergyPath f t =ᵐ[μ] fun _ ↦ (V t : ℝ)) ∧
      ∀ t, t ≤ T → W t =ᵐ[μ] rowCont hB T f t) :
    IsBrownianReal (fun v ↦ W (V.symm v)) μ := by
  classical
  have hg : IsGaussianProcess (fun v ↦ W (V.symm v)) μ := by
    constructor
    intro I
    let T := max T₀ (I.sup V.symm)
    obtain ⟨f, K, hK, hb, hV, he⟩ := hr T (le_max_left _ _)
    have hi (i : I) : V.symm i ≤ T :=
      (Finset.le_sup (f := V.symm) i.property).trans (le_max_right _ _)
    have h := deterministic_cross_bracket_gaussian hB T
      (fun i : I ↦ cutRow T (V.symm i) f) K hK
      (fun i ↦ cutRow_bound f hK hb (V.symm i))
      (fun i k : I ↦ (V (min (V.symm i) (V.symm k)) : ℝ))
      (fun i k ↦ clock_cut_cross f (fun t ↦ (V t : ℝ)) hV (hi i))
    apply h.congr
    filter_upwards [ae_all_iff.mpr (fun i : I ↦ he (V.symm i) (hi i)),
      ae_all_iff.mpr (fun i : I ↦ rowCont_timeCut hB T (V.symm i) f)] with ω hw hc
    funext i
    exact (hc i).symm.trans (hw i).symm
  have hm (v : ℝ≥0) : ∫ ω, W (V.symm v) ω ∂μ = 0 := by
    obtain ⟨f, K, hK, hb, hV, he⟩ := hr (max T₀ (V.symm v)) (le_max_left _ _)
    rw [integral_congr_ae (he _ (le_max_right _ _)), rowCont_integral_zero]
  refine ⟨hg.isPreBrownianReal_of_covariance hm ?_,
    hW.mono fun ω hω ↦ hω.comp V.symm.continuous⟩
  intro u v huv
  have hst : V.symm u ≤ V.symm v := V.symm.monotone huv
  let T := max T₀ (V.symm v)
  have htT : V.symm v ≤ T := le_max_right _ _
  obtain ⟨f, K, hK, hb, hV, he⟩ := hr T (le_max_left _ _)
  have hlaw := clock_rowCont_hasLaw hB f hK hb V hV (hst.trans htT)
  have hvar := hlaw.variance_eq
  rw [variance_id_gaussianReal, variance_eq_integral (rowCont_memLp hB _ _ f).aemeasurable,
    rowCont_integral_zero] at hvar
  simp only [sub_zero, OrderIso.apply_symm_apply] at hvar
  calc
    cov[W (V.symm u), W (V.symm v); μ] =
        cov[rowCont hB T f (V.symm u), rowCont hB T f (V.symm v); μ] := by
      simp only [covariance, hm, rowCont_integral_zero, sub_zero]
      exact integral_congr_ae ((he _ (hst.trans htT)).mul (he _ htT))
    _ = u := by
      rw [covariance_comm, covariance_eq_sub (rowCont_memLp hB _ _ f) (rowCont_memLp hB _ _ f),
        rowCont_integral_zero, rowCont_integral_zero, zero_mul, sub_zero]
      exact (martingale_integral_mul_eq_sq (rowCont_martingale hB _ f)
        (fun s ↦ rowCont_memLp hB _ s f) hst).trans hvar

omit [IsProbabilityMeasure μ] in
/-- Splicing two rows at `H`: the first up to `H`, the second after it. Its energy density is the
first row's up to `H` and the second's after. -/
theorem splice_energy {T : ℝ≥0} (H : ℝ≥0) (f g : OriginalRow ℱ μ T J) :
    rowEnergyDensity (cutRow T H f + (g - cutRow T H g)) =ᵐ[predMeasure ℱ μ T]
      fun p ↦ if p ∈ cutSet (Ω := Ω) H then rowEnergyDensity f p else rowEnergyDensity g p := by
  let := Fintype.ofFinite J
  have hc (F : OriginalRow ℱ μ T J) (j : J) :=
    coeFn_indicatorCLM (cutSet H) (measurableSet_cutSet ℱ H) (F j)
  filter_upwards [ae_all_iff.mpr fun j ↦ Lp.coeFn_add (cutRow T H f j) ((g - cutRow T H g) j),
    ae_all_iff.mpr fun j ↦ Lp.coeFn_sub (g j) (cutRow T H g j),
    ae_all_iff.mpr (hc f), ae_all_iff.mpr (hc g)] with p ha hs hf hg
  rw [rowEnergyDensity_eq, rowEnergyDensity_eq, rowEnergyDensity_eq, tsum_fintype, tsum_fintype,
    tsum_fintype]
  have hval (j : J) : (cutRow T H f + (g - cutRow T H g)) j p =
      if p ∈ cutSet (Ω := Ω) H then f j p else g j p := by
    change ((cutRow T H f j + (g - cutRow T H g) j : Lp ℝ 2 (predMeasure ℱ μ T)) :
      ℝ≥0 × Ω → ℝ) p = _
    rw [ha j]
    change cutRow T H f j p + ((g j - cutRow T H g j : Lp ℝ 2 (predMeasure ℱ μ T)) :
      ℝ≥0 × Ω → ℝ) p = _
    rw [hs j]
    change restrictPred (cutSet H) _ (f j) p +
      (g j p - restrictPred (cutSet H) _ (g j) p) = _
    rw [hf j, hg j]
    by_cases hp : p ∈ cutSet (Ω := Ω) H
    · simp only [indicator_of_mem hp, hp, ↓reduceIte, sub_self, add_zero]
    · simp only [indicator_of_notMem hp, hp, ↓reduceIte, zero_add, sub_zero]
  simp_rw [hval]
  by_cases hp : p ∈ cutSet (Ω := Ω) H
  · simp only [hp, ↓reduceIte]
  · simp only [hp, ↓reduceIte]

omit [Finite J] [IsProbabilityMeasure μ] in
/-- The spliced row is the first row up to `H` and the second after it. -/
theorem splice_coe {T : ℝ≥0} (H : ℝ≥0) (f g : OriginalRow ℱ μ T J) (j : J) :
    ((cutRow T H f + (g - cutRow T H g)) j : ℝ≥0 × Ω → ℝ) =ᵐ[predMeasure ℱ μ T]
      fun p ↦ if p ∈ cutSet (Ω := Ω) H then f j p else g j p := by
  filter_upwards [Lp.coeFn_add (cutRow T H f j) ((g - cutRow T H g) j),
    Lp.coeFn_sub (g j) (cutRow T H g j),
    coeFn_indicatorCLM (cutSet H) (measurableSet_cutSet ℱ H) (f j),
    coeFn_indicatorCLM (cutSet H) (measurableSet_cutSet ℱ H) (g j)] with p ha hs hf hg
  change ((cutRow T H f j + (g - cutRow T H g) j : Lp ℝ 2 (predMeasure ℱ μ T)) :
    ℝ≥0 × Ω → ℝ) p = _
  rw [ha]
  change cutRow T H f j p + ((g j - cutRow T H g j : Lp ℝ 2 (predMeasure ℱ μ T)) :
    ℝ≥0 × Ω → ℝ) p = _
  rw [hs]
  change restrictPred (cutSet H) _ (f j) p + (g j p - restrictPred (cutSet H) _ (g j) p) = _
  rw [hf, hg]
  by_cases hp : p ∈ cutSet (Ω := Ω) H
  · simp only [indicator_of_mem hp, hp, ↓reduceIte, sub_self, add_zero]
  · simp only [indicator_of_notMem hp, hp, ↓reduceIte, zero_add, sub_zero]

omit [Finite J] [IsProbabilityMeasure μ] in
theorem splice_bound {T : ℝ≥0} (H : ℝ≥0) (f g : OriginalRow ℱ μ T J) {K L : ℝ}
    (hK : 0 ≤ K) (hL : 0 ≤ L)
    (hf : ∀ j, ∀ᵐ p ∂predMeasure ℱ μ T, |f j p| ≤ K)
    (hg : ∀ j, ∀ᵐ p ∂predMeasure ℱ μ T, |g j p| ≤ L) (j : J) :
    ∀ᵐ p ∂predMeasure ℱ μ T, |(cutRow T H f + (g - cutRow T H g)) j p| ≤ K + L := by
  filter_upwards [splice_coe H f g j, hf j, hg j] with p hp hfp hgp
  rw [hp]
  by_cases h : p ∈ cutSet (Ω := Ω) H
  · simp only [h, ↓reduceIte]; linarith
  · simp only [h, ↓reduceIte]; linarith

end
end MindFormal.A753ReadRepairs

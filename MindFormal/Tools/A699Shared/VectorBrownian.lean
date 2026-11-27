import MindFormal.Tools.A699Shared.OrthoFuture
import MindFormal.Tools.A699Shared.RowCovariance
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Independence
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A699Shared
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology ItoFiltration GroupsWorld
open scoped NNReal ENNReal
attribute [local instance] Classical.decEq

variable {Ω J I : Type*} [mΩ : MeasurableSpace Ω] [Finite J]
  {ℱ : Filtration ℝ≥0 mΩ} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {B : J → ℝ≥0 → Ω → ℝ}

omit [Finite J] [IsProbabilityMeasure μ] in
theorem covariance_ae_congr {X Y U V : Ω → ℝ} (hX : X =ᵐ[μ] U) (hY : Y =ᵐ[μ] V) :
    cov[X, Y; μ] = cov[U, V; μ] := by
  unfold covariance
  rw [integral_congr_ae hX, integral_congr_ae hY]
  apply integral_congr_ae
  filter_upwards [hX, hY] with ω hx hy
  rw [hx, hy]

theorem orthonormal_gaussian (hB : BrownianFiltration μ ℱ B) (W : I → ℝ≥0 → Ω → ℝ)
    (hr : ∀ T : ℝ≥0, ∃ f : I → OriginalRow ℱ μ T J,
      (∀ i k, rowCovDensity (f i) (f k) =ᵐ[predMeasure ℱ μ T]
        fun _ ↦ if i = k then 1 else 0) ∧
      ∀ i t, t ≤ T → W i t =ᵐ[μ] rowCont hB T (f i) t) :
    IsGaussianProcess (fun (p : (_ : I) × ℝ≥0) ω ↦ W p.1 p.2 ω) μ := by
  constructor
  intro S
  let T := S.sup (fun p ↦ p.2)
  obtain ⟨f, hf, he⟩ := hr T
  have ht (p : S) : p.1.2 ≤ T := Finset.le_sup (f := fun p : (_ : I) × ℝ≥0 ↦ p.2) p.property
  let g : S → OriginalRow ℱ μ T J := fun p ↦ cutRow T p.1.2 (f p.1.1)
  have hb (p : S) (j : J) : ∀ᵐ z ∂predMeasure ℱ μ T, |g p j z| ≤ 1 :=
    cutRow_bound (f p.1.1) zero_le_one (unit_row_bound _ (orthonormal_unit f hf p.1.1)) p.1.2 j
  have hc (p q : S) : rowCovPath (g p) (g q) T =ᵐ[μ]
      fun _ ↦ (min p.1.2 q.1.2 : ℝ≥0) * if p.1.1 = q.1.1 then 1 else 0 := by
    filter_upwards [orthonormal_cut_cross f hf p.1.1 q.1.1 p.1.2 q.1.2] with ω hω
    change rowCovPath (cutRow T p.1.2 (f p.1.1)) (cutRow T q.1.2 (f q.1.1)) T ω = _
    rw [hω T, min_eq_right ((min_le_left _ _).trans (ht p)),
      min_eq_left ((min_le_left _ _).trans (ht p))]
  have hg := deterministic_cross_bracket_gaussian hB T g 1 zero_le_one hb _ hc
  apply hg.congr
  filter_upwards [ae_all_iff.mpr (fun p : S ↦ he p.1.1 p.1.2 (ht p)),
    ae_all_iff.mpr (fun p : S ↦ rowCont_timeCut hB T p.1.2 (f p.1.1))] with ω hw hcω
  funext p
  exact (hcω p).symm.trans (hw p).symm

theorem orthonormal_uncorrelated (hB : BrownianFiltration μ ℱ B) (W : I → ℝ≥0 → Ω → ℝ)
    (hr : ∀ T : ℝ≥0, ∃ f : I → OriginalRow ℱ μ T J,
      (∀ i k, rowCovDensity (f i) (f k) =ᵐ[predMeasure ℱ μ T]
        fun _ ↦ if i = k then 1 else 0) ∧
      ∀ i t, t ≤ T → W i t =ᵐ[μ] rowCont hB T (f i) t)
    {i k : I} (hik : i ≠ k) (s t : ℝ≥0) : cov[W i s, W k t; μ] = 0 := by
  let T := max s t
  obtain ⟨f, hf, he⟩ := hr T
  have hs : s ≤ T := le_max_left _ _
  have ht : t ≤ T := le_max_right _ _
  have hx : W i s =ᵐ[μ] rowCont hB T (cutRow T s (f i)) T :=
    (he i s hs).trans (by simpa only [min_eq_right hs] using
      (rowCont_cutRow hB T s (f i) T).symm)
  have hy : W k t =ᵐ[μ] rowCont hB T (cutRow T t (f k)) T :=
    (he k t ht).trans (by simpa only [min_eq_right ht] using
      (rowCont_cutRow hB T t (f k) T).symm)
  rw [covariance_ae_congr hx hy, rowCont_covariance]
  apply integral_eq_zero_of_ae
  filter_upwards [orthonormal_cut_cross f hf i k s t] with ω hω
  simpa only [hik, ite_false, mul_zero, Pi.zero_apply] using hω T

/-- Vector Brownian characterization on the full original filtration.
An adapted continuous family represented by finite-source predictable
orthonormal rows is a jointly independent standard Brownian bank, and its
whole future is independent of the complete original past. Random row
rotations and shared dependence on native learning state are permitted.
Normalize positive constant native row norms and supply their actual
zero cross-products to instantiate this result. No Gaussianity or output
independence is supplied as a premise. -/
theorem brownianFiltration_of_orthonormal_rows (hB : BrownianFiltration μ ℱ B)
    (W : I → ℝ≥0 → Ω → ℝ) (ha : ∀ i, StronglyAdapted ℱ (W i))
    (hw : ∀ i, ∀ᵐ ω ∂μ, Continuous (fun t ↦ W i t ω))
    (hr : ∀ T : ℝ≥0, ∃ f : I → OriginalRow ℱ μ T J,
      (∀ i k, rowCovDensity (f i) (f k) =ᵐ[predMeasure ℱ μ T]
        fun _ ↦ if i = k then 1 else 0) ∧
      ∀ i t, t ≤ T → W i t =ᵐ[μ] rowCont hB T (f i) t) :
    BrownianFiltration μ ℱ W := by
  refine ⟨?_, ha, ?_, orthonormal_future_independent hB W ha hr⟩
  · intro i
    apply isBrownian_of_unit_rows hB (W i) (hw i)
    intro T
    obtain ⟨f, hf, he⟩ := hr T
    exact ⟨f i, orthonormal_unit f hf i, he i⟩
  · exact (orthonormal_gaussian hB W hr).iIndepFun_of_covariance_eq_zero
      (fun i t ↦ ((ha i t).measurable.mono (ℱ.le t) le_rfl).aemeasurable)
      (fun _ _ hik s t ↦ orthonormal_uncorrelated hB W hr hik s t)

end
end MindFormal.A699Shared

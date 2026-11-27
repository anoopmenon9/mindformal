import MindFormal.Tools.ItoMartingale
import Mathlib.Analysis.InnerProductSpace.l2Space
set_option linter.style.header false
set_option maxSynthPendingDepth 5

/-!
GW1's original-source integral, at a fixed horizon. A row belongs to the
Hilbert sum of predictable L² spaces, rather than to a finite product. Every
summand uses the original source and the original common filtration. In
particular, integrands may depend on the other sources and on preparations.

This module constructs an L² random variable, not yet a simultaneous continuous
process or a reflected native solution. Those conclusions require additional
proofs; pointwise choices of L² representatives do not establish them.

The unresolved original-integral prerequisite for GW1.2–6 is the following
stronger statement. On a complete common Brownian filtration, let `J` be
countable and let a finite collection of predictable loading rows satisfy
`∑' j, ∫ ‖σ i j‖² < ∞` on every localized finite window. Construct continuous
adapted martingales `M i`, simultaneously on those windows, whose stopped
time slices are the L² limits of `∑ j ∈ s, itoAt hB j T t (σ i j)` as the
finite source sets grow. Prove the dimension-free maximal difference bound,
compatibility with localization/stopping, and
`[M i, M k] t = ∫₀ᵗ ∑' j, σ i j * σ k j`, with the corresponding localized
Itô identity on these original integrals (including finite-variation
regulators). Rows may depend on the entire common past and be singular or
cross-member correlated.

The scalar continuous versions and general Doob inequality are available.
The existing reflected random-coefficient constructor has `[Fintype J]`;
its array-norm Picard estimate contains `Fintype.card J`. The published
vector version/formula uses `Fin d` sources and a different integral, so
neither can supply this prerequisite by dropping an index assumption.
The proposed remedy is an S² completion of original finite-source sums,
followed by localized cross-variation/Itô identification and an ℓ²-row
reflected constructor. No such conclusion is assumed by this module.
-/

namespace MindFormal.GroupsWorld
noncomputable section
open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal InnerProductSpace Topology
open ItoFiltration

variable {Ω J : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ}

/-- Square summability is across original source coordinates in the common
predictable L² space. There is no finiteness or independence of loading rows. -/
abbrev OriginalRow (ℱ : Filtration ℝ≥0 mΩ) (μ : Measure Ω) (T : ℝ≥0)
    (J : Type*) : Type _ :=
  @lp J (fun _ : J ↦ Lp ℝ 2 (predMeasure ℱ μ T)) (fun _ ↦ inferInstance) 2

/-- The existing scalar integral is an isometry on its original filtration. -/
def sourceIsometry (hB : BrownianFiltration μ ℱ B) (T : ℝ≥0) (j : J) :
    Lp ℝ 2 (predMeasure ℱ μ T) →ₗᵢ[ℝ] Lp ℝ 2 μ where
  toLinearMap := (ito hB j T).toLinearMap
  norm_map' := ito_norm hB j T

/-- Orthogonality concerns different original driving sources, even when
both integrands read the entire common past. It does not separate members. -/
theorem sourceIsometry_orthogonal (hB : BrownianFiltration μ ℱ B) (T : ℝ≥0) :
    @OrthogonalFamily ℝ (Lp ℝ 2 μ) _ _ _ J
      (fun _ : J ↦ Lp ℝ 2 (predMeasure ℱ μ T))
      (fun _ ↦ inferInstance) (fun _ ↦ inferInstance) (sourceIsometry hB T) := by
  classical
  intro j k hjk f g
  change ⟪ito hB j T f, ito hB k T g⟫_ℝ = 0
  rw [ito_inner, ite_eq_right hjk]

/-- The full original-source row integral is constructed by Hilbert summation.
In particular it is not a supplied driver, native path, or encounter kernel. -/
def rowIntegral (hB : BrownianFiltration μ ℱ B) (T : ℝ≥0) :
    OriginalRow ℱ μ T J →ₗᵢ[ℝ] Lp ℝ 2 μ := by
  exact @OrthogonalFamily.linearIsometry J ℝ _ (Lp ℝ 2 μ) _ _
    (fun _ : J ↦ Lp ℝ 2 (predMeasure ℱ μ T))
    (fun _ ↦ inferInstance) (fun _ ↦ inferInstance) _ _
    (sourceIsometry_orthogonal hB T)

theorem rowIntegral_hasSum (hB : BrownianFiltration μ ℱ B) (T : ℝ≥0)
    (f : OriginalRow ℱ μ T J) :
    HasSum (fun j ↦ ito hB j T (f j)) (rowIntegral hB T f) := by
  exact @OrthogonalFamily.hasSum_linearIsometry J ℝ _ (Lp ℝ 2 μ) _ _
    (fun _ : J ↦ Lp ℝ 2 (predMeasure ℱ μ T))
    (fun _ ↦ inferInstance) (fun _ ↦ inferInstance) _ _
    (sourceIsometry_orthogonal hB T) f

/-- The exact row isometry has no factor equal to the number of sources. -/
theorem rowIntegral_norm_sq (hB : BrownianFiltration μ ℱ B) (T : ℝ≥0)
    (f : OriginalRow ℱ μ T J) :
    ‖rowIntegral hB T f‖ ^ 2 = ∑' j, ‖f j‖ ^ 2 := by
  rw [(rowIntegral hB T).norm_map]
  simpa using @lp.norm_rpow_eq_tsum J
    (fun _ : J ↦ Lp ℝ 2 (predMeasure ℱ μ T)) 2 (fun _ ↦ inferInstance)
    (by norm_num : 0 < (2 : ℝ≥0∞).toReal) f

/-- The same construction controls differences of complete loading rows. -/
theorem rowIntegral_sub_norm (hB : BrownianFiltration μ ℱ B) (T : ℝ≥0)
    (f g : OriginalRow ℱ μ T J) :
    ‖rowIntegral hB T f - rowIntegral hB T g‖ = ‖f - g‖ := by
  rw [← map_sub, (rowIntegral hB T).norm_map]

/-- Finite partial sums converge without choosing or recoding the sources. -/
theorem rowIntegral_finiteSums (hB : BrownianFiltration μ ℱ B) (T : ℝ≥0)
    (f : OriginalRow ℱ μ T J) :
    Tendsto (fun s : Finset J ↦ ∑ j ∈ s, ito hB j T (f j)) atTop
      (𝓝 (rowIntegral hB T f)) :=
  rowIntegral_hasSum hB T f

/-- On finite source sets the construction recovers the existing integral. -/
theorem rowIntegral_finite [Fintype J] (hB : BrownianFiltration μ ℱ B) (T : ℝ≥0)
    (f : OriginalRow ℱ μ T J) :
    rowIntegral hB T f = itoVec hB T f := by
  exact (rowIntegral_hasSum hB T f).unique (hasSum_fintype _)

end
end MindFormal.GroupsWorld

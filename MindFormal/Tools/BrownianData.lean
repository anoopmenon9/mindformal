import Mathlib.Probability.BrownianMotion.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.Probability.Process.Adapted
set_option linter.style.header false

/-!
Existence of a finite independent family of continuous Brownian processes is the
single external input here: the standard Brownian existence theorem follows from
Kolmogorov extension and Kolmogorov--Chentsov continuous modification. That prose
reference is not a Lean axiom. Brownian-dependent conclusions below take the
installed IsBrownianReal predicate as explicit data. Loading matrices are constant;
state-dependent stochastic integration is not supplied by these definitions.
-/

namespace MindFormal
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped BigOperators NNReal ENNReal

/-- 02.12, D12: a constant matrix loading of a finite Brownian family. -/
def constantLoading {Ω I J : Type*} [Fintype J]
    (matrix : I → J → ℝ) (B : J → ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (z : Ω) (i : I) : ℝ :=
  ∑ j, matrix i j * B j t z

/-- 02.12, D12. For a finite Brownian family under any supplied measure,
every constant-loaded vector path is almost surely continuous. The output
coordinate set is arbitrary, with its product topology. No independence of
the source coordinates is needed for this given-path conclusion. -/
theorem constantLoading_continuous {Ω I J : Type*} [MeasurableSpace Ω] [Fintype J]
    {μ : Measure Ω} (matrix : I → J → ℝ) (B : J → ℝ≥0 → Ω → ℝ)
    (hB : ∀ j, IsBrownianReal (B j) μ) :
    ∀ᵐ z ∂μ, Continuous (fun t ↦ constantLoading matrix B t z) := by
  have hall : ∀ᵐ z ∂μ, ∀ j, Continuous (fun t ↦ B j t z) :=
    ae_all_iff.mpr fun j ↦ (hB j).cont
  filter_upwards [hall] with z hz
  apply continuous_pi
  intro i
  exact continuous_finsetSum _ fun j _ ↦ (hz j).const_mul _

/-- 02.12, D12. For any finite supplied Brownian family and constant loading
matrix, all loaded coordinates start at zero on one common almost-everywhere set.
The output coordinate set is arbitrary and independence is unnecessary.
This discharges the innovation_zero input for constant additive innovations. -/
theorem constantLoading_zero {Ω I J : Type*} [MeasurableSpace Ω] [Fintype J]
    {μ : Measure Ω} (matrix : I → J → ℝ) (B : J → ℝ≥0 → Ω → ℝ)
    (hB : ∀ j, IsBrownianReal (B j) μ) :
    ∀ᵐ z ∂μ, constantLoading matrix B 0 z = 0 := by
  have hall : ∀ᵐ z ∂μ, ∀ j, B j 0 z = 0 :=
    ae_all_iff.mpr fun j ↦ (hB j).eval_zero_ae_eq_zero
  filter_upwards [hall] with z hz
  funext i
  simp [constantLoading, hz]

/-- 02.12, D12. Given any filtration on nonnegative time and a finite family
of strongly adapted real processes, every scalar row of a constant matrix
loading is strongly adapted to that same filtration. No Brownian or independence
premise is needed; adaptation is preserved by this deterministic operation. -/
theorem constantLoading_adapted {Ω I J : Type*} [MeasurableSpace Ω] [Fintype J]
    (ℱ : Filtration ℝ≥0 ‹MeasurableSpace Ω›) (matrix : I → J → ℝ)
    (B : J → ℝ≥0 → Ω → ℝ) (hB : ∀ j, StronglyAdapted ℱ (B j)) (i : I) :
    StronglyAdapted ℱ (fun t z ↦ constantLoading matrix B t z i) := by
  intro t
  exact Finset.stronglyMeasurable_fun_sum _ fun j _ ↦ (hB j t).const_mul _

/-- 02.12, 02.20: the noise interface, all that the run's proofs use of a noise. A driver
process on the coordinates `I`: almost every path is continuous and zero at time zero; each
coordinate is strongly adapted to the filtration; and it has a stray bound: on a probability
space, for positive levels `a` on the sources `J` and a horizon `H`, every coordinate stays
within `allow a i` up to `H` outside an event of probability at most `failure H a`. -/
structure NoiseDriver {Ω : Type*} [mΩ : MeasurableSpace Ω] (μ : Measure Ω)
    (ℱ : Filtration ℝ≥0 mΩ) (I J : Type*) where
  path : ℝ≥0 → Ω → I → ℝ
  continuous : ∀ᵐ z ∂μ, Continuous (fun t ↦ path t z)
  zero : ∀ᵐ z ∂μ, path 0 z = 0
  adapted : ∀ i, StronglyAdapted ℱ (fun t z ↦ path t z i)
  allow : (J → ℝ) → I → ℝ
  failure : ℝ≥0 → (J → ℝ) → ℝ
  stray : ∀ [IsProbabilityMeasure μ] (H : ℝ≥0) (a : J → ℝ), (∀ j, 0 < a j) →
    μ.real {z | ¬ ∀ t, t ≤ H → ∀ i, |path t z i| ≤ allow a i} ≤ failure H a

/-- 02.12: a case of noise: the data it supplies on a filtered measure space, and the driver
those data make, meeting the interface. The run is stated for any case; five are built: constant
loading of a finite Brownian family, state-dependent, box-stopped, bounded-state, own driver. -/
structure NoiseCase (Ω : Type*) [mΩ : MeasurableSpace Ω] (I J : Type*) where
  Data : Measure Ω → Filtration ℝ≥0 mΩ → Type*
  driver {μ : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} : Data μ ℱ → NoiseDriver μ ℱ I J

end
end MindFormal

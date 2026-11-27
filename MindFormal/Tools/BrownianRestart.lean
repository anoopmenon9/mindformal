import MindFormal.Tools.BrownianFiltration
import MathFin.Foundations.IndepFreezing
import BrownianMotion.Gaussian.BrownianMotion
set_option linter.style.header false

/-!
Fixed-time restart of all Brownian sources on their common filtration. The future has the
product Wiener distribution and is independent of the entire entering information, including
the start. Freezing a measurable entering state therefore evaluates a future functional by an
independent copy of the whole source family. This is a source theorem: identifying the native
solution with a measurable functional of that state and these increments is a separate step.
-/

namespace MindFormal.BrownianFiltration
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped NNReal

variable {Ω J : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
  {ℱ : Filtration ℝ≥0 mΩ} {B : J → ℝ≥0 → Ω → ℝ}

/-- The whole family of increments following a deterministic time. -/
def future (B : J → ℝ≥0 → Ω → ℝ) (s : ℝ≥0) (ω : Ω) : J → ℝ≥0 → ℝ :=
  fun j t ↦ B j (s + t) ω - B j s ω

/-- Future paths are measurable for the product sigma-algebra, with no countability
assumption on the set of observation times or on the family of sources. -/
theorem measurable_future (hB : BrownianFiltration μ ℱ B) (s : ℝ≥0) :
    Measurable (future B s) :=
  Measurable.of_eval fun j ↦ Measurable.of_eval fun t ↦
    (hB.measurable j (s + t)).sub (hB.measurable j s)

/-- The joint future, not merely each separate increment, is independent of the information
at the restart time. This uses exactly the ground's joint future-independence condition. -/
theorem future_indep (hB : BrownianFiltration μ ℱ B) (s : ℝ≥0) :
    Indep (MeasurableSpace.comap (future B s) inferInstance) (ℱ s) μ := by
  apply indep_of_indep_of_le_left (hB.future_independent s).symm
  change MeasurableSpace.comap
    ((fun x : J × ℝ≥0 → ℝ ↦ fun j t ↦ x (j, t)) ∘
      (fun ω ↦ fun p : J × ℝ≥0 ↦ B p.1 (s + p.2) ω - B p.1 s ω)) _ ≤ _
  rw [← MeasurableSpace.comap_comp]
  exact MeasurableSpace.comap_mono (by fun_prop :
    Measurable (fun x : J × ℝ≥0 → ℝ ↦ fun j t ↦ x (j, t))).comap_le

/-- Finitely many independent standard sources have the product Wiener distribution on
their full path coordinates. This does not require a natural filtration. -/
theorem map_paths [Fintype J] [IsProbabilityMeasure μ] (hB : BrownianFiltration μ ℱ B) :
    μ.map (fun ω j t ↦ B j t ω) = Measure.pi (fun _ : J ↦ gaussianLimit) := by
  rw [hB.joint_independent.map_fun_eq_pi_map
    (fun j ↦ (Measurable.of_eval fun t ↦ hB.measurable j t).aemeasurable)]
  congr 1
  funext j
  exact (hB.brownian j).toIsPreBrownianReal.hasLaw_gaussianLimit
    (Measurable.of_eval fun t ↦ hB.measurable j t).aemeasurable |>.map_eq

/-- All future sources together have the same product Wiener distribution as at time zero;
independence between sources is preserved by shifting each entire path. -/
theorem map_future [Fintype J] [IsProbabilityMeasure μ]
    (hB : BrownianFiltration μ ℱ B) (s : ℝ≥0) :
    μ.map (future B s) = Measure.pi (fun _ : J ↦ gaussianLimit) := by
  have hi := hB.joint_independent.comp
    (fun _ (x : ℝ≥0 → ℝ) t ↦ x (s + t) - x s) (fun _ ↦ by fun_prop)
  have hmap := hi.map_fun_eq_pi_map (fun j ↦
    (Measurable.of_eval fun t ↦ (hB.measurable j (s + t)).sub (hB.measurable j s)).aemeasurable)
  simp only [Pi.sub_apply] at hmap
  change μ.map (fun ω j t ↦ B j (s + t) ω - B j s ω) = _
  rw [hmap]
  congr 1
  funext j
  exact ((hB.brownian j).toIsPreBrownianReal.shift s).hasLaw_gaussianLimit
    (Measurable.of_eval fun t ↦ (hB.measurable j (s + t)).sub (hB.measurable j s)).aemeasurable
    |>.map_eq

/-- Permuting independent standard source paths leaves their entire joint distribution
unchanged. Native content permutations additionally require transport of the solver's data,
reflection and event rules; that is not assumed by this source-level statement. -/
theorem map_paths_permute [Finite J] [IsProbabilityMeasure μ]
    (hB : BrownianFiltration μ ℱ B) (e : Equiv.Perm J) :
    μ.map (fun ω j t ↦ B (e j) t ω) = μ.map (fun ω j t ↦ B j t ω) := by
  let := Fintype.ofFinite J
  rw [hB.map_paths, (hB.joint_independent.precomp e.injective).map_fun_eq_pi_map
    (fun j ↦ (Measurable.of_eval fun t ↦ hB.measurable (e j) t).aemeasurable)]
  congr 1
  funext j
  exact (hB.brownian (e j)).toIsPreBrownianReal.hasLaw_gaussianLimit
    (Measurable.of_eval fun t ↦ hB.measurable (e j) t).aemeasurable |>.map_eq

/-- Every measurable read of the entire family has the same distribution after a permutation
of the source labels. In an equivariant solver this transports to its record read. -/
theorem map_read_permute [Finite J] [IsProbabilityMeasure μ]
    {E : Type*} [MeasurableSpace E] (hB : BrownianFiltration μ ℱ B) (e : Equiv.Perm J)
    {F : (J → ℝ≥0 → ℝ) → E} (hF : Measurable F) :
    μ.map (fun ω ↦ F (fun j t ↦ B (e j) t ω)) =
      μ.map (fun ω ↦ F (fun j t ↦ B j t ω)) := by
  rw [show (fun ω ↦ F (fun j t ↦ B (e j) t ω)) =
      F ∘ (fun ω j t ↦ B (e j) t ω) from rfl,
    show (fun ω ↦ F (fun j t ↦ B j t ω)) = F ∘ (fun ω j t ↦ B j t ω) from rfl,
    ← Measure.map_map hF (Measurable.of_eval fun j ↦
      Measurable.of_eval fun t ↦ hB.measurable (e j) t),
    ← Measure.map_map hF (Measurable.of_eval fun j ↦
      Measurable.of_eval fun t ↦ hB.measurable j t), hB.map_paths_permute e]

/-- Conditional freezing on the ground's common filtration, for an arbitrary measurable
entering state and an integrable strongly measurable functional of it and all future sources.
The average uses the fixed product Wiener distribution, independent of the entering state. -/
theorem condExp_future [Fintype J] [IsProbabilityMeasure μ]
    {S E : Type*} [MeasurableSpace S] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (hB : BrownianFiltration μ ℱ B) (s : ℝ≥0)
    {X : Ω → S} (hX : Measurable[ℱ s] X) {g : S × (J → ℝ≥0 → ℝ) → E}
    (hg : StronglyMeasurable g) (hint : Integrable (fun ω ↦ g (X ω, future B s ω)) μ) :
    μ[fun ω ↦ g (X ω, future B s ω) | ℱ s] =ᵐ[μ]
      fun ω ↦ ∫ y, g (X ω, y) ∂(Measure.pi (fun _ : J ↦ gaussianLimit)) := by
  simpa only [hB.map_future s] using
    MathFin.condExp_comp_prodMk_of_indep (ℱ.le s) hX (hB.measurable_future s).aemeasurable
      (hB.future_indep s) hg hint

/-- The same conditional restart written using a fresh draw of the original joint family.
All original source correlations induced by a subsequent measurable loading remain inside `g`.
No independence between the coordinates of the resulting solution is asserted. -/
theorem condExp_future_copy [Finite J] [IsProbabilityMeasure μ]
    {S E : Type*} [MeasurableSpace S] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (hB : BrownianFiltration μ ℱ B) (s : ℝ≥0)
    {X : Ω → S} (hX : Measurable[ℱ s] X) {g : S × (J → ℝ≥0 → ℝ) → E}
    (hg : StronglyMeasurable g) (hint : Integrable (fun ω ↦ g (X ω, future B s ω)) μ) :
    μ[fun ω ↦ g (X ω, future B s ω) | ℱ s] =ᵐ[μ]
      fun ω ↦ ∫ ω', g (X ω, fun j t ↦ B j t ω') ∂μ := by
  let := Fintype.ofFinite J
  refine (hB.condExp_future s hX hg hint).trans (Filter.Eventually.of_forall fun ω ↦ ?_)
  rw [← hB.map_paths]
  exact integral_map (Measurable.of_eval fun j ↦
    Measurable.of_eval fun t ↦ hB.measurable j t).aemeasurable
    (hg.comp_measurable (measurable_const.prodMk measurable_id)).aestronglyMeasurable

end
end MindFormal.BrownianFiltration

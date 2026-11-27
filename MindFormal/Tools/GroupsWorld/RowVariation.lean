import MindFormal.Tools.GroupsWorld.ElementaryVariation
import MindFormal.Tools.GroupsWorld.EnergyStability
import MindFormal.Tools.GroupsWorld.PartitionStability
import StochasticCalculus.QuadraticVariationDensity
set_option linter.style.header false

/-! Quadratic and cross variation of the continuous original countable-row
integrals on their original common filtration. The limits are the actual
integrated loading covariances, by predictable-rectangle density. -/

namespace MindFormal.GroupsWorld
noncomputable section
open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Topology
open ItoFiltration StochasticCalculus

variable {Ω J : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ}

theorem rowCont_quadraticVariation_integrable (hB : BrownianFiltration μ ℱ B)
    (T : ℝ≥0) (f : OriginalRow ℱ μ T J) (t : ℝ≥0) (n : ℕ) :
    Integrable (quadraticVariationApprox (rowCont hB T f) t n) μ := by
  apply integrable_finsetSum
  intro i _
  exact ((rowCont_memLp hB T (uniformPartitionTime t n (i + 1)) f).sub
    (rowCont_memLp hB T (uniformPartitionTime t n i) f)).integrable_sq

variable [Countable J]

theorem rowCont_quadraticVariation (hB : BrownianFiltration μ ℱ B)
    (T : ℝ≥0) (f : OriginalRow ℱ μ T J) (t : ℝ≥0) :
    HasQuadraticVariationInProbabilityAt (rowCont hB T f) μ t (rowEnergyPath f t) := by
  classical
  have hdense : f ∈ closure (Set.range (elementaryRow (ℱ := ℱ) (μ := μ) (J := J) T)) :=
    elementaryRow_denseRange T f
  obtain ⟨u, huRange, hu⟩ := mem_closure_iff_seq_limit.mp hdense
  choose c hc using huRange
  let q : ℕ → Ω → ℝ := fun n ↦ quadraticVariationApprox (rowCont hB T f) t (n + 1)
  let Q : ℕ → ℕ → Ω → ℝ := fun k n ↦
    quadraticVariationApprox (rowCont hB T (u k)) t (n + 1)
  let a : ℕ → ℝ := fun k ↦ ‖f - u k‖ * ‖f + u k‖
  have ha : Tendsto a atTop (𝓝 0) := by
    have hconst : Tendsto (fun _ : ℕ ↦ f) atTop (𝓝 f) := tendsto_const_nhds
    simpa only [a, sub_self, norm_zero, zero_mul] using
      (hconst.sub hu).norm.mul (hconst.add hu).norm
  change TendstoInMeasure μ q atTop (rowEnergyPath f t)
  apply tendstoInMeasure_of_uniform_integral_approx q (rowEnergyPath f t) Q
    (fun k ↦ rowEnergyPath (u k) t) a ha
  · intro k
    exact mul_nonneg (norm_nonneg _) (norm_nonneg _)
  · intro k
    have hk := rowCont_elementary_variation hB (c k) t
    rw [hc k] at hk
    exact hk
  · intro k n
    exact ((rowCont_quadraticVariation_integrable hB T f t (n + 1)).sub
      (rowCont_quadraticVariation_integrable hB T (u k) t (n + 1))).norm
  · intro k n
    simpa only [q, Q, a, Real.norm_eq_abs] using
      rowCont_quadraticVariation_stability hB T t f (u k) (Nat.succ_ne_zero n)
  · intro k
    exact ((rowEnergyPath_integrable (u k) t).sub (rowEnergyPath_integrable f t)).norm
  · intro k
    simpa only [a, Real.norm_eq_abs, abs_sub_comm] using rowEnergyPath_L1_stability f (u k) t

theorem rowCont_crossVariation (hB : BrownianFiltration μ ℱ B)
    (T : ℝ≥0) (f g : OriginalRow ℱ μ T J) (t : ℝ≥0) :
    TendstoInMeasure μ
      (fun n ↦ quadraticCovariationApprox (rowCont hB T f) (rowCont hB T g) t (n + 1))
      atTop (rowCovPath f g t) := by
  have hadd := (rowCont_quadraticVariation hB T (f + g) t).congr
    (fun s ↦ (rowCont_add hB T f g).mono fun _ h ↦ h s) Filter.EventuallyEq.rfl
  have h := tendstoInMeasure_quadraticCovariationApprox
    (fun s ↦ (rowCont_memLp hB T s f).aestronglyMeasurable)
    (fun s ↦ (rowCont_memLp hB T s g).aestronglyMeasurable)
    (rowCont_quadraticVariation hB T f t) (rowCont_quadraticVariation hB T g t) hadd
  apply h.congr_right
  filter_upwards [rowCovPath_polarization f g] with ω hω
  rw [hω t]
  ring

end
end MindFormal.GroupsWorld

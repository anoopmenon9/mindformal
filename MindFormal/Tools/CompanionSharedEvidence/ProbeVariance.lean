import Mathlib.Probability.IdentDistrib
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Tactic

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.CompanionSharedEvidence
noncomputable section
open MeasureTheory ProbabilityTheory Filter Asymptotics Set
open scoped Topology BigOperators

/-- Generator contraction at one checkpoint, with one directional Hessian
contraction per original Brownian source. -/
def diffusionGenerator {J : Type*} [Fintype J] (drift : ℝ) (hessian : J → ℝ) : ℝ :=
  drift + (1/2 : ℝ) * ∑ j, hessian j

def probeGamma {J : Type*} [Fintype J] (direction : J → ℝ) : ℝ := ∑ j, (direction j)^2

/-- The product jet cancels the entire drift and leaves precisely the original
source quadratic coefficient; no zero-drift or centering premise is used. -/
theorem generator_square {J : Type*} [Fintype J] (f drift : ℝ)
    (hessian direction : J → ℝ) :
    diffusionGenerator (2*f*drift) (fun j ↦ 2*(direction j)^2 + 2*f*hessian j) -
      2*f*diffusionGenerator drift hessian = probeGamma direction := by
  simp only [diffusionGenerator, probeGamma, Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

theorem square_loss_decomposition {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {X : Ω → ℝ} (hX : MemLp X 2 μ) (a : ℝ) :
    (∫ ω, (X ω-a)^2 ∂μ) = variance X μ + ((∫ ω, X ω ∂μ)-a)^2 := by
  have h := variance_eq_sub (hX.sub (memLp_const a))
  change variance (fun ω ↦ X ω-a) μ = (∫ ω, (X ω-a)^2 ∂μ) -
    (∫ ω, X ω-a ∂μ)^2 at h
  rw [variance_sub_const hX.aestronglyMeasurable a,
    integral_sub (hX.integrable one_le_two) (integrable_const a), integral_const] at h
  simpa using (eq_add_of_sub_eq h.symm)

/-- A deterministic public record has an attaining mean predictor, and every
record-only real predictor pays exactly its squared displacement from that mean. -/
theorem deterministic_record_risk {Ω R : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {X : Ω → ℝ} (hX : MemLp X 2 μ)
    (record : Ω → R) (r₀ : R) (constant : ∀ᵐ ω ∂μ, record ω = r₀) :
    (∀ a : R → ℝ, (∫ ω, (X ω-a (record ω))^2 ∂μ) =
      variance X μ + ((∫ ω, X ω ∂μ)-a r₀)^2) ∧
    (∫ ω, (X ω-(fun _ : R ↦ ∫ ω, X ω ∂μ) (record ω))^2 ∂μ) = variance X μ ∧
    (∀ a : R → ℝ, variance X μ ≤ ∫ ω, (X ω-a (record ω))^2 ∂μ) := by
  have identity (a : R → ℝ) : (∫ ω, (X ω-a (record ω))^2 ∂μ) =
      variance X μ + ((∫ ω, X ω ∂μ)-a r₀)^2 := by
    rw [integral_congr_ae (constant.mono (fun ω hω ↦ by rw [hω]))]
    exact square_loss_decomposition μ hX _
  refine ⟨identity, ?_, ?_⟩
  · simpa using identity (fun _ ↦ ∫ ω, X ω ∂μ)
  · intro a
    rw [identity a]
    exact le_add_of_nonneg_right (sq_nonneg _)

/-- Independent identically distributed copies have exactly twice the original
variance as their squared difference, before any small-time approximation. -/
theorem independent_copy_loss {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {X Y : Ω → ℝ}
    (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ)
    (independent : IndepFun X Y μ) (same : IdentDistrib X Y μ μ) :
    (∫ ω, (X ω-Y ω)^2 ∂μ) = 2 * variance X μ := by
  have he : (∫ ω, X ω-Y ω ∂μ) = 0 := by
    rw [integral_sub (hX.integrable one_le_two) (hY.integrable one_le_two),
      same.integral_eq, sub_self]
  have hv := variance_eq_sub (hX.sub hY)
  change variance (fun ω ↦ X ω-Y ω) μ = (∫ ω, (X ω-Y ω)^2 ∂μ) -
    (∫ ω, X ω-Y ω ∂μ)^2 at hv
  rw [variance_fun_sub hX hY, independent.covariance_eq_zero hX hY,
    ← same.variance_eq, he] at hv
  simp only [zero_pow (by omega : 2 ≠ 0), mul_zero, sub_zero] at hv
  linarith

/-- The generator-domain hypotheses are the two printed first-order moment
expansions. This subtraction proves the variance expansion rather than assuming
it, using only a right-hand small-time limit. -/
theorem moment_variance_limit (m q : ℝ → ℝ) (f l₁ l₂ : ℝ)
    (mean : Tendsto (fun t ↦ (m t-f)/t) (𝓝[>] 0) (𝓝 l₁))
    (second : Tendsto (fun t ↦ (q t-f^2)/t) (𝓝[>] 0) (𝓝 l₂)) :
    Tendsto (fun t ↦ (q t-(m t)^2)/t) (𝓝[>] 0) (𝓝 (l₂-2*f*l₁)) := by
  have ht : Tendsto (fun t : ℝ ↦ t) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hn : ∀ᶠ t : ℝ in 𝓝[>] 0, t ≠ 0 := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact ne_of_gt ht
  have hm : Tendsto m (𝓝[>] 0) (𝓝 f) := by
    have h := (tendsto_const_nhds (x := f)).add (ht.mul mean)
    simp only [zero_mul, add_zero] at h
    apply h.congr'
    filter_upwards [hn] with t ht
    field_simp
    ring
  have h := second.sub (mean.mul (hm.add_const f))
  have hl : l₂-l₁*(f+f) = l₂-2*f*l₁ := by ring
  rw [hl] at h
  apply h.congr'
  filter_upwards [hn] with t ht
  field_simp
  ring

theorem moment_variance_littleO (m q : ℝ → ℝ) (f l₁ l₂ : ℝ)
    (mean : Tendsto (fun t ↦ (m t-f)/t) (𝓝[>] 0) (𝓝 l₁))
    (second : Tendsto (fun t ↦ (q t-f^2)/t) (𝓝[>] 0) (𝓝 l₂)) :
    (fun t ↦ q t-(m t)^2-t*(l₂-2*f*l₁)) =o[𝓝[>] 0] (fun t ↦ t) := by
  have hn : ∀ᶠ t : ℝ in 𝓝[>] 0, t = 0 → q t-(m t)^2-t*(l₂-2*f*l₁) = 0 := by
    filter_upwards [self_mem_nhdsWithin] with t ht hzero
    exact False.elim ((ne_of_gt ht) hzero)
  apply (isLittleO_iff_tendsto' hn).mpr
  have h := (moment_variance_limit m q f l₁ l₂ mean second).sub_const (l₂-2*f*l₁)
  simp only [sub_self] at h
  apply h.congr'
  filter_upwards [(self_mem_nhdsWithin : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t)] with t ht
  have hn : t ≠ 0 := ne_of_gt ht
  field_simp

/-- The coefficient from any declared private source block is a lower bound.
Positivity requires a nonzero actual probe derivative in one such direction. -/
theorem private_coefficient {J : Type*} [Fintype J] (direction : J → ℝ)
    (privateBlock : Finset J) (j : J) (hj : j ∈ privateBlock) (nonzero : direction j ≠ 0) :
    (∑ k ∈ privateBlock, (direction k)^2) ≤ probeGamma direction ∧
      0 < ∑ k ∈ privateBlock, (direction k)^2 ∧ 0 < probeGamma direction := by
  have hsub : (∑ k ∈ privateBlock, (direction k)^2) ≤ probeGamma direction := by
    apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun k _ _ ↦ sq_nonneg _)
  have hpos : 0 < ∑ k ∈ privateBlock, (direction k)^2 :=
    (sq_pos_of_ne_zero nonzero).trans_le (Finset.single_le_sum (fun k _ ↦ sq_nonneg _) hj)
  exact ⟨hsub, hpos, hpos.trans_le hsub⟩

theorem positive_small_time {v : ℝ → ℝ} {γ : ℝ} (hγ : 0 < γ)
    (limit : Tendsto (fun t ↦ v t/t) (𝓝[>] 0) (𝓝 γ)) :
    ∀ᶠ t in 𝓝[>] 0, 0 < v t := by
  have hv : ∀ᶠ t in 𝓝[>] 0, 0 < v t/t :=
    limit.eventually (eventually_gt_nhds hγ)
  filter_upwards [hv, self_mem_nhdsWithin] with t ht hpos
  exact (div_pos_iff.mp ht).resolve_right (fun h ↦ not_lt_of_ge (le_of_lt hpos) h.2) |>.1

theorem positive_square_difference {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) {X Y : Ω → ℝ} (positive : 0 < ∫ ω, (X ω-Y ω)^2 ∂μ) :
    0 < μ {ω | X ω ≠ Y ω} := by
  by_contra h
  have zero : μ {ω | X ω ≠ Y ω} = 0 := not_lt.mp h |>.antisymm bot_le
  have same : X =ᵐ[μ] Y := ae_iff.mpr zero
  have integral_zero : (∫ ω, (X ω-Y ω)^2 ∂μ) = 0 :=
    integral_eq_zero_of_ae (same.mono (fun ω hω ↦ by
      change (X ω-Y ω)^2 = 0
      rw [hω, sub_self, zero_pow (by omega : 2 ≠ 0)]))
  linarith

/-- Bounded second moment gives the printed finite separation margin.
The positive part makes a vacuous lower moment estimate harmless. -/
theorem bounded_tail_lower {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (Y : Ω → ℝ) (hY : Measurable Y)
    (bounded : ∀ ω, Y ω ∈ Icc (0 : ℝ) 1) {u r : ℝ}
    (_hu : 0 ≤ u) (hu1 : u < 1) (moment : r ≤ ∫ ω, Y ω ∂μ) :
    max 0 (r-u)/(1-u) ≤ μ.real {ω | u < Y ω} := by
  let S := {ω | u < Y ω}
  have hS : MeasurableSet S := measurableSet_lt measurable_const hY
  have hi : Integrable Y μ := by
    apply Integrable.of_bound hY.aestronglyMeasurable 1
    filter_upwards [] with ω
    rw [Real.norm_eq_abs, abs_of_nonneg (bounded ω).1]
    exact (bounded ω).2
  have hbound (ω : Ω) : Y ω ≤ u + S.indicator (fun _ ↦ 1-u) ω := by
    by_cases hs : ω ∈ S
    · rw [indicator_of_mem hs]
      linarith [(bounded ω).2]
    · rw [indicator_of_notMem hs, add_zero]
      exact not_lt.mp hs
  have h := integral_mono_ae hi
    ((integrable_const u).add ((integrable_const (1-u)).indicator hS))
    (ae_of_all _ hbound)
  change (∫ x, Y x ∂μ) ≤ ∫ x, u + S.indicator (fun _ ↦ 1-u) x ∂μ at h
  rw [integral_add (integrable_const u) ((integrable_const (1-u)).indicator hS),
    integral_const, integral_indicator_const _ hS] at h
  simp only [probReal_univ, smul_eq_mul] at h
  have hr : r-u ≤ (1-u)*μ.real S := by nlinarith
  apply (div_le_iff₀ (sub_pos.mpr hu1)).mpr
  rw [max_le_iff]
  exact ⟨mul_nonneg (measureReal_nonneg) (le_of_lt (sub_pos.mpr hu1)), by nlinarith⟩

end
end MindFormal.CompanionSharedEvidence

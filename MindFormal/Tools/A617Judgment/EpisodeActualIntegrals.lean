import MindFormal.Tools.A617Judgment.EpisodeClockMartingale
import MindFormal.Tools.A617Judgment.EpisodeFilterNative
import MindFormal.Tools.A617Judgment.EpisodeAtomicIntegral
import Mathlib.MeasureTheory.Integral.Prod
set_option linter.style.header false

/-! The actual bounded left integrand is measurable. Its reference
integral is a time integral, and its random-measure integral is the
chronological sum of actual marked increments. -/
namespace MindFormal.A617Judgment.Episodes.Clock
noncomputable section
open MeasureTheory Filter Set
open LevyStochCalc.Poisson
open scoped Topology NNReal ENNReal
universe u

variable {M : Type*} [MeasurableSpace M]

theorem reference_past_eq_prod (ρ : Measure M) [SFinite ρ] (t : ℝ) :
    (referenceIntensity ρ).restrict (Euler.past t) = (volume.restrict (Icc 0 t)).prod ρ := by
  rw [referenceIntensity,Euler.past,← Measure.prod_restrict,Measure.restrict_univ,
    Measure.restrict_restrict measurableSet_Iic]
  congr 1
  congr 1
  ext x
  simp [and_comm]


/-- Filtering an additive list is exactly zero extension. -/
theorem sum_map_filter_eq {α : Type*} (es : List α) (p : α → Prop) [DecidablePred p]
    (f : α → ℝ) :
    ((es.filter fun e ↦ p e).map f).sum =
      (es.map (fun e ↦ if p e then f e else 0)).sum := by
  induction es with
  | nil => rfl
  | cons e es ih => by_cases he : p e <;> simp [he,ih]

namespace Corrector
variable {I : Type u} [Fintype I] [DecidableEq I] [MeasurableSpace I] [MeasurableSingletonClass I]
  [TopologicalSpace I] [DiscreteTopology I]

theorem leftIntegrand_tendsto (c : Corrector I) (ω : Space (I → I)) (z : ℝ × (I → I)) :
    Tendsto (fun n : ℕ ↦ markedStep (fun m ↦ c.coefficient m ω) c.H (n+1) z)
      atTop (𝓝 (c.leftIntegrand ω z)) :=
  markedStep_tendsto_windowed _ _ c.H_pos
    (fun z _ ↦ jumpObservable_tendsto_left c.p c.ν c.rate c.A c.K c.H c.initial z.2 ω z.1) z

omit [DecidableEq I] in
theorem leftIntegrand_measurable (c : Corrector I) (ω : Space (I → I)) :
    Measurable (c.leftIntegrand ω) := by
  classical
  exact measurable_of_tendsto_metrizable
    (fun n ↦ markedStep_measurable (fun m ↦ c.coefficient m ω) c.H (n+1))
    (tendsto_pi_nhds.mpr (c.leftIntegrand_tendsto ω))

omit [DecidableEq I] in
theorem leftIntegrand_bound (c : Corrector I) (ω : Space (I → I)) (z : ℝ × (I → I)) :
    |c.leftIntegrand ω z| ≤ c.B := by
  classical
  apply le_of_tendsto (c.leftIntegrand_tendsto ω z).abs
  exact Filter.Eventually.of_forall fun n ↦
    markedStep_bound _ c.H_pos (Nat.succ_pos n) c.B_nonneg
      (fun m t ↦ c.coefficient_bound m ω t) z

omit [DecidableEq I] in
theorem leftIntegrand_integrable (c : Corrector I) (ω : Space (I → I))
    (μ : Measure (ℝ × (I → I))) [IsFiniteMeasure μ] :
    Integrable (c.leftIntegrand ω) μ :=
  (integrable_const c.B).mono' (c.leftIntegrand_measurable ω).aestronglyMeasurable
    (Filter.Eventually.of_forall fun z ↦ c.leftIntegrand_bound ω z)

omit [DecidableEq I] [TopologicalSpace I] [DiscreteTopology I]
  [MeasurableSpace I] [MeasurableSingletonClass I] in
theorem leftIntegrand_native (c : Corrector I) (ω : Space (I → I)) (hω : Simple ω)
    {t : ℝ} (ht : t ∈ Ioc 0 c.H) (m : I → I) :
    c.leftIntegrand ω (t,m) = Quadratic.markJump c.p c.ν c.rate c.A
      (world ω c.K c.initial) (FiniteJumps.before c.initial (schedule ω c.K) t) t m := by
  unfold leftIntegrand windowed
  rw [Set.indicator_of_mem (Set.mk_mem_prod ht (Set.mem_univ m))]
  exact leftJumpObservable_native c.p c.ν c.rate c.A c.K c.H c.initial ω hω ht.1.le ht.2 m

omit [DecidableEq I] in
theorem reference_integral_native (c : Corrector I) (q : ℝ≥0) (ρ : Measure (I → I))
    [IsProbabilityMeasure ρ] (ω : Space (I → I)) (hω : Simple ω)
    {t : ℝ} (ht0 : 0 ≤ t) (htH : t ≤ c.H) :
    (∫ z, c.leftIntegrand ω z ∂(referenceIntensity (intensity q ρ)).restrict (Euler.past t)) =
      (q : ℝ)*(∫ s in 0..t, ∫ m, Quadratic.markJump c.p c.ν c.rate c.A
        (world ω c.K c.initial) (FiniteJumps.before c.initial (schedule ω c.K) s) s m ∂ρ) := by
  have hi := c.leftIntegrand_integrable ω
    ((referenceIntensity (intensity q ρ)).restrict (Euler.past t))
  rw [reference_past_eq_prod] at hi ⊢
  rw [integral_prod _ hi,integral_Icc_eq_integral_Ioc]
  have he : (∫ s in Ioc 0 t, ∫ m, c.leftIntegrand ω (s,m) ∂intensity q ρ) =
      ∫ s in Ioc 0 t, (q : ℝ)*(∫ m, Quadratic.markJump c.p c.ν c.rate c.A
        (world ω c.K c.initial) (FiniteJumps.before c.initial (schedule ω c.K) s) s m ∂ρ) := by
    apply setIntegral_congr_fun measurableSet_Ioc
    intro s hs
    dsimp only
    unfold intensity
    rw [integral_smul_measure]
    simp only [ENNReal.coe_toReal,smul_eq_mul]
    congr 1
    exact integral_congr_ae (Filter.Eventually.of_forall fun m ↦
      c.leftIntegrand_native ω hω ⟨hs.1,hs.2.trans htH⟩ m)
  rw [he,integral_const_mul,← intervalIntegral.integral_of_le ht0]


omit [DecidableEq I] [TopologicalSpace I] [DiscreteTopology I] in
theorem random_integral_native (c : Corrector I) (ω : Space (I → I)) (hω : Simple ω)
    {t : ℝ} (htH : t ≤ c.H) :
    (∫ z, c.leftIntegrand ω z ∂(superposition ω).restrict (Euler.past t)) =
      FiniteJumps.jumpSum (Quadratic.path c.p c.ν c.rate c.A (world ω c.K c.initial))
        c.initial ((schedule ω c.K).filter fun e ↦ e.1 ≤ t) := by
  classical
  rw [integral_clock_schedule ω hω.1 (htH.trans_lt c.H_lt_K),
    ← sum_map_filter_eq]
  rw [FiniteJumps.jumpSum_actual _ _ _ ((schedule_strict ω hω c.K).filter _)]
  congr 1
  apply List.map_congr_left
  intro e he
  obtain ⟨hes,het⟩ := List.mem_filter.1 he
  have het' : e.1 ≤ t := of_decide_eq_true het
  rw [c.leftIntegrand_native ω hω
    ⟨schedule_positive ω hω c.K e hes,het'.trans htH⟩ e.2]
  rw [FiniteJumps.before_filter c.initial (schedule ω c.K) het']
  rfl

end Corrector
end
end MindFormal.A617Judgment.Episodes.Clock

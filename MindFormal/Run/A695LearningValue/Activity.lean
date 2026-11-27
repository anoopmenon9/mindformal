import MindFormal.Run.A630TwoRaces.Variation

set_option linter.style.header false
set_option linter.unusedFintypeInType false

namespace MindFormal.A695LearningValue
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory GroupsWorld ItoFiltration
open CountableScopeRepair
open scoped NNReal ENNReal
attribute [local instance] Classical.decEq Classical.propDecidable

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A] [Fintype J]
  {N n : A → ℕ} {V Λ : A → Type*}
  [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)

/-- Pathwise flatness forces the original activity loading to vanish on
the interval. C2 excludes this, with no conditioning on a future event. -/
theorem activity_not_flat (a : A) (i : Fin (N a))
    (u v : ℝ≥0) (huv : u < v) :
    ∀ᵐ ω ∂μ, ∀ z : ℝ, ¬∀ t ∈ Icc u v,
      mindActivity (E.observed.path a t ω) i = z := by
  let c : CoordinateIndex (Fin (N a)) (n a) (V a) (Λ a) := .inr (.inl i)
  let b : CoordinateIndex (Fin (N a)) (n a) (V a) (Λ a) → ℝ := Pi.single c 1
  have hμ : MathFin.ItoIntegralL2.timeMeasure.restrict (Ioc u v) ≠ 0 := by
    intro hz
    have he := congrArg (fun m : Measure ℝ≥0 ↦ m univ) hz
    rw [Measure.restrict_apply_univ, MathFin.ItoIntegralL2.timeMeasure_Ioc] at he
    change ENNReal.ofReal ((v : ℝ) - u) = 0 at he
    exact (ENNReal.ofReal_pos.mpr
      (sub_pos.mpr (show (u : ℝ) < v from huv))).ne' he
  have : NeBot (ae (MathFin.ItoIntegralL2.timeMeasure.restrict (Ioc u v))) :=
    MeasureTheory.ae_neBot.mpr hμ
  filter_upwards [A630TwoRaces.flat_read_loading_zero E a b u v,
    E.observed.physical] with ω hz hp z hc
  have hr : ∀ t ∈ Icc u v,
      CompleteProjection.read E a b t ω = CompleteProjection.read E a b u ω := by
    intro t ht
    simpa [CompleteProjection.read, b, Pi.single_apply, c, mindActivity] using
      (hc t ht).trans (hc u ⟨le_rfl, huv.le⟩).symm
  obtain ⟨t, ht, hm⟩ := ((hz hr).and (ae_restrict_mem measurableSet_Ioc)).exists
  have ha : (E.observed.path a t ω, E.observed.input t ω a,
      E.observed.rawMode t ω a) ∈ instanceArgumentDomain :=
    ⟨hp a t, E.observed.input_nonnegative t ω a, E.observed.rawMode_binary t ω a⟩
  apply (E.admitted a).activity_noise_present _ ha i
  funext j
  simpa [CompleteProjection.loading, b, c, Pi.single_apply] using ht j

/-- Countable rational intervals give one event for every interval, including
intervals selected after observing the trajectory. -/
theorem activity_no_flat_intervals (a : A) (i : Fin (N a)) :
    ∀ᵐ ω ∂μ, ∀ u v : ℝ≥0, u < v → ∀ z : ℝ,
      ¬∀ t ∈ Icc u v, mindActivity (E.observed.path a t ω) i = z := by
  have hr (p q : ℚ) : ∀ᵐ ω ∂μ,
      (p : ℝ).toNNReal < (q : ℝ).toNNReal → ∀ z : ℝ,
        ¬∀ t ∈ Icc (p : ℝ).toNNReal (q : ℝ).toNNReal,
          mindActivity (E.observed.path a t ω) i = z := by
    by_cases h : (p : ℝ).toNNReal < (q : ℝ).toNNReal
    · exact (activity_not_flat E a i _ _ h).mono fun _ hω _ ↦ hω
    · exact .of_forall fun _ h' ↦ (h h').elim
  filter_upwards [ae_all_iff.mpr fun p ↦ ae_all_iff.mpr fun q ↦ hr p q]
    with ω h u v huv z hc
  obtain ⟨p, hup, hpv⟩ := exists_rat_btwn (show (u : ℝ) < v from huv)
  obtain ⟨q, hpq, hqv⟩ := exists_rat_btwn hpv
  have hp : 0 ≤ (p : ℝ) := u.coe_nonneg.trans hup.le
  have hq : 0 ≤ (q : ℝ) := hp.trans hpq.le
  have hup' : u ≤ (p : ℝ).toNNReal := by
    change (u : ℝ) ≤ ((p : ℝ).toNNReal : ℝ)
    simpa only [Real.coe_toNNReal _ hp] using hup.le
  have hpq' : (p : ℝ).toNNReal < (q : ℝ).toNNReal := by
    change ((p : ℝ).toNNReal : ℝ) < ((q : ℝ).toNNReal : ℝ)
    simpa only [Real.coe_toNNReal _ hp, Real.coe_toNNReal _ hq] using hpq
  have hqv' : (q : ℝ).toNNReal ≤ v := by
    change ((q : ℝ).toNNReal : ℝ) ≤ (v : ℝ)
    simpa only [Real.coe_toNNReal _ hq] using hqv.le
  exact h p q hpq' z fun t ht ↦ hc t ⟨hup'.trans ht.1, ht.2.trans hqv'⟩

/-- Every positive D4 rate has strictly positive activity forcing on every
positive interval, on the same probability-one event. -/
theorem activity_trace_forcing_positive (a : A) (i : Fin (N a)) :
    ∀ᵐ ω ∂μ, ∀ u v : ℝ≥0, u < v → ∀ lam : ℝ, 0 < lam →
      0 < lam * ∫ s in (u : ℝ)..(v : ℝ),
        Real.exp (-lam * ((v : ℝ) - s)) *
          mindActivity (E.observed.path a s.toNNReal ω) i := by
  filter_upwards [activity_no_flat_intervals E a i, E.observed.physical]
    with ω hz hp u v huv lam hlam
  have hc : Continuous (fun s : ℝ ↦
      mindActivity (E.observed.path a s.toNNReal ω) i) :=
    ((continuous_apply _).comp (E.observed.continuous a ω)).comp
      continuous_real_toNNReal
  have he : ∃ t ∈ Icc u v, 0 < mindActivity (E.observed.path a t ω) i := by
    by_contra! he
    exact hz u v huv 0 fun t ht ↦ le_antisymm (he t ht) ((hp a t).1 i)
  apply mul_pos hlam
  apply intervalIntegral.integral_pos (show (u : ℝ) < (v : ℝ) from huv)
    (hfc := (by fun_prop : Continuous (fun s : ℝ ↦
      Real.exp (-lam * ((v : ℝ) - s)) *
        mindActivity (E.observed.path a s.toNNReal ω) i)).continuousOn)
  · intro s _
    exact mul_nonneg (Real.exp_pos _).le ((hp a s.toNNReal).1 i)
  · obtain ⟨t, ht, htpos⟩ := he
    refine ⟨t, ⟨ht.1, ht.2⟩, ?_⟩
    simpa only [Real.toNNReal_coe] using mul_pos (Real.exp_pos
      (-lam * ((v : ℝ) - t))) htpos

end
end MindFormal.A695LearningValue

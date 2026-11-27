import MindFormal.Tools.A617Judgment.EpisodeAdapted
import MindFormal.Tools.A617Judgment.EpisodeFilters
set_option linter.style.header false

/-! Causal exponential filters of the constructed episode process are
continuous and progressively measurable. No adaptedness is postulated
for the filtered state. -/
namespace MindFormal.A617Judgment.Episodes
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open LevyStochCalc.Probability
open scoped Topology NNReal

section Filter
variable {Ω : Type*} [mΩ : MeasurableSpace Ω]

theorem continuous_nonneg_clamp (f : ℝ → ℝ)
    (hf : ∀ H, 0 ≤ H → ContinuousOn f (Icc 0 H)) :
    Continuous (fun t ↦ f (max t 0)) := by
  apply continuous_iff_continuousAt.mpr
  intro t
  have hc : ContinuousOn (fun s ↦ f (max s 0)) (Icc (t-1) (t+1)) := by
    apply (hf (max (t+1) 0) (le_max_right _ _)).comp
      (continuous_id.max continuous_const).continuousOn
    intro s hs
    exact ⟨le_max_right _ _,max_le_max hs.2 le_rfl⟩
  exact hc.continuousAt (Icc_mem_nhds (by linarith) (by linarith))

def causalFilter (rate : ℝ) (signal : Ω → ℝ → ℝ) (ω : Ω) (t : ℝ) : ℝ :=
  expConv rate 0 (signal ω) (max t 0)

omit mΩ in
theorem causalFilter_continuous (rate : ℝ) (signal : Ω → ℝ → ℝ)
    (hs : ∀ ω H, 0 ≤ H → IntervalIntegrable (signal ω) volume 0 H) (ω : Ω) :
    Continuous (causalFilter rate signal ω) :=
  continuous_nonneg_clamp _ (fun H hH ↦ by
    simpa only [uIcc_of_le hH] using
      (expConv_integral (ν := rate) (x₀ := 0) hH (hs ω H hH)).1.continuousOn)

theorem causalFilter_adapted {ℱ : Filtration ℝ mΩ} {signal : Ω → ℝ → ℝ}
    (hs : ProgressivelyMeasurable ℱ signal) (rate t : ℝ) :
    Measurable[ℱ t] (fun ω ↦ causalFilter rate signal ω t) := by
  by_cases ht : t ≤ 0
  · simp only [causalFilter,max_eq_right ht,expConv_zero]
    exact measurable_const
  · have ht' := (not_le.mp ht).le
    have he : ProgressivelyMeasurable ℱ (fun _ s ↦ Real.exp (rate*s)) :=
      progressivelyMeasurable_of_rightContinuous (fun _ ↦ measurable_const)
        (fun _ _ ↦ (show Continuous (fun s : ℝ ↦ Real.exp (rate*s)) from by
          fun_prop).continuousAt.continuousWithinAt)
    have hi := (he.mul hs).stronglyMeasurable_setIntegral measurableSet_Ioc
      (show Ioc 0 t ⊆ Iic t from fun _ h ↦ h.2) volume
    simp only [causalFilter,max_eq_left ht',expConv,zero_add,
      intervalIntegral.integral_of_le ht']
    exact measurable_const.mul (measurable_const.mul hi.measurable)

theorem causalFilter_progressive {ℱ : Filtration ℝ mΩ} {signal : Ω → ℝ → ℝ}
    (hs : ProgressivelyMeasurable ℱ signal)
    (hi : ∀ ω H, 0 ≤ H → IntervalIntegrable (signal ω) volume 0 H) (rate : ℝ) :
    ProgressivelyMeasurable ℱ (causalFilter rate signal) :=
  progressivelyMeasurable_of_rightContinuous (causalFilter_adapted hs rate)
    (fun ω _ ↦ (causalFilter_continuous rate signal hi ω).continuousAt.continuousWithinAt)
end Filter

namespace Clock
universe u
variable {I : Type u} [Finite I] [MeasurableSpace I]
  [MeasurableSingletonClass I] [TopologicalSpace I] [DiscreteTopology I]

theorem stoppedSignal_progressive (q : ℝ≥0) (ρ : Measure (I → I)) [IsProbabilityMeasure ρ]
    {K : ℕ} {H : ℝ} (hH : 0 < H) (hHK : H < K) (initial i : I) (A : ℝ) :
    ProgressivelyMeasurable (filtration q ρ)
      (fun ω t ↦ portSignal A (fun s ↦ stoppedWorld K H initial s ω) i t) := by
  classical
  let f : I → ℝ := fun s ↦ if s = i then A else 0
  have hfm : Measurable f := measurable_of_countable _
  have hfc : Continuous f := continuous_of_discreteTopology
  have he : (fun ω t ↦ portSignal A (fun s ↦ stoppedWorld K H initial s ω) i t) =
      (fun ω t ↦ f (stoppedWorld K H initial t ω)) := by
    funext ω t
    by_cases h : stoppedWorld K H initial t ω = i <;> simp [portSignal,f,h]
  rw [he]
  apply progressivelyMeasurable_of_rightContinuous
  · intro t
    exact hfm.comp (stoppedWorld_adapted q ρ hH hHK initial t)
  · intro ω t
    exact ((stoppedWorld_cadlag K H initial ω).isRightContinuous.continuous_comp hfc) t

omit [TopologicalSpace I] [DiscreteTopology I] in
theorem stoppedWorld_time_measurable (K : ℕ) (H : ℝ) (initial : I) (ω : Space (I → I)) :
    Measurable (fun t ↦ stoppedWorld K H initial t ω) := by
  classical
  by_cases hω : Simple ω
  · simpa only [stoppedWorld,ite_eq_left hω] using
      FiniteJumps.measurable_through initial ((schedule ω K).filter fun e ↦ decide (e.1 ≤ H))
  · simpa only [stoppedWorld,ite_eq_right hω] using
      (measurable_const : Measurable (fun _ : ℝ ↦ initial))

theorem stoppedX_progressive (q : ℝ≥0) (ρ : Measure (I → I)) [IsProbabilityMeasure ρ]
    {K : ℕ} {H : ℝ} (hH : 0 < H) (hHK : H < K) (initial i : I) (ν A : ℝ) :
    ProgressivelyMeasurable (filtration q ρ)
      (causalFilter ν (fun ω t ↦ portSignal A (fun s ↦ stoppedWorld K H initial s ω) i t)) := by
  apply causalFilter_progressive (stoppedSignal_progressive q ρ hH hHK initial i A)
  intro ω T _
  exact portSignal_integrable A _
    (fun j ↦ (stoppedWorld_time_measurable K H initial ω) (measurableSet_singleton j)) i 0 T

end Clock
end
end MindFormal.A617Judgment.Episodes

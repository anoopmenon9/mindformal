import MindFormal.Tools.GroupsWorld.FiniteCalculus
import MindFormal.Tools.ReflectedProcess
set_option linter.style.header false

/-! Actual adapted state exits and compact derivative bounds. The initial
state is localized on an event known at time zero, so unbounded entering
states do not leave an unproved global derivative bound. -/

namespace MindFormal.GroupsWorld
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology
open ItoFiltration

variable {Ω I : Type*} [Fintype I]

def stateInitialBall (X : ℝ≥0 → Ω → I → ℝ) (R : ℝ≥0) : Set Ω :=
  {ω | ‖X 0 ω‖ ≤ R}

def stateLocalization (X : ℝ≥0 → Ω → I → ℝ) (R : ℝ≥0) : ℝ≥0 → Ω → I → ℝ :=
  fun s ↦ (stateInitialBall X R).indicator (stoppedProcess X (exitTime X R) s)

theorem stateLocalization_continuous {X : ℝ≥0 → Ω → I → ℝ}
    (hc : ∀ ω, Continuous fun s ↦ X s ω) (R : ℝ≥0) (ω : Ω) :
    Continuous fun s ↦ stateLocalization X R s ω := by
  by_cases hω : ω ∈ stateInitialBall X R
  · convert (hc ω).comp (continuous_untopA_min (exitTime X R ω)) using 1
    funext s
    rw [stateLocalization, indicator_of_mem hω]
    rfl
  · simpa only [stateLocalization, indicator_of_notMem hω] using
      (continuous_const : Continuous fun _ : ℝ≥0 ↦ (0 : I → ℝ))

theorem stateLocalization_norm_le {X : ℝ≥0 → Ω → I → ℝ}
    (hc : ∀ ω, Continuous fun s ↦ X s ω) (R : ℝ≥0) (s : ℝ≥0) (ω : Ω) :
    ‖stateLocalization X R s ω‖ ≤ R := by
  by_cases hω : ω ∈ stateInitialBall X R
  · rw [stateLocalization, indicator_of_mem hω]
    have hb (r : ℝ≥0) (hr : (r : WithTop ℝ≥0) ≤ exitTime X R ω) : ‖X r ω‖ ≤ R := by
      by_cases hr0 : r = 0
      · subst r
        exact hω
      · exact norm_le_of_le_exitTime (hc ω) (pos_iff_ne_zero.mpr hr0) hr
    cases he : exitTime X R ω with
    | top =>
      simpa only [stoppedProcess, he, min_top_right,
        WithTop.untopA_eq_untop WithTop.coe_ne_top, WithTop.untop_coe] using
          hb s (by rw [he]; exact le_top)
    | coe r =>
      have hr : ((min s r : ℝ≥0) : WithTop ℝ≥0) ≤ exitTime X R ω := by
        rw [he]
        exact WithTop.coe_le_coe.mpr (min_le_right _ _)
      simpa only [stoppedProcess, he, ← WithTop.coe_min,
        WithTop.untopA_eq_untop WithTop.coe_ne_top, WithTop.untop_coe] using hb (min s r) hr
  · simp only [stateLocalization, indicator_of_notMem hω, norm_zero]
    exact R.coe_nonneg

theorem eventually_stateLocalization_eq {X : ℝ≥0 → Ω → I → ℝ} {ω : Ω}
    (hc : Continuous fun s ↦ X s ω) (T : ℝ≥0) :
    ∀ᶠ n : ℕ in atTop, ∀ s ≤ T, stateLocalization X n s ω = X s ω := by
  filter_upwards [eventually_lt_exitTime hc T] with n hn s hs
  have hω : ω ∈ stateInitialBall X n :=
    (norm_lt_of_lt_exitTime hc ((WithTop.coe_le_coe.mpr (bot_le : (0 : ℝ≥0) ≤ T)).trans_lt hn)).le
  rw [stateLocalization, indicator_of_mem hω,
    stoppedProcess_eq_of_le ((WithTop.coe_le_coe.mpr hs).trans hn.le)]

variable [mΩ : MeasurableSpace Ω] {ℱ : Filtration ℝ≥0 mΩ}

theorem measurableSet_stateInitialBall {X : ℝ≥0 → Ω → I → ℝ}
    (ha : StronglyAdapted ℱ X) (R : ℝ≥0) : MeasurableSet[ℱ 0] (stateInitialBall X R) := by
  let : MeasurableSpace Ω := ℱ 0
  exact measurableSet_le (ha 0).measurable.norm measurable_const

theorem stateLocalization_adapted {X : ℝ≥0 → Ω → I → ℝ}
    (ha : StronglyAdapted ℱ X) (hc : ∀ ω, Continuous fun s ↦ X s ω) (R : ℝ≥0) :
    StronglyAdapted ℱ (stateLocalization X R) := by
  have hs := ha.stoppedProcess hc (isStoppingTime_exitTime ha hc R)
  intro s
  exact (hs s).indicator (ℱ.mono bot_le _ (measurableSet_stateInitialBall ha R))

theorem stateLocalization_predictable {X : ℝ≥0 → Ω → I → ℝ}
    (ha : StronglyAdapted ℱ X) (hc : ∀ ω, Continuous fun s ↦ X s ω) (R : ℝ≥0) :
    IsStronglyPredictable ℱ (stateLocalization X R) :=
  (stateLocalization_adapted ha hc R).isStronglyPredictable_of_leftContinuous
    fun ω _ ↦ (stateLocalization_continuous hc R ω).continuousWithinAt

end
end MindFormal.GroupsWorld

import MindFormal.Tools.A617Judgment.EpisodeProgressive
set_option linter.style.header false

/-! The two zero-start filters of the actual stopped episode world.
They retain their convolution identities, bounds and progressive
measurability on the clock probability space. -/
namespace MindFormal.A617Judgment.Episodes.Clock
noncomputable section
open MeasureTheory ProbabilityTheory Set
open LevyStochCalc.Probability
open scoped NNReal Topology
universe u
variable {I : Type u}

def filterX (ν A : ℝ) (K : ℕ) (H : ℝ) (initial i : I) : Space (I → I) → ℝ → ℝ :=
  causalFilter ν (fun ω t ↦ portSignal A (fun s ↦ stoppedWorld K H initial s ω) i t)

def filterR (ν rate A : ℝ) (K : ℕ) (H : ℝ) (initial i : I) : Space (I → I) → ℝ → ℝ :=
  causalFilter rate (filterX ν A K H initial i)

theorem filterX_eq (ν A : ℝ) (K : ℕ) (H : ℝ) (initial i : I)
    (ω : Space (I → I)) {t : ℝ} (ht : 0 ≤ t) :
    filterX ν A K H initial i ω t =
      baselineX ν A (fun s ↦ stoppedWorld K H initial s ω) i t := by
  simp only [filterX,causalFilter,baselineX,max_eq_left ht]

theorem filterR_eq (ν rate A : ℝ) (K : ℕ) (H : ℝ) (initial i : I)
    (ω : Space (I → I)) (t : ℝ) :
    filterR ν rate A K H initial i ω t =
      baselineR ν rate A (fun s ↦ stoppedWorld K H initial s ω) i (max t 0) := by
  unfold filterR causalFilter baselineR expConv
  congr 2
  congr 1
  apply intervalIntegral.integral_congr
  intro s hs
  rw [uIcc_of_le (le_max_right t 0)] at hs
  dsimp only
  rw [filterX_eq ν A K H initial i ω hs.1]

variable [Finite I] [MeasurableSpace I] [MeasurableSingletonClass I]

theorem filterX_continuous (ν A : ℝ) (K : ℕ) (H : ℝ) (initial i : I)
    (ω : Space (I → I)) : Continuous (filterX ν A K H initial i ω) := by
  apply causalFilter_continuous
  intro ω T _
  exact portSignal_integrable A _
    (fun j ↦ stoppedWorld_time_measurable K H initial ω (measurableSet_singleton j)) i 0 T

theorem filterR_continuous (ν rate A : ℝ) (K : ℕ) (H : ℝ) (initial i : I)
    (ω : Space (I → I)) : Continuous (filterR ν rate A K H initial i ω) := by
  apply causalFilter_continuous
  intro ω T _
  exact (filterX_continuous ν A K H initial i ω).intervalIntegrable 0 T

theorem filterX_bounds {ν A : ℝ} (hν : 0 < ν) (hA : 0 ≤ A)
    (K : ℕ) (H : ℝ) (initial i : I) (ω : Space (I → I)) (t : ℝ) :
    0 ≤ filterX ν A K H initial i ω t ∧ filterX ν A K H initial i ω t ≤ A := by
  apply baselineX_bounds hν hA (le_max_right t 0)
    (fun s ↦ stoppedWorld K H initial s ω)
    (fun j ↦ stoppedWorld_time_measurable K H initial ω (measurableSet_singleton j)) i

theorem filterR_bounds {ν rate A : ℝ} (hν : 0 < ν) (hrate : 0 < rate) (hA : 0 ≤ A)
    (K : ℕ) (H : ℝ) (initial i : I) (ω : Space (I → I)) (t : ℝ) :
    0 ≤ filterR ν rate A K H initial i ω t ∧ filterR ν rate A K H initial i ω t ≤ A := by
  rw [filterR_eq]
  exact baselineR_bounds hν hrate hA (le_max_right t 0)
    (fun s ↦ stoppedWorld K H initial s ω)
    (fun j ↦ stoppedWorld_time_measurable K H initial ω (measurableSet_singleton j)) i

variable [TopologicalSpace I] [DiscreteTopology I]

theorem filterX_progressive (q : ℝ≥0) (ρ : Measure (I → I)) [IsProbabilityMeasure ρ]
    {K : ℕ} {H : ℝ} (hH : 0 < H) (hHK : H < K) (initial i : I) (ν A : ℝ) :
    ProgressivelyMeasurable (filtration q ρ) (filterX ν A K H initial i) :=
  stoppedX_progressive q ρ hH hHK initial i ν A

theorem filterR_progressive (q : ℝ≥0) (ρ : Measure (I → I)) [IsProbabilityMeasure ρ]
    {K : ℕ} {H : ℝ} (hH : 0 < H) (hHK : H < K) (initial i : I) (ν rate A : ℝ) :
    ProgressivelyMeasurable (filtration q ρ) (filterR ν rate A K H initial i) := by
  apply causalFilter_progressive (filterX_progressive q ρ hH hHK initial i ν A)
  intro ω T _
  exact (filterX_continuous ν A K H initial i ω).intervalIntegrable 0 T

end
end MindFormal.A617Judgment.Episodes.Clock

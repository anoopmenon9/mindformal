import MindFormal.Tools.A617Judgment.EpisodeFilteredPath
import MindFormal.Tools.A617Judgment.EpisodeBound
set_option linter.style.header false

/-! The computed polynomial correctors on the actual episode and filter
paths. Their regularity and uniform bounds follow from their coefficients. -/
namespace MindFormal.A617Judgment.Episodes
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set Finset
open LevyStochCalc.Probability
open scoped Topology NNReal BigOperators

section CadlagSum
variable {J : Type*}
theorem cadlag_finset_sum (s : Finset J) (f : J → ℝ → ℝ)
    (hf : ∀ j ∈ s, IsCadlag (f j)) : IsCadlag (fun t ↦ ∑ j ∈ s, f j t) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert j s hj ih =>
    simp only [Finset.sum_insert hj]
    exact (hf j (Finset.mem_insert_self j s)).add
      (ih (fun k hk ↦ hf k (Finset.mem_insert_of_mem hk)))
end CadlagSum

namespace Quadratic
variable {I : Type*} [Fintype I]

theorem measurable_eval {Ω : Type*} [MeasurableSpace Ω]
    [MeasurableSpace I] [MeasurableSingletonClass I]
    (p : Quadratic I) (world : Ω → I) (x r : I → Ω → ℝ)
    (hw : Measurable world) (hx : ∀ i, Measurable (x i)) (hr : ∀ i, Measurable (r i)) :
    Measurable (fun ω ↦ eval p (world ω) (fun i ↦ x i ω) (fun i ↦ r i ω)) := by
  have hc : ∀ c : I → ℝ, Measurable (fun ω ↦ c (world ω)) :=
    fun c ↦ (measurable_of_countable c).comp hw
  unfold eval
  fun_prop

theorem cadlag_eval [TopologicalSpace I] [DiscreteTopology I]
    (p : Quadratic I) (world : ℝ → I) (x r : I → ℝ → ℝ)
    (hw : IsCadlag world) (hx : ∀ i, IsCadlag (x i)) (hr : ∀ i, IsCadlag (r i)) :
    IsCadlag (fun t ↦ eval p (world t) (fun i ↦ x i t) (fun i ↦ r i t)) := by
  have hc : ∀ c : I → ℝ, IsCadlag (fun t ↦ c (world t)) :=
    fun _ ↦ hw.continuous_comp continuous_of_discreteTopology
  unfold eval
  apply IsCadlag.add
  · apply IsCadlag.add
    · apply IsCadlag.add
      · apply IsCadlag.add
        · exact (hc p.c).add (cadlag_finset_sum _ _ (fun i _ ↦ (hc (p.x i)).mul (hx i)))
        · exact cadlag_finset_sum _ _ (fun i _ ↦ (hc (p.r i)).mul (hr i))
      · exact cadlag_finset_sum _ _ (fun i _ ↦ cadlag_finset_sum _ _
          (fun j _ ↦ ((hc (p.xx i j)).mul (hx i)).mul (hx j)))
    · exact cadlag_finset_sum _ _ (fun i _ ↦ cadlag_finset_sum _ _
        (fun j _ ↦ ((hc (p.rx i j)).mul (hr i)).mul (hx j)))
  · exact cadlag_finset_sum _ _ (fun i _ ↦ cadlag_finset_sum _ _
      (fun j _ ↦ ((hc (p.rr i j)).mul (hr i)).mul (hr j)))
end Quadratic

namespace Clock
universe u
variable {I : Type u} [Fintype I] [MeasurableSpace I] [MeasurableSingletonClass I]

def observable (p : Quadratic I) (ν rate A : ℝ) (K : ℕ) (H : ℝ)
    (initial : I) (mark : I → I) (ω : Space (I → I)) (t : ℝ) : ℝ :=
  p.eval (mark (stoppedWorld K H initial t ω))
    (fun i ↦ filterX ν A K H initial i ω t)
    (fun i ↦ filterR ν rate A K H initial i ω t)

def jumpObservable (p : Quadratic I) (ν rate A : ℝ) (K : ℕ) (H : ℝ)
    (initial : I) (mark : I → I) (ω : Space (I → I)) (t : ℝ) : ℝ :=
  observable p ν rate A K H initial mark ω t-observable p ν rate A K H initial id ω t

theorem observable_bound (p : Quadratic I) {ν rate A : ℝ}
    (hν : 0 < ν) (hrate : 0 < rate) (hA : 0 ≤ A) (K : ℕ) (H : ℝ)
    (initial : I) (mark : I → I) (ω : Space (I → I)) (t : ℝ) :
    |observable p ν rate A K H initial mark ω t| ≤ p.bound A := by
  apply p.eval_le_bound hA
  · intro i
    rw [abs_of_nonneg (filterX_bounds hν hA K H initial i ω t).1]
    exact (filterX_bounds hν hA K H initial i ω t).2
  · intro i
    rw [abs_of_nonneg (filterR_bounds hν hrate hA K H initial i ω t).1]
    exact (filterR_bounds hν hrate hA K H initial i ω t).2

theorem jumpObservable_bound (p : Quadratic I) {ν rate A : ℝ}
    (hν : 0 < ν) (hrate : 0 < rate) (hA : 0 ≤ A) (K : ℕ) (H : ℝ)
    (initial : I) (mark : I → I) (ω : Space (I → I)) (t : ℝ) :
    |jumpObservable p ν rate A K H initial mark ω t| ≤ 2*p.bound A := by
  unfold jumpObservable
  exact (abs_sub _ _).trans (by
    have h1 := observable_bound p hν hrate hA K H initial mark ω t
    have h2 := observable_bound p hν hrate hA K H initial id ω t
    linarith)

variable [TopologicalSpace I] [DiscreteTopology I]

theorem observable_cadlag (p : Quadratic I) (ν rate A : ℝ) (K : ℕ) (H : ℝ)
    (initial : I) (mark : I → I) (ω : Space (I → I)) :
    IsCadlag (observable p ν rate A K H initial mark ω) := by
  apply Quadratic.cadlag_eval
  · exact (stoppedWorld_cadlag K H initial ω).continuous_comp continuous_of_discreteTopology
  · intro i
    exact (filterX_continuous ν A K H initial i ω).isCadlag
  · intro i
    exact (filterR_continuous ν rate A K H initial i ω).isCadlag

theorem observable_progressive (q : ℝ≥0) (ρ : Measure (I → I)) [IsProbabilityMeasure ρ]
    {K : ℕ} {H : ℝ} (hH : 0 < H) (hHK : H < K) (initial : I)
    (p : Quadratic I) (ν rate A : ℝ) (mark : I → I) :
    ProgressivelyMeasurable (filtration q ρ) (observable p ν rate A K H initial mark) := by
  apply progressivelyMeasurable_of_rightContinuous
  · intro t
    exact @Quadratic.measurable_eval I _ (Space (I → I)) (filtration q ρ t) _ _ p _ _ _
      ((measurable_of_countable mark).comp (stoppedWorld_adapted q ρ hH hHK initial t))
      (fun i ↦
        ((filterX_progressive q ρ hH hHK initial i ν A).stronglyMeasurable_eval t).measurable)
      (fun i ↦
        ((filterR_progressive q ρ hH hHK initial i ν rate A).stronglyMeasurable_eval t).measurable)
  · intro ω t
    exact (observable_cadlag p ν rate A K H initial mark ω).isRightContinuous t

theorem jumpObservable_cadlag (p : Quadratic I) (ν rate A : ℝ) (K : ℕ) (H : ℝ)
    (initial : I) (mark : I → I) (ω : Space (I → I)) :
    IsCadlag (jumpObservable p ν rate A K H initial mark ω) :=
  (observable_cadlag p ν rate A K H initial mark ω).sub
    (observable_cadlag p ν rate A K H initial id ω)

theorem jumpObservable_progressive (q : ℝ≥0) (ρ : Measure (I → I)) [IsProbabilityMeasure ρ]
    {K : ℕ} {H : ℝ} (hH : 0 < H) (hHK : H < K) (initial : I)
    (p : Quadratic I) (ν rate A : ℝ) (mark : I → I) :
    ProgressivelyMeasurable (filtration q ρ) (jumpObservable p ν rate A K H initial mark) :=
  (observable_progressive q ρ hH hHK initial p ν rate A mark).sub
    (observable_progressive q ρ hH hHK initial p ν rate A id)

end Clock
end
end MindFormal.A617Judgment.Episodes

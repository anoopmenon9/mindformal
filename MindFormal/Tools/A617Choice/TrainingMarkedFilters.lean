import MindFormal.Tools.A617Choice.TrainingMarkedProjection
import MindFormal.Tools.A617Judgment.EpisodeFilters

set_option linter.style.header false

namespace MindFormal.A617Choice.Training.Marked
noncomputable section
open Set MeasureTheory Finset A617Judgment.Episodes
open scoped BigOperators
variable {I K : Type*} [Fintype I] [Fintype K] [DecidableEq I] [DecidableEq K]

omit [Fintype I] [DecidableEq I] [DecidableEq K] in
theorem convolution_sum (ν t : ℝ) (f : K → ℝ → ℝ)
    (hf : ∀ a, IntervalIntegrable (f a) volume 0 t) :
    expConv ν 0 (fun s ↦ ∑ a, f a s) t = ∑ a, expConv ν 0 (f a) t := by
  unfold expConv
  simp only [zero_add, Finset.mul_sum]
  rw [intervalIntegral.integral_finsetSum]
  · simp only [Finset.mul_sum]
  · intro a _
    exact (hf a).continuousOn_mul (by fun_prop)

omit [Fintype I] [DecidableEq K] in
theorem project_signal (cue : K → I) (world : ℝ → K) (A : ℝ) (i : I) (t : ℝ) :
    (∑ a, if cue a = i then portSignal A world a t else 0) =
      portSignal A (fun s ↦ cue (world s)) i t := by
  classical
  calc
    _ = ∑ a, if world t = a then (if cue a = i then A else 0) else 0 := by
      apply Finset.sum_congr rfl
      intro a _
      unfold portSignal
      split_ifs <;> rfl
    _ = _ := by simp [portSignal]

omit [Fintype I] [DecidableEq K] in
theorem project_baselineX (cue : K → I) (world : ℝ → K)
    (hm : ∀ a, MeasurableSet {s | world s = a}) (ν A t : ℝ) (i : I) :
    project cue (fun a ↦ baselineX ν A world a t) i =
      baselineX ν A (fun s ↦ cue (world s)) i t := by
  have hi (a : K) : IntervalIntegrable
      (fun s ↦ if cue a = i then portSignal A world a s else 0) volume 0 t := by
    split_ifs
    · exact portSignal_integrable A world hm a 0 t
    · exact intervalIntegrable_const
  have he := convolution_sum ν t _ hi
  simp only [project_signal] at he
  rw [baselineX, he]
  unfold project
  apply Finset.sum_congr rfl
  intro a _
  split_ifs <;> simp only [baselineX, expConv, mul_zero, intervalIntegral.integral_zero,
    zero_add, add_zero]

omit [Fintype I] [DecidableEq K] in
theorem project_baselineR [Finite I] (cue : K → I) (world : ℝ → K)
    (hm : ∀ a, MeasurableSet {s | world s = a}) (ν rate A t : ℝ)
    (ht : 0 ≤ t) (i : I) :
    project cue (fun a ↦ baselineR ν rate A world a t) i =
      baselineR ν rate A (fun s ↦ cue (world s)) i t := by
  let := Fintype.ofFinite I
  have hi (a : K) : IntervalIntegrable
      (fun s ↦ if cue a = i then baselineX ν A world a s else 0) volume 0 t := by
    split_ifs
    · exact (baselineX_integral ht world hm a).1.continuousOn.intervalIntegrable
    · exact intervalIntegrable_const
  have he := convolution_sum rate t _ hi
  have hs : (fun s ↦ ∑ a, if cue a = i then baselineX ν A world a s else 0) =
      baselineX ν A (fun s ↦ cue (world s)) i := by
    funext s
    exact project_baselineX cue world hm ν A s i
  rw [hs] at he
  rw [baselineR, he]
  unfold project
  apply Finset.sum_congr rfl
  intro a _
  split_ifs <;> simp only [baselineR, expConv, mul_zero, intervalIntegral.integral_zero,
    zero_add, add_zero]

end
end MindFormal.A617Choice.Training.Marked

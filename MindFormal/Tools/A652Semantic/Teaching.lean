import MindFormal.Tools.A617Judgment.EpisodeFilters
import MindFormal.Tools.A617Judgment.EpisodeCalendarConvolution

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.A652Semantic
noncomputable section
open Set MeasureTheory A617Judgment.Episodes
open scoped BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

theorem filtered_sum {K : Type*} [Fintype K] (ν t : ℝ) (f : K → ℝ → ℝ)
    (hf : ∀ k,IntervalIntegrable (f k) volume 0 t) :
    expConv ν 0 (fun s ↦ ∑ k,f k s) t=∑ k,expConv ν 0 (f k) t := by
  simp only [expConv_eq,mul_zero,zero_add]
  simp_rw [Finset.mul_sum]
  rw [intervalIntegral.integral_finsetSum (by
    intro k _; exact (hf k).continuousOn_mul (by fun_prop)),Finset.mul_sum]

theorem baseline_total {ν : ℝ} (hν : 0 < ν) (A : ℝ) (world : ℝ → Fin 4)
    (hm : ∀ i,MeasurableSet {s | world s=i}) (t : ℝ) :
    (∑ i,baselineX ν A world i t)=A*(1-Real.exp (-ν*t)) := by
  have hs (s : ℝ) : (∑ i,portSignal A world i s)=A := by
    rw [Finset.sum_eq_single (world s)]
    · simp [portSignal]
    · intro i _ hi
      simp [portSignal,Ne.symm hi]
    · simp
  calc
    _ = expConv ν 0 (fun s ↦ ∑ i,portSignal A world i s) t :=
      (filtered_sum ν t _ (fun i ↦ portSignal_integrable A world hm i 0 t)).symm
    _ = expConv ν 0 (fun _ ↦ A) t := by simp only [hs]
    _ = A*(1-Real.exp (-ν*t)) := by
      rw [expConv_const hν]
      simp [firstTail]

def teachingTime (ν : ℝ) : ℝ := Real.log 2/ν

theorem teachingTime_pos {ν : ℝ} (hν : 0 < ν) : 0 < teachingTime ν :=
  div_pos (Real.log_pos (by norm_num)) hν

theorem teaching_coordinate {ν : ℝ} (hν : 0 < ν) (A : ℝ) (world : ℝ → Fin 4)
    (hm : ∀ i,MeasurableSet {s | world s=i}) :
    ∃ i,A/8 ≤ baselineX ν A world i (teachingTime ν) := by
  have he : -ν*teachingTime ν= -Real.log 2 := by
    dsimp [teachingTime]
    field_simp
  have hs := baseline_total hν A world hm (teachingTime ν)
  rw [he,Real.exp_neg,Real.exp_log (by norm_num : (0:ℝ) < 2)] at hs
  by_contra hn
  push Not at hn
  have hh := Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty :
    (Finset.univ : Finset (Fin 4)).Nonempty) (fun i _ ↦ hn i)
  norm_num at hh
  linarith

end
end MindFormal.A652Semantic

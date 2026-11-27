import MindFormal.Tools.BrownianStrongMarkov
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
set_option linter.style.header false

namespace MindFormal.SourceReplay
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped NNReal

/-- The whole source past, held at its value at the encounter. -/
def stopped (s : ℝ≥0) (p : C(ℝ≥0, ℝ)) : C(ℝ≥0, ℝ) :=
  ⟨fun t ↦ p (min t s), by fun_prop⟩

/-- Source increments on the clock relative to the encounter. -/
def shifted (s : ℝ≥0) (p : C(ℝ≥0, ℝ)) : C(ℝ≥0, ℝ) :=
  ⟨fun t ↦ p (s + t) - p s, by fun_prop⟩

/-- Join the retained source past to a fresh continuous source. Subtracting
its origin makes the construction continuous even on exceptional sources. -/
def splice (s : ℝ≥0) (p q : C(ℝ≥0, ℝ)) : C(ℝ≥0, ℝ) :=
  ⟨fun t ↦ p (min t s) + q (t - s) - q 0, by fun_prop⟩

theorem measurable_stopped : Measurable
    (fun p : ℝ≥0 × C(ℝ≥0, ℝ) ↦ stopped p.1 p.2) := by
  apply ContinuousMap.measurable_iff_eval.mpr
  intro t
  exact (by fun_prop : Continuous (fun p : ℝ≥0 × C(ℝ≥0, ℝ) ↦
    p.2 (min t p.1))).measurable

theorem measurable_shifted : Measurable
    (fun p : ℝ≥0 × C(ℝ≥0, ℝ) ↦ shifted p.1 p.2) := by
  apply ContinuousMap.measurable_iff_eval.mpr
  intro t
  exact (by fun_prop : Continuous (fun p : ℝ≥0 × C(ℝ≥0, ℝ) ↦
    p.2 (p.1 + t) - p.2 p.1)).measurable

theorem measurable_splice : Measurable
    (fun p : ℝ≥0 × C(ℝ≥0, ℝ) × C(ℝ≥0, ℝ) ↦ splice p.1 p.2.1 p.2.2) := by
  apply ContinuousMap.measurable_iff_eval.mpr
  intro t
  exact (by fun_prop : Continuous
    (fun p : ℝ≥0 × C(ℝ≥0, ℝ) × C(ℝ≥0, ℝ) ↦
      p.2.1 (min t p.1) + p.2.2 (t - p.1) - p.2.2 0)).measurable

/-- Replay is pathwise, simultaneous in time, with no reset of the past. -/
theorem splice_stopped_shifted (s : ℝ≥0) (p : C(ℝ≥0, ℝ)) :
    splice s (stopped s p) (shifted s p) = p := by
  ext t
  change p (min (min t s) s) + (p (s + (t - s)) - p s) -
    (p (s + 0) - p s) = p t
  rw [add_zero, sub_self, sub_zero, min_assoc, min_self]
  rcases le_total t s with h | h
  · rw [min_eq_left h, tsub_eq_zero_of_le h, add_zero]
    ring
  · rw [min_eq_right h, add_tsub_cancel_of_le h]
    ring

/-- Future sources cannot change a retained source value. -/
theorem splice_before (s t : ℝ≥0) (h : t ≤ s) (p q : C(ℝ≥0, ℝ)) :
    splice s p q t = p t := by
  change p (min t s) + q (t - s) - q 0 = p t
  rw [min_eq_left h, tsub_eq_zero_of_le h]
  ring

/-- Successive relative source increments equal the increments at the
sum of the two cuts, for every continuous source path. -/
theorem shifted_shifted (c s : ℝ≥0) (w : C(ℝ≥0, ℝ)) :
    shifted s (shifted c w) = shifted (c + s) w := by
  ext t
  simp only [shifted, ContinuousMap.coe_mk, add_assoc]
  ring

/-- A later source truncation does not change an earlier truncation. -/
theorem stopped_stopped {c t : ℝ≥0} (h : c ≤ t) (w : C(ℝ≥0, ℝ)) :
    stopped c (stopped t w) = stopped c w := by
  ext s
  change w (min (min s c) t) = w (min s c)
  rw [min_eq_left ((min_le_right _ _).trans h)]

/-- Shifting a truncated source at an earlier cut truncates its
increments at the remaining elapsed time. -/
theorem shifted_stopped {c t : ℝ≥0} (h : c ≤ t) (w : C(ℝ≥0, ℝ)) :
    shifted c (stopped t w) = stopped (t - c) (shifted c w) := by
  ext s
  change w (min (c + s) t) - w (min c t) = w (c + min s (t - c)) - w c
  rw [min_eq_left h]
  congr 2
  calc min (c + s) t = min (c + s) (c + (t - c)) := by rw [add_tsub_cancel_of_le h]
       _ = c + min s (t - c) := min_add_add_left _ _ _

end
end MindFormal.SourceReplay

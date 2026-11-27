import MindFormal.Run.ScalarHitMeasurability
set_option linter.style.header false

namespace MindFormal
noncomputable section
open Set MeasureTheory
open scoped NNReal ENNReal

/-- 02.20 / SE1, B6: native scalar first-hit time censored at H, with H on deferral. -/
def scalarCensoredHit {H : ℝ} (hH : 0 ≤ H) (a : ℝ) (x : C(HorizonTime H, ℝ)) : ℝ :=
  min H (nativeHitTime (scalarNativeSearch hH a x))

/-- 02.20 / SE1, B6. For H>=0, every continuous scalar path and arbitrary threshold,
the constructed native first-hit time censored at H belongs to [0,H],
including initial hits and no-hit deferral. -/
theorem scalarCensoredHit_bounds {H : ℝ} (hH : 0 ≤ H) (a : ℝ)
    (x : C(HorizonTime H, ℝ)) : scalarCensoredHit hH a x ∈ Icc 0 H := by
  refine ⟨le_min hH ?_,min_le_left _ _⟩
  cases he : (scalarNativeSearch hH a x).event with
  | none => simp only [nativeHitTime,he,Option.elim_none]; linarith
  | some q =>
    simpa only [nativeHitTime,he,Option.elim_some] using
      ((scalarNativeSearch hH a x).attained q.1 q.2 he).1

/-- 02.20 / SE1, B6. At every horizon time strictly before the censored native hit,
the actual continuous scalar path is below the threshold. This is derived
from native earliestness/deferral; no first-passage identity is a premise. -/
theorem scalarCensoredHit_before {H : ℝ} (hH : 0 ≤ H) (a : ℝ)
    (x : C(HorizonTime H, ℝ)) (t : HorizonTime H)
    (ht : (t : ℝ) < scalarCensoredHit hH a x) : x t < a := by
  have htn : (t : ℝ) < nativeHitTime (scalarNativeSearch hH a x) :=
    ht.trans_le (min_le_right _ _)
  have hg : x.IccExtend hH t-a < 0 := by
    cases he : (scalarNativeSearch hH a x).event with
    | none => exact (scalarNativeSearch hH a x).deferred he t t.property 0
    | some q =>
      exact (scalarNativeSearch hH a x).earliest q.1 q.2 he t t.property.1
        (by simpa only [nativeHitTime,he,Option.elim_some] using htn) 0
  change Set.IccExtend hH x (t : ℝ)-a < 0 at hg
  rw [Set.IccExtend_val] at hg
  linarith

end
end MindFormal

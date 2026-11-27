import Mathlib.MeasureTheory.Measure.Stieltjes

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A630NativeMargins
noncomputable section
open Set MeasureTheory Filter Function
open scoped Topology

def clip (H t : ℝ) : ℝ := max 0 (min t H)

theorem clip_mem {H : ℝ} (hH : 0 ≤ H) (t : ℝ) : clip H t ∈ Icc 0 H :=
  ⟨le_max_left _ _, max_le hH (min_le_right _ _)⟩

theorem clip_eq {H t : ℝ} (ht : t ∈ Icc 0 H) : clip H t = t := by
  rw [clip, min_eq_left ht.2, max_eq_right ht.1]

theorem clip_continuous (H : ℝ) : Continuous (clip H) := by
  unfold clip
  fun_prop

theorem clip_monotone (H : ℝ) : Monotone (clip H) :=
  fun _ _ h ↦ max_le_max_left _ (min_le_min_right _ h)

def pushStieltjes {H : ℝ} (hH : 0 ≤ H) (k : ℝ → ℝ)
    (hc : ContinuousOn k (Icc 0 H)) (hm : MonotoneOn k (Icc 0 H)) : StieltjesFunction ℝ where
  toFun := fun t ↦ k (clip H t)
  mono' := fun s t hst ↦ hm (clip_mem hH s) (clip_mem hH t) (clip_monotone H hst)
  right_continuous' := fun _ ↦
    (hc.comp_continuous (clip_continuous H) (clip_mem hH)).continuousAt.continuousWithinAt

theorem pushStieltjes_continuous {H : ℝ} (hH : 0 ≤ H) (k : ℝ → ℝ)
    (hc : ContinuousOn k (Icc 0 H)) (hm : MonotoneOn k (Icc 0 H)) :
    Continuous (pushStieltjes hH k hc hm) :=
  hc.comp_continuous (clip_continuous H) (clip_mem hH)

theorem pushStieltjes_cumulative {H : ℝ} (hH : 0 ≤ H) (k : ℝ → ℝ)
    (hc : ContinuousOn k (Icc 0 H)) (hm : MonotoneOn k (Icc 0 H)) (h0 : k 0 = 0)
    {t : ℝ} (ht : t ∈ Icc 0 H) :
    (pushStieltjes hH k hc hm).measure (Icc 0 t) = ENNReal.ofReal (k t) := by
  have hcc : Continuous (fun t ↦ k (clip H t)) :=
    hc.comp_continuous (clip_continuous H) (clip_mem hH)
  have hAt : ContinuousWithinAt (fun t ↦ k (clip H t)) (Iic 0) 0 :=
    hcc.continuousAt.continuousWithinAt
  have hl := hAt.leftLim_eq
  rw [StieltjesFunction.measure_Icc]
  change ENNReal.ofReal (k (clip H t) - leftLim (fun s ↦ k (clip H s)) 0) = _
  rw [hl]
  rw [clip_eq ht, clip_eq ⟨le_rfl, hH⟩, h0, sub_zero]

end
end MindFormal.A630NativeMargins

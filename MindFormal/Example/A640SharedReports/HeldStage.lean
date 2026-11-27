import MindFormal.Example.A640SharedReports.ShortWriting
import MindFormal.Tools.A640SharedReports.DecayNumerics

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A640SharedReports.Source
noncomputable section
open Set MeasureTheory
open scoped NNReal BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

variable {floor:Bool} {H:ℝ≥0} (R:LearningReference (comparisonData floor) H)

theorem comparison_nu (floor:Bool):(comparisonData floor).activity.ν=1000000:=by
  norm_num [comparisonData,data,RationalMind.drift,RationalMind.toInstance,EquationInstance.drift]

/-- The same full-pool trajectory, bounded coordinate by coordinate. -/
theorem ref_activity_cap {a h:ℝ} (ha:0≤a) (_hh:0≤h) (hH:a+h≤H)
    (C:Fin 3→ℝ) (hx:∀ i,refX R a i≤C i)
    (hT:∀ s∈Ioo a (a+h),∀ i,R.target i s≤C i):
    ∀ t∈Icc 0 h,∀ i,refX R (a+t) i≤C i:=by
  intro t ht i
  rw [ref_activity_from R i ha ht.1 (by linarith [ht.2])]
  have hi:=ref_target_shift_integrable R i ha ht.1 (by linarith [ht.2])
  have hb:=expConv_mono_open (comparisonData floor).activity.ν_pos ht.1 (hx i)
    _ (fun _ ↦ C i) hi intervalIntegrable_const (fun s hs ↦
      hT (a+s) ⟨by linarith [hs.1],by linarith [hs.2,ht.2]⟩ i)
  have he:expConv (comparisonData floor).activity.ν (C i) (fun _ ↦ C i) t=C i:=by
    rw [RedundantPrice.convolution_held (comparisonData floor).activity.ν_pos]
    simp only [RedundantPrice.held];ring
  exact hb.trans_eq he

/-- On a held physical stream the full moving bank perturbs the exact
zero-bank normalized target. This is a coefficient statement, not a
replacement of the full native pool by a frozen scalar equation. -/
theorem held_target_error (hstart:R.start.val=0) {s K:ℝ} (hs:s∈Icc (0:ℝ) H)
    (hK:0≤K) (u:Fin 3→ℝ) (hu:R.input s=u)
    (hW:∀ i j,|refW R s i j|≤K) (i:Fin 3):
    |R.target i s-normalizedTarget (if floor then 12 else 1) (1/10000000) u i|
      ≤12*K/(if floor then 12 else 1):=by
  have hσ:(0:ℝ)<(if floor then 12 else 1):=by cases floor <;> norm_num
  rw [ref_full_target,hu]
  have hb:=full_target_bank_distance hσ hK (by norm_num : (0:ℝ)≤1)
    u (refX R s) (refW R s) 0 (ref_activity_unit R hstart hs)
    (by simpa only [Pi.zero_apply,sub_zero] using hW) i
  rw [full_target_zero_bank _ _ _ (fun i ↦ by rw [←hu];exact R.input_nonnegative s hs i)] at hb
  simpa only [mul_one] using hb

/-- The exact entering activity and the full moving target give lower
and upper exponential comparisons for a held interval. -/
theorem held_activity_bounds {a h d:ℝ} (ha:0≤a) (_hh:0≤h) (hH:a+h≤H)
    (y:Fin 3→ℝ)
    (hT:∀ s∈Ioo a (a+h),∀ i,|R.target i s-y i|≤d):
    ∀ t∈Icc 0 h,∀ i,
      referenceActivity 1000000 (y i-d) (refX R a i) t≤refX R (a+t) i ∧
      refX R (a+t) i≤referenceActivity 1000000 (y i+d) (refX R a i) t:=by
  intro t ht i
  rw [ref_activity_from R i ha ht.1 (by linarith [ht.2])]
  have hi:=ref_target_shift_integrable R i ha ht.1 (by linarith [ht.2])
  have hl:=expConv_mono_open (comparisonData floor).activity.ν_pos ht.1
    (le_rfl : refX R a i≤refX R a i) (fun _ ↦ y i-d) _ intervalIntegrable_const hi
    (fun s hs ↦ by
      have hb:=hT (a+s) ⟨by linarith [hs.1],by linarith [hs.2,ht.2]⟩ i
      linarith [(abs_le.mp hb).1])
  have hu:=expConv_mono_open (comparisonData floor).activity.ν_pos ht.1
    (le_rfl : refX R a i≤refX R a i) _ (fun _ ↦ y i+d) hi intervalIntegrable_const
    (fun s hs ↦ by
      have hb:=hT (a+s) ⟨by linarith [hs.1],by linarith [hs.2,ht.2]⟩ i
      linarith [(abs_le.mp hb).2])
  rw [comparison_nu,RedundantPrice.convolution_held (by norm_num)] at hl hu
  rw [comparison_nu]
  constructor
  · convert hl using 1
    dsimp only [RedundantPrice.held,referenceActivity]
    ring
  · convert hu using 1
    dsimp only [RedundantPrice.held,referenceActivity]
    ring

end
end MindFormal.A640SharedReports.Source

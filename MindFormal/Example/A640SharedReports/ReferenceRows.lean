import MindFormal.Example.A640SharedReports.FiniteEnclosure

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

def refWriter (s:ℝ) (i j:Fin 3):ℝ:=
  teachingGain*((1/2)*refR R s j*(R.input s i-∑ k,refW R s i k*refX R s k)+
    (1/2)*refX R s i*(refR R s j-refW R s i j))

theorem ref_writer_integrable (i j:Fin 3):
    IntervalIntegrable (fun s ↦ refWriter R s i j) volume 0 H:=by
  let proj:State→L[ℝ] ℝ:=ContinuousLinearMap.proj (.inl (i,j))
  have hi:IntervalIntegrable (fun s ↦ proj (learningForcing (comparisonData floor)
      H.coe_nonneg R.input R.mode R.path s)) volume 0 H:=
    ⟨proj.integrable_comp R.integrable.1,proj.integrable_comp R.integrable.2⟩
  apply hi.congr
  intro s _
  exact comparison_relation floor (R.input s) (R.mode s) (refState R s) i j

theorem ref_relation_integral (hstart:R.start.val=0) (i j:Fin 3)
    {t:ℝ} (ht:t∈Icc (0:ℝ) H):
    refW R t i j=∫ s in 0..t,refWriter R s i j:=by
  change refState R t (.inl (i,j))=_
  rw [ref_signed R hstart ht _ rfl]
  apply intervalIntegral.integral_congr
  intro s _
  exact comparison_relation floor (R.input s) (R.mode s) (refState R s) i j

/-- Increment of the same signed link over an arbitrary retained interval. -/
theorem ref_relation_increment (hstart:R.start.val=0) (i j:Fin 3)
    {a b:ℝ} (ha:0≤a) (hab:a≤b) (hH:b≤H):
    refW R b i j-refW R a i j=∫ s in a..b,refWriter R s i j:=by
  have hi:=ref_writer_integrable R i j
  have hia:=hi.mono_set (show uIcc 0 a⊆uIcc 0 (H:ℝ) by
    rw [uIcc_of_le ha,uIcc_of_le H.coe_nonneg]
    exact Icc_subset_Icc le_rfl (hab.trans hH))
  have hiab:=hi.mono_set (show uIcc a b⊆uIcc 0 (H:ℝ) by
    rw [uIcc_of_le hab,uIcc_of_le H.coe_nonneg]
    exact Icc_subset_Icc ha hH)
  rw [ref_relation_integral R hstart i j ⟨ha.trans hab,hH⟩,
    ref_relation_integral R hstart i j ⟨ha,hab.trans hH⟩]
  linarith [intervalIntegral.integral_add_adjacent_intervals hia hiab]

theorem ref_target_formula (t:ℝ) (i:Fin 3):
    R.target i t=normalizedTarget (if floor then 12 else 1) (1/10000000)
      (fun j ↦ max (R.input t j+∑ k,refW R t j k*refX R t k) 0) i:=by
  unfold LearningReference.target
  rw [comparison_sigma,comparison_g]
  congr 1
  funext j
  exact comparison_inputs floor (R.input t) (R.mode t) (refState R t) j

end
end MindFormal.A640SharedReports.Source
